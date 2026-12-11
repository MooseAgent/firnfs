// containerd snapshotter: a snapshot is a firnfs volume.
// Prepare forks, Commit seals, Remove drops.
// runtime gets a bind mount of the volume's directory
package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"

	"github.com/containerd/containerd/v2/core/mount"
	"github.com/containerd/containerd/v2/core/snapshots"
	"github.com/containerd/containerd/v2/core/snapshots/storage"
	"github.com/containerd/log"
	"golang.org/x/sys/unix"
)

type snapshotter struct {
	vols volumes
	ms   *storage.MetaStore
}

// names under root, contents in firnfs at mountpoint
func newSnapshotter(root, mountpoint string) (snapshots.Snapshotter, error) {
	if err := os.MkdirAll(root, 0700); err != nil {
		return nil, err
	}
	if _, err := os.Stat(volumes{mountpoint}.path(scratch)); err != nil {
		return nil, fmt.Errorf("%s is not a mounted firnfs: %w", mountpoint, err)
	}
	ms, err := storage.NewMetaStore(filepath.Join(root, "metadata.db"))
	if err != nil {
		return nil, err
	}
	return &snapshotter{vols: volumes{mountpoint}, ms: ms}, nil
}

// ids rise from one, child above parent, as fork needs.
// volume 1 is mkfs's
func volume(id string) (uint64, error) {
	n, err := strconv.ParseUint(id, 10, 64)
	if err != nil {
		return 0, fmt.Errorf("snapshot id %q: %w", id, err)
	}
	return n + 1, nil
}

// a view of a committed snapshot uses that snapshot's volume
func owns(s storage.Snapshot) bool {
	return s.Kind != snapshots.KindView || len(s.ParentIDs) == 0
}

func (o *snapshotter) Stat(ctx context.Context, key string) (info snapshots.Info, err error) {
	err = o.ms.WithTransaction(ctx, false, func(ctx context.Context) error {
		_, info, _, err = storage.GetInfo(ctx, key)
		return err
	})
	return info, err
}

func (o *snapshotter) Update(ctx context.Context, info snapshots.Info, fieldpaths ...string) (_ snapshots.Info, err error) {
	err = o.ms.WithTransaction(ctx, true, func(ctx context.Context) error {
		info, err = storage.UpdateInfo(ctx, info, fieldpaths...)
		return err
	})
	return info, err
}

// filesystem knows: no walk
func (o *snapshotter) measure(id string) (snapshots.Usage, error) {
	vol, err := volume(id)
	if err != nil {
		return snapshots.Usage{}, err
	}
	nodes, bytes, err := o.vols.usage(vol)
	return snapshots.Usage{Inodes: int64(nodes), Size: int64(bytes)}, err
}

func (o *snapshotter) Usage(ctx context.Context, key string) (usage snapshots.Usage, err error) {
	err = o.ms.WithTransaction(ctx, false, func(ctx context.Context) error {
		id, info, stored, err := storage.GetInfo(ctx, key)
		if err != nil {
			return err
		}
		usage = stored
		if info.Kind == snapshots.KindActive {
			usage, err = o.measure(id)
		}
		return err
	})
	return usage, err
}

func (o *snapshotter) Prepare(ctx context.Context, key, parent string, opts ...snapshots.Opt) ([]mount.Mount, error) {
	return o.create(ctx, snapshots.KindActive, key, parent, opts)
}

func (o *snapshotter) View(ctx context.Context, key, parent string, opts ...snapshots.Opt) ([]mount.Mount, error) {
	return o.create(ctx, snapshots.KindView, key, parent, opts)
}

func (o *snapshotter) create(ctx context.Context, kind snapshots.Kind, key, parent string, opts []snapshots.Opt) ([]mount.Mount, error) {
	var s storage.Snapshot
	err := o.ms.WithTransaction(ctx, true, func(ctx context.Context) (err error) {
		s, err = storage.CreateSnapshot(ctx, kind, key, parent, opts...)
		if err != nil {
			return fmt.Errorf("failed to create snapshot: %w", err)
		}
		if !owns(s) {
			return nil
		}
		vol, err := volume(s.ID)
		if err != nil {
			return err
		}
		from := uint64(scratch)
		if len(s.ParentIDs) > 0 {
			if from, err = volume(s.ParentIDs[0]); err != nil {
				return err
			}
		}
		err = o.vols.fork(from, vol)
		if errors.Is(err, unix.EEXIST) {
			// left by a failed transaction: no snapshot names it
			if err = o.vols.drop(vol); err == nil {
				err = o.vols.fork(from, vol)
			}
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	return o.mounts(s)
}

func (o *snapshotter) Mounts(ctx context.Context, key string) ([]mount.Mount, error) {
	var s storage.Snapshot
	err := o.ms.WithTransaction(ctx, false, func(ctx context.Context) (err error) {
		s, err = storage.GetSnapshot(ctx, key)
		return err
	})
	if err != nil {
		return nil, fmt.Errorf("failed to get snapshot mount: %w", err)
	}
	return o.mounts(s)
}

func (o *snapshotter) mounts(s storage.Snapshot) ([]mount.Mount, error) {
	id, access := s.ID, "rw"
	if !owns(s) {
		id = s.ParentIDs[0]
	}
	if s.Kind == snapshots.KindView {
		access = "ro"
	}
	vol, err := volume(id)
	if err != nil {
		return nil, err
	}
	return []mount.Mount{{
		Source:  o.vols.path(vol),
		Type:    "bind",
		Options: []string{"rbind", access},
	}}, nil
}

func (o *snapshotter) Commit(ctx context.Context, name, key string, opts ...snapshots.Opt) error {
	return o.ms.WithTransaction(ctx, true, func(ctx context.Context) error {
		id, _, _, err := storage.GetInfo(ctx, key)
		if err != nil {
			return err
		}
		usage, err := o.measure(id)
		if err != nil {
			return err
		}
		if _, err = storage.CommitActive(ctx, key, name, usage, opts...); err != nil {
			return fmt.Errorf("failed to commit snapshot: %w", err)
		}
		vol, err := volume(id)
		if err != nil {
			return err
		}
		return o.vols.seal(vol)
	})
}

func (o *snapshotter) Remove(ctx context.Context, key string) error {
	var s storage.Snapshot
	err := o.ms.WithTransaction(ctx, true, func(ctx context.Context) (err error) {
		if s, err = storage.GetSnapshot(ctx, key); err != nil {
			// committed snapshot: a name, no mounts
			id, _, _, err := storage.GetInfo(ctx, key)
			if err != nil {
				return fmt.Errorf("failed to remove: %w", err)
			}
			s = storage.Snapshot{ID: id, Kind: snapshots.KindCommitted}
		}
		if _, _, err = storage.Remove(ctx, key); err != nil {
			return fmt.Errorf("failed to remove: %w", err)
		}
		return nil
	})
	if err != nil || !owns(s) {
		return err
	}
	vol, err := volume(s.ID)
	if err != nil {
		return err
	}
	if err := o.vols.drop(vol); err != nil {
		// name gone. volume goes when its id comes round
		log.G(ctx).WithError(err).Warn("snapshot removed, its volume was not")
	}
	return nil
}

func (o *snapshotter) Walk(ctx context.Context, fn snapshots.WalkFunc, filters ...string) error {
	return o.ms.WithTransaction(ctx, false, func(ctx context.Context) error {
		return storage.WalkInfo(ctx, fn, filters...)
	})
}

func (o *snapshotter) Close() error {
	return o.ms.Close()
}
