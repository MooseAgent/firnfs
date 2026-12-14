package main

import (
	"bufio"
	"context"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"sync"

	containerd "github.com/containerd/containerd/v2/client"
	"github.com/containerd/containerd/v2/core/content"
	"github.com/containerd/containerd/v2/core/diff"
	"github.com/containerd/containerd/v2/core/mount"
	"github.com/containerd/containerd/v2/pkg/namespaces"
	"github.com/containerd/errdefs"
	digest "github.com/opencontainers/go-digest"
	ocispec "github.com/opencontainers/image-spec/specs-go/v1"
	"golang.org/x/sys/unix"
)

// one write request's worth. see crates/firn-fuse/src/session.rs
const piece = 1 << 20

// layers go to a volume as one tar stream: crates/firnfs/src/intake.rs
type layers struct {
	vols volumes
	// containerd's socket: layers are read from its content store
	address string

	dial   sync.Mutex
	client *containerd.Client
}

// containerd starts after its plugins: dialed at first use
func (l *layers) store() (content.Provider, error) {
	l.dial.Lock()
	defer l.dial.Unlock()
	if l.client == nil {
		client, err := containerd.New(l.address)
		if err != nil {
			return nil, fmt.Errorf("reach containerd at %s: %w", l.address, err)
		}
		l.client = client
	}
	return l.client.ContentStore(), nil
}

func (l *layers) Close() error {
	l.dial.Lock()
	defer l.dial.Unlock()
	if l.client == nil {
		return nil
	}
	return l.client.Close()
}

// the volume a writable snapshot of ours is, as `snapshotter.mounts` names it
func (l *layers) volume(mounts []mount.Mount) (uint64, bool) {
	if len(mounts) != 1 || mounts[0].Type != "bind" || !slices.Contains(mounts[0].Options, "rw") {
		return 0, false
	}
	dir, name := filepath.Split(mounts[0].Source)
	vol, err := strconv.ParseUint(name, 10, 64)
	return vol, err == nil && filepath.Clean(dir) == filepath.Clean(l.vols.mount)
}

// direct: pieces reach the server in order, one request each
func (v volumes) intake(vol uint64) (*os.File, error) {
	return os.OpenFile(v.path(vol)+".tar", os.O_WRONLY|unix.O_DIRECT, 0)
}

// pieces of a stream in flight between its stages
const ahead = 4

// `from` to `to` in pieces, and its digest and length. reading, hashing
// and writing each take a core's worth of a layer: they run side by side
func pour(from io.Reader, to io.Writer) (digest.Digest, int64, error) {
	free := make(chan []byte, 2*ahead+2)
	for range cap(free) {
		free <- nil
	}
	read, written := make(chan []byte, ahead), make(chan []byte, ahead)
	stop, hashed := make(chan struct{}), make(chan struct{})
	var readErr error
	go func() {
		defer close(read)
		for {
			buf := <-free
			if buf == nil {
				buf = make([]byte, piece)
			}
			n, err := io.ReadFull(from, buf[:piece])
			if n > 0 {
				select {
				case read <- buf[:n]:
				case <-stop:
					return
				}
			}
			if err != nil {
				if err != io.EOF && err != io.ErrUnexpectedEOF {
					readErr = err
				}
				return
			}
		}
	}()
	digester := digest.Canonical.Digester()
	go func() {
		defer close(hashed)
		for buf := range written {
			digester.Hash().Write(buf)
			free <- buf
		}
	}()
	var size int64
	var writeErr error
	for buf := range read {
		if _, writeErr = to.Write(buf); writeErr != nil {
			close(stop)
			break
		}
		size += int64(len(buf))
		written <- buf
	}
	close(written)
	<-hashed
	if writeErr != nil {
		return "", 0, writeErr
	}
	// `read` closed: the reader set this before
	return digester.Digest(), size, readErr
}

// not ours: containerd falls back to its own applier
func (l *layers) Apply(ctx context.Context, desc ocispec.Descriptor, mounts []mount.Mount, opts ...diff.ApplyOpt) (ocispec.Descriptor, error) {
	none := ocispec.Descriptor{}
	vol, ours := l.volume(mounts)
	if !ours {
		return none, errdefs.ErrNotImplemented
	}
	var config diff.ApplyConfig
	for _, o := range opts {
		if err := o(ctx, desc, &config); err != nil {
			return none, err
		}
	}
	store, err := l.store()
	if err != nil {
		return none, err
	}
	// the caller's namespace arrives as a header and leaves as one
	if ns, ok := namespaces.Namespace(ctx); ok {
		ctx = namespaces.WithNamespace(ctx, ns)
	}
	blob, err := store.ReaderAt(ctx, desc)
	if err != nil {
		return none, fmt.Errorf("read layer %s: %w", desc.Digest, err)
	}
	defer blob.Close()

	// decompress, as containerd's applier does
	// one call to containerd per piece, not per read
	compressed := bufio.NewReaderSize(content.NewReader(blob), piece)
	processor := diff.NewProcessorChain(desc.MediaType, compressed)
	chain := []diff.StreamProcessor{processor}
	for processor.MediaType() != ocispec.MediaTypeImageLayer {
		if processor, err = diff.GetProcessor(ctx, processor, config.ProcessorPayloads); err != nil {
			return none, fmt.Errorf("no way to read %s: %w", desc.MediaType, err)
		}
		chain = append(chain, processor)
	}
	defer processor.Close()

	intake, err := l.vols.intake(vol)
	if err != nil {
		return none, err
	}
	defer intake.Close()
	sum, size, err := pour(processor, intake)
	// the server learns at the sync that the stream is whole
	if err == nil {
		err = intake.Sync()
	}
	if err != nil {
		return none, fmt.Errorf("apply layer %s to volume %d: %w", desc.Digest, vol, err)
	}
	for _, p := range chain {
		if failed, ok := p.(interface{ Err() error }); ok && failed.Err() != nil {
			return none, failed.Err()
		}
	}
	return ocispec.Descriptor{
		MediaType: ocispec.MediaTypeImageLayer,
		Size:      size,
		Digest:    sum,
	}, nil
}
