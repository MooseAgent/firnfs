package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/containerd/containerd/v2/core/snapshots"
	"github.com/containerd/containerd/v2/core/snapshots/testsuite"
	"github.com/containerd/containerd/v2/pkg/testutil"
)

// FIRNFS, or from PATH
func firnfs() string {
	if path := os.Getenv("FIRNFS"); path != "" {
		return path
	}
	return "firnfs"
}

// mount options from FIRNFS_MOUNT_OPTIONS
func mounted(root string, mkfs ...string) (string, *os.Process, func() error, error) {
	image, mountpoint := filepath.Join(root, "image"), filepath.Join(root, "volumes")
	if err := os.MkdirAll(mountpoint, 0755); err != nil {
		return "", nil, nil, err
	}
	if out, err := exec.Command(firnfs(), append([]string{"mkfs", image}, mkfs...)...).CombinedOutput(); err != nil {
		return "", nil, nil, &exec.Error{Name: string(out), Err: err}
	}
	options := strings.Fields(os.Getenv("FIRNFS_MOUNT_OPTIONS"))
	server := exec.Command(firnfs(), append([]string{"mount", image, mountpoint}, options...)...)
	server.Stderr = os.Stderr
	if err := server.Start(); err != nil {
		return "", nil, nil, err
	}
	// retried: a parallel test's forked child may hold a file briefly
	unmount := func() error {
		deadline := time.Now().Add(10 * time.Second)
		err := exec.Command("fusermount3", "-u", mountpoint).Run()
		for ; err != nil && time.Now().Before(deadline); time.Sleep(10 * time.Millisecond) {
			err = exec.Command("fusermount3", "-u", mountpoint).Run()
		}
		if err != nil {
			server.Process.Kill()
		}
		server.Wait()
		return err
	}
	for deadline := time.Now().Add(10 * time.Second); ; time.Sleep(10 * time.Millisecond) {
		if _, err := os.Stat(filepath.Join(mountpoint, "0")); err == nil {
			return mountpoint, server.Process, unmount, nil
		}
		if time.Now().After(deadline) {
			unmount()
			return "", nil, nil, os.ErrDeadlineExceeded
		}
	}
}

func fresh(ctx context.Context, root string) (snapshots.Snapshotter, func() error, error) {
	mountpoint, _, unmount, err := mounted(root, "256M", "--sparse")
	if err != nil {
		return nil, nil, err
	}
	sn, err := newSnapshotter(filepath.Join(root, "names"), mountpoint)
	if err != nil {
		unmount()
		return nil, nil, err
	}
	return sn, func() error {
		sn.Close()
		return unmount()
	}, nil
}

// containerd's own snapshotter suite
func TestFirnfs(t *testing.T) {
	testutil.RequiresRoot(t)
	testsuite.SnapshotterSuite(t, "Firnfs", fresh)
}
