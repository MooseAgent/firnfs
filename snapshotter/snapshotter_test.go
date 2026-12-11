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

// firnfs is the binary under test: FIRNFS, or the one on PATH.
func firnfs() string {
	if path := os.Getenv("FIRNFS"); path != "" {
		return path
	}
	return "firnfs"
}

// mounted makes a filesystem under root with mkfs's arguments after the
// image, mounts it with the options in FIRNFS_MOUNT_OPTIONS, and returns
// where, the server and how to unmount.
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
	unmount := func() error {
		err := exec.Command("fusermount3", "-u", mountpoint).Run()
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

// TestFirnfs runs containerd's own suite for snapshotters.
func TestFirnfs(t *testing.T) {
	testutil.RequiresRoot(t)
	testsuite.SnapshotterSuite(t, "Firnfs", fresh)
}
