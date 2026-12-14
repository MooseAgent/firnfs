//go:build containers

package main

import (
	"crypto/sha256"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"testing"

	"github.com/opencontainers/image-spec/identity"
	"golang.org/x/sys/unix"
)

// one line per entry of an unpacked image: all a container can tell apart,
// but change times and the sizes and link counts of directories
func listing(t *testing.T, root string) map[string]string {
	t.Helper()
	entries := map[string]string{}
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil || path == root {
			return err
		}
		info, err := os.Lstat(path)
		if err != nil {
			return err
		}
		stat := info.Sys().(*syscall.Stat_t)
		line := fmt.Sprintf("%o %d:%d mtime %d.%09d", stat.Mode, stat.Uid, stat.Gid, stat.Mtim.Sec, stat.Mtim.Nsec)
		switch {
		case info.IsDir():
		case info.Mode()&os.ModeSymlink != 0:
			target, err := os.Readlink(path)
			if err != nil {
				return err
			}
			line += fmt.Sprintf(" links %d -> %s", stat.Nlink, target)
		case info.Mode().IsRegular():
			file, err := os.Open(path)
			if err != nil {
				return err
			}
			sum := sha256.New()
			_, err = io.Copy(sum, file)
			file.Close()
			if err != nil {
				return err
			}
			line += fmt.Sprintf(" links %d size %d %x", stat.Nlink, stat.Size, sum.Sum(nil))
		default:
			line += fmt.Sprintf(" links %d device %x", stat.Nlink, stat.Rdev)
		}
		names := make([]byte, 1<<16)
		n, err := unix.Llistxattr(path, names)
		if err != nil {
			return fmt.Errorf("%s: list attributes: %w", path, err)
		}
		// listed in the order they were set, which containerd does not fix
		listed := strings.Split(strings.TrimSuffix(string(names[:n]), "\x00"), "\x00")
		slices.Sort(listed)
		for _, name := range listed {
			if name == "" {
				continue
			}
			value := make([]byte, 1<<16)
			n, err := unix.Lgetxattr(path, name, value)
			if err != nil {
				return fmt.Errorf("%s: %s: %w", path, name, err)
			}
			line += fmt.Sprintf(" %s=%x", name, value[:n])
		}
		rel, _ := filepath.Rel(root, path)
		entries[rel] = line
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return entries
}

// a layer applied as a stream leaves what containerd's own unpacker leaves
func TestLayers(t *testing.T) {
	for _, ref := range []string{alpine, ubi, python, postgres} {
		t.Run(ref, func(t *testing.T) {
			unpacked := func(how string) map[string]string {
				var entries map[string]string
				t.Run("unpacked "+how, func(t *testing.T) {
					t.Setenv("FIRNFS_LAYERS", how)
					h := newHost(t, "4G", "--sparse")
					image := h.image(t, ref)
					layers, err := image.RootFS(h.ctx)
					if err != nil {
						t.Fatal(err)
					}
					top := identity.ChainID(layers).String()
					mounts, err := h.SnapshotService(firn).View(h.ctx, "look", top)
					if err != nil || len(mounts) != 1 {
						t.Fatalf("view %v: %v", mounts, err)
					}
					entries = listing(t, mounts[0].Source)
				})
				return entries
			}
			streamed, walked := unpacked("streams"), unpacked("files")
			if len(walked) < 100 {
				t.Fatalf("only %d entries", len(walked))
			}
			var differ []string
			for path, want := range walked {
				if got := streamed[path]; got != want {
					differ = append(differ, fmt.Sprintf("%s\n  stream: %s\n  files:  %s", path, got, want))
				}
			}
			for path, got := range streamed {
				if _, both := walked[path]; !both {
					differ = append(differ, fmt.Sprintf("%s\n  stream: %s\n  files:  (absent)", path, got))
				}
			}
			slices.Sort(differ)
			if len(differ) > 0 {
				t.Fatalf("%d of %d entries differ:\n%s", len(differ), len(walked), strings.Join(differ[:min(len(differ), 12)], "\n"))
			}
		})
	}
}
