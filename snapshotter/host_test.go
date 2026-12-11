//go:build containers

package main

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	containerd "github.com/containerd/containerd/v2/client"
	"github.com/containerd/containerd/v2/core/leases"
	"github.com/containerd/containerd/v2/pkg/cio"
	"github.com/containerd/containerd/v2/pkg/oci"
	"github.com/opencontainers/runtime-spec/specs-go"
)

// Images, pinned by digest so a run today and a run next year test the
// same bytes. Neither registry limits anonymous pulls the way Docker Hub
// does.
const (
	alpine   = "mirror.gcr.io/library/alpine:3.21@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab"
	ubi      = "registry.access.redhat.com/ubi9/ubi-init:9.5@sha256:160795f727e67af20bee57eae01381c1dc55870d4e64fdf3388e4c69e3ff5461"
	python   = "mirror.gcr.io/library/python:3.13-slim@sha256:168d3a5d10f2152f8e8d77b6843ac82c22a846cfefeef7afdf9aa630404e82a7"
	postgres = "mirror.gcr.io/library/postgres:17@sha256:97fb53376be3e4fb1a8a61421daa69dcc3bf2fa39bda3259f5245f9a455af1a9"
)

// The snapshotters a host has: ours, and the one containerd uses unless
// told otherwise, to compare against.
const (
	firn    = "firnfs"
	overlay = "overlayfs"
)

// host is a firnfs mount with the snapshotter and a containerd of its own,
// set up the way docs/usage.md says.
type host struct {
	*containerd.Client
	ctx    context.Context
	mount  string
	server *os.Process
	shared bool
}

func newHost(t *testing.T, mkfs ...string) *host {
	if os.Getuid() != 0 {
		t.Fatal("needs root")
	}
	root := t.TempDir()
	mount, server, unmount, err := mounted(root, mkfs...)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { unmount() })

	service, err := listen(filepath.Join(root, "snapshotter.sock"), filepath.Join(root, "names"), mount)
	if err != nil {
		t.Fatal(err)
	}
	go service.Serve()
	t.Cleanup(func() { service.Close() })

	config, socket := filepath.Join(root, "containerd.toml"), filepath.Join(root, "containerd.sock")
	text := fmt.Sprintf(`version = 3
root = %q
state = %q
[grpc]
  address = %q
[proxy_plugins.firnfs]
  type = "snapshot"
  address = %q
[plugins."io.containerd.transfer.v1.local"]
  [[plugins."io.containerd.transfer.v1.local".unpack_config]]
    platform = "linux/%s"
    snapshotter = "firnfs"
`, filepath.Join(root, "root"), filepath.Join(root, "state"), socket, filepath.Join(root, "snapshotter.sock"), runtime.GOARCH)
	if err := os.WriteFile(config, []byte(text), 0644); err != nil {
		t.Fatal(err)
	}
	var log bytes.Buffer
	daemon := exec.Command("containerd", "-c", config)
	daemon.Stdout, daemon.Stderr = &log, &log
	if err := daemon.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		daemon.Process.Signal(os.Interrupt)
		daemon.Wait()
		if t.Failed() {
			t.Logf("containerd:\n%s", log.String())
		}
	})

	client, err := containerd.New(socket, containerd.WithDefaultNamespace("firnfs"), containerd.WithTimeout(30*time.Second))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { client.Close() })
	ctx := context.Background()
	for deadline := time.Now().Add(30 * time.Second); ; time.Sleep(100 * time.Millisecond) {
		if up, _ := client.IsServing(ctx); up {
			break
		}
		if time.Now().After(deadline) {
			t.Fatal("containerd did not come up")
		}
	}
	// Snapshots the tests make by hand live as long as the host.
	ctx, release, err := client.WithLease(ctx, leases.WithRandomID())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { release(context.Background()) })
	shared := !strings.Contains(os.Getenv("FIRNFS_MOUNT_OPTIONS"), "--unshared")
	return &host{client, ctx, mount, server, shared}
}

// fetch downloads an image without unpacking it.
func (h *host) fetch(t *testing.T, ref string) containerd.Image {
	t.Helper()
	image, err := h.Pull(h.ctx, ref, containerd.WithPlatform(""))
	if err != nil {
		t.Fatalf("pull %s: %v", ref, err)
	}
	return image
}

// image downloads an image and unpacks it into volumes.
func (h *host) image(t *testing.T, ref string) containerd.Image {
	t.Helper()
	image := h.fetch(t, ref)
	if err := image.Unpack(h.ctx, firn); err != nil {
		t.Fatalf("unpack %s: %v", ref, err)
	}
	return image
}

// root is where the host sees the root of container id.
func (h *host) root(t *testing.T, id string) string {
	t.Helper()
	mounts, err := h.SnapshotService(firn).Mounts(h.ctx, id)
	if err != nil || len(mounts) != 1 {
		t.Fatalf("%s: mounts %v: %v", id, mounts, err)
	}
	return mounts[0].Source
}

// volumes are the numbers the mount point lists.
func (h *host) volumes(t *testing.T) []string {
	t.Helper()
	entries, err := os.ReadDir(h.mount)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return names
}

// box is a running container. What its first process prints is dropped.
type box struct {
	h    *host
	t    *testing.T
	id   string
	task containerd.Task
}

// on says where a container's root comes from: a snapshotter, and an
// image or a snapshot to start as a copy of.
type on struct {
	snapshotter string
	image       containerd.Image
	snapshot    string
}

var idle = []string{"sleep", "1000000"}

// start runs args in a new container on firnfs, made from image. The
// container is removed, with its volume, when the test ends.
func (h *host) start(t *testing.T, id string, image containerd.Image, args []string, opts ...oci.SpecOpts) *box {
	t.Helper()
	return h.startOn(t, on{firn, image, ""}, id, args, opts...)
}

func (h *host) startOn(t *testing.T, from on, id string, args []string, opts ...oci.SpecOpts) *box {
	t.Helper()
	root := containerd.WithNewSnapshot(id, from.image)
	if from.snapshot != "" {
		if _, err := h.SnapshotService(from.snapshotter).Prepare(h.ctx, id, from.snapshot); err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		root = containerd.WithSnapshot(id)
	}
	spec := append([]oci.SpecOpts{oci.WithImageConfig(from.image), oci.WithProcessArgs(args...)}, opts...)
	container, err := h.NewContainer(h.ctx, id,
		containerd.WithSnapshotter(from.snapshotter), root, containerd.WithNewSpec(spec...))
	if err != nil {
		t.Fatalf("%s: %v", id, err)
	}
	b := &box{h: h, t: t, id: id}
	t.Cleanup(func() {
		if b.task != nil {
			if _, err := b.task.Delete(h.ctx, containerd.WithProcessKill); err != nil {
				t.Errorf("%s: %v", id, err)
			}
		}
		if err := container.Delete(h.ctx, containerd.WithSnapshotCleanup); err != nil {
			t.Errorf("%s: %v", id, err)
		}
	})
	task, err := container.NewTask(h.ctx, cio.NullIO)
	if err != nil {
		t.Fatalf("%s: %v", id, err)
	}
	b.task = task
	if err := task.Start(h.ctx); err != nil {
		t.Fatalf("%s: %v", id, err)
	}
	return b
}

// stop ends the container and leaves its root as snapshot id.
func (b *box) stop() {
	b.t.Helper()
	if _, err := b.task.Delete(b.h.ctx, containerd.WithProcessKill); err != nil {
		b.t.Fatalf("%s: %v", b.id, err)
	}
	b.task = nil
}

var scripts atomic.Uint64

// sh runs a shell script in the container, as uid if it is not zero, and
// returns what it printed and how it exited.
func (b *box) sh(uid uint32, script string) (string, uint32) {
	b.t.Helper()
	h, t := b.h, b.t
	spec, err := b.task.Spec(h.ctx)
	if err != nil {
		t.Fatal(err)
	}
	process := *spec.Process
	process.Args = []string{"sh", "-c", script}
	process.User = specs.User{UID: uid, GID: uid}
	process.Terminal = false
	// The shim writes the output to a file. Read through pipes, what a
	// short script prints can be lost.
	id := fmt.Sprintf("sh%d", scripts.Add(1))
	printed := filepath.Join(t.TempDir(), id)
	run, err := b.task.Exec(h.ctx, id, &process, cio.LogFile(printed))
	if err != nil {
		t.Fatal(err)
	}
	exit, err := run.Wait(h.ctx)
	if err == nil {
		err = run.Start(h.ctx)
	}
	if err != nil {
		t.Fatal(err)
	}
	var status containerd.ExitStatus
	select {
	case status = <-exit:
	case <-time.After(10 * time.Minute):
		t.Fatalf("%s: script did not finish:\n%s", b.id, script)
	}
	// The shim has written everything once the process is deleted.
	if _, err := run.Delete(h.ctx); err != nil {
		t.Fatal(err)
	}
	out, err := os.ReadFile(printed)
	if err != nil {
		t.Fatal(err)
	}
	return string(out), status.ExitCode()
}

// must runs a script that has to succeed and returns what it printed.
func (b *box) must(uid uint32, script string) string {
	b.t.Helper()
	out, code := b.sh(uid, "set -e\n"+script)
	if code != 0 {
		b.t.Fatalf("%s: exit %d from:\n%s\n%s", b.id, code, script, out)
	}
	return strings.TrimSpace(out)
}
