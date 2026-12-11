//go:build containers

// Containers run on firnfs, through containerd and runc as a host would
// run them. Needs root, the network, and containerd and runc on PATH:
//
//	go test -tags containers -run Containers .
package main

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	containerd "github.com/containerd/containerd/v2/client"
	"github.com/containerd/containerd/v2/pkg/cio"
	"github.com/containerd/containerd/v2/pkg/oci"
	"github.com/opencontainers/runtime-spec/specs-go"
)

const (
	// A small image for most tests, and one with systemd and coreutils.
	// Pinned by digest, so a run today and a run next year test the same
	// bytes. Neither registry limits anonymous pulls the way Docker Hub does.
	alpine = "mirror.gcr.io/library/alpine:3.21@sha256:bc21487101ae47172509130ee1092cc273a831968d64b617776d1f69c81e42ab"
	ubi    = "registry.access.redhat.com/ubi9/ubi-init:9.5@sha256:160795f727e67af20bee57eae01381c1dc55870d4e64fdf3388e4c69e3ff5461"

	name = "firnfs"
)

// host is a firnfs mount with the snapshotter and a containerd of its own.
type host struct {
	*containerd.Client
	t       *testing.T
	ctx     context.Context
	mount   string
	shared  bool
	scripts int
}

func newHost(t *testing.T) *host {
	root := t.TempDir()
	mount, unmount, err := mounted(root, "4G")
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

	// The configuration docs/usage.md gives, with paths of our own.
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
	shared := !strings.Contains(os.Getenv("FIRNFS_MOUNT_OPTIONS"), "--unshared")
	return &host{Client: client, t: t, ctx: ctx, mount: mount, shared: shared}
}

// image pulls ref and unpacks it into volumes.
func (h *host) image(ref string) containerd.Image {
	h.t.Helper()
	image, err := h.Pull(h.ctx, ref, containerd.WithPullUnpack, containerd.WithPullSnapshotter(name))
	if err != nil {
		h.t.Fatalf("pull %s: %v", ref, err)
	}
	return image
}

// box is a running container. What its first process prints is dropped.
type box struct {
	h    *host
	id   string
	task containerd.Task
}

// start runs args in a new container made from image. The container is
// removed, with its volume, when the test ends.
func (h *host) start(id string, image containerd.Image, args []string, opts ...oci.SpecOpts) *box {
	h.t.Helper()
	spec := append([]oci.SpecOpts{oci.WithImageConfig(image), oci.WithProcessArgs(args...)}, opts...)
	container, err := h.NewContainer(h.ctx, id,
		containerd.WithSnapshotter(name),
		containerd.WithNewSnapshot(id, image),
		containerd.WithNewSpec(spec...))
	if err != nil {
		h.t.Fatalf("%s: %v", id, err)
	}
	t := h.t
	t.Cleanup(func() {
		if err := container.Delete(h.ctx, containerd.WithSnapshotCleanup); err != nil {
			t.Errorf("%s: %v", id, err)
		}
	})
	task, err := container.NewTask(h.ctx, cio.NullIO)
	if err != nil {
		h.t.Fatalf("%s: %v", id, err)
	}
	t.Cleanup(func() {
		if _, err := task.Delete(h.ctx, containerd.WithProcessKill); err != nil {
			t.Errorf("%s: %v", id, err)
		}
	})
	if err := task.Start(h.ctx); err != nil {
		h.t.Fatalf("%s: %v", id, err)
	}
	return &box{h, id, task}
}

// sh runs a shell script in the container, as uid if it is not zero, and
// returns what it printed and how it exited.
func (b *box) sh(uid uint32, script string) (string, uint32) {
	b.h.t.Helper()
	h := b.h
	spec, err := b.task.Spec(h.ctx)
	if err != nil {
		h.t.Fatal(err)
	}
	process := *spec.Process
	process.Args = []string{"sh", "-c", script}
	process.User = specs.User{UID: uid, GID: uid}
	process.Terminal = false
	// The shim writes the output to a file. Read through pipes, what a
	// short script prints can be lost.
	h.scripts++
	id := fmt.Sprintf("%s-%d", b.id, h.scripts)
	printed := filepath.Join(h.t.TempDir(), id)
	run, err := b.task.Exec(h.ctx, id, &process, cio.LogFile(printed))
	if err != nil {
		h.t.Fatal(err)
	}
	exit, err := run.Wait(h.ctx)
	if err == nil {
		err = run.Start(h.ctx)
	}
	if err != nil {
		h.t.Fatal(err)
	}
	var status containerd.ExitStatus
	select {
	case status = <-exit:
	case <-time.After(2 * time.Minute):
		h.t.Fatalf("%s: script did not finish:\n%s", b.id, script)
	}
	// The shim has written everything once the process is deleted.
	if _, err := run.Delete(h.ctx); err != nil {
		h.t.Fatal(err)
	}
	out, err := os.ReadFile(printed)
	if err != nil {
		h.t.Fatal(err)
	}
	return string(out), status.ExitCode()
}

// must runs a script that has to succeed and returns what it printed.
func (b *box) must(uid uint32, script string) string {
	b.h.t.Helper()
	out, code := b.sh(uid, "set -e\n"+script)
	if code != 0 {
		b.h.t.Fatalf("%s: exit %d from:\n%s\n%s", b.id, code, script, out)
	}
	return strings.TrimSpace(out)
}

// root is where the host sees the root of container id.
func (h *host) root(id string) string {
	h.t.Helper()
	mounts, err := h.SnapshotService(name).Mounts(h.ctx, id)
	if err != nil || len(mounts) != 1 {
		h.t.Fatalf("%s: mounts %v: %v", id, mounts, err)
	}
	return mounts[0].Source
}

// volumes are the numbers the mount point lists.
func (h *host) volumes() []string {
	entries, err := os.ReadDir(h.mount)
	if err != nil {
		h.t.Fatal(err)
	}
	var names []string
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return names
}

var idle = []string{"sleep", "1000000"}

func TestContainers(t *testing.T) {
	if os.Getuid() != 0 {
		t.Fatal("needs root")
	}
	h := newHost(t)
	image, full := h.image(alpine), h.image(ubi)

	t.Run("a container's root is a firnfs volume", func(t *testing.T) {
		h.t = t
		if got := h.start("hello", image, idle).must(0, "grep ' / ' /proc/mounts"); !strings.Contains(got, "fuse.firnfs") {
			t.Fatal(got)
		}
	})

	t.Run("ordinary work", func(t *testing.T) {
		h.t = t
		b := h.start("work", image, idle)
		b.must(0, `
			echo data > /root/f && test "$(cat /root/f)" = data
			echo more >> /etc/passwd && tail -1 /etc/passwd | grep -q more
			ln /etc/alpine-release /root/release && cmp /etc/alpine-release /root/release
			ln -s release /root/link && test "$(readlink /root/link)" = release
			mkfifo /tmp/pipe && test -p /tmp/pipe
			mknod /tmp/null c 1 3 && test -c /tmp/null
			mkdir -p /a/b/c && mv /a/b /a/d && test -d /a/d/c && rm -r /a
			dd if=/dev/zero of=/big bs=1M count=64 2>/dev/null && test "$(stat -c %s /big)" = 67108864
			rm /big`)
		if got := b.must(1000, "id -u; touch /tmp/mine; ls /root 2>&1 || true"); !strings.HasPrefix(got, "1000") || !strings.Contains(got, "denied") {
			t.Fatalf("as a user: %s", got)
		}
	})

	t.Run("a set-id file keeps its bytes from a plain caller", func(t *testing.T) {
		h.t = t
		// busybox gives up the owner's identity by itself. coreutils, run
		// under the name id, reports what the kernel gave it, which is
		// nothing unless the container may gain privileges.
		b := h.start("setid", full, idle, oci.WithNewPrivileges)
		b.must(0, "cp /usr/bin/coreutils /id; chmod 4777 /id")
		if out, code := b.sh(1000, "echo x >> /id"); code == 0 {
			t.Fatalf("a user wrote to a set-id file: %s", out)
		}
		b.must(0, `test "$(sha256sum < /id)" = "$(sha256sum < /usr/bin/coreutils)"; test -u /id`)
		// What runs with the owner's identity is what the owner left.
		if got := b.must(1000, "/id -u"); got != "0" {
			t.Fatalf("set-id file ran as %s", got)
		}
		b.must(0, "chown 1000 /id; ! test -u /id")
	})

	t.Run("containers of one image do not see each other", func(t *testing.T) {
		h.t = t
		one, two := h.start("one", image, idle), h.start("two", image, idle)
		one.must(0, "echo one > /mark; echo changed > /etc/alpine-release; rm /etc/hostname")
		two.must(0, "! test -e /mark; grep -q '^3' /etc/alpine-release; test -e /etc/hostname")
		h.start("three", image, idle).must(0, "! test -e /mark; grep -q '^3' /etc/alpine-release")
	})

	t.Run("a mount over a file in the root stays", func(t *testing.T) {
		h.t = t
		hosts := filepath.Join(t.TempDir(), "hosts")
		if err := os.WriteFile(hosts, []byte("bound\n"), 0644); err != nil {
			t.Fatal(err)
		}
		bind := specs.Mount{Destination: "/etc/hosts", Type: "bind", Source: hosts, Options: []string{"rbind", "ro"}}
		b := h.start("bound", image, idle, oci.WithMounts([]specs.Mount{bind}))
		b.must(0, "grep -q bound /etc/hosts; echo x >> /etc/passwd; echo y > /etc/new; grep -q bound /etc/hosts")
		// A write from outside to the file under the mount. With sharing
		// on the fork gets a file of its own under a new kernel inode,
		// and the kernel drops what was mounted on the old one.
		if err := os.WriteFile(filepath.Join(h.root("bound"), "etc/hosts"), []byte("from outside\n"), 0644); err != nil {
			t.Fatal(err)
		}
		got := b.must(0, "cat /etc/hosts")
		switch want := !h.shared; {
		case want && got != "bound":
			t.Fatalf("the mount is gone: %s", got)
		case !want && got == "bound":
			t.Fatal("the mount now stays with sharing on, so docs/limits.md is out of date")
		}
	})

	t.Run("a removed container's volume is dropped", func(t *testing.T) {
		var volume string
		t.Run("while it runs", func(t *testing.T) {
			h.t = t
			h.start("gone", image, idle)
			volume = filepath.Base(h.root("gone"))
			if !slices.Contains(h.volumes(), volume) {
				t.Fatalf("volume %s is not in %v", volume, h.volumes())
			}
		})
		// containerd removes snapshots in the background.
		h.t = t
		for deadline := time.Now().Add(30 * time.Second); slices.Contains(h.volumes(), volume); time.Sleep(100 * time.Millisecond) {
			if time.Now().After(deadline) {
				t.Fatalf("volume %s is still in %v", volume, h.volumes())
			}
		}
	})

	t.Run("systemd boots", func(t *testing.T) {
		h.t = t
		tmpfs := func(at string) specs.Mount {
			return specs.Mount{Destination: at, Type: "tmpfs", Source: "tmpfs"}
		}
		b := h.start("init", full, []string{"/sbin/init"},
			oci.WithPrivileged, oci.WithAllDevicesAllowed, oci.WithEnv([]string{"container=oci"}),
			oci.WithMounts([]specs.Mount{tmpfs("/run"), tmpfs("/tmp")}))
		var state string
		for deadline := time.Now().Add(time.Minute); state != "running" && time.Now().Before(deadline); time.Sleep(time.Second) {
			state, _ = b.sh(0, "systemctl is-system-running")
			state = strings.TrimSpace(state)
		}
		if state != "running" {
			failed, _ := b.sh(0, "systemctl --failed --no-pager; journalctl -b --no-pager | tail -40")
			t.Fatalf("systemd is %s:\n%s", state, failed)
		}
		// systemd changes modes through descriptors opened with O_PATH.
		// On a file the fork shares with its image that cannot be told
		// from a change in any other fork, and is refused.
		b.must(0, "echo 'z /etc/services 0640 root root' > /etc/tmpfiles.d/test.conf")
		out, code := b.sh(0, "systemd-tmpfiles --create /etc/tmpfiles.d/test.conf; stat -c %a /etc/services")
		switch want := !h.shared; {
		case want && (code != 0 || !strings.Contains(out, "640")):
			t.Fatalf("tmpfiles: exit %d: %s", code, out)
		case !want && !strings.Contains(out, "Stale file handle"):
			t.Fatalf("tmpfiles now works with sharing on, so docs/limits.md is out of date: %s", out)
		}
		b.must(0, "chmod 600 /etc/services; test $(stat -c %a /etc/services) = 600")
	})
}
