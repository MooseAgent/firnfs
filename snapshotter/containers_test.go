//go:build containers

// real containers via containerd and runc. needs root, network
package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/containerd/containerd/v2/pkg/oci"
	"github.com/opencontainers/runtime-spec/specs-go"
)

func TestContainers(t *testing.T) {
	h := newHost(t, "4G", "--sparse")
	image, full := h.image(t, alpine), h.image(t, ubi)

	t.Run("layers arrive as streams, not file by file", func(t *testing.T) {
		if made := h.served(t)["create"][0]; made != 0 && os.Getenv("FIRNFS_LAYERS") != "files" {
			t.Fatalf("unpack created %v files by request", made)
		}
	})

	t.Run("a container's root is a firnfs volume", func(t *testing.T) {
		if got := h.start(t, "hello", image, idle).must(0, "grep ' / ' /proc/mounts"); !strings.Contains(got, "fuse.firnfs") {
			t.Fatal(got)
		}
	})

	t.Run("ordinary work", func(t *testing.T) {
		b := h.start(t, "work", image, idle)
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
		// busybox drops set-id itself: coreutils as `id`
		b := h.start(t, "setid", full, idle, oci.WithNewPrivileges)
		b.must(0, "cp /usr/bin/coreutils /id; chmod 4777 /id")
		if out, code := b.sh(1000, "echo x >> /id"); code == 0 {
			t.Fatalf("a user wrote to a set-id file: %s", out)
		}
		b.must(0, `test "$(sha256sum < /id)" = "$(sha256sum < /usr/bin/coreutils)"; test -u /id`)
		if got := b.must(1000, "/id -u"); got != "0" {
			t.Fatalf("set-id file ran as %s", got)
		}
		b.must(0, "chown 1000 /id; ! test -u /id")
	})

	t.Run("containers of one image do not see each other", func(t *testing.T) {
		one, two := h.start(t, "one", image, idle), h.start(t, "two", image, idle)
		one.must(0, "echo one > /mark; echo changed > /etc/alpine-release; rm /etc/hostname")
		two.must(0, "! test -e /mark; grep -q '^3' /etc/alpine-release; test -e /etc/hostname")
		h.start(t, "three", image, idle).must(0, "! test -e /mark; grep -q '^3' /etc/alpine-release")
	})

	t.Run("a mount over a file in the root stays", func(t *testing.T) {
		hosts := filepath.Join(t.TempDir(), "hosts")
		if err := os.WriteFile(hosts, []byte("bound\n"), 0644); err != nil {
			t.Fatal(err)
		}
		bind := specs.Mount{Destination: "/etc/hosts", Type: "bind", Source: hosts, Options: []string{"rbind", "ro"}}
		b := h.start(t, "bound", image, idle, oci.WithMounts([]specs.Mount{bind}))
		b.must(0, "grep -q bound /etc/hosts; echo x >> /etc/passwd; echo y > /etc/new; grep -q bound /etc/hosts")
		// new kernel inode: kernel drops the mount on the old
		if err := os.WriteFile(filepath.Join(h.root(t, "bound"), "etc/hosts"), []byte("from outside\n"), 0644); err != nil {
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

	t.Run("an upgrade of the server goes unnoticed", func(t *testing.T) {
		b := h.start(t, "stays", image, idle)
		b.must(0, "echo 'echo $$ > /pid; i=0; while echo $i; do i=$((i+1)); done' > /count; setsid sh /count > /counted 2> /failed < /dev/null &")
		for range 5 {
			h.upgrade(t)
			time.Sleep(200 * time.Millisecond)
		}
		b.must(0, "kill $(cat /pid); ! test -s /failed; seq 0 $(($(wc -l < /counted) - 1)) | cmp - /counted")
	})

	t.Run("a removed container's volume is dropped", func(t *testing.T) {
		var volume string
		t.Run("while it runs", func(t *testing.T) {
			h.start(t, "gone", image, idle)
			volume = filepath.Base(h.root(t, "gone"))
			if !slices.Contains(h.volumes(t), volume) {
				t.Fatalf("volume %s is not in %v", volume, h.volumes(t))
			}
		})
		// containerd removes snapshots in background
		for deadline := time.Now().Add(30 * time.Second); slices.Contains(h.volumes(t), volume); time.Sleep(100 * time.Millisecond) {
			if time.Now().After(deadline) {
				t.Fatalf("volume %s is still in %v", volume, h.volumes(t))
			}
		}
	})

	t.Run("systemd boots", func(t *testing.T) {
		tmpfs := func(at string) specs.Mount {
			return specs.Mount{Destination: at, Type: "tmpfs", Source: "tmpfs"}
		}
		b := h.start(t, "init", full, []string{"/sbin/init"},
			oci.WithPrivileged, oci.WithAllDevicesAllowed, oci.WithEnv([]string{"container=oci"}),
			oci.WithMounts([]specs.Mount{tmpfs("/run"), tmpfs("/tmp")}))
		// image's dnf timer needs network: not counted
		const settle = "systemctl stop dnf-makecache.timer; systemctl reset-failed dnf-makecache.service 2> /dev/null; systemctl is-system-running"
		var state string
		for deadline := time.Now().Add(time.Minute); state != "running" && time.Now().Before(deadline); time.Sleep(time.Second) {
			state, _ = b.sh(0, settle)
			state = strings.TrimSpace(state)
		}
		if state != "running" {
			failed, _ := b.sh(0, "systemctl --failed --no-pager; journalctl -b --no-pager | tail -40")
			t.Fatalf("systemd is %s:\n%s", state, failed)
		}
		// tmpfiles chmods via O_PATH fd: refused on shared inherited files
		b.must(0, "echo 'z /etc/services 0640 root root' > /etc/tmpfiles.d/test.conf")
		out, code := b.sh(0, "systemd-tmpfiles --create /etc/tmpfiles.d/test.conf; stat -c %a /etc/services")
		switch want := !h.shared; {
		case want && (code != 0 || !strings.Contains(out, "640")):
			t.Fatalf("tmpfiles: exit %d: %s", code, out)
		case !want && !strings.Contains(out, "Stale file handle"):
			t.Fatalf("tmpfiles now works with sharing on, so docs/limits.md is out of date: %s", out)
		}
		b.must(0, "chmod 600 /etc/services; test $(stat -c %a /etc/services) = 600")
		h.upgrade(t)
		if state := b.must(0, "systemctl is-system-running"); state != "running" {
			t.Fatalf("after an upgrade of the server systemd is %s", state)
		}
	})
}
