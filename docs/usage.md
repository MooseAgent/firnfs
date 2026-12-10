# Usage

## Build and verify

Verification needs Verus `0.2026.12.06.d8ac11a`, which matches the pinned `vstd`. Put `verus` and `cargo-verus` on `PATH`, then:

```
cargo verus verify -p firn-core
cargo build --release
```

A plain `cargo build` erases all proof code.

## Volumes

```
firnfs mkfs disk.img 1G
firnfs mount disk.img /mnt/firn
ls /mnt/firn            # 0  1
fusermount3 -u /mnt/firn
```

`mount` runs in the foreground. It needs `fusermount3` on `PATH`. The mount point is the directory of volumes, each named by its number. `mkfs` makes volume 1, empty and owned by whoever ran it, so `/mnt/firn/1` is where files go on a filesystem that is never forked.

```
firnfs seal /mnt/firn 1          # volume 1 is read-only from here on
firnfs fork /mnt/firn 1          # prints the new volume's number, say 2
firnfs fork /mnt/firn 0          # a new empty volume
firnfs drop /mnt/firn 2
```

These are ioctls on the mount point, open to whoever mounted the filesystem and to root, and durable when they return. A rename from one volume to another fails with `EXDEV`.

Mounted by root, the filesystem serves other users and allows setuid files, as a container's root needs. Mounted by anyone else it is `nosuid,nodev` and private to that user.

## containerd

Run the snapshotter beside a mounted filesystem and name it in containerd's configuration:

```
go build -o firnfs-snapshotter ./snapshotter
firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter -address /run/firnfs-snapshotter.sock

# /etc/containerd/config.toml
[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs-snapshotter.sock"

ctr run --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

Prepare is a fork, Commit is a seal, Remove is a drop, and a snapshot reaches the runtime as a bind mount of its volume's directory. A container's root is then one filesystem with nothing stacked on it, and every container is served from one mount. containerd's snapshotter suite passes. Here containerd 2.4.2 imported and unpacked an Alpine image through it and the result matched a plain extraction. Running a container on it has not been tried here.

## Image files

`mkfs` writes every byte of the image once, which took 7 seconds for 4 GiB here. A host filesystem is slow the first time a block of a file is written, and firnfs never overwrites in place, so without this every write would pay that cost. `mkfs --sparse` skips the writing.

## io_uring

Requests travel over `/dev/fuse` by default. On Linux 6.14 or later the kernel can deliver them over io_uring, one queue per CPU, and firnfs then answers each request on the core its caller runs on. This is off in the kernel by default. To turn it on, as root, before mounting:

```
echo Y > /sys/module/fuse/parameters/enable_uring
```

If the kernel does not offer it, or a queue cannot be set up, firnfs stays on `/dev/fuse`.

## Page sharing

`--unshared` gives every fork its own inodes. Forks then cache the same file once each, and opening a file costs no round trip. Use it for a filesystem that is not forked, or where [what sharing costs](design.md#sharing-between-forks) gets in the way.

## Durability

- Pending work is committed every 50 ms. `--commit-ms <n>` changes that.
- By default `fsync` commits before it returns.
- With `--relaxed`, `fsync` returns at once. A crash can lose up to one commit interval of acknowledged work. Ordering still holds. This is unsafe for programs that acknowledge something to another machine after `fsync`.

## Tuning

Two options depend on what the device costs, and `firnfs probe disk.img` measures that and prints values for them. It writes a scratch file beside the image and removes it.

- `--commit-ms <n>`: time between timed commits.
- `--hash-budget <size>`: how much data a commit hashes to save a second flush. Raise it where a flush is slow, as on a drive without power-loss protection. Set it to 0 where a flush is free.

A cost gets an option only if it differs between devices by more than the code can find out or absorb. Everything else is fixed.
