# Usage

How to build firnfs, make and mount a filesystem, keep one running, work with volumes, run containers on it, and tune a mount.

## Build

```console
$ cargo build --release
```

The binary is `target/release/firnfs`. Running it needs `fusermount3` on `PATH`. Checking the proofs is separate and optional: see [proof.md](proof.md).

## Commands

| Command | What it does |
| --- | --- |
| `firnfs mkfs <image> <size>[K\|M\|G] [--sparse]` | Creates an image holding volume 1, empty |
| `firnfs mkfs <device> [--force]` | The same on a whole block device. Refused without `--force` if there is data at its start |
| `firnfs mount <image> <mountpoint> [options]` | Serves the image until it is unmounted |
| `firnfs fork <mountpoint> <volume> [<new>]` | Makes a volume that starts as a copy of a sealed one, and prints its number |
| `firnfs seal <mountpoint> <volume>` | Makes a volume read-only for good |
| `firnfs drop <mountpoint> <volume>` | Removes a volume. Its forks have to go first |
| `firnfs apply <mountpoint> <volume> < layer.tar` | Unpacks a tar into a volume as an image layer, whiteouts included, without a request per file |
| `firnfs usage <mountpoint> <volume>` | Prints how many files and directories a volume made or changed since it was forked, and the bytes it wrote for them |
| `firnfs check <image or mountpoint>` | Reads every block, compares it with its checksum, and names what is damaged |
| `firnfs upgrade <mountpoint>` | Puts the program that is now where the server was started from in the server's place, without unmounting |
| `firnfs stats <mountpoint>` | Prints how many requests of each kind the mount has served, and the time the server spent in them |
| `firnfs probe <image>` | Measures the device and prints values for the tuning options |

## Volumes

```console
$ firnfs mkfs disk.img 1G
$ firnfs mount disk.img /mnt/firn &
$ ls /mnt/firn
0  1
$ fusermount3 -u /mnt/firn
```

`mount` runs in the foreground, see [A filesystem that is always there](#a-filesystem-that-is-always-there) for the other ways. The mount point is the directory of volumes, each named by its number. `mkfs` makes volume 1, empty and owned by whoever ran it, so `/mnt/firn/1` is where files go on a filesystem that is never forked.

```console
$ firnfs seal /mnt/firn 1
$ firnfs fork /mnt/firn 1
2
$ firnfs fork /mnt/firn 0
3
$ firnfs drop /mnt/firn 2
```

`seal` makes volume 1 read-only for good. A fork of volume 0, which is always empty, is a new empty volume.

These are ioctls on the mount point, open to whoever mounted the filesystem and to root, and durable when they return. A rename from one volume to another fails with `EXDEV`.

```console
$ firnfs fork /mnt/firn 0
4
$ zcat layer.tar.gz | firnfs apply /mnt/firn 4
```

`apply` writes the tar to `/mnt/firn/4.tar`, a write-only file that is not listed, and the server unpacks it as containerd would unpack a layer. It works on a volume nothing has looked into yet, and the volume answers `EBUSY` to everything else until the stream ends. See [design.md](design.md#layers-as-streams).

Mounted by root, the filesystem serves other users and allows setuid files, as a container's root needs, raises the kernel's read-ahead for the mount from 128 KiB to 1 MiB, and lifts the kernel's 1% cap on dirty pages for the mount. If the server itself runs under a memory limit, the cap is a quarter of that limit instead: programs under the same limit could otherwise fill it with dirty pages that the server then has no memory to write back. The limit is read when the mount is made, so set it before. Mounted by anyone else it is `nosuid,nodev` and private to that user.

## A filesystem that is always there

`--volume <n>` puts one volume at the mount point as an ordinary filesystem, without the directory of volumes. `--background` returns once the filesystem is mounted; the server then logs to syslog.

```console
$ firnfs mount /dev/nvme1n1 /srv --volume 1 --background
```

mount(8) and fstab work once the binary is linked where mount looks for helpers. A mount made that way is in the background and shows volume 1 unless `volume=` says otherwise.

```console
$ ln -s /usr/local/bin/firnfs /sbin/mount.fuse.firnfs
$ mount -t fuse.firnfs -o commit-ms=20,noexec /dev/nvme1n1 /srv
```

```
# /etc/fstab
/dev/nvme1n1  /srv  fuse.firnfs  defaults,nofail  0  0
```

As a systemd service, in the foreground, so that systemd sees its messages and its end. It reports readiness (`Type=notify`) when the mount is up.

```
[Service]
Type=notify
ExecStart=/usr/local/bin/firnfs mount /dev/nvme1n1 /srv --volume 1
ExecReload=/usr/local/bin/firnfs upgrade /srv
TimeoutStopSec=60
```

Every option can be given as `--name value` or as `-o name=value`. The usual ones of mount(8), such as `ro`, `noexec`, `nodev` and `noatime`, go to the kernel.

### Upgrading

```console
$ install target/release/firnfs /usr/local/bin/firnfs
$ firnfs upgrade /srv
```

The server becomes the program that is now at the path it was started from. Programs with files open on the mount go on, after a wait of about 25 ms, or 1 ms for every thousand files if there are many. The options are those the filesystem was mounted with.

If it cannot be done the server goes on as it was, and the command says why: the program at the path is of a version that cannot take over, it is gone, it is on the filesystem it would serve, or a volume is taking a tar stream. A new version of the on-disk format needs an unmount in any case.

### Stopping

`umount` writes everything and ends the server. On a block device it returns after the last commit. On an image it returns a moment before, and a mount or a check that follows at once waits for that.

SIGTERM, SIGINT and SIGHUP commit, then detach the mount point. Programs with files open there keep them, and the server ends when the last one is closed. A second signal commits and ends it at once, and those programs lose the filesystem.

Run as root, the server sets its `oom_score_adj` to -1000 unless it was given another. Killed for memory it would take every program on the mount with it.

### Checking

```console
$ firnfs check /srv
volume 1, var/db/table: bytes from 4096, at byte 11542528 of the image, do not match
262144 blocks of 4096 bytes read, 1 damaged
```

A mounted filesystem is checked while it is in use. The exit status is 0 only if nothing is damaged. A check of an image that is not mounted also compares the metadata log with its second copy. What was found damaged at a mount or by a read is said on standard error or in syslog.

### Backups

A sealed volume does not change, so any tool that copies files gets one moment of the filesystem from it. Volumes are the unit of that: what is to be backed up while in use has to be stopped long enough to seal its volume and go on in a fork, a few milliseconds for the two. There is no format for sending a volume to another machine yet.

An image can be copied as a file only while it is not mounted.

## containerd

Run the snapshotter beside a mounted filesystem and name it in containerd's configuration:

```
go build -o firnfs-snapshotter ./snapshotter
firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter -address /run/firnfs-snapshotter.sock

# /etc/containerd/config.toml
[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs-snapshotter.sock"

# The same socket unpacks layers: each goes to its volume as one stream.
[proxy_plugins.firnfs-layers]
  type = "diff"
  address = "/run/firnfs-snapshotter.sock"
[plugins."io.containerd.service.v1.diff-service"]
  default = ["firnfs-layers", "walking"]

# Without this a pull does not unpack into a snapshotter that is a plugin.
[plugins."io.containerd.transfer.v1.local"]
  [[plugins."io.containerd.transfer.v1.local".unpack_config]]
    platform = "linux/amd64"
    snapshotter = "firnfs"
    differ = "firnfs-layers"

ctr images pull --snapshotter firnfs docker.io/library/alpine:latest
ctr run --rm -t --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

Prepare is a fork, Commit is a seal, Remove is a drop, and a snapshot reaches the runtime as a bind mount of its volume's directory. The `firnfs-layers` plugin reads a layer from containerd's content store, at the socket `-containerd` names, and writes it to the volume's `.tar` file ([design.md](design.md#layers-as-streams)). For a snapshot that is not a firnfs volume it declines, and containerd's own unpacker, `walking`, takes over. Leave the plugin out and every layer is unpacked file by file through the mount, which works and is slower. A container's root is then one filesystem with nothing stacked on it, and every container is served from one mount. containerd's snapshotter suite passes.

Set `/sys/module/fuse/parameters/enable_uring` to `Y` before mounting where the kernel has it. Image unpack and databases gain the most, see [performance.md](performance.md#containers).

`snapshotter/containers_test.go` runs containers this way, with containerd 2.4.2 and runc: ordinary file work in Alpine, a set-uid program, several containers of one image, a bind mount over a file in the root, and systemd booted as PID 1 until it reports `running`. CI runs it with sharing on and with `--unshared`. To run it yourself, as root with containerd and runc installed:

```
cargo build -p firnfs
cd snapshotter
go test -tags containers -c -o containers.test .
sudo env FIRNFS=$PWD/../target/debug/firnfs ./containers.test -test.run Containers -test.v
```

Set `FIRNFS_MOUNT_OPTIONS=--unshared` to run it without page sharing. `-test.run Workloads` with a release build of `firnfs` runs the measurements in [performance.md](performance.md#containers) and prints the table. See [limits.md](limits.md#containers) for what does not work yet.

## Mount options

| Option | Effect |
| --- | --- |
| `--volume <n>` | The mount point is volume `n` itself |
| `--background` | Return once mounted, serve from a process of its own, log to syslog |
| `--unshared` | Forks do not share cached pages, and opening a file costs no round trip |
| `--relaxed` | `fsync` returns at once |
| `--io-uring` | Fail unless requests travel over io_uring |
| `--commit-ms <n>` | Commit pending work every `n` milliseconds. Default 50 |
| `--hash-budget <size>` | Data a commit hashes to save a second flush. Default 128K |

### Page sharing

By default forks share the kernel's cached pages for files they have not changed. `--unshared` gives every fork its own inodes. Forks then cache the same file once each, and opening a file costs no round trip. Use it for a filesystem that is not forked, or where [what sharing costs](design.md#what-sharing-costs) gets in the way.

### Durability

- Pending work is committed every 50 ms. `--commit-ms <n>` changes that. This is the server's part: the kernel holds written data for up to 30 seconds first by default, as it does for ext4.
- By default `fsync` commits before it returns.
- With `--relaxed`, `fsync` returns at once. A crash can lose up to one commit interval of acknowledged work. Ordering still holds. This is unsafe for programs that acknowledge something to another machine after `fsync`.

### Writes held by the kernel

A `write` returns once the kernel has the data in its cache. The kernel sends it on in batches: at `fsync`, when the file is closed, or after a few seconds. This is what ext4 does too, and `fsync` means the same as there.

One thing follows for volumes. A volume is sealed as the server has it, and a write the kernel still holds for an open file is refused afterwards. Seal a volume when nothing has files open for writing in it, or run `sync -f <mountpoint>` first.

### io_uring

Requests travel over `/dev/fuse` by default. On Linux 6.14 or later the kernel can deliver them over io_uring, one queue per CPU, and firnfs then answers each request on the core its caller runs on. Its queue threads run in the idle scheduling class, or at nice -10 while other tasks want their cores, when the server has `CAP_SYS_NICE`, as root does. Without it small-file work takes two to four times as long on a machine with idle cores: see [performance.md](performance.md#the-round-trip). The kernel has io_uring for FUSE off by default. To turn it on, as root, before mounting:

```
echo Y > /sys/module/fuse/parameters/enable_uring
```

firnfs uses io_uring when the kernel offers it. If the kernel does not, or a queue cannot be set up, it stays on `/dev/fuse`. With `--io-uring` it fails instead.

### Tuning

Two options depend on what the device costs. `firnfs probe disk.img` measures that and prints values for them. It writes a scratch file beside the image and removes it.

- `--commit-ms <n>`: time between timed commits.
- `--hash-budget <size>`: how much data a commit hashes to save a second flush. Raise it where a flush is slow, as on a drive without power-loss protection. Set it to 0 where a flush is free.

A cost gets an option only if it differs between devices by more than the code can find out or absorb. Everything else is fixed.

## Images and devices

A block device spares the host filesystem between firnfs and the disk. `mkfs` takes all of it, and nothing else can mount or format it while it is mounted. Mounted by root it shows as type `fuseblk.firnfs`, and two things work that a FUSE mount of a file cannot have: `sync` and `syncfs` wait for a commit, and `umount` returns after the last one. It is the better choice for a filesystem that is always there.

An image file is easier to handle. `mkfs` writes every byte of the image once, which took 7 seconds for 4 GiB here. A host filesystem is slow the first time a block of a file is written, and firnfs never overwrites in place, so without this every write would pay that cost. `mkfs --sparse` skips the writing and leaves writes slower.
