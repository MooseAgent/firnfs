# firnfs

A Linux filesystem whose volumes fork in microseconds and share everything until they differ. Its core is proved correct with [Verus](https://github.com/verus-lang/verus), crash recovery included.

It is early. It runs through FUSE and passes the tests described below, and it has not held anyone's real data yet. Keep a copy of anything you put on it. The on-disk format still changes between versions.

## What it does

### A fork costs what it changes

One device holds many volumes. Seal a volume and it is read-only for good. Fork a sealed volume and you get a new writable volume with the same contents.

A fork copies nothing. Forking a volume of 30,000 files took 75 microseconds here, made durable, and 1,000 such forks added no memory we could measure. A write in a fork copies one 8 KiB piece of the file's block map and none of its data: the first 4 KiB write into an inherited 4 GiB file took about 0.3 milliseconds.

Forks also share the kernel's page cache. A file that no fork has changed is cached once, however many forks read it.

### A crash leaves a state that existed

After a crash or a `kill -9`, the filesystem comes back to a state it passed through. Recent work may be lost. What survives is never a mix of operations that did not exist together.

- Every operation is atomic, multi-block writes included.
- Write-then-rename is safe without `fsync`, and nobody has to `fsync` a directory.
- All volumes recover to the same moment, so a fork and the volume it came from never disagree about when the crash happened.

### The core is proved

The core is a Rust library checked by Verus against a short model of what a filesystem does. `cargo verus verify -p firn-core` proves, with no `assume` or `admit` in the crate:

- A sealed volume never changes, and a file a fork inherited and has not changed is, byte for byte, the file its owner has.
- Every operation does what the model says: the same new state on success, the same error and an unchanged state on failure. File contents are part of this.
- A commit is atomic under every crash the device model allows, and recovery returns the committed history.
- A write or a truncation at any offset does what `pwrite` and `ftruncate` do.
- The log decodes to what was encoded.

The proof stops at the library's edge. The FUSE layer that turns kernel requests into operations is ordinary tested code. The device model and the assumption that BLAKE3 has no collisions are trusted. [docs/proof.md](docs/proof.md) lists everything proved, trusted and unproved.

## What it is for

### Containers

An image layer is a sealed volume and a container is a fork of one. A containerd snapshotter is included: Prepare is a fork, Commit a seal, Remove a drop.

A container's root is then one filesystem with nothing stacked on it. A lookup costs the same whatever the number of layers. The first write to a large file copies a piece of its block map, where overlayfs copies the whole file up. Containers from one image share its cached pages. After a crash, an image and its containers are at one moment.

How far this has been taken: containerd's snapshotter test suite passes, and containerd 2.4.2 unpacked an Alpine image through it that matched a plain extraction. No container has been run on it yet, and nothing has been measured against overlayfs.

### Workspaces to throw away

Prepare a tree once, such as a checkout with its dependencies, a test fixture or a database directory. Seal it, then give every CI job, test or agent its own fork. Each starts from the same state in microseconds, cannot disturb the others, and is dropped when it is done.

`git`, `cargo`, SQLite in WAL mode, shared writable mappings, file locks and `tar` were run on a volume and on a fork of it, and all passed.

### Snapshots of a working tree

Seal a volume and carry on in a fork of it. The sealed volume stays as it was and can be forked again later. The working tree moves to the fork's directory when you do this.

### What it is not for yet

- Work where metadata speed matters. Through FUSE, creating and removing files is several times slower than on ext4.
- Trees whose metadata does not fit in memory. A file costs about 575 bytes, and 16 more per 4 KiB of data.
- Data with no other copy.

## Try it

You need Linux, Rust and `fusermount3`. The build leaves the binary at `target/release/firnfs`.

```
cargo build --release
firnfs mkfs disk.img 4G
firnfs mount disk.img /mnt/firn      # stays in the foreground
```

The mount point is the directory of volumes, each named by its number. `mkfs` makes volume 1. In another terminal:

```
cp -a ~/project /mnt/firn/1/
firnfs seal /mnt/firn 1              # volume 1 is read-only from here on
firnfs fork /mnt/firn 1              # prints 2
firnfs fork /mnt/firn 1              # prints 3
echo draft > /mnt/firn/2/project/notes
ls /mnt/firn/3/project/notes         # no such file
firnfs drop /mnt/firn 3
fusermount3 -u /mnt/firn
```

With containerd, run the snapshotter beside the mount and name it in `/etc/containerd/config.toml`:

```
go build -o firnfs-snapshotter ./snapshotter
firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter -address /run/firnfs-snapshotter.sock

[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs-snapshotter.sock"

ctr run --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

[docs/usage.md](docs/usage.md) has the options: durability, io_uring, tuning, and mounting without page sharing.

## Numbers

From one 2-core cloud VM, where runs vary by up to a factor of two. [docs/performance.md](docs/performance.md) has the rest and how each was measured.

| Measure | firnfs | ext4 |
| --- | --- | --- |
| Fork a volume of 30,000 files, durable | 75 µs | |
| Mount with 1,000 forks of it | 0.14 s | |
| First 4 KiB write to an inherited 4 GiB file | 0.3 ms | |
| Copy `/usr` in (7.1 GiB, 166,656 entries), then `sync` | 38 to 41 s | 25 to 29 s |
| Write 1 GiB, then `fsync` | 910 to 1,510 MiB/s | 1,060 to 2,070 MiB/s |
| Append 512 bytes, then `fsync` | 8,700 to 9,300 /s | 5,500 to 11,700 /s |
| Create a 4 KiB file | 12,600 to 13,900 /s | 96,000 to 107,000 /s |
| Open and read a 4 KiB file | 113,000 to 132,000 /s | 382,000 to 450,000 /s |

Every entry of the `/usr` copy matched the ext4 copy in type, mode, owner, size, mtime, links, extended attributes and content, before and after a remount.

## What sharing the page cache costs

The kernel caches pages per inode, so forks share pages only if they share inodes. firnfs gives an unchanged file one inode in every fork, and gives a fork its own inode for a file on the first change. The kernel was not built for that, and it shows in a few places:

- Opening a file costs one more round trip to the server. This is the difference in the last row above.
- A descriptor opened before a file's first change in its fork keeps reading the file as it was.
- `fchmod` and similar calls on a read-only or `O_PATH` descriptor fail with `ESTALE` on a file the fork has not changed yet. systemd does this. The same calls by path work.
- Two forks that lock an unchanged file through read-only descriptors lock each other.

`firnfs mount --unshared` gives every fork its own inodes and has none of these. Forks then cache the same file once each. [docs/design.md](docs/design.md#sharing-between-forks) explains the mechanism.

## Limits

The ones most likely to matter. [docs/limits.md](docs/limits.md) has all of them, with the differences from POSIX.

- Metadata is held in memory and a mount replays a log of it. Copying `/usr` in left the server at 335 MiB, and mounting it again took 1.1 seconds.
- One lock orders all changes on all volumes. A busy fork slows the others.
- `fsync` on any file commits every pending operation of every volume.
- There is one copy of the metadata. An unreadable sector in the log can lose every volume.
- If the server process dies, everything mounted from it goes with it until it is mounted again.
- No access times and no POSIX ACLs.

## How it works

Memory holds the trees and the block maps. The device holds file data and a log of operations. A write puts its bytes into free blocks and appends a small record that names them. Nothing is overwritten in place. A commit appends the pending records to the log and writes a head that carries digests of the log and of the new data, then flushes once. Recovery takes the newest head whose digests match the device and replays the log.

A volume's tree is a 64-way trie behind shared pointers, and a file's block map is a vector in shared chunks. A fork takes a reference to its parent's root, and a change copies one path. Each node records the volume that last changed it. That record is what the proof uses to show that an inherited file cannot change, and what the mount uses to decide which forks may share an inode.

[docs/design.md](docs/design.md) has the format, the model and the reasons.

## Verify

Verification needs Verus `0.2026.12.06.d8ac11a`, which matches the pinned `vstd`. With `verus` and `cargo-verus` on `PATH`:

```
cargo verus verify -p firn-core
cargo test --workspace
```

A plain `cargo build` erases all proof code. The tests include crash runs against a simulated device and mount tests that compare firnfs with a plain directory, operation by operation.

## Where it is going

The aim is a filesystem you can put data you care about on, and a good one to run containers from. It is neither yet. Next: metadata stored on the device so that memory and mount time stop growing with the tree, real container workloads measured against overlayfs, and a lock per volume. [docs/roadmap.md](docs/roadmap.md) has the list.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order. A sealed volume is ice too.

## License

MIT.
