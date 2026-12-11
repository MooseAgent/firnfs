# firnfs

firnfs is a copy-on-write filesystem for Linux built around one operation, fork.

```
$ firnfs fork /mnt/firn 1
2
$ ls /mnt/firn
0  1  2
```

Volume 2 is now a writable copy of volume 1. Making it took about 75 microseconds and no disk space. The two share every file, on disk and in the page cache, until one of them is written to. After that they differ only in the blocks that were written.

That is the shape of a container image and its containers, of a CI job and its checkout, of a test and its fixture. firnfs is built for those. It runs in user space through FUSE and comes with a containerd snapshotter.

## Features

- Fork a volume in 75 µs, durably. The time does not depend on what the volume holds. 1,000 forks of a 30,000-file volume added no measurable memory.
- Write into a forked 4 GiB file in 0.3 ms. The write copies 8 KiB of the file's block map and none of its data. overlayfs took 7.2 s for the same write on the same machine, because it copies the file first.
- One page cache for all forks. A file read through one fork is already in memory when another fork opens it.
- Lookups that do not slow down with layers. Looking up a missing name ran at 184,000 per second in a fork 30 layers deep, about the same as 1 layer deep. overlayfs went from 262,000 to 15,000.
- No half-done state after a crash. Every operation is atomic, including a write that spans many blocks. Write-then-rename is safe without `fsync`. All volumes come back at the same moment in time.
- The file types and calls programs expect: hard links, symlinks, FIFOs, sockets, device nodes, extended attributes, `mmap`, file locks. `git`, `cargo`, SQLite in WAL mode and `tar` run on it.
- Proofs for the storage engine, checked in CI. See [What the proofs cover](#what-the-proofs-cover).
- FUSE over io_uring on Linux 6.14 and later, with a fallback to `/dev/fuse`.

## Quick start

You need Linux 5.17 or later, Rust, and `fusermount3`.

```
cargo build --release                # leaves target/release/firnfs
firnfs mkfs disk.img 4G
firnfs mount disk.img /mnt/firn      # stays in the foreground
```

The mount point lists the volumes by number. `mkfs` makes volume 1, so `/mnt/firn/1` is an ordinary directory tree. In another terminal:

```
cp -a ~/project /mnt/firn/1/
firnfs seal /mnt/firn 1              # volume 1 is read-only from here on
firnfs fork /mnt/firn 1              # prints 2
firnfs fork /mnt/firn 1              # prints 3

echo draft > /mnt/firn/2/project/notes
ls /mnt/firn/3/project/notes         # No such file or directory

firnfs drop /mnt/firn 3
fusermount3 -u /mnt/firn
```

Only a sealed volume can be forked. Sealing is what lets a fork rely on the files it shares: they cannot change under it.

## Use cases

### Container images

An image layer is a sealed volume. A container is a fork of one. The snapshotter in `snapshotter/` maps containerd's Prepare, Commit and Remove to fork, seal and drop.

```
go build -o firnfs-snapshotter ./snapshotter
firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter \
    -address /run/firnfs-snapshotter.sock
```

```
# /etc/containerd/config.toml
[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs-snapshotter.sock"

# Without this a pull does not unpack into a snapshotter that is a plugin.
[plugins."io.containerd.transfer.v1.local"]
  [[plugins."io.containerd.transfer.v1.local".unpack_config]]
    platform = "linux/amd64"
    snapshotter = "firnfs"
```

```
ctr images pull --snapshotter firnfs docker.io/library/alpine:latest
ctr run --rm -t --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

A container's root is one filesystem with nothing stacked on it, and containers from the same image share its cached pages. The snapshotter passes containerd's own snapshotter test suite. CI runs Alpine containers and boots systemd in a container, on containerd 2.4.2 and runc, with sharing on and off.

### Workspaces for CI jobs, tests and agents

Set a tree up once: a checkout with its dependencies installed, a test fixture, a database directory. Seal it. Every job then gets a fork, which starts in microseconds from the same state, cannot touch the others, and is dropped at the end.

### Snapshots

Seal a volume and keep working in a fork of it. The sealed volume stays as it was, and can be forked again at any time.

## Compared with overlayfs

Measured on one 2-core VM, one run each, with overlayfs on ext4 and firnfs over io_uring.

| | firnfs | overlayfs |
| --- | --- | --- |
| First 4 KiB write to a 4 GiB file from the layer below | 0.3 ms | 7.2 s |
| Look up a missing name, 1 layer | 164,000 /s | 262,000 /s |
| Look up a missing name, 30 layers | 184,000 /s | 15,000 /s |
| Open and read a 4 KiB file for the first time, 1 layer | 34,000 /s | 150,000 /s |
| Open and read a 4 KiB file for the first time, 30 layers | 33,000 /s | 27,000 /s |
| Open and read it again | 94,000 to 104,000 /s | 262,000 to 302,000 /s |
| Create a 4 KiB file | 13,000 /s | 55,000 /s |

firnfs does not copy files and does not get slower with depth. overlayfs is faster at plain metadata work on shallow stacks: it runs in the kernel, and firnfs pays a round trip to user space for each request.

## What the proofs cover

`firn-core` is the library that holds the trees, writes the log, and recovers after a crash. It is about 12,700 lines of Rust, in which the code and statements about the code sit side by side. [Verus](https://github.com/verus-lang/verus) checks the statements when it builds the code, and CI runs it on every push:

```
$ cargo verus verify -p firn-core
verification results:: 435 verified, 0 errors
```

Some of what those 435 items say, in plain words:

- If the machine stops at any instant during a commit, the next mount sees all of that commit's operations or none of them (`store/commit.rs`).
- After any crash, recovery returns exactly the operations that were committed, in order (`store/recover.rs`).
- A sealed volume never changes. A file that a fork has not written to is byte for byte the file in the volume it came from (`model/lineage.rs`).
- A write at any offset and length leaves the file as `pwrite` would. The same holds for `ftruncate` (`store/posix.rs`).
- No rename can make a directory its own ancestor (`model/acyclic.rs`).
- A set-uid file's bytes cannot be changed by a caller who lacks the privilege to keep the bit, and no write changes a file's mode or owner (`model/privilege.rs`).
- A write never touches a block that any file, in any volume, still refers to (`store/image.rs`).

The reference for what a filesystem should do is a model of about 1,600 lines in `crates/firn-core/src/model`. It is the part to read if you want to judge the proofs.

The proofs do not cover the FUSE layer in `crates/firnfs` and `crates/firn-fuse`, about 3,200 lines that are tested but not verified. They assume that the device behaves as `disk/mod.rs` describes and that nobody can find two inputs with the same BLAKE3 digest. [docs/proof.md](docs/proof.md) has the full list.

Besides the proofs, the tests crash a simulated device at random points and check what recovery returns, and run thousands of random operations against firnfs and a plain directory side by side.

## Performance

Against ext4 on the same disk, on the same 2-core VM. Runs there vary by up to a factor of two.

| | firnfs | ext4 |
| --- | --- | --- |
| Write 1 GiB, then `fsync` | 910 to 1,510 MiB/s | 1,060 to 2,070 MiB/s |
| Read it back from the page cache | 5,000 to 6,700 MiB/s | 5,900 to 8,400 MiB/s |
| Overwrite random 4 KiB blocks | 28,600 to 51,700 /s | 33,600 to 53,600 /s |
| Append 512 bytes, then `fsync` | 8,700 to 9,300 /s | 5,500 to 11,700 /s |
| Create a 4 KiB file | 12,600 to 13,900 /s | 96,000 to 107,000 /s |
| Unlink | 10,800 to 28,600 /s | 180,000 to 235,000 /s |
| Copy `/usr` in (7.1 GiB, 166,656 entries), then `sync` | 38 to 41 s | 25 to 29 s |

Reading and writing data is close to ext4. Creating and removing files is several times slower, which is the cost of FUSE. Every entry of the `/usr` copy matched the ext4 copy in type, mode, owner, size, mtime, links, extended attributes and content, before and after a remount.

In containers, measured beside overlayfs under the same containerd: starting a container costs the same, the first update to a loaded PostgreSQL database in a new container took 71 to 112 ms against 250 to 800 ms, unpacking an image takes two to three times as long, and `pgbench` on the container's root reaches about 60% of the transaction rate over io_uring.

[docs/performance.md](docs/performance.md) has the method, more workloads, and where the time goes.

## Status

firnfs is young. It passes its tests and the workloads above, and nobody has run it in production. Things to know before you rely on it:

- The on-disk format is at version 7 and will change again. An older image is refused, not converted.
- Containers have run only as root. Rootless containers and user namespaces are untested, and so is Docker.
- Metadata is kept in memory, about 575 bytes per file, and a mount replays a log of it. With the 166,656 entries of `/usr` the server used 335 MiB and a mount took 1.1 s.
- One lock orders all changes across all volumes, and `fsync` on any file commits everything pending. A busy fork slows the others.
- There is one copy of the metadata. An unreadable sector in the log can lose every volume.
- No access times and no POSIX ACLs.
- An unprivileged write to a set-uid or set-gid file fails with `ETXTBSY`, where Linux would drop the bits and write. Remove the bits first, or replace the file.

Sharing one page cache between forks is something the kernel was not designed for, and it has side effects:

- Opening a file costs an extra round trip to the server.
- A file descriptor opened before its fork first wrote to the file keeps reading the old contents.
- `fchmod` and similar calls on a read-only descriptor fail with `ESTALE` if the fork has not changed the file yet. `systemd-tmpfiles` changes modes this way, so its `z` and `Z` lines fail on files that came with the image. systemd itself boots. The same calls by path work.
- A first write from outside a container to a file that the container has a mount on, such as `/etc/hosts`, takes that mount off.

`firnfs mount --unshared` turns sharing off and removes all four. [docs/design.md](docs/design.md#sharing-between-forks) explains why they happen.

[docs/limits.md](docs/limits.md) has the complete list, and [docs/roadmap.md](docs/roadmap.md) what is planned.

## How it works

Memory holds the directory trees and each file's block map. The device holds file data and a log of operations.

A write puts its bytes into free blocks and appends a small record to the log that says where they are. Nothing is overwritten in place. A commit writes the pending records and a header with checksums of the records and the new data, then flushes once. After a crash, recovery picks the newest header whose checksums match the device and replays the log up to it.

A volume's tree is a 64-way trie with reference-counted nodes. A fork takes a reference to its parent's root, which is why it costs the same at any size. A change copies the path from the root to the changed node, at most eleven levels.

[docs/design.md](docs/design.md) has the on-disk format, the model, and the reasoning behind the choices.

## Documentation

- [docs/usage.md](docs/usage.md): commands, mount options, durability, tuning
- [docs/design.md](docs/design.md): format, data structures, how forks share pages
- [docs/proof.md](docs/proof.md): what is proved, what is assumed, what is not covered
- [docs/performance.md](docs/performance.md): all measurements and how they were taken
- [docs/limits.md](docs/limits.md): limits and differences from POSIX
- [docs/roadmap.md](docs/roadmap.md): what comes next

## Building and testing

```
cargo build --release
cargo test --workspace
```

Checking the proofs needs Verus `0.2026.12.06.d8ac11a` with `verus` and `cargo-verus` on `PATH`:

```
cargo verus verify -p firn-core
```

A plain `cargo build` ignores the proofs, so Verus is not needed to build or run firnfs.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
