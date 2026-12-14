# firnfs

A copy-on-write filesystem for Linux where copying a whole tree is one cheap operation, with a storage engine whose crash safety is checked by machine.

firnfs runs in user space through FUSE. It holds numbered volumes, each a directory tree. `fork` makes a writable copy of a volume in about 75 microseconds, and the copy shares every file with the original, on disk and in the page cache, until one of them is written to. That is the shape of a container image and its containers, of a CI job and its checkout, of a test and its fixture. A containerd snapshotter is included. For how it works, see the [design doc](docs/design.md).

```console
$ firnfs mkfs disk.img 4G
$ firnfs mount disk.img /mnt/firn &
$ cp -a ~/project /mnt/firn/1/
$ firnfs seal /mnt/firn 1
$ firnfs fork /mnt/firn 1
2
$ echo draft > /mnt/firn/2/project/notes
$ ls /mnt/firn/1/project/notes
ls: cannot access '/mnt/firn/1/project/notes': No such file or directory
```

## Status

Experimental. firnfs passes its tests and the workloads below, and nobody has run it in production. The on-disk format is at version 8 and will change again; an older image is refused, not converted. Read [docs/limits.md](docs/limits.md) before you rely on it.

## Features

- Fork a volume in 75 µs, durably, whatever it holds. 1,000 forks of a 30,000-file volume added no measurable memory.
- Write into a forked 4 GiB file in 0.3 ms. The write copies 8 KiB of block map and no data.
- One page cache for all forks: a file read through one fork is in memory when another opens it.
- Lookups that do not slow down with depth: a fork 30 layers deep answers as fast as one 1 layer deep.
- Atomic operations, including a write that spans many blocks. Write-then-rename is safe without `fsync`, and all volumes come back from a crash at the same moment in time.
- Hard links, symlinks, FIFOs, sockets, device nodes, extended attributes, `mmap` and file locks. `git`, `cargo`, `tar`, SQLite in WAL mode and PostgreSQL run on it.
- A storage engine with [machine-checked proofs](#what-is-proved), run in CI.
- FUSE over io_uring on Linux 6.14 and later, with `/dev/fuse` as the fallback.

## Getting started

You need Linux 5.17 or later, Rust, and `fusermount3`.

```console
$ cargo build --release
$ target/release/firnfs mkfs disk.img 4G
$ target/release/firnfs mount disk.img /mnt/firn
```

`mount` stays in the foreground. The mount point lists the volumes by number, and `mkfs` makes volume 1, so `/mnt/firn/1` is an ordinary directory tree. From another terminal:

```console
$ firnfs seal /mnt/firn 1
$ firnfs fork /mnt/firn 1
2
$ firnfs drop /mnt/firn 2
$ fusermount3 -u /mnt/firn
```

Only a sealed volume can be forked. Sealing is what lets a fork rely on the files it shares: they cannot change under it. [docs/usage.md](docs/usage.md) has every command and mount option.

### With containerd

An image layer is a sealed volume and a container is a fork of one. The snapshotter maps containerd's Prepare, Commit and Remove to fork, seal and drop, and unpacks each layer into its volume as one tar stream, with no request per file.

```console
$ go build -o firnfs-snapshotter ./snapshotter
$ firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter \
      -address /run/firnfs-snapshotter.sock
```

Add it to `/etc/containerd/config.toml`:

```toml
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
```

```console
$ ctr images pull --snapshotter firnfs docker.io/library/alpine:latest
$ ctr run --rm -t --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

The snapshotter passes containerd's own snapshotter test suite. CI runs Alpine containers, PostgreSQL, and systemd as PID 1 on it, with containerd 2.4.2 and runc.

## Performance

Beside overlayfs on ext4, same machine:

| | firnfs | overlayfs |
| --- | --- | --- |
| First 4 KiB write to a 4 GiB file from the layer below | 0.3 ms | 7.2 s |
| Look up a missing name, 30 layers | 184,000 /s | 15,000 /s |
| Look up a missing name, 1 layer | 164,000 /s | 262,000 /s |
| Create, start and remove a container | 78 to 86 ms | 80 to 117 ms |
| First update in a container on a loaded PostgreSQL database | 53 to 58 ms | 296 to 627 ms |
| Unpack `postgres:17` | 1.95 to 1.99 s | 2.03 to 2.05 s |
| `pgbench`, write transactions on the container's root | 4,796 to 5,896 /s | 6,315 to 8,140 /s |
| `cp -a` of 1,600 files in a container | 0.14 to 0.31 s | 0.06 to 0.07 s |

Beside what people do without it, on ext4:

| | firnfs | ext4 |
| --- | --- | --- |
| A sandbox from a built tree of 64 MiB | 2 ms, a fork | 106 to 148 ms, a copy |
| A fresh 333 MiB PostgreSQL database for a test | 0.25 s, a fork and a server | 0.75 to 0.83 s, a template copy |
| Build in the sandbox | 20.0 to 20.5 s | 19.4 to 21.1 s |
| Unpack an archive of 1,600 small files | 0.21 to 0.25 s | 0.06 to 0.07 s |

Beside ext4 on the same disk:

| | firnfs | ext4 |
| --- | --- | --- |
| Write 1 GiB, then `fsync` | 910 to 1,510 MiB/s | 1,060 to 2,070 MiB/s |
| Append 512 bytes, then `fsync` | 8,700 to 9,300 /s | 5,500 to 11,700 /s |
| Create a 4 KiB file | 31,000 to 33,000 /s | 111,000 to 114,000 /s |

firnfs does not copy files and does not get slower with depth. Reading and writing data is close to ext4. Work that is many small requests is slower, because each request is a round trip to user space.

Results collected on a 2-core cloud VM running Linux 6.18, with firnfs over io_uring. Runs there vary by up to a factor of two. The container rows come from `snapshotter/workloads_test.go` and the sandbox and database rows from `bench/cases.sh`; CI runs both. [docs/performance.md](docs/performance.md) has the method, the other workloads, and where the time goes.

## What is proved

`firn-core` holds the trees, writes the log, and recovers after a crash. It is about 13,500 lines of Rust in which the code and statements about the code sit side by side. [Verus](https://github.com/verus-lang/verus) checks the statements when it builds the code:

```console
$ cargo verus verify -p firn-core
verification results:: 465 verified, 0 errors
```

Some of what they say:

- If the machine stops at any instant during a commit, the next mount sees all of that commit's operations or none of them.
- After any crash, recovery returns exactly the operations that were committed, in order.
- A sealed volume never changes, and a file a fork has not written to is byte for byte the file in the volume it came from.
- A write at any offset and length leaves the file as `pwrite` would.
- No rename can make a directory its own ancestor.
- A caller who may not keep a set-uid bit cannot change that file's bytes.
- A write never touches a block that any file, in any volume, still refers to.

The proofs are stated against a model of about 1,700 lines in `crates/firn-core/src/model`, which is the part to read to judge them. They assume the device behaves as `disk/mod.rs` describes and that nobody can find two inputs with the same BLAKE3 digest. They do not cover the FUSE layer and the reader of layer streams, about 4,800 lines that are tested and not verified. [docs/proof.md](docs/proof.md) has the full list.

The tests also crash a simulated device at random points and check what recovery returns, and run thousands of random operations against firnfs and a plain directory side by side.

## How it works

Memory holds the directory trees and each file's block map. The device holds file data and a log of operations. A write puts its bytes into free blocks and appends a record that says where they are; nothing is overwritten in place. A commit writes the pending records and a header with their checksums, then flushes once. Recovery picks the newest header whose checksums match the device and replays the log up to it.

A volume's tree is a trie with reference-counted nodes. A fork takes a reference to its parent's root, which is why it costs the same at any size.

## Documentation

- [docs/usage.md](docs/usage.md): commands, mount options, durability, tuning
- [docs/design.md](docs/design.md): on-disk format, data structures, how forks share pages
- [docs/proof.md](docs/proof.md): what is proved, what is assumed, what is not covered
- [docs/performance.md](docs/performance.md): all measurements and how they were taken
- [docs/limits.md](docs/limits.md): where firnfs falls short of POSIX, and where it does what POSIX allows and ext4 does not
- [docs/roadmap.md](docs/roadmap.md): what comes next

## Building and testing

```console
$ cargo build --release
$ cargo test --workspace
```

Checking the proofs needs Verus `0.2026.12.06.d8ac11a`, with `verus` and `cargo-verus` on `PATH`. A plain `cargo build` ignores the proofs, so Verus is not needed to build or run firnfs.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
