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

Experimental. firnfs passes its tests, other people's test suites with the exceptions listed, and the workloads below. Nobody has run it in production. The on-disk format is at version 9 and will change again; an older image is refused, not converted. Read [docs/limits.md](docs/limits.md) before you rely on it.

## Features

- Fork a volume in 75 µs, durably, whatever it holds. 1,000 forks of a 30,000-file volume added no measurable memory.
- Write into a forked 4 GiB file in 0.3 ms. The write copies about 4 KiB of block map and no data.
- One page cache for all forks: a file read through one fork is in memory when another opens it.
- Lookups that do not slow down with depth: a fork 30 layers deep answers as fast as one 1 layer deep.
- Atomic operations, including a write that spans many blocks. Write-then-rename is safe without `fsync`, and all volumes come back from a crash at the same moment in time.
- A checksum on every block of data and two copies of the metadata, checked when read.
- Hard links, symlinks, FIFOs, sockets, device nodes, extended attributes, `mmap`, `fallocate` and file locks. `git`, `cargo`, `tar`, SQLite in WAL mode and PostgreSQL run on it.
- A storage engine with [machine-checked proofs](#what-is-proved), run in CI.
- Upgrades without unmounting: programs keep their open files and wait for some milliseconds.
- Built on itself. Each release is compiled in containers whose roots are firnfs forks, and has to match a build on overlayfs byte for byte.
- One static file of 2.5 MB. Its container image holds that and the snapshotter, and nothing else.
- FUSE over io_uring on Linux 6.14 and later, with `/dev/fuse` as the fallback.

## What happens to your data

| If | Then | How it is tried |
| --- | --- | --- |
| The power fails | The last commit is there, with everything synced, all volumes at one moment | cutting a device off at a random write, with unflushed sectors kept, lost or torn |
| The server is killed | The same, after mounting again | killing it under PostgreSQL and looking for every commit it had acknowledged |
| A data block goes bad | Reading it is an I/O error, not wrong bytes, and the server says which file it was. There is no second copy | bits flipped under a mount |
| The metadata log goes bad | It is put back from its second copy | bits flipped, mounted and not |
| The disk fills up | Writes fail with `ENOSPC`, files can be removed and written over | a full device and a full log |
| The disk returns errors | Changes fail with `EIO`, reads go on, a remount has the last commit | a device that breaks at a random write |

The first two rest on the proofs and on the device keeping what it says it flushed. The rest is tested only. `firnfs check` reads everything and names what is damaged.

## Getting started

You need Linux 5.17 or later and Rust. To mount as a user who is not root you also need `fusermount3`.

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

### From a container image

```console
$ cargo static
$ (cd snapshotter && CGO_ENABLED=0 go build -o ../target/release/firnfs-snapshotter .)
$ docker build -t firnfs -f release/Dockerfile target/release
$ mkdir -p /srv/firn
$ docker run --rm -v /var/lib/firnfs:/data firnfs mkfs /data/disk.img 64G
$ docker run -d --name firnfs --device /dev/fuse --cap-add SYS_ADMIN \
      --security-opt apparmor=unconfined -v /var/lib/firnfs:/data \
      --mount type=bind,src=/srv,dst=/srv,bind-propagation=rshared \
      firnfs mount /data/disk.img /srv/firn
$ docker run --rm -v /srv/firn/1:/work alpine touch /work/file
```

The image is the server and the snapshotter, both static. These are the least privileges the server starts with: [docs/usage.md](docs/usage.md#docker) has the ones that make it fast, and how to upgrade it in place.

CI builds every commit on firnfs. An earlier firnfs serves a filesystem: the image of the last release, or one made on the runner while there is no release. containerd unpacks the Rust and Go toolchains into volumes of it, and the two programs are compiled in forks. They have to equal a build on overlayfs byte for byte, and a second build on the firnfs that came out. In one CI run on x86-64 the two builds on firnfs took 61 and 63 s and the one on overlayfs 65 s, pulls included. [docs/release.md](docs/release.md) has the rest.

### With containerd

An image layer is a sealed volume and a container is a fork of one. The snapshotter maps containerd's Prepare, Commit and Remove to fork, seal and drop, and unpacks each layer into its volume as one tar stream, with no request per file.

```console
$ go build -o firnfs-snapshotter ./snapshotter
$ firnfs-snapshotter -mount /mnt/firn
```

Add it to `/etc/containerd/config.toml`:

```toml
[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs/snapshotter.sock"

# The same socket unpacks layers: each goes to its volume as one stream.
[proxy_plugins.firnfs-layers]
  type = "diff"
  address = "/run/firnfs/snapshotter.sock"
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
| A sandbox from a built tree of 64 MiB | 2 ms, a fork | 85 to 106 ms, a copy |
| A fresh 332 MiB PostgreSQL database for a test | 0.24 s, a fork and a server | 0.66 to 0.75 s, a template copy |
| Build in the sandbox | 18.8 to 21.8 s | 19.3 to 22.4 s |
| 2,000 SQLite inserts, each synced | 1.1 to 1.4 s | 2.1 to 2.4 s |
| Unpack an archive of 1,600 small files | 0.11 s | 0.06 to 0.08 s |

Beside ext4 on the same disk:

| | firnfs | ext4 |
| --- | --- | --- |
| Write 1 GiB, then `fsync` | 1,290 to 1,450 MiB/s | 1,630 to 2,010 MiB/s |
| Append 512 bytes, then `fsync` | 6,800 to 7,900 /s | 8,200 to 9,000 /s |
| Create a 4 KiB file | 29,000 /s | 83,000 to 86,000 /s |

firnfs does not copy files and does not get slower with depth. Reading and writing data is close to ext4. Work that is many small requests is slower, because each request is a round trip to user space.

Results collected on a 2-core cloud VM running Linux 6.18, with firnfs over io_uring. Runs there vary by up to a factor of two. The container rows come from `snapshotter/workloads_test.go` and the sandbox and database rows from `bench/cases.sh`; CI runs both. [docs/performance.md](docs/performance.md) has the method, the other workloads, and where the time goes.

## What is proved

`firn-core` holds the trees, writes the log, and recovers after a crash. It is about 19,500 lines of Rust in which the code and statements about the code sit side by side. [Verus](https://github.com/verus-lang/verus) checks the statements when it builds the code:

```console
$ cargo verus verify -p firn-core
verification results:: 657 verified, 0 errors
```

Some of what they say:

- If the machine stops at any instant during a commit, the next mount sees all of that commit's operations or none of them.
- After any crash, recovery returns exactly the operations that were committed, in order.
- A sealed volume never changes, and a file a fork has not written to is byte for byte the file in the volume it came from.
- A write at any offset and length leaves the file as `pwrite` would.
- No rename can make a directory its own ancestor.
- A caller who may not keep a set-uid bit cannot change that file's bytes.
- A write never touches a block that any file, in any volume, still refers to.

The proofs are stated against a model of about 1,800 lines in `crates/firn-core/src/model`, which is the part to read to judge them. They assume the device behaves as `disk/mod.rs` describes and that nobody can find two inputs with the same BLAKE3 digest. They do not cover the FUSE layer and the server around the engine, about 8,300 lines that are tested and not verified. [docs/proof.md](docs/proof.md) has the full list.

The tests also crash a simulated device at random points and check what recovery returns, and run thousands of random operations against firnfs and a plain directory side by side.

## How it works

Memory holds the directory trees and each file's block map. The device holds file data and a log of operations. A write puts its bytes into free blocks and appends a record that says where they are; nothing is overwritten in place. A commit writes the pending records and a header with their digest, then flushes once. Recovery picks the newest header whose digest matches the device and replays the log up to it.

A volume's tree is a trie with reference-counted nodes. A fork takes a reference to its parent's root, which is why it costs the same at any size.

## Documentation

- [docs/usage.md](docs/usage.md): commands, mounting at boot, options, durability, checking, tuning
- [docs/design.md](docs/design.md): on-disk format, data structures, how forks share pages
- [docs/proof.md](docs/proof.md): what is proved, what is assumed, what is not covered
- [docs/performance.md](docs/performance.md): all measurements and how they were taken
- [docs/limits.md](docs/limits.md): where firnfs falls short of POSIX, and where it does what POSIX allows and ext4 does not
- [docs/release.md](docs/release.md): what a release holds, how it is built on firnfs, and which CI job may write what
- [docs/roadmap.md](docs/roadmap.md): what comes next

## Building and testing

```console
$ cargo build --release
$ cargo test --workspace
$ sudo suites/pjdfstest.sh target/release/firnfs
```

`suites/` holds what runs other people's tests and programs on a mount: pjdfstest, xfstests, PostgreSQL with the server killed under it, a soak that upgrades and kills the server and compares every byte, a run that ages one server and looks for anything it does not give back, and the container image run as the docs say. CI runs all six on every push, on the programs it built on firnfs for the release, and the soak and the ageing run for five hours every week.

Checking the proofs needs Verus `0.2026.12.06.d8ac11a`, with `verus` and `cargo-verus` on `PATH`. A plain `cargo build` ignores the proofs, so Verus is not needed to build or run firnfs.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
