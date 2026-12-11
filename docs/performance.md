# Performance

What firnfs costs, measured, and where the time goes. Every number is from one machine:

- A 2-core cloud VM running Linux 6.18. Runs on it vary by up to a factor of two, so a cell is the lowest and highest of its runs, and a single figure is one run.
- A virtual disk on which a flush costs nothing. Commit rates here measure round trips, not flushes. On a drive without power-loss protection the commit rate is the flush rate.
- firnfs on an image file that sits on ext4, compared with ext4 and overlayfs directly on that disk.
- firnfs over io_uring with page sharing on, unless a column says otherwise.

## Summary

firnfs is ahead where copies are involved. A fork takes 75 microseconds at any size, and the first write to a 4 GiB file from the layer below takes 0.3 ms where overlayfs takes 7.2 s. Lookups do not slow down with the number of layers.

It is level with ext4 and overlayfs at starting containers, at reading and writing file data, and at `fsync`.

It is behind at work made of many small requests, because each one is a round trip to user space. Creating and removing files is several times slower than ext4, unpacking an image takes two to three times as long as on overlayfs, and PostgreSQL on a container's root commits about 60% as many transactions. This is not yet competitive with a mature in-kernel filesystem for metadata-heavy or write-heavy work.

## Volumes

What fork, the first write after it, and a mount cost.

| Measure | Result |
| --- | --- |
| Fork a sealed volume of 30,000 files, durable | 75 µs |
| Memory for 1,000 such forks | below what `VmRSS` shows in MiB |
| First write to an inherited file through a fork, with open and close | 130 µs |
| Mount with those 1,000 forks, 200 of them changed | 0.14 s |

A 4 GiB file in a sealed volume, 200 forks, and one 4 KiB write at a random place in each fork's file:

| Measure | Result |
| --- | --- |
| First write in a fork, with open and close, median | 320 µs |
| Worst of the 200 | 850 µs |
| Server memory after the 200 writes | 28 MiB |
| Mount afterwards | 0.11 s |

A write copies one chunk of the block map, a checkpoint restates the blocks that changed, and its check passes over the chunks a fork's file shares with its parent's.

## Against overlayfs

overlayfs on ext4 is what containers use today. One run each. For the layered rows, 20,000 files of 4 KiB sit in the bottom layer and the caches are dropped first. A firnfs layer is a sealed volume with a fork on top, 1 or 29 times over.

| Measure | firnfs | overlayfs |
| --- | --- | --- |
| First 4 KiB write to a 4 GiB file from the layer below | 0.3 ms | 7.2 s |
| Look up a missing name, 1 layer | 164,000 /s | 262,000 /s |
| Look up a missing name, 30 layers | 184,000 /s | 15,000 /s |
| Open and read a file for the first time, 1 layer | 34,000 /s | 150,000 /s |
| Open and read a file for the first time, 30 layers | 33,000 /s | 27,000 /s |
| Open and read it again | 94,000 to 104,000 /s | 262,000 to 302,000 /s |
| Create a 4 KiB file in the top layer | 13,000 /s | 55,000 /s |
| Unlink in the top layer | 10,800 to 28,600 /s | 161,000 /s |
| Write 1 GiB in the top layer, then `fsync` | 910 to 1,510 MiB/s | 2,000 MiB/s |

overlayfs copies a file to the top layer before the first write to it, and looks a name up in each layer in turn. firnfs does neither: a fork is one tree, however many forks deep it is. On a shallow stack overlayfs is faster at everything else, because it runs in the kernel on top of ext4 and firnfs answers each request from user space.

## Containers

The same work in containers on firnfs and on overlayfs, under one containerd 2.4.2 with runc. Three to five runs, most of them on an 8 or 12 GiB image file with every block written once. CI runs this on every push and puts the table in the job's summary.

| Workload | firnfs, `/dev/fuse` | firnfs, io_uring | overlayfs on ext4 |
| --- | --- | --- | --- |
| Unpack `python:3.13-slim` | 3.1 to 3.7 s | 1.6 to 2.3 s | 0.9 to 1.7 s |
| Unpack `postgres:17` | 6.0 to 7.4 s | 3.4 to 5.5 s | 2.1 to 3.3 s |
| Create, start and remove a container | 82 to 111 ms | 93 to 102 ms | 94 to 135 ms |
| Start Python with seven imports, cached | 89 to 117 ms | 92 to 128 ms | 71 to 111 ms |
| `cp -a` of Python's standard library, then `sync` | 0.75 to 0.90 s | 0.45 to 0.66 s | 0.06 to 0.59 s |
| `find / -xdev`, cached | 0.06 s | 0.04 s | 0.01 s |
| Read every file under `/usr` | 0.46 to 0.52 s | 0.32 to 0.35 s | 0.07 to 0.11 s |
| `rm -rf` of the copy | 0.11 to 0.13 s | 0.08 to 0.09 s | 0.14 to 0.21 s |
| `initdb` | 0.86 to 1.07 s | 0.66 to 0.75 s | 0.47 to 0.69 s |
| `pgbench -i -s 20`, which loads 2 million rows | 4.4 to 5.3 s | 3.5 to 3.8 s | 1.6 to 2.2 s |
| `pgbench -c 4`, write transactions | 2,400 to 3,000 /s | 3,400 to 4,700 /s | 5,300 to 7,600 /s |
| `pgbench -S -c 4`, read transactions | 14,600 to 20,900 /s | 29,300 to 33,100 /s | 40,000 to 83,700 /s |
| Commit the loaded database as a layer | under 10 ms | under 10 ms | under 10 ms |
| Start PostgreSQL in a container on that layer | 111 to 117 ms | 111 ms | 108 to 110 ms |
| First update and checkpoint in that container | 71 to 112 ms | 71 to 73 ms | 250 to 800 ms |
| `pgbench -c 4` in that container | 2,400 to 3,500 /s | 4,100 to 4,800 /s | 5,100 to 7,200 /s |

Without page sharing the cached Python start took 94 to 101 ms on both transports. The other rows were within the noise of the shared ones.

firnfs is ahead where a container first writes to a large file of its image, and level at starting containers. It is behind at everything that is many small requests.

## Against ext4

File operations through the mount, two or more runs each.

| Workload | Shared (default) | `--unshared` | ext4 |
| --- | --- | --- | --- |
| Write 1 GiB sequentially, then `fsync` | 910 to 1,510 MiB/s | 1,220 to 1,330 MiB/s | 1,060 to 2,070 MiB/s |
| Read it back from the page cache | 5,000 to 6,700 MiB/s | 5,500 to 6,600 MiB/s | 5,900 to 8,400 MiB/s |
| Overwrite random 4 KiB blocks | 28,600 to 51,700 /s | 44,400 to 47,200 /s | 33,600 to 53,600 /s |
| Create a 4 KiB file | 12,600 to 13,900 /s | 11,000 to 12,300 /s | 96,000 to 107,000 /s |
| Open and read a 4 KiB file | 113,000 to 132,000 /s | 408,000 to 425,000 /s | 382,000 to 450,000 /s |
| Append 512 bytes, then `fsync` | 8,700 to 9,300 /s | 7,600 to 8,100 /s | 5,500 to 11,700 /s |
| Unlink | 10,800 to 28,600 /s | 24,400 to 28,900 /s | 180,000 to 235,000 /s |
| `stat` of a missing name, first time (one round trip) | 218,000 to 230,000 /s | 210,000 to 225,000 /s | 539,000 to 733,000 /s |

The one row where the two modes differ beyond the noise is open and read: sharing costs a round trip for the open and one for the close, about 3 times on that workload. Reads never reach the server in either mode once the pages are cached, and a second `stat` of a missing name does not either: the kernel caches the miss.

On a loop-mounted image file, which is closer to what firnfs writes into, ext4 itself wrote sequentially at 904 MiB/s and did 1,600 appends with `fsync` per second.

## A real tree

`cp -a /usr` of this machine, 7.1 GiB in 166,656 entries with hard links, symlinks and extended attributes, into a volume, then `sync`:

| Measure | firnfs | ext4 |
| --- | --- | --- |
| Copy and `sync` | 38 to 41 s | 25 to 29 s |
| `du` of the copy, cached | 1.8 to 1.9 s | 0.4 to 0.8 s |
| Fork the sealed volume, with the command's start-up | 3 ms | |
| `rm -rf usr/share/doc` in the fork | 0.2 s | |
| Unmount, which checkpoints | 1.3 s | |
| Mount | 1.1 s | |
| Server memory after the copy | 335 MiB | |

Every entry of the copy matched the ext4 copy in type, mode, owner, size, mtime, link count and the names it shares, symlink target, extended attributes and content, before and after the remount.

## The store alone

The storage engine without FUSE, over several runs. This is the ceiling the mount works under.

| Workload | Result |
| --- | --- |
| Append 128 KiB blocks, commit every 8 MiB | 580 to 2,300 MiB/s |
| Create 100,000 empty files, one commit | 0.82 to 1.28 M files/s |
| Write 4 KiB into each, one commit | 190,000 to 318,000 files/s |
| Unlink and reap 50,000, one commit | 0.51 to 1.26 M files/s |
| One small operation, then commit | 13,200 to 17,900 commits/s |
| Read 256 MiB back, 1 MiB or 4 KiB at a time | 3.9 to 4.8 GiB/s |
| Read a 256 MiB hole | 48 to 50 GiB/s |
| Checkpoint 50,000 files | 0.09 to 0.13 s |
| Recover them | 0.04 to 0.06 s |

The append row has two modes, near 600 and near 2,000, with the same binary. The store does an order of magnitude more operations per second than the mount delivers, so it is not the limit.

## Tools

Run by hand here, not in CI, on a volume and then on a fork of it after sealing, with and without sharing: `git` clone, commit, `fsck` and `gc`; `cargo` building and testing a crate with its target directory on the volume; Python importing modules written after their directory was first listed; SQLite in WAL mode with 2,000-row transactions and an integrity check; a shared writable mapping; `flock` and `lockf`; and `tar` of `/usr/share/doc` out and back with every entry compared. All passed, and the sealed volume was unchanged afterwards.

## Where the time goes

The limit is the number of requests an operation takes and the cost of each. The server spends 5 to 10 microseconds in a typical request, and the round trip costs several times that.

### The round trip

Over `/dev/fuse` a round trip costs about 28 microseconds on this VM when the server wakes on another core, and about 3 on the same core. Over io_uring the server always answers on the caller's core, which roughly halves the metadata-heavy container rows. The kernel offers io_uring only when `/sys/module/fuse/parameters/enable_uring` is set. The cross-core cost is probably higher in a VM than on bare metal, so expect a smaller gain there.

### Requests per operation

`firnfs stats` counts the requests a mount served, and the container test records them for each row.

- Unpacking an image sends about 17 requests per file. containerd sets owner, mode and times in separate calls, and the kernel asks for the capability attribute again after each one. Our reading of the kernel is that a reply with attributes makes it forget that the file has none; that was not checked against this kernel's source.
- A database commit is a write and an `fsync`, and after a write the kernel asks for the file's size again and then for its capability attribute. One run sent 85,000 requests for 30,000 transactions.
- With page sharing every open and close is a round trip, and so is every `ioctl` on a file, which Python sends for files it opens. A cached Python start sends 160 opens, 160 closes and 120 ioctls.
- A cached directory listing costs an `opendir` and a `releasedir`.
- The first write to a file after its attributes were fetched costs one more round trip: the kernel asks whether the file has capabilities to drop, and remembers the answer.

### The writeback cache

The kernel's writeback cache is off by default. With `--writeback-cache` the kernel keeps size and times itself, asks for neither, and batches small writes. Over io_uring the container run then did 5,240 write transactions and 50,000 read transactions per second, loaded the database in 2.6 s and unpacked `postgres:17` in 3.7 s. Random 4 KiB overwrites through the mount rose to between 66,000 and 91,000 per second. The kernel then sends file times in requests of their own: create fell by about 20%, unlink by 35%, and append with `fsync` by 40%. The option fails two of the mount tests today, see [limits.md](limits.md#options-that-are-not-ready), so it is not the default.

### Commit

A durable commit is one wave of writes and one flush. An `fsync` takes the server about 100 microseconds, which is what two device writes cost here: one direct 4 KiB write takes 39 microseconds, a read 38, a 128 KiB write 60, and `fdatasync` after a direct write 1. In one session the median `fsync` after a 512-byte append took 80 to 87 microseconds on firnfs and 71 to 72 on ext4. The write before it takes about 15 microseconds on firnfs and 2 on ext4, which is most of what is left of the gap in that row.

PostgreSQL lets one backend flush at a time, so nothing is gained by serving `fsync` from more threads: 8 reader threads on `/dev/fuse` changed nothing in the container run.

BLAKE3 on one core here runs at about 1 GiB/s on inputs under 1 KiB, 4.6 on 4 KiB and 8 on 64 KiB and up. Hashing every written byte would hold sequential writes to between 650 and 860 MiB/s, which is why a batch hashes at most 128 KiB.

### Copies and the lock

A sequential write costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. So the copies, not the device or the commit, are what is left there.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total, against 670 to 690 MiB/s when every request took the lock alone.

Closing the gap needs fewer requests per operation, direct I/O to the device so data is not copied through the page cache twice, and an engine that does not serialize every request behind one lock. [roadmap.md](roadmap.md#performance) has the order.

## Reproducing

| Numbers | How |
| --- | --- |
| The store alone | `cargo run --release --example bench -- <scratch image path>` |
| Containers | `-test.run Workloads` in `snapshotter/`, see [usage.md](usage.md#containerd) |
| Requests per operation | `firnfs stats <mountpoint>` |
| Volumes, overlayfs, ext4, the `/usr` tree, tools | Scripts run by hand that are not in the repository yet |
