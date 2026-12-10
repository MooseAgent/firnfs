# Performance

All numbers are from one 2-core cloud VM with a virtual disk. Runs on it vary by up to a factor of two, so read them as rough.

## The store alone

Without FUSE (`cargo run --release --example bench -- <scratch image path>`), over several runs:

| Workload | Result |
| --- | --- |
| Append 128 KiB blocks, commit every 8 MiB | 580 to 2,300 MiB/s |
| Create 100,000 empty files, one commit | 0.82 to 1.28 M files/s |
| Write 4 KiB into each, one commit | 190,000 to 318,000 files/s |
| Unlink and reap 50,000, one commit | 0.51 to 1.26 M files/s |
| One small operation, then commit | 13,200 to 17,900 commits/s |
| Checkpoint 50,000 files | 0.09 to 0.13 s |
| Recover them | 0.04 to 0.06 s |

The append row has two modes, near 600 and near 2,000, with the same binary.

## Volumes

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

## Through the mount

Over io_uring, against ext4 on the same disk, two or more runs each:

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

The one row where the two modes differ beyond the noise is open and read: sharing costs a round trip for the open and one for the close, about 3 times on that workload. Reads themselves never reach the server in either mode once the pages are cached. The first write to a file after its attributes were fetched costs one more round trip: the kernel asks whether the file has capabilities to drop, and remembers the answer. A second `stat` of a missing name does not reach the server either: the kernel caches the miss.

Create and unlink are several times slower than ext4. Sequential writes, small overwrites and `fsync` were within the noise of ext4 on this VM or somewhat below it. The ext4 column is ext4 directly on the disk, while firnfs writes into an image file on that ext4. On a loop-mounted image file ext4 itself wrote sequentially at 904 MiB/s and did 1,600 appends with `fsync` per second. The store is not the limit: it does an order of magnitude more operations per second than the mount delivers. The limit is the number of requests an operation takes and the cost of each.

## A real tree

`cp -a /usr` of this machine, 7.1 GiB in 166,656 entries with hard links, symlinks and extended attributes, into a volume over io_uring, then `sync`:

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

## Tools

Run by hand here, not in CI, on a volume and then on a fork of it after sealing, with and without sharing: `git` clone, commit, `fsck` and `gc`; `cargo` building and testing a crate with its target directory on the volume; Python importing modules written after their directory was first listed; SQLite in WAL mode with 2,000-row transactions and an integrity check; a shared writable mapping; `flock` and `lockf`; and `tar` of `/usr/share/doc` out and back with every entry compared. All passed, and the sealed volume was unchanged afterwards.

## Against overlayfs

overlayfs on ext4 is what containers use today. One run each, on the same VM, firnfs over io_uring. For the layered rows, 20,000 files of 4 KiB sit in the bottom layer, and the caches are dropped first.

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

A firnfs "layer" here is a sealed volume with a fork on top, 1 or 29 times over.

## Where the time goes

Over `/dev/fuse` a round trip costs about 28 microseconds on this VM when the server wakes on another core, and about 3 on the same core. Over io_uring the server always answers on the caller's core. The cross-core cost is probably higher in a VM than on bare metal, so expect a smaller gain there.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total over io_uring, against 670 to 690 MiB/s when every request took the lock alone.

The kernel's writeback cache is off by default. With `--writeback-cache` the kernel batches small writes, and random 4 KiB overwrites rose to between 66,000 and 91,000 per second over io_uring. The kernel then also owns file times and sends them in requests of their own: create fell by about 20%, unlink by 35%, and append with `fsync` by 40%. firnfs already acknowledges a write without waiting for the device, so the second cache buys little elsewhere.

This VM's disk is a virtio device on a filesystem mounted `nobarrier`, so no flush reaches the device and `fdatasync` only waits for the writes. One direct 4 KiB write takes 39 microseconds here, a read 38, a 128 KiB write 60, and `fdatasync` after a direct write 1. So the commit numbers measure round trips, not flushes. On a drive without power-loss protection the commit rate is the flush rate.

A durable commit is one wave of writes and one flush. In one session the median `fsync` after a 512-byte append took 80 to 87 microseconds on firnfs and 71 to 72 on ext4. The write before it takes about 15 microseconds on firnfs and 2 on ext4, which is most of what is left of the gap in that row. BLAKE3 on one core here runs at about 1 GiB/s on inputs under 1 KiB, 4.6 on 4 KiB and 8 on 64 KiB and up. Hashing every written byte would hold sequential writes to between 650 and 860 MiB/s, which is why a batch hashes at most 128 KiB.

A sequential write costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. So the copies, not the device or the commit, are what is left.

This is not yet competitive with a mature in-kernel filesystem for metadata-heavy or write-heavy work. Closing the gap needs fewer requests per operation, direct I/O to the device so data is not copied through the page cache twice, and an engine that does not serialize every request behind one lock.
