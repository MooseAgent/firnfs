# Performance

What firnfs costs, measured, and where the time goes. Every number is from one machine:

- A 2-core cloud VM running Linux 6.18. Runs on it vary by up to a factor of two, so a cell is the lowest and highest of its runs, and a single figure is one run.
- A virtual disk on which a flush costs nothing. Commit rates here measure round trips, not flushes. On a drive without power-loss protection the commit rate is the flush rate.
- firnfs on an image file that sits on ext4, compared with ext4 and overlayfs directly on that disk.
- firnfs over io_uring with page sharing on, unless a column says otherwise.

## Summary

firnfs is ahead where copies are involved. A fork takes 75 microseconds at any size, and the first write to a 4 GiB file from the layer below takes 0.3 ms where overlayfs takes 7.2 s. Lookups do not slow down with the number of layers.

It is level with ext4 and overlayfs at starting containers, at reading and writing file data, and at `fsync`.

It is level with ext4 at builds, at a database on a plain mount, and at cached reads and status checks over io_uring. See [Work people pay for](#work-people-pay-for).

It is level with overlayfs at unpacking an image, 0.66 to 0.68 s against 0.75 to 0.79 for `python:3.13-slim`, because a layer reaches its volume as one stream and not file by file: see [Containers](#containers).

It is behind at trees of small files written through the mount, because each request is a round trip to user space and the kernel decides how many there are. One small-file operation alone over io_uring takes three to six times as long as on ext4: see [Small files](#small-files). Copying, unpacking or removing a real tree takes 1.4 to 1.7 times ext4's time, where it took three to four before the changes under [The round trip](#the-round-trip). In a container a `cp -a` of 1,600 files takes two to five times overlayfs's time, and PostgreSQL write transactions run at 60% to 90% of its rate. The overlayfs and ext4 tables further down ([Against overlayfs](#against-overlayfs), [Against ext4](#against-ext4), [A real tree](#a-real-tree)) are from before those changes and have not been run again. None of these is a limit of the design. [Where the time goes](#where-the-time-goes) says what each one is made of and what would remove it.

## Work people pay for

`bench/cases.sh` runs the work firnfs is for, and the everyday work around it, on firnfs and on ext4 in a loop-mounted image beside it. Each case starts from what people do today without firnfs. Two runs on `/dev/fuse` and three over io_uring; CI runs the script on every push and puts the tables in the job's summary. The first three tables are from before the changes under [The round trip](#the-round-trip); a run of the current code is noted under each.

### A sandbox from a prepared environment

An agent or a CI job starts from a checked-out, built tree (Redis 7.2.4: 1,700 files, 64 MiB built), changes one file, and rebuilds. Today that is a copy of the tree, or a fresh checkout and a full build, which took 20 s here. Ten sandboxes, per sandbox:

| | Copy on ext4 | Fork on firnfs |
| --- | --- | --- |
| Make it | 106 to 148 ms | 1.9 to 2.2 ms |
| `git status`, one change, rebuild | 1.44 to 1.53 s | 1.45 to 1.61 s |
| Space | 63.9 MiB | 26.4 MiB |
| Discard it | 25 to 27 ms | 2.3 to 3.9 ms |

One run of the current code: 99 ms and 1.6 ms to make, 1.05 s and 1.18 s for the work, 18 ms and 3.0 ms to discard.

The fork's 2 ms is the `firnfs fork` command with its durable commit. The copy grows with the tree and the fork does not. The 26 MiB is what the rebuild wrote: one object file and the binaries linked from it.

### A fresh database for every test

A 333 MiB PostgreSQL 16 fixture. Each test gets its own copy, runs one update and discards it. The usual way is `CREATE DATABASE ... TEMPLATE` inside one server. On firnfs the fixture's directory is a sealed volume, and a test forks it and starts a server on the fork.

| Reset | Seconds per test |
| --- | --- |
| Template copy, on ext4 | 0.75 to 0.83 |
| Template copy, on firnfs | 1.27 to 1.48 |
| Fork and start a server, on firnfs | 0.24 to 0.25 |

One run of the current code: 0.65, 1.01 and 0.24.

Nearly all of the 0.25 s is PostgreSQL starting and stopping. It does not grow with the fixture, and it works for any engine. The template copy does grow, and on firnfs it is slower than on ext4 because PostgreSQL 16 copies through 8 KiB reads and writes.

### A quiet sandbox beside a busy one

`git status` 200 times in one sandbox, alone and then while another unpacks and removes an archive in a loop. Milliseconds, median and 99th percentile:

| | Alone | Beside the busy one |
| --- | --- | --- |
| ext4 | 4.4 to 4.9, 5.4 to 7.0 | 4.7 to 5.0, 8.5 to 10.4 |
| firnfs, `/dev/fuse` | 5.8 to 6.4, 7.1 to 11.0 | 7.7 to 8.7, 12.9 to 13.0 |
| firnfs, io_uring | 4.7 to 4.9, 7.1 to 7.6 | 5.0 to 5.5, 9.3 to 10.3 |

Three runs of the code before the last change to it: beside the busy sandbox ext4's median was 3.6 to 4.0 and its 99th percentile 7.1 to 8.6, and firnfs's median 3.7 to 4.3 and its 99th percentile 5.6, 21.9 and 27.1. The outliers were checkpoints. The busy sandbox writes and removes 1,600 files in a loop, the log doubled every second loop, and every request on the mount waits for a checkpoint. In a smaller copy of the case, 400 samples saw six checkpoints of 7 ms each and a worst sample of 11 to 14 ms. A checkpoint now waits for the log to grow further ([design.md](design.md#checkpoint)): the same 400 samples see none, with a 99th percentile of 4.6 to 6.9 ms and a worst sample of 5.6 to 8.5. Over 45 loops there were 21 checkpoints and 156 ms of pauses before and one of 9 ms after, and the next mount took 57 ms where it had taken 21. The pause itself is as long as it was, and grows with the files on the device: [roadmap.md](roadmap.md#trust) has what removes it.

This is two sandboxes on two cores. It says the one lock is not what a neighbour feels at this size. It says nothing about hundreds of sandboxes on many cores, which has not been run.

### Everyday work

The same command on both, with its `sync` charged to it. The ratio is firnfs over ext4, so below 1 is faster. Requests are what the firnfs server answered.

| Work | `/dev/fuse`, earlier | io_uring, earlier | io_uring, now | Requests |
| --- | --- | --- | --- | --- |
| Build, 15 to 20 s | 1.00 to 1.01 | 0.97 to 1.03 | 0.99 to 1.06 | 24,000 |
| Rebuild after one change, 2.5 s | 1.09 to 1.11 | 1.05 to 1.10 | 0.98 to 1.06 | 10,400 |
| `git status`, again | 1.4 | 1.0 to 1.1 | 0.9 to 1.0 | 155 |
| `git status`, after remount | 3.1 | 1.4 to 1.6 | 1.2 to 1.9 | 1,975 |
| Search every file, again | 2.1 to 3.3 | 1.3 to 1.6 | 1.1 to 1.3 | 3,197 |
| Search every file, after remount | 1.7 to 2.4 | 0.5 to 0.8 | 0.35 to 0.5 | 5,587 |
| 2,000 SQLite inserts, each synced | 0.76 to 0.85 | 0.53 to 0.60 | 0.33 | 38,800 |
| `pgbench -c 4`, write transactions | 0.88 | 0.88 to 1.03 | 0.81 | |
| `pgbench -S -c 4`, read transactions | 0.98 to 0.99 | 0.94 to 0.99 | 0.96 | |
| Clone a repository | 2.1 | 1.5 to 1.7 | 0.7 to 0.9 | 13,800 |
| Check out another commit and back | 2.5 | 2.0 to 2.7 | 1.2 to 1.3 | 6,400 |
| Unpack an archive of 1,600 files | 7.2 to 7.9 | 3.5 to 4.0 | 1.4 to 1.7 | 17,900 |
| Copy the built tree | 6.8 to 6.9 | 4.4 to 4.5 | 1.5 to 1.7 | 29,100 |
| Remove the copy | 6.0 to 6.7 | 3.1 to 3.6 | 1.4 | 5,900 |

The last column is three runs of the current code, one run for the SQLite and `pgbench` rows. The two before it are from before the changes under [The round trip](#the-round-trip), and `/dev/fuse` has not been run again. In one of the three runs ext4 took 0.24 s to unpack the archive where it otherwise takes 0.05; that run is left out of its row.

For `pgbench` the ratio is ext4 over firnfs, so that below 1 still means firnfs is slower. The `git status` rows are one or two runs.

The rows sort by how many requests a second of the work sends. Builds, tests, a database and cached reads send few and are level with ext4. A tree of small files written, copied or removed sends 11 to 18 requests per file and takes 1.4 to 1.7 times as long over io_uring. It was three to four times, and seven on `/dev/fuse`. Both images sit in the host's page cache, so "after remount" measures the filesystem's own caches, not the disk.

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

The same work in containers on firnfs and on overlayfs, under one containerd 2.4.2 with runc, on an 8 GiB image file with every block written once. The io_uring and overlayfs columns are the range of three runs at one commit, the `/dev/fuse` column is one run. CI runs this on every push and puts the table in the job's summary.

| Workload | firnfs, `/dev/fuse` | firnfs, io_uring | overlayfs on ext4 |
| --- | --- | --- | --- |
| Unpack `python:3.13-slim` | 0.74 s | 0.66 to 0.68 s | 0.75 to 0.79 s |
| Unpack `postgres:17` | 2.25 s | 1.95 to 1.99 s | 2.03 to 2.05 s |
| Create, start and remove a container | 82 ms | 78 to 86 ms | 80 to 117 ms |
| Start Python with seven imports, first run | 468 ms | 388 to 424 ms | 351 to 404 ms |
| The same, cached | 102 ms | 78 to 95 ms | 67 to 79 ms |
| `cp -a` of Python's standard library, then `sync` | 0.72 s | 0.14 to 0.31 s | 0.06 to 0.07 s |
| `find / -xdev`, cached | 0.03 s | 0.01 s | 0.01 to 0.02 s |
| Read every file under `/usr` | 0.36 s | 0.13 to 0.14 s | 0.07 to 0.09 s |
| `rm -rf` of the copy | 0.20 s | 0.03 to 0.08 s | 0.14 to 0.17 s |
| Start Python in four containers at once, each | 291 ms | 242 to 270 ms | 204 to 230 ms |
| `initdb` | 0.95 s | 0.46 to 0.67 s | 0.42 to 0.46 s |
| `pgbench -i -s 20`, which loads 2 million rows | 2.73 s | 2.19 to 2.55 s | 1.49 to 1.79 s |
| `pgbench -c 4`, write transactions | 3,618 /s | 4,796 to 5,896 /s | 6,315 to 8,140 /s |
| `pgbench -S -c 4`, read transactions | 42,558 /s | 48,129 to 62,203 /s | 44,329 to 91,808 /s |
| Commit the loaded database as a layer | under 0.01 s | under 0.01 s | 0.01 s or less |
| Start PostgreSQL in a container on that layer | 114 ms | 108 to 110 ms | 108 to 109 ms |
| First update and checkpoint in that container | 86 ms | 53 to 58 ms | 296 to 627 ms |
| `pgbench -c 4` in that container | 3,000 /s | 4,437 to 5,407 /s | 6,628 to 7,510 /s |

firnfs is ahead where a container first writes to a large file of its image and at removing a tree, and level at unpacking images and starting containers. It is behind where a program makes many small requests through the mount, and at database commits. The read-transaction row varies by a factor of two on overlayfs alone, so it says little.

### Unpacking a layer

containerd unpacks a layer by creating each file through the mount. On firnfs that was about eleven requests per entry: 60,000 for the 5,658 entries of `python:3.13-slim`, of which 27,000 set attributes. It took 1.20 to 1.25 s over io_uring, where the same commit's overlayfs took 0.77 to 0.83.

Now the snapshotter's own plugin writes the layer's tar to the volume, and the server applies it ([design.md](design.md#layers-as-streams)). The same image is 119 write requests and 16 others, the server spends 65 to 90 ms on them, and the unpack takes 0.66 to 0.68 s. Setting `FIRNFS_LAYERS=files` for the container test runs the old way for comparison.

What is left is not the filesystem's. For the largest layer of that image, 81 MiB of tar, reading the blob from containerd, decompressing and hashing took 453 ms and writing took 65. That is 180 MiB/s of tar for the three together; the gzip reader is the one containerd uses, from `klauspost/compress`. The plugin reads, hashes and writes on three threads, which took the image from 0.78 to 0.85 s down to the figure above. containerd uses `igzip` or `unpigz` for this when one is installed, and so does the plugin; neither was installed here.

Two runs of older commits, before any of this, had the unpack at 1.6 to 2.9 s, with the server spending 170 µs in each write where a quiet mount spent 8. That was the host reading a block from the device before a write that ended inside it, which the next section's last paragraph describes.

## Small files

One operation at a time on 20,000 files of 4 KiB in one directory, over io_uring, with ext4 on a loop-mounted image beside it. `bench/small.sh`, two runs.

| Operation | firnfs | ext4 | Requests it sends |
| --- | --- | --- | --- |
| Create, write 4 KiB, close | 31 to 32 µs | 9 µs | lookup, create, attributes of the directory, capability attribute, write, times, release |
| Create empty, close | 16 to 18 µs | 4 to 5 µs | lookup, create, attributes of the directory, release |
| The same, then owner, mode and times | 46 to 49 µs | 8 µs | the first row, and three more for times, one for the capability attribute |
| `stat`, attributes not cached | 4 µs | 1 µs | attributes |
| Open, read, close, cached | 7 µs | 2 µs | open, release |
| Owner, mode and times by path | 17 µs | 3 µs | three for the changes, one capability attribute |
| Open, append 512 bytes, close | 21 µs | 4 µs | open, capability attribute, write, times, release |
| Unlink | 14 to 15 µs | 4 to 6 µs | attributes of the directory, unlink, times, and a forget later |

Before the queue threads were given more weight than their callers, the same script had the first row at 63 to 87 µs, the third at 97 to 113, the owner row at 47 to 54, the append at 47 to 51 and the empty create at 36. The rows that send one or two requests did not change. [The round trip](#the-round-trip) has the reason. Unlink took 29 to 34 µs until forgets were batched: see [Forgets](#forgets).

## Against ext4

File operations through the mount, two or more runs each, by a script that is not in the repository. The create, open-and-read and unlink rows predate [Small files](#small-files), which measures the same work and is current.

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

Over io_uring a round trip costs 3 to 4 microseconds when caller and server stay on one core: a `stat` that sends one request takes 4. Over `/dev/fuse` the server usually wakes on another core, and a round trip costs about 28 on this VM. The kernel offers io_uring only when `/sys/module/fuse/parameters/enable_uring` is set.

Staying on one core is not automatic. A kernel trace of the create row (`fuse` and `sched` events) showed the caller moving to the other core 1,776 times in 2,000 creates. Each move cost the server about 9 microseconds to send the interrupt and the caller about 13 to start running, on a VM where an interrupt between cores is a trip through the hypervisor. The scheduler takes a task that goes to sleep off its core's queue at once if the task is behind its fair share there, and may then wake it on any idle core. A task that is ahead stays queued for a while and is woken in place. The caller of a short request is behind whenever the server thread it just woke has run more than it has. With queue threads at ten times a normal task's weight (nice -10) the caller moved 38 times in 2,000 creates, and rows that send several requests took a third to a half of the time they took before. Pinning the benchmark to one core gives the same numbers, which is the check that nothing else changed. The server needs `CAP_SYS_NICE` for any of this and goes without it otherwise.

That held only for callers in the root control group. A task in a control group of its own, which is every process in a container, is alone on its group's queue, is never left queued, and moved on every request: the empty create took 57 µs from inside a control group against 15 outside. What fixes both is the idle scheduling class. A core running only idle-class threads counts as idle to the scheduler, so the caller is woken there and preempts the thread at once. Queue threads now run in that class, and a watchdog moves one to the normal class while other tasks keep it from its core: [design.md](design.md#where-a-caller-wakes) has the rule. With that the empty create takes 14 µs from inside a control group. With a busy loop pinned to every core it takes 45, most of it the tenths of a second in which a thread starves before the watchdog acts and again each time it tries yielding.

In containers, on this VM, one run each before and after: `cp -a` of Python's standard library went from 0.60 s to 0.23 (overlayfs 0.06), reading every file under `/usr` from 0.19 s to 0.08 (0.06), `rm -rf` from 0.11 s to 0.03 (0.14 to 0.18), `initdb` from 0.70 s to 0.40 (0.40), a cached Python start from 108 ms to 72 (66), and `pgbench` write transactions from 5,180 to 6,260 a second (7,950 to 8,330). Unpacking an image did not change with this.

A thread in the idle class gets its core only when nothing else wants it. Over a request that copies a megabyte that can be a long wait, and the caller waits with it. So a request that carries 64 KiB or more is served in the normal class, and the thread yields again before it replies.

A thread that polled its ring for 30 µs before sleeping, while in the idle class, made the unlink and empty-create rows about 10% faster in two runs and left the create and `stat` rows where they were; polling for 100 µs made every row slower. It keeps a core out of its idle state after every request, and the gain is inside what runs here vary by, so it is not in the code.

This is our reading of the scheduler from its behaviour and its source in general, not from a trace of its decisions. The trace shows the moves and what they cost; it does not show why the scheduler chose them. On bare metal the interrupt is cheaper and an idle core in a deep sleep state takes longer to wake, so the size of the gain there is not known.

### Forgets

When the kernel drops an inode it tells the server, in a message that expects no answer. Under io_uring these still arrive on `/dev/fuse`, where a server thread blocked in `read` is woken for each one, on whatever core it last ran. A trace of the unlink row showed that thread taking the engine's lock on one core while the caller's next request waited for the lock on the other, with an interrupt between cores each way: about 15 of the row's 30 µs. Now one thread reads `/dev/fuse` once the queues carry requests, and it pauses a millisecond after each forget, so the kernel batches the rest and wakes nobody. A batch takes the lock for reading, and for writing once, if it holds files to reap.

### What an operation is made of

With the caller on one core, a request costs 3 to 4 microseconds to cross and the server 0.5 to 5 to answer. The create row is six requests the caller waits for and 9 microseconds of server time, which is its 31. So the way down is fewer requests, and the count is the kernel's, not ours. From the kernel's source (6.18, `fs/fuse`):

- The attributes of the directory, after every create, unlink and rename in it. The kernel checks permissions itself, drops everything it knows about a directory when the directory changes (`fuse_dir_changed`), and asks again before the next check. Owner and mode did not change; a kernel that dropped only times and size would not ask.
- The capability attribute, before the first write after any reply that carried attributes. The kernel forgets that a file has none whenever attributes arrive (`fuse_change_attributes_common` clears `S_NOSEC`).
- The times, in a request of their own, at the close of a written file, after an unlink, and before a change of owner, mode or times. The kernel keeps the times of a regular file under the writeback cache and sends them when it must.
- A lookup before every create, and an open and a release around every read under page sharing.

None of these can be turned off from the server. A kernel without the first three would have the caller wait for three requests in the create row and one in the unlink row, where it waits for six and three. That is where the factor of three to six against ext4 comes from, and it is a property of the protocol today, not of user space as such: [roadmap.md](roadmap.md#performance) lists the changes.

### Requests per operation

`firnfs stats` counts the requests a mount served, and the container test records them for each row.

- Unpacking an image file by file sends about eleven requests per entry: a lookup, the create, the directory's attributes, the capability attribute twice, the write, the times at close, and owner, mode and times as containerd sets them, with one more for the times later. A layer applied as a stream sends one request per megabyte.
- A database commit is a write and an `fsync`. One run sent 51,700 writes and 31,600 `fsync` for about 41,000 transactions, and little else.
- With page sharing every open and close is a round trip, and so is every `ioctl` on a file, which Python sends for files it opens. A cached Python start sends 160 opens, 160 closes, 120 ioctls and 160 requests for attributes. The last are one per open. Under the writeback cache the kernel drops a file's block count at every `close` (`fuse_flush`), and Python's `fstat` after the next open asks for it. That is our reading of the source; the count matches and no trace was taken.
- A cached directory listing costs nothing, and a cached `git status` of 1,700 files sends 155 requests.
- After an unlink, and before a change of owner, mode or times, the kernel sends the file's times in a request of its own. Unpacking sends four to six `setattr` per file, about three of them the program's own calls.
- The first write to a file after its attributes were fetched costs one more round trip: the kernel asks whether the file has capabilities to drop, and remembers the answer.

### The writeback cache

The kernel's writeback cache is always on. The kernel keeps size and times itself, asks for neither, and batches small writes. `bench/cases.sh` on `/dev/fuse` before and after it became the only mode, together with cached listings and volume names: SQLite inserts went from 1.35 times ext4's time to 0.76 to 0.85, `pgbench` reads from 0.74 of ext4's rate to 0.98, a template copy of the 333 MiB database from 3.4 s to between 1.3 and 1.5 s, a cached search of every file from 5.1 times to between 2.1 and 3.3, and the quiet sandbox's median `git status` from 8.2 ms to about 6. The before figures are one run.

The price is the times the kernel now sends in requests of their own. Removing a tree went from 4.7 times ext4's time to between 6.0 and 6.7, and unpacking an image in a container did not get faster.

### Commit

A durable commit is one wave of writes and one flush. An `fsync` takes the server about 100 microseconds, which is what two device writes cost here: one direct 4 KiB write takes 39 microseconds, a read 38, a 128 KiB write 60, and `fdatasync` after a direct write 1. In one session the median `fsync` after a 512-byte append took 80 to 87 microseconds on firnfs and 71 to 72 on ext4. The write before it takes about 15 microseconds on firnfs and 2 on ext4, which is most of what is left of the gap in that row.

Timed inside the server during `pgbench` with four clients, a commit is 7 to 8 µs to append the log and write the head, 103 to 116 µs in the flush, and under 1 µs to record that it is done. The flush is `fdatasync` on the image file. Alone on this disk, the same call after writing one region takes 44 to 53 µs and after writing three, as a commit does, 61 to 80. The rest of the 110 is other clients' writes reaching the image while the flush runs, and two cores shared by six busy threads. Serving `fsync` in the normal scheduling class, so that the thread is not kept waiting after the device answers, changed nothing we could measure in six runs.

PostgreSQL lets one backend flush at a time, so nothing is gained by serving `fsync` from more threads: 8 reader threads on `/dev/fuse` changed nothing in the container run.

BLAKE3 on one core here runs at about 1 GiB/s on inputs under 1 KiB, 4.6 on 4 KiB and 8 on 64 KiB and up. Hashing every written byte would hold sequential writes to between 650 and 860 MiB/s, which is why a batch hashes at most 128 KiB.

### Copies and the lock

The kernel lets a FUSE mount hold dirty pages for 1% of memory and makes writers wait beyond that. Mounted by root, firnfs lifts the cap for its mount (`max_ratio` of its backing device in `/sys/class/bdi`). Writing 1 GiB in 1 MiB pieces and syncing went from 720 to 830 MiB/s to between 1,190 and 1,540 over four runs; ext4 on a loop-mounted image beside it did 1,160. The sequential-write rows above were measured before this.

The kernel reads ahead on a FUSE mount in pieces of at most 128 KiB whatever the server offers, so a gigabyte read in order was 8,192 requests. Mounted by root, firnfs raises `read_ahead_kb` of the same device to 1 MiB, and the gigabyte is 1,024 requests. Not cached, it read at 0.94 to 1.3 GiB/s before and 1.3 to 1.4 after, two runs each, on a disk whose speed varies by more than that. Over `/dev/fuse`, where a request costs about 28 µs, the saving should be larger; that was not measured.

A sequential write costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. The server's part is 0.24 to 0.29 s per GiB, a copy into the image file's page cache. So the copies, not the device or the commit, are what is left there. A read of 1 GiB that is not cached runs at 1,570 to 2,020 MiB/s, of which the server spends 0.22 s.

Every request that changes something takes one lock, for 2 to 5 microseconds. Two processes creating files in two directories of one volume made 13,700 files a second each, where one alone made 29,600: a thread that found the lock taken went to sleep and was woken across cores. Threads now spin for up to 50 microseconds first, and the two make 18,700 each; two unlinking went from 48,800 each to 63,000, level with one alone. That is as far as one lock goes. Two writers still share it, and so do two volumes.

A queue used to have one thread, and that thread sleeps while the device flushes. A process calling `getxattr` in a loop, which takes 3 µs a call alone, took 35 to 37 µs a call on average and 100 µs at the 99th percentile while another process on the same core ran `write` and `fdatasync` in a loop: each call waited for the flush in progress. The flush takes about 50 µs here; on a drive where it takes milliseconds the wait would be milliseconds. With four threads per queue, one request each, the same calls take 5 µs on average and 28 to 29 at the 99th percentile. Single callers are where they were.

The kernel has a lock of its own per directory. Unless the server says lookups in one directory may run side by side (`FUSE_PARALLEL_DIROPS`), the kernel sends them one at a time, and a caller that finds the directory taken sleeps and is woken across cores. firnfs had dropped that flag when it had one server thread. Looking up names that do not exist in one directory, one process did 250,000 a second, two did 64,000 between them and four did 61,000. With the flag two do 335,000 to 348,000 and four 391,000 to 397,000. Builds, `git status` and searches on two cores did not change measurably in `bench/cases.sh`.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total, against 670 to 690 MiB/s when every request took the lock alone.

A read used to hold the lock while it read the device, and a change waiting for the lock holds back everything behind it. Beside a process reading a 2 GiB file that is not cached, creating empty files in another volume took 41 to 48 µs each, against 13.5 to 14.1 alone, and the server spent 15 to 18 µs in a create where it spends 2. A read now finds its blocks under the lock and reads the device after releasing it ([design.md](design.md#reading)). The same creates take 13.2 to 14.5 µs beside the reader, the server's 1.7 to 1.8, and the reader is no slower: 905 to 967 µs a request against 977 to 1,071. Three runs each way.

A write that ends inside a block used to reach the image file as it was. The host then has to read that block before changing part of it, unless the block is in its page cache, and an image larger than memory mostly is not. On a 4 GiB image written once, applying 11,029 small files spent 1.43 s in writes, 50 µs of each a device read. The store now follows such a write with zeros to the end of its block, in the same device write ([design.md](design.md#write)), and the same work spends 0.23 s. A file whose length is a multiple of 4 KiB never paid this, so the tables of 4 KiB files did not move.

What a write costs the server is mostly that call into the host. Writing a 28 KiB file takes the server 11 to 12 µs, and a 4 KiB file 3. A `pwrite` of 16 KiB over pages the host already caches takes 1.1 µs here, so the rest, about 1 µs per 4 KiB, is the host putting new pages into its cache. Of 15 stack samples taken inside request handling during that work, 9 were in the write to the image file. That is a small sample, and it agrees with the arithmetic. Direct I/O would not pay it, and would not keep a second copy of every file in memory.

Closing the gap needs fewer requests per operation, direct I/O to the device so data is not copied through the page cache twice, and an engine that does not serialize every request behind one lock. [roadmap.md](roadmap.md#performance) has the order.

## Reproducing

| Numbers | How |
| --- | --- |
| Work people pay for | `sudo bench/cases.sh target/release/firnfs`, with io_uring on or off |
| Small files | `sudo bench/small.sh target/release/firnfs` |
| The store alone | `cargo run --release --example bench -- <scratch image path>` |
| Containers | `-test.run Workloads` in `snapshotter/`, see [usage.md](usage.md#containerd) |
| Requests per operation | `firnfs stats <mountpoint>` |
| Volumes, overlayfs, the older ext4 rows, the `/usr` tree, tools | Scripts run by hand that are not in the repository yet |
