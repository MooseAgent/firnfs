# Limits and caveats

The boundary is POSIX, the Open Group Base Specifications ([Issue 8](https://pubs.opengroup.org/onlinepubs/9799919799/), IEEE Std 1003.1-2024). This page keeps two kinds of statement apart.

A limit is something POSIX requires that firnfs does not do, or a bound on what firnfs can hold, survive or run on. Limits are ours to remove, and [roadmap.md](roadmap.md) says which are planned.

A caveat is behaviour POSIX allows that ext4 and the other common Linux filesystems do not show. A program written against ext4 can be surprised by one. It is not an error in firnfs, and most caveats are deliberate.

## Know these first

- The on-disk format will change. An older image is refused, not converted.
- File data has one copy. Every block has a checksum of 32 bits, so damage is an I/O error and not wrong bytes, except for about one damaged block in four billion that has the right sum by chance. The block is lost either way. The metadata has two copies.
- If the server process is killed, everything under the mount fails until the filesystem is mounted again. What was synced is there after that. An upgrade does not need that, and a panic while a request is served costs that request only: see [Another server under a mount](design.md#another-server-under-a-mount).
- Metadata is held in memory, about 470 bytes per file, and has to fit in one log half.
- Changes run one at a time across all volumes, and `fsync` on any file commits everything pending. One busy container slows the others.
- Containers have run only as root, on containerd with runc.

## Stricter than POSIX requires

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.
- A crash leaves all volumes at one moment: a container's files and the layers under it never disagree about when the crash happened.
- A write that does not fit fails with `ENOSPC` and changes nothing. POSIX would allow a short write.

## Limits against POSIX

Each of these is something the standard says shall hold and here does not.

- A `write` into a full filesystem can succeed and lose its data. POSIX says it shall fail with `ENOSPC`. The kernel takes the bytes into its cache and sends them to the server later, and only then is there an answer: from `fsync`, from `close`, or from the next `write` to the file, whichever comes first. The first `write` to an empty file is told at once. ext4 counts free space at every `write`. Other errors of a write from the cache arrive the same way, and a file can show the length it would have had until the kernel drops it. A program that needs to know calls `fsync`, as on any filesystem, or `posix_fallocate` first.
- Reading a file does not mark its access time for update. The time is stored, and `utimensat` sets it. Linux mounted with `noatime` makes the same choice.
- A file's identity is not unique across volumes. POSIX says distinct files shall have distinct pairs of `st_dev` and `st_ino`. Inode numbers are per volume and every volume shows one device number, so a file and the changed copy of it in a fork share a pair. A tool that walks several volumes at once and matches files by that pair, as `tar` and `rsync -H` do for hard links, takes the two for one file. Inside one volume the pair is unique.
- In a fork, `posix_fallocate` holds space for holes and not for data the file inherited. The first write over an inherited block needs a new one and can find the device full.
- A file that was removed while a program has it open can lose what `posix_fallocate` promised it. That takes a device with no other room, and cached writes of other files that wait for some.
- A listing can miss a name. Two names in one directory with the same hash are listed in one reply, and a program whose buffer ends between them misses the second, though the name was there throughout. The two names have to share 63 bits of a keyed hash: for directories of a million names, about one in twenty million has such a pair. See [Directories](design.md#directories).
- Times outside 1677 to 2262 are stored as the nearest end of that range.
- With page sharing, which is the default, three more: see [Page sharing](#page-sharing). `--unshared` has none of them.

## Caveats: allowed by POSIX, unlike ext4

- On an image file, `sync` and `syncfs` write the kernel's pages to the server and do not wait for its commit, which follows within 50 ms. POSIX lets `sync` return before the writes are done. The kernel tells a FUSE server of `sync` only if the mount is backed by a block device, so on a device mounted by root they wait. `fsync` always does.
- A write with `O_DIRECT` is answered when the server has it, not the device. As elsewhere, `fsync` or `O_SYNC` makes it durable, and a device that fails is reported there.
- A write or truncation of a set-uid or set-gid file by a caller without `CAP_FSETID` fails with `ETXTBSY`, where ext4 writes and clears the bits. POSIX says the bits may be cleared by a write, not that they are, and lets an implementation return an error the standard does not list for a function. The reason is in [Set-id files](design.md#set-id-files).
- A file created with set-id bits in its mode starts without them. POSIX leaves the effect of mode bits other than the permission bits at creation unspecified. Set them with `chmod` once the content is written, as `tar`, `cp -a` and `install` do.
- `fsync` on any file commits every pending operation of every volume, in order. There is one history, so one file cannot become durable ahead of an earlier operation on another. The call does more than POSIX asks and can take longer than on ext4 for that reason.
- A directory's link count is 1. firnfs keeps no entries for `.` and `..`, so nothing else links to a directory. POSIX defines the count as the number of hard links and says nothing particular to directories. btrfs reports the same.
- A listing is in hash order under a key drawn at mount, so its order changes from mount to mount. POSIX gives a listing no order.
- The kernel keeps a regular file's size and times and tells the server. Its stamps come from a coarse clock, so two changes a few milliseconds apart can carry the same time. POSIX does not fix a clock's resolution.
- A rename or a hard link from one volume to another fails with `EXDEV`, though both show one device number. Volumes are separate filesystems in this respect, as subvolumes of btrfs are.
- An empty file shows one 512-byte block. `tar -S` takes a file with none for one large hole, and the kernel can hold data for a file that the server has not seen.

## Outside POSIX

Linux interfaces that the standard does not define.

- No POSIX ACLs; despite the name they come from a draft that was withdrawn. The two ACL attribute names are refused, because an ACL would be stored and not enforced.
- Other extended attributes are stored. A value is at most 64 KiB, and a node's names at most 64 KiB together.
- `fallocate` allocates, punches holes and zeroes ranges. `FALLOC_FL_KEEP_SIZE` holds no space past the end of the file. Collapsing and inserting ranges are refused with `EOPNOTSUPP`. On a set-uid or set-gid file the call is refused like an unprivileged write, whoever asks, because the request does not say who does.
- `SEEK_HOLE` and `SEEK_DATA` answer as if a file had no holes. The kernel asks the server without sending the pages it holds first (`fuse_lseek` in Linux 6.18), so a true answer could skip data written a moment before.
- `copy_file_range` copies through the kernel's cache, and shares no blocks.
- `renameat2` takes `RENAME_NOREPLACE` and refuses `RENAME_EXCHANGE` and `RENAME_WHITEOUT` with `EINVAL`. `O_TMPFILE` is refused.
- No file handles that outlive the kernel's cache of a file, so the mount cannot be exported over NFS.
- File locks are the kernel's, kept on this machine. That is all one mount needs.
- Permission checks are done by the kernel (`default_permissions`).
- Rootless containers, user namespaces and id-mapped mounts have not been tried: see [Containers](#containers).

## Test suites

Three suites that other people wrote run in CI. What is known to fail is listed with its reason in `suites/*.known`, and any other failure fails the build.

- [pjdfstest](https://github.com/pjd/pjdfstest), on what POSIX says of the calls that change a tree: 8,798 tests, of which 4 fail, all in `rename/24`. It expects a directory's link count to follow its subdirectories.
- [xfstests](https://github.com/kdave/xfstests), which Linux's own filesystems are tested with, group `quick` on two block devices, some of them cut off or broken in the middle of a test. 256 tests apply and 18 fail. Five expect set-id bits to be cleared by a write that is refused here. Five need file handles. Four cut the device off and expect a direct write to fail at once, or changes to work again without a remount. The others are one each on a full device told of twice, times past 2262, I/O charged to a cgroup, and a read that is to move the access time. Most of those that do not apply need blocks shared between files, encryption, quotas or ACLs.
- fsx and fsstress side by side, with the server upgraded all through every second round, the filesystem unmounted or its server killed after each, and every name, attribute and byte compared.

PostgreSQL runs there too, with the server killed under it and every commit it acknowledged looked for afterwards.

`suites/age.sh` ages one server. What a server has been through counts in requests, forks and checkpoints more than in days, so they come as fast as they can: small requests of many kinds, sandboxes forked, changed and dropped, and streams. After each round everything made in it is removed, and the free blocks have to be what they were to the block, with no more descriptors or threads. CI does 15 minutes of it on each push and five hours a week. The longest run so far is 90 minutes on two cores: 401 million requests and 70,583 sandboxes, with at most 377 MiB of memory in the server. In a run of 25 rounds the allocator counted 36 to 37 MB in use after each, while the process held 61 to 140 MiB: what grows is fragments. On the four cores of a CI runner the process held 150 to 256 MiB after 24 to 26 rounds, in seven runs. The suite sees only what the process holds, so its bound on memory is loose: four times what was held after the first round, and 256 MiB. A leak of a few megabytes a round passes it. A heap profile over 3,000 forks that each got a file and were dropped showed nothing left behind but the number of each volume, about 20 bytes. This is one small machine for an hour and a half. It says nothing of many cores, large disks or weeks.

`suites/image.sh` runs the server from its container image, with the privileges [usage.md](usage.md#docker) lists and with the least of them. It gives a fork to another container, kills the server and starts the next where the mount was left, puts a new copy of the program in the server's place without unmounting, and checks every block.

The build of a release is a workload as well ([release.md](release.md)). containerd unpacks the Rust and Go toolchain images into volumes, and firnfs and the snapshotter are compiled in forks, from a server and a snapshotter that run from the image. The two programs have to be the same byte for byte as a build on overlayfs, and every block is checked afterwards. In one CI run on x86-64 the build took 61 and 63 s on firnfs and 65 s on overlayfs, and on arm64 50 and 51 s against 48 s, with the pulls included. A compiler mostly computes, so this says that a build gets the right bytes and is not held up, and little about speed.

## What was tried by hand

These ran once or a few times on two cores, 8 GB of memory and a virtual disk, with the filesystem checked afterwards.

- `stress-ng`, all its filesystem and I/O stressors with `--verify`, eight processes each.
- `fio` with a CRC-32C of every block: nine patterns from random 4 KiB to 4 MiB streams, direct, cached and mapped, by up to 64 processes.
- RocksDB with 8 million writes, its compactions and four threads, then every checksum.
- The server killed 110 times at a random moment under four writers that sync each file, `fsstress`, a stream and forks, in 50 of them while it was upgraded all the time: every one of about 80,000 files that an `fsync` had answered for was there with its bytes.
- 226 upgrades in two minutes under fsx, `fsstress`, SQLite, and programs that hold unnamed files, maps and locks.
- A modelled device, made by a library that gives the server's writes and flushes a rate, a latency, stalls and refusals. From 50 MB/s to 2 GB/s streams got the rate of the device, and got it again within half a second after the device stood still for 10 s. After a refusal every write fails at once and reads go on.
- A device that is nearly full, while up to 40 programs write, sync and remove files and 40 more allocate and remove theirs: of 7,740 files written and 7,740 allocated, none was refused.
- 116 upgrades with writes waiting for a slow device, every block compared afterwards.
- The server short of what it needs: 10% of a core, a memory limit of 48 MiB, a memory limit shared with the program that writes, sixteen busy loops on its cores, stopped and continued, and the clock set back and forth.
- Extremes: a million files in one directory, 3,000 directories deep, 65,000 names of one file, 5,000 forks of a volume, 500 forks in a line.

## Volumes

Volumes are firnfs's own, so nothing outside defines how they should behave. These are the edges.

- A write the kernel still holds for an open file when its volume is sealed is refused afterwards. See [usage.md](usage.md#writes-held-by-the-kernel).
- A dropped volume's number cannot be given to a new fork until the filesystem is mounted again. The kernel may still cache what was under it.
- A volume taking a tar stream answers `EBUSY` to everything else until the stream ends, and takes one only while the kernel holds nothing of it but its root. See [design.md](design.md#layers-as-streams).
- A volume's usage counts what it changed since it was forked: a file counts by the blocks the volume wrote, and a file it only renamed or chmodded counts as a node with no bytes. There are no quotas.

## Page sharing

Forks share one page cache for the files they have not changed. The kernel was not designed for that, and it has costs. `firnfs mount --unshared` has none of them. [Sharing between forks](design.md#sharing-between-forks) explains why they happen.

Three are limits against POSIX, all about a file a fork inherited and is changing for the first time:

- A descriptor opened before the change keeps reading the file as the fork inherited it. POSIX has a read see an earlier write to the same file.
- A change through a read-only descriptor, such as `fchmod`, fails with `ESTALE`. The same change by path works. `systemd-tmpfiles` changes modes this way, so its `z` and `Z` lines fail on files that came with the image, with "Stale file handle". systemd itself boots and reports `running`.
- If the file has several names, its other names in that fork follow a moment later. Until the kernel has dropped them they show the file as the fork inherited it, content and link count. The window is the time one message takes to reach the kernel; the tests wait for it.

The rest are caveats or costs:

- Opening a file costs a round trip to the server.
- When a fork removes, renames or links a name of a file it shares, the change time the kernel shows for that file moves in the other forks as well, until the kernel drops the inode. Its link count reads one lower there for a moment, until the kernel has asked again. The stored attributes stay as they were.
- A first change to a file made from outside a mount namespace takes off a mount that namespace has on the file. For a container that means a write from the host to a file such as `/etc/hosts` in the container's volume. We have not seen containerd or runc do this to a running container.

## Memory

- Metadata is held in memory: the trees, one entry per file block, and one bit per device block for the allocator (32 MiB per TiB).
- A file costs about 470 bytes with its name, measured with 300,000 empty files in 300 directories after a mount, and about 90 more while the kernel holds it. A block of data adds 16 bytes. Forks share what they have not changed.
- A block map holds one entry per block that the file holds or has reserved, 4 MiB for a 1 GiB file, however few runs the file is in on the device. Holes take no memory. Blocks scattered one by one over a long file cost up to 4 KiB each, because a leaf of the map covers 1 MiB.
- A change to a file in a fork copies about 4 KiB of its block map, whatever the file's length. A change to a directory in a fork copies the path to the name in its table: the first name made in a forked directory of 300,000 took 0.07 ms.
- Extended attributes are held in memory and in the log whole, with the rest of the metadata.
- A checkpoint needs about as much memory as the metadata again while it runs, because it builds the new log's tree beside the live one to check them equal. What changes in the meantime is held in both forms. With 300,000 files the server had 172 MiB at rest and 581 at the peak, while a program changed every file over and over.
- A file's data can be in the page cache twice, once under the mount and once under the image. The kernel lets go of what was not used lately, whichever it is.

## Concurrency

- Changes run one at a time across all volumes. Reads run in parallel with each other. A read finds its blocks between changes and reads the device beside them.
- A checkpoint is built beside the running filesystem and stops it for two short steps, together about 2 ms with 300,000 files. If the log or the device fills up before one is ready, every request waits for a whole one. A checkpoint's last step waits for the device reads in flight.
- Nothing waits for a commit's flush, only for its two short steps.
- Over io_uring, writers that are faster than the device hold up other requests from the same core, once four of their writes wait there. With 32 direct streams on two cores and a modelled device of 400 MB/s, a lookup took 0.2 s at the median and 3.3 s at the 99th percentile. Over `/dev/fuse` it took 0.15 and 7.7 ms.
- Up to 32 writes that wait for the device are held in memory, 1 MiB each at most.

## Space and the log

- A checkpoint rewrites the metadata log: every volume as what sets it apart from its parent. A mount replays it. Both grow with what volumes changed, not with the number of forks or the amount of data.
- Each log half is 1/64 of the device, at least 1 MiB, the share ext4 gives its inodes by default. What every volume changed has to fit in one half. That is about 75 bytes and the name for each file: a million files with names of 40 bytes take 113 MB, which a device of 8 GB has room for.
- When the log is nearly full, changes that add something fail with `ENOSPC` first, and removing files, truncating and dropping volumes still work. In a fork the removal of an inherited file is itself a record, so removing a million of them can run out of log too. Dropping the fork always works.
- Space freed by an overwrite, a truncate, an unlink or a drop comes back at the next checkpoint. One runs when the device is short of blocks.
- A 256th of the data blocks, at most 256 MiB, is held back for writes over data that is already there, so that those do not fail on a full device.
- A truncation needs no free block.
- A write that does not cover whole blocks reads the edge blocks first.
- A file is at most 16 TiB long less one block, and has at most 65,000 names, both as on ext4. The kernel takes a `write` past that length into its cache, and `fsync` or `close` then says `EFBIG`.
- The device is not told which blocks are free. There is no `fstrim`, and a sparse image file does not shrink.
- A filesystem cannot be resized.
- An image or a device mounts once.

## Failures

Each is tried in `crates/firnfs/tests` (`power`, `damage`, `full`, `server`) or in `suites/`.

| What breaks | What follows |
| --- | --- |
| Power, or the host's kernel | The filesystem comes back at the last commit, which holds everything synced |
| The server is killed | The same. Until the next mount every call on the old one fails with `ENOTCONN`, and containers on it have to be started again |
| A panic while a request is served | The request fails with `EIO` and the server starts anew under the mount. A panic in the core ends the server, as if it were killed |
| A data block | Reads of it fail with `EIO`. The server names the file, the place in it and the place in the image. Writing the block again mends it |
| The metadata log | A mount puts it back from its second copy, and damage found under a mount is written anew from memory. If both copies are damaged in one place the image is refused, and no tool reads around that |
| A head block | Each head is stored twice in its block, and there are two |
| A write or a flush that the device refuses, also when the disk that holds a sparse image is full | Changes in every volume fail with `EIO` from then on, reads go on, and the server says what the device said. A remount recovers the last commit |

Two cases are not covered:

- The second copy of the log is up to 128 KiB behind while changes arrive, until a second passes without any, and there is none while a checkpoint is being written. Damage to the newest commit in that time cannot be told from a commit a crash cut short, so a mount returns the commit before it and says that it did. After an unmount the copy is complete.
- A device that reports a flush it has not done. Nothing here notices.

## Containers

- Containers have run as root on containerd with runc: see [usage.md](usage.md#containerd) for what the test covers. Rootless containers and user namespaces have not been tried, and the server does not ask the kernel for id-mapped mounts. With Docker a volume has been bound into containers as a directory ([usage.md](usage.md#docker)). Docker's own storage on firnfs and Kubernetes have not been tried.
- An image whose services depend on `systemd-tmpfiles` `z` or `Z` lines needs `--unshared`. See [Page sharing](#page-sharing).
- containerd removes a snapshot in the background, so a removed container's volume is dropped a moment after the removal returns.
- A snapshot's name and its volume are recorded in two places, containerd's database and the filesystem. A crash between the two can leave a volume no snapshot names. It is dropped when its number comes round again.

## Platform

- Linux only, through FUSE. A request is a round trip to user space, so an operation on a small file takes three to six times as long as on ext4. See [performance.md](performance.md).
- The kernel has to speak FUSE protocol 7.36 or later, which Linux 5.17 does.
