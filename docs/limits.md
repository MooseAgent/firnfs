# Limits

What firnfs does differently from other Linux filesystems, and what it cannot do yet. [roadmap.md](roadmap.md) says what is planned.

## Know these first

- The on-disk format will change. An older image is refused, not converted.
- There is one copy of the metadata. An unreadable sector in the log or under both heads loses every volume.
- Metadata is held in memory, about 575 bytes per file, and has to fit in one log half.
- Changes run one at a time across all volumes, and `fsync` on any file commits everything pending. One busy container slows the others.
- If the server process dies, every container on it loses its root until the filesystem is mounted again.
- Containers have run only as root, on containerd with runc.

## Where firnfs is stricter than POSIX requires

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.
- A crash leaves all volumes at one moment: a container's files and the layers under it never disagree about when the crash happened.

## Differences from Linux filesystems

- A write or truncation of a set-uid or set-gid file by a caller without `CAP_FSETID` fails with `ETXTBSY`. Linux would clear the bits and go on. See [Set-id files](design.md#set-id-files).
- A file created with set-id bits in its mode starts without them. Set them with `chmod` once the content is written.
- `fallocate` moves the end of a file and sets nothing aside: a later write into the range can still find the device full. Punching holes and zeroing ranges are refused with `EOPNOTSUPP`. On a set-uid or set-gid file it is refused like an unprivileged write, whoever asks, because the request does not say who does.
- `fsync` on any file commits every pending operation of every volume, in order. There is one history, so one file cannot become durable ahead of an earlier operation on another.
- No rename or hard link from one volume to another. Both fail with `EXDEV`.
- Inode numbers are per volume. Two volumes show the same number for a file one was forked with, on one device number. Tools that walk several volumes at once and match files by device and inode will take a file and its fork's changed copy for one file.
- No access time. `atime` is reported as `mtime`.
- The kernel keeps a regular file's size and times and tells the server. Its stamps come from a coarse clock, so two changes a few milliseconds apart can carry the same time.
- A write the kernel still holds for an open file when its volume is sealed is refused afterwards. See [usage.md](usage.md#writes-held-by-the-kernel).
- A dropped volume's number cannot be given to a new fork until the filesystem is mounted again. The kernel may still cache what was under it.
- No POSIX ACLs. The two ACL attribute names are refused, because an ACL would be stored and not enforced. Other extended attributes are stored. A value is at most 64 KiB, and a node's names at most 64 KiB together.
- No file locks beyond what the kernel does locally.
- A directory's link count is 1.
- A listing is in hash order under a key drawn at mount, so its order changes from mount to mount. Two names in one directory with the same hash are listed in one reply, and a program whose buffer ends between them misses the second. See [Directories](design.md#directories).
- Permission checks are done by the kernel (`default_permissions`).

## Page sharing

Forks share one page cache for the files they have not changed. The kernel was not designed for that, and it has costs. `firnfs mount --unshared` has none of them. [Sharing between forks](design.md#sharing-between-forks) explains why they happen.

- Opening a file costs a round trip to the server.
- When a fork first changes a file that has several names, its other names in that fork follow a moment later. Until the kernel has dropped them they show the file as the fork inherited it, content and link count. The window is the time one message takes to reach the kernel; the tests wait for it. See [roadmap.md](roadmap.md#before-it-holds-data-you-care-about).
- When a fork removes, renames or links a name of a file it shares, the change time the kernel shows for that file moves in the other forks as well, until the kernel drops the inode. Its link count reads one lower there for a moment, until the kernel has asked again. The stored attributes stay as they were.
- A descriptor opened before a file's first change in its fork keeps reading the file the fork inherited.
- A change through a read-only descriptor to a file the fork has not changed yet fails with `ESTALE`. The same change by path works. `systemd-tmpfiles` changes modes this way, so its `z` and `Z` lines fail on files that came with the image, with "Stale file handle". systemd itself boots and reports `running`.
- A first change to a file made from outside a mount namespace takes off a mount that namespace has on the file. For a container that means a write from the host to a file such as `/etc/hosts` in the container's volume. We have not seen containerd or runc do this to a running container.

## Memory

- Metadata is held in memory: the trees, one extent per file block, and one byte per device block for the allocator (256 MiB per TiB).
- A file costs about 575 bytes with its name, measured with 200,000 empty files in 200 directories. A block of data adds 16 bytes. Forks share what they have not changed.
- A block map holds one entry per block, 4 MiB for a 1 GiB file, however few runs the file is in on the device.
- A change to a file in a fork copies 8 KiB of its block map, plus 8 bytes per 2 MiB of the file's length. A change to a directory copies its table of names if a fork shares it.
- Extended attributes are held in memory and in the log whole, with the rest of the metadata.
- A checkpoint needs about as much memory as the metadata again while it runs, and every request waits for it. It builds the new log's tree beside the live one to check them equal. Measured with 300,000 empty files in one volume, in a process that had just created them: 216 MiB at rest, 416 MiB at the peak, 0.9 s. One runs when the log has doubled and grown by up to 32 MiB more ([design.md](design.md#checkpoint)); a mount runs one only if the log it finds is due.
- The code that plans a checkpoint is not proved. The store checks every plan, so a wrong one changes nothing, but the log is then not compacted, and once it is full writes fail with `ENOSPC`. The server says so on standard error.

## Concurrency

- Changes run one at a time across all volumes. Reads run in parallel with each other, not with a change.
- Operations of every volume wait while a checkpoint is in progress. They do not wait for a commit's flush, only for its two short steps.

## Space and the log

- A checkpoint rewrites the metadata log: every volume as what sets it apart from its parent. Mount replays it. Both grow with what volumes changed, not with the number of forks or the amount of data.
- Each log half is 1/64 of the device, at least 1 MiB. What every volume changed has to fit in one half.
- Space freed by an overwrite, a truncate, an unlink or a drop comes back at the next checkpoint. A full device triggers one.
- A write that does not fit fails with `ENOSPC` and changes nothing. A truncation needs no free block.
- A write that does not cover whole blocks reads the edge blocks first.
- A filesystem cannot be resized.
- A volume's usage counts what it changed since it was forked: a file counts by the blocks the volume wrote, and a file it only renamed or chmodded counts as a node with no bytes. There are no quotas.

## Failures

- There is one copy of the metadata. An unreadable sector in the log or under both heads loses every volume.
- Damage to the newest commit, as opposed to a crash, is not reported: recovery returns the commit before it. File data is checked only where the newest head vouches for it.
- After the first I/O error the store stops writing to the device, and later mutations in every volume fail with `EIO`. A remount recovers the last commit.
- If the server process dies, every container on it loses its root until the filesystem is mounted again.

## Containers

- Containers have run as root on containerd with runc: see [usage.md](usage.md#containerd) for what the test covers. Rootless containers and user namespaces have not been tried, and the server does not ask the kernel for id-mapped mounts. Docker and Kubernetes have not been tried.
- An image whose services depend on `systemd-tmpfiles` `z` or `Z` lines needs `--unshared`. See [Page sharing](#page-sharing).
- containerd removes a snapshot in the background, so a removed container's volume is dropped a moment after the removal returns.
- A snapshot's name and its volume are recorded in two places, containerd's database and the filesystem. A crash between the two can leave a volume no snapshot names. It is dropped when its number comes round again.

## Platform

- Linux only, through FUSE. Metadata operations are several times slower than on an in-kernel filesystem. See [performance.md](performance.md).
- The kernel has to speak FUSE protocol 7.36 or later, which Linux 5.17 does.
