# Limits

What firnfs does differently from other Linux filesystems, and what it cannot do yet. [roadmap.md](roadmap.md) says what is planned.

## Where firnfs is stricter than POSIX requires

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.
- A crash leaves all volumes at one moment: a container's files and the layers under it never disagree about when the crash happened.

## Differences from POSIX

- With page sharing on, a descriptor opened before a file's first change in its fork keeps reading the file the fork inherited, a change through a read-only descriptor to such a file fails with `ESTALE`, and a first change made from outside a mount namespace takes off a mount that namespace has on the file. See [Sharing between forks](design.md#sharing-between-forks). `--unshared` has none of these.
- Inode numbers are per volume. Two volumes show the same number for a file one was forked with, on one device number. Tools that walk several volumes at once and match files by device and inode will take a file and its fork's changed copy for one file.
- A write or truncation of a set-uid or set-gid file by a caller without `CAP_FSETID` fails with `ETXTBSY`. Linux would clear the bits and go on. See [Set-id files](design.md#set-id-files).
- A file created with set-id bits in its mode starts without them. Set them with `chmod` once the content is written.
- No rename or hard link from one volume to another. Both fail with `EXDEV`.
- No access time. `atime` is reported as `mtime`.
- No POSIX ACLs. The two ACL attribute names are refused, because an ACL would be stored and not enforced. Other extended attributes are stored. A value is at most 64 KiB, and a node's names at most 64 KiB together.
- No file locks beyond what the kernel does locally.
- A directory's link count is 1.
- Permission checks are done by the kernel (`default_permissions`).
- `fsync` on any file commits every pending operation of every volume, in order. There is one history, so one file cannot become durable ahead of an earlier operation on another.

## Memory

- Metadata is held in memory: the trees, one extent per file block, and one byte per device block for the allocator (256 MiB per TiB).
- A file costs about 575 bytes with its name, measured with 200,000 empty files in 200 directories. A block of data adds 16 bytes. Forks share what they have not changed.
- A block map holds one entry per block, 4 MiB for a 1 GiB file, however few runs the file is in on the device.
- A change to a file in a fork copies 8 KiB of its block map, plus 8 bytes per 2 MiB of the file's length. A change to a directory copies its table of names if a fork shares it.
- Extended attributes are held in memory and in the log whole, with the rest of the metadata.

## Concurrency

- Changes run one at a time across all volumes. Reads run in parallel with each other, not with a change. One busy container slows the others.
- Operations of every volume wait while a checkpoint is in progress. They do not wait for a commit's flush, only for its two short steps.

## Space and the log

- A checkpoint rewrites the metadata log: every volume as what sets it apart from its parent. Mount replays it. Both grow with what volumes changed, not with the number of forks or the amount of data.
- Each log half is 1/64 of the device, at least 1 MiB. What every volume changed has to fit in one half.
- Space freed by an overwrite, a truncate, an unlink or a drop comes back at the next checkpoint. A full device triggers one.
- A write that fills the device part-way fails with `ENOSPC` and can leave its first part applied.
- A write that does not cover whole blocks reads the edge blocks first.
- A filesystem cannot be resized.

## Failures

- There is one copy of the metadata. An unreadable sector in the log or under both heads loses every volume.
- Damage to the newest commit, as opposed to a crash, is not reported: recovery returns the commit before it. File data is checked only where the newest head vouches for it.
- After the first I/O error the store stops writing to the device, and later mutations in every volume fail with `EIO`. A remount recovers the last commit.
- If the server process dies, every container on it loses its root until the filesystem is mounted again.

- `fallocate` moves the end of a file and sets nothing aside: a later write into the range can still find the device full. Punching holes and zeroing ranges are refused with `EOPNOTSUPP`. On a set-uid or set-gid file it is refused like an unprivileged write, whoever asks, because the request does not say who does.
- `--writeback-cache` fails two of the mount tests: one compares times at a finer grain than the kernel keeps them at when it owns them, and in the other a file's link count reads 0 where it is 1. The cause of the second is not known yet. CI does not run the tests with this option.

- A listing is in hash order under a key drawn at mount, so its order changes from mount to mount. Two names in one directory with the same hash are listed in one reply, and a program whose buffer ends between them misses the second. See [Directories](design.md#directories).

## Containers

- Containers have run as root on containerd with runc: see [usage.md](usage.md#containerd) for what the test covers. Rootless containers and user namespaces have not been tried, and the server does not ask the kernel for id-mapped mounts. Docker and Kubernetes have not been tried.
- With page sharing on, `systemd-tmpfiles` fails on `z` and `Z` lines for files that came with the image, with "Stale file handle". systemd boots and reports `running`. An image whose services depend on those lines needs `--unshared`.
- With page sharing on, writing to a file in a container's volume from the host takes off a mount the container has on that file. We have not seen containerd or runc do this to a running container.
- containerd removes a snapshot in the background, so a removed container's volume is dropped a moment after the removal returns.
- A volume's usage counts what it changed since it was forked: a file counts by the blocks the volume wrote, and a file it only renamed or chmodded counts as a node with no bytes. There are no quotas.
- A snapshot's name and its volume are recorded in two places, containerd's database and the filesystem. A crash between the two can leave a volume no snapshot names. It is dropped when its number comes round again.

## Platform

- Linux only, through FUSE. Metadata operations are several times slower than on an in-kernel filesystem. See [performance.md](performance.md).
- The kernel has to speak FUSE protocol 7.36 or later, which Linux 5.17 does.
