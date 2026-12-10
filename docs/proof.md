# What is proved

What firnfs guarantees, what the proof covers, and what it rests on.

## Guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time. This holds across volumes: all of them recover to the same moment.

Stated against the model: the durable state is always a prefix of the operation history, cut at a commit. A crash during a commit keeps all of its batch or none.

A sealed volume never changes. A file that a fork inherited and has not changed is, byte for byte, the file its owner has.

## Proved

`cargo verus verify -p firn-core` checks these, with no `assume` or `admit` in the crate:

- Every edit keeps a tree well-formed: no dangling name, no stale link, and at most one name for a directory (`model/laws.rs`).
- Every set of volumes a history can build is sound (`model/lineage.rs`): each tree is well-formed, each volume but the first was forked from a sealed one, and a sealed volume stays as it is for as long as it exists.
- Each node records its owner, the volume that last changed it, and a fork inherits nodes with their owners. Proved: a node equals the node its owner has at that inode, and an owner other than the volume itself is sealed (`owner_has_it`). So two volumes that hold a file with the same owner hold the same file, and nothing can change it. The mount relies on this to let forks share cached pages.
- A fork copies no node. The nodes of a tree are a persistent 64-way trie, proved against a plain map (`tree/nodes.rs`); a fork shares the whole trie and a change copies one path. A file's block map is a vector in chunks behind shared pointers, proved against a plain sequence (`tree/blocks.rs`): a copy shares every chunk and a change copies one.
- No edit closes a loop of parent links. A ranking exists in which every linked directory sits one above its parent, and each edit keeps one (`model/acyclic.rs`). Removing the ancestor check from `rename` makes this proof fail.
- The in-memory volumes do what the model prescribes for every operation: the same new state on success, the same error and an unchanged state on failure (`tree/fs.rs`, `tree/volumes.rs`). File contents are part of this: a file is a map from blocks to device extents, and its bytes are defined by reading those extents from the device (`tree/file.rs`).
- Decoding a log inverts encoding it (`wire/`).
- The directory map is a hash table proved against a plain map (`tree/names.rs`).
- A data write never changes the durable volumes or the current ones. It only touches blocks the allocator had free, and no file refers to a free block (`store/marks.rs`, `store/image.rs`).
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in two steps (`seal` and `settle` in `store/store.rs`), and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps every volume. Each state a crash could leave recovers to the old history or to a history whose replay is the current state (`Store::checkpoint_within`). The check that the new history rebuilds the current state compares a fork with its parent and skips what the two share, so it takes time in what volumes changed (`levels_alike_since`).
- Recovery returns the history of the newest head the device bears out: the log has the digest the head names, and so does the data that head vouches for. Data a head does not vouch for was durable before the head was written. After any crash that is the durable history, alone or with the whole batch in flight. The volumes recovery builds are the replay of that history.
- A write or a truncation at any offset does what `pwrite` and `ftruncate` do (`model/posix.rs`, `store/posix.rs`). The tree only replaces whole blocks, so the store widens a change to the block edges with the bytes already there, and the proof says the widened change is the asked one.
- `lookup` and `read` return what the model says, with `read` fetching the bytes from the device (`model/query.rs`, `tree/fs.rs`, `store/store.rs`).

## Trusted

- Verus, Z3, and rustc.
- The model in `model/`. It is the definition of correct, so it has to be read.
- The device model in `disk/mod.rs`: an unflushed body write may leave any bytes in its range, and a flush makes durable everything written before it began. An unflushed write to a head slot leaves the old head, the new one, or bytes whose trailing digest does not match them. Bytes written while a flush runs are not covered by it. The store is told a flush finished by a token that only waiting on that flush produces. `disk/file.rs` implements the model over a file with no proof.
- BLAKE3, in two ways (`hash.rs`). The `blake3` crate computes it, with no proof. And the proof assumes that two different inputs never have the same digest. That is false as mathematics and is the standard cryptographic assumption: nobody can find such a pair.
- The specifications vstd assumes of the Rust standard library, and three of our own for `Arc` (`tree/arc.rs`): a value reached through a shared pointer is the value put there, whether it is borrowed in place, copied out, or found to be the same allocation.
- All of `crates/firn-fuse`, which speaks the FUSE protocol to the kernel, and all of `crates/firnfs`: the FUSE adapter, the lock, the names it gives new inodes and volumes, the table of what the kernel's ids stand for, and the translation of nodes into attributes and directory listings.
- The kernel's retry after `ESTALE`, which the first write through a fork depends on (see [Sharing between forks](design.md#sharing-between-forks)).
- `snapshotter/`, the containerd snapshotter. It is a thin Go program with no proof.

## Not proved

- Attributes and directory listings. The shell builds them from the verified tree with no proof.
- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- Detection of damage that is not a crash. The model has no bit rot. In practice the digests catch damage to a head, to the log, and to the hashed data of the newest commit. Damage to the newest commit looks like a crash that tore it, so recovery falls back to the commit before it. Damage to anything older in the log is reported. Data blocks of older commits are not checked.
- The checkpoint planner (`tree/plan.rs`). It does not need a proof: the store replays its output and compares the result with the real volumes, so a wrong plan fails the checkpoint and changes nothing.
- That a write, a truncate or a new owner takes a file's capabilities and set-id bits. The kernel leaves that to the server (`FUSE_HANDLE_KILLPRIV_V2`) and the shell does it with no proof.
- That the mount shares a file between forks only when the core says it may. The theorem is proved; the code that keys the kernel's inodes by owner is in the shell.
