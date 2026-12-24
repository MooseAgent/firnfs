use crate::abi::*;
use std::mem::size_of;

/// positive
pub type Errno = i32;

/// in place of one: not now. nothing was changed, and the same request
/// comes again a moment later
pub const LATER: Errno = 0;

/// names arrive without NUL
pub enum Op<'a> {
    Lookup {
        name: &'a [u8],
    },
    Forget {
        nlookup: u64,
    },
    BatchForget {
        items: &'a [u8],
    },
    Getattr(GetattrIn),
    Setattr(SetattrIn),
    Readlink,
    Symlink {
        name: &'a [u8],
        target: &'a [u8],
    },
    Mknod {
        args: MknodIn,
        name: &'a [u8],
    },
    Mkdir {
        args: MkdirIn,
        name: &'a [u8],
    },
    Unlink {
        name: &'a [u8],
    },
    Rmdir {
        name: &'a [u8],
    },
    Rename {
        args: Rename2In,
        name: &'a [u8],
        newname: &'a [u8],
    },
    /// new name is under the request's directory
    Link {
        target: u64,
        name: &'a [u8],
    },
    Open(OpenIn),
    Release,
    Read(ReadIn),
    Write {
        args: ReadIn,
        data: &'a [u8],
    },
    Statfs,
    Setxattr {
        flags: u32,
        name: &'a [u8],
        value: &'a [u8],
    },
    /// size 0: asks the length
    Getxattr {
        size: u32,
        name: &'a [u8],
    },
    Listxattr {
        size: u32,
    },
    Removexattr {
        name: &'a [u8],
    },
    Fsync,
    Fallocate(FallocateIn),
    Opendir,
    /// `plus`: every entry with what a lookup would answer
    Readdir {
        args: ReadIn,
        plus: bool,
    },
    Releasedir(ReleaseIn),
    Fsyncdir,
    /// only for a mount backed by a device, as the next
    Syncfs,
    /// last request: `umount` waits for the answer
    Destroy,
    /// restricted ioctl. reply carries up to `out_size`
    Ioctl {
        cmd: u32,
        out_size: u32,
        data: &'a [u8],
    },
    Create {
        args: CreateIn,
        name: &'a [u8],
    },
    /// interrupt or unknown opcode
    Other,
}

impl Op<'_> {
    pub fn wants_reply(&self) -> bool {
        !matches!(self, Op::Forget { .. } | Op::BatchForget { .. })
    }
}

pub(crate) fn read<T: Pod>(bytes: &[u8]) -> Option<T> {
    // SAFETY: length checked, any bits valid, unaligned read
    (bytes.len() >= size_of::<T>()).then(|| unsafe { bytes.as_ptr().cast::<T>().read_unaligned() })
}

fn name(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = bytes.iter().position(|byte| *byte == 0)?;
    Some((&bytes[..end], &bytes[end + 1..]))
}

/// io_uring delivers this part apart from the rest
pub fn fixed_len(opcode: u32) -> usize {
    match opcode {
        FORGET => size_of::<ForgetIn>(),
        BATCH_FORGET => size_of::<BatchForgetIn>(),
        GETATTR => size_of::<GetattrIn>(),
        SETATTR => size_of::<SetattrIn>(),
        MKNOD => size_of::<MknodIn>(),
        MKDIR => size_of::<MkdirIn>(),
        RENAME => size_of::<RenameIn>(),
        RENAME2 => size_of::<Rename2In>(),
        READ | WRITE | READDIR | READDIRPLUS => size_of::<ReadIn>(),
        SETXATTR | GETXATTR | LISTXATTR => size_of::<GetxattrIn>(),
        LINK => size_of::<LinkIn>(),
        OPEN | OPENDIR => size_of::<OpenIn>(),
        RELEASE | RELEASEDIR => size_of::<ReleaseIn>(),
        IOCTL => size_of::<IoctlIn>(),
        FALLOCATE => size_of::<FallocateIn>(),
        CREATE => size_of::<CreateIn>(),
        INIT => size_of::<InitIn>(),
        _ => 0,
    }
}

/// None: shorter than opcode requires
pub fn decode<'a>(opcode: u32, fixed: &[u8], rest: &'a [u8]) -> Option<Op<'a>> {
    Some(match opcode {
        LOOKUP => Op::Lookup {
            name: name(rest)?.0,
        },
        FORGET => Op::Forget {
            nlookup: read::<ForgetIn>(fixed)?.nlookup,
        },
        BATCH_FORGET => {
            let count = read::<BatchForgetIn>(fixed)?.count as usize;
            Op::BatchForget {
                items: rest.get(..count.checked_mul(size_of::<ForgetOne>())?)?,
            }
        }
        GETATTR => Op::Getattr(read(fixed)?),
        SETATTR => Op::Setattr(read(fixed)?),
        READLINK => Op::Readlink,
        SYMLINK => {
            let (name, rest) = name(rest)?;
            Op::Symlink {
                name,
                target: self::name(rest)?.0,
            }
        }
        MKNOD => Op::Mknod {
            args: read(fixed)?,
            name: name(rest)?.0,
        },
        MKDIR => Op::Mkdir {
            args: read(fixed)?,
            name: name(rest)?.0,
        },
        UNLINK => Op::Unlink {
            name: name(rest)?.0,
        },
        RMDIR => Op::Rmdir {
            name: name(rest)?.0,
        },
        RENAME | RENAME2 => {
            let args = match opcode {
                RENAME => Rename2In {
                    newdir: read::<RenameIn>(fixed)?.newdir,
                    ..Default::default()
                },
                _ => read(fixed)?,
            };
            let (name, rest) = name(rest)?;
            Op::Rename {
                args,
                name,
                newname: self::name(rest)?.0,
            }
        }
        LINK => Op::Link {
            target: read::<LinkIn>(fixed)?.oldnodeid,
            name: name(rest)?.0,
        },
        OPEN => Op::Open(read(fixed)?),
        RELEASE => Op::Release,
        READ => Op::Read(read(fixed)?),
        WRITE => {
            let args: ReadIn = read(fixed)?;
            Op::Write {
                args,
                data: rest.get(..args.size as usize)?,
            }
        }
        STATFS => Op::Statfs,
        SETXATTR => {
            let args: GetxattrIn = read(fixed)?;
            let (name, rest) = name(rest)?;
            Op::Setxattr {
                flags: args.padding,
                name,
                value: rest.get(..args.size as usize)?,
            }
        }
        GETXATTR => Op::Getxattr {
            size: read::<GetxattrIn>(fixed)?.size,
            name: name(rest)?.0,
        },
        REMOVEXATTR => Op::Removexattr {
            name: name(rest)?.0,
        },
        LISTXATTR => Op::Listxattr {
            size: read::<GetxattrIn>(fixed)?.size,
        },
        FSYNC => Op::Fsync,
        FALLOCATE => Op::Fallocate(read(fixed)?),
        OPENDIR => Op::Opendir,
        READDIR | READDIRPLUS => Op::Readdir {
            args: read(fixed)?,
            plus: opcode == READDIRPLUS,
        },
        RELEASEDIR => Op::Releasedir(read(fixed)?),
        FSYNCDIR => Op::Fsyncdir,
        SYNCFS => Op::Syncfs,
        DESTROY => Op::Destroy,
        IOCTL => {
            let args: IoctlIn = read(fixed)?;
            Op::Ioctl {
                cmd: args.cmd,
                out_size: args.out_size,
                data: rest.get(..args.in_size as usize)?,
            }
        }
        CREATE => Op::Create {
            args: read(fixed)?,
            name: name(rest)?.0,
        },
        _ => Op::Other,
    })
}

pub fn forgets(items: &[u8]) -> impl Iterator<Item = ForgetOne> + '_ {
    items.chunks_exact(size_of::<ForgetOne>()).filter_map(read)
}

pub struct Out<'a> {
    buf: &'a mut [u8],
    len: usize,
}

impl<'a> Out<'a> {
    pub fn new(buf: &'a mut [u8]) -> Out<'a> {
        Out { buf, len: 0 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn bytes(&mut self, bytes: &[u8]) -> Result<(), Errno> {
        let end = self.len + bytes.len();
        self.buf
            .get_mut(self.len..end)
            .ok_or(libc::ERANGE)?
            .copy_from_slice(bytes);
        self.len = end;
        Ok(())
    }

    /// room for `len` more. `filled` says how much of it was used
    pub fn room(&mut self, len: usize) -> Result<&mut [u8], Errno> {
        let end = self.len.checked_add(len).ok_or(libc::ERANGE)?;
        self.buf.get_mut(self.len..end).ok_or(libc::ERANGE)
    }

    pub fn filled(&mut self, len: usize) {
        self.len = (self.len + len).min(self.buf.len());
    }

    pub fn put<T: Pod>(&mut self, value: &T) -> Result<(), Errno> {
        // SAFETY: `Pod` has no padding
        self.bytes(unsafe {
            std::slice::from_raw_parts((value as *const T).cast(), size_of::<T>())
        })
    }

    /// forgets what was written past `len`
    pub fn rewind(&mut self, len: usize) {
        self.len = self.len.min(len);
    }

    /// false: over `limit`. `plus` node id 0 counts no lookup
    pub fn dirent(
        &mut self,
        limit: usize,
        plus: Option<&EntryOut>,
        (ino, off, kind): (u64, u64, u32),
        name: &[u8],
    ) -> bool {
        let fixed = size_of::<Dirent>() + plus.map_or(0, |_| size_of::<EntryOut>());
        let padded = (fixed + name.len()).next_multiple_of(8);
        if self.len + padded > limit.min(self.buf.len()) {
            return false;
        }
        let start = self.len;
        let header = Dirent {
            ino,
            off,
            namelen: name.len() as u32,
            kind,
        };
        let _ = plus.map_or(Ok(()), |entry| self.put(entry));
        let _ = self.put(&header).and_then(|()| self.bytes(name));
        self.buf[self.len..start + padded].fill(0);
        self.len = start + padded;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes<T: Pod>(value: &T) -> Vec<u8> {
        let mut buf = vec![0; size_of::<T>()];
        Out::new(&mut buf).put(value).unwrap();
        buf
    }

    #[test]
    fn names_end_at_their_nul() {
        let args = bytes(&Rename2In {
            newdir: 7,
            flags: 1,
            padding: 0,
        });
        let Some(Op::Rename {
            args,
            name,
            newname,
        }) = decode(RENAME2, &args, b"old\0new\0")
        else {
            panic!("not a rename");
        };
        assert_eq!(
            (args.newdir, args.flags, name, newname),
            (7, 1, &b"old"[..], &b"new"[..])
        );
        assert!(decode(RENAME2, &bytes(&args), b"old\0new").is_none());
        assert!(decode(LOOKUP, &[], b"unterminated").is_none());
    }

    #[test]
    fn a_write_shorter_than_it_claims_is_refused() {
        let args = bytes(&ReadIn {
            size: 4,
            ..Default::default()
        });
        assert!(matches!(
            decode(WRITE, &args, b"data"),
            Some(Op::Write { data: b"data", .. })
        ));
        assert!(decode(WRITE, &args, b"dat").is_none());
        assert!(decode(WRITE, &args[..39], b"data").is_none());
    }

    #[test]
    fn dirents_are_padded_and_stop_at_the_limit() {
        let mut buf = [0xff; 64];
        let mut out = Out::new(&mut buf);
        assert!(out.dirent(64, None, (5, 1, 4), b"a"));
        assert_eq!(out.len(), 32);
        assert!(!out.dirent(63, None, (6, 2, 8), b"b"));
        assert!(out.dirent(64, None, (6, 2, 8), b"b"));
        assert!(!out.dirent(1 << 20, None, (7, 3, 8), b"c"));
        assert_eq!(buf[24..32], *b"a\0\0\0\0\0\0\0");

        let mut buf = [0xff; 320];
        let mut out = Out::new(&mut buf);
        let entry = EntryOut {
            nodeid: 9,
            ..Default::default()
        };
        assert!(out.dirent(320, Some(&entry), (5, 1, 4), b"a"));
        assert_eq!(out.len(), 160);
        assert_eq!(buf[..8], 9u64.to_ne_bytes());
        assert_eq!(buf[128..136], 5u64.to_ne_bytes());
    }
}
