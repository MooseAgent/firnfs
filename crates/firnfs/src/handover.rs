//! what the next server of a mount has to know and the image does not
//! say: the numbers the kernel knows files by, and how it was started

use crate::handles::Handles;
use crate::stale::Stale;
use firn_core::model::{Ino, Vol};
use std::collections::VecDeque;
use std::ffi::{CStr, OsString};
use std::fs::File;
use std::io::{self, Read, Seek, Write};
use std::os::fd::{FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::PathBuf;

/// of what is written here. a server that does not know it is not
/// started in the place of one that wrote it
pub const VERSION: &CStr = c"1";

/// how a server was started, and the next one is
#[derive(Clone)]
pub struct Start {
    pub image: PathBuf,
    pub at: PathBuf,
    /// where this program was. a newer one may be there by now
    pub program: PathBuf,
    pub options: Vec<String>,
    pub syslog: bool,
    /// the kernel has the image's device for itself
    pub backed: bool,
    /// servers before this one
    pub upgrades: u64,
}

pub struct Handover {
    pub start: Start,
    pub device: RawFd,
    pub requests: Option<RawFd>,
    /// of names, see `digest.rs`
    pub hash_key: [u64; 2],
    /// a child to wait for
    pub child: u32,
    /// top directory's mtime
    pub listed: u64,
    /// no lower number is given to a new file or volume: the kernel may
    /// know what had it
    pub next_ino: Ino,
    pub next_vol: Vol,
    pub dropped: Vec<Vol>,
    pub handles: Handles,
    pub stale: VecDeque<Stale>,
}

/// words of eight bytes, and strings with their length before them
#[derive(Default)]
pub struct Writer(Vec<u8>);

impl Writer {
    pub fn word(&mut self, word: u64) {
        self.0.extend(word.to_ne_bytes());
    }

    pub fn words<const N: usize>(&mut self, words: [u64; N]) {
        words.into_iter().for_each(|word| self.word(word));
    }

    pub fn bytes(&mut self, bytes: &[u8]) {
        self.word(bytes.len() as u64);
        self.0.extend(bytes);
    }

    pub fn each<T>(&mut self, all: impl ExactSizeIterator<Item = T>, put: impl Fn(&mut Self, T)) {
        self.word(all.len() as u64);
        all.for_each(|one| put(self, one));
    }
}

pub struct Reader<'a>(&'a [u8]);

#[cfg(test)]
impl<'a> Reader<'a> {
    pub fn of(written: &'a Writer) -> Reader<'a> {
        Reader(&written.0)
    }
}

impl Reader<'_> {
    pub fn word(&mut self) -> Option<u64> {
        let (word, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(u64::from_ne_bytes(*word))
    }

    pub fn bytes(&mut self) -> Option<Vec<u8>> {
        let len = self.word()? as usize;
        let (bytes, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(bytes.to_vec())
    }

    fn path(&mut self) -> Option<PathBuf> {
        Some(OsString::from_vec(self.bytes()?).into())
    }

    pub fn each<T>(&mut self, take: impl Fn(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        (0..self.word()?).map(|_| take(self)).collect()
    }
}

impl Handover {
    /// into memory a descriptor stands for: it outlives an `exec`
    pub fn write(&self) -> io::Result<File> {
        let mut to = Writer(Vec::new());
        let start = &self.start;
        for path in [&start.image, &start.at, &start.program] {
            to.bytes(path.as_os_str().as_bytes());
        }
        to.each(start.options.iter(), |to, option| {
            to.bytes(option.as_bytes())
        });
        to.words([
            start.syslog as u64,
            start.backed as u64,
            start.upgrades,
            self.device as u64,
            self.requests.map_or(u64::MAX, |fd| fd as u64),
            self.hash_key[0],
            self.hash_key[1],
            self.child as u64,
            self.listed,
            self.next_ino,
            self.next_vol,
        ]);
        to.each(self.dropped.iter(), |to, vol| to.word(*vol));
        self.handles.write(&mut to);
        to.each(self.stale.iter(), |to, stale| {
            let (id, name): (u64, &[u8]) = match stale {
                Stale::Name { dir, name } => (*dir, name),
                Stale::Attr { id } => (*id, &[]),
            };
            to.word(id);
            to.bytes(name);
        });
        // SAFETY: a name, and a descriptor nobody else has
        let mut memory = unsafe {
            match libc::memfd_create(c"firnfs-handover".as_ptr(), libc::MFD_CLOEXEC) {
                -1 => return Err(io::Error::last_os_error()),
                fd => File::from_raw_fd(fd),
            }
        };
        memory.write_all(&to.0)?;
        memory.rewind()?;
        Ok(memory)
    }

    pub fn read(memory: OwnedFd) -> io::Result<Handover> {
        let mut bytes = Vec::new();
        File::from(memory).read_to_end(&mut bytes)?;
        Handover::parse(&mut Reader(&bytes))
            .ok_or_else(|| io::Error::other("the server before left something unreadable"))
    }

    fn parse(from: &mut Reader) -> Option<Handover> {
        Some(Handover {
            start: Start {
                image: from.path()?,
                at: from.path()?,
                program: from.path()?,
                options: from.each(|from| String::from_utf8(from.bytes()?).ok())?,
                syslog: from.word()? != 0,
                backed: from.word()? != 0,
                upgrades: from.word()?,
            },
            device: from.word()? as RawFd,
            requests: Some(from.word()?)
                .filter(|fd| *fd != u64::MAX)
                .map(|fd| fd as RawFd),
            hash_key: [from.word()?, from.word()?],
            child: from.word()? as u32,
            listed: from.word()?,
            next_ino: from.word()?,
            next_vol: from.word()?,
            dropped: from.each(Reader::word)?,
            handles: Handles::read(from)?,
            stale: from
                .each(|from| {
                    let (id, name) = (from.word()?, from.bytes()?);
                    Some(match name.is_empty() {
                        true => Stale::Attr { id },
                        false => Stale::Name { dir: id, name },
                    })
                })?
                .into(),
        })
    }
}
