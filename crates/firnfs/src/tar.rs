//! tar as it arrives: ustar, pax and GNU long names, in pieces of any size

const RECORD: usize = 512;

/// pax and long-name payloads: names and extended attributes of one entry
const META_MAX: u64 = 1 << 20;

const NANOS: u64 = 1_000_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    File,
    /// another name for `link`
    Link,
    Symlink,
    Char,
    Block,
    Dir,
    Fifo,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Entry {
    pub path: Vec<u8>,
    /// target of a link or a symlink
    pub link: Vec<u8>,
    pub kind: Kind,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    /// bytes that follow. 0 unless a file
    pub size: u64,
    /// nanoseconds. before 1970 reads as 1970
    pub mtime: u64,
    pub major: u32,
    pub minor: u32,
    pub xattrs: Vec<(Vec<u8>, Vec<u8>)>,
}

pub enum Event<'a> {
    Entry(Entry),
    /// next bytes of the last entry
    Data(&'a [u8]),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error<E> {
    /// not a tar this reader takes
    Malformed(&'static str),
    Sink(E),
}

enum Stage {
    Header,
    /// payload of a pax or long-name record, padding included
    Meta {
        kind: u8,
        size: usize,
    },
    Body {
        left: u64,
        pad: usize,
    },
    Pad {
        left: usize,
    },
    End,
}

/// what records before a header say of it
#[derive(Default)]
struct Said {
    path: Option<Vec<u8>>,
    link: Option<Vec<u8>>,
    size: Option<u64>,
    uid: Option<u32>,
    gid: Option<u32>,
    mtime: Option<u64>,
    xattrs: Vec<(Vec<u8>, Vec<u8>)>,
}

pub struct Reader {
    stage: Stage,
    /// header or payload cut by the end of a piece
    held: Vec<u8>,
    said: Said,
}

fn text(field: &[u8]) -> &[u8] {
    let end = field.iter().position(|b| *b == 0).unwrap_or(field.len());
    &field[..end]
}

/// octal, or GNU base-256 when the top bit is set
fn number(field: &[u8]) -> Option<u64> {
    if field.first().is_some_and(|b| b & 0x80 != 0) {
        // negative: only times are, and they clamp
        if field[0] & 0x40 != 0 {
            return Some(0);
        }
        let mut digits = field.iter().enumerate();
        return digits.try_fold(0u64, |n, (i, b)| {
            let b = if i == 0 { b & 0x7f } else { *b };
            (n >> 56 == 0).then_some(n << 8 | b as u64)
        });
    }
    let digits = field.iter().skip_while(|b| **b == b' ');
    let digits = digits.take_while(|b| **b != b' ' && **b != 0);
    digits.copied().try_fold(0u64, |n, b| {
        let digit = (b as char).to_digit(8)?;
        n.checked_mul(8)?.checked_add(digit as u64)
    })
}

fn decimal<T: std::str::FromStr>(value: &[u8]) -> Option<T> {
    std::str::from_utf8(value).ok()?.parse().ok()
}

/// pax time: seconds, maybe a fraction, maybe negative
fn stamp(value: &[u8]) -> Option<u64> {
    if value.first() == Some(&b'-') {
        return Some(0);
    }
    let mut parts = value.splitn(2, |b| *b == b'.');
    let secs: u64 = decimal(parts.next()?)?;
    let fraction = parts.next().unwrap_or(b"");
    let mut nanos = 0;
    for place in 0..9 {
        let digit = match fraction.get(place) {
            Some(b) => (*b as char).to_digit(10)?,
            None => 0,
        };
        nanos = nanos * 10 + digit as u64;
    }
    Some(secs.saturating_mul(NANOS).saturating_add(nanos))
}

fn narrow<E>(n: Option<u64>, what: &'static str) -> Result<u32, Error<E>> {
    (n.and_then(|n| u32::try_from(n).ok())).ok_or(Error::Malformed(what))
}

impl Said {
    /// records of the form "length key=value\n", length counting itself
    fn pax<E>(&mut self, mut records: &[u8]) -> Result<(), Error<E>> {
        let bad = Error::Malformed("pax record");
        while !records.is_empty() {
            let space = records.iter().position(|b| *b == b' ');
            let Some(space) = space else {
                return Err(bad);
            };
            let len: usize = decimal(&records[..space]).ok_or(Error::Malformed("pax record"))?;
            if len <= space + 1 || len > records.len() || records[len - 1] != b'\n' {
                return Err(bad);
            }
            let record = &records[space + 1..len - 1];
            records = &records[len..];
            let Some(eq) = record.iter().position(|b| *b == b'=') else {
                return Err(bad);
            };
            let (key, value) = (&record[..eq], &record[eq + 1..]);
            let wrong = || Error::Malformed("pax value");
            match key {
                b"path" => self.path = Some(value.to_vec()),
                b"linkpath" => self.link = Some(value.to_vec()),
                b"size" => self.size = Some(decimal(value).ok_or_else(wrong)?),
                b"uid" => self.uid = Some(decimal(value).ok_or_else(wrong)?),
                b"gid" => self.gid = Some(decimal(value).ok_or_else(wrong)?),
                b"mtime" => self.mtime = Some(stamp(value).ok_or_else(wrong)?),
                _ => {
                    if let Some(name) = key.strip_prefix(b"SCHILY.xattr.") {
                        self.xattrs.push((name.to_vec(), value.to_vec()));
                    }
                }
            }
        }
        Ok(())
    }
}

impl Default for Reader {
    fn default() -> Reader {
        Reader {
            stage: Stage::Header,
            held: Vec::new(),
            said: Said::default(),
        }
    }
}

impl Reader {
    /// between entries: the only place a stream may stop
    pub fn resting(&self) -> bool {
        matches!(self.stage, Stage::End | Stage::Header) && self.held.is_empty()
    }

    fn header<E>(
        &mut self,
        block: &[u8],
        sink: &mut impl FnMut(Event<'_>) -> Result<(), E>,
    ) -> Result<(), Error<E>> {
        if block.iter().all(|b| *b == 0) {
            self.stage = Stage::End;
            return Ok(());
        }
        let field = |at: usize, len: usize| &block[at..at + len];
        // checksum field counts as spaces
        let sum: u64 = block.iter().map(|b| *b as u64).sum::<u64>()
            - field(148, 8).iter().map(|b| *b as u64).sum::<u64>()
            + 8 * b' ' as u64;
        if number(field(148, 8)) != Some(sum) {
            return Err(Error::Malformed("header checksum"));
        }
        let size = number(field(124, 12)).ok_or(Error::Malformed("size"))?;
        let flag = block[156];
        if matches!(flag, b'x' | b'g' | b'L' | b'K') {
            if size > META_MAX {
                return Err(Error::Malformed("oversized pax or long-name record"));
            }
            let size = size as usize;
            self.stage = Stage::Meta { kind: flag, size };
            return Ok(());
        }
        let kind = match flag {
            0 | b'0' | b'7' => Kind::File,
            b'1' => Kind::Link,
            b'2' => Kind::Symlink,
            b'3' => Kind::Char,
            b'4' => Kind::Block,
            b'5' => Kind::Dir,
            b'6' => Kind::Fifo,
            _ => return Err(Error::Malformed("entry type")),
        };
        let said = std::mem::take(&mut self.said);
        // GNU headers keep times where ustar keeps a prefix
        let prefix = match field(257, 6) == b"ustar\0" {
            true => text(field(345, 155)),
            false => b"",
        };
        let path = said.path.unwrap_or_else(|| {
            let name = text(field(0, 100));
            match prefix.is_empty() {
                true => name.to_vec(),
                false => [prefix, b"/", name].concat(),
            }
        });
        let size = match kind {
            Kind::File => said.size.unwrap_or(size),
            _ => 0,
        };
        let seconds = number(field(136, 12)).ok_or(Error::Malformed("mtime"))?;
        let entry = Entry {
            path,
            link: said.link.unwrap_or_else(|| text(field(157, 100)).to_vec()),
            kind,
            mode: narrow(number(field(100, 8)), "mode")? & 0o7777,
            uid: match said.uid {
                Some(uid) => uid,
                None => narrow(number(field(108, 8)), "uid")?,
            },
            gid: match said.gid {
                Some(gid) => gid,
                None => narrow(number(field(116, 8)), "gid")?,
            },
            size,
            mtime: said.mtime.unwrap_or(seconds.saturating_mul(NANOS)),
            major: narrow(number(field(329, 8)), "device")?,
            minor: narrow(number(field(337, 8)), "device")?,
            xattrs: said.xattrs,
        };
        sink(Event::Entry(entry)).map_err(Error::Sink)?;
        let pad = (RECORD - (size % RECORD as u64) as usize) % RECORD;
        self.stage = match size {
            0 => Stage::Header,
            left => Stage::Body { left, pad },
        };
        Ok(())
    }

    fn meta<E>(&mut self, kind: u8, payload: &[u8]) -> Result<(), Error<E>> {
        match kind {
            b'x' => self.said.pax(payload)?,
            // global defaults: none a layer needs
            b'g' => {}
            // a pax name for the same entry wins
            b'L' => drop(self.said.path.get_or_insert_with(|| text(payload).to_vec())),
            _ => drop(self.said.link.get_or_insert_with(|| text(payload).to_vec())),
        }
        Ok(())
    }

    /// grows `held` toward `want`: bytes used, and whether it got there
    fn fill(&mut self, bytes: &[u8], want: usize) -> (usize, bool) {
        let take = (want - self.held.len()).min(bytes.len());
        self.held.extend_from_slice(&bytes[..take]);
        (take, self.held.len() == want)
    }

    pub fn feed<E>(
        &mut self,
        mut bytes: &[u8],
        sink: &mut impl FnMut(Event<'_>) -> Result<(), E>,
    ) -> Result<(), Error<E>> {
        while !bytes.is_empty() {
            match self.stage {
                Stage::Header if self.held.is_empty() && bytes.len() >= RECORD => {
                    let (block, rest) = bytes.split_at(RECORD);
                    bytes = rest;
                    self.header(block, sink)?;
                }
                Stage::Header => {
                    let (used, whole) = self.fill(bytes, RECORD);
                    bytes = &bytes[used..];
                    if whole {
                        let block = std::mem::take(&mut self.held);
                        self.header(&block, sink)?;
                    }
                }
                Stage::Meta { kind, size } => {
                    let (used, whole) = self.fill(bytes, size.next_multiple_of(RECORD));
                    bytes = &bytes[used..];
                    if whole {
                        let payload = std::mem::take(&mut self.held);
                        self.stage = Stage::Header;
                        self.meta(kind, &payload[..size])?;
                    }
                }
                Stage::Body { left, pad } => {
                    let take = left.min(bytes.len() as u64) as usize;
                    let (data, rest) = bytes.split_at(take);
                    bytes = rest;
                    sink(Event::Data(data)).map_err(Error::Sink)?;
                    self.stage = match left - take as u64 {
                        0 if pad == 0 => Stage::Header,
                        0 => Stage::Pad { left: pad },
                        left => Stage::Body { left, pad },
                    };
                }
                Stage::Pad { left } => {
                    let take = left.min(bytes.len());
                    bytes = &bytes[take..];
                    self.stage = match left - take {
                        0 => Stage::Header,
                        left => Stage::Pad { left },
                    };
                }
                // trailing records: zeros by rule, ignored
                Stage::End => return Ok(()),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(name: &str, flag: u8, size: usize) -> Vec<u8> {
        let mut block = vec![0u8; RECORD];
        block[..name.len()].copy_from_slice(name.as_bytes());
        block[100..108].copy_from_slice(b"0000644\0");
        block[108..116].copy_from_slice(b"0001750\0");
        block[116..124].copy_from_slice(b"0001751\0");
        block[124..136].copy_from_slice(format!("{size:011o}\0").as_bytes());
        block[136..148].copy_from_slice(b"00000000012\0");
        block[156] = flag;
        block[257..263].copy_from_slice(b"ustar\0");
        block[148..156].copy_from_slice(b"        ");
        let sum: u64 = block.iter().map(|b| *b as u64).sum();
        block[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        block
    }

    fn padded(payload: &[u8]) -> Vec<u8> {
        let mut out = payload.to_vec();
        out.resize(payload.len().next_multiple_of(RECORD), 0);
        out
    }

    fn record(key: &str, value: &[u8]) -> Vec<u8> {
        let body = key.len() + value.len() + 3;
        let mut len = body + 1;
        while len != body + len.to_string().len() {
            len = body + len.to_string().len();
        }
        [
            len.to_string().as_bytes(),
            b" ",
            key.as_bytes(),
            b"=",
            value,
            b"\n",
        ]
        .concat()
    }

    /// entries with their data, fed `step` bytes at a time
    fn read(archive: &[u8], step: usize) -> Result<Vec<(Entry, Vec<u8>)>, Error<()>> {
        let (mut reader, mut seen) = (Reader::default(), Vec::<(Entry, Vec<u8>)>::new());
        for piece in archive.chunks(step) {
            reader.feed(piece, &mut |event| {
                match event {
                    Event::Entry(entry) => seen.push((entry, Vec::new())),
                    Event::Data(data) => seen.last_mut().unwrap().1.extend_from_slice(data),
                }
                Ok(())
            })?;
        }
        assert!(reader.resting());
        Ok(seen)
    }

    fn sample() -> Vec<u8> {
        let long = "d/".repeat(80) + "leaf";
        let pax = [
            record("path", long.as_bytes()),
            record("mtime", b"7.5"),
            record("uid", b"70000"),
            record("SCHILY.xattr.user.k", b"v\n\0w"),
        ]
        .concat();
        [
            header("dir/", b'5', 0),
            header("dir/file", b'0', 700),
            padded(&[7u8; 700]),
            header("pax", b'x', pax.len()),
            padded(&pax),
            header("short", b'0', 3),
            padded(b"abc"),
            header("././@LongLink", b'L', long.len() + 1),
            padded(&[long.as_bytes(), b"\0"].concat()),
            header("cut", b'2', 0),
            vec![0u8; 2 * RECORD],
        ]
        .concat()
    }

    #[test]
    fn pieces_of_any_size_read_the_same() {
        let whole = read(&sample(), usize::MAX).unwrap();
        for step in [1, 7, 511, 512, 513, 1000] {
            assert_eq!(read(&sample(), step).unwrap(), whole, "step {step}");
        }
        let long = ("d/".repeat(80) + "leaf").into_bytes();
        let kinds: Vec<Kind> = whole.iter().map(|(entry, _)| entry.kind).collect();
        assert_eq!(kinds, [Kind::Dir, Kind::File, Kind::File, Kind::Symlink]);
        assert_eq!(whole[1].1, [7u8; 700]);
        let (named, data) = &whole[2];
        assert_eq!(
            (named.path.as_slice(), data.as_slice()),
            (long.as_slice(), &b"abc"[..])
        );
        assert_eq!(
            (named.mtime, named.uid, named.gid),
            (7_500_000_000, 70000, 0o1751)
        );
        assert_eq!(named.xattrs, [(b"user.k".to_vec(), b"v\n\0w".to_vec())]);
        assert_eq!(whole[3].0.path, long);
        assert_eq!((whole[0].0.mtime, whole[0].0.uid), (10 * NANOS, 0o1750));
    }

    #[test]
    fn a_damaged_header_is_refused() {
        let mut archive = sample();
        archive[3] ^= 1;
        assert_eq!(
            read(&archive, 512),
            Err(Error::Malformed("header checksum"))
        );
    }

    /// the server reads streams from whoever may write them: errors, never a panic
    #[test]
    fn damaged_archives_are_refused_or_read() {
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let whole = sample();
        for _ in 0..20_000 {
            let mut archive = whole.clone();
            for _ in 0..1 + next() % 4 {
                let at = (next() % archive.len() as u64) as usize;
                match next() % 3 {
                    0 => archive[at] = next() as u8,
                    1 => archive.truncate(at.max(1)),
                    _ => archive[at] ^= 1 << (next() % 8),
                }
            }
            // a changed header needs its checksum to be read at all
            for block in archive
                .chunks_mut(RECORD)
                .filter(|block| block.len() == RECORD)
            {
                if next() % 2 == 0 && block.iter().any(|b| *b != 0) {
                    block[148..156].copy_from_slice(b"        ");
                    let sum: u64 = block.iter().map(|b| *b as u64).sum();
                    block[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
                }
            }
            let (mut reader, mut left) = (Reader::default(), 0u64);
            let step = 1 + (next() % 2000) as usize;
            for piece in archive.chunks(step) {
                let fed = reader.feed(piece, &mut |event| -> Result<(), ()> {
                    match event {
                        Event::Entry(entry) => left = entry.size,
                        // never more data than the entry announced
                        Event::Data(data) => left = left.checked_sub(data.len() as u64).ok_or(())?,
                    }
                    Ok(())
                });
                match fed {
                    Ok(()) => {}
                    Err(Error::Malformed(_)) => break,
                    Err(Error::Sink(())) => panic!("data past an entry's size"),
                }
            }
        }
    }

    #[test]
    fn numbers_come_in_octal_or_base_256() {
        assert_eq!(number(b"  0000017 \0"), Some(15));
        assert_eq!(number(&[0x80, 0, 0, 0, 0, 0, 1, 0]), Some(256));
        assert_eq!(number(&[0xff; 12]), Some(0));
        assert_eq!(number(b"9"), None);
        assert_eq!(stamp(b"12.000000001999"), Some(12 * NANOS + 1));
        assert_eq!(stamp(b"-3.5"), Some(0));
    }
}
