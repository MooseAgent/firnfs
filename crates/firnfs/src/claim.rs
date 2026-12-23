//! a block device that is ours alone

use std::fs::{metadata, File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
use std::path::Path;

/// while it lives no one else mounts, formats or serves the device. an
/// image has a lock instead
pub struct Claim(Option<File>);

impl Claim {
    pub fn on(image: &Path) -> io::Result<Claim> {
        if !metadata(image)?.file_type().is_block_device() {
            return Ok(Claim(None));
        }
        let claim = (OpenOptions::new().read(true))
            .custom_flags(libc::O_EXCL)
            .open(image)?;
        Ok(Claim(Some(claim)))
    }

    pub fn is_device(&self) -> bool {
        self.0.is_some()
    }
}
