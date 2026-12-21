#![no_std]

pub type BlockNum = u32;
pub type CapMask = u64;

pub const BLOCK_SIZE: usize = 4096;
pub const INODE_SIZE: usize = 136;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CapabilityId(pub u64);

#[repr(u8)]
#[derive(Clone, Copy, PartialEq)]
#[allow(dead_code)]
pub enum JournalOp {
    Free = 0,
    AllocBlock = 1,
    FreeBlock = 2,
    WriteInode = 3,
    WriteBitmap = 4,
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct ZiqaInode {
    pub checksum: u32,
    pub mode: u16,
    pub nlink: u16,
    pub uid: u16,
    pub gid: u16,
    pub size: u32,
    pub mtime: u32,
    pub ctime: u32,
    pub atime: u32,
    pub blocks: [u32; 10],
    pub block_checksums: [u32; 10],
    pub indirect: u32,
    pub double_indirect: u32,
    pub indirect_checksum: u32,
    pub double_indirect_checksum: u32,
    pub reserved: [u8; 12],
}
const _: () = assert!(core::mem::size_of::<ZiqaInode>() == INODE_SIZE);

pub fn clamp_val<T: PartialOrd>(val: T, max: T) -> T {
    if val > max {
        max
    } else {
        val
    }
}

pub fn clamp_block_offset(off: u64, limit: u64) -> u64 {
    clamp_val::<u64>(off, limit)
}

#[no_mangle]
pub extern "C" fn ziqa_cap_check(held: u64, required: u64) -> bool {
    if let 0 = required {
        return true;
    }
    (held & required) == required
}
