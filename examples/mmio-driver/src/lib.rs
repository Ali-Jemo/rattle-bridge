#![no_std]

pub type PhysAddr = u64;

#[repr(C, packed)]
#[derive(Clone, Copy)]
pub struct DmaDescriptor {
    pub buffer_addr: PhysAddr,
    pub byte_len: u32,
    pub flags: u16,
    pub next_idx: u16,
}

pub struct StaticRing<const N: usize> {
    pub head: usize,
    pub tail: usize,
    pub slots: [u64; N],
}

pub unsafe fn mmio_read_u32(reg: *const u32) -> u32 {
    unsafe { *reg }
}

pub fn align_dma_frame(addr: PhysAddr, shift: u64) -> PhysAddr {
    let mask = (1 << shift) - 1;
    (addr + mask) & (!mask)
}
