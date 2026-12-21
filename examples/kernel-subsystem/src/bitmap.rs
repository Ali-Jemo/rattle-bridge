//! `#![no_std]` Kernel Frame Bitmap Allocator using traits, impls, for loops, match, and `?`.

pub trait FrameAllocator {
    fn free_frames(&self) -> u64;
    fn alloc_frame(&mut self) -> Result<u64, u32>;
}

#[derive(Copy, Clone)]
pub struct Bitmap64 {
    pub bits: u64,
}

impl Bitmap64 {
    pub fn empty() -> Bitmap64 {
        Bitmap64 { bits: 0 }
    }

    pub fn is_used(&self, index: u64) -> bool {
        ((self.bits >> index) & 1) != 0
    }

    pub fn mark_used(&mut self, index: u64) {
        self.bits |= 1 << index;
    }

    pub fn allocate_checked(&mut self, hint: Result<u64, u32>) -> Result<u64, u32> {
        let idx = hint?;
        if self.is_used(idx) {
            return Err(2);
        }
        self.mark_used(idx);
        Ok(idx)
    }
}

impl FrameAllocator for Bitmap64 {
    fn free_frames(&self) -> u64 {
        let mut free: u64 = 0;
        for i in 0..64 {
            if !self.is_used(i) {
                free += 1;
            }
        }
        free
    }

    fn alloc_frame(&mut self) -> Result<u64, u32> {
        for i in 0..64 {
            if !self.is_used(i) {
                self.mark_used(i);
                return Ok(i);
            }
        }
        match self.bits {
            0 => Ok(0),
            _ => Err(1),
        }
    }
}
