//! `rattle-core-rs` v0.2.0 — Zero-cost `#![no_std]` Rust compatibility layer for Rattle primitives.
//!
//! Enables formally verified Rattle (`.rt`) modules erased via `rbridge convert --to rust`
//! to compile and execute natively inside bare-metal targets such as a Ring-0 Rust OS kernel.

#![no_std]

use core::marker::PhantomData;
use core::mem::MaybeUninit;

/// Zero-overhead `no_std` equivalent of Rattle's `std::slot::Slot<T>`.
#[repr(transparent)]
pub struct Slot<T> {
    inner: MaybeUninit<T>,
}

impl<T> Slot<T> {
    #[inline]
    pub const fn empty() -> Self {
        Self {
            inner: MaybeUninit::uninit(),
        }
    }

    #[inline]
    pub fn put(&mut self, value: T) {
        self.inner.write(value);
    }

    /// # Safety
    /// Sound when the originating Rattle program proved the `Slot<T>` is initialized.
    #[inline]
    pub unsafe fn get(&self) -> &T {
        self.inner.assume_init_ref()
    }

    /// # Safety
    /// Sound when the originating Rattle program proved the `Slot<T>` is initialized.
    #[inline]
    pub unsafe fn get_mut(&mut self) -> &mut T {
        self.inner.assume_init_mut()
    }

    /// # Safety
    /// Sound when the originating Rattle program proved the `Slot<T>` is initialized.
    #[inline]
    pub unsafe fn take(&mut self) -> T {
        self.inner.assume_init_read()
    }

    /// # Safety
    /// Sound when the originating Rattle program proved the `Slot<T>` is initialized.
    #[inline]
    pub unsafe fn clear(&mut self) {
        self.inner.assume_init_drop();
    }
}

/// Creates an array of `N` empty `Slot<T>` entries with zero runtime initialization cost.
#[inline]
pub fn empty_array<T, const N: usize>() -> [Slot<T>; N] {
    // SAFETY: An array of `Slot<T>` (transparent over `MaybeUninit<T>`) requires no init.
    unsafe { MaybeUninit::<[Slot<T>; N]>::uninit().assume_init() }
}

/// Zero-sized `no_std` equivalent of Rattle's `std::cell::Seen<T>` ghost snapshot.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Seen<T>(PhantomData<T>);

impl<T> Seen<T> {
    #[inline]
    pub const fn of(_value: &T) -> Self {
        Self(PhantomData)
    }
}

/// Zero-cost wrapper matching Rattle's `std::num::MaybeNan<T>` for floats that may be NaN.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default)]
pub struct MaybeNan<T>(pub T);

impl<T> MaybeNan<T> {
    #[inline]
    pub const fn new(value: T) -> Self {
        Self(value)
    }
}

impl<T: Copy> MaybeNan<T> {
    #[inline]
    pub const fn into_inner(self) -> T {
        self.0
    }
}

/// Portable `#![no_std]` fixed-lane SIMD vector matching Rattle's `Simd<T, N>`.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Simd<T, const N: usize> {
    pub lanes: [T; N],
}

impl<T: Copy, const N: usize> Simd<T, N> {
    #[inline]
    pub const fn splat(value: T) -> Self {
        Self { lanes: [value; N] }
    }

    #[inline]
    pub const fn from_array(lanes: [T; N]) -> Self {
        Self { lanes }
    }

    #[inline]
    pub const fn to_array(self) -> [T; N] {
        self.lanes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slot_put_get_take_roundtrip() {
        let mut s: Slot<u64> = Slot::empty();
        s.put(0xDEAD_BEEF);
        unsafe {
            assert_eq!(*s.get(), 0xDEAD_BEEF);
            *s.get_mut() = 0xCAFE_BABE;
            assert_eq!(s.take(), 0xCAFE_BABE);
        }
    }

    #[test]
    fn seen_is_zero_sized() {
        assert_eq!(core::mem::size_of::<Seen<u64>>(), 0);
        let x = 42u64;
        let _snap = Seen::of(&x);
    }

    #[test]
    fn simd_and_maybe_nan_zero_overhead() {
        let v = Simd::<u32, 4>::splat(7);
        assert_eq!(v.to_array(), [7, 7, 7, 7]);
        let f = MaybeNan::new(1.5f64);
        assert_eq!(f.into_inner(), 1.5f64);
    }
}
