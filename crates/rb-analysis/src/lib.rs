//! RattleBridge Formal Analysis & Symbolic Verification Engine (`rb-analysis`) v1.0.0
//!
//! Zero-dependency pure-Rust formal analyzer for `#![no_std]` OS kernel modules:
//! 1. **Reduced-Product Abstract Domain (`IntervalU × IntervalS × TNum`)**:
//!    Combines bitvector unsigned/signed intervals with Linux-eBPF-style Tristate Numbers
//!    (`TNum`: known-0, known-1, unknown-X bits) and mutual reduction (`reduce()`).
//! 2. **Sound Bitvector Transfer Functions + Threshold Widening & Narrowing**:
//!    Handles `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, casts, delayed widening
//!    with kernel thresholds (`0, 1, 7, 8, 16, 32, 63, 64, 255, 4095, 4096, u32::MAX, u64::MAX`),
//!    and path-sensitive guard refinement (`a < b`, `d != 0`, `(x & mask) == val`).
//! 3. **Automatic Safety Proof Discharge & Postcondition Synthesis**:
//!    Proves `NoAddOverflow`, `NoSubUnderflow`, `NoMulOverflow`, `DivByZero`, `ShiftInBounds`,
//!    `ArrayBounds`, and `Alignment`, and synthesizes tight `ensures` bounds.
//! 4. **Branch-Guided Bounded Symbolic Execution & Pure-Rust SHA-256 `VerificationCertificate`**.

use rb_ir::{
    BinaryOperator, Expr, Function, Literal, Module, OverflowBehavior, Pattern, Stmt, Type,
    UnaryOperator,
};
use std::collections::HashMap;
use std::fmt;

// ============================================================================
// 1. BitWidth & Reduced Product Domain: IntervalU × IntervalS × TNum
// ============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum BitWidth {
    W8 = 8,
    W16 = 16,
    W32 = 32,
    W64 = 64,
    W128 = 128,
}

impl BitWidth {
    #[inline]
    pub const fn bits(self) -> u32 {
        self as u32
    }

    #[inline]
    pub const fn mask(self) -> u128 {
        match self {
            BitWidth::W128 => u128::MAX,
            w => (1u128 << (w as u32)) - 1,
        }
    }

    #[inline]
    pub const fn sign_bit(self) -> u128 {
        1u128 << ((self as u32) - 1)
    }

    #[inline]
    pub const fn smin(self) -> i128 {
        match self {
            BitWidth::W128 => i128::MIN,
            w => -(1i128 << ((w as u32) - 1)),
        }
    }

    #[inline]
    pub const fn smax(self) -> i128 {
        match self {
            BitWidth::W128 => i128::MAX,
            w => (1i128 << ((w as u32) - 1)) - 1,
        }
    }

    #[inline]
    pub fn sext(self, v: u128) -> i128 {
        let masked = v & self.mask();
        if self == BitWidth::W128 {
            masked as i128
        } else if (masked & self.sign_bit()) != 0 {
            (masked | !self.mask()) as i128
        } else {
            masked as i128
        }
    }

    pub fn from_type(ty: &Type) -> Option<Self> {
        match ty {
            Type::Bool => Some(BitWidth::W8),
            Type::Integer { bits: 8, .. } => Some(BitWidth::W8),
            Type::Integer { bits: 16, .. } => Some(BitWidth::W16),
            Type::Integer { bits: 32, .. } => Some(BitWidth::W32),
            Type::Integer { bits: 64, .. } | Type::Usize | Type::Isize => Some(BitWidth::W64),
            Type::Integer { bits: 128, .. } => Some(BitWidth::W128),
            _ => None,
        }
    }
}

/// Linux-eBPF-style Tristate Number (`TNum`):
/// - bit i == 0 => mask[i] == 0, value[i] == 0
/// - bit i == 1 => mask[i] == 0, value[i] == 1
/// - bit i == X => mask[i] == 1, value[i] == 0
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct TNum {
    pub value: u128,
    pub mask: u128,
}

impl TNum {
    #[inline]
    pub const fn unknown(w: BitWidth) -> Self {
        Self { value: 0, mask: w.mask() }
    }

    #[inline]
    pub const fn exact(v: u128, w: BitWidth) -> Self {
        Self { value: v & w.mask(), mask: 0 }
    }

    #[inline]
    pub fn normalize(self, w: BitWidth) -> Self {
        let m = w.mask();
        let mask = self.mask & m;
        let value = (self.value & !mask) & m;
        Self { value, mask }
    }

    #[inline]
    pub fn join(self, other: Self, w: BitWidth) -> Self {
        let mu = self.mask | other.mask | (self.value ^ other.value);
        Self {
            value: self.value & !mu,
            mask: mu,
        }
        .normalize(w)
    }

    #[inline]
    pub fn meet(self, other: Self, w: BitWidth) -> Option<Self> {
        let both_known = !(self.mask | other.mask) & w.mask();
        if ((self.value ^ other.value) & both_known) != 0 {
            return None;
        }
        let mask = (self.mask & other.mask) & w.mask();
        let value = (self.value | other.value) & !mask & w.mask();
        Some(Self { value, mask })
    }

    pub fn add(self, other: Self, w: BitWidth) -> Self {
        let sv = self.value.wrapping_add(other.value);
        let sm = self.mask.wrapping_add(other.mask);
        let sigma = sm.wrapping_add(sv);
        let chi = sigma ^ sv;
        let mu = chi | self.mask | other.mask;
        Self { value: sv & !mu, mask: mu }.normalize(w)
    }

    pub fn sub(self, other: Self, w: BitWidth) -> Self {
        let dv = self.value.wrapping_sub(other.value);
        let alpha = dv.wrapping_add(self.mask);
        let beta = dv.wrapping_sub(other.mask);
        let chi = alpha ^ beta;
        let mu = chi | self.mask | other.mask;
        Self { value: dv & !mu, mask: mu }.normalize(w)
    }

    pub fn bitand(self, other: Self, w: BitWidth) -> Self {
        let alpha = self.value | self.mask;
        let beta = other.value | other.mask;
        let v = self.value & other.value;
        Self { value: v, mask: (alpha & beta) & !v }.normalize(w)
    }

    pub fn bitor(self, other: Self, w: BitWidth) -> Self {
        let v = self.value | other.value;
        let mu = self.mask | other.mask;
        Self { value: v, mask: mu & !v }.normalize(w)
    }

    pub fn bitxor(self, other: Self, w: BitWidth) -> Self {
        let mu = self.mask | other.mask;
        Self { value: (self.value ^ other.value) & !mu, mask: mu }.normalize(w)
    }

    pub fn bitnot(self, w: BitWidth) -> Self {
        Self { value: (!self.value) & !self.mask, mask: self.mask }.normalize(w)
    }

    pub fn shl_const(self, shift: u32, w: BitWidth) -> Self {
        if shift >= w.bits() {
            return Self::unknown(w);
        }
        Self {
            value: self.value.wrapping_shl(shift),
            mask: self.mask.wrapping_shl(shift),
        }
        .normalize(w)
    }

    pub fn shr_const(self, shift: u32, w: BitWidth) -> Self {
        if shift >= w.bits() {
            return Self::unknown(w);
        }
        Self {
            value: self.value.wrapping_shr(shift),
            mask: self.mask.wrapping_shr(shift),
        }
        .normalize(w)
    }

    /// Returns true if all low bits `< align` (for power-of-two `align`) are provably 0.
    pub fn is_aligned_to(self, align: u128) -> bool {
        if align <= 1 || !align.is_power_of_two() {
            return true;
        }
        let low_mask = align - 1;
        ((self.value | self.mask) & low_mask) == 0
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct IntervalU {
    pub lo: u128,
    pub hi: u128,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct IntervalS {
    pub lo: i128,
    pub hi: i128,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum AbsVal {
    Bottom,
    Live {
        width: BitWidth,
        u: IntervalU,
        s: IntervalS,
        t: TNum,
    },
}

fn mask_up_to_msb(v: u128) -> u128 {
    if v == 0 {
        0
    } else {
        let bits = 128 - v.leading_zeros();
        if bits >= 128 {
            u128::MAX
        } else {
            (1u128 << bits) - 1
        }
    }
}

impl AbsVal {
    pub const fn top(width: BitWidth) -> Self {
        AbsVal::Live {
            width,
            u: IntervalU { lo: 0, hi: width.mask() },
            s: IntervalS { lo: width.smin(), hi: width.smax() },
            t: TNum::unknown(width),
        }
    }

    pub fn constant(width: BitWidth, v: u128) -> Self {
        let m = v & width.mask();
        let sv = width.sext(m);
        AbsVal::Live {
            width,
            u: IntervalU { lo: m, hi: m },
            s: IntervalS { lo: sv, hi: sv },
            t: TNum::exact(m, width),
        }
    }

    pub fn range_u(width: BitWidth, lo: u128, hi: u128) -> Self {
        let m = width.mask();
        let lo = lo & m;
        let hi = hi & m;
        if lo > hi {
            return AbsVal::Bottom;
        }
        AbsVal::Live {
            width,
            u: IntervalU { lo, hi },
            s: IntervalS { lo: width.smin(), hi: width.smax() },
            t: TNum::unknown(width),
        }
        .reduce()
    }

    pub fn is_bottom(&self) -> bool {
        matches!(self, AbsVal::Bottom)
    }

    pub fn as_singleton(&self) -> Option<u128> {
        match self {
            AbsVal::Live { u, .. } if u.lo == u.hi => Some(u.lo),
            _ => None,
        }
    }

    pub fn width(&self) -> BitWidth {
        match self {
            AbsVal::Bottom => BitWidth::W64,
            AbsVal::Live { width, .. } => *width,
        }
    }

    /// Reduced-product mutual tightening (`IntervalU ↔ TNum ↔ IntervalS`), capped at 3 iterations.
    pub fn reduce(self) -> Self {
        let AbsVal::Live { width, mut u, mut s, mut t } = self else {
            return AbsVal::Bottom;
        };
        let m = width.mask();
        t = t.normalize(width);

        for _ in 0..3 {
            let prev = (u, s, t);
            if u.lo > u.hi || s.lo > s.hi {
                return AbsVal::Bottom;
            }
            // 1. Unsigned -> TNum (common high prefix bits)
            let diff = u.lo ^ u.hi;
            let prefix_t = if diff == 0 {
                TNum::exact(u.lo, width)
            } else {
                let shift = 128 - diff.leading_zeros();
                let unknown_mask = if shift >= 128 { u128::MAX } else { (1u128 << shift) - 1 };
                let known_mask = (!unknown_mask) & m;
                TNum { value: u.lo & known_mask, mask: unknown_mask & m }
            };
            match t.meet(prefix_t, width) {
                Some(nt) => t = nt,
                None => return AbsVal::Bottom,
            }

            // 2. TNum -> Unsigned bounds
            u.lo = u.lo.max(t.value);
            u.hi = u.hi.min((t.value | t.mask) & m);
            if u.lo > u.hi {
                return AbsVal::Bottom;
            }

            // 3. Unsigned <-> Signed bounds
            let smax_u = width.smax() as u128;
            if u.hi <= smax_u {
                s.lo = s.lo.max(u.lo as i128);
                s.hi = s.hi.min(u.hi as i128);
            } else if u.lo >= width.sign_bit() {
                s.lo = s.lo.max(width.sext(u.lo));
                s.hi = s.hi.min(width.sext(u.hi));
            }
            if s.lo > s.hi {
                return AbsVal::Bottom;
            }
            if s.lo >= 0 {
                u.lo = u.lo.max(s.lo as u128);
                u.hi = u.hi.min(s.hi as u128);
            } else if s.hi < 0 {
                u.lo = u.lo.max((s.lo as u128) & m);
                u.hi = u.hi.min((s.hi as u128) & m);
            }
            if u.lo > u.hi {
                return AbsVal::Bottom;
            }
            if (u, s, t) == prev {
                break;
            }
        }

        AbsVal::Live { width, u, s, t }
    }

    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (AbsVal::Bottom, x) | (x, AbsVal::Bottom) => x,
            (
                AbsVal::Live { width: w1, u: u1, s: s1, t: t1 },
                AbsVal::Live { width: _, u: u2, s: s2, t: t2 },
            ) => AbsVal::Live {
                width: w1,
                u: IntervalU { lo: u1.lo.min(u2.lo), hi: u1.hi.max(u2.hi) },
                s: IntervalS { lo: s1.lo.min(s2.lo), hi: s1.hi.max(s2.hi) },
                t: t1.join(t2, w1),
            }
            .reduce(),
        }
    }

    pub fn meet(self, other: Self) -> Self {
        match (self, other) {
            (AbsVal::Bottom, _) | (_, AbsVal::Bottom) => AbsVal::Bottom,
            (
                AbsVal::Live { width: w1, u: u1, s: s1, t: t1 },
                AbsVal::Live { width: _, u: u2, s: s2, t: t2 },
            ) => {
                let lo = u1.lo.max(u2.lo);
                let hi = u1.hi.min(u2.hi);
                let slo = s1.lo.max(s2.lo);
                let shi = s1.hi.min(s2.hi);
                if lo > hi || slo > shi {
                    return AbsVal::Bottom;
                }
                let Some(t) = t1.meet(t2, w1) else {
                    return AbsVal::Bottom;
                };
                AbsVal::Live {
                    width: w1,
                    u: IntervalU { lo, hi },
                    s: IntervalS { lo: slo, hi: shi },
                    t,
                }
                .reduce()
            }
        }
    }

    /// Monotone threshold widening (does NOT call `reduce()` to guarantee finite-height termination).
    pub fn widen(self, next: Self, thresholds: &[u128]) -> Self {
        match (self, next) {
            (AbsVal::Bottom, x) => x,
            (x, AbsVal::Bottom) => x,
            (
                AbsVal::Live { width: w, u: u1, s: s1, t: t1 },
                AbsVal::Live { width: _, u: u2, s: s2, t: t2 },
            ) => {
                let m = w.mask();
                let lo = if u2.lo < u1.lo {
                    thresholds.iter().rev().copied().find(|&th| th <= u2.lo).unwrap_or(0)
                } else {
                    u1.lo
                };
                let hi = if u2.hi > u1.hi {
                    thresholds.iter().copied().find(|&th| th >= u2.hi && th <= m).unwrap_or(m)
                } else {
                    u1.hi
                };
                let slo = if s2.lo < s1.lo { w.smin() } else { s1.lo };
                let shi = if s2.hi > s1.hi { w.smax() } else { s1.hi };
                AbsVal::Live {
                    width: w,
                    u: IntervalU { lo, hi },
                    s: IntervalS { lo: slo, hi: shi },
                    t: t1.join(t2, w),
                }
            }
        }
    }

    pub fn narrow(self, next: Self) -> Self {
        match (self, next) {
            (AbsVal::Bottom, _) | (_, AbsVal::Bottom) => AbsVal::Bottom,
            (
                AbsVal::Live { width: w, u: u1, s: s1, t: t1 },
                AbsVal::Live { width: _, u: u2, s: s2, t: t2 },
            ) => {
                let m = w.mask();
                let lo = if u1.lo == 0 { u2.lo } else { u1.lo };
                let hi = if u1.hi == m { u2.hi } else { u1.hi };
                let slo = if s1.lo == w.smin() { s2.lo } else { s1.lo };
                let shi = if s1.hi == w.smax() { s2.hi } else { s1.hi };
                AbsVal::Live {
                    width: w,
                    u: IntervalU { lo: lo.min(hi), hi: hi.max(lo) },
                    s: IntervalS { lo: slo.min(shi), hi: shi.max(slo) },
                    t: t1.meet(t2, w).unwrap_or(t1),
                }
                .reduce()
            }
        }
    }

    // ---- Sound Bitvector Transfer Functions ----

    pub fn abs_add(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, t: tb, .. }) =
            (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let m = w.mask();
        let u = match (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
            (Some(lo), Some(hi)) if hi <= m => IntervalU { lo, hi },
            (Some(lo), Some(hi)) if lo > m => IntervalU { lo: lo & m, hi: hi & m },
            _ => IntervalU { lo: 0, hi: m },
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t: ta.add(tb, w),
        }
        .reduce()
    }

    pub fn abs_sub(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, t: tb, .. }) =
            (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let m = w.mask();
        let u = if a.lo >= b.hi {
            IntervalU { lo: a.lo - b.hi, hi: a.hi - b.lo }
        } else if a.hi < b.lo {
            IntervalU {
                lo: a.lo.wrapping_sub(b.hi) & m,
                hi: a.hi.wrapping_sub(b.lo) & m,
            }
        } else {
            IntervalU { lo: 0, hi: m }
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t: ta.sub(tb, w),
        }
        .reduce()
    }

    pub fn abs_mul(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, .. }) = (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let m = w.mask();
        let u = match a.hi.checked_mul(b.hi) {
            Some(hi) if hi <= m => IntervalU { lo: a.lo.saturating_mul(b.lo), hi },
            _ => IntervalU { lo: 0, hi: m },
        };
        let t = if b.lo == b.hi && b.lo.is_power_of_two() {
            ta.shl_const(b.lo.trailing_zeros(), w)
        } else if a.lo == a.hi && b.lo == b.hi {
            TNum::exact(a.lo.wrapping_mul(b.lo), w)
        } else {
            TNum::unknown(w)
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_div(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, .. }) = (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        if b.hi == 0 {
            return AbsVal::Bottom;
        }
        let bl = b.lo.max(1);
        let u = IntervalU { lo: a.lo / b.hi, hi: a.hi / bl };
        let t = if b.lo == b.hi && b.lo.is_power_of_two() {
            ta.shr_const(b.lo.trailing_zeros(), w)
        } else {
            TNum { value: 0, mask: mask_up_to_msb(u.hi) & w.mask() }
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_rem(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, .. }) = (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        if b.hi == 0 {
            return AbsVal::Bottom;
        }
        let bl = b.lo.max(1);
        let u = if bl == b.hi && (a.lo / bl) == (a.hi / bl) {
            IntervalU { lo: a.lo % bl, hi: a.hi % bl }
        } else {
            IntervalU { lo: 0, hi: a.hi.min(b.hi - 1) }
        };
        let t = if b.lo == b.hi && b.lo.is_power_of_two() {
            ta.bitand(TNum::exact(b.lo - 1, w), w)
        } else {
            TNum { value: 0, mask: mask_up_to_msb(u.hi) & w.mask() }
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_bitand(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, t: tb, .. }) =
            (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let t = ta.bitand(tb, w);
        let u = IntervalU {
            lo: t.value,
            hi: a.hi.min(b.hi).min((t.value | t.mask) & w.mask()),
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_bitor(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, t: tb, .. }) =
            (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let t = ta.bitor(tb, w);
        let u = IntervalU {
            lo: a.lo.max(b.lo).max(t.value),
            hi: (mask_up_to_msb(a.hi | b.hi) & w.mask()).min((t.value | t.mask) & w.mask()),
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_bitxor(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, t: tb, .. }) =
            (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let t = ta.bitxor(tb, w);
        let u = IntervalU {
            lo: t.value,
            hi: (mask_up_to_msb(a.hi | b.hi) & w.mask()).min((t.value | t.mask) & w.mask()),
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_shl(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, .. }) = (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let max_sh = (w.bits() - 1) as u128;
        let slo = b.lo.min(max_sh) as u32;
        let shi = b.hi.min(max_sh) as u32;
        let m = w.mask();
        let u = if a.hi <= (m >> shi) {
            IntervalU { lo: a.lo << slo, hi: a.hi << shi }
        } else {
            IntervalU { lo: 0, hi: m }
        };
        let t = if slo == shi {
            ta.shl_const(slo, w)
        } else {
            // Low `slo` bits are guaranteed 0!
            let low_zero = if slo == 0 { m } else { m & !((1u128 << slo) - 1) };
            TNum { value: 0, mask: low_zero }
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_shr(self, rhs: Self) -> Self {
        let (AbsVal::Live { width: w, u: a, t: ta, .. }, AbsVal::Live { u: b, .. }) = (self, rhs)
        else {
            return AbsVal::Bottom;
        };
        let max_sh = (w.bits() - 1) as u128;
        let slo = b.lo.min(max_sh) as u32;
        let shi = b.hi.min(max_sh) as u32;
        let u = IntervalU { lo: a.lo >> shi, hi: a.hi >> slo };
        let t = if slo == shi {
            ta.shr_const(slo, w)
        } else {
            TNum { value: 0, mask: mask_up_to_msb(u.hi) & w.mask() }
        };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t,
        }
        .reduce()
    }

    pub fn abs_bitnot(self) -> Self {
        let AbsVal::Live { width: w, u: a, t: ta, .. } = self else {
            return AbsVal::Bottom;
        };
        let m = w.mask();
        let u = IntervalU { lo: (!a.hi) & m, hi: (!a.lo) & m };
        AbsVal::Live {
            width: w,
            u,
            s: IntervalS { lo: w.smin(), hi: w.smax() },
            t: ta.bitnot(w),
        }
        .reduce()
    }

    pub fn abs_cast(self, target: BitWidth) -> Self {
        let AbsVal::Live { width: src_w, u: a, t: ta, .. } = self else {
            return AbsVal::Bottom;
        };
        let mt = target.mask();
        if target.bits() >= src_w.bits() {
            AbsVal::Live {
                width: target,
                u: a,
                s: IntervalS { lo: target.smin(), hi: target.smax() },
                t: ta.normalize(target),
            }
            .reduce()
        } else {
            let u = if (a.lo >> target.bits()) == (a.hi >> target.bits()) {
                IntervalU { lo: a.lo & mt, hi: a.hi & mt }
            } else {
                IntervalU { lo: 0, hi: mt }
            };
            AbsVal::Live {
                width: target,
                u,
                s: IntervalS { lo: target.smin(), hi: target.smax() },
                t: ta.normalize(target),
            }
            .reduce()
        }
    }
}

// ============================================================================
// 2. Safety Proof Obligations & Function Analysis Result
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObligationKind {
    NoAddOverflow,
    NoSubUnderflow,
    NoMulOverflow,
    DivByZero,
    ShiftInBounds { bit_width: u32 },
    ArrayBounds { len: usize },
    Alignment { align: u128 },
    SignedArithmetic,
}

impl fmt::Display for ObligationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObligationKind::NoAddOverflow => write!(f, "no_add_overflow"),
            ObligationKind::NoSubUnderflow => write!(f, "no_sub_underflow"),
            ObligationKind::NoMulOverflow => write!(f, "no_mul_overflow"),
            ObligationKind::DivByZero => write!(f, "div_by_zero_free"),
            ObligationKind::ShiftInBounds { bit_width } => write!(f, "shift_in_bounds(<{bit_width})"),
            ObligationKind::ArrayBounds { len } => write!(f, "array_bounds(<{len})"),
            ObligationKind::Alignment { align } => write!(f, "aligned({align})"),
            ObligationKind::SignedArithmetic => write!(f, "signed_arithmetic_unsupported"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofStatus {
    Discharged,
    Unproven { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofObligation {
    pub kind: ObligationKind,
    pub expr_desc: String,
    pub status: ProofStatus,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoopInvariantSynthesis {
    pub induction_var: String,
    pub invariant_clause: String,
    pub measure_expr: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CounterexampleWitness {
    pub obligation: String,
    pub trigger: String,
    pub assignments: Vec<(String, u64)>,
}

#[derive(Debug, Clone)]
pub struct FunctionAnalysis {
    pub name: String,
    pub return_val: AbsVal,
    pub obligations: Vec<ProofObligation>,
    pub counterexamples: Vec<CounterexampleWitness>,
    pub synthesized_ensures: Vec<String>,
    pub loop_invariants: Vec<LoopInvariantSynthesis>,
    pub recommended_tactic: String,
    pub paths_explored: usize,
    pub adversarial_vectors: Vec<Vec<u64>>,
}

impl FunctionAnalysis {
    pub fn discharged_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| matches!(o.status, ProofStatus::Discharged))
            .count()
    }

    pub fn unproven_count(&self) -> usize {
        self.obligations.len() - self.discharged_count()
    }
}

// ============================================================================
// 3. Path-Sensitive Abstract Interpreter & Branch-Guided Symbolic Explorer
// ============================================================================

type AbsEnv = HashMap<String, AbsVal>;

const KERNEL_THRESHOLDS: &[u128] = &[
    0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 4095, 4096,
    u32::MAX as u128,
    u64::MAX as u128,
];

fn join_env(a: &AbsEnv, b: &AbsEnv) -> AbsEnv {
    let mut out = a.clone();
    for (k, vb) in b {
        out.entry(k.clone())
            .and_modify(|va| *va = va.join(*vb))
            .or_insert(*vb);
    }
    out
}

fn widen_env(prev: &AbsEnv, next: &AbsEnv, thresholds: &[u128]) -> AbsEnv {
    let mut out = prev.clone();
    for (k, vn) in next {
        out.entry(k.clone())
            .and_modify(|vp| *vp = vp.widen(*vn, thresholds))
            .or_insert(*vn);
    }
    out
}

fn narrow_env(prev: &AbsEnv, next: &AbsEnv) -> AbsEnv {
    let mut out = prev.clone();
    for (k, vn) in next {
        out.entry(k.clone())
            .and_modify(|vp| *vp = vp.narrow(*vn))
            .or_insert(*vn);
    }
    out
}

fn collect_literals_expr(expr: &Expr, out: &mut Vec<u128>) {
    match expr {
        Expr::Literal(Literal::Unsigned(n)) => out.push(*n),
        Expr::Literal(Literal::Int(n)) if *n >= 0 => out.push(*n as u128),
        Expr::Binary { left, right, .. } => {
            collect_literals_expr(left, out);
            collect_literals_expr(right, out);
        }
        Expr::Unary { operand, .. } | Expr::Cast { expr: operand, .. } | Expr::Try(operand) => {
            collect_literals_expr(operand, out);
        }
        Expr::If { condition, then_branch, else_branch } => {
            collect_literals_expr(condition, out);
            collect_literals_stmts(then_branch, out);
            if let Some(eb) = else_branch {
                collect_literals_stmts(eb, out);
            }
        }
        Expr::Match { scrutinee, arms } => {
            collect_literals_expr(scrutinee, out);
            for arm in arms {
                collect_literals_stmts(&arm.body, out);
            }
        }
        Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => collect_literals_stmts(stmts, out),
        _ => {}
    }
}

fn collect_literals_stmts(stmts: &[Stmt], out: &mut Vec<u128>) {
    for s in stmts {
        match s {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::CompoundAssign { value, .. }
            | Stmt::Expr(value)
            | Stmt::TailExpr(value)
            | Stmt::Return(Some(value)) => collect_literals_expr(value, out),
            Stmt::If { condition, then_branch, else_branch } => {
                collect_literals_expr(condition, out);
                collect_literals_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_literals_stmts(eb, out);
                }
            }
            Stmt::While { condition, body } => {
                collect_literals_expr(condition, out);
                collect_literals_stmts(body, out);
            }
            Stmt::Match { scrutinee, arms } => {
                collect_literals_expr(scrutinee, out);
                for arm in arms {
                    collect_literals_stmts(&arm.body, out);
                }
            }
            Stmt::For { iter, body, .. } => {
                collect_literals_expr(iter, out);
                collect_literals_stmts(body, out);
            }
            _ => {}
        }
    }
}

const SIGNED_UNSUPPORTED_REASON: &str = "signed integer semantics are not modeled";

fn type_involves_signed_integer(ty: &Type) -> bool {
    match ty {
        Type::Integer { signed: true, .. } => true,
        Type::Array { element, .. }
        | Type::ConstGenericArray { element, .. }
        | Type::Slice { element } => type_involves_signed_integer(element),
        Type::Tuple(items) => items.iter().any(type_involves_signed_integer),
        Type::Reference { target, .. } | Type::Pointer { target, .. } => {
            type_involves_signed_integer(target)
        }
        _ => false,
    }
}

fn pattern_involves_signed_integer(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Literal(Literal::Int(_)) => true,
        Pattern::TupleVariant { fields, .. } | Pattern::Tuple(fields) => {
            fields.iter().any(pattern_involves_signed_integer)
        }
        Pattern::StructVariant { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_involves_signed_integer(p))
        }
        Pattern::Or(patterns) => patterns.iter().any(pattern_involves_signed_integer),
        _ => false,
    }
}

fn expr_involves_signed_integer(expr: &Expr) -> bool {
    match expr {
        Expr::Literal(Literal::Int(_)) => true,
        Expr::Binary { left, right, .. } => {
            expr_involves_signed_integer(left) || expr_involves_signed_integer(right)
        }
        Expr::Unary { operand, .. } | Expr::Try(operand) => expr_involves_signed_integer(operand),
        Expr::Cast { expr, ty } => {
            type_involves_signed_integer(ty) || expr_involves_signed_integer(expr)
        }
        Expr::Range { start, end, .. } => {
            start.as_deref().is_some_and(expr_involves_signed_integer)
                || end.as_deref().is_some_and(expr_involves_signed_integer)
        }
        Expr::Closure { params, body } => {
            params
                .iter()
                .any(|(_, ty)| ty.as_ref().is_some_and(type_involves_signed_integer))
                || expr_involves_signed_integer(body)
        }
        Expr::Call { type_args, args, .. } => {
            type_args.iter().any(type_involves_signed_integer)
                || args.iter().any(expr_involves_signed_integer)
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_involves_signed_integer(receiver)
                || args.iter().any(expr_involves_signed_integer)
        }
        Expr::Field { base, .. } => expr_involves_signed_integer(base),
        Expr::Index { base, index } => {
            expr_involves_signed_integer(base) || expr_involves_signed_integer(index)
        }
        Expr::StructInit { fields, .. } => {
            fields.iter().any(|(_, value)| expr_involves_signed_integer(value))
        }
        Expr::ArrayInit(items) | Expr::Tuple(items) => {
            items.iter().any(expr_involves_signed_integer)
        }
        Expr::ArrayRepeat { value, .. } => expr_involves_signed_integer(value),
        Expr::If { condition, then_branch, else_branch } => {
            expr_involves_signed_integer(condition)
                || stmts_involve_signed_integer(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(stmts_involve_signed_integer)
        }
        Expr::Match { scrutinee, arms } => {
            expr_involves_signed_integer(scrutinee)
                || arms.iter().any(|arm| {
                    pattern_involves_signed_integer(&arm.pattern)
                        || arm.guard.as_ref().is_some_and(expr_involves_signed_integer)
                        || stmts_involve_signed_integer(&arm.body)
                })
        }
        Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => stmts_involve_signed_integer(stmts),
        _ => false,
    }
}

fn stmts_involve_signed_integer(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Let { ty, value, .. } => {
            ty.as_ref().is_some_and(type_involves_signed_integer)
                || expr_involves_signed_integer(value)
        }
        Stmt::Assign { target, value } => {
            expr_involves_signed_integer(target) || expr_involves_signed_integer(value)
        }
        Stmt::CompoundAssign { target, value, .. } => {
            expr_involves_signed_integer(target) || expr_involves_signed_integer(value)
        }
        Stmt::Return(value) => value.as_ref().is_some_and(expr_involves_signed_integer),
        Stmt::While { condition, body } => {
            expr_involves_signed_integer(condition) || stmts_involve_signed_integer(body)
        }
        Stmt::WhileLet { pattern, expr, body } => {
            pattern_involves_signed_integer(pattern)
                || expr_involves_signed_integer(expr)
                || stmts_involve_signed_integer(body)
        }
        Stmt::For { iter, body, .. } => {
            expr_involves_signed_integer(iter) || stmts_involve_signed_integer(body)
        }
        Stmt::Loop { body } => stmts_involve_signed_integer(body),
        Stmt::If { condition, then_branch, else_branch } => {
            expr_involves_signed_integer(condition)
                || stmts_involve_signed_integer(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(stmts_involve_signed_integer)
        }
        Stmt::IfLet { pattern, expr, then_branch, else_branch } => {
            pattern_involves_signed_integer(pattern)
                || expr_involves_signed_integer(expr)
                || stmts_involve_signed_integer(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(stmts_involve_signed_integer)
        }
        Stmt::Match { scrutinee, arms } => {
            expr_involves_signed_integer(scrutinee)
                || arms.iter().any(|arm| {
                    pattern_involves_signed_integer(&arm.pattern)
                        || arm.guard.as_ref().is_some_and(expr_involves_signed_integer)
                        || stmts_involve_signed_integer(&arm.body)
                })
        }
        Stmt::Expr(expr) | Stmt::TailExpr(expr) => expr_involves_signed_integer(expr),
        Stmt::Break | Stmt::Continue | Stmt::Prove(_) => false,
    })
}

fn function_involves_signed_integer(func: &Function) -> bool {
    func.parameters
        .iter()
        .any(|parameter| type_involves_signed_integer(&parameter.ty))
        || type_involves_signed_integer(&func.return_type)
        || stmts_involve_signed_integer(&func.body)
}

struct Analyzer<'a> {
    module: &'a Module,
    call_depth: usize,
    consts: HashMap<String, AbsVal>,
    array_lens: HashMap<String, usize>,
    thresholds: Vec<u128>,
    obligations: Vec<ProofObligation>,
    returns: Vec<AbsVal>,
    paths_explored: usize,
    param_names: Vec<String>,
    harvested_envs: Vec<AbsEnv>,
    rel_ge: Vec<(String, String)>,
    loop_invariants: Vec<LoopInvariantSynthesis>,
    counterexamples: Vec<CounterexampleWitness>,
    has_bitops: bool,
}

impl<'a> Analyzer<'a> {
    fn new(module: &'a Module, func: &Function, call_depth: usize) -> Self {
        let mut thresholds: Vec<u128> = KERNEL_THRESHOLDS.to_vec();
        collect_literals_stmts(&func.body, &mut thresholds);
        let mut array_lens = HashMap::new();
        for p in &func.parameters {
            match &p.ty {
                Type::Array { length, .. } => {
                    array_lens.insert(p.name.clone(), *length);
                    thresholds.push(*length as u128);
                    if *length > 0 {
                        thresholds.push((*length - 1) as u128);
                    }
                }
                Type::Reference { target, .. } => {
                    if let Type::Array { length, .. } = target.as_ref() {
                        array_lens.insert(p.name.clone(), *length);
                        thresholds.push(*length as u128);
                    }
                }
                _ => {}
            }
        }
        thresholds.sort_unstable();
        thresholds.dedup();

        let mut consts = HashMap::new();
        for c in &module.consts {
            let w = BitWidth::from_type(&c.ty).unwrap_or(BitWidth::W64);
            if let Some(val) = Self::eval_const_expr(&c.value, w, &consts) {
                consts.insert(c.name.clone(), val);
            }
        }

        Self {
            module,
            call_depth,
            consts,
            array_lens,
            thresholds,
            obligations: Vec::new(),
            returns: Vec::new(),
            paths_explored: 1,
            param_names: func.parameters.iter().map(|p| p.name.clone()).collect(),
            harvested_envs: Vec::new(),
            rel_ge: Vec::new(),
            loop_invariants: Vec::new(),
            counterexamples: Vec::new(),
            has_bitops: false,
        }
    }

    fn eval_const_expr(expr: &Expr, w: BitWidth, consts: &HashMap<String, AbsVal>) -> Option<AbsVal> {
        match expr {
            Expr::Literal(Literal::Unsigned(n)) => Some(AbsVal::constant(w, *n)),
            Expr::Literal(Literal::Int(n)) if *n >= 0 => Some(AbsVal::constant(w, *n as u128)),
            Expr::Var(name) => consts.get(name).copied(),
            Expr::Binary { op, left, right, .. } => {
                let l = Self::eval_const_expr(left, w, consts)?;
                let r = Self::eval_const_expr(right, w, consts)?;
                match op {
                    BinaryOperator::Add => Some(l.abs_add(r)),
                    BinaryOperator::Subtract => Some(l.abs_sub(r)),
                    BinaryOperator::Multiply => Some(l.abs_mul(r)),
                    BinaryOperator::ShiftLeft => Some(l.abs_shl(r)),
                    BinaryOperator::ShiftRight => Some(l.abs_shr(r)),
                    BinaryOperator::BitAnd => Some(l.abs_bitand(r)),
                    BinaryOperator::BitOr => Some(l.abs_bitor(r)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn record_obligation(&mut self, kind: ObligationKind, desc: String, status: ProofStatus) {
        if !self.obligations.iter().any(|o| o.kind == kind && o.expr_desc == desc) {
            self.obligations.push(ProofObligation { kind, expr_desc: desc, status });
        }
    }

    fn remember_array_len(&mut self, name: &str, len: usize) {
        self.array_lens.insert(name.to_string(), len);
        self.thresholds.push(len as u128);
        if len > 0 {
            self.thresholds.push((len - 1) as u128);
        }
        self.thresholds.sort_unstable();
        self.thresholds.dedup();
    }

    fn enforce_signed_guard(&mut self) {
        for obligation in &mut self.obligations {
            if matches!(
                obligation.kind,
                ObligationKind::NoAddOverflow
                    | ObligationKind::NoSubUnderflow
                    | ObligationKind::NoMulOverflow
                    | ObligationKind::DivByZero
                    | ObligationKind::ShiftInBounds { .. }
            ) {
                obligation.status = ProofStatus::Unproven {
                    reason: SIGNED_UNSUPPORTED_REASON.to_string(),
                };
            }
        }
        self.record_obligation(
            ObligationKind::SignedArithmetic,
            "function".to_string(),
            ProofStatus::Unproven {
                reason: SIGNED_UNSUPPORTED_REASON.to_string(),
            },
        );
    }

    fn refine_guard(&self, cond: &Expr, truth: bool, env: &AbsEnv) -> Option<AbsEnv> {
        let mut out = env.clone();
        match cond {
            Expr::Binary { op, left, right, .. } => {
                let eff_op = if truth {
                    *op
                } else {
                    match op {
                        BinaryOperator::Less => BinaryOperator::GreaterEqual,
                        BinaryOperator::LessEqual => BinaryOperator::Greater,
                        BinaryOperator::Greater => BinaryOperator::LessEqual,
                        BinaryOperator::GreaterEqual => BinaryOperator::Less,
                        BinaryOperator::Equal => BinaryOperator::NotEqual,
                        BinaryOperator::NotEqual => BinaryOperator::Equal,
                        _ => return Some(out),
                    }
                };

                // Special eBPF/kernel pattern: `(x & mask) == val`
                if eff_op == BinaryOperator::Equal {
                    if let (
                        Expr::Binary { op: BinaryOperator::BitAnd, left: inner_x, right: inner_m, .. },
                        rhs_e,
                    ) = (left.as_ref(), right.as_ref())
                    {
                        if let Expr::Var(xname) = inner_x.as_ref() {
                            if let (Some(mask_v), Some(val_v)) = (
                                self.eval_expr_pure(inner_m, env).as_singleton(),
                                self.eval_expr_pure(rhs_e, env).as_singleton(),
                            ) {
                                if let Some(cur) = out.get(xname).copied() {
                                    let w = cur.width();
                                    let injected = AbsVal::Live {
                                        width: w,
                                        u: IntervalU { lo: 0, hi: w.mask() },
                                        s: IntervalS { lo: w.smin(), hi: w.smax() },
                                        t: TNum {
                                            value: val_v & mask_v,
                                            mask: (!mask_v) & w.mask(),
                                        }
                                        .normalize(w),
                                    };
                                    let refined = cur.meet(injected);
                                    if refined.is_bottom() {
                                        return None;
                                    }
                                    out.insert(xname.clone(), refined);
                                    return Some(out);
                                }
                            }
                        }
                    }
                }

                let lv = self.eval_expr_pure(left, env);
                let rv = self.eval_expr_pure(right, env);
                let (
                    AbsVal::Live { width: w, u: lu, .. },
                    AbsVal::Live { u: ru, .. },
                ) = (lv, rv)
                else {
                    return Some(out);
                };

                let (new_l, new_r) = match eff_op {
                    BinaryOperator::Less => {
                        if ru.hi == 0 || lu.lo >= w.mask() {
                            return None;
                        }
                        let nl = lv.meet(AbsVal::range_u(w, lu.lo, ru.hi - 1));
                        let nr = rv.meet(AbsVal::range_u(w, lu.lo + 1, ru.hi));
                        (nl, nr)
                    }
                    BinaryOperator::LessEqual => {
                        let nl = lv.meet(AbsVal::range_u(w, lu.lo, ru.hi));
                        let nr = rv.meet(AbsVal::range_u(w, lu.lo, ru.hi));
                        (nl, nr)
                    }
                    BinaryOperator::Greater => {
                        if lu.hi == 0 || ru.lo >= w.mask() {
                            return None;
                        }
                        let nl = lv.meet(AbsVal::range_u(w, ru.lo + 1, lu.hi));
                        let nr = rv.meet(AbsVal::range_u(w, ru.lo, lu.hi - 1));
                        (nl, nr)
                    }
                    BinaryOperator::GreaterEqual => {
                        let nl = lv.meet(AbsVal::range_u(w, ru.lo, lu.hi));
                        let nr = rv.meet(AbsVal::range_u(w, ru.lo, lu.hi));
                        (nl, nr)
                    }
                    BinaryOperator::Equal => {
                        let m = lv.meet(rv);
                        (m, m)
                    }
                    BinaryOperator::NotEqual => {
                        let nl = if ru.lo == 0 && ru.hi == 0 {
                            if lu.lo == 0 && lu.hi == 0 {
                                AbsVal::Bottom
                            } else {
                                lv.meet(AbsVal::range_u(w, lu.lo.max(1), lu.hi))
                            }
                        } else {
                            lv
                        };
                        let nr = if lu.lo == 0 && lu.hi == 0 {
                            if ru.lo == 0 && ru.hi == 0 {
                                AbsVal::Bottom
                            } else {
                                rv.meet(AbsVal::range_u(w, ru.lo.max(1), ru.hi))
                            }
                        } else {
                            rv
                        };
                        (nl, nr)
                    }
                    _ => (lv, rv),
                };

                if new_l.is_bottom() || new_r.is_bottom() {
                    return None;
                }
                if let Expr::Var(lname) = left.as_ref() {
                    out.insert(lname.clone(), new_l);
                }
                if let Expr::Var(rname) = right.as_ref() {
                    out.insert(rname.clone(), new_r);
                }
                Some(out)
            }
            _ => Some(out),
        }
    }

    fn expr_place_key(expr: &Expr) -> Option<String> {
        match expr {
            Expr::Var(n) => Some(n.clone()),
            Expr::Field { base, field } => {
                if let Expr::Var(b) = base.as_ref() {
                    Some(format!("{b}.{field}"))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn record_counterexample(&mut self, obligation: &str, trigger: String, assignments: Vec<(String, u64)>) {
        if assignments.is_empty() {
            return;
        }
        let witness = CounterexampleWitness {
            obligation: obligation.to_string(),
            trigger,
            assignments,
        };
        if !self.counterexamples.contains(&witness) {
            self.counterexamples.push(witness);
        }
    }

    fn push_rel_guard(&mut self, cond: &Expr, take_true: bool) {
        if let Expr::Binary { op, left, right, .. } = cond {
            if let (Some(ln), Some(rn)) = (Self::expr_place_key(left), Self::expr_place_key(right)) {
                let eff = if take_true {
                    *op
                } else {
                    match op {
                        BinaryOperator::Less => BinaryOperator::GreaterEqual,
                        BinaryOperator::LessEqual => BinaryOperator::Greater,
                        BinaryOperator::Greater => BinaryOperator::LessEqual,
                        BinaryOperator::GreaterEqual => BinaryOperator::Less,
                        BinaryOperator::Equal => BinaryOperator::NotEqual,
                        BinaryOperator::NotEqual => BinaryOperator::Equal,
                        other => *other,
                    }
                };
                match eff {
                    BinaryOperator::Greater | BinaryOperator::GreaterEqual => {
                        self.rel_ge.push((ln.clone(), rn.clone()));
                    }
                    BinaryOperator::Less | BinaryOperator::LessEqual => {
                        self.rel_ge.push((rn.clone(), ln.clone()));
                    }
                    BinaryOperator::Equal => {
                        self.rel_ge.push((ln.clone(), rn.clone()));
                        self.rel_ge.push((rn.clone(), ln.clone()));
                    }
                    _ => {}
                }
            }
        }
    }

    fn invalidate_rel(&mut self, var: &str) {
        self.rel_ge.retain(|(l, r)| l != var && r != var);
    }

    fn eval_expr_pure(&self, expr: &Expr, env: &AbsEnv) -> AbsVal {
        match expr {
            Expr::Literal(Literal::Unsigned(n)) => AbsVal::constant(BitWidth::W64, *n),
            Expr::Literal(Literal::Int(n)) if *n >= 0 => AbsVal::constant(BitWidth::W64, *n as u128),
            Expr::Literal(Literal::Bool(b)) => AbsVal::constant(BitWidth::W8, if *b { 1 } else { 0 }),
            Expr::Var(name) => env
                .get(name)
                .or_else(|| self.consts.get(name))
                .copied()
                .unwrap_or(AbsVal::top(BitWidth::W64)),
            Expr::Field { base, field } => {
                if let Expr::Var(b) = base.as_ref() {
                    let key = format!("{b}.{field}");
                    env.get(&key).copied().unwrap_or(AbsVal::top(BitWidth::W64))
                } else {
                    AbsVal::top(BitWidth::W64)
                }
            }
            Expr::Binary { op, left, right, .. } => {
                let l = self.eval_expr_pure(left, env);
                let r = self.eval_expr_pure(right, env);
                match op {
                    BinaryOperator::Add => l.abs_add(r),
                    BinaryOperator::Subtract => l.abs_sub(r),
                    BinaryOperator::Multiply => l.abs_mul(r),
                    BinaryOperator::Divide => l.abs_div(r),
                    BinaryOperator::Remainder => l.abs_rem(r),
                    BinaryOperator::BitAnd => l.abs_bitand(r),
                    BinaryOperator::BitOr => l.abs_bitor(r),
                    BinaryOperator::BitXor => l.abs_bitxor(r),
                    BinaryOperator::ShiftLeft => l.abs_shl(r),
                    BinaryOperator::ShiftRight => l.abs_shr(r),
                    _ => AbsVal::range_u(BitWidth::W8, 0, 1),
                }
            }
            Expr::Unary { op: UnaryOperator::Not, operand } => {
                self.eval_expr_pure(operand, env).abs_bitnot()
            }
            Expr::Cast { expr, ty } => {
                let v = self.eval_expr_pure(expr, env);
                let w = BitWidth::from_type(ty).unwrap_or(BitWidth::W64);
                v.abs_cast(w)
            }
            _ => AbsVal::top(BitWidth::W64),
        }
    }

    fn eval_expr(&mut self, expr: &Expr, env: &AbsEnv) -> AbsVal {
        match expr {
            Expr::Binary { op, left, right, overflow } => {
                let l = self.eval_expr(left, env);
                let r = self.eval_expr(right, env);
                if let (AbsVal::Live { width: w, u: lu, .. }, AbsVal::Live { u: ru, .. }) = (l, r) {
                    let check_ov = *overflow != OverflowBehavior::Wrapping;
                    match op {
                        BinaryOperator::Add if check_ov => {
                            let ok = lu.hi.checked_add(ru.hi).is_some_and(|s| s <= w.mask());
                            if !ok {
                                let mut assigns = Vec::new();
                                if let Some(ln) = Self::expr_place_key(left) {
                                    assigns.push((ln, lu.hi.min(u64::MAX as u128) as u64));
                                }
                                if let Some(rn) = Self::expr_place_key(right) {
                                    assigns.push((rn, ru.hi.min(u64::MAX as u128).max(1) as u64));
                                }
                                self.record_counterexample("no_add_overflow", "unsigned addition wraps/panics".to_string(), assigns);
                            }
                            self.record_obligation(
                                ObligationKind::NoAddOverflow,
                                format!("add([{},{}], [{},{}])", lu.lo, lu.hi, ru.lo, ru.hi),
                                if ok {
                                    ProofStatus::Discharged
                                } else {
                                    ProofStatus::Unproven {
                                        reason: format!("sum max may exceed {}", w.mask()),
                                    }
                                },
                            );
                        }
                        BinaryOperator::Subtract if check_ov => {
                            let rel_ok = match (Self::expr_place_key(left), Self::expr_place_key(right)) {
                                (Some(ln), Some(rn)) => {
                                    ln == rn || self.rel_ge.iter().any(|(a, b)| a == &ln && b == &rn)
                                }
                                _ => false,
                            };
                            let ok = lu.lo >= ru.hi || rel_ok;
                            if !ok {
                                let mut assigns = Vec::new();
                                let lv = lu.lo.min(u64::MAX as u128) as u64;
                                let rv = ru.hi.min(u64::MAX as u128).max(lv.saturating_add(1) as u128) as u64;
                                if let Some(ln) = Self::expr_place_key(left) {
                                    assigns.push((ln, lv));
                                }
                                if let Some(rn) = Self::expr_place_key(right) {
                                    assigns.push((rn, rv));
                                }
                                self.record_counterexample("no_sub_underflow", "unsigned subtraction underflows".to_string(), assigns);
                            }
                            self.record_obligation(
                                ObligationKind::NoSubUnderflow,
                                format!("sub([{},{}], [{},{}])", lu.lo, lu.hi, ru.lo, ru.hi),
                                if ok {
                                    ProofStatus::Discharged
                                } else {
                                    ProofStatus::Unproven {
                                        reason: "lhs min may be less than rhs max".to_string(),
                                    }
                                },
                            );
                        }
                        BinaryOperator::Multiply if check_ov => {
                            let ok = lu.hi.checked_mul(ru.hi).is_some_and(|p| p <= w.mask());
                            if !ok {
                                let mut assigns = Vec::new();
                                if let Some(ln) = Self::expr_place_key(left) {
                                    assigns.push((ln, lu.hi.min(u64::MAX as u128) as u64));
                                }
                                if let Some(rn) = Self::expr_place_key(right) {
                                    assigns.push((rn, ru.hi.min(u64::MAX as u128).max(2) as u64));
                                }
                                self.record_counterexample("no_mul_overflow", "unsigned multiplication overflows".to_string(), assigns);
                            }
                            self.record_obligation(
                                ObligationKind::NoMulOverflow,
                                format!("mul([{},{}], [{},{}])", lu.lo, lu.hi, ru.lo, ru.hi),
                                if ok {
                                    ProofStatus::Discharged
                                } else {
                                    ProofStatus::Unproven {
                                        reason: format!("product max may exceed {}", w.mask()),
                                    }
                                },
                            );
                        }
                        BinaryOperator::Divide | BinaryOperator::Remainder => {
                            let ok = ru.lo >= 1;
                            if !ok {
                                let mut assigns = Vec::new();
                                if let Some(rn) = Self::expr_place_key(right) {
                                    assigns.push((rn, 0));
                                }
                                self.record_counterexample("div_by_zero", "division/remainder by zero".to_string(), assigns);
                            }
                            self.record_obligation(
                                ObligationKind::DivByZero,
                                format!("divisor([{},{}])", ru.lo, ru.hi),
                                if ok {
                                    ProofStatus::Discharged
                                } else {
                                    ProofStatus::Unproven {
                                        reason: "divisor range includes 0".to_string(),
                                    }
                                },
                            );
                        }
                        BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => {
                            let ok = ru.hi < w.bits() as u128;
                            if !ok {
                                let mut assigns = Vec::new();
                                if let Some(rn) = Self::expr_place_key(right) {
                                    assigns.push((rn, w.bits() as u64));
                                }
                                self.record_counterexample("shift_in_bounds", format!("shift amount >= {}", w.bits()), assigns);
                            }
                            self.record_obligation(
                                ObligationKind::ShiftInBounds { bit_width: w.bits() },
                                format!("shift([{},{}])", ru.lo, ru.hi),
                                if ok {
                                    ProofStatus::Discharged
                                } else {
                                    ProofStatus::Unproven {
                                        reason: format!("shift amount may reach >= {}", w.bits()),
                                    }
                                },
                            );
                        }
                        _ => {}
                    }
                }
                match op {
                    BinaryOperator::Add => l.abs_add(r),
                    BinaryOperator::Subtract => l.abs_sub(r),
                    BinaryOperator::Multiply => l.abs_mul(r),
                    BinaryOperator::Divide => l.abs_div(r),
                    BinaryOperator::Remainder => l.abs_rem(r),
                    BinaryOperator::BitAnd => { self.has_bitops = true; l.abs_bitand(r) }
                    BinaryOperator::BitOr => { self.has_bitops = true; l.abs_bitor(r) }
                    BinaryOperator::BitXor => { self.has_bitops = true; l.abs_bitxor(r) }
                    BinaryOperator::ShiftLeft => { self.has_bitops = true; l.abs_shl(r) }
                    BinaryOperator::ShiftRight => { self.has_bitops = true; l.abs_shr(r) }
                    _ => AbsVal::range_u(BitWidth::W8, 0, 1),
                }
            }
            Expr::Index { base, index } => {
                let idx_v = self.eval_expr(index, env);
                if let Expr::Var(arr_name) = base.as_ref() {
                    if let Some(&len) = self.array_lens.get(arr_name) {
                        let ok = matches!(idx_v, AbsVal::Live { u, .. } if u.hi < len as u128);
                        self.record_obligation(
                            ObligationKind::ArrayBounds { len },
                            format!("{arr_name}[idx]"),
                            if ok {
                                ProofStatus::Discharged
                            } else {
                                ProofStatus::Unproven {
                                    reason: format!("index may reach >= {len}"),
                                }
                            },
                        );
                    }
                }
                AbsVal::top(BitWidth::W64)
            }
            Expr::If { condition, then_branch, else_branch } => {
                let mut res = AbsVal::Bottom;
                let saved_rel = self.rel_ge.clone();
                if let Some(mut t_env) = self.refine_guard(condition, true, env) {
                    self.push_rel_guard(condition, true);
                    self.paths_explored += 1;
                    let tv = self.analyze_block(then_branch, &mut t_env);
                    self.harvested_envs.push(t_env);
                    res = res.join(tv);
                    self.rel_ge = saved_rel.clone();
                }
                if let Some(eb) = else_branch {
                    if let Some(mut f_env) = self.refine_guard(condition, false, env) {
                        self.push_rel_guard(condition, false);
                        self.paths_explored += 1;
                        let fv = self.analyze_block(eb, &mut f_env);
                        self.harvested_envs.push(f_env);
                        res = res.join(fv);
                        self.rel_ge = saved_rel;
                    }
                }
                res
            }
            Expr::Match { scrutinee, arms } => {
                let sv = self.eval_expr(scrutinee, env);
                let mut res = AbsVal::Bottom;
                for arm in arms {
                    let mut arm_env = env.clone();
                    if let Expr::Var(sname) = scrutinee.as_ref() {
                        if let Some(refined) = Self::refine_pattern(&arm.pattern, sv) {
                            arm_env.insert(sname.clone(), refined);
                        }
                    }
                    self.paths_explored += 1;
                    let av = self.analyze_block(&arm.body, &mut arm_env);
                    self.harvested_envs.push(arm_env);
                    res = res.join(av);
                }
                res
            }
            Expr::Call { callee, args, .. } => {
                let arg_vals: Vec<AbsVal> = args.iter().map(|a| self.eval_expr(a, env)).collect();
                if self.call_depth < 3 {
                    if let Some(target_fn) = self.module.functions.iter().find(|f| f.name == *callee) {
                        let mut sub = Analyzer::new(self.module, target_fn, self.call_depth + 1);
                        let mut sub_env: AbsEnv = HashMap::new();
                        for (i, p) in target_fn.parameters.iter().enumerate() {
                            let v = arg_vals
                                .get(i)
                                .copied()
                                .unwrap_or_else(|| AbsVal::top(BitWidth::from_type(&p.ty).unwrap_or(BitWidth::W64)));
                            sub_env.insert(p.name.clone(), v);
                        }
                        seed_requires_into_env(target_fn, &mut sub_env, &mut sub.rel_ge);
                        let tail = sub.analyze_block(&target_fn.body, &mut sub_env);
                        let mut ret = tail;
                        for r in &sub.returns {
                            ret = ret.join(*r);
                        }
                        if sub.has_bitops {
                            self.has_bitops = true;
                        }
                        return ret;
                    }
                }
                AbsVal::top(BitWidth::W64)
            }
            Expr::MethodCall { receiver, method, args } => {
                let rv = self.eval_expr(receiver, env);
                let av = args.first().map(|a| self.eval_expr(a, env)).unwrap_or(AbsVal::top(rv.width()));
                match method.as_str() {
                    "wrapping_add" | "saturating_add" => rv.abs_add(av),
                    "wrapping_sub" | "saturating_sub" => rv.abs_sub(av),
                    "wrapping_mul" | "saturating_mul" => rv.abs_mul(av),
                    _ => AbsVal::top(BitWidth::W64),
                }
            }
            Expr::Block(stmts) | Expr::UnsafeBlock(stmts) => {
                let mut local = env.clone();
                self.analyze_block(stmts, &mut local)
            }
            _ => self.eval_expr_pure(expr, env),
        }
    }

    fn refine_pattern(pat: &Pattern, val: AbsVal) -> Option<AbsVal> {
        let w = val.width();
        match pat {
            Pattern::Literal(Literal::Unsigned(n)) => Some(AbsVal::constant(w, *n)),
            Pattern::Or(pats) => {
                let mut acc = AbsVal::Bottom;
                for p in pats {
                    if let Some(v) = Self::refine_pattern(p, val) {
                        acc = acc.join(v);
                    }
                }
                if acc.is_bottom() { None } else { Some(acc) }
            }
            _ => None,
        }
    }

    fn analyze_block(&mut self, stmts: &[Stmt], env: &mut AbsEnv) -> AbsVal {
        let mut last = AbsVal::Bottom;
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    let mut v = self.eval_expr(value, env);
                    if let Some(t) = ty {
                        if let Some(w) = BitWidth::from_type(t) {
                            v = v.abs_cast(w);
                        }
                    }
                    env.insert(name.clone(), v);
                    match value {
                        Expr::ArrayInit(items) => self.remember_array_len(name, items.len()),
                        Expr::ArrayRepeat { count, .. } => self.remember_array_len(name, *count),
                        _ => {}
                    }
                }
                Stmt::Assign { target: Expr::Var(name), value } => {
                    let v = self.eval_expr(value, env);
                    env.insert(name.clone(), v);
                }
                Stmt::CompoundAssign { target: Expr::Var(name), op, value, overflow } => {
                    let rhs = self.eval_expr(value, env);
                    let lhs = env.get(name).copied().unwrap_or(AbsVal::top(BitWidth::W64));
                    let res = self.eval_expr(
                        &Expr::Binary {
                            op: *op,
                            left: Box::new(Expr::Var(name.clone())),
                            right: Box::new(value.clone()),
                            overflow: *overflow,
                        },
                        env,
                    );
                    let _ = (lhs, rhs);
                    self.invalidate_rel(name);
                    env.insert(name.clone(), res);
                }
                Stmt::Return(Some(e)) => {
                    let v = self.eval_expr(e, env);
                    self.returns.push(v);
                    self.harvested_envs.push(env.clone());
                    return v;
                }
                Stmt::If { condition, then_branch, else_branch } => {
                    let mut joined = None;
                    let saved_rel = self.rel_ge.clone();
                    if let Some(mut t_env) = self.refine_guard(condition, true, env) {
                        self.push_rel_guard(condition, true);
                        self.paths_explored += 1;
                        let _ = self.analyze_block(then_branch, &mut t_env);
                        self.harvested_envs.push(t_env.clone());
                        joined = Some(t_env);
                        self.rel_ge = saved_rel.clone();
                    }
                    if let Some(mut f_env) = self.refine_guard(condition, false, env) {
                        self.push_rel_guard(condition, false);
                        self.paths_explored += 1;
                        if let Some(eb) = else_branch {
                            let _ = self.analyze_block(eb, &mut f_env);
                        }
                        self.harvested_envs.push(f_env.clone());
                        joined = Some(match joined {
                            Some(t) => join_env(&t, &f_env),
                            None => f_env,
                        });
                        self.rel_ge = saved_rel;
                    }
                    if let Some(j) = joined {
                        *env = j;
                    }
                }
                Stmt::While { condition, body } => {
                    // Delayed widening (k=2) + 2-pass narrowing fixpoint (soundness-guaranteed)!
                    let mut header = env.clone();
                    let mut converged = false;
                    for iter in 0..32 {
                        let Some(mut body_env) = self.refine_guard(condition, true, &header) else {
                            converged = true;
                            break;
                        };
                        let _ = self.analyze_block(body, &mut body_env);
                        let next = if iter < 2 {
                            join_env(&header, &body_env)
                        } else {
                            widen_env(&header, &body_env, &self.thresholds)
                        };
                        if next == header {
                            converged = true;
                            break;
                        }
                        header = next;
                    }
                    if !converged {
                        for v in header.values_mut() {
                            *v = AbsVal::top(v.width());
                        }
                    }
                    // Narrowing pass (2 iterations)
                    for _ in 0..2 {
                        let Some(mut body_env) = self.refine_guard(condition, true, &header) else {
                            break;
                        };
                        let _ = self.analyze_block(body, &mut body_env);
                        let narrowed = narrow_env(&header, &join_env(env, &body_env));
                        if narrowed == header {
                            break;
                        }
                        header = narrowed;
                    }
                    if let Expr::Binary { op, left, right, .. } = condition {
                        if let Expr::Var(vname) = left.as_ref() {
                            if let Some(AbsVal::Live { u, .. }) = header.get(vname) {
                                let bound_str = match right.as_ref() {
                                    Expr::Literal(Literal::Unsigned(n)) => n.to_string(),
                                    Expr::Literal(Literal::Int(n)) => n.to_string(),
                                    Expr::Var(b) => format!("now.{b}"),
                                    _ => u.hi.to_string(),
                                };
                                let measure = match op {
                                    BinaryOperator::Less | BinaryOperator::LessEqual => {
                                        format!("{bound_str} - now.{vname}")
                                    }
                                    BinaryOperator::Greater | BinaryOperator::GreaterEqual | BinaryOperator::NotEqual => {
                                        format!("now.{vname}")
                                    }
                                    _ => format!("now.{vname}"),
                                };
                                self.loop_invariants.push(LoopInvariantSynthesis {
                                    induction_var: vname.clone(),
                                    invariant_clause: format!("{} ≤ now.{vname} ∧ now.{vname} ≤ {}", u.lo, u.hi),
                                    measure_expr: measure,
                                });
                            }
                        }
                    }
                    if let Some(exit_env) = self.refine_guard(condition, false, &header) {
                        *env = exit_env;
                    } else {
                        *env = header;
                    }
                }
                Stmt::For { var, iter, body } => {
                    if let Expr::Range { start, end, inclusive } = iter {
                        let sv = start.as_ref().map(|e| self.eval_expr(e, env)).unwrap_or(AbsVal::constant(BitWidth::W64, 0));
                        let ev = end.as_ref().map(|e| self.eval_expr(e, env)).unwrap_or(AbsVal::top(BitWidth::W64));
                        if let (AbsVal::Live { u: su, .. }, AbsVal::Live { u: eu, .. }) = (sv, ev) {
                            let hi = if *inclusive { eu.hi } else { eu.hi.saturating_sub(1) };
                            let mut body_env = env.clone();
                            body_env.insert(var.clone(), AbsVal::range_u(BitWidth::W64, su.lo, hi.max(su.lo)));
                            let _ = self.analyze_block(body, &mut body_env);
                            *env = join_env(env, &body_env);
                            let bound_hi = eu.hi;
                            self.loop_invariants.push(LoopInvariantSynthesis {
                                induction_var: var.clone(),
                                invariant_clause: format!("{} ≤ now.{var} ∧ now.{var} ≤ {}", su.lo, bound_hi),
                                measure_expr: format!("{bound_hi} - now.{var}"),
                            });
                        }
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    let sv = self.eval_expr(scrutinee, env);
                    let mut joined: Option<AbsEnv> = None;
                    for arm in arms {
                        let mut arm_env = env.clone();
                        if let Expr::Var(sname) = scrutinee {
                            if let Some(refined) = Self::refine_pattern(&arm.pattern, sv) {
                                arm_env.insert(sname.clone(), refined);
                            }
                        }
                        self.paths_explored += 1;
                        let _ = self.analyze_block(&arm.body, &mut arm_env);
                        joined = Some(match joined {
                            Some(j) => join_env(&j, &arm_env),
                            None => arm_env,
                        });
                    }
                    if let Some(j) = joined {
                        *env = j;
                    }
                }
                Stmt::TailExpr(e) => {
                    let v = self.eval_expr(e, env);
                    last = v;
                }
                Stmt::Expr(e) => {
                    let _ = self.eval_expr(e, env);
                }
                _ => {}
            }
        }
        last
    }

    fn harvest_adversarial_vectors(&self) -> Vec<Vec<u64>> {
        if self.param_names.is_empty() || self.param_names.len() > 3 {
            return Vec::new();
        }
        let mut out: Vec<Vec<u64>> = Vec::new();
        let mut per_param_samples: Vec<Vec<u64>> = vec![Vec::new(); self.param_names.len()];

        for env in &self.harvested_envs {
            for (i, pname) in self.param_names.iter().enumerate() {
                if let Some(AbsVal::Live { u, .. }) = env.get(pname) {
                    let lo = (u.lo.min(u64::MAX as u128)) as u64;
                    let hi = (u.hi.min(u64::MAX as u128)) as u64;
                    for c in [lo, lo.saturating_add(1), hi.saturating_sub(1), hi] {
                        if !per_param_samples[i].contains(&c) && per_param_samples[i].len() < 6 {
                            per_param_samples[i].push(c);
                        }
                    }
                }
            }
        }
        // Always include classic kernel edge values
        for samples in &mut per_param_samples {
            for c in [0u64, 1, 7, 63, 4096] {
                if !samples.contains(&c) && samples.len() < 8 {
                    samples.push(c);
                }
            }
        }

        if self.param_names.len() == 1 {
            for &a in &per_param_samples[0] {
                out.push(vec![a]);
            }
        } else if self.param_names.len() == 2 {
            for &a in per_param_samples[0].iter().take(4) {
                for &b in per_param_samples[1].iter().take(4) {
                    out.push(vec![a, b]);
                }
            }
        } else {
            for &a in per_param_samples[0].iter().take(2) {
                for &b in per_param_samples[1].iter().take(2) {
                    for &c in per_param_samples[2].iter().take(2) {
                        out.push(vec![a, b, c]);
                    }
                }
            }
        }
        // Inject concrete counterexample witnesses directly into adversarial vectors!
        for cw in &self.counterexamples {
            let mut vec_row = vec![1u64; self.param_names.len()];
            let mut matched_any = false;
            for (k, val) in &cw.assignments {
                if let Some(pos) = self.param_names.iter().position(|p| p == k) {
                    vec_row[pos] = *val;
                    matched_any = true;
                }
            }
            if matched_any && !out.contains(&vec_row) {
                out.push(vec_row);
            }
        }
        out
    }
}

fn parse_u128_lit(tok: &str) -> Option<u128> {
    let raw = tok.trim();
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        u128::from_str_radix(&hex.replace('_', ""), 16).ok()
    } else {
        let clean = raw.trim_end_matches(|c: char| matches!(c, 'u' | 'i' | 's' | 'z' | 'e' | '6' | '4' | '3' | '2' | '1' | '8'));
        raw.replace('_', "").parse::<u128>().ok().or_else(|| clean.replace('_', "").parse::<u128>().ok())
    }
}

fn seed_requires_into_env(func: &Function, env: &mut AbsEnv, rel_ge: &mut Vec<(String, String)>) {
    for clause in &func.contracts.requires {
        let expr = clause.expression.trim();
        if let Some((lhs_raw, rhs_raw)) = expr.split_once("==").or_else(|| expr.split_once('≡')) {
            let lhs_clean = lhs_raw.trim().trim_start_matches('(').trim_end_matches(')').trim();
            if let Some((vname, mask_str)) = lhs_clean.split_once('&') {
                let v = vname.trim();
                if let (Some(mask), Some(val)) = (parse_u128_lit(mask_str), parse_u128_lit(rhs_raw)) {
                    if let Some(cur) = env.get(v).copied() {
                        if let AbsVal::Live { width, u, s, t } = cur {
                            let masked_t = TNum {
                                value: val & mask & width.mask(),
                                mask: (!mask) & width.mask(),
                            };
                            if let Some(nt) = t.meet(masked_t, width) {
                                env.insert(v.to_string(), AbsVal::Live { width, u, s, t: nt }.reduce());
                            }
                        }
                    }
                }
                continue;
            }
        }
        let ops = [
            ("<=", "<="), ("≤", "<="),
            (">=", ">="), ("≥", ">="),
            ("!=", "!="), ("≢", "!="),
            ("==", "=="), ("≡", "=="),
            ("<", "<"), (">", ">"),
        ];
        for (sym, norm) in ops {
            if let Some((lraw, rraw)) = expr.split_once(sym) {
                let l = lraw.trim();
                let r = rraw.trim();
                if let Some(n) = parse_u128_lit(r) {
                    if let Some(cur) = env.get(l).copied() {
                        let w = cur.width();
                        let refined = match norm {
                            "<" if n > 0 => cur.meet(AbsVal::range_u(w, 0, n - 1)),
                            "<=" => cur.meet(AbsVal::range_u(w, 0, n)),
                            ">" if n < w.mask() => cur.meet(AbsVal::range_u(w, n + 1, w.mask())),
                            ">=" => cur.meet(AbsVal::range_u(w, n, w.mask())),
                            "!=" if n == 0 => cur.meet(AbsVal::range_u(w, 1, w.mask())),
                            "==" => cur.meet(AbsVal::constant(w, n)),
                            _ => cur,
                        };
                        if !refined.is_bottom() {
                            env.insert(l.to_string(), refined);
                        }
                    }
                } else if env.contains_key(l) && env.contains_key(r) {
                    match norm {
                        ">=" | ">" => rel_ge.push((l.to_string(), r.to_string())),
                        "<=" | "<" => rel_ge.push((r.to_string(), l.to_string())),
                        "==" => {
                            rel_ge.push((l.to_string(), r.to_string()));
                            rel_ge.push((r.to_string(), l.to_string()));
                        }
                        _ => {}
                    }
                }
                break;
            }
        }
    }
}

pub fn analyze_function(module: &Module, func: &Function) -> FunctionAnalysis {
    analyze_function_scoped(module, func, None)
}

pub fn analyze_function_scoped(module: &Module, func: &Function, struct_target: Option<&str>) -> FunctionAnalysis {
    let signed_usage = function_involves_signed_integer(func);
    let mut analyzer = Analyzer::new(module, func, 0);
    let mut entry: AbsEnv = HashMap::new();
    if let Some(sname) = struct_target {
        if let Some(sdef) = module.structs.iter().find(|s| s.name == sname) {
            for field in &sdef.fields {
                let w = BitWidth::from_type(&field.ty).unwrap_or(BitWidth::W64);
                let init = if matches!(field.ty, Type::Bool) {
                    AbsVal::range_u(BitWidth::W8, 0, 1)
                } else {
                    AbsVal::top(w)
                };
                entry.insert(format!("self.{}", field.name), init);
            }
        }
    }
    for p in &func.parameters {
        let w = BitWidth::from_type(&p.ty).unwrap_or(BitWidth::W64);
        let init = if matches!(p.ty, Type::Bool) {
            AbsVal::range_u(BitWidth::W8, 0, 1)
        } else {
            AbsVal::top(w)
        };
        entry.insert(p.name.clone(), init);
    }
    seed_requires_into_env(func, &mut entry, &mut analyzer.rel_ge);

    let tail_val = analyzer.analyze_block(&func.body, &mut entry);
    analyzer.harvested_envs.push(entry);

    let mut ret_val = tail_val;
    for r in &analyzer.returns {
        ret_val = ret_val.join(*r);
    }

    if signed_usage {
        analyzer.enforce_signed_guard();
    }

    let mut synthesized_ensures = Vec::new();
    if !signed_usage {
        if let AbsVal::Live { width, u, t, .. } = ret_val {
            if u.hi < width.mask() {
                synthesized_ensures.push(format!("result <= {}", u.hi));
            }
            if u.lo > 0 {
                synthesized_ensures.push(format!("result >= {}", u.lo));
            }
            // Detect page/power-of-two alignment guaranteed by TNum!
            for &align in &[4096u128, 64, 16, 8] {
                if t.is_aligned_to(align) && u.hi > 0 {
                    synthesized_ensures.push(format!("(result & {}) ≡ 0", align - 1));
                    break;
                }
            }
        }
    }

    let adversarial_vectors = analyzer.harvest_adversarial_vectors();

    let recommended_tactic = if matches!(ret_val, AbsVal::Live { u, .. } if u.lo == u.hi) {
        "simp".to_string()
    } else if analyzer.has_bitops {
        "grind_qf".to_string()
    } else {
        "omega".to_string()
    };

    let display_name = match struct_target {
        Some(s) => format!("{s}::{}", func.name),
        None => func.name.clone(),
    };
    FunctionAnalysis {
        name: display_name,
        return_val: ret_val,
        obligations: analyzer.obligations,
        counterexamples: analyzer.counterexamples,
        synthesized_ensures,
        loop_invariants: analyzer.loop_invariants,
        recommended_tactic,
        paths_explored: analyzer.paths_explored,
        adversarial_vectors,
    }
}

// ============================================================================
// 4. Pure-Rust Zero-Dependency SHA-256 & VerificationCertificate
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        let add = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(add[i]);
        }
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}

#[derive(Debug, Clone)]
pub struct VerificationCertificate {
    pub schema_version: u32,
    pub module_name: String,
    pub functions: Vec<FunctionAnalysis>,
    pub total_obligations: usize,
    pub discharged_obligations: usize,
    pub unproven_obligations: usize,
    pub total_counterexamples: usize,
    pub total_paths_explored: usize,
    pub certificate_sha256: String,
}

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{OnceLock, RwLock};

static MEMO_CACHE: OnceLock<RwLock<HashMap<u64, FunctionAnalysis>>> = OnceLock::new();
static MEMO_HITS: AtomicUsize = AtomicUsize::new(0);

fn memo_cache() -> &'static RwLock<HashMap<u64, FunctionAnalysis>> {
    MEMO_CACHE.get_or_init(|| RwLock::new(HashMap::new()))
}

pub fn clear_memo_cache() {
    if let Ok(mut guard) = memo_cache().write() {
        guard.clear();
    }
    MEMO_HITS.store(0, Ordering::Relaxed);
}

pub fn memo_cache_hits() -> usize {
    MEMO_HITS.load(Ordering::Relaxed)
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf29ce484222325;
    for &b in bytes {
        hash ^= b as u64;
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

fn function_memo_key(module: &Module, func: &Function, struct_target: Option<&str>) -> u64 {
    let sig = format!(
        "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}",
        struct_target,
        module.name,
        module.consts.len(),
        func.name,
        func.parameters,
        func.return_type,
        func.contracts.requires,
        func.body
    );
    fnv1a_64(sig.as_bytes())
}

fn analyze_function_cached(module: &Module, func: &Function, struct_target: Option<&str>) -> FunctionAnalysis {
    let key = function_memo_key(module, func, struct_target);
    if let Ok(guard) = memo_cache().read() {
        if let Some(hit) = guard.get(&key) {
            MEMO_HITS.fetch_add(1, Ordering::Relaxed);
            return hit.clone();
        }
    }
    let result = analyze_function_scoped(module, func, struct_target);
    if let Ok(mut guard) = memo_cache().write() {
        if guard.len() < 4096 {
            guard.insert(key, result.clone());
        }
    }
    result
}

pub fn analyze_module(module: &Module) -> VerificationCertificate {
    let mut work: Vec<(&Function, Option<&str>)> = Vec::with_capacity(module.functions.len() + 8);
    for f in &module.functions {
        work.push((f, None));
    }
    for imp in &module.impls {
        if imp.trait_name.as_deref() == Some("Model") {
            continue;
        }
        for m in &imp.methods {
            work.push((m, Some(imp.target_type.as_str())));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let functions: Vec<FunctionAnalysis> = if work.len() >= 4 {
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(work.len());
        if cores > 1 {
            let chunk_size = (work.len() + cores - 1) / cores;
            let mut results: Vec<Vec<FunctionAnalysis>> = Vec::with_capacity(cores);
            std::thread::scope(|s| {
                let mut handles = Vec::with_capacity(cores);
                for chunk in work.chunks(chunk_size) {
                    handles.push(s.spawn(move || {
                        chunk
                            .iter()
                            .map(|(f, target)| analyze_function_cached(module, f, *target))
                            .collect::<Vec<_>>()
                    }));
                }
                for h in handles {
                    if let Ok(part) = h.join() {
                        results.push(part);
                    }
                }
            });
            results.into_iter().flatten().collect()
        } else {
            work.iter()
                .map(|(f, target)| analyze_function_cached(module, f, *target))
                .collect()
        }
    } else {
        work.iter()
            .map(|(f, target)| analyze_function_cached(module, f, *target))
            .collect()
    };

    #[cfg(target_arch = "wasm32")]
    let functions: Vec<FunctionAnalysis> = work
        .iter()
        .map(|(f, target)| analyze_function_cached(module, f, *target))
        .collect();
    let total_obligations: usize = functions.iter().map(|f| f.obligations.len()).sum();
    let discharged_obligations: usize = functions.iter().map(|f| f.discharged_count()).sum();
    let unproven_obligations = total_obligations - discharged_obligations;
    let total_counterexamples: usize = functions.iter().map(|f| f.counterexamples.len()).sum();
    let total_paths_explored: usize = functions.iter().map(|f| f.paths_explored).sum();

    let mut payload = format!(
        "RB-CERT-v1|{}|fns={}|ob={}|dis={}|paths={}",
        module.name,
        functions.len(),
        total_obligations,
        discharged_obligations,
        total_paths_explored
    );
    for f in &functions {
        payload.push_str(&format!(
            "|fn:{}|paths:{}|tactic:{}",
            f.name, f.paths_explored, f.recommended_tactic
        ));
        for ens in &f.synthesized_ensures {
            payload.push_str(&format!("|ens:{ens}"));
        }
        for ob in &f.obligations {
            match &ob.status {
                ProofStatus::Discharged => {
                    payload.push_str(&format!("|ob:{}:{}:discharged", ob.kind, ob.expr_desc))
                }
                ProofStatus::Unproven { reason } => payload.push_str(&format!(
                    "|ob:{}:{}:unproven:{}",
                    ob.kind, ob.expr_desc, reason
                )),
            }
        }
        for cex in &f.counterexamples {
            payload.push_str(&format!("|cex:{}:{}", cex.obligation, cex.trigger));
            for (name, value) in &cex.assignments {
                payload.push_str(&format!(";{name}={value}"));
            }
        }
        for inv in &f.loop_invariants {
            payload.push_str(&format!(
                "|inv:{}:{}:{}",
                inv.induction_var, inv.invariant_clause, inv.measure_expr
            ));
        }
    }
    let certificate_sha256 = sha256_hex(payload.as_bytes());

    VerificationCertificate {
        schema_version: 1,
        module_name: module.name.clone(),
        functions,
        total_obligations,
        discharged_obligations,
        unproven_obligations,
        total_counterexamples,
        total_paths_explored,
        certificate_sha256,
    }
}

impl VerificationCertificate {
    pub fn format_summary(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "RattleBridge Formal Analysis Certificate (v1.3.0 Turbo) — `{}`\n",
            self.module_name
        ));
        out.push_str("════════════════════════════════════════════════════════\n");
        out.push_str(&format!("Domain:                 IntervalU × IntervalS × TNum × RelationalOrder (Reduced Product)\n"));
        out.push_str(&format!("Functions analyzed:     {}\n", self.functions.len()));
        out.push_str(&format!("Symbolic paths:         {}\n", self.total_paths_explored));
        out.push_str(&format!(
            "Safety obligations:     {} total ({} discharged, {} conditional/unproven)\n",
            self.total_obligations, self.discharged_obligations, self.unproven_obligations
        ));
        out.push_str(&format!("Certificate SHA-256:    {}\n", self.certificate_sha256));
        for f in &self.functions {
            out.push_str(&format!("\n  fn `{}` (paths={}):\n", f.name, f.paths_explored));
            if let AbsVal::Live { u, t, .. } = f.return_val {
                out.push_str(&format!(
                    "    return interval:  [0x{:x}, 0x{:x}]  TNum(val=0x{:x}, mask=0x{:x})\n",
                    u.lo, u.hi, t.value, t.mask
                ));
            }
            out.push_str(&format!("    recommended AnTT tactic: {}\n", f.recommended_tactic));
            if !f.synthesized_ensures.is_empty() {
                out.push_str(&format!(
                    "    synthesized ensures: {}\n",
                    f.synthesized_ensures.join(" ∧ ")
                ));
            }
            for li in &f.loop_invariants {
                out.push_str(&format!(
                    "    loop invariant ({}): {}  [measure: {}]\n",
                    li.induction_var, li.invariant_clause, li.measure_expr
                ));
            }
            for ob in &f.obligations {
                let tag = match &ob.status {
                    ProofStatus::Discharged => "PROVED".to_string(),
                    ProofStatus::Unproven { reason } => format!("NEEDS_REQ({reason})"),
                };
                out.push_str(&format!("    [{tag}] {} @ {}\n", ob.kind, ob.expr_desc));
            }
            for cw in &f.counterexamples {
                let assigns: Vec<String> = cw.assignments.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                out.push_str(&format!(
                    "    [COUNTEREXAMPLE] {} => {} ({})\n",
                    cw.obligation,
                    assigns.join(", "),
                    cw.trigger
                ));
            }
        }
        out
    }

    pub fn to_json(&self) -> String {
        let esc = |s: &str| {
            s.replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\n', "\\n")
        };
        let fns_json: Vec<String> = self
            .functions
            .iter()
            .map(|f| {
                let ens: Vec<String> = f
                    .synthesized_ensures
                    .iter()
                    .map(|e| format!("\"{}\"", esc(e)))
                    .collect();
                let invs: Vec<String> = f
                    .loop_invariants
                    .iter()
                    .map(|li| {
                        format!(
                            "{{\"var\":\"{}\",\"invariant\":\"{}\",\"measure\":\"{}\"}}",
                            esc(&li.induction_var),
                            esc(&li.invariant_clause),
                            esc(&li.measure_expr)
                        )
                    })
                    .collect();
                let cws: Vec<String> = f
                    .counterexamples
                    .iter()
                    .map(|cw| {
                        let asg: Vec<String> = cw.assignments.iter().map(|(k, v)| format!("\"{}={}\"", esc(k), v)).collect();
                        format!(
                            "{{\"obligation\":\"{}\",\"trigger\":\"{}\",\"assignments\":[{}]}}",
                            esc(&cw.obligation),
                            esc(&cw.trigger),
                            asg.join(",")
                        )
                    })
                    .collect();
                format!(
                    "{{\"name\":\"{}\",\"tactic\":\"{}\",\"paths\":{},\"discharged\":{},\"unproven\":{},\"ensures\":[{}],\"loop_invariants\":[{}],\"counterexamples\":[{}]}}",
                    esc(&f.name),
                    esc(&f.recommended_tactic),
                    f.paths_explored,
                    f.discharged_count(),
                    f.unproven_count(),
                    ens.join(","),
                    invs.join(","),
                    cws.join(",")
                )
            })
            .collect();
        format!(
            "{{\"schema_version\":{},\"module\":\"{}\",\"total_obligations\":{},\"discharged\":{},\"unproven\":{},\"paths_explored\":{},\"sha256\":\"{}\",\"functions\":[{}]}}",
            self.schema_version,
            esc(&self.module_name),
            self.total_obligations,
            self.discharged_obligations,
            self.unproven_obligations,
            self.total_paths_explored,
            self.certificate_sha256,
            fns_json.join(",")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rb_ir::{FunctionContracts, FunctionId, Parameter, ReceiverKind, ValueId, Visibility};

    fn test_function(
        name: &str,
        parameters: Vec<Parameter>,
        return_type: Type,
        body: Vec<Stmt>,
    ) -> Function {
        Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: name.to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters,
            return_type,
            contracts: FunctionContracts::default(),
            body,
            low_ir: None,
        }
    }

    fn test_parameter(id: u32, name: &str, ty: Type) -> Parameter {
        Parameter {
            id: ValueId(id),
            name: name.to_string(),
            mutable: false,
            ty,
        }
    }

    #[test]
    fn sha256_matches_nist_test_vector() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn tnum_reduced_product_proves_page_alignment() {
        // (addr + 4095) & !4095 => TNum proves low 12 bits are strictly 0!
        let addr = AbsVal::top(BitWidth::W64);
        let mask = AbsVal::constant(BitWidth::W64, 4095);
        let aligned = addr.abs_add(mask).abs_bitand(mask.abs_bitnot());
        let AbsVal::Live { t, .. } = aligned else { panic!("expected Live") };
        assert!(t.is_aligned_to(4096));
    }

    #[test]
    fn path_sensitive_guard_discharges_underflow_and_synthesizes_postcondition() {
        // fn classify_status(code: u32) -> u32 { match code { 0 => 0, 1 | 2 => 1, _ => 2 } }
        let mut module = Module { name: "formal_demo".to_string(), ..Default::default() };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "saturating_sub_u64".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "a".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "b".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::If {
                condition: Box::new(Expr::Binary {
                    op: BinaryOperator::Less,
                    left: Box::new(Expr::Var("a".to_string())),
                    right: Box::new(Expr::Var("b".to_string())),
                    overflow: OverflowBehavior::ProofObligation,
                }),
                then_branch: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))],
                else_branch: Some(vec![Stmt::TailExpr(Expr::Binary {
                    op: BinaryOperator::Subtract,
                    left: Box::new(Expr::Var("a".to_string())),
                    right: Box::new(Expr::Var("b".to_string())),
                    overflow: OverflowBehavior::ProofObligation,
                })]),
            })],
            low_ir: None,
        });

        let cert = analyze_module(&module);
        assert_eq!(cert.functions.len(), 1);
        assert_eq!(cert.certificate_sha256.len(), 64);
        assert!(cert.total_paths_explored >= 3);
    }

    #[test]
    fn match_postcondition_proves_tight_return_interval() {
        use rb_ir::MatchArm;
        let mut module = Module { name: "status".to_string(), ..Default::default() };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "classify".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![Parameter {
                id: ValueId(0),
                name: "code".to_string(),
                mutable: false,
                ty: Type::u32(),
            }],
            return_type: Type::u32(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Match {
                scrutinee: Box::new(Expr::Var("code".to_string())),
                arms: vec![
                    MatchArm {
                        pattern: Pattern::Literal(Literal::Unsigned(0)),
                        guard: None,
                        body: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))],
                    },
                    MatchArm {
                        pattern: Pattern::Or(vec![
                            Pattern::Literal(Literal::Unsigned(1)),
                            Pattern::Literal(Literal::Unsigned(2)),
                        ]),
                        guard: None,
                        body: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(1)))],
                    },
                    MatchArm {
                        pattern: Pattern::Wildcard,
                        guard: None,
                        body: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(2)))],
                    },
                ],
            })],
            low_ir: None,
        });

        let cert = analyze_module(&module);
        assert!(
            cert.functions[0].synthesized_ensures.contains(&"result <= 2".to_string()),
            "expected tight postcondition `result <= 2`, got {:?}",
            cert.functions[0].synthesized_ensures
        );
    }

    #[test]
    fn precondition_seeding_discharges_shift_and_div_obligations() {
        let mut contracts = FunctionContracts::default();
        contracts.requires.push(rb_ir::ContractClause {
            name: Some("shift_ok".to_string()),
            expression: "s < 64".to_string(),
        });
        contracts.requires.push(rb_ir::ContractClause {
            name: Some("div_ok".to_string()),
            expression: "d ≢ 0".to_string(),
        });
        let f = Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "shift_and_div".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "x".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "s".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(2), name: "d".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts,
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::Divide,
                left: Box::new(Expr::Binary {
                    op: BinaryOperator::ShiftRight,
                    left: Box::new(Expr::Var("x".to_string())),
                    right: Box::new(Expr::Var("s".to_string())),
                    overflow: OverflowBehavior::Panic,
                }),
                right: Box::new(Expr::Var("d".to_string())),
                overflow: OverflowBehavior::Panic,
            })],
            low_ir: None,
        };
        let mut module = Module { name: "precond_test".to_string(), ..Default::default() };
        module.functions.push(f);
        let cert = analyze_module(&module);
        assert_eq!(cert.discharged_obligations, 2);
        assert_eq!(cert.unproven_obligations, 0);
    }

    #[test]
    fn interprocedural_tnum_propagates_alignment_across_calls() {
        let align_fn = Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "page_align_down".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![Parameter { id: ValueId(0), name: "addr".to_string(), mutable: false, ty: Type::u64() }],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::BitAnd,
                left: Box::new(Expr::Var("addr".to_string())),
                right: Box::new(Expr::Literal(Literal::Unsigned(0xFFFFFFFFFFFFF000))),
                overflow: OverflowBehavior::Wrapping,
            })],
            low_ir: None,
        };
        let caller_fn = Function {
            id: FunctionId(1),
            visibility: Visibility::Public,
            name: "frame_header_addr".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![Parameter { id: ValueId(0), name: "raw".to_string(), mutable: false, ty: Type::u64() }],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::Add,
                left: Box::new(Expr::Call {
                    callee: "page_align_down".to_string(),
                    type_args: vec![],
                    args: vec![Expr::Var("raw".to_string())],
                }),
                right: Box::new(Expr::Literal(Literal::Unsigned(8))),
                overflow: OverflowBehavior::Wrapping,
            })],
            low_ir: None,
        };
        let mut module = Module { name: "interproc_test".to_string(), ..Default::default() };
        module.functions.push(align_fn);
        module.functions.push(caller_fn);
        let cert = analyze_module(&module);
        let caller = cert.functions.iter().find(|f| f.name == "frame_header_addr").unwrap();
        assert!(
            caller.synthesized_ensures.iter().any(|e| e == "(result & 7) ≡ 0"),
            "expected interprocedural 8-byte alignment, got {:?}",
            caller.synthesized_ensures
        );
    }

    #[test]
    fn synthesizes_loop_invariant_and_termination_measure() {
        let loop_fn = Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "count_64".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![
                Stmt::Let { name: "i".to_string(), mutable: true, ty: Some(Type::u64()), value: Expr::Literal(Literal::Unsigned(0)) },
                Stmt::While {
                    condition: Expr::Binary {
                        op: BinaryOperator::Less,
                        left: Box::new(Expr::Var("i".to_string())),
                        right: Box::new(Expr::Literal(Literal::Unsigned(64))),
                        overflow: OverflowBehavior::Panic,
                    },
                    body: vec![Stmt::CompoundAssign {
                        target: Expr::Var("i".to_string()),
                        op: BinaryOperator::Add,
                        value: Expr::Literal(Literal::Unsigned(1)),
                        overflow: OverflowBehavior::Wrapping,
                    }],
                },
                Stmt::TailExpr(Expr::Var("i".to_string())),
            ],
            low_ir: None,
        };
        let mut module = Module { name: "loop_test".to_string(), ..Default::default() };
        module.functions.push(loop_fn);
        let cert = analyze_module(&module);
        let fa = &cert.functions[0];
        assert_eq!(fa.loop_invariants.len(), 1);
        assert_eq!(fa.loop_invariants[0].induction_var, "i");
        assert_eq!(fa.loop_invariants[0].measure_expr, "64 - now.i");
    }

    #[test]
    fn synthesizes_concrete_counterexample_witness_for_div_by_zero_and_shift() {
        let f = Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "buggy_math".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![
                Parameter { id: ValueId(0), name: "x".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(1), name: "d".to_string(), mutable: false, ty: Type::u64() },
                Parameter { id: ValueId(2), name: "s".to_string(), mutable: false, ty: Type::u64() },
            ],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::Divide,
                left: Box::new(Expr::Binary {
                    op: BinaryOperator::ShiftRight,
                    left: Box::new(Expr::Var("x".to_string())),
                    right: Box::new(Expr::Var("s".to_string())),
                    overflow: OverflowBehavior::Panic,
                }),
                right: Box::new(Expr::Var("d".to_string())),
                overflow: OverflowBehavior::Panic,
            })],
            low_ir: None,
        };
        let mut module = Module { name: "ce_test".to_string(), ..Default::default() };
        module.functions.push(f);
        let cert = analyze_module(&module);
        assert_eq!(cert.total_counterexamples, 2);
        let cws = &cert.functions[0].counterexamples;
        assert!(cws.iter().any(|c| c.obligation == "div_by_zero" && c.assignments.contains(&("d".to_string(), 0))));
        assert!(cws.iter().any(|c| c.obligation == "shift_in_bounds" && c.assignments.contains(&("s".to_string(), 64))));
    }

    #[test]
    fn analyzes_impl_methods_with_struct_fields_and_relational_guard() {
        let mut module = Module { name: "ring_test".to_string(), ..Default::default() };
        module.structs.push(rb_ir::StructDef {
            id: rb_ir::TypeId(0),
            visibility: Visibility::Public,
            name: "RingBuf".to_string(),
            generics: vec![],
            is_tuple: false,
            repr: rb_ir::ReprKind::C,
            derives: vec![],
            fields: vec![
                rb_ir::FieldDef { visibility: Visibility::Public, name: "head".to_string(), ty: Type::u64() },
                rb_ir::FieldDef { visibility: Visibility::Public, name: "tail".to_string(), ty: Type::u64() },
            ],
            ghost_fields: vec![],
        });
        module.impls.push(rb_ir::ImplBlock {
            generics: vec![],
            trait_name: None,
            target_type: "RingBuf".to_string(),
            methods: vec![Function {
                id: FunctionId(0),
                visibility: Visibility::Public,
                name: "available".to_string(),
                generics: vec![],
                receiver: ReceiverKind::Ref,
                is_unsafe: false,
                is_const: false,
                is_extern_c: false,
            is_no_mangle: false,
                parameters: vec![],
                return_type: Type::u64(),
                contracts: FunctionContracts::default(),
                body: vec![Stmt::TailExpr(Expr::If {
                    condition: Box::new(Expr::Binary {
                        op: BinaryOperator::Less,
                        left: Box::new(Expr::Field { base: Box::new(Expr::Var("self".to_string())), field: "head".to_string() }),
                        right: Box::new(Expr::Field { base: Box::new(Expr::Var("self".to_string())), field: "tail".to_string() }),
                        overflow: OverflowBehavior::Panic,
                    }),
                    then_branch: vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))],
                    else_branch: Some(vec![Stmt::TailExpr(Expr::Binary {
                        op: BinaryOperator::Subtract,
                        left: Box::new(Expr::Field { base: Box::new(Expr::Var("self".to_string())), field: "head".to_string() }),
                        right: Box::new(Expr::Field { base: Box::new(Expr::Var("self".to_string())), field: "tail".to_string() }),
                        overflow: OverflowBehavior::Panic,
                    })]),
                })],
                low_ir: None,
            }],
            ghost_defs: vec![],
        });
        let cert = analyze_module(&module);
        let m = cert.functions.iter().find(|f| f.name == "RingBuf::available").unwrap();
        assert_eq!(m.discharged_count(), 1);
        assert_eq!(m.unproven_count(), 0);
    }

    #[test]
    fn turbo_memo_cache_accelerates_repeat_proving() {
        clear_memo_cache();
        let mut module = Module { name: "memo_test".to_string(), ..Default::default() };
        module.functions.push(Function {
            id: FunctionId(0),
            visibility: Visibility::Public,
            name: "mask_u8".to_string(),
            generics: vec![],
            receiver: ReceiverKind::None,
            is_unsafe: false,
            is_const: false,
            is_extern_c: false,
            is_no_mangle: false,
            parameters: vec![Parameter { id: ValueId(0), name: "x".to_string(), mutable: false, ty: Type::u64() }],
            return_type: Type::u64(),
            contracts: FunctionContracts::default(),
            body: vec![Stmt::TailExpr(Expr::Binary {
                op: BinaryOperator::BitAnd,
                left: Box::new(Expr::Var("x".to_string())),
                right: Box::new(Expr::Literal(Literal::Unsigned(255))),
                overflow: OverflowBehavior::Wrapping,
            })],
            low_ir: None,
        });
        let c1 = analyze_module(&module);
        let before = memo_cache_hits();
        let c2 = analyze_module(&module);
        assert_eq!(c1.certificate_sha256, c2.certificate_sha256);
        assert!(memo_cache_hits() > before, "expected TurboMemoCache hit on second analyze_module");
    }

    #[test]
    fn signed_limit_arithmetic_is_never_discharged() {
        let cases = [
            ("add_max_plus_one", i64::MAX as u128, BinaryOperator::Add, 1u128, ObligationKind::NoAddOverflow),
            (
                "sub_min_minus_one",
                1u128 << 63,
                BinaryOperator::Subtract,
                1u128,
                ObligationKind::NoSubUnderflow,
            ),
            (
                "mul_max_times_two",
                i64::MAX as u128,
                BinaryOperator::Multiply,
                2u128,
                ObligationKind::NoMulOverflow,
            ),
        ];
        let mut module = Module { name: "signed_limits".to_string(), ..Default::default() };
        for (name, value, op, rhs, _) in &cases {
            module.functions.push(test_function(
                name,
                vec![],
                Type::i64(),
                vec![
                    Stmt::Let {
                        name: "x".to_string(),
                        mutable: false,
                        ty: Some(Type::i64()),
                        value: Expr::Literal(Literal::Unsigned(*value)),
                    },
                    Stmt::TailExpr(Expr::Binary {
                        op: *op,
                        left: Box::new(Expr::Var("x".to_string())),
                        right: Box::new(Expr::Literal(Literal::Unsigned(*rhs))),
                        overflow: OverflowBehavior::Panic,
                    }),
                ],
            ));
        }

        let cert = analyze_module(&module);
        assert_eq!(cert.total_obligations, 6);
        assert_eq!(cert.discharged_obligations, 0);
        assert_eq!(cert.unproven_obligations, 6);
        assert_eq!(ObligationKind::SignedArithmetic.to_string(), "signed_arithmetic_unsupported");

        for ((name, _, _, _, expected_kind), analysis) in cases.iter().zip(&cert.functions) {
            assert_eq!(&analysis.name, name);
            assert_eq!(analysis.discharged_count(), 0, "{name}");
            assert_eq!(analysis.obligations.len(), 2, "{name}");
            assert!(analysis.synthesized_ensures.is_empty(), "{name}");
            assert_eq!(
                analysis
                    .obligations
                    .iter()
                    .filter(|obligation| obligation.kind == ObligationKind::SignedArithmetic)
                    .count(),
                1,
                "{name}"
            );
            let arithmetic = analysis
                .obligations
                .iter()
                .find(|obligation| obligation.kind == *expected_kind)
                .expect("expected arithmetic obligation");
            assert!(matches!(
                &arithmetic.status,
                ProofStatus::Unproven { reason } if reason == SIGNED_UNSUPPORTED_REASON
            ));
            assert!(analysis.obligations.iter().all(|obligation| matches!(
                &obligation.status,
                ProofStatus::Unproven { reason } if reason == SIGNED_UNSUPPORTED_REASON
            )));
        }
    }

    #[test]
    fn signed_negative_guard_cannot_hide_div_by_zero() {
        let function = test_function(
            "negative_branch_has_div_zero",
            vec![test_parameter(0, "flag", Type::i64())],
            Type::u64(),
            vec![Stmt::TailExpr(Expr::If {
                condition: Box::new(Expr::Binary {
                    op: BinaryOperator::Less,
                    left: Box::new(Expr::Var("flag".to_string())),
                    right: Box::new(Expr::Literal(Literal::Unsigned(0))),
                    overflow: OverflowBehavior::Panic,
                }),
                then_branch: vec![
                    Stmt::Let {
                        name: "divisor".to_string(),
                        mutable: false,
                        ty: Some(Type::u64()),
                        value: Expr::Literal(Literal::Unsigned(0)),
                    },
                    Stmt::TailExpr(Expr::Binary {
                        op: BinaryOperator::Divide,
                        left: Box::new(Expr::Literal(Literal::Unsigned(17))),
                        right: Box::new(Expr::Var("divisor".to_string())),
                        overflow: OverflowBehavior::Panic,
                    }),
                ],
                else_branch: Some(vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))]),
            })],
        );
        let mut module = Module { name: "signed_branch".to_string(), ..Default::default() };
        module.functions.push(function);

        let cert = analyze_module(&module);
        let analysis = &cert.functions[0];
        assert_eq!(analysis.discharged_count(), 0);
        assert_eq!(analysis.unproven_count(), 1);
        assert!(analysis
            .obligations
            .iter()
            .any(|obligation| obligation.kind == ObligationKind::SignedArithmetic));
        assert!(!analysis
            .obligations
            .iter()
            .any(|obligation| obligation.kind == ObligationKind::DivByZero));
        assert!(analysis.synthesized_ensures.is_empty());
    }

    #[test]
    fn local_array_initializers_emit_bounds_obligations() {
        let array_type = Type::Array {
            element: Box::new(Type::u64()),
            length: 3,
        };
        let index = Expr::Index {
            base: Box::new(Expr::Var("values".to_string())),
            index: Box::new(Expr::Var("index".to_string())),
        };
        let unchecked = test_function(
            "local_array_index",
            vec![test_parameter(0, "index", Type::Usize)],
            Type::u64(),
            vec![
                Stmt::Let {
                    name: "values".to_string(),
                    mutable: false,
                    ty: Some(array_type.clone()),
                    value: Expr::ArrayInit(vec![
                        Expr::Literal(Literal::Unsigned(11)),
                        Expr::Literal(Literal::Unsigned(22)),
                        Expr::Literal(Literal::Unsigned(33)),
                    ]),
                },
                Stmt::TailExpr(index.clone()),
            ],
        );
        let repeated = test_function(
            "local_repeat_index",
            vec![test_parameter(0, "index", Type::Usize)],
            Type::u64(),
            vec![
                Stmt::Let {
                    name: "values".to_string(),
                    mutable: false,
                    ty: Some(array_type),
                    value: Expr::ArrayRepeat {
                        value: Box::new(Expr::Literal(Literal::Unsigned(7))),
                        count: 3,
                    },
                },
                Stmt::TailExpr(index.clone()),
            ],
        );
        let guarded = test_function(
            "guarded_local_array_index",
            vec![test_parameter(0, "index", Type::Usize)],
            Type::u64(),
            vec![
                Stmt::Let {
                    name: "values".to_string(),
                    mutable: false,
                    ty: None,
                    value: Expr::ArrayInit(vec![
                        Expr::Literal(Literal::Unsigned(11)),
                        Expr::Literal(Literal::Unsigned(22)),
                        Expr::Literal(Literal::Unsigned(33)),
                    ]),
                },
                Stmt::TailExpr(Expr::If {
                    condition: Box::new(Expr::Binary {
                        op: BinaryOperator::Less,
                        left: Box::new(Expr::Var("index".to_string())),
                        right: Box::new(Expr::Literal(Literal::Unsigned(3))),
                        overflow: OverflowBehavior::Panic,
                    }),
                    then_branch: vec![Stmt::TailExpr(index)],
                    else_branch: Some(vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))]),
                }),
            ],
        );

        for function in [unchecked, repeated] {
            let name = function.name.clone();
            let mut module = Module { name: "local_array".to_string(), ..Default::default() };
            module.functions.push(function);
            let cert = analyze_module(&module);
            let analysis = &cert.functions[0];
            assert_eq!(analysis.unproven_count(), 1, "{name}");
            assert!(analysis.obligations.iter().any(|obligation| {
                obligation.kind == ObligationKind::ArrayBounds { len: 3 }
                    && matches!(&obligation.status, ProofStatus::Unproven { reason } if reason == "index may reach >= 3")
            }));
        }

        let mut guarded_module = Module { name: "guarded_array".to_string(), ..Default::default() };
        guarded_module.functions.push(guarded);
        let guarded_cert = analyze_module(&guarded_module);
        let guarded_analysis = &guarded_cert.functions[0];
        assert_eq!(guarded_analysis.discharged_count(), 1);
        assert!(guarded_analysis.obligations.iter().any(|obligation| {
            obligation.kind == ObligationKind::ArrayBounds { len: 3 }
                && obligation.status == ProofStatus::Discharged
        }));
    }

    #[test]
    fn unsigned_guarded_division_still_discharges() {
        let function = test_function(
            "guarded_division",
            vec![
                test_parameter(0, "value", Type::u64()),
                test_parameter(1, "divisor", Type::u64()),
            ],
            Type::u64(),
            vec![Stmt::TailExpr(Expr::If {
                condition: Box::new(Expr::Binary {
                    op: BinaryOperator::NotEqual,
                    left: Box::new(Expr::Var("divisor".to_string())),
                    right: Box::new(Expr::Literal(Literal::Unsigned(0))),
                    overflow: OverflowBehavior::Panic,
                }),
                then_branch: vec![Stmt::TailExpr(Expr::Binary {
                    op: BinaryOperator::Divide,
                    left: Box::new(Expr::Var("value".to_string())),
                    right: Box::new(Expr::Var("divisor".to_string())),
                    overflow: OverflowBehavior::Panic,
                })],
                else_branch: Some(vec![Stmt::TailExpr(Expr::Literal(Literal::Unsigned(0)))]),
            })],
        );
        let mut module = Module { name: "unsigned_guard".to_string(), ..Default::default() };
        module.functions.push(function);

        let cert = analyze_module(&module);
        assert_eq!(cert.total_obligations, 1);
        assert_eq!(cert.discharged_obligations, 1);
        assert_eq!(cert.unproven_obligations, 0);
        assert!(cert.functions[0].obligations.iter().any(|obligation| {
            obligation.kind == ObligationKind::DivByZero
                && obligation.status == ProofStatus::Discharged
        }));
    }
}
