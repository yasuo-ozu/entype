//! The cells of a [`RowMajor`](crate::RowMajor): building them in place, and
//! moving them to another length type.
//!
//! `entype` documents that an `Array<D, T>` has the memory representation of
//! `[T; N]` for a static `D`, and that of `Box<[T]>` for a labeled one, and
//! that unsafe code may rely on it. The code here does.

use core::mem::ManuallyDrop;
use entype::algebra::Z;
use entype::array::Array;
use entype::iter::{FixedIterator, range};
use entype::nat::Nat;

/// Builds an array of `dim` elements in `dst`, calling `f` with each index in
/// order. For a static length, each element goes straight to its place, so
/// the array is never on the stack. If `f` panics, the elements already
/// written are dropped, and `dst` stays uninitialized.
///
/// # Safety
///
/// `dst` is valid for writes of an `Array<D, T>`, and aligned for it.
#[allow(unsafe_code)]
pub(crate) unsafe fn write_in_place<D: Nat, T>(
    dst: *mut Array<D, T>,
    dim: D,
    mut f: impl FnMut(usize) -> T,
) {
    if D::STATIC.is_none() {
        // SAFETY: the caller's promise.
        unsafe { write_labeled(dst, dim, f) };
        return;
    }
    // A static length: the array is laid out as `[T; D]`, so its `D` slots
    // are in a row from `dst`.
    let first = dst.cast::<T>();
    let mut written = Written { first, len: 0 };
    for k in 0..dim.value() {
        let value = f(k);
        // SAFETY: `k` is below `D`, so this slot is in the array.
        unsafe { first.add(k).write(value) };
        written.len += 1;
    }
    core::mem::forget(written);
}

/// `write_in_place` for a labeled length: the elements go to the heap anyway,
/// so the array is collected and moved in. A function of its own, so that in
/// a debug build, a large static array does not get a stack slot for this
/// branch, which never runs for it.
///
/// # Safety
///
/// As for `write_in_place`.
#[allow(unsafe_code)]
unsafe fn write_labeled<D: Nat, T>(dst: *mut Array<D, T>, dim: D, f: impl FnMut(usize) -> T) {
    // SAFETY: the caller's promise.
    unsafe { dst.write(range(Z, dim).map(f).collect()) };
}

/// The slots `write_in_place` wrote so far, dropped if `f` panics.
struct Written<T> {
    first: *mut T,
    len: usize,
}

impl<T> Drop for Written<T> {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: the first `len` slots were written, and nothing else owns
        // them yet.
        unsafe {
            core::ptr::drop_in_place(core::ptr::slice_from_raw_parts_mut(self.first, self.len));
        }
    }
}

/// Moves `cells`, as they are, into an array of the length type `E`.
///
/// # Safety
///
/// `D` and `E` are both static or both labeled, and every number of type `E`
/// holds `cells.len()`.
#[allow(unsafe_code)]
#[inline(always)]
pub(crate) unsafe fn relength<D: Nat, E: Nat, T>(cells: Array<D, T>) -> Array<E, T> {
    debug_assert_eq!(D::STATIC.is_some(), E::STATIC.is_some());
    let cells = ManuallyDrop::new(cells);
    // SAFETY: both arrays are laid out as `[T; N]` with the same `N`, or both
    // as a `Box<[T]>`, whose length is then the value of `E`, as an `Array`
    // of length type `E` needs. `cells` is not dropped, so each element moves
    // once.
    unsafe { core::ptr::read((&*cells as *const Array<D, T>).cast::<Array<E, T>>()) }
}
