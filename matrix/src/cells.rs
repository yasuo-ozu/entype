//! The cells of a [`RowMajor`](crate::RowMajor): building them in place,
//! moving them to another length type, borrowing a row as a `View`, and
//! transposing them in place.
//!
//! `entype` documents that an `Array<D, T>` has the memory representation of
//! `[T; N]` for a static `D`, and that of `Box<[T]>` for a labeled one, that a
//! `&View<D, T>` is as a `&[T; N]` or a `&[T]`, and that unsafe code may rely
//! on it. The code here does.

use core::mem::ManuallyDrop;
use entype::algebra::Z;
use entype::array::{Array, View};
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

/// The `dim` elements from `first`, as a `View`.
///
/// # Safety
///
/// For `'r`, `first` points to `dim` elements of `T` in a row, which nothing
/// changes, as for [`core::slice::from_raw_parts`].
#[allow(unsafe_code)]
#[inline(always)]
pub(crate) unsafe fn view<'r, D: Nat, T>(first: *const T, dim: D) -> &'r View<D, T> {
    if D::STATIC.is_some() {
        // SAFETY: for a static length, a `&View` is as a `&[T; D]`: the
        // pointer to the first element.
        unsafe { core::mem::transmute_copy::<*const T, &View<D, T>>(&first) }
    } else {
        let elements = core::ptr::slice_from_raw_parts(first, dim.value());
        // SAFETY: for a labeled length, a `&View` is as a `&[T]`: the pointer
        // and the length, the value of `D`.
        unsafe { core::mem::transmute_copy::<*const [T], &View<D, T>>(&elements) }
    }
}

/// The `dim` elements from `first`, as a mutable `View`.
///
/// # Safety
///
/// For `'r`, `first` points to `dim` elements of `T` in a row, which nothing
/// else reads or writes, as for [`core::slice::from_raw_parts_mut`].
#[allow(unsafe_code)]
#[inline(always)]
pub(crate) unsafe fn view_mut<'r, D: Nat, T>(first: *mut T, dim: D) -> &'r mut View<D, T> {
    if D::STATIC.is_some() {
        // SAFETY: as for `view`.
        unsafe { core::mem::transmute_copy::<*mut T, &mut View<D, T>>(&first) }
    } else {
        let elements = core::ptr::slice_from_raw_parts_mut(first, dim.value());
        // SAFETY: as for `view`.
        unsafe { core::mem::transmute_copy::<*mut [T], &mut View<D, T>>(&elements) }
    }
}

/// Transposes `rows × cols` cells, stored row by row, in place: after it they
/// are the `cols × rows` cells of the transpose, row by row.
///
/// It only swaps cells, so the slice holds each element once at every step,
/// and nothing here can panic: there is no double drop and no leak.
#[allow(unsafe_code)]
pub(crate) fn transpose<T>(cells: &mut [T], rows: usize, cols: usize) {
    let len = cells.len();
    debug_assert_eq!(Some(len), rows.checked_mul(cols));
    let p = cells.as_mut_ptr();
    if rows == cols {
        for i in 0..rows {
            for j in i + 1..cols {
                // SAFETY: `i` and `j` are below `rows`, which is `cols`, so
                // both positions are below `rows * cols`, the length.
                unsafe { core::ptr::swap(p.add(i * cols + j), p.add(j * cols + i)) };
            }
        }
        return;
    }
    // The cell at `k = i * cols + j` goes to `j * rows + i`. Each cycle of
    // that permutation is rotated once, from its smallest position.
    let to = |k: usize| {
        // SAFETY: only called for a position below the length, so there is a
        // cell, and `cols` is not zero.
        unsafe { core::hint::assert_unchecked(cols != 0) };
        (k % cols) * rows + k / cols
    };
    for start in 0..len {
        let mut k = to(start);
        while k > start {
            k = to(k);
        }
        if k < start {
            // The cycle has a smaller position, so it is done.
            continue;
        }
        // Swapping each cell of the cycle with the one at `start` moves the
        // cell held there to its place, and brings the next one in.
        let mut k = to(start);
        while k != start {
            // SAFETY: `to` maps a position below the length to one below
            // `(cols - 1) * rows + rows`, which is the length.
            unsafe { core::ptr::swap(p.add(start), p.add(k)) };
            k = to(k);
        }
    }
}
