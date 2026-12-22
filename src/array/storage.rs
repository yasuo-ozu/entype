//! The storage behind an [`Array`](crate::array::Array): the trees that a
//! static number lays out as `[T; N]`, the boxed slice of a labeled number,
//! and how each number picks and builds its storage through
//! `sealed::Backing`.

use crate::algebra::*;
use crate::digits::{D0, D1, D2, D3, D4, D5, D6, D7};
use crate::nat::Static;
#[cfg(feature = "alloc")]
use alloc::boxed::Box;
#[cfg(not(feature = "alloc"))]
use core::convert::Infallible;
use core::hash::Hash;
use core::hash::Hasher;
use core::mem::MaybeUninit;

/// Storage for a fixed count of elements of `T`. Each number picks and builds
/// its own.
///
/// - A static number stores its elements inline, in a tree of [`Halves`] and
///   [`Snoc`]. The tree is laid out as `[T; N]`.
/// - A labeled number stores them in a boxed slice, `Box<[T]>`.
///
/// On the tree, [`get`](Self::get) walks down from the root, and the default
/// [`iter`](Self::iter) calls `get` for each index. [`Array`] does not do
/// this: it indexes and iterates through the slice its elements form. When
/// you use this trait directly, prefer [`iter_mut`](Self::iter_mut),
/// [`zip_mut`](Self::zip_mut) and [`fold_zip`](Self::fold_zip) over repeated
/// calls to `get`. They follow the tree.
///
/// Generic code cannot see that the storage of an array is `Clone` when `T`
/// is. So [`clone_cells`](Self::clone_cells), [`eq_cells`](Self::eq_cells)
/// and [`hash_cells`](Self::hash_cells) do those jobs.
///
/// [`Array`]: crate::array::Array
pub trait Cells<T>: Sized {
    /// Returns how many elements this holds.
    fn len(&self) -> usize;

    /// Borrows the element at `index`, or returns `None` if `index` is out of
    /// range.
    fn get(&self, index: usize) -> Option<&T>;

    /// Mutably borrows the element at `index`, or returns `None` if `index` is
    /// out of range.
    fn get_mut(&mut self, index: usize) -> Option<&mut T>;

    /// Calls `f` on each pair of elements at the same index, in index order.
    ///
    /// # Panics
    ///
    /// If the lengths differ. This can happen only where the type does not fix
    /// the length, as with a boxed slice.
    fn zip_mut(&mut self, other: &Self, f: &mut impl FnMut(&mut T, &T));

    /// Folds over each pair of elements at the same index, in index order.
    ///
    /// # Panics
    ///
    /// If the lengths differ. This can happen only where the type does not fix
    /// the length, as with a boxed slice.
    fn fold_zip<A>(&self, other: &Self, init: A, f: &mut impl FnMut(A, &T, &T) -> A) -> A;

    /// Returns `true` if there are no elements.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The iterator that [`into_items`](Self::into_items) returns.
    type IntoItems: DoubleEndedIterator<Item = T>;

    /// Moves the elements out, in index order.
    fn into_items(self) -> Self::IntoItems;

    /// Moves the elements into a boxed slice, in index order. A boxed slice
    /// returns itself, unchanged.
    #[cfg(feature = "alloc")]
    fn into_boxed(self) -> Box<[T]> {
        self.into_items().collect()
    }

    /// Iterates over the elements by reference, in index order.
    fn iter<'a>(&'a self) -> impl Iterator<Item = &'a T>
    where
        T: 'a,
    {
        (0..self.len()).map(move |index| self.get(index).expect("index below len"))
    }

    /// The iterator that [`iter_mut`](Self::iter_mut) returns.
    type IterMut<'a>: DoubleEndedIterator<Item = &'a mut T>
    where
        Self: 'a,
        T: 'a;

    /// Iterates over the elements by mutable reference, in index order.
    fn iter_mut(&mut self) -> Self::IterMut<'_>;

    /// Returns a copy made by cloning each element.
    fn clone_cells(&self) -> Self
    where
        T: Clone;

    /// Returns `true` if both hold equal elements in the same order.
    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq;

    /// Feeds the elements to `state`. Equal storage gives equal hashes.
    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash;

    /// Overwrites the element at `index`.
    ///
    /// # Panics
    ///
    /// If `index >= len()`.
    fn set(&mut self, index: usize, value: T) {
        *self.get_mut(index).expect("index out of range") = value;
    }

    /// Swaps the elements at two indices.
    ///
    /// # Panics
    ///
    /// If either index is out of range.
    fn swap(&mut self, left: usize, right: usize)
    where
        T: Clone,
    {
        let a = self.get(left).expect("index out of range").clone();
        let b = self.get(right).expect("index out of range").clone();
        self.set(left, b);
        self.set(right, a);
    }
}

/// [`Cells`] whose type fixes the length. You build them without giving a
/// length.
///
/// # Layout
///
/// For a [`Static`](trait@crate::nat::Static) `N`, the storage that `N` picks
/// for `T`, a tree of [`Halves`], [`Snoc`] and [`Empty`], has the same size,
/// alignment and element order as `[T; N]`. Your `unsafe` code may rely on
/// this. It is a guarantee within Rust only. Do not rely on it across a C FFI
/// boundary.
pub trait StaticCells<T>: Cells<T> {
    /// The length, known at compile time.
    const LEN: usize;

    /// Fills every slot by calling `f` with the indices from `offset` upward.
    /// It calls `f` in index order, so `f` may take items from an iterator.
    fn from_fn_offset(offset: usize, f: &mut impl FnMut(usize) -> T) -> Self;
}

/// Storage for zero elements.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Empty<T>([T; 0]);

/// Storage for `2n` elements: a low half of `n`, then a high half of `n`.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Halves<S> {
    low: S,
    high: S,
}

/// Storage for the elements of `R`, then one more `T` at the end.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Snoc<R, T> {
    rest: R,
    last: T,
}

// `Halves` and `Snoc` read the length of their parts at run time rather than
// from `StaticCells::LEN`: a number's `Backing` impl only knows that its parts
// are `Cells`. For static parts the lengths are constants, which inlining
// folds.

impl<T, R: Cells<T>> Cells<T> for Snoc<R, T> {
    type IntoItems = core::iter::Chain<R::IntoItems, core::iter::Once<T>>;

    fn into_items(self) -> Self::IntoItems {
        self.rest.into_items().chain(core::iter::once(self.last))
    }

    fn len(&self) -> usize {
        self.rest.len() + 1
    }

    fn get(&self, index: usize) -> Option<&T> {
        let split = self.rest.len();
        if index < split {
            self.rest.get(index)
        } else if index == split {
            Some(&self.last)
        } else {
            None
        }
    }

    fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        let split = self.rest.len();
        if index < split {
            self.rest.get_mut(index)
        } else if index == split {
            Some(&mut self.last)
        } else {
            None
        }
    }

    type IterMut<'a>
        = core::iter::Chain<R::IterMut<'a>, core::iter::Once<&'a mut T>>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        self.rest.iter_mut().chain(core::iter::once(&mut self.last))
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Snoc {
            rest: self.rest.clone_cells(),
            last: self.last.clone(),
        }
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self.rest.eq_cells(&other.rest) && self.last == other.last
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.rest.hash_cells(state);
        self.last.hash(state);
    }

    fn zip_mut(&mut self, other: &Self, f: &mut impl FnMut(&mut T, &T)) {
        self.rest.zip_mut(&other.rest, f);
        f(&mut self.last, &other.last);
    }

    fn fold_zip<A>(&self, other: &Self, init: A, f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        let acc = self.rest.fold_zip(&other.rest, init, f);
        f(acc, &self.last, &other.last)
    }
}

impl<T, R: StaticCells<T>> StaticCells<T> for Snoc<R, T> {
    const LEN: usize = R::LEN + 1;

    fn from_fn_offset(offset: usize, f: &mut impl FnMut(usize) -> T) -> Self {
        let rest = R::from_fn_offset(offset, f);
        let last = f(offset + R::LEN);
        Snoc { rest, last }
    }
}

impl<T> Cells<T> for Empty<T> {
    type IntoItems = core::array::IntoIter<T, 0>;

    fn into_items(self) -> Self::IntoItems {
        self.0.into_iter()
    }

    fn len(&self) -> usize {
        0
    }

    fn get(&self, _index: usize) -> Option<&T> {
        None
    }

    fn get_mut(&mut self, _index: usize) -> Option<&mut T> {
        None
    }

    type IterMut<'a>
        = core::iter::Empty<&'a mut T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        core::iter::empty()
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Empty([])
    }

    fn eq_cells(&self, _other: &Self) -> bool
    where
        T: PartialEq,
    {
        true
    }

    fn hash_cells<H: Hasher>(&self, _state: &mut H)
    where
        T: Hash,
    {
    }

    fn zip_mut(&mut self, _other: &Self, _f: &mut impl FnMut(&mut T, &T)) {}

    fn fold_zip<A>(&self, _other: &Self, init: A, _f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        init
    }
}

/// Without `alloc`, the storage of an array of a labeled length. It cannot be
/// built, so no value of it exists: building such an array fails when the
/// code is built.
#[cfg(not(feature = "alloc"))]
pub struct Unallocated<T> {
    never: Infallible,
    marker: core::marker::PhantomData<T>,
}

#[cfg(not(feature = "alloc"))]
impl<T> Unallocated<T> {
    /// Any value at all: there is no `Unallocated` to call this on.
    pub(crate) fn absurd<U>(&self) -> U {
        match self.never {}
    }
}

#[cfg(not(feature = "alloc"))]
impl<T> Cells<T> for Unallocated<T> {
    type IntoItems = core::iter::Empty<T>;

    fn into_items(self) -> Self::IntoItems {
        match self.never {}
    }

    fn len(&self) -> usize {
        match self.never {}
    }

    fn get(&self, _index: usize) -> Option<&T> {
        match self.never {}
    }

    fn get_mut(&mut self, _index: usize) -> Option<&mut T> {
        match self.never {}
    }

    type IterMut<'a>
        = core::iter::Empty<&'a mut T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        match self.never {}
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        match self.never {}
    }

    fn eq_cells(&self, _other: &Self) -> bool
    where
        T: PartialEq,
    {
        match self.never {}
    }

    fn hash_cells<H: Hasher>(&self, _state: &mut H)
    where
        T: Hash,
    {
        match self.never {}
    }

    fn zip_mut(&mut self, _other: &Self, _f: &mut impl FnMut(&mut T, &T)) {
        match self.never {}
    }

    fn fold_zip<A>(&self, _other: &Self, _init: A, _f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        match self.never {}
    }
}

impl<T> StaticCells<T> for Empty<T> {
    const LEN: usize = 0;

    fn from_fn_offset(_offset: usize, _f: &mut impl FnMut(usize) -> T) -> Self {
        Empty([])
    }
}

impl<T, S: Cells<T>> Cells<T> for Halves<S> {
    type IntoItems = core::iter::Chain<S::IntoItems, S::IntoItems>;

    fn into_items(self) -> Self::IntoItems {
        self.low.into_items().chain(self.high.into_items())
    }

    fn len(&self) -> usize {
        2 * self.low.len()
    }

    fn get(&self, index: usize) -> Option<&T> {
        let split = self.low.len();
        if index < split {
            self.low.get(index)
        } else {
            self.high.get(index - split)
        }
    }

    fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        let split = self.low.len();
        if index < split {
            self.low.get_mut(index)
        } else {
            self.high.get_mut(index - split)
        }
    }

    type IterMut<'a>
        = core::iter::Chain<S::IterMut<'a>, S::IterMut<'a>>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        self.low.iter_mut().chain(self.high.iter_mut())
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        Halves {
            low: self.low.clone_cells(),
            high: self.high.clone_cells(),
        }
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self.low.eq_cells(&other.low) && self.high.eq_cells(&other.high)
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.low.hash_cells(state);
        self.high.hash_cells(state);
    }

    fn zip_mut(&mut self, other: &Self, f: &mut impl FnMut(&mut T, &T)) {
        self.low.zip_mut(&other.low, f);
        self.high.zip_mut(&other.high, f);
    }

    fn fold_zip<A>(&self, other: &Self, init: A, f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        let acc = self.low.fold_zip(&other.low, init, f);
        self.high.fold_zip(&other.high, acc, f)
    }
}

impl<T, S: StaticCells<T>> StaticCells<T> for Halves<S> {
    const LEN: usize = 2 * S::LEN;

    fn from_fn_offset(offset: usize, f: &mut impl FnMut(usize) -> T) -> Self {
        let low = S::from_fn_offset(offset, f);
        let high = S::from_fn_offset(offset + S::LEN, f);
        Halves { low, high }
    }
}

/// A boxed slice is the storage for a labeled length. It is one allocation of
/// exactly that length, with no spare capacity.
#[cfg(feature = "alloc")]
impl<T> Cells<T> for Box<[T]> {
    type IntoItems = alloc::vec::IntoIter<T>;

    fn into_items(self) -> Self::IntoItems {
        self.into_vec().into_iter()
    }

    fn into_boxed(self) -> Box<[T]> {
        self
    }

    fn len(&self) -> usize {
        <[T]>::len(self)
    }

    fn get(&self, index: usize) -> Option<&T> {
        <[T]>::get(self, index)
    }

    fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        <[T]>::get_mut(self, index)
    }

    type IterMut<'a>
        = core::slice::IterMut<'a, T>
    where
        Self: 'a,
        T: 'a;

    fn iter_mut(&mut self) -> Self::IterMut<'_> {
        <[T]>::iter_mut(self)
    }

    fn clone_cells(&self) -> Self
    where
        T: Clone,
    {
        self.clone()
    }

    fn eq_cells(&self, other: &Self) -> bool
    where
        T: PartialEq,
    {
        self == other
    }

    fn hash_cells<H: Hasher>(&self, state: &mut H)
    where
        T: Hash,
    {
        self.hash(state);
    }

    fn zip_mut(&mut self, other: &Self, f: &mut impl FnMut(&mut T, &T)) {
        assert_same_len(self, other);
        for (a, b) in <[T]>::iter_mut(self).zip(other.iter()) {
            f(a, b);
        }
    }

    fn fold_zip<A>(&self, other: &Self, init: A, f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        assert_same_len(self, other);
        let mut acc = init;
        for (a, b) in <[T]>::iter(self).zip(other.iter()) {
            acc = f(acc, a, b);
        }
        acc
    }
}

/// Panics unless two boxed slices, combined element by element, have one
/// length. Their type does not fix it.
#[cfg(feature = "alloc")]
fn assert_same_len<T>(a: &[T], b: &[T]) {
    assert_eq!(
        a.len(),
        b.len(),
        "dynamic lengths must match to be combined"
    );
}

// ---------------------------------------------------------------------------
// How a number stores an array's elements
// ---------------------------------------------------------------------------

/// Static storage read out as the Rust array it is laid out as.
///
/// # Safety
///
/// `S` is laid out as `[T; N]`: see [`StaticCells`].
#[cfg(feature = "alloc")]
#[allow(unsafe_code)]
#[inline(always)]
unsafe fn into_rust_array<S, T, const N: usize>(storage: S) -> [T; N] {
    let storage = core::mem::ManuallyDrop::new(storage);
    // SAFETY: the caller's promise. The storage is read once, and not dropped.
    unsafe { core::ptr::read((&*storage as *const S).cast::<[T; N]>()) }
}

impl crate::sealed::Backing for Z {
    type Repr<T> = Empty<T>;
    type Elements<T> = Empty<T>;

    #[cfg(feature = "alloc")]
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn repr_into_std<T, const N: usize>(storage: Empty<T>) -> Result<[T; N], Box<[T]>> {
        // SAFETY: `N` is zero, the caller's promise, and `Empty` is laid out
        // as `[T; 0]`.
        Ok(unsafe { into_rust_array(storage) })
    }

    fn repr_from_fn<T>(self, _: impl FnMut(usize) -> T) -> Empty<T> {
        Empty([])
    }

    #[allow(unsafe_code)]
    unsafe fn repr_dim<T>(_: &Empty<T>) -> Self {
        Z
    }

    #[inline(always)]
    fn repr_as_elements<T>(storage: &Empty<T>) -> &Empty<T> {
        storage
    }

    #[inline(always)]
    fn repr_as_elements_mut<T>(storage: &mut Empty<T>) -> &mut Empty<T> {
        storage
    }

    #[inline(always)]
    fn elements_ptr<T>(first: *const T, _: Self) -> *const Empty<T> {
        first.cast()
    }

    #[inline(always)]
    fn elements_ptr_mut<T>(first: *mut T, _: Self) -> *mut Empty<T> {
        first.cast()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn elements_dim<T>(_: &Empty<T>) -> Self {
        Z
    }

    #[inline(always)]
    fn elements_as_slice<T>(_: &Empty<T>) -> &[T] {
        &[]
    }

    #[inline(always)]
    fn elements_as_mut_slice<T>(_: &mut Empty<T>) -> &mut [T] {
        &mut []
    }
}

/// Builds the storage for `n`, calling `f` with indices from `offset`.
fn repr_from_offset<N: crate::sealed::Backing, T>(
    n: N,
    offset: usize,
    f: &mut impl FnMut(usize) -> T,
) -> N::Repr<T> {
    n.repr_from_fn(|index| f(offset + index))
}

/// The first `len` elements written from `first`. Dropping it drops them, so a
/// panic part way through a write leaks nothing.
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

/// Writes `f(0)`, `f(1)`, … `f(len - 1)` to `first` and the slots after it.
///
/// # Safety
///
/// `first` must be valid for writes of `len` contiguous, aligned `T`s.
#[allow(unsafe_code)]
unsafe fn write_from_fn<T>(first: *mut T, len: usize, mut f: impl FnMut(usize) -> T) {
    let mut written = Written { first, len: 0 };
    for index in 0..len {
        let value = f(index);
        // SAFETY: `index < len`, so this slot is in what the caller gave.
        unsafe { first.add(index).write(value) };
        written.len += 1;
    }
    core::mem::forget(written);
}

// `Snoc<…Snoc<S, T>…, T>`, with one `Snoc` for each index listed after `;`.
macro_rules! snocs {
    ($inner:ty;) => { $inner };
    ($inner:ty; $first:literal $($rest:literal)*) => { snocs!(Snoc<$inner, T>; $($rest)*) };
}

// The length of the storage for `Dk<N>`, `8 * N::USIZE + k`, where `k` is the
// number of `extra` indices: an inline `const`, worked out when the code is
// built, so that a static number too large for a `usize` is a compile error
// here, as it is in `Static::USIZE`, and never a length that wraps.
macro_rules! digit_len {
    ($n:ident; $($extra:literal)*) => {
        const { 8 * $n::USIZE $(+ { let _ = $extra; 1 })* }
    };
}

// `Halves` three deep gives `8 * N::USIZE` slots, and `k` `Snoc`s add `k` more,
// so the storage for `Dk<N>` holds exactly `8 * N::USIZE + k` elements. Each
// digit lists the indices of its `k` extra slots, past the `8 * N::USIZE`.
macro_rules! digit_lengths {
    ($($digit:ident: [$($extra:literal)*]),* $(,)?) => {$(
        // No `$digit<N>: Static` bound: it would now imply this impl's own
        // trait, and rustc would then not see `Self::Repr` through the impl.
        impl<N: Static> crate::sealed::Backing for $digit<N> {
            type Repr<T> = snocs!(Halves<Halves<Halves<N::Repr<T>>>>; $($extra)*);
            type Elements<T> = Self::Repr<T>;

            #[cfg(feature = "alloc")]
            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn repr_into_std<T, const LEN: usize>(
                storage: Self::Repr<T>,
            ) -> Result<[T; LEN], Box<[T]>> {
                // SAFETY: `LEN` is this number, the caller's promise, and the
                // storage is laid out as `[T; LEN]`.
                Ok(unsafe { into_rust_array(storage) })
            }

            #[inline(always)]
            fn repr_as_elements<T>(storage: &Self::Repr<T>) -> &crate::sealed::Elements<Self, T> {
                storage
            }

            #[inline(always)]
            fn repr_as_elements_mut<T>(storage: &mut Self::Repr<T>) -> &mut crate::sealed::Elements<Self, T> {
                storage
            }

            #[inline(always)]
            fn elements_ptr<T>(first: *const T, _: Self) -> *const crate::sealed::Elements<Self, T> {
                first.cast()
            }

            #[inline(always)]
            fn elements_ptr_mut<T>(first: *mut T, _: Self) -> *mut crate::sealed::Elements<Self, T> {
                first.cast()
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn elements_dim<T>(_: &crate::sealed::Elements<Self, T>) -> Self {
                Self::default()
            }

            fn repr_from_fn<T>(self, mut f: impl FnMut(usize) -> T) -> Self::Repr<T> {
                // Fails to build if the length does not fit in a `usize`.
                let _: usize = digit_len!(N; $($extra)*);
                let width = N::USIZE;
                // Called in order 0 to 7: struct fields are built in the order
                // written.
                let mut part = |k: usize| repr_from_offset(N::default(), k * width, &mut f);
                let storage = Halves {
                    low: Halves {
                        low: Halves { low: part(0), high: part(1) },
                        high: Halves { low: part(2), high: part(3) },
                    },
                    high: Halves {
                        low: Halves { low: part(4), high: part(5) },
                        high: Halves { low: part(6), high: part(7) },
                    },
                };
                $(let storage = Snoc { rest: storage, last: f(8 * width + $extra) };)*
                storage
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            unsafe fn repr_dim<T>(_: &Self::Repr<T>) -> Self {
                Self::default()
            }

            #[allow(unsafe_code)]
            fn repr_write_from_fn<T>(
                self,
                dst: &mut MaybeUninit<Self::Repr<T>>,
                f: impl FnMut(usize) -> T,
            ) -> &mut Self::Repr<T> {
                // SAFETY: as for `elements_as_slice`, this storage has the layout
                // of `[T; LEN]`, `LEN` being `8 * N::USIZE + k`, so its `LEN`
                // slots are in `dst`, and writing every one of them initializes
                // it.
                unsafe {
                    write_from_fn(dst.as_mut_ptr().cast::<T>(), digit_len!(N; $($extra)*), f);
                    dst.assume_init_mut()
                }
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            fn elements_as_slice<T>(storage: &crate::sealed::Elements<Self, T>) -> &[T] {
                // SAFETY: `Static` is sealed, so `N` is `Z` or a digit, and no
                // other crate can implement `Backing` for them: this storage is
                // built only from `Empty`, `Halves` and `Snoc`. Those are
                // `#[repr(C)]` with fields that are `T`s or such trees, so it
                // has the layout of `[T; LEN]`, `LEN` being `8 * N::USIZE + k`
                // (see `StaticCells`), every element initialized, in index
                // order. `LEN` is worked out when the code is built (see
                // `digit_len!`), so it is the length the storage has, never one
                // that wrapped.
                unsafe {
                    core::slice::from_raw_parts(
                        (storage as *const Self::Repr<T>).cast::<T>(),
                        digit_len!(N; $($extra)*),
                    )
                }
            }

            #[allow(unsafe_code)]
            #[inline(always)]
            fn elements_as_mut_slice<T>(storage: &mut crate::sealed::Elements<Self, T>) -> &mut [T] {
                // SAFETY: as for `elements_as_slice`, through a unique borrow.
                unsafe {
                    core::slice::from_raw_parts_mut(
                        (storage as *mut Self::Repr<T>).cast::<T>(),
                        digit_len!(N; $($extra)*),
                    )
                }
            }
        }
    )*};
}

digit_lengths! {
    D0: [],
    D1: [0],
    D2: [0 1],
    D3: [0 1 2],
    D4: [0 1 2 3],
    D5: [0 1 2 3 4],
    D6: [0 1 2 3 4 5],
    D7: [0 1 2 3 4 5 6],
}

/// The storage that the number `D` picks for elements of `T`.
pub(crate) type Repr<D, T> = <D as crate::sealed::Backing>::Repr<T>;

#[cfg(all(test, feature = "alloc"))]
mod layout {
    //! Tests for the `[T; N]` layout guarantee on [`StaticCells`].

    use super::*;
    use crate::algebra::{U0, U1, U7, U8, U9, U16, U63, U64};
    use core::mem::{align_of, offset_of, size_of};

    /// An element with padding inside, to catch layout bugs.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    struct Padded(u8, u64);

    macro_rules! same_layout_as_array {
        ($n:ty, $len:expr, $($t:ty),+ $(,)?) => {$(
            assert_eq!(
                size_of::<Repr<$n, $t>>(),
                size_of::<[$t; $len]>(),
                "size of {} x {}", $len, stringify!($t),
            );
            assert_eq!(
                align_of::<Repr<$n, $t>>(),
                align_of::<[$t; $len]>(),
                "align of {} x {}", $len, stringify!($t),
            );
        )+};
    }

    #[test]
    fn static_storage_matches_a_rust_array() {
        // Across the octal boundaries, where the `Halves^3`/`Snoc^k` shape
        // changes, and across element types of differing size and alignment.
        same_layout_as_array!(U0, 0, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U1, 1, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U7, 7, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U8, 8, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U9, 9, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U16, 16, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U63, 63, u8, u16, u32, u64, Padded);
        same_layout_as_array!(U64, 64, u8, u16, u32, u64, Padded);
    }

    #[test]
    fn the_fields_sit_where_the_induction_says() {
        // Size and alignment agreeing is necessary but not sufficient — the
        // elements also have to be in index order. These pin that, and can
        // only be written here because the fields are private.
        type H = Halves<Snoc<Empty<u32>, u32>>;
        assert_eq!(offset_of!(H, low), 0);
        assert_eq!(offset_of!(H, high), size_of::<Snoc<Empty<u32>, u32>>());

        type S = Snoc<Halves<Snoc<Empty<u16>, u16>>, u16>;
        assert_eq!(offset_of!(S, rest), 0);
        assert_eq!(
            offset_of!(S, last),
            size_of::<Halves<Snoc<Empty<u16>, u16>>>()
        );

        // And with an element whose alignment is larger than its first field.
        type P = Snoc<Snoc<Empty<Padded>, Padded>, Padded>;
        assert_eq!(
            offset_of!(P, last),
            size_of::<Snoc<Empty<Padded>, Padded>>()
        );
    }

    #[test]
    fn storage_length_matches_the_number() {
        use crate::algebra::{Prod, Sum, U2, U3, U4, U5, U15, U17, U31, U33};
        assert_eq!(<Repr<U0, bool> as StaticCells<bool>>::LEN, 0);
        assert_eq!(<Repr<U1, bool> as StaticCells<bool>>::LEN, 1);
        assert_eq!(<Repr<U2, bool> as StaticCells<bool>>::LEN, 2);
        assert_eq!(<Repr<U3, bool> as StaticCells<bool>>::LEN, 3);
        assert_eq!(<Repr<U4, bool> as StaticCells<bool>>::LEN, 4);
        assert_eq!(<Repr<U5, bool> as StaticCells<bool>>::LEN, 5);
        assert_eq!(<Repr<U7, bool> as StaticCells<bool>>::LEN, 7);
        assert_eq!(<Repr<U8, bool> as StaticCells<bool>>::LEN, 8);
        assert_eq!(<Repr<U9, bool> as StaticCells<bool>>::LEN, 9);
        assert_eq!(<Repr<U15, bool> as StaticCells<bool>>::LEN, 15);
        assert_eq!(<Repr<U16, bool> as StaticCells<bool>>::LEN, 16);
        assert_eq!(<Repr<U17, bool> as StaticCells<bool>>::LEN, 17);
        assert_eq!(<Repr<U31, bool> as StaticCells<bool>>::LEN, 31);
        assert_eq!(<Repr<U33, bool> as StaticCells<bool>>::LEN, 33);
        assert_eq!(<Repr<U64, bool> as StaticCells<bool>>::LEN, 64);
        // And through the arithmetic, which is where a wrong `Repr` would
        // silently truncate a tensor product.
        assert_eq!(<Repr<Sum<U9, U7>, bool> as StaticCells<bool>>::LEN, 16);
        assert_eq!(<Repr<Prod<U5, U5>, bool> as StaticCells<bool>>::LEN, 25);
    }
}

#[cfg(all(test, feature = "serde"))]
mod serde_round_trip {
    //! The storage serializes, and deserializes back to the same.

    use super::*;
    use crate::algebra::{U1, U2, U5, Z};
    use core::fmt::Debug;

    fn round_trip<T: PartialEq + Debug + serde::Serialize + for<'de> serde::Deserialize<'de>>(
        value: &T,
    ) {
        let json = serde_json::to_string(value).expect("serializes");
        let back: T = serde_json::from_str(&json).expect("deserializes");
        assert_eq!(value, &back, "round trip through {json:?}");
    }

    #[test]
    fn static_storage_round_trips() {
        // Built through `StaticCells`: the trait that numbers build their
        // storage with is the crate's own.
        let zero: Repr<Z, i32> = StaticCells::from_fn_offset(0, &mut |i| i as i32);
        round_trip(&zero);

        let one: Repr<U1, i32> = StaticCells::from_fn_offset(0, &mut |i| i as i32);
        round_trip(&one);

        let two: Repr<U2, i32> = StaticCells::from_fn_offset(0, &mut |i| (i as i32) * 10);
        round_trip(&two);

        let five: Repr<U5, i32> = StaticCells::from_fn_offset(0, &mut |i| (i as i32) * 10);
        round_trip(&five);
    }
}
