//! Arrays whose length is a number in their type, and the storage behind them.
//!
//! The length of an `Array<N, T>` can be any number: any type that implements
//! [`Nat`](trait@crate::nat::Nat). A struct that keeps an `Array<N, T>` needs
//! only the bound `N: Nat`. Each number picks the storage, through a hidden
//! trait that every number implements.
//!
//! # Examples
//!
//! An array of static length is stored inline. Each change to its length shows
//! in its type:
//!
//! ```
//! # #[cfg(feature = "alloc")] {
//! use entype::algebra::{U1, U2, U3, U4, Z};
//! use entype::array::Array;
//! use entype::iter::{FixedIterator, range};
//!
//! let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32 * 10).collect(); // [0, 10, 20]
//! let b: Array<U4, i32> = a.push(30);
//! let (rest, last) = b.pop(); // `rest` has length U3 again
//! assert_eq!(last, 30);
//! let (front, back) = rest.split_at(U1::default()); // lengths U1 and U2
//! assert_eq!(back.get(1), Some(&20));
//! assert_eq!(front.append(back), a);
//! # }
//! ```
//!
//! An array whose length is a labeled number is stored in a `Box<[T]>`. Like
//! every array, it derefs to a slice:
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::Z;
//! use entype::array::Array;
//! use entype::entype;
//! use entype::iter::{FixedIterator, IntoFixedIterator, range};
//!
//! #[entype]
//! fn last_pair(len: usize) -> (usize, usize) {
//!     let n = entype!(len);
//!     let squares: Array<_, _> = range(Z, n).map(|i| i * i).collect();
//!     let doubled: Array<_, _> = squares.clone().into_fixed_iter().map(|x| x * 2).collect();
//!     let pairs: Array<_, _> = squares.into_fixed_iter().zip_exact(doubled.into_fixed_iter()).collect();
//!     assert_eq!(pairs[1..3].len(), 2);
//!     pairs[len - 1]
//! }
//! assert_eq!(last_pair(4), (9, 18));
//! # }
//! ```

#[cfg(feature = "alloc")]
use crate::algebra::form::Form;
use crate::algebra::*;
#[cfg(feature = "alloc")]
use crate::digits::{D0, D1, D2, D3, D4, D5, D6, D7};
#[cfg(feature = "alloc")]
use crate::iter::{Fixed, IntoFixedIterator};
#[cfg(feature = "alloc")]
use crate::nat::Nat;
#[cfg(feature = "alloc")]
use crate::nat::Static;
#[cfg(feature = "alloc")]
use crate::poly::Poly;
#[cfg(feature = "alloc")]
use crate::proof::{InRange, Side, Within};
#[cfg(feature = "alloc")]
use alloc::boxed::Box;
use core::convert::Infallible;
#[cfg(feature = "alloc")]
use core::fmt;
use core::fmt::Debug;
use core::hash::Hash;
use core::hash::Hasher;
#[cfg(feature = "alloc")]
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
/// Generic code cannot see that `Repr<D, T>` is `Clone` when `T` is. So
/// [`clone_cells`](Self::clone_cells), [`eq_cells`](Self::eq_cells) and
/// [`hash_cells`](Self::hash_cells) do those jobs.
///
#[cfg_attr(not(feature = "alloc"), doc = "[`Array`]: crate::array")]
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
/// For a [`Static`](trait@crate::nat::Static) `N`, `Repr<N, T>` has the
/// same size, alignment and element order as `[T; N]`. Your `unsafe` code may
/// rely on this. It is a guarantee within Rust only. Do not rely on it across
/// a C FFI boundary.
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

#[cfg(feature = "alloc")]
/// A boxed slice is the storage for a labeled length. It is one allocation of
/// exactly that length, with no spare capacity.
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
        assert_eq!(
            <[T]>::len(self),
            <[T]>::len(other),
            "dynamic lengths must match to be combined"
        );
        for (a, b) in <[T]>::iter_mut(self).zip(other.iter()) {
            f(a, b);
        }
    }

    fn fold_zip<A>(&self, other: &Self, init: A, f: &mut impl FnMut(A, &T, &T) -> A) -> A {
        assert_eq!(
            <[T]>::len(self),
            <[T]>::len(other),
            "dynamic lengths must match to be combined"
        );
        let mut acc = init;
        for (a, b) in <[T]>::iter(self).zip(other.iter()) {
            acc = f(acc, a, b);
        }
        acc
    }
}

// ---------------------------------------------------------------------------
// How a number stores an array's elements
// ---------------------------------------------------------------------------

#[cfg(feature = "alloc")]
impl crate::sealed::Backing for Z {
    type Repr<T> = Empty<T>;

    fn repr_from_fn<T>(self, _: impl FnMut(usize) -> T) -> Empty<T> {
        Empty([])
    }

    #[allow(unsafe_code)]
    unsafe fn repr_dim<T>(_: &Empty<T>) -> Self {
        Z
    }

    fn repr_as_slice<T>(_: &Empty<T>) -> &[T] {
        &[]
    }

    fn repr_as_mut_slice<T>(_: &mut Empty<T>) -> &mut [T] {
        &mut []
    }
}

/// Builds the storage for `n`, calling `f` with indices from `offset`.
#[cfg(feature = "alloc")]
fn repr_from_offset<N: crate::sealed::Backing, T>(
    n: N,
    offset: usize,
    f: &mut impl FnMut(usize) -> T,
) -> N::Repr<T> {
    n.repr_from_fn(|index| f(offset + index))
}

/// The first `len` elements written from `first`. Dropping it drops them, so a
/// panic part way through a write leaks nothing.
#[cfg(feature = "alloc")]
struct Written<T> {
    first: *mut T,
    len: usize,
}

#[cfg(feature = "alloc")]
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
#[cfg(feature = "alloc")]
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
#[cfg(feature = "alloc")]
macro_rules! snocs {
    ($inner:ty;) => { $inner };
    ($inner:ty; $first:literal $($rest:literal)*) => { snocs!(Snoc<$inner, T>; $($rest)*) };
}

// The length of the storage for `Dk<N>`, `8 * N::USIZE + k`, where `k` is the
// number of `extra` indices: an inline `const`, worked out when the code is
// built, so that a static number too large for a `usize` is a compile error
// here, as it is in `Static::USIZE`, and never a length that wraps.
#[cfg(feature = "alloc")]
macro_rules! digit_len {
    ($n:ident; $($extra:literal)*) => {
        const { 8 * $n::USIZE $(+ { let _ = $extra; 1 })* }
    };
}

// `Halves` three deep gives `8 * N::USIZE` slots, and `k` `Snoc`s add `k` more,
// so the storage for `Dk<N>` holds exactly `8 * N::USIZE + k` elements. Each
// digit lists the indices of its `k` extra slots, past the `8 * N::USIZE`.
#[cfg(feature = "alloc")]
macro_rules! digit_lengths {
    ($($digit:ident: [$($extra:literal)*]),* $(,)?) => {$(
        // No `$digit<N>: Static` bound: it would now imply this impl's own
        // trait, and rustc would then not see `Self::Repr` through the impl.
        impl<N: Static> crate::sealed::Backing for $digit<N> {
            type Repr<T> = snocs!(Halves<Halves<Halves<N::Repr<T>>>>; $($extra)*);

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
                // SAFETY: as for `repr_as_slice`, this storage has the layout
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
            fn repr_as_slice<T>(storage: &Self::Repr<T>) -> &[T] {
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
            fn repr_as_mut_slice<T>(storage: &mut Self::Repr<T>) -> &mut [T] {
                // SAFETY: as for `repr_as_slice`, through a unique borrow.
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

#[cfg(feature = "alloc")]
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
#[cfg(feature = "alloc")]
pub type Repr<D, T> = <D as crate::sealed::Backing>::Repr<T>;

/// A sequence of exactly `D` elements of `T`.
///
/// `Array` does not implement `FromIterator`, because an iterator may have the
/// wrong length. To build one from an iterator, do one of these:
///
/// - Collect a [`FixedIterator`](crate::iter::FixedIterator). Its count is the
///   length.
/// - Use [`try_from_iter_with`](Array::try_from_iter_with). It checks the
///   length at run time.
///
/// With the `serde` feature, an array serializes as a plain sequence. It
/// deserializes only with a static `D`, and it rejects a sequence of the wrong
/// length.
#[cfg(feature = "alloc")]
pub struct Array<D: Nat, T> {
    // The number is not stored beside this: `dim` reads it back, so a
    // run-time length is kept once, in the boxed slice.
    storage: Repr<D, T>,
}

#[cfg(feature = "alloc")]
impl<D: Nat, T> Array<D, T> {
    /// Builds an array of `dim` elements, calling `f` with each index in
    /// order. Crate-private: outside, arrays are collected from a
    /// [`FixedIterator`](crate::iter::FixedIterator).
    pub(crate) fn build(dim: D, f: impl FnMut(usize) -> T) -> Self {
        Self {
            storage: dim.repr_from_fn(f),
        }
    }

    /// Builds a boxed array of `dim` elements, calling `f` with each index in
    /// order.
    ///
    /// A static array stores its elements inline. So collecting a large one
    /// builds it on the stack first, and that can overflow the stack. This
    /// function writes each element straight to the heap instead.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::array::Array;
    /// use entype::nat::Static;
    ///
    /// // 8 MiB, more than a thread's stack by default.
    /// type N = Static!(1048576);
    /// let big = Array::from_fn_with_boxed(N::default(), |i| i as u64);
    /// assert_eq!(big[1000], 1000);
    /// # }
    /// ```
    #[allow(unsafe_code)]
    pub fn from_fn_with_boxed(dim: D, f: impl FnMut(usize) -> T) -> Box<Self> {
        let mut array = Box::<Self>::new_uninit();
        let ptr = array.as_mut_ptr();
        // SAFETY: `ptr` points to memory for a `Self`, so its one field can be
        // written, and `MaybeUninit<X>` has the layout of `X`. Writing it
        // initializes the array; if `f` panics, the box is freed without
        // dropping, and `repr_write_from_fn` drops what it wrote.
        unsafe {
            let storage = &mut *(&raw mut (*ptr).storage).cast::<MaybeUninit<Repr<D, T>>>();
            dim.repr_write_from_fn(storage, f);
            array.assume_init()
        }
    }

    /// Moves the elements into an array of the number type `E`.
    ///
    /// # Safety
    ///
    /// `dim` must hold this array's length. Boxed storage keeps whatever length
    /// it gets, so `dim()` would read a wrong value back.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn relength<E: Nat>(self, dim: E) -> Array<E, T> {
        debug_assert_eq!(dim.value(), self.len());
        Array {
            storage: dim.repr_from_cells(self.storage),
        }
    }

    /// Collects `iter` into an array of length `dim`. Returns `None` unless
    /// `iter` yields exactly `dim.value()` items.
    pub fn try_from_iter_with(dim: D, iter: impl IntoIterator<Item = T>) -> Option<Self> {
        dim.repr_try_from_iter(iter).map(|storage| Self { storage })
    }

    /// Iterates over the elements by reference, as a [`FixedIterator`] of
    /// count `D`.
    ///
    /// [`FixedIterator`]: crate::iter::FixedIterator
    pub fn fixed_iter(&self) -> Fixed<core::slice::Iter<'_, T>, D> {
        Fixed::new(<[T]>::iter(self), self.dim())
    }

    /// Iterates over the elements by mutable reference, as a
    /// [`FixedIterator`] of count `D`.
    ///
    /// [`FixedIterator`]: crate::iter::FixedIterator
    pub fn fixed_iter_mut(&mut self) -> Fixed<core::slice::IterMut<'_, T>, D> {
        let dim = self.dim();
        Fixed::new(<[T]>::iter_mut(self), dim)
    }

    /// Returns the length, as a number of type `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn dim(&self) -> D {
        // SAFETY: every constructor builds `storage` for a number of type `D`
        // with `D`'s methods, and nothing changes its length after.
        unsafe { D::repr_dim(&self.storage) }
    }

    /// Adds `value` at the end. Returns an array of length `D + 1`.
    pub fn push(self, value: T) -> Array<Sum<D, U1>, T>
    where
        D: NatAdd<U1>,
        Sum<D, U1>: Nat,
    {
        let dim = self.dim() + U1;
        let mut items = self.storage.into_items().chain(core::iter::once(value));
        Array::build(dim, move |_| items.next().expect("D + 1 items"))
    }

    /// Removes the last element. Returns the rest, of length `D - 1`, and the
    /// removed element.
    ///
    /// It compiles only where the types prove `D >= 1`. So it does not compile
    /// for `Z`. For a labeled length, it compiles only for one such as
    /// `n + 1`.
    pub fn pop(self) -> (Array<Diff<D, U1>, T>, T)
    where
        D: NatSub<U1>,
        Diff<D, U1>: Nat,
    {
        let new_dim = self.dim() - U1;
        let mut items = self.storage.into_items();
        let rest = Array::build(new_dim, |_| items.next().expect("D items"));
        let last = items.next().expect("D items");
        (rest, last)
    }

    /// Joins `self` and `other` into an array of length `D + E`.
    // The sum's type is a parameter: a signature with no projection, so the
    // borrow checker works the sum out once per call, not once per place it
    // appears.
    pub fn append<E: Nat, S>(self, other: Array<E, T>) -> Array<S, T>
    where
        D: NatAdd<E, Output = S>,
        S: Nat,
    {
        let dim = self.dim() + other.dim();
        let mut items = self.storage.into_items().chain(other.storage.into_items());
        Array::build(dim, move |_| items.next().expect("D + E items"))
    }

    /// Borrows the first element.
    ///
    /// Like [`pop`](Self::pop), it compiles only where the types prove
    /// `D >= 1`. So it returns `&T`, not an `Option`. It hides the slice
    /// method `first`. You can still call that as `a[..].first()`.
    pub fn first(&self) -> &T
    where
        D: NatSub<U1>,
    {
        &(**self)[0]
    }

    /// Mutably borrows the first element.
    ///
    /// Like [`first`](Self::first), it compiles only where the types prove
    /// `D >= 1`.
    pub fn first_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        &mut (**self)[0]
    }

    /// Borrows the last element.
    ///
    /// Like [`first`](Self::first), it compiles only where the types prove
    /// `D >= 1`. It hides the slice method `last`. You can still call that as
    /// `a[..].last()`.
    pub fn last(&self) -> &T
    where
        D: NatSub<U1>,
    {
        &(**self)[self.len() - 1]
    }

    /// Mutably borrows the last element.
    ///
    /// Like [`first`](Self::first), it compiles only where the types prove
    /// `D >= 1`.
    pub fn last_mut(&mut self) -> &mut T
    where
        D: NatSub<U1>,
    {
        let last = self.len() - 1;
        &mut (**self)[last]
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T> Array<D, T> {
    /// Splits the array into the first `i` elements and the rest.
    ///
    /// The first part has length `i`, and the rest has length `D - i`. Two
    /// rules apply to `i`, as for [`skip`](crate::iter::FixedIterator::skip):
    ///
    /// - It is evidence that it is at most the length.
    /// - The types must show `D - i`.
    ///
    /// A number whose type is small enough meets both rules. Examples are `U2`
    /// for a length of `U5`, and `m` for `m + n`. An [`InRange`] from
    /// [`InRange::by_types`] meets them too.
    ///
    /// ```
    /// # #[cfg(feature = "macros")] {
    /// use entype::algebra::{U2, U3, U5, Z};
    /// use entype::array::Array;
    /// use entype::entype;
    /// use entype::iter::{FixedIterator, range};
    ///
    /// let v: Array<U5, usize> = range(Z, U5).collect();
    /// let (head, tail) = v.split_at(U2);
    /// let (_, _): (Array<U2, usize>, Array<U3, usize>) = (head, tail);
    /// assert_eq!((&head[..], &tail[..]), (&[0, 1][..], &[2, 3, 4][..]));
    ///
    /// #[entype]
    /// fn split(x: usize, y: usize) -> usize {
    ///     let m = entype!(x);
    ///     let n = entype!(y);
    ///     // The types show `m <= m + n`, so the parts are `m` and `n` long.
    ///     let a: Array<_, usize> = range(Z, m + n).collect();
    ///     let (head, tail) = a.split_at(m);
    ///     assert_eq!((head.dim(), tail.dim()), (m, n));
    ///     tail[0]
    /// }
    /// assert_eq!(split(2, 3), 2);
    /// # }
    /// ```
    #[allow(clippy::type_complexity)]
    // The parts' lengths are parameters, as in `append`.
    pub fn split_at<P, N, R>(self, i: P) -> (Array<N, T>, Array<R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + crate::proof::Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        let (dim, i) = (self.dim(), i.n());
        let mut items = self.storage.into_items();
        // The evidence shows `i <= D`, so both parts are there.
        let head = Array::build(i, |_| items.next().expect("i <= D"));
        let tail = Array::build(dim - i, |_| items.next().expect("D items"));
        (head, tail)
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T: Clone> Clone for Array<D, T> {
    fn clone(&self) -> Self {
        Self {
            storage: self.storage.clone_cells(),
        }
    }
}

// `Repr<D, T>` is `Copy` exactly when `D` is static and `T` is `Copy`: a
// static `D` selects inline `Halves`/`Snoc`, a `Poly` a `Box<[T]>`.
// This impl inherits that split rather than repeating it.
#[cfg(feature = "alloc")]
impl<D: Nat, T: Clone> Copy for Array<D, T> where Repr<D, T>: Copy {}

#[cfg(feature = "alloc")]
impl<D: Nat, T: PartialEq> PartialEq for Array<D, T> {
    fn eq(&self, other: &Self) -> bool {
        self.storage.eq_cells(&other.storage)
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T: Eq> Eq for Array<D, T> {}

#[cfg(feature = "alloc")]
impl<D: Nat, T: Hash> Hash for Array<D, T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.storage.hash_cells(state);
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T: Debug> Debug for Array<D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

// Only for a static `D`: a default dynamic length would silently mean zero,
// the same reasoning `Static` itself already carries.
/// An array of static length `D`, with every element `T::default()`.
///
/// A static length must fit in a `usize`. A larger one does not build, even
/// for a zero-sized `T`, which takes no memory:
///
/// ```compile_fail,E0080
/// use entype::algebra::{D0, D1, D2, Z};
/// use entype::array::Array;
///
/// // 2^64 + 1: the digit 2, twenty zeros, then the digit 1.
/// type Huge = D1<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D0<D2<Z>>>>>>>>>>>>>>>>>>>>>>;
/// let a: Array<Huge, ()> = Array::default();
/// assert_eq!(a.len(), 1);
/// ```
#[cfg(feature = "alloc")]
impl<D: Static, T: Default> Default for Array<D, T> {
    fn default() -> Self {
        Self::build(D::default(), |_| T::default())
    }
}

/// Moves the elements of a Rust array into an `Array` of the same static
/// length.
///
/// The lengths are checked at compile time. A Rust array of another length
/// does not build.
///
/// ```
/// use entype::algebra::U3;
/// use entype::array::Array;
///
/// let a: Array<U3, i32> = [1, 2, 3].into();
/// assert_eq!(a[..], [1, 2, 3]);
/// let b = Array::<U3, _>::from(["x", "y", "z"]);
/// assert_eq!(b[2], "z");
/// ```
///
/// ```compile_fail,E0080
/// use entype::algebra::U3;
/// use entype::array::Array;
///
/// let a: Array<U3, i32> = [1, 2].into(); // 2 is not 3
/// ```
///
/// The check runs when the code is built, like every `const` check on a
/// generic parameter. So `cargo build` reports the error, but `cargo check`
/// does not.
#[cfg(feature = "alloc")]
impl<D, T, const N: usize> From<[T; N]> for Array<D, T>
where
    D: Static,
{
    fn from(items: [T; N]) -> Self {
        const {
            assert!(
                D::USIZE == N,
                "the Rust array's length is not the `Array`'s"
            );
        }
        let mut items = items.into_iter();
        Self {
            // `N` items, checked above, so `next` never gives `None`.
            storage: D::default().repr_from_fn(|_| items.next().expect("N items")),
        }
    }
}

/// Gives the elements as a slice, in index order, for any length.
///
/// A static array stores its elements inline, laid out as `[T; N]`. A labeled
/// one stores them in its `Box<[T]>`. Either way, the elements sit next to
/// each other in memory. So slice methods work on an array, and a `&[T]`
/// parameter takes `&array`.
#[cfg(feature = "alloc")]
impl<D: Nat, T> core::ops::Deref for Array<D, T> {
    type Target = [T];

    #[inline(always)]
    fn deref(&self) -> &[T] {
        D::repr_as_slice(&self.storage)
    }
}

/// Gives the elements as a mutable slice, in index order.
#[cfg(feature = "alloc")]
impl<D: Nat, T> core::ops::DerefMut for Array<D, T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [T] {
        D::repr_as_mut_slice(&mut self.storage)
    }
}

/// A type that can index an [`Array<D, T>`].
///
/// There are two kinds of index:
///
/// - What indexes a slice, such as `array[i]` or `array[1..3]`. It is checked
///   at run time, as for a slice.
/// - Evidence that the index is less than the length, a [`Within<U0, D>`].
///   There is no bounds check.
//
// `Array` has one `Index` impl, over this trait. The compiler looks for an
// `Index` impl before it knows the index's type; with one impl whose bound
// has the index as its self type, it puts that bound off until the type is
// known, rather than trying every kind of evidence against the length.
#[cfg(feature = "alloc")]
#[diagnostic::on_unimplemented(
    message = "the type `Array<{D}, {T}>` cannot be indexed by `{Self}`",
    label = "not an index of this array",
    note = "an array of length `D` takes what indexes a slice, or evidence that the index is less than `D`: a proof `InRange` with an upper bound at most `D`, or a number whose type is less than `D`"
)]
pub trait ArrayIndex<D: Nat, T> {
    /// What the index returns: an element or a slice.
    type Output: ?Sized;

    #[doc(hidden)]
    fn index(self, array: &Array<D, T>) -> &Self::Output;

    #[doc(hidden)]
    fn index_mut(self, array: &mut Array<D, T>) -> &mut Self::Output;
}

// Slice indexing, through the slice: one impl per kind of slice index, not one
// over `I: SliceIndex<[T]>`, so that a proof matches only its own impl.
macro_rules! index_as_slice {
    ($($index:ty),* $(,)?) => {$(
        #[cfg(feature = "alloc")]
        impl<D: Nat, T> ArrayIndex<D, T> for $index {
            type Output = <$index as core::slice::SliceIndex<[T]>>::Output;

            #[inline(always)]
            fn index(self, array: &Array<D, T>) -> &Self::Output {
                &(**array)[self]
            }

            #[inline(always)]
            fn index_mut(self, array: &mut Array<D, T>) -> &mut Self::Output {
                &mut (**array)[self]
            }
        }
    )*};
}

index_as_slice! {
    usize,
    core::ops::Range<usize>,
    core::ops::RangeTo<usize>,
    core::ops::RangeFrom<usize>,
    core::ops::RangeFull,
    core::ops::RangeInclusive<usize>,
    core::ops::RangeToInclusive<usize>,
    (core::ops::Bound<usize>, core::ops::Bound<usize>),
}

/// Indexes the array by an [`ArrayIndex`]: as a slice, or by evidence with no
/// bounds check.
#[cfg(feature = "alloc")]
impl<D, T, I> core::ops::Index<I> for Array<D, T>
where
    D: Nat,
    I: ArrayIndex<D, T>,
{
    type Output = I::Output;

    #[inline(always)]
    fn index(&self, index: I) -> &Self::Output {
        index.index(self)
    }
}

#[cfg(feature = "alloc")]
impl<D, T, I> core::ops::IndexMut<I> for Array<D, T>
where
    D: Nat,
    I: ArrayIndex<D, T>,
{
    #[inline(always)]
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        index.index_mut(self)
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T> Array<D, T> {
    /// The element at `index`, which is evidence that it is less than `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    fn at_proven<P: Within<U0, D>>(&self, index: P) -> &T {
        let i = index.n().to_usize();
        debug_assert!(i < self.len());
        // SAFETY: `Within` is sealed, so `index` is a proof checked at
        // run time that its number or index is below a bound that `NatCmp`
        // puts at or below `D`, or a number whose type `NatCmp` puts below
        // `D`. Those comparisons are true: `Nat` is sealed, and each static
        // number has one type (`D0` needs a tail that is not zero). Every
        // number of type `D` holds the length. So `i` is less than the
        // length.
        unsafe { (**self).get_unchecked(i) }
    }

    /// The element at `index`, mutably. See [`at_proven`](Self::at_proven).
    #[allow(unsafe_code)]
    #[inline(always)]
    fn at_proven_mut<P: Within<U0, D>>(&mut self, index: P) -> &mut T {
        let i = index.n().to_usize();
        debug_assert!(i < self.len());
        // SAFETY: as for `at_proven`.
        unsafe { (**self).get_unchecked_mut(i) }
    }
}

// Indexing by evidence that the index is less than the length,
// `Within<U0, D>`: an `InRange` with an upper bound at most `D`,
// as `below` and `position` give, or a number whose type is less than `D`.
// There is no bounds check. One impl per kind of evidence, since a blanket
// impl over `P: Within<U0, D>` would overlap the slice indexing above.
macro_rules! index_by_evidence {
    ($([$($params:tt)*] $index:ty),* $(,)?) => {$(
        // Errors name the indexing, not the evidence inside.
        #[cfg(feature = "alloc")]
        #[diagnostic::do_not_recommend]
        impl<D: Nat, T, $($params)*> ArrayIndex<D, T> for $index
        where
            $index: Within<U0, D>,
        {
            type Output = T;

            #[inline(always)]
            fn index(self, array: &Array<D, T>) -> &T {
                array.at_proven(self)
            }

            #[inline(always)]
            fn index_mut(self, array: &mut Array<D, T>) -> &mut T {
                array.at_proven_mut(self)
            }
        }
    )*};
}

index_by_evidence! {
    [LB, A, UB, DL, DU] InRange<LB, A, UB, DL, DU>,
    [] Z,
    [N: Static] D0<N>,
    [N: Static] D1<N>,
    [N: Static] D2<N>,
    [N: Static] D3<N>,
    [N: Static] D4<N>,
    [N: Static] D5<N>,
    [N: Static] D6<N>,
    [N: Static] D7<N>,
    [Cx, F: Form] Poly<Cx, F>,
}

/// Iterates over the elements by mutable reference, in index order.
#[cfg(feature = "alloc")]
impl<'a, D: Nat, T> IntoIterator for &'a mut Array<D, T> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        <[T]>::iter_mut(self)
    }
}

#[cfg(feature = "alloc")]
impl<'a, D: Nat, T> IntoIterator for &'a Array<D, T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        <[T]>::iter(self)
    }
}

#[cfg(feature = "alloc")]
impl<D: Nat, T> IntoIterator for Array<D, T> {
    type Item = T;
    type IntoIter = <Repr<D, T> as Cells<T>>::IntoItems;

    /// Moves the elements out, in index order.
    fn into_iter(self) -> Self::IntoIter {
        self.storage.into_items()
    }
}

/// Moves the elements out, as a
/// [`FixedIterator`](crate::iter::FixedIterator) of count `D`.
#[cfg(feature = "alloc")]
impl<D: Nat, T> IntoFixedIterator for Array<D, T> {
    type Item = T;
    type COUNT = D;
    type IntoFixedIter = Fixed<<Repr<D, T> as Cells<T>>::IntoItems, D>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        let dim = self.dim();
        Fixed::new(self.storage.into_items(), dim)
    }
}

/// Iterates over the elements by reference, as [`Array::fixed_iter`] does.
#[cfg(feature = "alloc")]
impl<'a, D: Nat, T> IntoFixedIterator for &'a Array<D, T> {
    type Item = &'a T;
    type COUNT = D;
    type IntoFixedIter = Fixed<core::slice::Iter<'a, T>, D>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, as
/// [`Array::fixed_iter_mut`] does.
#[cfg(feature = "alloc")]
impl<'a, D: Nat, T> IntoFixedIterator for &'a mut Array<D, T> {
    type Item = &'a mut T;
    type COUNT = D;
    type IntoFixedIter = Fixed<core::slice::IterMut<'a, T>, D>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.fixed_iter_mut()
    }
}

// Serializes as a plain sequence: `D` carries nothing beyond its value, which
// is the sequence's length, so there is nothing else to put on the wire.
#[cfg(feature = "serde")]
impl<D: Nat, T: serde::Serialize> serde::Serialize for Array<D, T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

// Not derived: a derived impl over `storage: Repr<D, T>` would trust
// whatever length the input happened to have, but a static `N` needs exactly
// `N::value()` elements and nothing else. This buffers the sequence, checks its
// length against the type, and rebuilds storage through
// `repr_try_from_iter`, so a wrong-length payload is a deserialization error
// instead of a mismatched `Array`. Only a static number is offered: a length
// from outside has no right to a label, as for a labeled number itself.
#[cfg(feature = "serde")]
impl<'de, N: Static, T: serde::Deserialize<'de>> serde::Deserialize<'de> for Array<N, T> {
    fn deserialize<De: serde::Deserializer<'de>>(deserializer: De) -> Result<Self, De::Error> {
        use serde::de::Error as _;

        let elements = <alloc::vec::Vec<T> as serde::Deserialize>::deserialize(deserializer)?;
        let len = elements.len();
        let dim = N::default();
        let storage = dim.repr_try_from_iter(elements).ok_or_else(|| {
            De::Error::custom(format_args!(
                "{len} elements do not match this Array's static length"
            ))
        })?;
        Ok(Array { storage })
    }
}

// ---------------------------------------------------------------------------
// The outcome of comparing two lengths at run time
// ---------------------------------------------------------------------------

/// The error when two lengths differ at run time, as in
/// [`Matrix::dot`][matrix-dot].
///
#[cfg_attr(feature = "alloc", doc = "[matrix-dot]: crate::matrix::Matrix::dot")]
#[cfg_attr(not(feature = "alloc"), doc = "[matrix-dot]: crate#features")]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LengthMismatch {
    /// The length on the left side.
    pub left: usize,
    /// The length on the right side.
    pub right: usize,
}

impl core::fmt::Display for LengthMismatch {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "lengths {} and {} differ", self.left, self.right)
    }
}

/// Picks the error type of a length check at run time, as in
/// [`Matrix::dot`][matrix-dot].
///
/// The error type is [`Infallible`] when the types prove the lengths
/// [`Equal`], and [`LengthMismatch`] otherwise.
///
#[cfg_attr(feature = "alloc", doc = "[matrix-dot]: crate::matrix::Matrix::dot")]
#[cfg_attr(not(feature = "alloc"), doc = "[matrix-dot]: crate#features")]
pub trait ZipOutcome: Ordering {
    /// [`Infallible`] for [`Equal`], and [`LengthMismatch`] otherwise.
    type Error;

    /// Builds the error for lengths that differed at run time.
    fn mismatch(left: usize, right: usize) -> Self::Error;
}

impl ZipOutcome for Equal {
    type Error = Infallible;

    fn mismatch(left: usize, right: usize) -> Infallible {
        unreachable!("Equal proved the lengths agree, but {left} != {right}")
    }
}

macro_rules! fallible_zip {
    ($($t:ty),*) => {$(
        impl ZipOutcome for $t {
            type Error = LengthMismatch;

            fn mismatch(left: usize, right: usize) -> LengthMismatch {
                LengthMismatch { left, right }
            }
        }
    )*};
}
fallible_zip!(Less, Greater, AtMost, AtLeast, core::cmp::Ordering);

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::iter::FixedIterator;
    use crate::nat::Dynamic;
    #[allow(unused_imports)]
    use std::{format, string::String, vec, vec::Vec};

    /// The context of these tests' labels: one that `#[entype]` could make.
    type Grid = crate::scope::__private::Ctx<'static, crate::scope::__private::RootKey>;
    type Dyn = Dynamic<Grid, U0>;

    // In-crate tests may label numbers with `trusted`. Within one test, every
    // `dynamic(n)` holds the same `n`, except where a test breaks that on
    // purpose to reach a check.
    fn dynamic(value: usize) -> Dyn {
        Dyn::trusted(value)
    }

    fn same_type<T>(_: T, _: T) {}

    fn sample<D: Static>() -> Array<D, i32> {
        Array::build(D::default(), |i| (i as i32) * 10)
    }

    // -----------------------------------------------------------------
    // Construction
    // -----------------------------------------------------------------

    #[test]
    fn try_from_iter_rejects_wrong_length() {
        let three = U3::default();
        assert!(Array::<U3, i32>::try_from_iter_with(three, vec![1, 2]).is_none());
        assert!(Array::<U3, i32>::try_from_iter_with(three, vec![1, 2, 3, 4]).is_none());
        let v = Array::<U3, i32>::try_from_iter_with(three, vec![1, 2, 3]).expect("length matches");
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3]);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn try_from_iter_with_dyn() {
        let v = Array::<Dyn, i32>::try_from_iter_with(dynamic(3), vec![1, 2, 3])
            .expect("length matches");
        assert_eq!(v.len(), 3);
        assert!(Array::<Dyn, i32>::try_from_iter_with(dynamic(3), vec![1, 2]).is_none());
    }

    // -----------------------------------------------------------------
    // Empty vector edge cases
    // -----------------------------------------------------------------

    #[test]
    fn empty_vector() {
        let v = Array::<Z, i32>::build(Z, |_| unreachable!());
        assert_eq!(v.len(), 0);
        assert!(v.is_empty());
        assert_eq!(v.iter().count(), 0);
    }

    #[test]
    fn empty_vector_push() {
        let v = Array::<Z, i32>::build(Z, |_| unreachable!()).push(5);
        same_type(v, Array::<U1, i32>::build(<U1>::default(), |_| 0));
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![5]);
    }

    // -----------------------------------------------------------------
    // push / pop
    // -----------------------------------------------------------------

    #[test]
    fn push_grows_length_in_the_type() {
        let v = sample::<U3>();
        let grown = v.push(99);
        same_type(grown, Array::<U4, i32>::build(<U4>::default(), |_| 0));
        assert_eq!(
            grown.iter().copied().collect::<Vec<_>>(),
            vec![0, 10, 20, 99]
        );
    }

    #[test]
    fn pop_shrinks_length_in_the_type() {
        let v = sample::<U3>();
        let (rest, last) = v.pop();
        same_type(rest, Array::<U2, i32>::build(<U2>::default(), |_| 0));
        assert_eq!(last, 20);
        assert_eq!(rest.iter().copied().collect::<Vec<_>>(), vec![0, 10]);
    }

    #[test]
    fn push_pop_round_trip() {
        let v = sample::<U3>();
        let original = v;
        let (rest, last) = v.push(42).pop();
        assert_eq!(last, 42);
        assert_eq!(rest, original);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn pop_dyn_agrees_with_static() {
        // `pop` needs a length the types prove is at least one, such as
        // `n + 1`.
        let dyn_v = Array::<Dyn, i32>::build(dynamic(2), |i| (i as i32) * 10).push(20);
        let (rest, last): (Array<Dyn, i32>, i32) = dyn_v.pop();
        assert_eq!(last, 20);
        assert_eq!(rest.iter().copied().collect::<Vec<_>>(), vec![0, 10]);
    }

    // -----------------------------------------------------------------
    // append
    // -----------------------------------------------------------------

    #[test]
    fn append_adds_lengths_in_the_type() {
        let a = sample::<U2>();
        let b = Array::<U3, i32>::build(<U3>::default(), |i| (i as i32) + 100);
        let combined = a.append(b);
        same_type(combined, Array::<U5, i32>::build(<U5>::default(), |_| 0));
        assert_eq!(
            combined.iter().copied().collect::<Vec<_>>(),
            vec![0, 10, 100, 101, 102]
        );
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn append_with_dyn_operand_is_dyn() {
        let a = sample::<U2>();
        let b = Array::<Dyn, i32>::build(dynamic(2), |i| (i as i32) + 100);
        // The length is `2 + n`, a `Poly`.
        let combined: Array<Sum<U2, Dyn>, i32> = a.append(b);
        assert_eq!(combined.len(), 4);
        assert_eq!(
            combined.iter().copied().collect::<Vec<_>>(),
            vec![0, 10, 100, 101]
        );
    }

    // -----------------------------------------------------------------
    // split_at
    // -----------------------------------------------------------------

    #[test]
    fn split_at_recombines() {
        let v = Array::<U5, i32>::build(<U5>::default(), |i| i as i32);
        let (head, tail) = v.split_at(U2::default());
        same_type(head, Array::<U2, i32>::build(<U2>::default(), |_| 0));
        same_type(tail, Array::<U3, i32>::build(<U3>::default(), |_| 0));
        assert_eq!(head.iter().copied().collect::<Vec<_>>(), vec![0, 1]);
        assert_eq!(tail.iter().copied().collect::<Vec<_>>(), vec![2, 3, 4]);
        let recombined = head.append(tail);
        assert_eq!(recombined, v);
    }

    #[test]
    fn split_at_zero_and_full() {
        let v = Array::<U3, i32>::build(<U3>::default(), |i| i as i32);
        let (head, tail) = v.split_at(U0::default());
        assert!(head.is_empty());
        assert_eq!(tail, v);

        let (head, tail) = v.split_at(U3::default());
        assert_eq!(head, v);
        assert!(tail.is_empty());
    }

    // -----------------------------------------------------------------
    // first / last
    // -----------------------------------------------------------------

    #[test]
    fn first_and_last() {
        let v = sample::<U3>();
        assert_eq!(*v.first(), 0);
        assert_eq!(*v.last(), 20);
        // All but the first: `D - 1` items, by type.
        let rest = v.into_fixed_iter().skip(U1::default()).collect();
        same_type(rest, Array::<U2, i32>::build(<U2>::default(), |_| 0));
        assert_eq!(rest.iter().copied().collect::<Vec<_>>(), vec![10, 20]);
    }

    #[test]
    fn first_mut_and_last_mut() {
        let mut v = sample::<U3>(); // [0, 10, 20]
        *v.first_mut() += 1;
        *v.last_mut() += 2;
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![1, 10, 22]);

        // All but the first, mutably: count `D - 1` by type, so it zips
        // exactly with a `U2` array.
        let rest = v.fixed_iter_mut().skip(U1::default());
        same_type(rest.count(), U2::default());
        let add = Array::<U2, i32>::build(<U2>::default(), |i| 100 * (i as i32 + 1));
        for (x, y) in rest.zip_exact(add.fixed_iter()) {
            *x += *y;
        }
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![1, 110, 222]);
    }

    #[test]
    fn first_and_last_on_a_run_time_length() {
        // `n + 1` is at least one by type.
        let n = dynamic(2);
        let mut v = Array::build(n + U1, |i| i as i32);
        *v.first_mut() = 9;
        assert_eq!(*v.first(), 9);
        same_type(v.fixed_iter_mut().skip(U1::default()).count(), n);
        for x in v.fixed_iter_mut().skip(U1::default()) {
            *x *= 10;
        }
        assert_eq!(*v.last_mut(), 20);
        assert_eq!(*v.last(), 20);
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![9, 10, 20]);
    }

    // -----------------------------------------------------------------
    // Dynamic agrees with static, element for element
    // -----------------------------------------------------------------

    #[cfg(feature = "alloc")]
    #[test]
    fn dyn_agrees_with_static_elementwise() {
        let statik = Array::<U6, i32>::build(<U6>::default(), |i| (i as i32) * (i as i32));
        let dynamic = Array::<Dyn, i32>::build(dynamic(6), |i| (i as i32) * (i as i32));
        assert_eq!(statik.len(), dynamic.len());
        assert!(statik.iter().eq(dynamic.iter()));
    }

    // -----------------------------------------------------------------
    // Trait impls
    // -----------------------------------------------------------------

    #[cfg(feature = "alloc")]
    #[test]
    fn copy_for_static_clone_for_dyn() {
        fn assert_copy<T: Copy>(_: T) {}
        let v = Array::<U3, i32>::build(<U3>::default(), |i| i as i32);
        assert_copy(v);

        // `Dynamic` storage is only `Clone`; this compiles precisely because
        // `Array` does not blanket-impl `Copy`.
        let d = Array::<Dyn, i32>::build(dynamic(3), |i| i as i32);
        let d2 = d.clone();
        assert_eq!(d, d2);
    }

    #[test]
    fn debug_lists_elements() {
        let v = Array::<U3, i32>::build(<U3>::default(), |i| i as i32);
        assert_eq!(format!("{v:?}"), "[0, 1, 2]");
    }

    #[test]
    fn default_is_all_default_elements() {
        let v = Array::<U4, i32>::default();
        assert_eq!(v.iter().copied().collect::<Vec<_>>(), vec![0, 0, 0, 0]);
    }

    #[test]
    fn into_iterator_owned_and_borrowed() {
        let v = Array::<U3, i32>::build(<U3>::default(), |i| i as i32);
        let borrowed: Vec<i32> = (&v).into_iter().copied().collect();
        assert_eq!(borrowed, vec![0, 1, 2]);
        let owned: Vec<i32> = v.into_iter().collect();
        assert_eq!(owned, vec![0, 1, 2]);
    }
}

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
}
