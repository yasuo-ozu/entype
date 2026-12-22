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
//! let (front, back) = rest.into_split_at(U1::default()); // lengths U1 and U2
//! assert_eq!(back[U1], 20);
//! assert_eq!(front.append(back), a);
//! # }
//! ```
//!
//! An array whose length is a labeled number is stored in a `Box<[T]>`. Like
//! every array, it derefs to a [`View`], and that to a slice:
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
//!     assert_eq!(pairs.as_slice()[1..3].len(), 2);
//!     pairs.as_slice()[len - 1]
//! }
//! assert_eq!(last_pair(4), (9, 18));
//! # }
//! ```

use crate::algebra::*;
use crate::iter::FixedIterator as _;
use crate::iter::IntoFixedIterator;
use crate::nat::Nat;
use crate::nat::Static;
use crate::nat::{Const, ToStatic};
use crate::proof::Within;
use crate::sealed::TOKEN;

mod storage;
mod view;
use core::fmt;
use core::fmt::Debug;
use core::hash::Hash;
use core::hash::Hasher;
#[cfg(feature = "alloc")]
use core::mem::MaybeUninit;
pub(crate) use storage::Cells;
pub(crate) use storage::Repr;
#[cfg(not(feature = "alloc"))]
pub(crate) use storage::Unallocated;
pub use view::{ArrayIndex, FixedIter, FixedIterMut, Iter, IterMut, Span, View, span};

/// A sequence of exactly `D` elements of `T`.
///
/// It has the memory representation of std's: that of `[T; N]` for a static
/// `D`, and that of `Box<[T]>` for a labeled one. Your `unsafe` code may rely
/// on this.
///
/// `Array` does not implement `FromIterator`, because an iterator may have the
/// wrong length. To build one from an iterator, do one of these:
///
/// - Collect a [`FixedIterator`](crate::iter::FixedIterator). Its count is the
///   length.
/// - In a function with `#[entype]`, `entype!(iter v)` turns `v`, an
///   `IntoIterator` of exact size such as a `Vec`, into a `FixedIterator`.
///   Its count is a new label: the length of `v`.
///
/// Collecting into a `Box<Array>` builds the array in place on the heap:
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::array::Array;
/// use entype::entype;
/// use entype::iter::FixedIterator;
///
/// #[entype]
/// fn total_length(words: Vec<&str>) -> usize {
///     let words = entype!(iter words); // its count is a new label `n`
///     let n = words.count();
///     let lengths: Box<Array<_, usize>> = words.map(|w| w.len()).collect();
///     assert_eq!(lengths.dim(), n); // the length is `n`, by type
///     lengths.iter().sum()
/// }
/// assert_eq!(total_length(vec!["a", "bb", "ccc"]), 6);
/// # }
/// ```
///
/// With the `serde` feature, an array serializes as a plain sequence. It
/// deserializes only with a static `D`, and it rejects a sequence of the wrong
/// length.
#[repr(transparent)]
pub struct Array<D: Nat, T> {
    // The number is not stored beside this: `dim` reads it back, so a
    // run-time length is kept once, in the boxed slice.
    storage: Repr<D, T>,
}

impl<D: Nat, T> Array<D, T> {
    /// Builds an array of `dim` elements, calling `f` with each index in
    /// order. Crate-private: outside, arrays are collected from a
    /// [`FixedIterator`](crate::iter::FixedIterator).
    pub(crate) fn build(dim: D, f: impl FnMut(usize) -> T) -> Self {
        Self {
            storage: dim.repr_from_fn(TOKEN, f),
        }
    }

    /// Builds an array of `dim` elements in `dst`, calling `f` with each
    /// index in order, and returns it there. For a static length, each
    /// element goes straight to its place, so the array is never on the
    /// stack. If `f` panics, the elements already written are dropped, and
    /// `dst` stays uninitialized.
    #[cfg(feature = "alloc")]
    #[allow(unsafe_code)]
    pub(crate) fn write_from_fn(
        dst: &mut MaybeUninit<Self>,
        dim: D,
        f: impl FnMut(usize) -> T,
    ) -> &mut Self {
        let ptr = dst.as_mut_ptr();
        // SAFETY: `ptr` points to memory for a `Self`, so its one field can be
        // written, and `MaybeUninit<X>` has the layout of `X`. Writing it
        // initializes the array.
        unsafe {
            let storage = &mut *(&raw mut (*ptr).storage).cast::<MaybeUninit<Repr<D, T>>>();
            dim.repr_write_from_fn(TOKEN, storage, f);
            dst.assume_init_mut()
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
            // SAFETY: `dim` holds this array's length, the caller's promise.
            storage: unsafe { dim.repr_from_cells(TOKEN, self.storage) },
        }
    }

    /// Returns the length, as a number of type `D`.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn dim(&self) -> D {
        // SAFETY: for a labeled `D`, every constructor gives the box as many
        // elements as `D`'s value, and nothing changes its length after. A
        // static `D`'s storage has that many by its type.
        unsafe { D::repr_dim(TOKEN, &self.storage) }
    }

    /// Adds `value` at the end. Returns an array of length `D + 1`.
    pub fn push(self, value: T) -> Array<Sum<D, U1>, T>
    where
        D: NatAdd<U1>,
        Sum<D, U1>: Nat,
    {
        self.into_fixed_iter()
            .chain(crate::iter::once(value))
            .collect()
    }

    /// Removes the last element. Returns the rest, of length `D - 1`, and the
    /// removed element.
    ///
    /// It compiles only where the types prove `D >= 1`. So it does not compile
    /// for `Z`. For a labeled length, it compiles only for one such as
    /// `n + 1`.
    #[allow(unsafe_code)]
    pub fn pop(self) -> (Array<Diff<D, U1>, T>, T)
    where
        D: NatSub<U1>,
        Diff<D, U1>: Nat,
    {
        let new_dim = self.dim() - U1;
        let mut items = self.into_fixed_iter();
        // SAFETY: `build` calls this `D - 1` times, and then one more call:
        // `D` in all, the count of `items`, which came by value.
        let rest = Array::build(new_dim, |_| unsafe { items.next_unchecked() });
        // SAFETY: as above.
        let last = unsafe { items.next_unchecked() };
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
        self.into_fixed_iter().chain(other).collect()
    }
}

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
    /// [`InRange`]: crate::proof::InRange
    /// [`InRange::by_types`]: crate::proof::InRange::by_types
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::{U2, U3, U5, Z};
    /// use entype::array::Array;
    /// use entype::entype;
    /// use entype::iter::{FixedIterator, range};
    ///
    /// let v: Array<U5, usize> = range(Z, U5).collect();
    /// let (head, tail) = v.into_split_at(U2);
    /// let (_, _): (Array<U2, usize>, Array<U3, usize>) = (head, tail);
    /// assert_eq!((head.as_slice(), tail.as_slice()), (&[0, 1][..], &[2, 3, 4][..]));
    ///
    /// #[entype]
    /// fn split(x: usize, y: usize) -> usize {
    ///     let m = entype!(x);
    ///     let n = entype!(y);
    ///     // The types show `m <= m + n`, so the parts are `m` and `n` long.
    ///     let a: Array<_, usize> = range(Z, m + n).collect();
    ///     let (head, tail) = a.into_split_at(m);
    ///     assert_eq!((head.dim(), tail.dim()), (m, n));
    ///     tail.as_slice()[0]
    /// }
    /// assert_eq!(split(2, 3), 2);
    /// # }
    /// ```
    #[allow(clippy::type_complexity)]
    // The parts' lengths are parameters, as in `append`.
    #[allow(unsafe_code)]
    pub fn into_split_at<P, N, R>(self, i: P) -> (Array<N, T>, Array<R, T>)
    where
        D: NatInc + NatSub<N, Output = R>,
        P: Within<U0, Inc<D>> + crate::proof::Evidence<N = N>,
        N: Nat,
        R: Nat,
    {
        let (dim, i) = (self.dim(), i.n());
        let mut items = self.into_fixed_iter();
        // SAFETY: the evidence shows `i <= D`, and `build` calls these `i` and
        // `D - i` times: `D` in all, the count of `items`, which came by value.
        let head = Array::build(i, |_| unsafe { items.next_unchecked() });
        // SAFETY: as above.
        let tail = Array::build(dim - i, |_| unsafe { items.next_unchecked() });
        (head, tail)
    }

    /// The elements as std holds them, with no check at run time. For a
    /// static `D`, `Ok` with the Rust array, laid out as this array is; `N`
    /// must be the length, and a check when the code is built makes sure. For
    /// a labeled `D`, `Err` with the boxed slice this array holds.
    ///
    /// It costs nothing beyond the move: for a static `D`, it compiles to the
    /// same code as moving a `[T; N]`, and for a labeled `D`, the box moves
    /// out as it is.
    // `tests/zero_cost.rs` checks it is one block, with no branch or call.
    #[cfg(feature = "alloc")]
    #[allow(unsafe_code)]
    #[inline(always)]
    pub fn into_std<const N: usize>(self) -> Result<[T; N], alloc::boxed::Box<[T]>> {
        const {
            assert!(
                view::same_length::<D, N>(),
                "the `Array`'s length is not the Rust array's"
            )
        }
        // SAFETY: for a static length, `N` is its value, checked above.
        unsafe { D::repr_into_std(TOKEN, self.storage) }
    }
}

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
impl<D: Nat, T: Clone> Copy for Array<D, T> where Repr<D, T>: Copy {}

impl<D: Nat, T: PartialEq> PartialEq for Array<D, T> {
    fn eq(&self, other: &Self) -> bool {
        self.storage.eq_cells(&other.storage)
    }
}

impl<D: Nat, T: Eq> Eq for Array<D, T> {}

impl<D: Nat, T: Hash> Hash for Array<D, T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.storage.hash_cells(state);
    }
}

impl<D: Nat, T: Debug> Debug for Array<D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Debug::fmt(&**self, f)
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
/// use entype::algebra::{U2, U3};
/// use entype::array::Array;
///
/// let a: Array<U3, i32> = [1, 2, 3].into();
/// assert_eq!(*a, [1, 2, 3]);
/// let b = Array::<U3, _>::from(["x", "y", "z"]);
/// assert_eq!(b[U2], "z");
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
// Zero cost: the Rust array moves in as it is. `tests/zero_cost.rs` checks it.
impl<D, T, const N: usize> From<[T; N]> for Array<D, T>
where
    D: Static,
{
    #[allow(unsafe_code)]
    fn from(items: [T; N]) -> Self {
        const {
            assert!(
                D::USIZE == N,
                "the Rust array's length is not the `Array`'s"
            );
        }
        // SAFETY: `[T; N]` is laid out as `[T; D]`, since `N` is `D`, checked
        // above.
        unsafe { Array::cast_from(items) }
    }
}

impl<D: Static, T> Array<D, T> {
    /// Moves `items` in as they are, as one block: no element is moved on its
    /// own. A check when the code is built makes sure the sizes agree.
    ///
    /// # Safety
    ///
    /// `A` is laid out as `[T; D]`: `D` initialized elements of `T`, in index
    /// order. A Rust array of `D` elements is, and so is an array of `R`
    /// arrays of `C` elements, when `R * C` is `D`. The caller checks the
    /// count: for a zero-sized `T`, the size check cannot see it.
    #[allow(unsafe_code)]
    #[inline(always)]
    pub(crate) unsafe fn cast_from<A>(items: A) -> Self {
        const {
            assert!(
                core::mem::size_of::<A>() == core::mem::size_of::<Repr<D, T>>()
                    && core::mem::align_of::<A>() == core::mem::align_of::<Repr<D, T>>(),
                "the items are not laid out as the storage"
            );
        }
        let items = core::mem::ManuallyDrop::new(items);
        // SAFETY: for a static `D`, the storage has the layout of `[T; D]`
        // (`elements_as_slice` in `storage.rs` says why), and the caller
        // promises `A` has it too. `items` is not dropped, so each element
        // moves once.
        let storage = unsafe { core::ptr::read((&*items as *const A).cast::<Repr<D, T>>()) };
        Array { storage }
    }
}

/// Gives the elements in place, as a [`View`] of length `D`, which derefs in
/// turn to a slice.
///
/// A static array stores its elements inline, laid out as `[T; N]`, and its
/// `View` is sized. A labeled one stores them in its `Box<[T]>`, and its
/// `View` is unsized, as `[T]` is. Either way, the elements sit next to each
/// other in memory. So slice methods work on an array, and a `&[T]` parameter
/// takes `&array`.
///
/// Indexing goes through the `View` too: by evidence that the index is less
/// than `D`, or by a part, with no check at run time. See [`ArrayIndex`].
impl<D: Nat, T> core::ops::Deref for Array<D, T> {
    type Target = View<D, T>;

    #[inline(always)]
    fn deref(&self) -> &View<D, T> {
        View::from_elements(D::repr_as_elements(TOKEN, &self.storage))
    }
}

/// Gives the elements in place, as a mutable [`View`].
impl<D: Nat, T> core::ops::DerefMut for Array<D, T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut View<D, T> {
        View::from_elements_mut(D::repr_as_elements_mut(TOKEN, &mut self.storage))
    }
}

/// Iterates over the elements by mutable reference, in index order.
// Zero cost for a static `D`, as for `&Array` below.
impl<'a, D: Nat, T> IntoIterator for &'a mut Array<D, T> {
    type Item = &'a mut T;
    type IntoIter = <&'a mut View<D, T> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        (&mut **self).into_iter()
    }
}

// Zero cost for a static `D`: `View`'s `Iter` checks the end against the
// length, a constant, so the check folds away and a short loop unrolls.
// `tests/zero_cost.rs` checks loops over `U0`, `U1` and `U8` are one block.
impl<'a, D: Nat, T> IntoIterator for &'a Array<D, T> {
    type Item = &'a T;
    type IntoIter = <&'a View<D, T> as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        (&**self).into_iter()
    }
}

// Zero cost: the iterator of `into_fixed_iter`, counted. `tests/zero_cost.rs`
// checks a loop over a static length is one block.
impl<D: Nat, T> IntoIterator for Array<D, T> {
    type Item = T;
    type IntoIter = crate::iter::Counted<IntoIter<D, T>>;

    /// Moves the elements out, in index order.
    #[inline(always)]
    fn into_iter(self) -> Self::IntoIter {
        self.into_fixed_iter().into_iter()
    }
}

/// The elements of an array, moved out, as a
/// [`FixedIterator`](crate::iter::FixedIterator) of count `D`: what
/// [`IntoFixedIterator`] gives for an `Array`.
///
/// It holds the storage and the positions of the first and last elements not
/// yet moved out. The count is the length, so it never checks where the
/// elements end. When it is dropped, it drops the elements not moved out.
pub struct IntoIter<D: Nat, T> {
    // `MaybeUninit`, as in std's `array::IntoIter`: an element moved out is
    // never a `T` again, so moving the iterator copies no invalid `T`.
    // Dropping it drops no element.
    storage: Repr<D, core::mem::MaybeUninit<T>>,
    front: usize,
    back: usize,
    dim: D,
}

impl<D: Nat, T> IntoIter<D, T> {
    /// The first element of the storage. Read again on each call, since
    /// storage held inline moves with the iterator. It borrows the storage
    /// only as `MaybeUninit`s, never as `T`s.
    #[inline(always)]
    fn base(&mut self) -> *mut T {
        D::elements_as_mut_slice(TOKEN, D::repr_as_elements_mut(TOKEN, &mut self.storage))
            .as_mut_ptr()
            .cast::<T>()
    }
}

// Zero cost: each step is one read, with no compare against the end.
// `tests/zero_cost.rs` checks that two arrays moved out are one block.
// SAFETY: `count` is the stored `dim`, the length of the storage. The
// elements from `front` up to `back` are the ones not moved out. Each call
// moves out the one at an end and moves that end inward. The caller makes at
// most `dim` calls in all, so the ends never pass each other.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> crate::iter::FixedIterator for IntoIter<D, T> {
    type Item = T;
    type COUNT = D;

    #[inline(always)]
    fn count(&self) -> D {
        self.dim
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> T {
        let i = self.front;
        self.front = i.wrapping_add(1);
        // SAFETY: `i` is before `back`, so the element there is in the
        // storage and not moved out yet. It is not read again.
        unsafe { self.base().wrapping_add(i).read() }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<D: Nat, T> crate::iter::DoubleEndedFixedIterator for IntoIter<D, T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        self.back = self.back.wrapping_sub(1);
        let i = self.back;
        // SAFETY: as for `next_unchecked`.
        unsafe { self.base().wrapping_add(i).read() }
    }
}

impl<D: Nat, T> Drop for IntoIter<D, T> {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        let (front, back) = (self.front, self.back);
        let rest = core::ptr::slice_from_raw_parts_mut(
            self.base().wrapping_add(front),
            back.wrapping_sub(front),
        );
        // SAFETY: the elements from `front` up to `back` are the ones not
        // moved out, so each is dropped once.
        unsafe { core::ptr::drop_in_place(rest) };
        // Then `storage` is dropped, even if an element's drop panics, as the
        // buffer of a `Vec` is. That frees a box, if there is one, and drops
        // no element.
    }
}

impl<D: Nat, T> Debug for IntoIter<D, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IntoIter")
            .field("dim", &self.dim)
            .finish_non_exhaustive()
    }
}

/// Iterates as an [`Iterator`], through [`Counted`](crate::iter::Counted).
impl<D: Nat, T> IntoIterator for IntoIter<D, T> {
    type Item = T;
    type IntoIter = crate::iter::Counted<Self>;

    fn into_iter(self) -> Self::IntoIter {
        crate::iter::Counted::new(self)
    }
}

/// Moves the elements out, as a
/// [`FixedIterator`](crate::iter::FixedIterator) of count `D`.
impl<D: Nat, T> IntoFixedIterator for Array<D, T> {
    type Item = T;
    type COUNT = D;
    type IntoFixedIter = IntoIter<D, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        let dim = self.dim();
        IntoIter {
            storage: D::repr_into_uninit(TOKEN, self.storage),
            front: 0,
            back: dim.value(),
            dim,
        }
    }
}

/// Iterates over the elements by reference, as [`View::fixed_iter`] does.
impl<'a, D: Nat, T> IntoFixedIterator for &'a Array<D, T> {
    type Item = &'a T;
    type COUNT = D;
    type IntoFixedIter = <&'a View<D, T> as IntoFixedIterator>::IntoFixedIter;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        (&**self).into_fixed_iter()
    }
}

/// Iterates over the elements by mutable reference, as
/// [`View::fixed_iter_mut`] does.
impl<'a, D: Nat, T> IntoFixedIterator for &'a mut Array<D, T> {
    type Item = &'a mut T;
    type COUNT = D;
    type IntoFixedIter = <&'a mut View<D, T> as IntoFixedIterator>::IntoFixedIter;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        (&mut **self).into_fixed_iter()
    }
}

/// Moves the elements out, in index order, counted by the static number of
/// the array's length. For lengths up to 1024: see [`ToStatic`].
// Zero cost: the Rust array becomes an `Array` by a cast, as in `From`.
impl<T, const N: usize> IntoFixedIterator for [T; N]
where
    Const<N>: ToStatic,
{
    type Item = T;
    type COUNT = <Const<N> as ToStatic>::Output;
    type IntoFixedIter = IntoIter<<Const<N> as ToStatic>::Output, T>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        Array::<<Const<N> as ToStatic>::Output, T>::from(self).into_fixed_iter()
    }
}

/// Iterates over the elements by reference, as a [`View`] of the same length
/// does.
impl<'a, T, const N: usize> IntoFixedIterator for &'a [T; N]
where
    Const<N>: ToStatic,
{
    type Item = &'a T;
    type COUNT = <Const<N> as ToStatic>::Output;
    type IntoFixedIter = FixedIter<'a, <Const<N> as ToStatic>::Output, T>;

    #[allow(unsafe_code)]
    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        const { assert!(same_static_number::<N>(), "no static number for the length") }
        // SAFETY: the array holds `N` elements, the value of the count,
        // checked above.
        unsafe { FixedIter::new(self, Default::default()) }
    }
}

/// Iterates over the elements by mutable reference, as a [`View`] of the same
/// length does.
impl<'a, T, const N: usize> IntoFixedIterator for &'a mut [T; N]
where
    Const<N>: ToStatic,
{
    type Item = &'a mut T;
    type COUNT = <Const<N> as ToStatic>::Output;
    type IntoFixedIter = FixedIterMut<'a, <Const<N> as ToStatic>::Output, T>;

    #[allow(unsafe_code)]
    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        const { assert!(same_static_number::<N>(), "no static number for the length") }
        // SAFETY: as for `&[T; N]`.
        unsafe { FixedIterMut::new(self, Default::default()) }
    }
}

/// Whether the static number the table in `build.rs` gives for `N` is `N`.
const fn same_static_number<const N: usize>() -> bool
where
    Const<N>: ToStatic,
{
    <<Const<N> as ToStatic>::Output as Static>::USIZE == N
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
        let storage = dim.repr_try_from_iter(TOKEN, elements).ok_or_else(|| {
            De::Error::custom(format_args!(
                "{len} elements do not match this Array's static length"
            ))
        })?;
        Ok(Array { storage })
    }
}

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
        let (head, tail) = v.into_split_at(U2::default());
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
        let (head, tail) = v.into_split_at(U0::default());
        assert!(head.is_empty());
        assert_eq!(tail, v);

        let (head, tail) = v.into_split_at(U3::default());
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
