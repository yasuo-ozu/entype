//! Iterators whose length is a number.
//!
//! A [`FixedIterator`] yields exactly [`count`](FixedIterator::count) items.
//! The count is a number of type [`COUNT`](FixedIterator::COUNT).
//! [`next_unchecked`](FixedIterator::next_unchecked) returns an item, not an
//! `Option`. It is `unsafe`: you must not call it more times than the count.
//!
//! The adapters keep the count in the type:
//!
//! - [`zip_exact`](FixedIterator::zip_exact) takes only an iterator of the
//!   same count, so it needs no check.
//! - [`indexed`](FixedIterator::indexed) pairs each item
//!   with its index, as a [proof](crate::proof::InRange) that the index is
//!   below the count.
//! - [`chain`](FixedIterator::chain) adds the counts.
//! - [`flatten`](FixedIterator::flatten) multiplies them.
//! - [`collect`](FixedIterator::collect) builds a [`FromFixedIterator`] of
//!   that length, such as an [`Array`].
//! - [`collect_flatten`](FixedIterator::collect_flatten) collects nested
//!   iterators whose inner count is known only at run time.
//!
//! These make a `FixedIterator`:
//!
//! - [`repeat`], [`repeat_with`], [`once`], [`empty`] and [`range`] work like
//!   the functions of the same name in [`core::iter`].
//! - [`indices`] gives each index below a number, as a
//!   [proof](crate::proof::InRange) that it is below that number.
//! - [`indices_in`] is [`range`], with each number as a proof that it lies in
//!   the range.
//! - In a function with `#[entype]`, `entype!(iter v)` turns `v`, an
//!   `IntoIterator` of exact size such as a `Vec`, into a [`LabeledIter`]. Its
//!   count is a new label: the length of `v`.
//!
//! [`IntoFixedIterator`] is to `FixedIterator` what [`IntoIterator`] is to
//! [`Iterator`]. These types implement it:
//!
//! - Every `FixedIterator`.
//! - An [`Array`], which gives its elements.
//! - `&Array` and `&mut Array`, which give references, as
//!   [`fixed_iter`][array-fixed-iter] and
//!   [`fixed_iter_mut`][array-fixed-iter-mut] do.
//!
//! Each type in this module that implements `IntoFixedIterator` also
//! implements `IntoIterator`, through [`Counted`]. So `for` loops work.
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::array::Array;
//! use entype::iter::{FixedIterator, IntoFixedIterator, range};
//! use entype::entype;
//! use entype::algebra::Z;
//!
//! #[entype]
//! fn zip_and_chain() {
//!     let n = entype!({ 3 });
//!     let a: Array<_, _> = range(Z, n).map(|i| i).collect();
//!     let b: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
//!
//!     // Both have length `n`, so the zip needs no check, and the result is an
//!     // array of length `n` again.
//!     let sums: Array<_, _> = a.fixed_iter().zip_exact(b.fixed_iter()).map(|(x, y)| x + y).collect();
//!
//!     // `chain` adds the counts: this one is `n + n` long.
//!     let both: Array<_, _> = a.into_fixed_iter().chain(sums.into_fixed_iter()).collect();
//!     assert_eq!(both.len(), 6);
//!
//!     // A `for` loop goes through `IntoIterator`.
//!     let mut seen = Vec::new();
//!     for x in both.into_fixed_iter().rev() {
//!         seen.push(x);
//!     }
//!     assert_eq!(seen, [22, 11, 0, 2, 1, 0]);
//! }
//! zip_and_chain();
//! # }
//! ```
//!
#![doc = "[array-fixed-iter]: crate::array::View::fixed_iter"]
#![doc = "[array-fixed-iter-mut]: crate::array::View::fixed_iter_mut"]

use crate::algebra::{
    D0, D1, D2, D3, D4, D5, D6, D7, Diff, Inc, Min, NatAdd, NatInc, NatMin, NatMul, NatSub, Prod,
    Sum, U0, U1, Z,
};
use crate::array::Array;
use crate::nat::{Nat, Static};
use crate::proof::{InRange, Within};
use core::iter::FusedIterator;
use core::marker::PhantomData;

// The methods of the `FixedIterator` impls below are `#[inline(always)]`. They
// are small forwarders, but over static storage the iterators nest deeply, and
// with a plain `#[inline]` LLVM leaves calls to them in place. Inlined, the
// counts and checks fold away: `tests/zero_cost.rs` checks that a pipeline
// over static arrays has no calls, branches, panics or stack slots.

/// An iterator that yields exactly [`count`](Self::count) items. The count is
/// a number of type [`COUNT`](Self::COUNT).
///
/// # Safety
///
/// An impl makes three promises:
///
/// - `count` returns the same number every time.
/// - None of the first `count().value()` calls to
///   [`next_unchecked`](Self::next_unchecked) runs out of items. Each call
///   returns an item or panics.
/// - A clone has the same count, and runs out no sooner than the original.
///
/// For a [`DoubleEndedFixedIterator`], the second promise covers the calls to
/// `next_unchecked` and `next_back_unchecked` together.
///
/// The promises hold only while no call has panicked. After a panic, an
/// iterator may have lost count of what is left. For example, an adapter may
/// have taken an item from the iterator it wraps when a closure panicked. So
/// after a call panics, callers must not call either method again.
#[allow(unsafe_code)]
pub unsafe trait FixedIterator {
    /// The type of the items.
    type Item;

    /// The type of the count.
    type COUNT: Nat;

    /// Returns the count: the number of items in total. Calling
    /// `next_unchecked` does not change it.
    fn count(&self) -> Self::COUNT;

    /// Returns `true` if the count is zero.
    fn is_empty(&self) -> bool {
        self.count().value() == 0
    }

    /// Returns the next item.
    ///
    /// # Safety
    ///
    /// - Over the whole life of this iterator, call it at most
    ///   `count().value()` times. For a [`DoubleEndedFixedIterator`], count
    ///   the calls to `next_back_unchecked` too.
    /// - Code that receives a `FixedIterator` by value may call it that many
    ///   times. So after you call `next_unchecked`, do not pass the iterator,
    ///   or a clone made after that, to other code.
    /// - Once a call has panicked, do not call either method again.
    ///
    /// The calls made on an iterator before it is cloned count as calls on
    /// the clone too.
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> Self::Item;

    /// Pairs each item with the item of `other` at the same position, until
    /// the shorter one ends.
    ///
    /// The count is the smaller of the two counts. So this compiles only where
    /// the types show which count is smaller. See [`NatMin`].
    fn zip<J>(self, other: J) -> Zip<Self, J::IntoFixedIter>
    where
        Self: Sized,
        J: IntoFixedIterator,
        Self::COUNT: NatMin<J::COUNT>,
    {
        let other = other.into_fixed_iter();
        let (a, b) = (self.count().value(), other.count().value());
        let both = a.min(b);
        Zip {
            a: self,
            b: other,
            a_extra: a - both,
            b_extra: b - both,
        }
    }

    /// Pairs each item with the item of `other` at the same position. `other`
    /// must have the same count type.
    ///
    /// One count type means one count value, for a static number and for a
    /// labeled number. So no item is left over on either side.
    fn zip_exact<J>(self, other: J) -> ZipExact<Self, J::IntoFixedIter>
    where
        Self: Sized,
        J: IntoFixedIterator<COUNT = Self::COUNT>,
    {
        ZipExact {
            a: self,
            b: other.into_fixed_iter(),
        }
    }

    /// Yields the items of `self`, then those of `other`. The count is the sum
    /// of the two counts.
    fn chain<J>(self, other: J) -> Chain<Self, J::IntoFixedIter>
    where
        Self: Sized,
        J: IntoFixedIterator<Item = Self::Item>,
        Self::COUNT: NatAdd<J::COUNT>,
    {
        let other = other.into_fixed_iter();
        Chain {
            a_left: self.count().value(),
            b_left: other.count().value(),
            a: self,
            b: other,
        }
    }

    /// Calls `f` on each item and yields what `f` returns.
    fn map<B, F>(self, f: F) -> Map<Self, F>
    where
        Self: Sized,
        F: FnMut(Self::Item) -> B,
    {
        Map { iter: self, f }
    }

    /// Maps each item to an [`IntoFixedIterator`] and yields their items in
    /// turn. Each of those must have the same static count `C`. So the count
    /// is `COUNT * C`.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U0, U2, U3, U6};
    /// use entype::array::Array;
    /// use entype::iter::{range, repeat, FixedIterator};
    ///
    /// // 3 items, each turned into 2: `3 * 2` is `6` by type.
    /// let a: Array<U6, usize> =
    ///     range(U0::default(), U3::default()).flat_map(|i| repeat(i, U2::default())).collect();
    /// assert_eq!(a.iter().copied().collect::<Vec<_>>(), [0, 0, 1, 1, 2, 2]);
    /// # }
    /// ```
    #[allow(clippy::type_complexity)] // `Flatten` of the map, and the iterator each item turns into
    #[inline(always)]
    fn flat_map<U, F>(self, f: F) -> Flatten<Map<Self, F>, U::IntoFixedIter>
    where
        Self: Sized,
        F: FnMut(Self::Item) -> U,
        U: IntoFixedIterator,
        U::COUNT: Static,
        Self::COUNT: NatMul<U::COUNT>,
    {
        self.map(f).flatten()
    }

    /// Yields the items of each item in turn. Each item is an
    /// [`IntoFixedIterator`] of the same static count `C`. The count is
    /// `COUNT * C`.
    ///
    /// The inner count must be static. `count` gives the whole count before
    /// any item is taken, and a labeled inner count is not known until then.
    /// For a labeled inner count, use
    /// [`collect_flatten`](Self::collect_flatten).
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U2, U3, U6, Z};
    /// use entype::array::Array;
    /// use entype::iter::{FixedIterator, IntoFixedIterator, range};
    ///
    /// let rows: Array<U2, Array<U3, i32>> = range(Z, <U2>::default()).map(|r| range(Z, <U3>::default()).map(|c| (r * 3 + c) as i32).collect()).collect();
    /// let cells: Array<U6, i32> = rows.into_fixed_iter().flatten().collect();
    /// assert_eq!(cells.iter().copied().collect::<Vec<_>>(), [0, 1, 2, 3, 4, 5]);
    /// # }
    /// ```
    #[allow(clippy::type_complexity)] // the iterator each item turns into
    #[inline(always)]
    fn flatten(self) -> Flatten<Self, <Self::Item as IntoFixedIterator>::IntoFixedIter>
    where
        Self: Sized,
        Self::Item: IntoFixedIterator,
        <Self::Item as IntoFixedIterator>::COUNT: Static,
        Self::COUNT: NatMul<<Self::Item as IntoFixedIterator>::COUNT>,
    {
        let outer_left = self.count().value();
        Flatten {
            outer: self,
            outer_left,
            front: None,
            front_left: 0,
            back: None,
            back_left: 0,
        }
    }

    /// Clones each item, for items that are references.
    fn cloned<'a, T>(self) -> Cloned<Self>
    where
        Self: Sized + FixedIterator<Item = &'a T>,
        T: Clone + 'a,
    {
        Cloned { iter: self }
    }

    /// Copies each item, for items that are references.
    fn copied<'a, T>(self) -> Copied<Self>
    where
        Self: Sized + FixedIterator<Item = &'a T>,
        T: Copy + 'a,
    {
        Copied { iter: self }
    }

    /// Pairs each item with its index.
    fn enumerate(self) -> Enumerate<Self>
    where
        Self: Sized,
    {
        Enumerate {
            front: 0,
            back: self.count().value(),
            iter: self,
        }
    }

    /// Pairs each item with its index, as a proof that the index is below the
    /// count.
    ///
    /// The proof is an [`InRange<U0, usize, COUNT>`](InRange), as
    /// [`position`](Self::position) gives. It holds the index and derefs to
    /// it. Any array of length `COUNT` takes it as an index, with no bounds
    /// check.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::Z;
    /// use entype::array::Array;
    /// use entype::entype;
    /// use entype::iter::{FixedIterator, range};
    ///
    /// #[entype]
    /// fn dot() -> usize {
    ///     let n = entype!({ 3 });
    ///     let a: Array<_, usize> = range(Z, n).map(|i| i + 1).collect();
    ///     let b: Array<_, usize> = range(Z, n).map(|i| i * 10).collect();
    ///     // Each index is below `n`, the length of `b`, so `b[i]` needs no check.
    ///     a.fixed_iter().indexed().map(|(i, x)| x * b[i]).into_iter().sum()
    /// }
    /// assert_eq!(dot(), 1 * 0 + 2 * 10 + 3 * 20);
    /// # }
    /// ```
    fn indexed(self) -> Indexed<Self, Self::COUNT>
    where
        Self: Sized,
    {
        Indexed {
            indices: indices(self.count()),
            iter: self,
        }
    }

    /// Yields the items in reverse order.
    fn rev(self) -> Rev<Self>
    where
        Self: Sized + DoubleEndedFixedIterator,
    {
        Rev { iter: self }
    }

    /// Calls `f` on each item with a state that `f` may change, and yields what
    /// `f` returns.
    ///
    /// Unlike [`Iterator::scan`], `f` returns an item, not an `Option`.
    /// Stopping early would change the count.
    fn scan<St, B, F>(self, initial_state: St, f: F) -> Scan<Self, St, F>
    where
        Self: Sized,
        F: FnMut(&mut St, Self::Item) -> B,
    {
        Scan {
            iter: self,
            state: initial_state,
            f,
        }
    }

    /// Yields the first `n` items. The count is `n`.
    ///
    /// `n` must be evidence that it is at most the count, a
    /// [`Within`]`<U0, COUNT + 1>`. It can be one of these:
    ///
    /// - A number whose type is small enough, such as `m` for a count of
    ///   `m + 3`.
    /// - A proof from [`at_most`](crate::nat::Nat::at_most) or
    ///   [`below`](crate::nat::Nat::below). Then the count is the number of
    ///   the proof.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::{U3, Z};
    /// use entype::array::Array;
    /// use entype::iter::{FixedIterator, IntoFixedIterator, range};
    /// use entype::entype;
    ///
    /// #[entype]
    /// fn take_from_a_sum() {
    ///     let n = entype!({ 2 });
    ///     let a: Array<_, _> = range(Z, n + U3).map(|i| i).collect();
    ///     // `n <= n + 3`, so the first `n` items have count `n`.
    ///     let head: Array<_, _> = a.fixed_iter().take(n).copied().collect();
    ///     assert_eq!(head.dim(), n);
    ///     // And the rest have count `3`.
    ///     let tail: Array<U3, usize> = a.into_fixed_iter().skip(n).collect();
    ///     assert_eq!(tail.iter().copied().collect::<Vec<_>>(), [2, 3, 4]);
    /// }
    /// take_from_a_sum();
    /// # }
    /// ```
    ///
    /// When the types cannot order two labels, a proof can:
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::array::Array;
    /// use entype::algebra::Z;
    /// use entype::iter::{FixedIterator, range};
    /// use entype::entype;
    /// use entype::nat::Nat;
    ///
    /// #[entype]
    /// fn take_a_checked_prefix() {
    ///     let i = entype!({ 2 });
    ///     let n = entype!({ 5 });
    ///     let a: Array<_, _> = range(Z, n).map(|x| x * 10).collect();
    ///     if let Some(p) = i.at_most(n) {
    ///         let head: Array<_, _> = a.fixed_iter().take(p).copied().collect(); // count `i`
    ///         assert_eq!((head.dim(), head.as_slice()), (i, &[0, 10][..]));
    ///     }
    /// }
    /// take_a_checked_prefix();
    /// # }
    /// ```
    fn take<P>(self, n: P) -> Take<Self, P::N>
    where
        Self: Sized,
        Self::COUNT: NatInc,
        P: Within<U0, Inc<Self::COUNT>>,
        P::N: Nat,
    {
        let n = n.n();
        Take {
            // The evidence shows `n <= count`.
            extra: self.count().value() - n.value(),
            iter: self,
            n,
        }
    }

    /// Yields the items after the first `n`. The count is `count - n`.
    ///
    /// Two rules apply to `n`:
    ///
    /// - It is evidence that it is at most the count, as for
    ///   [`take`](Self::take).
    /// - The types must show `count - n`, since the count is
    ///   [`Diff`]`<COUNT, n>`.
    ///
    /// A number whose type is small enough meets both rules. So does an
    /// [`InRange`] from [`InRange::by_types`]. After a check at run time, the
    /// types cannot show `count - n`: they do not write the difference of two
    /// labels.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::array::Array;
    /// use entype::algebra::Z;
    /// use entype::iter::{FixedIterator, IntoFixedIterator, range};
    /// use entype::entype;
    ///
    /// #[entype]
    /// fn skip_a_sum() {
    ///     let m = entype!({ 2 });
    ///     let n = entype!({ 3 });
    ///     let a: Array<_, _> = range(Z, m + n).map(|x| x * 10).collect();
    ///     // `m <= m + n`, so `skip(m)` leaves `n` items: an array of length `n`.
    ///     let tail: Array<_, _> = a.fixed_iter().skip(m).copied().collect();
    ///     assert_eq!((tail.dim(), tail.as_slice()), (n, &[20, 30, 40][..]));
    ///     // `range(m, m + n)` counts `n` the same way, so the two zip.
    ///     let pairs: Array<_, _> = range(m, m + n).zip_exact(tail.into_fixed_iter()).collect();
    ///     assert_eq!(pairs.as_slice()[0], (2, 20));
    /// }
    /// skip_a_sum();
    /// # }
    /// ```
    fn skip<P>(self, n: P) -> Skip<Self, Diff<Self::COUNT, P::N>>
    where
        Self: Sized,
        Self::COUNT: NatInc + NatSub<P::N>,
        P: Within<U0, Inc<Self::COUNT>>,
        P::N: Nat,
    {
        let n = n.n();
        Skip {
            to_skip: n.value(),
            count: self.count() - n,
            iter: self,
        }
    }

    /// Finds the first item for which `pred` returns `true`. Returns its index
    /// as a proof that the index is less than the count, or `None` if no item
    /// matches.
    ///
    /// The proof is an [`InRange<U0, usize, COUNT>`](InRange). It holds the
    /// index and derefs to it. Any array of length `COUNT` takes it as an
    /// index, with no bounds check.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::array::Array;
    /// use entype::algebra::Z;
    /// use entype::iter::{FixedIterator, range};
    /// use entype::entype;
    ///
    /// #[entype]
    /// fn find_a_key() {
    ///     let n = entype!({ 5 });
    ///     let keys: Array<_, _> = range(Z, n).map(|i| i * 10).collect();
    ///     let names: Array<_, _> = range(Z, n).map(|i| ["a", "b", "c", "d", "e"][i]).collect();
    ///     let at = keys.fixed_iter().position(|&k| k == 30).unwrap();
    ///     assert_eq!(*at, 3);
    ///     // Both arrays have length `n`, so the index needs no check.
    ///     assert_eq!(names[at], "d");
    ///     assert!(keys.fixed_iter().position(|&k| k == 31).is_none());
    /// }
    /// find_a_key();
    /// # }
    /// ```
    #[allow(unsafe_code)]
    fn position<F>(mut self, mut pred: F) -> Option<InRange<U0, usize, Self::COUNT>>
    where
        Self: Sized,
        F: FnMut(Self::Item) -> bool,
    {
        let count = self.count();
        for index in 0..count.value() {
            // SAFETY: called once per index below the count.
            if pred(unsafe { self.next_unchecked() }) {
                // Checked: `index` is below the count.
                return Some(InRange::trusted(
                    U0::default(),
                    index,
                    count,
                    index,
                    count.value() - index,
                ));
            }
        }
        None
    }

    /// Collects the items into `C`. `C` is an [`Array`] of length `COUNT`, or
    /// another [`FromFixedIterator`], such as a `Vec`.
    ///
    /// As with [`Iterator::collect`], write the collection type when nothing
    /// else fixes it.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U3, Z};
    /// use entype::array::Array;
    /// use entype::iter::{FixedIterator, range};
    ///
    /// let a: Array<U3, usize> = range(Z, U3::default()).collect();
    /// let v: Vec<usize> = range(Z, U3::default()).map(|i| i * 10).collect();
    /// assert_eq!((a.as_slice(), &*v), (&[0, 1, 2][..], &[0, 10, 20][..]));
    /// # }
    /// ```
    ///
    fn collect<C>(self) -> C
    where
        Self: Sized,
        C: FromFixedIterator<Self::Item, Self::COUNT>,
    {
        C::from_fixed_iter(self)
    }

    /// Collects pairs into two collections: one of the first items, and one of
    /// the second items. Each is a [`FromFixedIterator`] of count `COUNT`.
    ///
    /// ```
    /// # #[cfg(feature = "alloc")] {
    /// use entype::algebra::{U3, Z};
    /// use entype::array::Array;
    /// use entype::iter::{FixedIterator, range};
    ///
    /// let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
    /// let (left, right): (Array<U3, i32>, Vec<i32>) =
    ///     a.fixed_iter().map(|&x| (x, x * 10)).collect_unzip();
    /// assert_eq!(left, a);
    /// assert_eq!(right, [0, 10, 20]);
    /// # }
    /// ```
    fn collect_unzip<A, B, FromA, FromB>(self) -> (FromA, FromB)
    where
        Self: Sized + FixedIterator<Item = (A, B)>,
        Self::COUNT: Nat,
        FromA: FromFixedIterator<A, Self::COUNT>,
        FromB: FromFixedIterator<B, Self::COUNT>,
    {
        // The second items wait in `Option`s next to the first, so nothing is
        // gathered anywhere else: for a static length this allocates nothing.
        let mut pairs: Array<Self::COUNT, (A, Option<B>)> =
            self.map(|(first, second)| (first, Some(second))).collect();
        let seconds = pairs
            .fixed_iter_mut()
            // SAFETY: every second item was put in as `Some`, and each pair is
            // visited once.
            .map(|pair| unsafe { pair.1.take().unwrap_unchecked() })
            .collect();
        let firsts = pairs.into_fixed_iter().map(|(first, _)| first).collect();
        (firsts, seconds)
    }

    /// Collects the items of each item into one collection `Out`. It works like
    /// [`flatten`](Self::flatten) and then [`collect`](Self::collect), but for
    /// any inner count `C`, labeled ones too. The count of `Out` is
    /// `COUNT * C`.
    ///
    /// Each item turns into a [`FixedIterator`] of count `C`. Every number of
    /// type `C` has the same value, so each item yields that many. The type of
    /// a labeled `C` does not hold its value, so the value is read from the
    /// first item. Collecting takes every item anyway, so taking that one
    /// first changes nothing.
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::Z;
    /// use entype::array::Array;
    /// use entype::iter::{FixedIterator, IntoFixedIterator, range};
    /// use entype::nat::Nat;
    /// use entype::entype;
    ///
    /// #[entype]
    /// fn flatten_rows() {
    ///     let n = entype!({ 2 });
    ///     let m = entype!({ 3 });
    ///     // `n` rows of `m`, both known only at run time.
    ///     let rows: Array<_, Array<_, usize>> =
    ///         range(Z, n).map(|r| range(Z, m).map(|c| r * 10 + c).collect()).collect();
    ///     let cells: Array<_, usize> = rows.into_fixed_iter().collect_flatten();
    ///     // Its length is `n * m`, by type.
    ///     assert_eq!(cells.dim().value(), (n * m).value());
    ///     assert_eq!(cells.iter().copied().collect::<Vec<_>>(), [0, 1, 2, 10, 11, 12]);
    /// }
    /// flatten_rows();
    /// # }
    /// ```
    #[allow(unsafe_code, clippy::type_complexity)]
    fn collect_flatten<Out>(self) -> Out
    where
        Self: Sized,
        Self::Item: IntoFixedIterator,
        Self::COUNT: NatMul<<Self::Item as IntoFixedIterator>::COUNT>,
        Out: FromFixedIterator<
                <Self::Item as IntoFixedIterator>::Item,
                Prod<Self::COUNT, <Self::Item as IntoFixedIterator>::COUNT>,
            >,
    {
        let outer = self.count();
        let mut items = Counted::new(self);
        let (current, count) = match items.next() {
            Some(first) => {
                let inner = first.into_fixed_iter();
                let count = outer * inner.count();
                (Some(Counted::new(inner)), count)
            }
            // No item, so no number of type `C` to read. None is needed: every
            // number of type `COUNT` is zero here, so the product is zero too.
            // SAFETY: zero is then the value every number of this type holds.
            None => (None, unsafe {
                <Prod<Self::COUNT, <Self::Item as IntoFixedIterator>::COUNT> as crate::nat::Nat>::from_number_unchecked(0)
            }),
        };
        Out::from_fixed_iter(Flattened {
            items,
            current,
            count,
        })
    }
}

/// The items of each item of `items`, one after another, as `collect_flatten`
/// gives them to the collection. `count` is the count of `items`' first item
/// times the number of items, which is the count of every item.
struct Flattened<O, J, N> {
    items: Counted<O>,
    current: Option<Counted<J>>,
    count: N,
}

// SAFETY: every item turns into a `FixedIterator` of the same count type, so
// each yields as many items as the first, and `count` is that many times the
// number of items. `next_unchecked` takes the next one only when the current
// one is used up, so within `count` calls the items do not run out.
#[allow(unsafe_code)]
unsafe impl<O, N> FixedIterator for Flattened<O, <O::Item as IntoFixedIterator>::IntoFixedIter, N>
where
    O: FixedIterator,
    O::Item: IntoFixedIterator,
    N: Nat,
{
    type Item = <O::Item as IntoFixedIterator>::Item;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        loop {
            if let Some(item) = self.current.as_mut().and_then(Iterator::next) {
                return item;
            }
            // SAFETY: each item yields `C` items, and the caller keeps to the
            // count, `COUNT * C`, so an item is left whenever one is needed.
            let next = unsafe { self.items.next().unwrap_unchecked() };
            self.current = Some(Counted::new(next.into_fixed_iter()));
        }
    }
}

/// A [`FixedIterator`] that can also yield items from the back.
///
/// # Safety
///
/// The rules of [`FixedIterator`] apply to the calls to `next_unchecked` and
/// [`next_back_unchecked`](Self::next_back_unchecked) together.
#[allow(unsafe_code)]
pub unsafe trait DoubleEndedFixedIterator: FixedIterator {
    /// Returns the last item not yet yielded.
    ///
    /// # Safety
    ///
    /// The rules of [`FixedIterator::next_unchecked`] apply. Call
    /// `next_unchecked` and `next_back_unchecked` at most `count().value()`
    /// times in total.
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item;
}

// SAFETY: the box holds the iterator, and each method calls the same method on
// it, so the box makes its promises.
#[cfg(feature = "alloc")]
#[allow(unsafe_code)]
unsafe impl<I: FixedIterator + ?Sized> FixedIterator for alloc::boxed::Box<I> {
    type Item = I::Item;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        (**self).count()
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        // SAFETY: the caller keeps to the count, which is the boxed one.
        unsafe { (**self).next_unchecked() }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[cfg(feature = "alloc")]
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedFixedIterator + ?Sized> DoubleEndedFixedIterator
    for alloc::boxed::Box<I>
{
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        // SAFETY: as for `next_unchecked`.
        unsafe { (**self).next_back_unchecked() }
    }
}

/// A value that turns into a [`FixedIterator`], as an [`IntoIterator`] turns
/// into an [`Iterator`].
///
/// Every `FixedIterator` implements it and turns into itself. The count of the
/// iterator it gives is in its type, as [`COUNT`](Self::COUNT). Rust arrays up
/// to 1024 long and references to them count with the static number of their
/// length, and a pair `(a, b)` gives the items of `a`, then those of `b`.
///
/// This trait is safe to implement. The `FixedIterator` that
/// [`into_fixed_iter`](Self::into_fixed_iter) returns makes the promises.
pub trait IntoFixedIterator: Sized {
    /// The type of the items.
    type Item;
    /// The type of the count.
    type COUNT: Nat;
    /// The iterator this turns into.
    type IntoFixedIter: FixedIterator<Item = Self::Item, COUNT = Self::COUNT>;

    /// Turns this into a `FixedIterator`.
    fn into_fixed_iter(self) -> Self::IntoFixedIter;
}

impl<I: FixedIterator> IntoFixedIterator for I {
    type Item = I::Item;
    type COUNT = I::COUNT;
    type IntoFixedIter = I;

    #[inline(always)]
    fn into_fixed_iter(self) -> I {
        self
    }
}

/// The items of the first, then those of the second, as
/// [`chain`](FixedIterator::chain) gives them. The count is the sum.
impl<A, B> IntoFixedIterator for (A, B)
where
    A: IntoFixedIterator,
    B: IntoFixedIterator<Item = A::Item>,
    A::COUNT: NatAdd<B::COUNT>,
{
    type Item = A::Item;
    type COUNT = Sum<A::COUNT, B::COUNT>;
    type IntoFixedIter = Chain<A::IntoFixedIter, B::IntoFixedIter>;

    #[inline(always)]
    fn into_fixed_iter(self) -> Self::IntoFixedIter {
        self.0.into_fixed_iter().chain(self.1)
    }
}

/// A collection that a [`FixedIterator`] can be collected into, as
/// [`FromIterator`] is for an [`Iterator`]. [`collect`](FixedIterator::collect)
/// builds one.
///
/// `T` is the item type, and `N` is the count. These types implement it:
///
/// - [`Array<N, T>`], for its own length `N`.
/// - With `alloc`: `Vec`, `VecDeque`, `LinkedList`, `BinaryHeap`, `BTreeSet`,
///   `BTreeMap`, `Box<[T]>`, `Rc<[T]>`, `Arc<[T]>` and `String`, for any
///   count.
/// - `Result<C, E>` from items `Result<T, E>`, where `C` takes the `T`s.
///
/// Another [`FromIterator`] type can implement it through [`Counted`]:
///
/// ```
/// use entype::iter::{Counted, FixedIterator, FromFixedIterator};
/// use entype::nat::Nat;
///
/// struct Total(u64);
/// impl FromIterator<u64> for Total {
///     fn from_iter<I: IntoIterator<Item = u64>>(iter: I) -> Self {
///         Total(iter.into_iter().sum())
///     }
/// }
/// impl<N: Nat> FromFixedIterator<u64, N> for Total {
///     fn from_fixed_iter<I: FixedIterator<Item = u64, COUNT = N>>(iter: I) -> Self {
///         Counted::new(iter).collect()
///     }
/// }
/// ```
///
/// There is no blanket impl for every `FromIterator` type. It would conflict
/// with the impl for `Array`, since another crate could make `Array` a
/// `FromIterator`.
///
#[cfg_attr(not(feature = "alloc"), doc = "[`Array<N, T>`]: crate::array")]
pub trait FromFixedIterator<T, N: Nat>: Sized {
    /// Builds the collection from the items of `iter`, in order.
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = N>>(iter: I) -> Self;
}

/// Collects into a boxed array, built in place on the heap.
///
/// A static array stores its elements inline. So collecting a large one into
/// an `Array` builds it on the stack first, and that can overflow the stack.
/// Collecting into a `Box<Array>` writes each element straight to the heap
/// instead.
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::algebra::Z;
/// use entype::array::Array;
/// use entype::iter::{FixedIterator, range};
/// use entype::nat::Static;
///
/// // 8 MiB, more than a thread's stack by default.
/// type N = Static!(1048576);
/// let big: Box<Array<N, u64>> = range(Z, N::default()).map(|i| i as u64).collect();
/// assert_eq!(big.as_slice()[1000], 1000);
/// # }
/// ```
#[cfg(feature = "alloc")]
impl<T, N: Nat> FromFixedIterator<T, N> for alloc::boxed::Box<Array<N, T>> {
    #[allow(unsafe_code)]
    #[inline(always)]
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = N>>(mut iter: I) -> Self {
        let len = iter.count();
        let mut array = alloc::boxed::Box::<Array<N, T>>::new_uninit();
        Array::write_from_fn(
            &mut array,
            len,
            #[inline(always)]
            |_| {
                // SAFETY: `iter` came by value, so `next_unchecked` had not
                // been called on it, and `write_from_fn` calls this once per
                // element: `count()` times.
                unsafe { iter.next_unchecked() }
            },
        );
        // SAFETY: `write_from_fn` initialized it.
        unsafe { array.assume_init() }
    }
}

/// The first error, or `Ok` of the collection when no item is an error, as for
/// [`Result`]'s [`FromIterator`]. It takes no item after the first error.
///
/// `C` must get all `N` items, so they are gathered first, in an
/// `Array<N, Option<T>>`. For a labeled `N`, that needs `alloc`.
impl<T, E, C, N> FromFixedIterator<Result<T, E>, N> for Result<C, E>
where
    C: FromFixedIterator<T, N>,
    N: Nat,
{
    #[allow(unsafe_code)]
    fn from_fixed_iter<I: FixedIterator<Item = Result<T, E>, COUNT = N>>(iter: I) -> Self {
        let mut error = None;
        let items: Array<N, Option<T>> = UntilError {
            iter,
            error: &mut error,
        }
        .collect();
        match error {
            Some(error) => Err(error),
            // SAFETY: with no error, every item was `Ok`, so every one is
            // `Some`.
            None => Ok(items
                .into_fixed_iter()
                .map(|item| unsafe { item.unwrap_unchecked() })
                .collect()),
        }
    }
}

/// The `Ok` items of `iter` as `Some`. From the first error on, `None`, with no
/// more items taken from `iter`; the error goes to `error`.
struct UntilError<'e, I, E> {
    iter: I,
    error: &'e mut Option<E>,
}

#[allow(unsafe_code)]
// SAFETY: the count is that of `iter`, and each call takes at most one item
// from `iter`, so `iter` is called no more often than this is.
unsafe impl<I, T, E> FixedIterator for UntilError<'_, I, E>
where
    I: FixedIterator<Item = Result<T, E>>,
{
    type Item = Option<T>;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Option<T> {
        if self.error.is_some() {
            return None;
        }
        // SAFETY: the caller keeps to the count, which is that of `iter`.
        match unsafe { self.iter.next_unchecked() } {
            Ok(item) => Some(item),
            Err(error) => {
                *self.error = Some(error);
                None
            }
        }
    }
}

impl<T, N: Nat> FromFixedIterator<T, N> for Array<N, T> {
    #[allow(unsafe_code)]
    #[inline(always)]
    fn from_fixed_iter<I: FixedIterator<Item = T, COUNT = N>>(mut iter: I) -> Self {
        let len = iter.count();
        Array::build(
            len,
            #[inline(always)]
            |_| {
                // SAFETY: `iter` came by value, so `next_unchecked` had not
                // been called on it, and `build` calls this once per element:
                // `count()` times.
                unsafe { iter.next_unchecked() }
            },
        )
    }
}

// The collections of `alloc`, through their `FromIterator` impls.
macro_rules! from_fixed_iter_through_from_iter {
    ($($(#[$attr:meta])* [$($params:tt)*] $collection:ty: $item:ty;)*) => {$(
        $(#[$attr])*
        #[cfg(feature = "alloc")]
        impl<$($params)* N: Nat> FromFixedIterator<$item, N> for $collection {
            #[inline]
            fn from_fixed_iter<I: FixedIterator<Item = $item, COUNT = N>>(iter: I) -> Self {
                Counted::new(iter).collect()
            }
        }
    )*};
}

from_fixed_iter_through_from_iter! {
    [T,] alloc::vec::Vec<T>: T;
    [T,] alloc::collections::VecDeque<T>: T;
    [T,] alloc::collections::LinkedList<T>: T;
    [T: Ord,] alloc::collections::BinaryHeap<T>: T;
    [T: Ord,] alloc::collections::BTreeSet<T>: T;
    [K: Ord, V,] alloc::collections::BTreeMap<K, V>: (K, V);
    [T,] alloc::boxed::Box<[T]>: T;
    [T,] alloc::rc::Rc<[T]>: T;
    #[cfg(target_has_atomic = "ptr")]
    [T,] alloc::sync::Arc<[T]>: T;
    [] alloc::string::String: char;
    ['a,] alloc::string::String: &'a char;
    ['a,] alloc::string::String: &'a str;
    [] alloc::string::String: alloc::string::String;
}

/// Wraps a [`FixedIterator`] as an [`Iterator`].
///
/// It calls `next_unchecked` `count` times, then returns `None`. If a call
/// panics and the panic is caught, it returns `None` from then on.
#[derive(Clone, Debug)]
pub struct Counted<I> {
    iter: I,
    left: usize,
}

impl<I: FixedIterator> Counted<I> {
    /// Wraps `iter`. `next_unchecked` must not have been called on `iter`
    /// yet, not even before it was cloned.
    pub fn new(iter: I) -> Self {
        let left = iter.count().value();
        Counted { iter, left }
    }
}

impl<I: FixedIterator> Iterator for Counted<I> {
    type Item = I::Item;

    #[allow(unsafe_code)]
    fn next(&mut self) -> Option<I::Item> {
        let left = self.left.checked_sub(1)?;
        // While the call runs, no item is left: if it panics and the panic is
        // caught, the iterator stays empty and is not called again, since one
        // that panicked part way may have lost count (see `FixedIterator`).
        self.left = 0;
        // SAFETY: `left` started at `count()` on an iterator that had not been
        // advanced, goes down by one per call to either end, and is 0 for
        // good once a call has panicked. A clone copies `left`, and its clone
        // of `iter` runs out no sooner (see `FixedIterator`).
        let item = unsafe { self.iter.next_unchecked() };
        self.left = left;
        Some(item)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl<I: DoubleEndedFixedIterator> DoubleEndedIterator for Counted<I> {
    #[allow(unsafe_code)]
    fn next_back(&mut self) -> Option<I::Item> {
        let left = self.left.checked_sub(1)?;
        // As in `next`: no item is left while the call runs.
        self.left = 0;
        // SAFETY: as for `next`.
        let item = unsafe { self.iter.next_back_unchecked() };
        self.left = left;
        Some(item)
    }
}

impl<I: FixedIterator> ExactSizeIterator for Counted<I> {}

impl<I: FixedIterator> FusedIterator for Counted<I> {}

/// Implements `IntoIterator` through [`Counted`] for a type that is an
/// [`IntoFixedIterator`].
///
/// One impl per type: Rust has no `impl<T: IntoFixedIterator> IntoIterator for
/// T`, since `IntoIterator` is not this crate's trait (E0210).
macro_rules! into_counted {
    ($(impl[$($gen:tt)*] $ty:ty;)*) => {$(
        impl<$($gen)*> IntoIterator for $ty
        where
            $ty: IntoFixedIterator,
        {
            type Item = <$ty as IntoFixedIterator>::Item;
            type IntoIter = Counted<<$ty as IntoFixedIterator>::IntoFixedIter>;

            #[inline(always)]
            fn into_iter(self) -> Self::IntoIter {
                Counted::new(self.into_fixed_iter())
            }
        }
    )*};
}

into_counted! {
    impl[I, N] LabeledIter<I, N>;
    impl[I, N] Rewritten<I, N>;
    impl[A, B] Zip<A, B>;
    impl[A, B] ZipExact<A, B>;
    impl[A, B] Chain<A, B>;
    impl[I, F] Map<I, F>;
    impl[I] Cloned<I>;
    impl[I] Copied<I>;
    impl[I] Enumerate<I>;
    impl[I, N] Indexed<I, N>;
    impl[I] Rev<I>;
    impl[I, St, F] Scan<I, St, F>;
    impl[I, N] Take<I, N>;
    impl[I, N] Skip<I, N>;
    impl[I, J] Flatten<I, J>;
    impl[T, N] Repeat<T, N>;
    impl[F, N] RepeatWith<F, N>;
    impl[T] Once<T>;
    impl[T] Empty<T>;
    impl[N] Range<N>;
    impl[P, B, N] IndicesIn<P, B, N>;
}

/// The [`FixedIterator`] that `entype!(iter v)` makes: the iterator of `v`,
/// with its length as a label.
///
/// The length comes from [`ExactSizeIterator::len`], which may be wrong. So
/// each item is checked: if the iterator runs out before its count,
/// `next_unchecked` panics. Extra items are never yielded from the front, but
/// `next_back_unchecked` takes from the real end, so it yields them first.
#[derive(Clone, Debug)]
pub struct LabeledIter<I, N> {
    iter: I,
    len: N,
}

impl<I: Iterator, N: Nat> LabeledIter<I, N> {
    /// Pairs `iter` with its length `len`, as `entype!(iter v)` does.
    pub(crate) fn new(iter: I, len: N) -> Self {
        LabeledIter { iter, len }
    }
}

// SAFETY: `count` is the stored `len`, and `next_unchecked` returns the
// iterator's next item or panics if there is none.
#[allow(unsafe_code)]
unsafe impl<I: Iterator, N: Nat> FixedIterator for LabeledIter<I, N> {
    type Item = I::Item;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.len
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        self.iter
            .next()
            .expect("the iterator ran out before its count")
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedIterator, N: Nat> DoubleEndedFixedIterator for LabeledIter<I, N> {
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        self.iter
            .next_back()
            .expect("the iterator ran out before its count")
    }
}

/// The iterator that
/// [`Rewrite::fixed_iter`](crate::scope::Rewrite::fixed_iter) returns. It is
/// `I`, with its count as a number of type `N`.
#[derive(Clone, Debug)]
pub struct Rewritten<I, N> {
    iter: I,
    count: N,
}

impl<I: FixedIterator, N: Nat> Rewritten<I, N> {
    /// Gives `iter` the count `count`.
    ///
    /// # Safety
    ///
    /// `count` must hold the value of `iter.count()`.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn new(iter: I, count: N) -> Self {
        debug_assert_eq!(count.value(), iter.count().value());
        Rewritten { iter, count }
    }
}

// SAFETY: `count` holds the value of the inner count, as `new` requires, so
// `next_unchecked` is called on the inner iterator at most that many times.
#[allow(unsafe_code)]
unsafe impl<I: FixedIterator, N: Nat> FixedIterator for Rewritten<I, N> {
    type Item = I::Item;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        // SAFETY: the caller keeps to `N`'s count, which is the inner one.
        unsafe { self.iter.next_unchecked() }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedFixedIterator, N: Nat> DoubleEndedFixedIterator for Rewritten<I, N> {
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        // SAFETY: as for `next_unchecked`.
        unsafe { self.iter.next_back_unchecked() }
    }
}

/// The iterator that [`FixedIterator::zip`] returns.
#[derive(Clone, Debug)]
pub struct Zip<A, B> {
    a: A,
    b: B,
    /// How many items of `a` and `b` lie past the shorter count;
    /// `next_back_unchecked` drops them first.
    a_extra: usize,
    b_extra: usize,
}

// SAFETY: the count is the smaller of the two. Each call to `next_unchecked`
// calls each side's `next_unchecked` once, so neither is called more than its
// own count.
#[allow(unsafe_code)]
unsafe impl<A, B> FixedIterator for Zip<A, B>
where
    A: FixedIterator,
    B: FixedIterator,
    A::COUNT: NatMin<B::COUNT>,
{
    type Item = (A::Item, B::Item);
    type COUNT = Min<A::COUNT, B::COUNT>;

    #[inline(always)]
    fn count(&self) -> Self::COUNT {
        self.a.count().min(self.b.count())
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe { (self.a.next_unchecked(), self.b.next_unchecked()) }
    }
}

// SAFETY: before the first `next_back_unchecked`, the items past the shorter
// count are dropped from the back of the longer side, so each side is called at
// most its own count in all.
#[allow(unsafe_code)]
unsafe impl<A, B> DoubleEndedFixedIterator for Zip<A, B>
where
    A: DoubleEndedFixedIterator,
    B: DoubleEndedFixedIterator,
    A::COUNT: NatMin<B::COUNT>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe {
            while self.a_extra > 0 {
                self.a_extra -= 1;
                self.a.next_back_unchecked();
            }
            while self.b_extra > 0 {
                self.b_extra -= 1;
                self.b.next_back_unchecked();
            }
            (self.a.next_back_unchecked(), self.b.next_back_unchecked())
        }
    }
}

/// The iterator that [`FixedIterator::zip_exact`] returns.
#[derive(Clone, Debug)]
pub struct ZipExact<A, B> {
    a: A,
    b: B,
}

// SAFETY: `a` and `b` have one count type, so one count, which is this one.
// Each call calls each side once.
#[allow(unsafe_code)]
unsafe impl<A, B> FixedIterator for ZipExact<A, B>
where
    A: FixedIterator,
    B: FixedIterator<COUNT = A::COUNT>,
{
    type Item = (A::Item, B::Item);
    type COUNT = A::COUNT;

    #[inline(always)]
    fn count(&self) -> A::COUNT {
        self.a.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe { (self.a.next_unchecked(), self.b.next_unchecked()) }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<A, B> DoubleEndedFixedIterator for ZipExact<A, B>
where
    A: DoubleEndedFixedIterator,
    B: DoubleEndedFixedIterator<COUNT = A::COUNT>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe { (self.a.next_back_unchecked(), self.b.next_back_unchecked()) }
    }
}

/// The iterator that [`FixedIterator::chain`] returns.
#[derive(Clone, Debug)]
pub struct Chain<A, B> {
    a: A,
    b: B,
    /// How many items `a` and `b` have left.
    a_left: usize,
    b_left: usize,
}

// SAFETY: the count is `a`'s plus `b`'s. `a_left` and `b_left` count each
// side's items left, and each call takes from a side that has one.
#[allow(unsafe_code)]
unsafe impl<A, B> FixedIterator for Chain<A, B>
where
    A: FixedIterator,
    B: FixedIterator<Item = A::Item>,
    A::COUNT: NatAdd<B::COUNT>,
{
    type Item = A::Item;
    type COUNT = Sum<A::COUNT, B::COUNT>;

    #[inline(always)]
    fn count(&self) -> Self::COUNT {
        self.a.count() + self.b.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> A::Item {
        // SAFETY: see the impl.
        unsafe {
            if self.a_left > 0 {
                self.a_left -= 1;
                self.a.next_unchecked()
            } else {
                self.b_left -= 1;
                self.b.next_unchecked()
            }
        }
    }
}

// SAFETY: as for `FixedIterator`, taking from `b`'s back first.
#[allow(unsafe_code)]
unsafe impl<A, B> DoubleEndedFixedIterator for Chain<A, B>
where
    A: DoubleEndedFixedIterator,
    B: DoubleEndedFixedIterator<Item = A::Item>,
    A::COUNT: NatAdd<B::COUNT>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> A::Item {
        // SAFETY: see the impl.
        unsafe {
            if self.b_left > 0 {
                self.b_left -= 1;
                self.b.next_back_unchecked()
            } else {
                self.a_left -= 1;
                self.a.next_back_unchecked()
            }
        }
    }
}

/// The iterator that [`FixedIterator::map`] returns.
#[derive(Clone, Debug)]
pub struct Map<I, F> {
    iter: I,
    f: F,
}

// SAFETY: one call calls the inner iterator once, and the count is its count.
#[allow(unsafe_code)]
unsafe impl<B, I, F> FixedIterator for Map<I, F>
where
    I: FixedIterator,
    F: FnMut(I::Item) -> B,
{
    type Item = B;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> B {
        // SAFETY: see the impl.
        (self.f)(unsafe { self.iter.next_unchecked() })
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<B, I, F> DoubleEndedFixedIterator for Map<I, F>
where
    I: DoubleEndedFixedIterator,
    F: FnMut(I::Item) -> B,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> B {
        // SAFETY: see the impl.
        (self.f)(unsafe { self.iter.next_back_unchecked() })
    }
}

/// The iterator that [`FixedIterator::cloned`] returns.
#[derive(Clone, Debug)]
pub struct Cloned<I> {
    iter: I,
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<'a, T, I> FixedIterator for Cloned<I>
where
    T: Clone + 'a,
    I: FixedIterator<Item = &'a T>,
{
    type Item = T;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> T {
        // SAFETY: see the impl.
        unsafe { self.iter.next_unchecked() }.clone()
    }
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<'a, T, I> DoubleEndedFixedIterator for Cloned<I>
where
    T: Clone + 'a,
    I: DoubleEndedFixedIterator<Item = &'a T>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        // SAFETY: see the impl.
        unsafe { self.iter.next_back_unchecked() }.clone()
    }
}

/// The iterator that [`FixedIterator::copied`] returns.
#[derive(Clone, Debug)]
pub struct Copied<I> {
    iter: I,
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<'a, T, I> FixedIterator for Copied<I>
where
    T: Copy + 'a,
    I: FixedIterator<Item = &'a T>,
{
    type Item = T;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> T {
        // SAFETY: see the impl.
        *unsafe { self.iter.next_unchecked() }
    }
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<'a, T, I> DoubleEndedFixedIterator for Copied<I>
where
    T: Copy + 'a,
    I: DoubleEndedFixedIterator<Item = &'a T>,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        // SAFETY: see the impl.
        *unsafe { self.iter.next_back_unchecked() }
    }
}

/// The iterator that [`FixedIterator::enumerate`] returns.
#[derive(Clone, Debug)]
pub struct Enumerate<I> {
    iter: I,
    /// The index of the next item from the front, and one past the next from
    /// the back.
    front: usize,
    back: usize,
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<I: FixedIterator> FixedIterator for Enumerate<I> {
    type Item = (usize, I::Item);
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let index = self.front;
        self.front += 1;
        // SAFETY: see the impl.
        (index, unsafe { self.iter.next_unchecked() })
    }
}

// SAFETY: as for `Map`, from the back.
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedFixedIterator> DoubleEndedFixedIterator for Enumerate<I> {
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back -= 1;
        let index = self.back;
        // SAFETY: see the impl.
        (index, unsafe { self.iter.next_back_unchecked() })
    }
}

/// The iterator that [`FixedIterator::indexed`] returns.
#[derive(Clone, Debug)]
pub struct Indexed<I, N> {
    iter: I,
    indices: Indices<N>,
}

// SAFETY: `indices` has the count of `iter`, so the pair has it too, as for
// `ZipExact`. Each call calls each side once. Each index that `indices` gives
// is below the count, so each proof holds.
#[allow(unsafe_code)]
unsafe impl<I, N> FixedIterator for Indexed<I, N>
where
    I: FixedIterator<COUNT = N>,
    N: Nat,
{
    type Item = (InRange<U0, usize, N>, I::Item);
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe { (self.indices.next_unchecked(), self.iter.next_unchecked()) }
    }
}

// SAFETY: as for `FixedIterator`, from the back.
#[allow(unsafe_code)]
unsafe impl<I, N> DoubleEndedFixedIterator for Indexed<I, N>
where
    I: DoubleEndedFixedIterator<COUNT = N>,
    N: Nat,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        // SAFETY: see the impl.
        unsafe {
            (
                self.indices.next_back_unchecked(),
                self.iter.next_back_unchecked(),
            )
        }
    }
}

/// The iterator that [`FixedIterator::rev`] returns.
#[derive(Clone, Debug)]
pub struct Rev<I> {
    iter: I,
}

// SAFETY: `next_unchecked` is the inner `next_back_unchecked`, which shares its
// budget.
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedFixedIterator> FixedIterator for Rev<I> {
    type Item = I::Item;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe { self.iter.next_back_unchecked() }
    }
}

// SAFETY: as for `FixedIterator`, the other way round.
#[allow(unsafe_code)]
unsafe impl<I: DoubleEndedFixedIterator> DoubleEndedFixedIterator for Rev<I> {
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe { self.iter.next_unchecked() }
    }
}

/// The iterator that [`FixedIterator::scan`] returns.
#[derive(Clone, Debug)]
pub struct Scan<I, St, F> {
    iter: I,
    state: St,
    f: F,
}

// SAFETY: as for `Map`.
#[allow(unsafe_code)]
unsafe impl<B, I, St, F> FixedIterator for Scan<I, St, F>
where
    I: FixedIterator,
    F: FnMut(&mut St, I::Item) -> B,
{
    type Item = B;
    type COUNT = I::COUNT;

    #[inline(always)]
    fn count(&self) -> I::COUNT {
        self.iter.count()
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> B {
        // SAFETY: see the impl.
        let item = unsafe { self.iter.next_unchecked() };
        (self.f)(&mut self.state, item)
    }
}

/// The iterator that [`FixedIterator::take`] returns.
#[derive(Clone, Debug)]
pub struct Take<I, N> {
    iter: I,
    n: N,
    /// How many items lie past the first `n`; `next_back_unchecked` drops them
    /// first.
    extra: usize,
}

// SAFETY: the count `n` is at most the inner count, since `take` was given
// evidence of it through the sealed `Within`, and each call calls the inner
// iterator once.
#[allow(unsafe_code)]
unsafe impl<I, N> FixedIterator for Take<I, N>
where
    I: FixedIterator,
    N: Nat,
{
    type Item = I::Item;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.n
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe { self.iter.next_unchecked() }
    }
}

// SAFETY: before the first `next_back_unchecked`, the items past the first `n`
// are dropped from the back, so the inner iterator is called at most its count.
#[allow(unsafe_code)]
unsafe impl<I, N> DoubleEndedFixedIterator for Take<I, N>
where
    I: DoubleEndedFixedIterator,
    N: Nat,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe {
            while self.extra > 0 {
                self.extra -= 1;
                self.iter.next_back_unchecked();
            }
            self.iter.next_back_unchecked()
        }
    }
}

/// The iterator that [`FixedIterator::skip`] returns. `R` is its count: the
/// inner count minus the items skipped.
#[derive(Clone, Debug)]
pub struct Skip<I, R> {
    iter: I,
    count: R,
    /// How many items `next_unchecked` still has to skip.
    to_skip: usize,
}

// SAFETY: `skip` was given evidence, through the sealed `Within`, that the
// items skipped are at most the inner count, and `count` is the inner count
// minus them. The first `next_unchecked` skips them, so the inner iterator is
// called at most its count.
#[allow(unsafe_code)]
unsafe impl<I, R> FixedIterator for Skip<I, R>
where
    I: FixedIterator,
    R: Nat,
{
    type Item = I::Item;
    type COUNT = R;

    #[inline(always)]
    fn count(&self) -> R {
        self.count
    }

    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe {
            while self.to_skip > 0 {
                self.to_skip -= 1;
                self.iter.next_unchecked();
            }
            self.iter.next_unchecked()
        }
    }
}

// SAFETY: items from the back are never among the first `n`, and the calls
// from both ends stay within the count.
#[allow(unsafe_code)]
unsafe impl<I, R> DoubleEndedFixedIterator for Skip<I, R>
where
    I: DoubleEndedFixedIterator,
    R: Nat,
{
    #[inline(always)]
    #[allow(unsafe_code)]
    unsafe fn next_back_unchecked(&mut self) -> I::Item {
        // SAFETY: see the impl.
        unsafe { self.iter.next_back_unchecked() }
    }
}

// ---------------------------------------------------------------------------
// Sources: `repeat`, `once`, `empty` and `range`
// ---------------------------------------------------------------------------

/// Yields `count` clones of `value`, as a [`FixedIterator`] of count `N`.
///
/// A `FixedIterator` ends, so unlike [`core::iter::repeat`], this takes a
/// count. It is [`core::iter::repeat_n`] with the count in the type.
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::U3;
/// use entype::array::Array;
/// use entype::iter::{repeat, FixedIterator};
///
/// let a: Array<U3, char> = repeat('x', U3::default()).collect();
/// assert_eq!(a.iter().collect::<String>(), "xxx");
/// # }
/// ```
pub fn repeat<T: Clone, N: Nat>(value: T, count: N) -> Repeat<T, N> {
    Repeat { value, count }
}

/// The [`FixedIterator`] that [`repeat`] returns.
#[derive(Clone, Debug)]
pub struct Repeat<T, N> {
    value: T,
    count: N,
}

#[allow(unsafe_code)]
// SAFETY: `count` is the field set once at construction, and every call yields
// a clone, so none runs out.
unsafe impl<T: Clone, N: Nat> FixedIterator for Repeat<T, N> {
    type Item = T;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> T {
        self.value.clone()
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front.
unsafe impl<T: Clone, N: Nat> DoubleEndedFixedIterator for Repeat<T, N> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        self.value.clone()
    }
}

/// Yields `count` items, each from a new call to `f`, as a [`FixedIterator`]
/// of count `N`.
///
/// Like [`repeat`], it takes a count, since a `FixedIterator` ends. Like
/// [`core::iter::repeat_with`], it calls `f` once per item, in order. It
/// yields items only from the front.
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::U4;
/// use entype::array::Array;
/// use entype::iter::{repeat_with, FixedIterator};
///
/// let mut power = 1;
/// let a: Array<U4, u32> = repeat_with(
///     || {
///         power *= 2;
///         power
///     },
///     U4::default(),
/// )
/// .collect();
/// assert_eq!(a.iter().copied().collect::<Vec<_>>(), [2, 4, 8, 16]);
/// # }
/// ```
pub fn repeat_with<T, F: FnMut() -> T, N: Nat>(f: F, count: N) -> RepeatWith<F, N> {
    RepeatWith { f, count }
}

/// The [`FixedIterator`] that [`repeat_with`] returns.
#[derive(Clone)]
pub struct RepeatWith<F, N> {
    f: F,
    count: N,
}

impl<F, N: core::fmt::Debug> core::fmt::Debug for RepeatWith<F, N> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("RepeatWith")
            .field("count", &self.count)
            .finish_non_exhaustive()
    }
}

#[allow(unsafe_code)]
// SAFETY: `count` is the field set once at construction, and every call
// yields what `f` returns, so none runs out.
unsafe impl<T, F: FnMut() -> T, N: Nat> FixedIterator for RepeatWith<F, N> {
    type Item = T;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> T {
        (self.f)()
    }
}

/// Yields one item, as a [`FixedIterator`] of count
/// [`U1`](type@crate::algebra::U1), like [`core::iter::once`].
///
/// ```
/// # #[cfg(feature = "alloc")] {
/// use entype::algebra::{U3, U4, Z};
/// use entype::array::Array;
/// use entype::iter::{once, FixedIterator, IntoFixedIterator, range};
///
/// let a: Array<U3, i32> = range(Z, <U3>::default()).map(|i| i as i32).collect();
/// // `3 + 1` is `4` by type.
/// let b: Array<U4, i32> = a.into_fixed_iter().chain(once(9)).collect();
/// assert_eq!(b.iter().copied().collect::<Vec<_>>(), [0, 1, 2, 9]);
/// # }
/// ```
pub fn once<T>(value: T) -> Once<T> {
    Once { value: Some(value) }
}

/// The [`FixedIterator`] that [`once`] returns.
#[derive(Clone, Debug)]
pub struct Once<T> {
    value: Option<T>,
}

#[allow(unsafe_code)]
// SAFETY: the count is always one, and the value is there until the one call
// takes it.
unsafe impl<T> FixedIterator for Once<T> {
    type Item = T;
    type COUNT = U1;

    #[inline(always)]
    fn count(&self) -> U1 {
        U1::default()
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> T {
        // SAFETY: the caller makes at most one call in all, the count, so the
        // item is still there.
        unsafe { self.value.take().unwrap_unchecked() }
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front; the one item is both first and last.
unsafe impl<T> DoubleEndedFixedIterator for Once<T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        // SAFETY: as for the front.
        unsafe { self.value.take().unwrap_unchecked() }
    }
}

/// Yields no items, as a [`FixedIterator`] of count
/// [`U0`](type@crate::algebra::U0), like [`core::iter::empty`].
pub fn empty<T>() -> Empty<T> {
    Empty(PhantomData)
}

/// The [`FixedIterator`] that [`empty`] returns.
pub struct Empty<T>(PhantomData<fn() -> T>);

impl<T> Clone for Empty<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Empty<T> {}

impl<T> Default for Empty<T> {
    fn default() -> Self {
        empty()
    }
}

impl<T> core::fmt::Debug for Empty<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Empty")
    }
}

#[allow(unsafe_code)]
// SAFETY: the count is zero, so the contract allows no call at all.
unsafe impl<T> FixedIterator for Empty<T> {
    type Item = T;
    type COUNT = U0;

    #[inline(always)]
    fn count(&self) -> U0 {
        U0::default()
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> T {
        unreachable!("an empty FixedIterator has no items")
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front.
unsafe impl<T> DoubleEndedFixedIterator for Empty<T> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> T {
        unreachable!("an empty FixedIterator has no items")
    }
}

/// Yields each `usize` from `start` up to, but not including, `end`. It is a
/// [`FixedIterator`] of count `end - start`.
///
/// Two rules apply to `start`, as for [`skip`](FixedIterator::skip):
///
/// - It is evidence that it is at most `end`.
/// - The types must show `end - start`.
///
/// These meet both rules:
///
/// - `Z`, for any `end`.
/// - A static `start` no larger than a static `end`.
/// - A `start` where `end` is `start` plus something, as in `range(n, n + m)`.
/// - An [`InRange`] from [`InRange::by_types`].
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::algebra::{U2, U5, Z};
/// use entype::array::Array;
/// use entype::iter::{range, FixedIterator, IntoFixedIterator};
/// use entype::entype;
///
/// let r = range(U2::default(), U5::default()); // count `U3`
/// assert_eq!(r.into_iter().collect::<Vec<_>>(), [2, 3, 4]);
///
/// #[entype]
/// fn count_from_n() {
///     let n = entype!({ 2 });
///     let m = entype!({ 3 });
///     // From `n` to `n + m`: `m` items, so it zips with an array of length `m`.
///     let a: Array<_, _> = range(Z, m).map(|i| i * 10).collect();
///     let pairs: Array<_, _> = range(n, n + m).zip_exact(a.into_fixed_iter()).collect();
///     assert_eq!(pairs.iter().copied().collect::<Vec<_>>(), [(2, 0), (3, 10), (4, 20)]);
/// }
/// count_from_n();
/// # }
/// ```
//
// The count is a parameter, `N`, so that the signature has no projection: the
// borrow checker proves `WellFormed` of every input and output of a call whose
// signature normalizing changed, and with labeled numbers those goals mention
// the caller's context.
pub fn range<P, B, N>(start: P, end: B) -> Range<N>
where
    P: RangeStart<B, Count = N>,
{
    let (front, back, count) = start.bounds(end);
    Range { front, back, count }
}

/// A value that can start a [`range`] up to `B`. It is evidence that it is at
/// most `B`, and it gives the count `B - start`.
///
/// - Every number and [`InRange`] that is a [`Within<U0, Inc<B>>`](Within)
///   can start a range.
/// - `Z` can start a range up to any number `B`. The count is then `B`
///   itself. Its impl needs only `B: Nat`, so `range(Z, n)` makes the
///   compiler do no arithmetic on `n`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not show that it is at most `{B}`",
    note = "use a proof `InRange` within those bounds, or a number whose type lies in them"
)]
// Sealed by `Sealed`, and by `ParamSeal` against a `B` of another crate's:
// `range` trusts the count.
pub trait RangeStart<B>: Copy + crate::sealed::Sealed + crate::sealed::ParamSeal<B> {
    /// The type of the count, `B - start`.
    type Count: Nat;
    /// The first number, the end, and the count.
    #[doc(hidden)]
    fn bounds(self, end: B) -> (usize, usize, Self::Count);
}

impl<B: Nat> RangeStart<B> for Z {
    type Count = B;
    #[inline(always)]
    fn bounds(self, end: B) -> (usize, usize, B) {
        (0, end.value(), end)
    }
}

// Every other start: the bounds `range` had before `Z` got its own impl.
macro_rules! range_start {
    ($([$($params:tt)*] $start:ty;)*) => {$(
        #[diagnostic::do_not_recommend]
        impl<$($params)* B> RangeStart<B> for $start
        where
            B: NatInc + NatSub<<$start as crate::proof::Evidence>::N>,
            $start: Within<U0, Inc<B>>,
            <$start as crate::proof::Evidence>::N: Nat,
        {
            type Count = Diff<B, <$start as crate::proof::Evidence>::N>;
            #[inline(always)]
            fn bounds(self, end: B) -> (usize, usize, Self::Count) {
                let start = crate::proof::Evidence::n(self);
                (start.value(), end.value(), end - start)
            }
        }
    )*};
}

range_start! {
    [M,] D0<M>;
    [M,] D1<M>;
    [M,] D2<M>;
    [M,] D3<M>;
    [M,] D4<M>;
    [M,] D5<M>;
    [M,] D6<M>;
    [M,] D7<M>;
    [C, T,] crate::poly::Poly<C, T>;
    [LB, M, UB, DL, DU,] InRange<LB, M, UB, DL, DU>;
}

/// The [`FixedIterator`] that [`range`] returns.
#[derive(Clone, Debug)]
pub struct Range<N> {
    front: usize,
    back: usize,
    count: N,
}

#[allow(unsafe_code)]
// SAFETY: `count` is `end - start`, set once, and the calls to either end
// together yield the numbers from `start` to `end`, of which there are that
// many: `front` and `back` move toward each other by one per call.
unsafe impl<N: Nat> FixedIterator for Range<N> {
    type Item = usize;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> usize {
        let i = self.front;
        self.front += 1;
        i
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front.
unsafe impl<N: Nat> DoubleEndedFixedIterator for Range<N> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> usize {
        self.back -= 1;
        self.back
    }
}

/// Like [`range`], but yields each number as a proof that it lies in the
/// range.
///
/// The proofs have the type [`InRange<P, usize, B>`](InRange): `start <= i <
/// end`. Each holds its number and derefs to it. `start` is a number, with the
/// rules of `range`. An array of length `end` takes these proofs as indices,
/// with no bounds check. [`indices`] is the same from zero.
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::algebra::Z;
/// use entype::array::Array;
/// use entype::entype;
/// use entype::iter::{FixedIterator, indices_in, range};
///
/// #[entype]
/// fn tail_sum() -> usize {
///     let n = entype!({ 2 });
///     let m = entype!({ 3 });
///     let a: Array<_, usize> = range(Z, n + m).map(|i| i * 10).collect();
///     // Each `i` proves `n <= i < n + m`, so `a[i]` needs no check.
///     indices_in(n, n + m).map(|i| a[i]).into_iter().sum()
/// }
/// assert_eq!(tail_sum(), 20 + 30 + 40);
/// # }
/// ```
// The count is a parameter, `N`, as for `range`.
pub fn indices_in<P, B, N>(start: P, end: B) -> IndicesIn<P, B, N>
where
    P: Nat + RangeStart<B, Count = N>,
    B: Nat,
{
    let (front, back, count) = start.bounds(end);
    IndicesIn {
        start,
        end,
        front,
        back,
        count,
    }
}

/// The [`FixedIterator`] that [`indices_in`] returns.
#[derive(Clone, Debug)]
pub struct IndicesIn<P, B, N> {
    start: P,
    end: B,
    front: usize,
    back: usize,
    count: N,
}

impl<P: Nat, B: Nat, N> IndicesIn<P, B, N> {
    /// The proof that `start <= i < end`.
    #[inline(always)]
    fn at(&self, i: usize) -> InRange<P, usize, B> {
        // Checked: the numbers given out are those from `start` up to `end`.
        InRange::trusted(
            self.start,
            i,
            self.end,
            i - self.start.value(),
            self.end.value() - i,
        )
    }
}

#[allow(unsafe_code)]
// SAFETY: as for `Range`, the calls to either end together yield the numbers
// from `start` up to `end`, `count` of them. Each item proves only that its
// number lies in that range, which it does.
unsafe impl<P: Nat, B: Nat, N: Nat> FixedIterator for IndicesIn<P, B, N> {
    type Item = InRange<P, usize, B>;
    type COUNT = N;

    #[inline(always)]
    fn count(&self) -> N {
        self.count
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> Self::Item {
        let i = self.front;
        self.front += 1;
        self.at(i)
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front.
unsafe impl<P: Nat, B: Nat, N: Nat> DoubleEndedFixedIterator for IndicesIn<P, B, N> {
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> Self::Item {
        self.back -= 1;
        self.at(self.back)
    }
}

/// Yields each index below `n`, as a proof that it is below `n`.
///
/// The proofs have the type [`InRange<U0, usize, N>`](InRange). They come in a
/// [`FixedIterator`] of count `N`. Every array of length `N` takes these proofs
/// as indices, with no bounds check. So a loop over them can read and write
/// several arrays of that length.
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::algebra::Z;
/// use entype::array::Array;
/// use entype::iter::{FixedIterator, indices, range};
/// use entype::entype;
///
/// #[entype]
/// fn add_by_indices() {
///     let n = entype!({ 4 });
///     let a: Array<_, u32> = range(Z, n).map(|i| i as u32).collect();
///     let b: Array<_, u32> = range(Z, n).map(|i| 10 * i as u32).collect();
///     let mut out: Array<_, u32> = range(Z, n).map(|_| 0).collect();
///     for i in indices(n) {
///         out[i] = a[i] + b[i]; // no bounds checks
///     }
///     assert_eq!(*out, [0, 11, 22, 33]);
/// }
/// add_by_indices();
/// # }
/// ```
pub fn indices<N: Nat>(n: N) -> Indices<N> {
    indices_in(Z, n)
}

/// The [`FixedIterator`] that [`indices`] returns: an [`IndicesIn`] from zero.
pub type Indices<N> = IndicesIn<Z, N, N>;

// ---------------------------------------------------------------------------
// Flatten
// ---------------------------------------------------------------------------

/// The [`FixedIterator`] that [`flatten`](FixedIterator::flatten) and
/// [`flat_map`](FixedIterator::flat_map) return. `J` is the iterator that each
/// item of `I` turns into.
#[derive(Clone, Debug)]
pub struct Flatten<I, J> {
    outer: I,
    /// Items of `outer` that neither end has taken.
    outer_left: usize,
    front: Option<J>,
    /// Items left in `front`.
    front_left: usize,
    back: Option<J>,
    /// Items left in `back`.
    back_left: usize,
}

#[allow(unsafe_code)]
// SAFETY: the count is `outer.count() * C`, the same every time, and that is
// how many items the inner iterators have together. Each end takes a new
// inner iterator from `outer` while `outer_left` says one is left, and
// otherwise the other end's, so the calls on each inner iterator stay within
// its count `C`, and those on `outer` within its count.
unsafe impl<I, J> FixedIterator for Flatten<I, J>
where
    I: FixedIterator,
    I::Item: IntoFixedIterator<IntoFixedIter = J>,
    J: FixedIterator,
    J::COUNT: Static,
    I::COUNT: NatMul<J::COUNT>,
{
    type Item = J::Item;
    type COUNT = Prod<I::COUNT, J::COUNT>;

    #[inline(always)]
    fn count(&self) -> Self::COUNT {
        self.outer.count() * J::COUNT::default()
    }

    #[inline(always)]
    unsafe fn next_unchecked(&mut self) -> J::Item {
        if self.front_left == 0 {
            if self.outer_left > 0 {
                self.outer_left -= 1;
                // SAFETY: `outer_left` counts the outer items left.
                self.front = Some(unsafe { self.outer.next_unchecked() }.into_fixed_iter());
                self.front_left = J::COUNT::USIZE;
            } else {
                // The rest are in the back's inner iterator.
                self.front = self.back.take();
                self.front_left = core::mem::take(&mut self.back_left);
            }
        }
        self.front_left -= 1;
        // SAFETY: the caller keeps to the count, so an item is left, and the
        // branch above put the iterator that holds it in `front`.
        let inner = unsafe { self.front.as_mut().unwrap_unchecked() };
        // SAFETY: `front_left` counts the items left in `front`.
        unsafe { inner.next_unchecked() }
    }
}

#[allow(unsafe_code)]
// SAFETY: as for the front, with the ends swapped.
unsafe impl<I, J> DoubleEndedFixedIterator for Flatten<I, J>
where
    I: DoubleEndedFixedIterator,
    I::Item: IntoFixedIterator<IntoFixedIter = J>,
    J: DoubleEndedFixedIterator,
    J::COUNT: Static,
    I::COUNT: NatMul<J::COUNT>,
{
    #[inline(always)]
    unsafe fn next_back_unchecked(&mut self) -> J::Item {
        if self.back_left == 0 {
            if self.outer_left > 0 {
                self.outer_left -= 1;
                // SAFETY: `outer_left` counts the outer items left.
                self.back = Some(unsafe { self.outer.next_back_unchecked() }.into_fixed_iter());
                self.back_left = J::COUNT::USIZE;
            } else {
                // The rest are in the front's inner iterator.
                self.back = self.front.take();
                self.back_left = core::mem::take(&mut self.front_left);
            }
        }
        self.back_left -= 1;
        // SAFETY: as for the front, with the ends swapped.
        let inner = unsafe { self.back.as_mut().unwrap_unchecked() };
        // SAFETY: `back_left` counts the items left in `back`.
        unsafe { inner.next_back_unchecked() }
    }
}
