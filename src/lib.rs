// The crate docs are the README, so the two cannot drift apart, and every Rust
// example in it is compiled and run as a doctest.
#![doc = include_str!("../README.md")]
#![no_std]
// `deny`, not `forbid`, so that a few items can allow it: declaring an `unsafe
// fn` or `unsafe trait` is itself `unsafe_code`. They are the `unsafe trait`s
// `Nat` and `Static` and their impls, `Nat::from_number_unchecked` with the
// code that calls it (the operators' impls, the arithmetic traits' default
// methods and the casts of `scope::Rewrite`), the binder constructors in
// `scope::__private` that only the macros call, in `sealed::Backing`, `array`
// and `matrix` the storage code (`repr_dim` and what calls it, writing in
// place, `relength`, indexing by a `Within`), in `proof` the proofs'
// `new_unchecked`, and in `iter` the `unsafe trait`s, their impls,
// `Rewritten::new` and the code that calls `next_unchecked`.
#![deny(unsafe_code)]
#![warn(missing_docs)]
// For the docs-only `const Static<S>` in `nat`. Generic constants are unstable,
// and stable rejects `#![feature]` even under `cfg(doc)` (which doctest runs
// set too), so this also needs `nightly`, which `build.rs` sets on a nightly
// compiler.
#![cfg_attr(all(doc, nightly), feature(generic_const_items))]
#![cfg_attr(all(doc, nightly), allow(incomplete_features))]

#[cfg(feature = "alloc")]
extern crate alloc;

// The `std` feature links `std`, as a crate that has one is expected to; tests
// use it too.
#[cfg(any(test, feature = "std"))]
extern crate std;

pub mod algebra;
pub mod array;
pub mod iter;
// Private: its numerals, digits and `Nat*` traits are re-exported from
// `algebra`.
mod digits;
#[cfg(feature = "alloc")]
pub mod matrix;
pub mod nat;
pub mod poly;
pub mod proof;
pub mod scope;

// The macros name `::entype`; this makes that path work inside the crate too.
#[cfg(feature = "macros")]
extern crate self as entype;

/// Makes labels for run-time numbers in a function.
///
/// Put `#[entype]` on the function. Then `let n = entype!(v);` in a block of
/// its body makes a label from `v`, a `usize`, or from the length of `v`, an
/// iterator of exact size. The label belongs to that block.
/// These labels combine:
///
/// - the labels of a block and the labels of the blocks around it.
/// - the labels a function takes from its caller and its own labels.
///
/// [`scope`] has the rules, with examples. The full reference follows this
/// example.
///
/// ```
/// use entype::entype;
/// use entype::nat::Nat;
///
/// #[entype]
/// fn area(r: usize, c: usize) -> usize {
///     let rows = entype!(r);
///     let cols = entype!(c);
///     let mut total = (rows * cols).value();
///     for extra in [1, 2] {
///         let k = entype!(extra); // a new label in each round, which combines with `rows`
///         total += (rows + k).value();
///     }
///     total
/// }
/// assert_eq!(area(2, 3), 6 + 3 + 4);
/// ```
#[cfg(feature = "macros")]
pub use entype_macros::entype;

/// The traits and the attribute that most code needs:
/// `use entype::prelude::*;`.
///
/// - [`#[entype]`][entype-attr], which makes labels.
/// - [`Nat`](trait@crate::nat::Nat) and
///   [`Static`](trait@crate::nat::Static), the numbers, with `Nat!` and
///   `Static!`. A number's methods check it against bounds at run time and
///   give a proof: `i.below(n)`, `i.at_most(n)`, `i.above(m)` and
///   `i.at_least(m)`.
/// - [`UsizeBounds`](crate::proof::UsizeBounds), the same checks for a plain
///   `usize`, such as an index from outside.
/// - [`NatAdd`](crate::algebra::NatAdd), [`NatSub`](crate::algebra::NatSub),
///   [`NatMul`](crate::algebra::NatMul), [`NatMin`](crate::algebra::NatMin)
///   and [`NatMax`](crate::algebra::NatMax), the bounds for arithmetic in
///   generic code.
/// - [`FixedIterator`](crate::iter::FixedIterator) and
///   [`IntoFixedIterator`](crate::iter::IntoFixedIterator), for iterators
///   whose length is a number.
///
#[cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#[cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
pub mod prelude {
    pub use crate::algebra::{NatAdd, NatMax, NatMin, NatMul, NatSub};
    pub use crate::iter::{FixedIterator, IntoFixedIterator};
    pub use crate::nat::{Nat, Static};
    pub use crate::proof::UsizeBounds;
    #[cfg(feature = "macros")]
    pub use entype_macros::entype;
}

mod sealed {
    pub trait Sealed {}

    /// The elements of a `View` of length `D`, in place.
    pub type Elements<D, T> = <D as Backing>::Elements<T>;

    /// Every method of `Backing` takes one. Its field is private, so other
    /// crates cannot make one.
    pub struct Token(());

    /// The `Token` that this crate passes.
    pub(crate) const TOKEN: Token = Token(());

    /// The seal of `Nat`, and the storage of an `Array`.
    ///
    /// `Nat` has this trait as a supertrait. Only the crate's number types
    /// implement it, one impl each, and other crates cannot name it, so they
    /// cannot implement `Nat`. A bound `N: Nat` still lets them name its items,
    /// as `N::Repr<T>`, but they cannot call its methods without a [`Token`].
    ///
    /// It also picks and builds the storage of an `Array` of that length:
    ///
    /// - A static number stores its elements inline, in a tree of `Halves` and
    ///   `Snoc`, laid out as `[T; N]`.
    /// - A labeled number, a `Poly`, stores them in a `Box<[T]>`. Without
    ///   `alloc`, its storage cannot be built.
    ///
    /// The impls are in `array` (static numbers) and `poly` (labeled numbers).
    #[doc(hidden)]
    pub trait Backing: Sized {
        /// The storage type. It holds exactly this many `T`.
        type Repr<T>: crate::array::Cells<T>;

        /// The elements of a `View` of this length, in place. For a static
        /// number it is the inline storage, so a `View` is sized, laid out as
        /// `[T; N]`, and a reference to it is one pointer. For a labeled
        /// number it is `[T]`, so a `View` is unsized, and a reference to it
        /// holds the length.
        type Elements<T>: ?Sized;

        /// Borrows the elements of `storage`, as the [`Elements`] of a `View`.
        fn repr_as_elements<T>(_: Token, storage: &Self::Repr<T>) -> &Elements<Self, T>;

        /// As `repr_as_elements`, mutably.
        fn repr_as_elements_mut<T>(_: Token, storage: &mut Self::Repr<T>)
        -> &mut Elements<Self, T>;

        /// The [`Elements`] of `dim` elements from `first`: `first` itself for
        /// a static number, and a slice pointer of length `dim` for a labeled
        /// one.
        fn elements_ptr<T>(_: Token, first: *const T, dim: Self) -> *const Elements<Self, T>;

        /// As `elements_ptr`, mutably.
        fn elements_ptr_mut<T>(_: Token, first: *mut T, dim: Self) -> *mut Elements<Self, T>;

        /// Reads back the number of `elements`.
        ///
        /// # Safety
        ///
        /// `elements` must hold a number of this type of elements. From any
        /// others, a labeled number could get a value that its labels do not
        /// have.
        #[allow(unsafe_code)]
        unsafe fn elements_dim<T>(_: Token, elements: &Elements<Self, T>) -> Self;

        /// Returns the elements as a slice, in index order.
        fn elements_as_slice<T>(_: Token, elements: &Elements<Self, T>) -> &[T];

        /// Returns the elements as a mutable slice, in index order.
        fn elements_as_mut_slice<T>(_: Token, elements: &mut Elements<Self, T>) -> &mut [T];

        /// Builds storage of this length. It calls `f` with each index in
        /// `0..value()`, in order.
        fn repr_from_fn<T>(self, _: Token, f: impl FnMut(usize) -> T) -> Self::Repr<T>;

        /// Like `repr_from_fn`, but writes the storage into `dst` and returns a
        /// reference to it there.
        ///
        /// For a static number, each element goes straight to its place in
        /// `dst`. So the whole storage is never on the stack. If `f` panics,
        /// the elements already written are dropped, and `dst` stays
        /// uninitialized.
        fn repr_write_from_fn<T>(
            self,
            _: Token,
            dst: &mut core::mem::MaybeUninit<Self::Repr<T>>,
            f: impl FnMut(usize) -> T,
        ) -> &mut Self::Repr<T> {
            dst.write(self.repr_from_fn(TOKEN, f))
        }

        /// Reads back the number that `storage` was built for.
        ///
        /// # Safety
        ///
        /// `storage` must hold a number of this type of elements, as for
        /// `elements_dim`. From any other storage, a labeled number could get a
        /// value that its labels do not have.
        #[allow(unsafe_code)]
        unsafe fn repr_dim<T>(_: Token, storage: &Self::Repr<T>) -> Self;

        /// The same storage, as it is, with each element in a `MaybeUninit`:
        /// the inline storage read as such, or the same box. Dropping it then
        /// frees a box but drops no element.
        fn repr_into_uninit<T>(
            _: Token,
            storage: Self::Repr<T>,
        ) -> Self::Repr<core::mem::MaybeUninit<T>>;

        /// The storage as std holds it, as it is: for a static number, `Ok`
        /// with the Rust array of its elements, laid out as the storage is;
        /// for a labeled number, `Err` with the boxed slice the storage is.
        ///
        /// # Safety
        ///
        /// For a static number, `N` is its value.
        #[cfg(feature = "alloc")]
        #[allow(unsafe_code)]
        unsafe fn repr_into_std<T, const N: usize>(
            _: Token,
            storage: Self::Repr<T>,
        ) -> Result<[T; N], alloc::boxed::Box<[T]>>;

        /// Moves the elements of `cells` into storage of this length, in
        /// order. For a labeled number, boxed cells are kept as they are, with
        /// their allocation.
        ///
        /// # Safety
        ///
        /// `cells` holds exactly `value()` elements.
        #[allow(unsafe_code)]
        unsafe fn repr_from_cells<T>(
            self,
            _: Token,
            cells: impl crate::array::Cells<T>,
        ) -> Self::Repr<T> {
            let mut items = cells.into_items();
            // SAFETY: one item per element, the caller's promise.
            self.repr_from_fn(TOKEN, |_| unsafe { items.next().unwrap_unchecked() })
        }

        /// Builds storage of this length, with a clone of `value` in every
        /// slot.
        fn repr_repeat<T: Clone>(self, _: Token, value: T) -> Self::Repr<T> {
            self.repr_from_fn(TOKEN, |_| value.clone())
        }

        /// Collects `items` into storage of this length. Returns `None` unless
        /// there are exactly `value()` items.
        #[allow(unsafe_code)]
        fn repr_try_from_iter<T>(
            self,
            _: Token,
            items: impl IntoIterator<Item = T>,
        ) -> Option<Self::Repr<T>>
        where
            Self: Copy,
        {
            use crate::array::Cells;
            let mut items = items.into_iter();
            // Staged through `Option<T>` in storage of this length, so a short
            // iterator is detectable, and a static one allocates nothing.
            let mut staged: Self::Repr<Option<T>> = self.repr_from_fn(TOKEN, |_| items.next());
            if items.next().is_some() || staged.iter_mut().any(|slot| slot.is_none()) {
                return None;
            }
            let mut slots = staged.iter_mut();
            // SAFETY: checked above: one slot per element, and each is `Some`.
            Some(self.repr_from_fn(TOKEN, |_| unsafe {
                slots.next().and_then(Option::take).unwrap_unchecked()
            }))
        }
    }

    /// The seal of `proof::Side` and `scope::SideSubst`: every number,
    /// `usize` and `Inf`. A bound `N: Nat` gives it, with or without
    /// `alloc`.
    pub trait ProofSeal {}
    impl<N: crate::nat::Nat> ProofSeal for N {}
    impl ProofSeal for usize {}
    impl ProofSeal for crate::algebra::Inf {}

    /// The seal of `algebra::NatAdd`, `algebra::NatCmp` and
    /// `iter::RangeStart` on their type parameter `R`, which must be a
    /// `ProofSeal`. Other crates have no such type of their own, so the
    /// orphan rules leave them no impl of those traits. A bound such as
    /// `N: NatCmp<M>` gives `N: ParamSeal<M>`.
    pub trait ParamSeal<R> {}
    impl<S: ?Sized, R: ProofSeal> ParamSeal<R> for S {}

    /// The seal of `proof::Within<LB, UB>`: `LB` and `UB` must be
    /// `ProofSeal`s, as for `ParamSeal`. The impls are in `proof`.
    pub trait WithinSeal<LB, UB> {}
}
