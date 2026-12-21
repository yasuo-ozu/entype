//! The traits and macros for numbers.
//!
//! A number is one of two kinds:
//!
//! - A static number is known at compile time. Its type implements
//!   [`Static`](trait@Static).
//! - A labeled number is known only at run time. Its type is a
//!   [`Poly`](struct@crate::poly::Poly).
//!
//! [`Nat`](trait@Nat) covers both kinds.
//!
//! Every labeled number is built from labels. [`entype!`][entype-attr] makes a
//! label, and arithmetic on labels gives a polynomial in them. The trait
//! [`Label`] covers the type of one label.
//! [`if_equal`](crate::scope::if_equal) needs it for the label it replaces.
//!
//! You never write the type of a labeled number. Generic code takes numbers
//! as type parameters, as `N: Nat`. You write a static number as `U3`, or as
//! [`Static!(n)`][static-macro].
//!
//! Two names here stand for more than one thing:
//!
//! - `Static` is the trait, the macro [`Static!(n)`][static-macro], and the
//!   constant `Static::<S>`. The constant is described
//!   [below](#the-static-constant).
//! - `Nat` is the trait and the macro [`Nat!`][nat-macro]. The macro writes
//!   the type of an expression over numbers, such as `Nat!(N + 2 * M)`.
//!
//! The two macros need the `macros` feature.
//!
//! The arithmetic on numbers is in [`algebra`](crate::algebra).
//!
//! # The `Static` constant
//!
//! `Static::<S>` is a constant for the static number `S`. It dereferences to
//! the one value of `S`, and method calls go through to that value:
//!
//! ```
//! use entype::algebra::{NatMax, U3, U4, U7};
//! use entype::nat::{Nat, Static};
//!
//! let seven: U7 = *Static::<U3> + *Static::<U4>;
//! assert_eq!(seven.value(), 7);
//! let _: U4 = Static::<U3>.max(*Static::<U4>);
//! ```
//!
//! Its type has no public name. So bind it with `let`, or dereference it.
//! Generic code over `S: Static` uses it to get a value of `S`. `U0` to `U64`
//! do not need it: each of them is a constant already, as in `U3 + U4`.
//!
#![cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#![cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
#![cfg_attr(feature = "macros", doc = "[static-macro]: macro@Static")]
#![cfg_attr(not(feature = "macros"), doc = "[static-macro]: crate#features")]
#![cfg_attr(feature = "macros", doc = "[nat-macro]: macro@Nat")]
#![cfg_attr(not(feature = "macros"), doc = "[nat-macro]: crate#features")]

use crate::algebra::form::Form;
use crate::algebra::{Inc, Inf, NatInc, U0};
use crate::proof::{InRange, Side};
use crate::sealed;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::ops::Deref;

/// A number: a static number or a labeled number.
///
/// Generic code over numbers uses this trait as a bound, as in `N: Nat`.
///
/// - A static number takes no space.
/// - A labeled number, a [`Poly`](struct@crate::poly::Poly), stores a `usize`.
///
/// A number prints as its value. It compares by value with any number, of any
/// type, and with a `usize` on its right, as in `a < b`, `n == 5` or `n < 5`.
/// `*n` is its value as a `usize`. In generic code where only `N: Nat` is
/// known, compare that value, as in `*n == 5`.
/// [`NatCmp`](crate::algebra::NatCmp) compares two numbers in the types.
///
/// The trait is sealed. Only static numbers and
/// [`Poly`](struct@crate::poly::Poly) implement it, and no other crate can add
/// a kind of number. Code that skips checks relies on these promises:
///
/// - Every number of one type holds the same value.
/// - What [`NatCmp`](crate::algebra::NatCmp) proves in the types is true.
/// - An array whose length has the type of a number holds that many elements.
///
/// It also relies on the safety rules below.
///
/// # Safety
///
/// The operators `+`, `-` and `*` compute the value of the result, and build
/// the output type from it with no check, through `from_number_unchecked`.
/// These operators are the impls of `core::ops::{Add, Sub, Mul}` with a number
/// on each side. The default methods of the other arithmetic traits, such as
/// [`NatInc::inc`], do the same. So an impl of `Nat` promises these:
///
/// - Take each such operator impl, and each impl of
///   [`NatInc`], [`NatMin`](crate::algebra::NatMin),
///   [`NatMax`](crate::algebra::NatMax),
///   [`NatDivCeil`](crate::algebra::NatDivCeil) or
///   [`NatBytes`](crate::algebra::NatBytes), with this type on one side and a
///   number on the other. Its output type must be one that the result can
///   have:
///   - A static output must be the value of the result.
///   - A labeled output, a [`Poly`](struct@crate::poly::Poly), must agree with
///     every other number of that type.
/// - [`value`](Nat::value) returns the value of the number.
///
/// Every number type belongs to this crate, and none is fundamental. The
/// trait's supertrait `Backing` is private and has one impl per number type, so
/// no other crate can add a number type. So by the orphan rule, only this crate
/// can write an operator impl with a number on each side. Another crate may
/// implement `Add<TheirType>` for a number, but this crate never trusts the
/// `Output` of such an impl. Code that trusts an `Output`, for the length of an
/// array or for a value it builds with no check, bounds on
/// [`NatAdd`](crate::algebra::NatAdd), [`NatSub`](crate::algebra::NatSub) or
/// [`NatMul`](crate::algebra::NatMul). These need both sides to be numbers.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a number",
    label = "not a number",
    note = "a number is a static one such as `U3`, or a labeled one, which `entype!` gives"
)]
// Sealed by `sealed::Backing`, which only the crate's number types implement,
// one impl each; with `alloc` it also holds the storage of an `Array`.
// There is no `sealed::Sealed` here: a bound `N: Nat` then copies one
// supertrait fewer into each function.
#[allow(unsafe_code)]
pub unsafe trait Nat:
    sealed::Backing + Copy + Debug + Display + Hash + Deref<Target = usize>
{
    /// The value of the number if its type fixes it, as for a static number.
    /// Otherwise `None`.
    const STATIC: Option<usize>;

    /// Returns the number as a `usize`: the value its `Deref` gives.
    #[inline]
    fn value(self) -> usize {
        *self
    }

    /// Checks `self < ub` at run time. Returns a proof of `0 <= self < ub`,
    /// or `None` if `self >= ub`.
    ///
    /// `ub` is a number or a `usize`. The proof is an
    /// [`InRange<U0, Self, B>`](InRange). On a proof,
    /// [`InRange::below`] sets the upper bound and keeps the lower one.
    ///
    /// ```
    /// # #[cfg(feature = "macros")] {
    /// use entype::algebra::{U1, U2};
    /// use entype::prelude::*;
    ///
    /// #[entype]
    /// fn check_below() {
    ///     let i = entype!({ 2 });
    ///     let n = entype!({ 5 });
    ///     assert!(i.below(n).is_some());
    ///     assert!(n.below(i).is_none());
    ///     // A label and a sum with it: `i < i + 1` is checked like any other.
    ///     let p = i.below(i + U1).unwrap();
    ///     assert_eq!((*p, p.du()), (i, 1));
    ///     // From a proof that `2 <= i`, to `2 <= i < n`.
    ///     let q = i.at_least(U2).unwrap().below(n).unwrap();
    ///     assert_eq!((q.lb(), *q, q.ub()), (U2, i, n));
    /// }
    /// check_below();
    /// # }
    /// ```
    fn below<B: Side>(self, ub: B) -> Option<InRange<U0, Self, B>> {
        InRange::of(self).below(ub)
    }

    /// Checks `self <= b` at run time. Returns a proof of
    /// `0 <= self < b + 1`, or `None` if `self > b`.
    ///
    /// Works like [`below`](Self::below), but the proof's upper bound is
    /// `b + 1`. So `b` must be a number, not a `usize`.
    fn at_most<B: NatInc>(self, b: B) -> Option<InRange<U0, Self, Inc<B>>> {
        InRange::of(self).at_most(b)
    }

    /// Checks `self >= lb` at run time. Returns a proof of `lb <= self`, or
    /// `None` if `self < lb`.
    ///
    /// `lb` is a number or a `usize`. The proof is an
    /// [`InRange<L, Self, Inf, usize, Inf>`](InRange). [`Inf`] means that it
    /// has no upper bound. On a proof, [`InRange::at_least`] sets the lower
    /// bound and keeps the upper one.
    ///
    /// ```
    /// # #[cfg(feature = "macros")] {
    /// use entype::algebra::{Inf, U1};
    /// use entype::prelude::*;
    ///
    /// #[entype]
    /// fn check_at_least() {
    ///     let i = entype!({ 3 });
    ///     let m = entype!({ 3 });
    ///     let p = i.at_least(m).unwrap(); // i >= m
    ///     assert_eq!((p.lb(), *p, p.ub(), p.dl()), (m, i, Inf, 0));
    ///     assert!(i.above(m).is_none());
    ///     assert!(i.above(U1).is_some());
    /// }
    /// check_at_least();
    /// # }
    /// ```
    ///
    /// Two checks bound a number on both sides, in either order, and give the
    /// same proof:
    ///
    /// ```
    /// # #[cfg(all(feature = "alloc", feature = "macros"))] {
    /// use entype::algebra::{U1, Z};
    /// use entype::array::Array;
    /// use entype::iter::range;
    /// use entype::prelude::*;
    ///
    /// #[entype]
    /// fn narrow_both_sides() {
    ///     let i = entype!({ 3 });
    ///     let n = entype!({ 5 });
    ///     // `1 <= i <= n`
    ///     let p = i.at_most(n).and_then(|p| p.at_least(U1)).unwrap();
    ///     assert_eq!(format!("{p:?}"), "InRange { lb: U1, n: Poly(3), ub: Poly(6), dl: 2, du: 3 }");
    ///     let q = i.at_least(U1).and_then(|q| q.at_most(n)).unwrap();
    ///     assert_eq!((p.lb(), *p, p.ub(), p.dl(), p.du()), (q.lb(), *q, q.ub(), q.dl(), q.du()));
    ///     // `i < n + 1`: an index into an array of length `n + 1`, with no check.
    ///     let a: Array<_, usize> = range(Z, n + U1).map(|x| x * 10).collect();
    ///     assert_eq!(a[p], 30);
    /// }
    /// narrow_both_sides();
    /// # }
    /// ```
    fn at_least<L: Side>(self, lb: L) -> Option<InRange<L, Self, Inf, usize, Inf>> {
        InRange::of(self).at_least(lb)
    }

    /// Checks `self > lb` at run time. Returns a proof of `lb + 1 <= self`,
    /// or `None` if `self <= lb`.
    ///
    /// Works like [`at_least`](Self::at_least), but the proof's lower bound
    /// is `lb + 1`. So `lb` must be a number, not a `usize`.
    fn above<L: NatInc>(self, lb: L) -> Option<InRange<Inc<L>, Self, Inf, usize, Inf>> {
        InRange::of(self).above(lb)
    }

    /// The number of this type holding `n`, with no check. Not for use
    /// outside this crate.
    ///
    /// # Safety
    ///
    /// `n` must be a value this type may hold. For a static number that is
    /// its own value. For a labeled number, a
    /// [`Poly`](struct@crate::poly::Poly), it is the value every other number
    /// of this type holds.
    // On `Nat` rather than a trait of its own, so that a bound `N: Nat` is
    // enough to build an `N`, with no second bound for each result. It is
    // `unsafe`, so safe code cannot call it; code that does takes on the
    // promise above.
    #[doc(hidden)]
    #[allow(unsafe_code)]
    unsafe fn from_number_unchecked(n: usize) -> Self;
}

/// A static number: a number known at compile time.
///
/// The trait is sealed. Only the base-eight numbers built from
/// [`Z`](crate::algebra::Z) and the digits [`D0`](crate::algebra::D0) to
/// [`D7`](crate::algebra::D7) implement it. For the constant `Static::<S>`,
/// see [the `Static` constant](crate::nat#the-static-constant).
///
/// # Safety
///
/// Only this crate implements this trait. An impl promises that `USIZE` is the
/// number that the type stands for. The [`Nat`](trait@Nat) impl for static
/// numbers relies on this, and so does the arithmetic built on it.
// `Nat` is implemented for static numbers through `Static`, so a type that is
// no number at all can fail here first; some compilers report this trait
// rather than `Nat`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a static number",
    label = "not a static number",
    note = "static numbers are `U0`, `U1`, `U2`, ...; a labeled number, a `Poly`, is known only at run time"
)]
#[allow(unsafe_code)]
pub unsafe trait Static:
    Nat + Copy + Default + Debug + Display + Hash + Deref<Target = usize> + 'static
{
    /// The value of the number as a `usize`.
    const USIZE: usize;

    /// The one value of this type, as a `'static` reference. The constant
    /// `Static::<S>` dereferences to it.
    const REF: &'static Self;

    /// The list `L` with `Self` zeros in front. The form of the label with
    /// index `Self` puts its 1 after this many zeros. Not for use outside
    /// this crate.
    #[doc(hidden)]
    type Zeros<L: Form>: Form;
}

/// The length `N` of a Rust array, as a type: [`ToStatic`] turns it into the
/// static number of that value. A Rust array counts with that number as a
/// [`FixedIterator`](crate::iter::FixedIterator).
pub struct Const<const N: usize>;

/// The static number whose value is `N`, for a [`Const<N>`]. It is defined for
/// `N` up to 1024, as in typenum.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no static number",
    label = "longer than 1024",
    note = "Rust arrays up to 1024 long have a static number; for a longer one, use `Array` with `Static!`"
)]
pub trait ToStatic {
    /// The static number.
    type Output: Static;
}

// `impl ToStatic for Const<N>` for each `N` up to 1024, from `build.rs`.
include!(concat!(env!("OUT_DIR"), "/const_numbers.rs"));

mod value {
    use super::Static;
    use core::marker::PhantomData;

    // The type of the constant `Static::<S>`. Declared `pub` so that its
    // variant can be re-exported, but only reachable through this private
    // module, so the type itself has no public name.
    //
    // A generic `const Static<S>` would say this directly, but generic
    // constants are unstable. A unit variant of a generic enum is a constant
    // that takes type arguments on stable.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub enum StaticValue<S: Static> {
        /// `S`, as a constant.
        Static,
        /// Never built; it only exists to use `S`.
        #[doc(hidden)]
        __Uninhabited(core::convert::Infallible, PhantomData<S>),
    }

    impl<S: Static> core::ops::Deref for StaticValue<S> {
        type Target = S;

        fn deref(&self) -> &S {
            S::REF
        }
    }

    /// Holds only the variant, so the glob below imports nothing else.
    pub mod only_static {
        #[doc(hidden)]
        pub use super::StaticValue::Static;
    }
}

// A glob, so that the trait above shadows the variant in the type namespace
// instead of colliding with it, and the variant is the only `Static` there is
// as a value. Hidden: rustdoc can only render it as a bare re-export line; the
// constant is described in this module's docs instead.
#[doc(hidden)]
pub use value::only_static::*;

// A docs-only stand-in for the constant, shadowing the glob import above in the
// value namespace. Generic constant syntax is rejected when parsed, even under
// a false `cfg`, so the item sits in a macro body, which is parsed only when
// used.
#[cfg(all(doc, nightly))]
macro_rules! static_constant_for_docs {
    () => {
        /// The static number `S`, as a constant. See
        /// [the `Static` constant](crate::nat#the-static-constant).
        ///
        /// This generic constant exists only in the docs, because stable Rust
        /// has no generic constants. In code, `Static::<S>` is a unit variant
        /// of an enum. Its type has no public name. So bind it with `let`, or
        /// dereference it.
        pub const Static<S: Static>: value::StaticValue<S> = value::StaticValue::Static;
    };
}
#[cfg(all(doc, nightly))]
static_constant_for_docs!();

// The type of one label is the crate's own: code outside it takes numbers as
// type parameters, and names a label of a `#[entype]` function only in the
// attribute's arguments, by the name its `entype!(NAME @ ..)` gives, which the
// attribute spells out. `Label` below is the public bound for one label.
pub(crate) use __private::Dynamic;

/// The type of one label, as [`entype!`][entype-attr] makes it.
///
/// A label is a run-time number with a type of its own. In one run of its
/// block, every number of that type holds the same value. Arithmetic that
/// leaves one label gives back the type of that label: `a + 0`, `(a + b) - b`
/// and `1 * a` all have the type of `a`. These are not one label:
///
/// - a sum, a multiple or a product of labels.
/// - a static number.
///
/// [`if_equal`](crate::scope::if_equal) takes the label it replaces as a
/// `Label`. It finds the label in the types of other numbers by the label's
/// context and index, and replaces it there. This is sound because every
/// number of the label's type holds the value that `if_equal` checked.
/// Generic code that passes a label on to `if_equal` uses `Label` as a bound:
///
/// ```
/// # #[cfg(feature = "macros")] {
/// use entype::entype;
/// use entype::nat::{Label, Nat};
/// use entype::scope::if_equal;
///
/// /// Whether the label `b` holds the value of `a`.
/// fn holds<A: Nat, B: Label>(a: A, b: B) -> bool {
///     if_equal(a, b, |_| ()).is_some()
/// }
///
/// #[entype]
/// fn check(x: usize, y: usize) -> bool {
///     let a = entype!(x);
///     let b = entype!(y);
///     holds(a + a, b) // `a + a` can be any number, but `b` must be one label
/// }
/// assert!(check(2, 4));
/// assert!(!check(2, 5));
/// # }
/// ```
///
/// A sum of labels is not one label:
///
/// ```compile_fail
/// use entype::entype;
/// use entype::nat::Label;
///
/// fn one<B: Label>(_: B) {}
///
/// #[entype]
/// fn f(x: usize) {
///     let a = entype!(x);
///     one(a + a); // error: `a + a` is not one label
/// }
/// ```
///
/// The trait is sealed. It needs [`Nat`](trait@Nat), so only the types of the
/// crate's labels implement it.
///
#[cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#[cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not one label",
    label = "not one label",
    note = "a label is a number that `entype!` gives: one label alone, not a sum, a product or a multiple of labels"
)]
pub trait Label: Nat {
    /// The context of the label, a `Ctx<'h, K>`. `'h`
    /// stands for one run of the label's block, and `K` is the block's key.
    type Cx;
    /// The index of the label in its context, as a static number. It is `U0`
    /// for the first label of the block, `U1` for the next, and so on.
    type Ix: Static;
}

impl<Cx, T: crate::algebra::form::LabelIndex> Label for crate::poly::Poly<Cx, T> {
    type Cx = Cx;
    type Ix = <T as crate::algebra::form::LabelIndex>::Ix;
}

// One impl per head, `Z` and each digit, rather than one for every `N: Static`:
// a blanket impl's header matches a `Poly` too, and with two impls that match,
// the compiler evaluates both against each new context type before it picks
// the one for `Poly`. `Static: Nat` keeps `N: Static` enough for generic code.
//
// SAFETY: `value`, through `Deref`, returns `USIZE`, which `Static`'s contract
// makes this number's value. The arithmetic impls with a static operand are
// this crate's; each picks its output from the operands' types, so it may hold
// the result. A static number is already a name: `U5` denotes five and nothing
// else, so it is already as good as a label without anyone claiming anything.
macro_rules! nat_for_static {
    ($([$($params:tt)*] $head:ty;)*) => {$(
        // `do_not_recommend`: "`bool` is not a number" does not go on to list
        // the digit types, which are no help to a user.
        #[allow(unsafe_code)]
        #[diagnostic::do_not_recommend]
        unsafe impl<$($params)*> Nat for $head
        where
            $head: Static,
        {
            const STATIC: Option<usize> = Some(<$head as Static>::USIZE);

            #[allow(unsafe_code)]
            unsafe fn from_number_unchecked(n: usize) -> Self {
                debug_assert_eq!(
                    n,
                    <$head as Static>::USIZE,
                    "the type-level result disagrees with the values"
                );
                Self::default()
            }
        }
    )*};
}

nat_for_static! {
    [] crate::algebra::Z;
    [M] crate::algebra::D0<M>;
    [M] crate::algebra::D1<M>;
    [M] crate::algebra::D2<M>;
    [M] crate::algebra::D3<M>;
    [M] crate::algebra::D4<M>;
    [M] crate::algebra::D5<M>;
    [M] crate::algebra::D6<M>;
    [M] crate::algebra::D7<M>;
}

// ---------------------------------------------------------------------------
// `Static!` and `Nat!`
// ---------------------------------------------------------------------------
//
// Both write types that a bound on a type parameter can hold, if they can.
// rustc works out the bounds that `NatAdd` implies (the sum is a number)
// against the bounds as written. So a bound fails if it holds an operation
// that rustc can work out from constants, as `N: NatAdd<Sum<U1, U2>>` does
// (see `algebra`'s docs). The macros call `static_type!` and `nat_type!` of
// `entype-macros`, which work out every part made only of integers, and write
// it as its digits, `Dk<..>` around `Z`. So both exist only with the `macros`
// feature.
//
// The expansion runs in the caller's crate. So the macros pass this crate's
// path, `$crate`, to the macro they call, and the items they name are public
// but hidden, in `__private` below. The macros are exported at the crate
// root under hidden names; `Static` and `Nat` here are their public names.

/// Items that `Static!` and `Nat!` expand to, the traits that `Static` names,
/// and the type of one label. Not public API.
#[doc(hidden)]
pub mod __private {
    use crate::poly::Poly;

    /// One label: the [`Poly`] that is the label with the index `Ix` of the
    /// context `Cx`, with coefficient 1 and no constant. Arithmetic that leaves
    /// one label gives exactly this type: `a + 0`, `(a + b) - b` and `1 * a`
    /// are all `a`'s type. The crate's own: outside it, nothing names it.
    /// `#[entype]` writes the type of a label its arguments name (`N + K` for
    /// `entype!(K @ v)`) with the form spelled out in [`CCons`] and [`CNil`],
    /// since rustc does not work out `<Ix as Linear>::Form` inside such a
    /// bound.
    pub type Dynamic<Cx, Ix> = Poly<Cx, <Ix as Linear>::Form>;

    // What `Dynamic` and `Static` name, re-exported so that the items that
    // name them may: the form of a label, and the traits on forms.
    pub use crate::algebra::form::{Form, Linear};

    // The lists a label's form is written with, so that `#[entype]` can spell
    // the type of a label a bound names (see `Dynamic`).
    pub use crate::algebra::form::{CCons, CNil};

    // What `Static!` and `Nat!` call, with this crate's path first: the proc
    // macros, which work out the integers.
    #[cfg(feature = "macros")]
    pub use entype_macros::{nat_type, static_type};
}

/// The type of the static number that an integer literal gives.
///
/// `Static!(37)` is the same type as [`U37`](type@crate::algebra::U37). The
/// names `U0` to `U64` stop at 64, but `Static!` takes any integer up to
/// `u128::MAX`, as `Static!(1000)`, `Static!(1_000)` or `Static!(0x3e8)`. The
/// literal has no sign and no suffix. Write `Static!(37)`, not
/// `Static!(37u32)` or `Static!(-1)`.
///
/// For the value, use `<Static!(100)>::default()`. `U0` to `U64` are
/// constants too.
///
/// The type is the digits of the number in base 8, such as `D4<D4<D1<Z>>>`
/// for 100. Nothing in it is left to work out, so a bound can use it, as in
/// `N: NatAdd<Static!(100)>`.
///
/// `Static!` needs the `macros` feature.
///
/// ```
/// use entype::algebra::{NatAdd, U37};
/// use entype::nat::{Nat, Static};
///
/// let _: U37 = <Static!(37)>::default();
/// assert_eq!(<Static!(1000)>::USIZE, 1000);
///
/// /// `n + 100`, for any number `n`.
/// fn hundred_more<N: NatAdd<Static!(100)>>(n: N) -> usize {
///     (n + <Static!(100)>::default()).value()
/// }
/// assert_eq!(hundred_more(U37), 137);
/// ```
#[cfg(feature = "macros")]
#[doc(hidden)]
#[macro_export]
macro_rules! __static {
    ($($n:tt)+) => {
        $crate::nat::__private::static_type!($crate $($n)+)
    };
}

// The public name for `__static!`, beside the trait and the constant. Inlined,
// since the macro it names is hidden at the crate root.
#[cfg(feature = "macros")]
#[doc(inline)]
pub use crate::__static as Static;

/// The type of an expression over numbers.
///
/// An expression may use:
///
/// - number types and integers.
/// - `+`, `-` and `*`. `*` binds tighter than `+` and `-`. Each works from
///   left to right, as in Rust.
/// - parentheses.
/// - `max(a, b)` and `min(a, b)`. If an argument is a type with a comma in its
///   generic arguments, put it in parentheses, as in `max((Sum<A, B>), C)`.
///
/// The operands are integers, static numbers, and type parameters that are
/// numbers. The result is the type that the arithmetic returns: a static
/// number when no label is left, and a [`Poly`](struct@crate::poly::Poly)
/// otherwise. So, like the arithmetic, it gives equal polynomials the same
/// type.
///
/// ```
/// use entype::algebra::{NatAdd, NatMul, NatSub, U1, U2, U3, U5};
/// use entype::nat::Nat;
///
/// /// `2 * (n + 1)`, for any number `n`, static or labeled.
/// fn twice_the_next<N>(n: N) -> Nat!((N + 1) * 2)
/// where
///     N: NatAdd<U1>,
///     Nat!(N + 1): NatMul<U2>,
/// {
///     (n + U1) * U2
/// }
///
/// let eight = twice_the_next(U3);
/// assert_eq!(eight.value(), 8);
/// let _: U5 = <Nat!(2 + 3)>::default(); // a static number
///
/// #[entype::entype]
/// fn labeled(v: usize) -> usize {
///     let n = entype!(v);
///     twice_the_next(n).value()
/// }
/// assert_eq!(labeled(4), 10);
///
/// /// `n - 1`, for any number `n` that the types prove is at least 1.
/// fn previous<N: NatSub<U1>>(n: N) -> Nat!(N - 1) {
///     n - U1
/// }
/// assert_eq!(previous(U3).value(), 2);
/// ```
///
/// The macro works out each part made only of integers, and writes it as its
/// digits. So `Nat!(2 * 3)` is `U6`, and `Nat!(N + 2 * 3)` is `Sum<N, U6>`.
/// Nothing in these is left to work out, so a bound can use them, as in
/// `N: NatAdd<Nat!(2 * 3)>`.
///
/// Inside `Nat!`, write a static number as an integer, as in `Nat!(N + 3)`.
/// The macro keeps a type as written, so `Nat!(U1 + 2)` is `Sum<U1, U2>`, and
/// a bound cannot use that (see [Operators](crate::algebra#operators)). A
/// subtraction of integers below zero, as in `Nat!(2 - 3)`, is an error at
/// the macro.
///
/// ```
/// use entype::algebra::{NatAdd, U1, U6};
/// use entype::nat::Nat;
///
/// /// `n + 6`, for any number `n`.
/// fn six_more<N: NatAdd<Nat!(2 * 3)>>(n: N) -> Nat!(N + 2 * 3) {
///     n + U6
/// }
/// assert_eq!(six_more(U1).value(), 7);
/// ```
///
/// `max` and `min` take two expressions. Like
/// [`NatMax`](crate::algebra::NatMax) and [`NatMin`](crate::algebra::NatMin),
/// they need numbers that the types can order. For example, two static numbers,
/// or a label `a` and `a` plus a number.
///
/// ```
/// use entype::algebra::{NatAdd, NatMax, NatMin, U1, U2, U3, U4, U7};
/// use entype::nat::Nat;
///
/// let _: U4 = <Nat!(max(2, 3) + 1)>::default();
/// let _: U4 = <Nat!(2 * min(U2, U3))>::default();
/// let _: U7 = <Nat!(max(1, min(2 + 3, 9)) + 2)>::default();
///
/// /// The larger of `n` and `m`, plus one. The types must be able to order them.
/// fn above<N, M: Nat>(n: N, m: M) -> Nat!(max(N, M) + 1)
/// where
///     N: NatMax<M>,
///     Nat!(max(N, M)): NatAdd<U1>,
/// {
///     n.max(m) + U1
/// }
/// assert_eq!(above(U2, U3).value(), 4);
/// ```
///
/// `Nat!` needs the `macros` feature.
#[cfg(feature = "macros")]
#[doc(hidden)]
#[macro_export]
macro_rules! __nat {
    ($($expr:tt)+) => {
        $crate::nat::__private::nat_type!($crate $($expr)+)
    };
}

// The public name for `__nat!`, beside the trait. Inlined, since the macro it
// names is hidden at the crate root.
#[cfg(feature = "macros")]
#[doc(inline)]
pub use crate::__nat as Nat;

// The macros' own tests; they exist only with the `macros` feature.
#[cfg(all(test, feature = "macros"))]
mod tests {
    use crate::algebra::{
        U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, U16, U17, U18, U19,
        U20, U21, U22, U23, U24, U25, U26, U27, U28, U29, U30, U31, U32, U33, U34, U35, U36, U37,
        U38, U39, U40, U41, U42, U43, U44, U45, U46, U47, U48, U49, U50, U51, U52, U53, U54, U55,
        U56, U57, U58, U59, U60, U61, U62, U63, U64,
    };
    // `Static!` comes in with the trait, under the one name.
    use crate::nat::Static;
    #[allow(unused_imports)]
    use std::{format, string::String, vec, vec::Vec};

    fn same_type<T>(_: T, _: T) {}

    /// `Nat!` over label types, which only the crate names.
    #[test]
    fn nat_names_the_type_the_arithmetic_returns() {
        use crate::nat::{Dynamic, Nat};
        type Grid = crate::scope::__private::Ctx<'static, crate::scope::__private::RootKey>;
        type R = Dynamic<Grid, U0>;
        type C = Dynamic<Grid, U1>;
        let r = R::trusted(2);
        let c = C::trusted(3);

        // `*` binds tighter than `+`; parentheses group, in both.
        let _: Nat!(R + C * 2) = r + c * U2;
        let _: Nat!((R + C) * 2) = (r + c) * U2;
        let _: Nat!(R + (C + 1) * 2) = r + (c + U1) * U2;
        // Products of labels.
        let _: Nat!(R * C + 3) = r * c + U3;
        let _: Nat!(R * R * C) = r * r * c;
        // Order and grouping do not matter: the result is in normal form.
        let _: Nat!(3 + C * R) = r * c + U3;
        let _: Nat!(2 * C + 2 * R) = (r + c) * U2;
        // `-` where the types prove the result is not negative.
        let _: Nat!(R + C - C) = r;
        let _: Nat!(R * 2 - R) = r;
        let _: Nat!(R + 5 - 2 * 2) = r + U1;
        // The simplest type that fits.
        let _: Nat!(R + 0) = r;
        let _: Nat!(1 * C) = c;
        let _: Nat!(R * 0) = U0;
        let _: U7 = <Nat!(1 + 2 * 3)>::default();
        let _: Static!(100) = <Nat!(10 * 10)>::default();
        // Any number type can be a factor.
        let _: Nat!(Static!(4) * R) = r * U4;
    }

    #[test]
    fn matches_every_generated_alias() {
        same_type(<Static!(0)>::default(), U0::default());
        same_type(<Static!(1)>::default(), U1::default());
        same_type(<Static!(2)>::default(), U2::default());
        same_type(<Static!(3)>::default(), U3::default());
        same_type(<Static!(4)>::default(), U4::default());
        same_type(<Static!(5)>::default(), U5::default());
        same_type(<Static!(6)>::default(), U6::default());
        same_type(<Static!(7)>::default(), U7::default());
        same_type(<Static!(8)>::default(), U8::default());
        same_type(<Static!(9)>::default(), U9::default());
        same_type(<Static!(10)>::default(), U10::default());
        same_type(<Static!(11)>::default(), U11::default());
        same_type(<Static!(12)>::default(), U12::default());
        same_type(<Static!(13)>::default(), U13::default());
        same_type(<Static!(14)>::default(), U14::default());
        same_type(<Static!(15)>::default(), U15::default());
        same_type(<Static!(16)>::default(), U16::default());
        same_type(<Static!(17)>::default(), U17::default());
        same_type(<Static!(18)>::default(), U18::default());
        same_type(<Static!(19)>::default(), U19::default());
        same_type(<Static!(20)>::default(), U20::default());
        same_type(<Static!(21)>::default(), U21::default());
        same_type(<Static!(22)>::default(), U22::default());
        same_type(<Static!(23)>::default(), U23::default());
        same_type(<Static!(24)>::default(), U24::default());
        same_type(<Static!(25)>::default(), U25::default());
        same_type(<Static!(26)>::default(), U26::default());
        same_type(<Static!(27)>::default(), U27::default());
        same_type(<Static!(28)>::default(), U28::default());
        same_type(<Static!(29)>::default(), U29::default());
        same_type(<Static!(30)>::default(), U30::default());
        same_type(<Static!(31)>::default(), U31::default());
        same_type(<Static!(32)>::default(), U32::default());
        same_type(<Static!(33)>::default(), U33::default());
        same_type(<Static!(34)>::default(), U34::default());
        same_type(<Static!(35)>::default(), U35::default());
        same_type(<Static!(36)>::default(), U36::default());
        same_type(<Static!(37)>::default(), U37::default());
        same_type(<Static!(38)>::default(), U38::default());
        same_type(<Static!(39)>::default(), U39::default());
        same_type(<Static!(40)>::default(), U40::default());
        same_type(<Static!(41)>::default(), U41::default());
        same_type(<Static!(42)>::default(), U42::default());
        same_type(<Static!(43)>::default(), U43::default());
        same_type(<Static!(44)>::default(), U44::default());
        same_type(<Static!(45)>::default(), U45::default());
        same_type(<Static!(46)>::default(), U46::default());
        same_type(<Static!(47)>::default(), U47::default());
        same_type(<Static!(48)>::default(), U48::default());
        same_type(<Static!(49)>::default(), U49::default());
        same_type(<Static!(50)>::default(), U50::default());
        same_type(<Static!(51)>::default(), U51::default());
        same_type(<Static!(52)>::default(), U52::default());
        same_type(<Static!(53)>::default(), U53::default());
        same_type(<Static!(54)>::default(), U54::default());
        same_type(<Static!(55)>::default(), U55::default());
        same_type(<Static!(56)>::default(), U56::default());
        same_type(<Static!(57)>::default(), U57::default());
        same_type(<Static!(58)>::default(), U58::default());
        same_type(<Static!(59)>::default(), U59::default());
        same_type(<Static!(60)>::default(), U60::default());
        same_type(<Static!(61)>::default(), U61::default());
        same_type(<Static!(62)>::default(), U62::default());
        same_type(<Static!(63)>::default(), U63::default());
        same_type(<Static!(64)>::default(), U64::default());
    }

    #[test]
    fn canonical_at_a_power_of_two() {
        // U64 is the ceiling of the generated aliases, and at this radix a
        // power of the base as well: two zero digits over a lone `D1`, which
        // is exactly the shape a leading-zero bug shows up in. So this doubles
        // as a check that `Static!` does not produce a `D0`-wrapped equivalent
        // instead of reusing the canonical type.
        same_type(<Static!(64)>::default(), U64::default());
    }

    #[test]
    fn above_the_alias_ceiling() {
        assert_eq!(<Static!(100)>::USIZE, 100);
        assert_eq!(<Static!(255)>::USIZE, 255);
        assert_eq!(<Static!(256)>::USIZE, 256);
        assert_eq!(<Static!(1000)>::USIZE, 1000);
    }

    #[test]
    fn zero() {
        assert_eq!(<Static!(0)>::USIZE, 0);
    }
}
