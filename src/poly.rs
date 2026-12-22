//! [`Poly`](struct@Poly), the type of a labeled number.
//!
//! A labeled number is known only at run time. It is a polynomial in labels.
//! Every labeled number is a `Poly`:
//!
//! - one label alone, as [`entype!`][entype-attr] makes it.
//! - the result of adding or multiplying numbers, when a label is left.
//!
//! A `Poly` has two type parameters: `Cx`, the context of its labels, and the
//! [normal form](crate::algebra#the-normal-form) of the polynomial. So equal
//! polynomials have the same type.
//!
//! You do not write a `Poly` type. Take numbers as type parameters, as
//! `N: Nat`. [`Nat!`][nat-macro], with the `macros` feature, writes the type
//! of an expression over them, as in `Nat!(N + 2 * M)`.
//!
//! The arithmetic and the comparisons with a `Poly` on either side are here.
//! Their result is the simplest number type that fits: a static number when no
//! label is left, and a `Poly` otherwise.
//!
#![cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#![cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
#![cfg_attr(feature = "macros", doc = "[nat-macro]: macro@crate::nat::Nat")]
#![cfg_attr(not(feature = "macros"), doc = "[nat-macro]: crate#features")]

// The arithmetic and comparison impls here all lift both operands to their
// normal form (see `crate::algebra::form`), combine the forms there, and turn
// the result back into the simplest number type that fits.

use crate::algebra::form::{self, Form, Lift};
use crate::algebra::{NatCmp, NatInc, NatMax, NatMin, U1};
#[cfg(feature = "alloc")]
use crate::array::Cells;
use crate::nat::{Nat, Static};
use crate::sealed::Token;
#[cfg(feature = "alloc")]
use alloc::boxed::Box;
use core::fmt::{Debug, Display};
use core::marker::PhantomData;

/// A labeled number: a number known only at run time, as a polynomial in
/// labels.
///
/// - `Cx` is the context of its labels.
/// - `T` is the [normal form](crate::algebra#the-normal-form) of the
///   polynomial. So two expressions for the same polynomial have the same
///   type.
///
/// One label alone is a `Poly` too, and arithmetic on labels gives the others.
/// You never write `T` yourself.
///
/// # How `T` is built
///
/// You see `T` in compiler messages. It is a list made of two internal types:
/// `CCons<Head, Tail>`, and `CNil`, the end of a list. Below, `[x, y]` stands
/// for `CCons<x, CCons<y, CNil>>`.
///
/// - Entry 0 is the constant term, a static number such as `U3`.
/// - Entry 1 holds the terms with one label. Its entry `N` is the coefficient
///   of label `N` of the context. Labels count from 0, in the order that
///   `entype!` makes them.
/// - Entry 2 holds the terms with two labels. Its entry `i` is a list, and
///   entry `j` of that list is the coefficient of label `i` times label
///   `i + j`. Terms with more labels nest the same way, one level deeper for
///   each label.
///
/// A zero coefficient is `Z`, and an empty list is `CNil`. Zeros at the end of
/// a list are dropped. So each polynomial has exactly one `T`. In this table,
/// `a` and `b` are the first two labels of a context:
///
/// | Expression | `T` |
/// |---|---|
/// | `a` | `[Z, [U1]]` |
/// | `b` | `[Z, [Z, U1]]` |
/// | `a + b` | `[Z, [U1, U1]]` |
/// | `a + 3` | `[U3, [U1]]` |
/// | `2 * b` | `[Z, [Z, U2]]` |
/// | `a * a` | `[Z, CNil, [[U1]]]` |
/// | `a * b` | `[Z, CNil, [[Z, U1]]]` |
/// | `b * b + 1` | `[U1, CNil, [CNil, [U1]]]` |
/// | `a + b + a * b` | `[Z, [U1, U1], [[Z, U1]]]` |
///
/// So the form of a label is a 1 at its index in entry 1. `a + 0`,
/// `(a + b) - b` and `1 * a` all give the form of `a`, so they have the type
/// of `a`. Arithmetic gives a static number instead of a `Poly` only when no
/// label is left.
///
/// The constant and each coefficient may also be a number of a lower context:
/// one whose key is smaller than the key of `Cx`.
/// `After` says how keys compare. That number keeps its
/// own type. For example, take `n` of that lower context and `k` of `Cx`.
/// Then `n + k` is `[n, [U1]]`, and `n * k` is `[Z, [n]]`. A constant alone is
/// that number. So when no label of `Cx` is left, the result is in the lower
/// context again.
///
/// A `Poly` has the same layout as a `usize`. `Debug` prints it as `Poly(5)`,
/// and `Display` as `5`.
#[repr(transparent)]
pub struct Poly<Cx, T> {
    value: usize,
    // Invariant in `Cx`, as `Ctx<'h, K>` is in `'h`: were it covariant, a
    // context with a lifetime would let two labels, each true to its own type,
    // meet as one type through subtyping.
    form: PhantomData<fn(Cx) -> (Cx, T)>,
}

impl<Cx, T> Poly<Cx, T> {
    /// The number of this type holding `value`, for the crate's own use, where
    /// `value` was checked or computed from numbers of the right types.
    ///
    /// A wrong value would break the promise that numbers of one type agree,
    /// and `Canon` may turn a wrong form into a wrong static number, which only
    /// a `debug_assert` would catch.
    pub(crate) fn trusted(value: usize) -> Self {
        Poly {
            value,
            form: PhantomData,
        }
    }

    /// Returns this number with the type of `other`, or `None` if their
    /// values differ.
    ///
    /// `other` can be any labeled number: a label, as in this example, or a
    /// polynomial in labels.
    ///
    /// ```
    /// # #[cfg(feature = "macros")] {
    /// use entype::entype;
    ///
    /// #[entype]
    /// fn check() {
    ///     let a = entype!({ 5 });
    ///     let b = entype!({ 5 });
    ///     let c = entype!({ 4 });
    ///     assert!(b.same_as(a).is_some()); // `b` with the type of `a`
    ///     assert!(c.same_as(a).is_none());
    /// }
    /// check();
    /// # }
    /// ```
    pub fn same_as<Co, To>(self, other: Poly<Co, To>) -> Option<Poly<Co, To>> {
        // Every number of `other`'s type holds `other.value`.
        (self.value == other.value).then(|| Poly::trusted(self.value))
    }
}

// Hand-written rather than derived: a derive would put `Cx: Clone` and friends
// on every impl, and the context and form are phantoms.
impl<Cx, T> Clone for Poly<Cx, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Cx, T> Copy for Poly<Cx, T> {}
impl<Cx, T> crate::sealed::Sealed for Poly<Cx, T> {}
// `==` and `<` with any number, as for static numbers: see
// `digits::compare_values`. No `Ord`: its `min` and `max` would clash with
// `NatMin::min` and `NatMax::max`, making `poly.min(x)` ambiguous.
crate::digits::compare_values!([Cx, T: Form,] Poly<Cx, T>);
impl<Cx, T> PartialEq<usize> for Poly<Cx, T> {
    fn eq(&self, other: &usize) -> bool {
        self.value == *other
    }
}
impl<Cx, T> PartialOrd<usize> for Poly<Cx, T> {
    fn partial_cmp(&self, other: &usize) -> Option<core::cmp::Ordering> {
        Some(self.value.cmp(other))
    }
}
impl<Cx, T> core::hash::Hash for Poly<Cx, T> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.value.hash(state);
    }
}
// Prints the value only, as `Poly(5)`, a label too. Which labels, or which
// polynomial, is a static fact about the type. Telling a label apart here
// needs a bound that reads the form, and `Nat` needs `Debug`, so every
// operation would pay for it.
impl<Cx, T> Debug for Poly<Cx, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Poly({})", self.value)
    }
}
impl<Cx, T> core::ops::Deref for Poly<Cx, T> {
    type Target = usize;

    fn deref(&self) -> &usize {
        &self.value
    }
}
impl<Cx, T> Display for Poly<Cx, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Display::fmt(&self.value, f)
    }
}

// Hand-written rather than derived, for the same reason as `Debug`: the labels
// are a type, not data, so the wire form is the bare value. Serializing is
// available at every form, since reading a number out says nothing about its
// labels.
//
// There is deliberately no `Deserialize`. A label is given only by `entype!`,
// and a number arriving from outside has not been labeled by anyone: an impl
// would let untrusted input become a label. Read a `usize` and label it with
// `entype!`.
#[cfg(all(feature = "alloc", feature = "serde"))]
impl<Cx, T> serde::Serialize for Poly<Cx, T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_u64(self.value as u64)
    }
}

// SAFETY: `value`, through `Deref`, returns the stored value. The arithmetic
// impls with a `Poly` operand are this crate's; each picks its output through
// the normal form in `algebra::form`, so it may hold the result.
// `do_not_recommend`, as on the static numbers' impls (see `nat_for_static`).
#[allow(unsafe_code)]
#[diagnostic::do_not_recommend]
unsafe impl<Cx, T: Form> Nat for Poly<Cx, T> {
    const STATIC: Option<usize> = None;

    // The type cannot check `n`: the caller promises it (see `Nat`).
    #[allow(unsafe_code)]
    unsafe fn from_number_unchecked(n: usize) -> Self {
        Poly::trusted(n)
    }
}

// ---------------------------------------------------------------------------
// Normal-form plumbing
// ---------------------------------------------------------------------------

impl<Cx, T: Form> Lift for Poly<Cx, T> {
    type Out = T;
}

impl<Cx, T> form::ContextOf for Poly<Cx, T> {
    type Out = form::InContext<Cx>;
}

// ---------------------------------------------------------------------------
// Addition, multiplication and comparison
// ---------------------------------------------------------------------------

// One impl per operation for a `Poly` on the left, which asks the right side
// through a trait with one impl per head (`form::PolyPlus` and the like): only
// two labeled numbers join their contexts, once per pair of contexts
// (`form::JoinPair`). A static left side is in `algebra`, one impl per digit,
// asking the right side the same way (`form::StaticPlus`). See "Two labeled
// numbers, with few goals that name a context" in `algebra::form`.

// `+`, `-` and `*`, `core::ops::{Add, Sub, Mul}`, which `NatAdd`, `NatSub`
// and `NatMul` gather for generic code. Each asks the right side through its
// table (`form::PolyPlus` and the like), as the impls for static numbers do.
crate::algebra::operators! {
    [C, T: Form,] Poly<C, T>, PolyPlus, PolyMinus, PolyTimes, [C, T];
}

// One impl for a `Poly` on the left, which asks the right side: a number, or
// `Inf`. So a goal with a `Poly` on the left matches this impl only.
impl<C, T: Form, R: CmpPolyLhs<C, T>> NatCmp<R> for Poly<C, T> {
    type Out = <R as CmpPolyLhs<C, T>>::Out;
}

/// `Poly<C, T>` compared with `Self`: a number, or
/// [`Inf`](crate::algebra::Inf). Not public API.
#[doc(hidden)]
#[diagnostic::on_unimplemented(
    message = "cannot compare a number of the context `{C}` with `{Self}`",
    note = "numbers of two contexts combine when the order of their keys is known here",
    note = "in a generic function the key of a caller's context is not known, and the arguments of `#[entype]` state `+`, `-`, `*`, `max(..)` and `min(..)` of the caller's number `N` and a label of the function's own, as `#[entype(N + K)]` for `entype!(K @ v)`, but no comparison",
    note = "two contexts with one key combine only when they are one type"
)]
pub trait CmpPolyLhs<C, T>: crate::sealed::ProofSeal {
    /// The ordering.
    type Out: crate::algebra::Ordering;
}
// Another `Poly`: the contexts joined, which the compiler works out once per
// pair of contexts, then the forms compared as the join says, with no step in
// between that names a context. The same join goal as arithmetic
// (`form::JoinPair`), so a function that adds and compares numbers of two
// contexts proves their join once. `T2: Form` makes `Self` a number, for the
// seal.
impl<C, T, C2, T2: Form> CmpPolyLhs<C, T> for Poly<C2, T2>
where
    (C, C2): form::JoinPair,
    <(C, C2) as form::JoinPair>::How: CmpPolys<C, T, C2, T2>,
{
    type Out = <<(C, C2) as form::JoinPair>::How as CmpPolys<C, T, C2, T2>>::Out;
}

/// `Poly<C, T>` compared with `Poly<C2, T2>`, lifted into their joined context
/// as `Self` says. Not public API.
#[doc(hidden)]
pub trait CmpPolys<C, T, C2, T2> {
    /// The ordering.
    type Out: crate::algebra::Ordering;
}
impl<C, T: form::CmpForm<T2>, C2, T2> CmpPolys<C, T, C2, T2> for form::OwnForms {
    type Out = <T as form::CmpForm<T2>>::Out;
}
impl<C, T, C2, T2> CmpPolys<C, T, C2, T2> for form::LhsConst
where
    form::CCons<Poly<C, T>, form::CNil>: form::CmpForm<T2>,
{
    type Out = <form::CCons<Poly<C, T>, form::CNil> as form::CmpForm<T2>>::Out;
}
impl<C, T, C2, T2> CmpPolys<C, T, C2, T2> for form::RhsConst
where
    T: form::CmpForm<form::CCons<Poly<C2, T2>, form::CNil>>,
{
    type Out = <T as form::CmpForm<form::CCons<Poly<C2, T2>, form::CNil>>>::Out;
}

// A static number on the right: one impl per digit. The forms compare with no
// goal that names the context, as for a static number on the left. `$table`
// goes on the impl whose bound reads a static table.
macro_rules! cmp_poly_static {
    ($($(#[$table:meta])* [$($g:tt)*] $t:ty),* $(,)?) => {$(
        $(#[$table])*
        impl<C, T: Form, $($g)*> CmpPolyLhs<C, T> for $t
        where
            $t: Static + Lift,
            T: form::CmpForm<<$t as Lift>::Out>,
        {
            type Out = <T as form::CmpForm<<$t as Lift>::Out>>::Out;
        }
    )*};
}
cmp_poly_static! {
    // The static tables are left out of the docs, where `Z: Lift` would not
    // hold.
    #[cfg(not(doc))]
    [] crate::algebra::Z,
    [M] crate::algebra::D0<M>,
    [M] crate::algebra::D1<M>,
    [M] crate::algebra::D2<M>,
    [M] crate::algebra::D3<M>,
    [M] crate::algebra::D4<M>,
    [M] crate::algebra::D5<M>,
    [M] crate::algebra::D6<M>,
    [M] crate::algebra::D7<M>,
}
impl<C, T> CmpPolyLhs<C, T> for crate::algebra::Inf {
    type Out = crate::algebra::Less;
}

impl<C, T: Form> NatInc for Poly<C, T>
where
    T: form::AddN<form::CCons<U1, form::CNil>>,
    <T as form::AddN<form::CCons<U1, form::CNil>>>::Out: Form,
{
    type Out = Poly<C, <T as form::AddN<form::CCons<U1, form::CNil>>>::Out>;

    fn inc(self) -> Self::Out {
        self + U1::default()
    }
}

// ---------------------------------------------------------------------------
// Subtraction, exact in the normal form, and min and max, where the
// comparison decides them; see `form::SubN` and `form::PickMin`
// ---------------------------------------------------------------------------

// `do_not_recommend` on the four impls below: a `min` or `max` that the types
// do not decide fails with `NatMin`'s or `NatMax`'s message, not with these
// impls' bounds (`form::PickMin` and the like) and their source.
#[diagnostic::do_not_recommend]
impl<A: Static, D, U: Form> NatMin<Poly<D, U>> for A
where
    A: NatCmp<Poly<D, U>>,
    <A as NatCmp<Poly<D, U>>>::Out: form::PickMin<A, Poly<D, U>>,
{
    type Out = <<A as NatCmp<Poly<D, U>>>::Out as form::PickMin<A, Poly<D, U>>>::Out;
}

#[diagnostic::do_not_recommend]
impl<C, T: Form, R: Nat> NatMin<R> for Poly<C, T>
where
    Poly<C, T>: NatCmp<R>,
    <Poly<C, T> as NatCmp<R>>::Out: form::PickMin<Poly<C, T>, R>,
{
    type Out = <<Poly<C, T> as NatCmp<R>>::Out as form::PickMin<Poly<C, T>, R>>::Out;
}

#[diagnostic::do_not_recommend]
impl<A: Static, D, U: Form> NatMax<Poly<D, U>> for A
where
    A: NatCmp<Poly<D, U>>,
    <A as NatCmp<Poly<D, U>>>::Out: form::PickMax<A, Poly<D, U>>,
{
    type Out = <<A as NatCmp<Poly<D, U>>>::Out as form::PickMax<A, Poly<D, U>>>::Out;
}

#[diagnostic::do_not_recommend]
impl<C, T: Form, R: Nat> NatMax<R> for Poly<C, T>
where
    Poly<C, T>: NatCmp<R>,
    <Poly<C, T> as NatCmp<R>>::Out: form::PickMax<Poly<C, T>, R>,
{
    type Out = <<Poly<C, T> as NatCmp<R>>::Out as form::PickMax<Poly<C, T>, R>>::Out;
}

// ---------------------------------------------------------------------------
// The array representation
// ---------------------------------------------------------------------------

/// Fails when the code is built, if it builds an array of a labeled length
/// without `alloc`.
#[cfg(not(feature = "alloc"))]
struct NeedsAlloc<T>(core::marker::PhantomData<T>);

#[cfg(not(feature = "alloc"))]
impl<T> NeedsAlloc<T> {
    const ERROR: () = panic!("an `Array` of a labeled length needs the `alloc` feature");
}

// The elements of a view of a labeled length, with or without `alloc`: `[T]`,
// whose length is the value.
macro_rules! poly_elements {
    () => {
        #[inline(always)]
        fn elements_ptr<T>(_: Token, first: *const T, dim: Self) -> *const [T] {
            core::ptr::slice_from_raw_parts(first, dim.value)
        }

        #[inline(always)]
        fn elements_ptr_mut<T>(_: Token, first: *mut T, dim: Self) -> *mut [T] {
            core::ptr::slice_from_raw_parts_mut(first, dim.value)
        }

        #[allow(unsafe_code)]
        #[inline(always)]
        unsafe fn elements_dim<T>(_: Token, elements: &[T]) -> Self {
            Poly::trusted(elements.len())
        }

        #[inline(always)]
        fn elements_as_slice<T>(_: Token, elements: &[T]) -> &[T] {
            elements
        }

        #[inline(always)]
        fn elements_as_mut_slice<T>(_: Token, elements: &mut [T]) -> &mut [T] {
            elements
        }
    };
}

/// Without `alloc`, a labeled number has storage that cannot be built. Its
/// views need no allocator: they are `[T]`.
#[cfg(not(feature = "alloc"))]
impl<C, T2: Form> crate::sealed::Backing for Poly<C, T2> {
    type Repr<T> = crate::array::Unallocated<T>;
    type Elements<T> = [T];

    fn repr_from_fn<T>(self, _: Token, _: impl FnMut(usize) -> T) -> Self::Repr<T> {
        #[allow(clippy::let_unit_value)]
        let () = NeedsAlloc::<T>::ERROR;
        unreachable!("`NeedsAlloc::ERROR` fails when the code is built")
    }

    #[allow(unsafe_code)]
    unsafe fn repr_dim<T>(_: Token, storage: &Self::Repr<T>) -> Self {
        storage.absurd()
    }

    fn repr_as_elements<T>(_: Token, storage: &Self::Repr<T>) -> &[T] {
        storage.absurd()
    }

    fn repr_as_elements_mut<T>(_: Token, storage: &mut Self::Repr<T>) -> &mut [T] {
        storage.absurd()
    }

    fn repr_into_uninit<T>(
        _: Token,
        storage: Self::Repr<T>,
    ) -> Self::Repr<core::mem::MaybeUninit<T>> {
        storage.absurd()
    }

    poly_elements!();
}

#[cfg(feature = "alloc")]
impl<C, T2: Form> crate::sealed::Backing for Poly<C, T2> {
    type Repr<T> = Box<[T]>;
    type Elements<T> = [T];

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn repr_into_std<T, const N: usize>(
        _: Token,
        storage: Box<[T]>,
    ) -> Result<[T; N], Box<[T]>> {
        Err(storage)
    }

    fn repr_from_fn<T>(self, _: Token, f: impl FnMut(usize) -> T) -> Box<[T]> {
        (0..self.value()).map(f).collect()
    }

    #[allow(unsafe_code)]
    unsafe fn repr_from_cells<T>(self, _: Token, cells: impl Cells<T>) -> Box<[T]> {
        cells.into_boxed()
    }

    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn repr_dim<T>(_: Token, storage: &Box<[T]>) -> Self {
        Poly::trusted(storage.len())
    }

    #[inline(always)]
    fn repr_as_elements<T>(_: Token, storage: &Box<[T]>) -> &[T] {
        storage
    }

    #[inline(always)]
    fn repr_as_elements_mut<T>(_: Token, storage: &mut Box<[T]>) -> &mut [T] {
        storage
    }

    poly_elements!();

    #[allow(unsafe_code)]
    #[inline(always)]
    fn repr_into_uninit<T>(_: Token, storage: Box<[T]>) -> Box<[core::mem::MaybeUninit<T>]> {
        let cells = Box::into_raw(storage) as *mut [core::mem::MaybeUninit<T>];
        // SAFETY: `MaybeUninit<T>` has the layout of `T`, so this box owns the
        // same allocation, with the same layout and length, and every element
        // in it is a valid `MaybeUninit<T>`.
        unsafe { Box::from_raw(cells) }
    }
}
