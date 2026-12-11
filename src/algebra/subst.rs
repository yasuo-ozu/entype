// Replacing one label with a number, in the types: `Subst<N, B, A>` is `N`
// with the label `B` replaced by `A`.
//
// A static number has no labels. A labeled number, a `Poly`, is rebuilt from
// its normal form: each term, its coefficient times its labels, is worked out
// again with `B` replaced by `A`, through the same `LiftMul` and `LiftAdd` the
// arithmetic uses. Those give the normal form of their result, so
// `Subst<a + b, b, a>` is the type of `a + a`, and a label alone, `b` or
// another, comes out as `A` or as itself.
//
// `B` is a `Poly` too, and only its form says which label it is: `LabelIndex`
// reads the index back out of it.
//
// The layout walked here is the one `Poly`'s docs describe. Entry `d` of a
// form is the block of degree `d`, whose first slot is label 0. In a block of
// degree `d >= 1`, slot `k` stands for label `base + k`, and holds the block
// of degree `d - 1` whose first slot is that same label. A block of degree 0 is
// a coefficient.

use crate::algebra::form::{CCons, CNil, Form, KeyCmp, KeyOrder, LabelIndex, LiftAdd, LiftMul};
use crate::algebra::{Equal, Greater, Less, U0, U1};
use crate::digits::{StaticCmp, StaticInc};
use crate::nat::{Dynamic, Nat, Static};
use crate::poly::Poly;
use crate::scope::__private::Context;
use core::marker::PhantomData;

/// Replaces the label `B` with the number `A` in the number `Self`, in the
/// types.
///
/// The rules:
///
/// - `B` is one label, of some context `Cx`.
/// - `Self` is a static number, or a labeled number, a [`Poly`](struct@Poly).
/// - A labeled `Self` is a number of `Cx`, or of another context when the
///   order of the two keys is known.
/// - If that other context has a larger key, the coefficients of `Self` may
///   hold `B`.
/// - If it has a smaller key, `Self` has no `B`, and stays as it is.
///
/// Each term is worked out again, so the result is the type that the
/// arithmetic would give:
///
/// | `Self` | `Subst<Self, b, a>` |
/// |---|---|
/// | `b` | `a` |
/// | `c`, another label | `c` |
/// | `a + b` | the type of `a + a` |
/// | `b * b + c` | the type of `a * a + c` |
/// | `U3` | `U3` |
///
/// [`if_equal`](crate::scope::if_equal) checks that `a` and `b` are equal.
/// Then it casts numbers, arrays, matrices, iterators and proofs to these
/// types.
///
/// Other crates cannot implement this trait. It is implemented for every
/// number this crate defines, and the casts rely on those impls.
#[diagnostic::on_unimplemented(
    message = "cannot replace the label `{B}` in the number `{Self}`",
    note = "the label must be one label, and the number static, or a labeled number of the label's context or of a context whose key is ordered with it here",
    note = "the replacement must combine with the number's other labels: the same context, or static"
)]
pub trait NatSubst<B, A>: Nat {
    /// `Self` with `B` replaced by `A`.
    type Out: Nat;
}

/// The number `N` with the label `B` replaced by the number `A`. See
/// [`NatSubst`].
pub type Subst<N, B, A> = <N as NatSubst<B, A>>::Out;

// A static number has no labels to replace.
impl<N: Static, B, A> NatSubst<B, A> for N {
    type Out = N;
}

// The label `B` is `Poly<Cb, Tb>`, and `Tb` says its index. A label as `Self`
// is a form like any other. How the number's context and the label's compare
// picks the walk, as for joining contexts (see `form::JoinContext`): only equal
// keys with one context on both sides replace in the form itself.
impl<Cx, Cb, T: Form, Tb: LabelIndex, A: Nat> NatSubst<Poly<Cb, Tb>, A> for Poly<Cx, T>
where
    Cx: Context,
    Cb: Context,
    <Cx as Context>::Key: KeyCmp<<Cb as Context>::Key>,
    (Poly<Cx, T>, Poly<Cb, Tb>): SubstByKey<KeyOrder<Cx, Cb>, A>,
{
    type Out = <(Poly<Cx, T>, Poly<Cb, Tb>) as SubstByKey<KeyOrder<Cx, Cb>, A>>::Out;
}

/// `N` with the label `B` replaced by `A`, for `(N, B)`, given how the keys of
/// their contexts compare.
pub trait SubstByKey<O, A> {
    /// `N` with `B` replaced by `A`.
    type Out: Nat;
}
// One context: the label is a variable of the form.
impl<Cx, T: Form, Tb: LabelIndex, A> SubstByKey<Equal, A> for (Poly<Cx, T>, Poly<Cx, Tb>)
where
    T: EvalForm<Env<Cx, <Tb as LabelIndex>::Ix, A>>,
{
    type Out = <T as EvalForm<Env<Cx, <Tb as LabelIndex>::Ix, A>>>::Out;
}
// The label's context is lower: the number keeps its own labels, and `B` may
// be in its coefficients.
impl<Cx, T: Form, Cb, Tb, A> SubstByKey<Greater, A> for (Poly<Cx, T>, Poly<Cb, Tb>)
where
    T: EvalForm<Deep<Cx, Poly<Cb, Tb>, A>>,
{
    type Out = <T as EvalForm<Deep<Cx, Poly<Cb, Tb>, A>>>::Out;
}
// The label's context is higher: a number of a lower context has none of its
// labels.
impl<Cx, T: Form, Cb, Tb, A> SubstByKey<Less, A> for (Poly<Cx, T>, Poly<Cb, Tb>) {
    type Out = Poly<Cx, T>;
}

// ---------------------------------------------------------------------------
// What each label becomes
// ---------------------------------------------------------------------------

/// Label `Ib` of the context `Cx` becomes `A`; every other label stays.
pub struct Env<Cx, Ib, A>(PhantomData<(Cx, Ib, A)>);

/// The number that label `I` becomes.
pub trait LabelTo<I> {
    /// That number.
    type Out: Nat;
}
impl<Cx, Ib: Static, A, I: Static + StaticCmp<Ib>> LabelTo<I> for Env<Cx, Ib, A>
where
    <I as StaticCmp<Ib>>::Out: PickLabel<Cx, I, A>,
{
    type Out = <<I as StaticCmp<Ib>>::Out as PickLabel<Cx, I, A>>::Out;
}

/// Picks the replacement when the label is the one replaced.
pub trait PickLabel<Cx, I, A> {
    /// The number.
    type Out: Nat;
}
impl<Cx, I, A: Nat> PickLabel<Cx, I, A> for Equal {
    type Out = A;
}
impl<Cx, I: Static, A> PickLabel<Cx, I, A> for Less {
    type Out = Dynamic<Cx, I>;
}
impl<Cx, I: Static, A> PickLabel<Cx, I, A> for Greater {
    type Out = Dynamic<Cx, I>;
}

// ---------------------------------------------------------------------------
// Rebuilding a form
// ---------------------------------------------------------------------------

/// The number a whole form stands for, with labels replaced as `E` says: the
/// sum of its blocks, each of which starts at label 0.
pub trait EvalForm<E> {
    /// That number.
    type Out: Nat;
}
impl<E> EvalForm<E> for CNil {
    type Out = U0;
}
impl<E, B, R> EvalForm<E> for CCons<B, R>
where
    B: EvalBlock<E, U0, U1>,
    R: EvalForm<E>,
    <B as EvalBlock<E, U0, U1>>::Out: LiftAdd<<R as EvalForm<E>>::Out>,
{
    type Out = <<B as EvalBlock<E, U0, U1>>::Out as LiftAdd<<R as EvalForm<E>>::Out>>::Out;
}

/// `P` times the block `Self`, whose first slot is label `I`, with labels
/// replaced as `E` says.
pub trait EvalBlock<E, I, P> {
    /// That number.
    type Out: Nat;
}
// Degree 0: a coefficient.
impl<E, I, P, C: Static + LiftMul<P>> EvalBlock<E, I, P> for C {
    type Out = <C as LiftMul<P>>::Out;
}
// A coefficient may be a number of a lower context: `E` says what it
// becomes.
impl<E, I, P, Lc, Lt: Form> EvalBlock<E, I, P> for Poly<Lc, Lt>
where
    E: CoefTo<Poly<Lc, Lt>>,
    <E as CoefTo<Poly<Lc, Lt>>>::Out: LiftMul<P>,
{
    type Out = <<E as CoefTo<Poly<Lc, Lt>>>::Out as LiftMul<P>>::Out;
}

/// The number a coefficient of a lower context becomes.
pub trait CoefTo<C> {
    /// That number.
    type Out: Nat;
}
// Replacing a label of the form's own context: a coefficient has none.
impl<Cx, Ib, A, C: Nat> CoefTo<C> for Env<Cx, Ib, A> {
    type Out = C;
}
// Replacing a label of a lower context: the coefficient may have it.
impl<X, B, A, C: NatSubst<B, A>> CoefTo<C> for Deep<X, B, A> {
    type Out = Subst<C, B, A>;
}

// ---------------------------------------------------------------------------
// Across contexts
// ---------------------------------------------------------------------------
//
// The label `B` may be of a context with a smaller key than the number's. The
// number keeps its own labels, and each coefficient, a number of a lower
// context, has `B` replaced in turn.

/// Labels of the context `X` stay; the label `B` of a lower context becomes
/// `A` inside every coefficient.
pub struct Deep<X, B, A>(PhantomData<(X, B, A)>);

impl<X, B, A, I: Static> LabelTo<I> for Deep<X, B, A> {
    type Out = Dynamic<X, I>;
}

impl<E, I, P> EvalBlock<E, I, P> for CNil {
    type Out = U0;
}
// Slot `I` holds the terms with label `I`: multiply it into `P` and go one
// degree down. The rest of the block starts at the next label.
impl<E, I, P, X, R> EvalBlock<E, I, P> for CCons<X, R>
where
    E: LabelTo<I>,
    I: StaticInc,
    P: LiftMul<<E as LabelTo<I>>::Out>,
    X: EvalBlock<E, I, <P as LiftMul<<E as LabelTo<I>>::Out>>::Out>,
    R: EvalBlock<E, <I as StaticInc>::Out, P>,
    <X as EvalBlock<E, I, <P as LiftMul<<E as LabelTo<I>>::Out>>::Out>>::Out:
        LiftAdd<<R as EvalBlock<E, <I as StaticInc>::Out, P>>::Out>,
{
    type Out =
        <<X as EvalBlock<E, I, <P as LiftMul<<E as LabelTo<I>>::Out>>::Out>>::Out as LiftAdd<
            <R as EvalBlock<E, <I as StaticInc>::Out, P>>::Out,
        >>::Out;
}
