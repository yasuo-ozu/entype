// The normal form behind `Poly`, described in `algebra`'s module docs under
// "The normal form".
//
// Most of this module is machinery. The names a caller meets are `AtMost` and
// `AtLeast`, which a comparison reports when the types fix half the answer;
// `algebra` re-exports those two and nothing else from here. `Poly` itself, the
// number a form denotes, is in `crate::poly`.

use crate::algebra::arith::StaticSub;
use crate::algebra::logic::BreakTie;
use crate::algebra::{Compare, Diff, NatCmp, Prod, Sum};
use crate::algebra::{Equal, Greater, Less, Ordering, Static, U0, U1, Z};
use crate::digits::{StaticAdd, StaticCmp, StaticInc, StaticMul};
use crate::nat::Nat;
use crate::poly::Poly;
use crate::scope::__private::Context;
use crate::scope::__private::site::SiteCmp;
use crate::scope::__private::{After, RootKey, SiteKey};
use core::fmt::Debug;
use core::marker::PhantomData;

// ---------------------------------------------------------------------------
// Forms
// ---------------------------------------------------------------------------

/// A normal form: nested lists of coefficients.
///
/// A coefficient is a static number, or a number of a lower context (one with
/// a smaller key, see `scope::After`), in its own type, so a form need not be
/// `'static`.
//
// It reads nothing of the form, so proving `T: Form` is one step. The compiler
// proves it for every operand and every result, through `Nat for Poly`. When
// it read each block's entries, so that `Debug` could print a label as
// `Dynamic(5)`, checking add and mul took about 3% more time and 5% more
// memory.
pub trait Form {}

/// The end of a list: every remaining entry is zero.
pub struct CNil;

/// Entry `A` at this position, then the list `R`.
pub struct CCons<A, R>(PhantomData<(A, R)>);

impl Form for CNil {}
impl<A, R> Form for CCons<A, R> {}

/// The first entry of a list, or zero if the list is empty.
pub trait Head {
    /// The first entry: a static number, or a number of a lower context.
    type Out;
}
impl Head for CNil {
    type Out = U0;
}
impl<C, R> Head for CCons<C, R> {
    type Out = C;
}

/// The list without its first entry.
pub trait Tail {
    /// The rest.
    type Out;
}
impl Tail for CNil {
    type Out = CNil;
}
impl<C, R> Tail for CCons<C, R> {
    type Out = R;
}

// ---------------------------------------------------------------------------
// Comparison results that fix only half the answer
// ---------------------------------------------------------------------------

/// A comparison result that the types prove is "less than or equal". The
/// run-time value says which of the two it is.
///
/// For example, comparing `a` with `a + b` gives `AtMost`, because `b` may be
/// zero. [`get`](Ordering::get) returns the answer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtMost(core::cmp::Ordering);

/// A comparison result that the types prove is "greater than or equal". The
/// run-time value says which of the two it is.
///
/// For example, comparing `a + b` with `a` gives `AtLeast`, because `b` may
/// be zero. [`get`](Ordering::get) returns the answer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtLeast(core::cmp::Ordering);

impl crate::sealed::Sealed for AtMost {}
impl crate::sealed::Sealed for AtLeast {}

impl Ordering for AtMost {
    const ORDERING: Option<core::cmp::Ordering> = None;
    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        (ordering != core::cmp::Ordering::Greater).then_some(AtMost(ordering))
    }
    fn get(self) -> core::cmp::Ordering {
        self.0
    }
}

impl Ordering for AtLeast {
    const ORDERING: Option<core::cmp::Ordering> = None;
    fn from_ordering(ordering: core::cmp::Ordering) -> Option<Self> {
        (ordering != core::cmp::Ordering::Less).then_some(AtLeast(ordering))
    }
    fn get(self) -> core::cmp::Ordering {
        self.0
    }
}

impl crate::algebra::IsAtMost for AtMost {}
impl crate::algebra::logic::IsAtLeast for AtLeast {}

// ---------------------------------------------------------------------------
// Trimming: the one normalisation step
// ---------------------------------------------------------------------------

/// Whether an ordering is [`Equal`], as a type-level bool.
pub trait EqBool: Ordering {
    /// `True` for [`Equal`].
    type Out: crate::algebra::logic::Bool;
}
impl EqBool for Equal {
    type Out = crate::algebra::logic::True;
}
impl EqBool for Greater {
    type Out = crate::algebra::logic::False;
}
impl EqBool for Less {
    type Out = crate::algebra::logic::False;
}

/// Whether a trimmed entry is zero.
pub trait IsZero {
    /// The answer.
    type Out: crate::algebra::logic::Bool;
}
// One impl per digit head for these, not one for every `A: Static`: such an
// impl is also a candidate for every list and every `Poly` coefficient, and two
// candidates make the compiler prove the winner's bounds twice. `$table`
// goes on the impl that reads a static table.
macro_rules! per_static_head {
    ($($(#[$table:meta])* $digit:ty $(, $n:ident)?;)+) => {$(
        $(#[$table])*
        impl<$($n)?> IsZero for $digit
        where
            $digit: StaticCmp<Z>,
            <$digit as StaticCmp<Z>>::Out: EqBool,
        {
            type Out = <<$digit as StaticCmp<Z>>::Out as EqBool>::Out;
        }
        impl<$($n)?> Trim for $digit
        where
            $digit: Static,
        {
            type Out = $digit;
        }
        impl<$($n)?> ZeroOf for $digit
        where
            $digit: Static,
        {
            type Zero = U0;
        }
        impl<$($n)?> Rebase for $digit
        where
            $digit: Static,
        {
            type Out = $digit;
        }
    )+};
}
per_static_head! {
    // The static tables are left out of the docs, where this bound on `Z`
    // alone would not hold.
    #[cfg(not(doc))]
    Z;
    crate::digits::D0<N>, N;
    crate::digits::D1<N>, N;
    crate::digits::D2<N>, N;
    crate::digits::D3<N>, N;
    crate::digits::D4<N>, N;
    crate::digits::D5<N>, N;
    crate::digits::D6<N>, N;
    crate::digits::D7<N>, N;
}
impl IsZero for CNil {
    type Out = crate::algebra::logic::True;
}
impl<A, R> IsZero for CCons<A, R> {
    type Out = crate::algebra::logic::False;
}

/// Removes trailing zeros at every level. Addition never creates them, so
/// only multiplication and subtraction need this.
pub trait Trim {
    /// The trimmed form.
    type Out;
}
impl Trim for CNil {
    type Out = CNil;
}
impl<A, R> Trim for CCons<A, R>
where
    A: Trim,
    R: Trim,
    <R as Trim>::Out: TrimTail<<A as Trim>::Out>,
{
    type Out = <<R as Trim>::Out as TrimTail<<A as Trim>::Out>>::Out;
}

/// Puts the head `H` back on a trimmed tail, dropping `H` if it is zero and
/// the tail is empty.
pub trait TrimTail<H> {
    /// The rebuilt list.
    type Out;
}
impl<H, A, R> TrimTail<H> for CCons<A, R> {
    type Out = CCons<H, CCons<A, R>>;
}
impl<H> TrimTail<H> for CNil
where
    H: IsZero,
    <H as IsZero>::Out: DropIf<H>,
{
    type Out = <<H as IsZero>::Out as DropIf<H>>::Out;
}

/// Keeps or drops a head that has nothing after it.
pub trait DropIf<H>: crate::algebra::logic::Bool {
    /// The rebuilt list.
    type Out;
}
impl<H> DropIf<H> for crate::algebra::logic::True {
    type Out = CNil;
}
impl<H> DropIf<H> for crate::algebra::logic::False {
    type Out = CCons<H, CNil>;
}

// ---------------------------------------------------------------------------
// Labels take slots of the degree-1 block
// ---------------------------------------------------------------------------

/// The zero of the same kind as `Self`: `U0` for a number, `CNil` for a list.
pub trait ZeroOf {
    /// The zero entry.
    type Zero;
}
impl ZeroOf for CNil {
    type Zero = CNil;
}
impl<A, R> ZeroOf for CCons<A, R> {
    type Zero = CNil;
}

/// The form of the label with index `Self`, which takes slot `Self` of the
/// degree-1 block: `[Z, [Z, .., Z, U1]]`. `Dynamic<Cx, Ix>` is
/// `Poly<Cx, <Ix as Linear>::Form>`.
///
/// Every static number has one, through the zeros that
/// [`Static::Zeros`](crate::nat::Static::Zeros) puts in front of a list, so
/// `Ix: Static` is all a generic `Dynamic<Cx, Ix>` needs.
pub trait Linear: Static {
    /// The whole polynomial form: no constant, one label, nothing higher.
    type Form: Form;
}
impl<N: Static> Linear for N {
    type Form = CCons<Z, CCons<<N as Static>::Zeros<CCons<U1, CNil>>, CNil>>;
}

/// The index of the label whose form is `Self`: the way back from
/// [`Linear`]. Only a label's form, `[Z, [Z, .., Z, U1]]`, has an impl, so it
/// is also how a bound says that a number is one label.
// Some compilers report this bound, or `SlotIndex` below, rather than `Label`,
// so they carry its message.
#[diagnostic::on_unimplemented(
    message = "the number is not one label",
    note = "a label is a number that `entype!` gives: one label alone, not a sum, a product or a multiple of labels"
)]
pub trait LabelIndex: Form {
    /// The index: the slot of the 1 in the degree-1 block.
    type Ix: Static;
}
impl<S: SlotIndex> LabelIndex for CCons<Z, CCons<S, CNil>>
where
    CCons<Z, CCons<S, CNil>>: Form,
{
    type Ix = <S as SlotIndex>::Ix;
}

/// The position of the 1 in a list of zeros and then one 1.
#[diagnostic::on_unimplemented(
    message = "the number is not one label",
    note = "a label is a number that `entype!` gives: one label alone, not a sum, a product or a multiple of labels"
)]
pub trait SlotIndex {
    /// That position.
    type Ix: Static;
}
impl SlotIndex for CCons<U1, CNil> {
    type Ix = U0;
}
impl<R: SlotIndex> SlotIndex for CCons<Z, R>
where
    <R as SlotIndex>::Ix: StaticInc,
{
    type Ix = <<R as SlotIndex>::Ix as StaticInc>::Out;
}

// ---------------------------------------------------------------------------
// Lifting an operand to a form
// ---------------------------------------------------------------------------

/// The form of a number.
pub trait Lift {
    /// The form.
    type Out: Form;
}

/// The form of a constant. Zero becomes the empty list, so the form stays
/// trimmed.
pub trait LiftConst<C>: Ordering {
    /// The form.
    type Out: Form;
}
impl<C: Static> LiftConst<C> for Equal {
    type Out = CNil;
}
impl<C: Static> LiftConst<C> for Greater {
    type Out = CCons<C, CNil>;
}

// One impl per digit, so that `Poly<..>: Lift` matches one impl only.
// `$table` goes on the impl that reads a static table.
macro_rules! lift_static {
    ($($(#[$table:meta])* [$($g:tt)*] $t:ty),* $(,)?) => {$(
        $(#[$table])*
        impl<$($g)*> Lift for $t
        where
            $t: Static + StaticCmp<Z>,
            <$t as StaticCmp<Z>>::Out: LiftConst<$t>,
        {
            type Out = <<$t as StaticCmp<Z>>::Out as LiftConst<$t>>::Out;
        }
        impl<$($g)*> ContextOf for $t
        where
            $t: Static,
        {
            type Out = NoContext;
        }
    )*};
}
lift_static! {
    // The static tables are left out of the docs, where this bound on `Z`
    // alone would not hold.
    #[cfg(not(doc))]
    [] Z,
    [M] crate::digits::D0<M>,
    [M] crate::digits::D1<M>,
    [M] crate::digits::D2<M>,
    [M] crate::digits::D3<M>,
    [M] crate::digits::D4<M>,
    [M] crate::digits::D5<M>,
    [M] crate::digits::D6<M>,
    [M] crate::digits::D7<M>,
}

// ---------------------------------------------------------------------------
// Contexts: which numbers may be combined
// ---------------------------------------------------------------------------
//
// A form says which label numbers a number is made of, but not which context
// they belong to, so `Dynamic<A, U0>` and `Dynamic<B, U0>` have the same form.
// The context travels beside the form instead, and every operation on two
// numbers first joins their contexts.
//
// Every context has a key (see `crate::scope::__private::After`), and keys are
// ordered. A form of a context numbers only that context's labels; a number of
// a lower context, one with a smaller key, enters it as a coefficient, in its
// own type. So when the keys differ, the join lifts the side with the smaller
// key as a constant and the other as its own form (`LhsConst`, `RhsConst`), and
// the result is in the context with the larger key. Equal polynomials still
// have one type, whatever order the operands came in: the larger key decides
// which labels are the variables, level by level.
//
// Two contexts are treated as one only when they are one type. Equal keys pick
// an impl written for a single `C` on both sides (`JoinByKey<Equal>`): two
// types that differ have no impl, and two that differ only in a lifetime, such
// as two runs of one block under `#[entype]`, make the compiler equate the
// lifetimes, which the borrow checker then refuses. Never compare or merge
// contexts by key alone: a clash of keys must stay a compile error.
//
// The dispatch goes through the result of the key comparison, rather than an
// impl for one context beside one for two, because those two impls would
// overlap.

/// The context of a number: [`NoContext`] or [`InContext`].
pub trait MaybeContext {}

/// No context: a static number. Combines with any context.
pub struct NoContext;

/// The context `C`, of the numbers `Poly<C, _>`, such as `Dynamic<C, _>`.
pub struct InContext<C>(PhantomData<fn() -> C>);

impl MaybeContext for NoContext {}
impl<C> MaybeContext for InContext<C> {}

/// The context of a result: the one that is there if the other side has none,
/// or the one with the larger key.
///
/// Two labeled sides need a key for each context, and the order of the keys.
/// Equal keys combine only when the two contexts are one type.
#[diagnostic::on_unimplemented(
    message = "cannot combine numbers of these two contexts here",
    label = "numbers of another context",
    note = "numbers of two contexts combine when the order of their keys is known here",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`",
    note = "two contexts with one key combine only when they are one type"
)]
pub trait JoinContext<Rhs: MaybeContext>: MaybeContext {
    /// The shared context.
    type Out: MaybeContext;
    /// How to lift the two sides into it: [`OwnForms`], [`LhsConst`] or
    /// [`RhsConst`].
    type How;
}
// One impl for each left side, so that the compiler, with the right side not
// yet known, does not pick an impl by its shape and report a type mismatch: it
// goes on to `JoinIn`, and reports what fails there.
impl<R: MaybeContext> JoinContext<R> for NoContext {
    type Out = R;
    type How = OwnForms;
}
impl<A, R: MaybeContext> JoinContext<R> for InContext<A>
where
    R: JoinIn<A>,
{
    type Out = <R as JoinIn<A>>::Out;
    type How = <R as JoinIn<A>>::How;
}

/// [`JoinContext`] with `InContext<A>` on the left and `Self` on the right.
#[diagnostic::on_unimplemented(
    message = "cannot combine numbers of these two contexts here",
    note = "numbers of two contexts combine when the order of their keys is known here",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`",
    note = "two contexts with one key combine only when they are one type"
)]
pub trait JoinIn<A>: MaybeContext {
    /// The shared context.
    type Out: MaybeContext;
    /// How to lift the two sides.
    type How;
}
impl<A> JoinIn<A> for NoContext {
    type Out = InContext<A>;
    type How = OwnForms;
}
impl<A, B> JoinIn<A> for InContext<B>
where
    A: Context,
    B: Context,
    <A as Context>::Key: KeyCmp<<B as Context>::Key>,
    (A, B): JoinByKey<KeyOrder<A, B>>,
{
    type Out = InContext<<(A, B) as JoinByKey<KeyOrder<A, B>>>::Higher>;
    type How = <(A, B) as JoinByKey<KeyOrder<A, B>>>::How;
}

/// How the keys of the contexts `A` and `B` compare.
pub type KeyOrder<A, B> = <<A as Context>::Key as KeyCmp<<B as Context>::Key>>::Out;

/// Joins the contexts `(A, B)` by how their keys compare, `O`.
#[diagnostic::on_unimplemented(
    message = "two contexts with one key do not combine",
    label = "these contexts have one key",
    note = "two contexts with one key combine only when they are one type: in `{Self}` they are not"
)]
pub trait JoinByKey<O> {
    /// The context with the larger key.
    type Higher;
    /// How to lift the two sides.
    type How;
}
impl<A, B> JoinByKey<Less> for (A, B) {
    type Higher = B;
    type How = LhsConst;
}
impl<A, B> JoinByKey<Greater> for (A, B) {
    type Higher = A;
    type How = RhsConst;
}
// The only impl for equal keys, and the only place two contexts are equated:
// one `C` on both sides.
impl<C> JoinByKey<Equal> for (C, C) {
    type Higher = C;
    type How = OwnForms;
}

/// Compares two keys. The order: [`RootKey`] is the smallest, then every
/// [`SiteKey`] by its digits; [`After`] a key comes right after that key, and
/// keys that differ only in how many `After`s they have compare by that number.
#[diagnostic::on_unimplemented(
    message = "the order of the keys `{Self}` and `{Rhs}` is not known here",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`"
)]
pub trait KeyCmp<Rhs> {
    /// [`Less`], [`Equal`] or [`Greater`].
    type Out: Ordering;
}
// One impl for each pair of heads a key can have: `RootKey`, `SiteKey` and
// `After`. The order: `RootKey`, then every `SiteKey` by its digits; keys that
// differ only in depth, by depth.
impl KeyCmp<RootKey> for RootKey {
    type Out = Equal;
}
impl<D> KeyCmp<SiteKey<D>> for RootKey {
    type Out = Less;
}
impl<D> KeyCmp<RootKey> for SiteKey<D> {
    type Out = Greater;
}
impl<D1: SiteCmp<D2>, D2> KeyCmp<SiteKey<D2>> for SiteKey<D1> {
    type Out = <D1 as SiteCmp<D2>>::Out;
}
// Two keys inside blocks: the depth is compared last, so one level off each
// side keeps the order.
impl<K1: KeyCmp<K2>, K2> KeyCmp<After<K2>> for After<K1> {
    type Out = <K1 as KeyCmp<K2>>::Out;
}
// A key inside a block against one of depth 0, and the reverse: the deeper
// one is the larger when the rest is equal. Both compare `K` against the key
// of depth 0, never the key of depth 0 against `K`: when the other side is not
// known yet, the goal `RootKey: KeyCmp<?>` would otherwise match the second
// impl, whose bound asks the same of a fresh unknown, and Rust before the new
// trait solver follows that to its recursion limit (E0275) instead of waiting.
macro_rules! after_cmp {
    ($([$($p:ident),*] $key:ty;)+) => {$(
        impl<K, $($p),*> KeyCmp<$key> for After<K>
        where
            K: KeyCmp<$key>,
            <K as KeyCmp<$key>>::Out: BreakTie<Greater>,
        {
            type Out = <<K as KeyCmp<$key>>::Out as BreakTie<Greater>>::Out;
        }
        impl<K, $($p),*> KeyCmp<After<K>> for $key
        where
            K: KeyCmp<$key>,
            <K as KeyCmp<$key>>::Out: BelowAfter,
        {
            type Out = <<K as KeyCmp<$key>>::Out as BelowAfter>::Out;
        }
    )+};
}

/// The order of a key of depth 0 against `After<K>`, from the order of `K`
/// against that key: the reverse, with a tie going to `After<K>`, the deeper.
pub trait BelowAfter: Ordering {
    /// [`Less`] or [`Greater`].
    type Out: Ordering;
}
impl BelowAfter for Less {
    type Out = Greater;
}
impl BelowAfter for Equal {
    type Out = Less;
}
impl BelowAfter for Greater {
    type Out = Less;
}
after_cmp! {
    [] RootKey;
    [D] SiteKey<D>;
}

/// Both sides are their own forms: they share a context, or one has none.
pub struct OwnForms;
/// The left side's context has the smaller key, so the left side is a constant
/// in the right side's forms, in its own type.
pub struct LhsConst;
/// The right side's context has the smaller key.
pub struct RhsConst;

/// How [`JoinContext`] lifts `A` and `B` into the context they share.
pub type HowJoined<A, B> = <<A as ContextOf>::Out as JoinContext<<B as ContextOf>::Out>>::How;

/// The context of a number.
pub trait ContextOf {
    /// Its context.
    type Out: MaybeContext;
}

/// The context `A` and `B` share.
pub type SharedContext<A, B> = <<A as ContextOf>::Out as JoinContext<<B as ContextOf>::Out>>::Out;

/// Spells a form with labels as a number of context `Self`. Only
/// [`InContext`] has impls: a form with labels always comes from labeled
/// numbers, so it always has a context.
pub trait SpellIn<T>: MaybeContext {
    /// `Poly<C, T>`.
    type Poly: Nat;
}
impl<C, T: Form> SpellIn<T> for InContext<C> {
    type Poly = Poly<C, T>;
}

// ---------------------------------------------------------------------------
// Addition: pointwise, at every depth, with no comparisons anywhere
// ---------------------------------------------------------------------------

/// `Self + Rhs` on forms.
pub trait AddN<Rhs> {
    /// The sum.
    type Out;
}
// A static entry plus another: one impl, so that while the other side is not
// yet known the compiler leaves the obligation on it, `B: PlusStatic<A>`,
// for later, rather than trying each kind of entry it might be.
impl<A: Static, B: Nat> AddN<B> for A
where
    B: PlusStatic<A>,
{
    type Out = <B as PlusStatic<A>>::Out;
}

/// `A + Self`, for a static entry `A`.
pub trait PlusStatic<A> {
    /// The sum.
    type Out;
}
impl<A: StaticAdd<B>, B: Static> PlusStatic<A> for B {
    type Out = <A as StaticAdd<B>>::Out;
}
impl AddN<CNil> for CNil {
    type Out = CNil;
}
impl<B, RB> AddN<CCons<B, RB>> for CNil {
    type Out = CCons<B, RB>;
}
impl<A, RA> AddN<CNil> for CCons<A, RA> {
    type Out = CCons<A, RA>;
}
impl<A: AddN<B>, RA: AddN<RB>, B, RB> AddN<CCons<B, RB>> for CCons<A, RA> {
    type Out = CCons<<A as AddN<B>>::Out, <RA as AddN<RB>>::Out>;
}

// ---------------------------------------------------------------------------
// Subtraction: pointwise, defined only when no entry goes negative
// ---------------------------------------------------------------------------

/// `Self - Rhs` on forms, entry by entry. There is no impl when an entry of
/// `Rhs` is larger than the one in `Self`, so a difference never has a negative
/// coefficient. May leave trailing zeros, so callers must [`Trim`].
///
/// Every label is at least zero, so `Rhs <= Self` in every entry means
/// `Rhs <= Self` in value too: the subtraction of the values cannot underflow.
// Some compilers report this inner bound rather than `NatSub`, so it carries
// the same message.
#[diagnostic::on_unimplemented(
    message = "cannot subtract: the right side is not proven to be at most the left",
    note = "the right side must be at most the left in every term, as in `(A + B) - A`; subtract the `value()`s for a plain `usize`"
)]
pub trait SubN<Rhs> {
    /// The difference.
    type Out;
}
impl<A: StaticSub<B>, B: Static> SubN<B> for A {
    type Out = <A as StaticSub<B>>::Out;
}
impl SubN<CNil> for CNil {
    type Out = CNil;
}
impl<A, RA> SubN<CNil> for CCons<A, RA> {
    type Out = CCons<A, RA>;
}
// No `SubN<CCons<..>> for CNil`: a trimmed non-empty list has a non-zero entry,
// which would go negative.
impl<A: SubN<B>, RA: SubN<RB>, B, RB> SubN<CCons<B, RB>> for CCons<A, RA> {
    type Out = CCons<<A as SubN<B>>::Out, <RA as SubN<RB>>::Out>;
}

/// `Self - Rhs` on forms, trimmed.
// Carries `SubN`'s message, for the compilers that report this bound.
#[diagnostic::on_unimplemented(
    message = "cannot subtract: the right side is not proven to be at most the left",
    note = "the right side must be at most the left in every term, as in `(A + B) - A`; subtract the `value()`s for a plain `usize`"
)]
pub trait SubForm<Rhs> {
    /// The difference form.
    type Out;
}
impl<P, Q> SubForm<Q> for P
where
    P: SubN<Q>,
    <P as SubN<Q>>::Out: Trim,
{
    type Out = <<P as SubN<Q>>::Out as Trim>::Out;
}

// ---------------------------------------------------------------------------
// Scaling by a static
// ---------------------------------------------------------------------------

/// `Self * K` on forms, for a static `K`. May leave trailing zeros, so callers
/// must [`Trim`].
pub trait ScaleN<K> {
    /// The scaled form.
    type Out;
}
// One impl, as for `AddN`.
impl<A: Static, K: Nat> ScaleN<K> for A
where
    K: TimesStatic<A>,
{
    type Out = <K as TimesStatic<A>>::Out;
}

/// `A * Self`, for a static entry `A`.
pub trait TimesStatic<A> {
    /// The product.
    type Out;
}
impl<A: StaticMul<B>, B: Static> TimesStatic<A> for B {
    type Out = <A as StaticMul<B>>::Out;
}
impl<K> ScaleN<K> for CNil {
    type Out = CNil;
}
impl<A: ScaleN<K>, R: ScaleN<K>, K> ScaleN<K> for CCons<A, R> {
    type Out = CCons<<A as ScaleN<K>>::Out, <R as ScaleN<K>>::Out>;
}

// ---------------------------------------------------------------------------
// Canonicalisation: which type spells this form
// ---------------------------------------------------------------------------

/// Maps a form to the one number type that spells it in context `X`: the
/// empty form is `U0`, a constant alone is that number, and a form with a
/// label in it is a `Poly`. A single label is a `Poly` too, so `a + 0` is
/// `a`'s own type, `Dynamic<Cx, Ix>`, because the forms are equal.
pub trait Canon<X: MaybeContext>: Form {
    /// The canonical number.
    type Out: Nat;
}

/// The canonical number for the form `T` in context `X`.
pub type Canonical<T, X> = <T as Canon<X>>::Out;

impl<X: MaybeContext> Canon<X> for CNil {
    type Out = U0;
}
// A constant alone is that number. It may be a number of a lower context, in
// its own type: this is how a result with no label of the higher context drops
// back to the context it came from.
impl<X: MaybeContext, C: Nat> Canon<X> for CCons<C, CNil> {
    type Out = C;
}
// Degree one or higher is always a polynomial, a single label included.
impl<X, C, D1, R> Canon<X> for CCons<C, CCons<D1, R>>
where
    Self: Form,
    X: SpellIn<Self>,
{
    type Out = <X as SpellIn<Self>>::Poly;
}

// ---------------------------------------------------------------------------
// Two numbers at once
// ---------------------------------------------------------------------------
//
// Each operation on two numbers lifts both, joins their contexts, combines the
// forms, and spells the result in the joined context. `subst` adds
// and multiplies through `LiftAdd` and `LiftMul`; `+`, `*` and `-` on a
// `Poly` (`core::ops`) take the shorter way below, "Two labeled numbers, with
// few goals that name a context", and `NatCmp` of two `Poly`s joins their
// contexts and compares the forms directly (`CmpPolyLhs` in `crate::poly`).
//
// The join, `JoinContext`, depends on the two contexts only, so the compiler
// works it out once per pair of contexts. It says how to lift the two sides
// (`HowJoined`), and that picks one impl of the operation's `*How` trait, which
// lifts, combines and spells. Picking a lifting for each side separately, then
// lifting each through a trait of its own, cost about 6% more time to check
// polynomial arithmetic, and one trait per operation and pair of contexts cost
// more for many small operations.

// The operations for each way of lifting: `$l` and `$r` are the forms of
// `A` and `B` in the shared context `X`.
macro_rules! ops_by_lifting {
    ($([$($g:tt)*] $how:ty; $l:ty, $r:ty;)+) => {$(
        impl<$($g)*, X: MaybeContext> AddHow<A, B, X> for $how
        where
            $l: AddN<$r>,
            <$l as AddN<$r>>::Out: Canon<X>,
        {
            type Out = Canonical<<$l as AddN<$r>>::Out, X>;
        }
        impl<$($g)*, X: MaybeContext> MulHow<A, B, X> for $how
        where
            $l: MulForm<$r>,
            <$l as MulForm<$r>>::Out: Canon<X>,
        {
            type Out = Canonical<<$l as MulForm<$r>>::Out, X>;
        }
    )+};
}

/// `A + B` in the shared context `X`, lifted as `Self` says.
pub trait AddHow<A, B, X> {
    /// The sum.
    type Out: Nat;
}
/// `A * B` in the shared context `X`, lifted as `Self` says.
pub trait MulHow<A, B, X> {
    /// The product.
    type Out: Nat;
}
ops_by_lifting! {
    [A: Lift, B: Lift] OwnForms; <A as Lift>::Out, <B as Lift>::Out;
    [A, B: Lift] LhsConst; CCons<A, CNil>, <B as Lift>::Out;
    [A: Lift, B] RhsConst; <A as Lift>::Out, CCons<B, CNil>;
}

// ---------------------------------------------------------------------------
// Two labeled numbers, with few goals that name a context
// ---------------------------------------------------------------------------
//
// The compiler keeps what it proved about a goal across functions only when
// the goal's types are the same, lifetimes aside. A goal that names a context
// whose key is the function's own is proved anew in every function, so the
// operator impls for `Poly` name the contexts in as few goals as they can: one
// join per pair of contexts (`JoinPair`), the same in every operation of a
// function, then the operation on the forms, which names no context when both
// sides are their own forms. A sum or a product keeps a label, so it is
// `Poly<X, V>` at once; only a difference is spelled (`Spell`), since it may
// lose every label.
//
// The join gives only how to lift the two sides, which also says which
// context the result is in, and the operation on the forms takes the two
// contexts and two forms, each once. Every projection in these impls is
// normalized anew at each operation, in type checking and again in the borrow
// checker, and a large type in it is walked each time: `JoinPair::Higher` as a
// second projection, and `Poly<C, T>` beside `T` as parameters, cost 2% of the
// check of 100 functions of add/mul trees.
//
// And each of those goals matches one impl only. With two impls whose headers
// fit, the compiler proves the bounds of each to choose, then proves the
// winner's again to use it, all of it anew in each function. So no impl of
// these traits has a bare type parameter for `Self` (the static impls are one
// per digit head), and the right side is dispatched by its head
// (`PolyPlus`, `StaticPlus` and the like). Measured on 100 functions of
// random add/mul trees, the blanket static impls cost about 12% of the check.

/// Spells the trimmed form `Self` as a number of the context `X`: the empty
/// form is `U0`, a constant alone is that number, and a form with a label is
/// `Poly<X, Self>`. [`Canon`] with the bare context, in one step.
pub trait Spell<X>: Form {
    /// The canonical number.
    type Out: Nat;
}
impl<X> Spell<X> for CNil {
    type Out = U0;
}
impl<X, C: Nat> Spell<X> for CCons<C, CNil> {
    type Out = C;
}
impl<X, C, D1, R> Spell<X> for CCons<C, CCons<D1, R>> {
    type Out = Poly<X, Self>;
}

/// Joins the contexts `(A, B)` of two labeled numbers: how to lift the two
/// sides into the one with the larger key, which that also names. [`JoinIn`]
/// for two contexts, by the bare context types.
#[diagnostic::on_unimplemented(
    message = "cannot combine numbers of these two contexts here",
    label = "numbers of another context",
    note = "numbers of two contexts combine when the order of their keys is known here",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`",
    note = "two contexts with one key combine only when they are one type"
)]
pub trait JoinPair {
    /// How to lift the two sides: [`OwnForms`], [`LhsConst`] or [`RhsConst`].
    type How;
}
impl<A, B> JoinPair for (A, B)
where
    A: Context,
    B: Context,
    <A as Context>::Key: KeyCmp<<B as Context>::Key>,
    (A, B): JoinByKey<KeyOrder<A, B>>,
{
    type How = <(A, B) as JoinByKey<KeyOrder<A, B>>>::How;
}

// The operations on two labeled numbers of the contexts `A` and `B`, of forms
// `TA` and `TB`, for each way of lifting, spelled in the context `$x`, the one
// with the larger key (`A` when both are one). With `OwnForms` the goals on
// forms name no context.
macro_rules! ops_on_forms {
    ($($how:ty; $x:ident; $l:ty, $r:ty;)+) => {$(
        impl<A, TA, B, TB> AddJoined<A, TA, B, TB> for $how
        where
            $l: AddN<$r>,
            <$l as AddN<$r>>::Out: Form,
        {
            type Out = Poly<$x, <$l as AddN<$r>>::Out>;
        }
        impl<A, TA, B, TB> SubJoined<A, TA, B, TB> for $how
        where
            $l: SubForm<$r>,
            <$l as SubForm<$r>>::Out: Spell<$x>,
        {
            type Out = <<$l as SubForm<$r>>::Out as Spell<$x>>::Out;
        }
        impl<A, TA, B, TB> MulJoined<A, TA, B, TB> for $how
        where
            $l: MulForm<$r>,
            <$l as MulForm<$r>>::Out: Form,
        {
            type Out = Poly<$x, <$l as MulForm<$r>>::Out>;
        }
    )+};
}

/// A number of the context `A` and form `TA` plus one of `B` and `TB`, lifted
/// as `Self` says.
pub trait AddJoined<A, TA, B, TB> {
    /// The sum.
    type Out: Nat;
}
/// A number of the context `A` and form `TA` minus one of `B` and `TB`,
/// lifted as `Self` says.
// Carries `SubN`'s message, for the compilers that report this bound.
#[diagnostic::on_unimplemented(
    message = "cannot subtract: the right side is not proven to be at most the left",
    note = "the right side must be at most the left in every term, as in `(A + B) - A`; subtract the `value()`s for a plain `usize`"
)]
pub trait SubJoined<A, TA, B, TB> {
    /// The difference.
    type Out: Nat;
}
/// A number of the context `A` and form `TA` times one of `B` and `TB`, lifted
/// as `Self` says.
pub trait MulJoined<A, TA, B, TB> {
    /// The product.
    type Out: Nat;
}
ops_on_forms! {
    OwnForms; A; TA, TB;
    LhsConst; B; CCons<Poly<A, TA>, CNil>, TB;
    RhsConst; A; TA, CCons<Poly<B, TB>, CNil>;
}

// `Poly<C, T> ⊕ Self`, one trait per operation, with an impl for each head a
// right side can have: each digit type and `Poly`. So the compiler finds one
// impl by the right side's head and never weighs two, which would prove the
// winner's bounds twice: once to choose it, once to use it. A static right
// side needs no join: its form names no context.
macro_rules! poly_rhs {
    ($($trait:ident, $joined:ident, $op:ident, $zero:ty, $wrap:ident, $doc:literal, #[$diag:meta];)+) => {$(
        #[doc = $doc]
        // `Self` is the right side; the messages name the operation.
        #[$diag]
        pub trait $trait<C, T> {
            /// The result.
            type Out: Nat;
        }
        impl<C, T, D, U> $trait<C, T> for Poly<D, U>
        where
            (C, D): JoinPair,
            <(C, D) as JoinPair>::How: $joined<C, T, D, U>,
        {
            type Out = <<(C, D) as JoinPair>::How as $joined<C, T, D, U>>::Out;
        }
        impl<C, T: Form> $trait<C, T> for Z {
            type Out = $zero;
        }
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D0<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D1<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D2<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D3<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D4<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D5<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D6<N>, N);
        poly_rhs!(@static $wrap, $trait, $op, crate::digits::D7<N>, N);
    )+};
    (@static spell, $trait:ident, $op:ident, $digit:ty $(, $n:ident)?) => {
        impl<C, T $(, $n)?> $trait<C, T> for $digit
        where
            $digit: Lift,
            T: $op<<$digit as Lift>::Out>,
            <T as $op<<$digit as Lift>::Out>>::Out: Spell<C>,
        {
            type Out = <<T as $op<<$digit as Lift>::Out>>::Out as Spell<C>>::Out;
        }
    };
    // A sum or a product with a non-zero constant keeps every label.
    (@static poly, $trait:ident, $op:ident, $digit:ty $(, $n:ident)?) => {
        impl<C, T $(, $n)?> $trait<C, T> for $digit
        where
            $digit: Lift,
            T: $op<<$digit as Lift>::Out>,
            <T as $op<<$digit as Lift>::Out>>::Out: Form,
        {
            type Out = Poly<C, <T as $op<<$digit as Lift>::Out>>::Out>;
        }
    };
}
// `A ⊕ Self` for a static `A`, one trait per operation, with an impl per head
// of `Self`, as for `PolyPlus`.
macro_rules! static_rhs {
    ($($trait:ident, $st:path, $doc:literal;)+) => {$(
        #[doc = $doc]
        pub trait $trait<A> {
            /// The result.
            type Out: Nat;
        }
        static_rhs!(@one $trait, $st, Z);
        static_rhs!(@one $trait, $st, crate::digits::D0<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D1<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D2<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D3<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D4<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D5<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D6<M>, M);
        static_rhs!(@one $trait, $st, crate::digits::D7<M>, M);
    )+};
    (@one $trait:ident, $st:path, $digit:ty $(, $m:ident)?) => {
        impl<A $(, $m)?> $trait<A> for $digit
        where
            $digit: Static,
            A: $st,
        {
            type Out = <A as $st>::Out;
        }
    };
}
static_rhs! {
    StaticPlus, StaticAdd<Self>, "`A + Self`, for a static `A`.";
    StaticTimes, StaticMul<Self>, "`A * Self`, for a static `A`.";
    StaticMinus, StaticSub<Self>, "`A - Self`, for a static `A`.";
}
impl<A: Static, D, U: Form> StaticPlus<A> for Poly<D, U>
where
    A: Lift,
    <A as Lift>::Out: AddN<U>,
    <<A as Lift>::Out as AddN<U>>::Out: Form,
{
    type Out = Poly<D, <<A as Lift>::Out as AddN<U>>::Out>;
}
impl<A: Static, D, U: Form> StaticTimes<A> for Poly<D, U>
where
    A: Lift,
    <A as Lift>::Out: MulForm<U>,
    <<A as Lift>::Out as MulForm<U>>::Out: Spell<D>,
{
    type Out = <<<A as Lift>::Out as MulForm<U>>::Out as Spell<D>>::Out;
}

poly_rhs! {
    PolyPlus, AddJoined, AddN, Poly<C, T>, poly, "`Poly<C, T> + Self`.",
    #[diagnostic::on_unimplemented(
        message = "cannot add `{Self}` to a number of the context `{C}`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`"
    )];
    PolyMinus, SubJoined, SubForm, Poly<C, T>, spell, "`Poly<C, T> - Self`.",
    #[diagnostic::on_unimplemented(
        message = "cannot subtract `{Self}` from a number of the context `{C}`",
    note = "the right side must be at most the left in every term, as in `(A + B) - A`; subtract the `value()`s for a plain `usize`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`"
    )];
    PolyTimes, MulJoined, MulForm, U0, poly, "`Poly<C, T> * Self`.",
    #[diagnostic::on_unimplemented(
        message = "cannot multiply a number of the context `{C}` by `{Self}`",
    note = "labeled numbers combine when the order of their contexts' keys is known here; two contexts with one key combine only when they are one type",
    note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`"
    )];
}

/// `Self + Rhs`, as the number type that spells it.
pub trait LiftAdd<Rhs> {
    /// The sum.
    type Out: Nat;
}
impl<A, B> LiftAdd<B> for A
where
    A: ContextOf,
    B: ContextOf,
    <A as ContextOf>::Out: JoinContext<<B as ContextOf>::Out>,
    HowJoined<A, B>: AddHow<A, B, SharedContext<A, B>>,
{
    type Out = <HowJoined<A, B> as AddHow<A, B, SharedContext<A, B>>>::Out;
}

/// `Self * Rhs`, as the number type that spells it.
pub trait LiftMul<Rhs> {
    /// The product.
    type Out: Nat;
}
impl<A, B> LiftMul<B> for A
where
    A: ContextOf,
    B: ContextOf,
    <A as ContextOf>::Out: JoinContext<<B as ContextOf>::Out>,
    HowJoined<A, B>: MulHow<A, B, SharedContext<A, B>>,
{
    type Out = <HowJoined<A, B> as MulHow<A, B, SharedContext<A, B>>>::Out;
}

// ---------------------------------------------------------------------------
// Comparison: pointwise domination
// ---------------------------------------------------------------------------

/// How the label parts of two forms relate.
pub trait Rel: 'static {}
/// All entries are equal.
pub struct REq;
/// Every left entry is at least the right one, and one is larger.
pub struct RGe;
/// Every right entry is at least the left one, and one is larger.
pub struct RLe;
/// Each side has an entry larger than the other's.
pub struct RUn;
impl Rel for REq {}
impl Rel for RGe {}
impl Rel for RLe {}
impl Rel for RUn {}

/// Combines two independent relations.
pub trait Join<Rhs: Rel>: Rel {
    /// The combined relation.
    type Out: Rel;
}
impl Join<REq> for REq {
    type Out = REq;
}
impl Join<RGe> for REq {
    type Out = RGe;
}
impl Join<RLe> for REq {
    type Out = RLe;
}
impl Join<RUn> for REq {
    type Out = RUn;
}
impl Join<REq> for RGe {
    type Out = RGe;
}
impl Join<RGe> for RGe {
    type Out = RGe;
}
impl Join<RLe> for RGe {
    type Out = RUn;
}
impl Join<RUn> for RGe {
    type Out = RUn;
}
impl Join<REq> for RLe {
    type Out = RLe;
}
impl Join<RGe> for RLe {
    type Out = RUn;
}
impl Join<RLe> for RLe {
    type Out = RLe;
}
impl Join<RUn> for RLe {
    type Out = RUn;
}
impl Join<REq> for RUn {
    type Out = RUn;
}
impl Join<RGe> for RUn {
    type Out = RUn;
}
impl Join<RLe> for RUn {
    type Out = RUn;
}
impl Join<RUn> for RUn {
    type Out = RUn;
}

/// Turns a coefficient comparison into a [`Rel`].
pub trait AsRel: Ordering {
    /// The relation.
    type Out: Rel;
}
impl AsRel for Less {
    type Out = RLe;
}
impl AsRel for Equal {
    type Out = REq;
}
impl AsRel for Greater {
    type Out = RGe;
}
// A coefficient of a lower context may compare only in part. "At most" counts
// as the right side dominating: that is all `RLe` is used for.
impl AsRel for AtMost {
    type Out = RLe;
}
impl AsRel for AtLeast {
    type Out = RGe;
}
impl AsRel for core::cmp::Ordering {
    type Out = RUn;
}

/// Compares two forms entry-wise, at any depth.
pub trait CmpN<Rhs> {
    /// The relation.
    type Out: Rel;
}
// One impl, as for `AddN`.
impl<A: Static, B: Nat> CmpN<B> for A
where
    B: CmpWithStatic<A>,
    <B as CmpWithStatic<A>>::Out: AsRel,
{
    type Out = <<B as CmpWithStatic<A>>::Out as AsRel>::Out;
}

/// `A` compared with `Self`, for a static entry `A`.
pub trait CmpWithStatic<A> {
    /// The ordering.
    type Out: Ordering;
}
impl<A: StaticCmp<B>, B: Static> CmpWithStatic<A> for B {
    type Out = <A as StaticCmp<B>>::Out;
}
impl CmpN<CNil> for CNil {
    type Out = REq;
}
// A trimmed non-empty form has a non-zero somewhere, so it strictly dominates
// the all-zero one.
impl<B, RB> CmpN<CCons<B, RB>> for CNil {
    type Out = RLe;
}
impl<A, RA> CmpN<CNil> for CCons<A, RA> {
    type Out = RGe;
}
impl<A, RA, B, RB> CmpN<CCons<B, RB>> for CCons<A, RA>
where
    A: CmpN<B>,
    RA: CmpN<RB>,
    <A as CmpN<B>>::Out: Join<<RA as CmpN<RB>>::Out>,
{
    type Out = <<A as CmpN<B>>::Out as Join<<RA as CmpN<RB>>::Out>>::Out;
}

/// Combines the constants' ordering with the labels' relation. A larger
/// constant is strictly larger; a larger label coefficient is not, since the
/// label may be zero.
pub trait Combine<R: Rel>: Ordering {
    /// How the two polynomials compare.
    type Out: Ordering;
}
impl Combine<REq> for Less {
    type Out = Less;
}
impl Combine<REq> for Equal {
    type Out = Equal;
}
impl Combine<REq> for Greater {
    type Out = Greater;
}
impl Combine<RGe> for Less {
    type Out = core::cmp::Ordering;
}
impl Combine<RGe> for Equal {
    type Out = AtLeast;
}
impl Combine<RGe> for Greater {
    type Out = Greater;
}
impl Combine<RLe> for Less {
    type Out = Less;
}
impl Combine<RLe> for Equal {
    type Out = AtMost;
}
impl Combine<RLe> for Greater {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for Less {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for Equal {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for Greater {
    type Out = core::cmp::Ordering;
}
// A constant of a lower context may compare only in part.
impl Combine<REq> for AtMost {
    type Out = AtMost;
}
impl Combine<REq> for AtLeast {
    type Out = AtLeast;
}
impl Combine<REq> for core::cmp::Ordering {
    type Out = core::cmp::Ordering;
}
impl Combine<RLe> for AtMost {
    type Out = AtMost;
}
impl Combine<RLe> for AtLeast {
    type Out = core::cmp::Ordering;
}
impl Combine<RLe> for core::cmp::Ordering {
    type Out = core::cmp::Ordering;
}
impl Combine<RGe> for AtMost {
    type Out = core::cmp::Ordering;
}
impl Combine<RGe> for AtLeast {
    type Out = AtLeast;
}
impl Combine<RGe> for core::cmp::Ordering {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for AtMost {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for AtLeast {
    type Out = core::cmp::Ordering;
}
impl Combine<RUn> for core::cmp::Ordering {
    type Out = core::cmp::Ordering;
}

/// Compares two constants: static numbers, or numbers of lower contexts.
pub trait CmpLeaf<Rhs> {
    /// The ordering.
    type Out: Ordering;
}
impl<A: Static, B: Nat> CmpLeaf<B> for A
where
    B: CmpWithStatic<A>,
{
    type Out = <B as CmpWithStatic<A>>::Out;
}

/// Compares the constants and the rest separately, then combines the results.
pub trait CmpVia<Rhs> {
    /// The ordering.
    type Out: Ordering;
}
impl<P, Q> CmpVia<Q> for P
where
    P: Head + Tail,
    Q: Head + Tail,
    <P as Head>::Out: CmpLeaf<<Q as Head>::Out>,
    <P as Tail>::Out: CmpN<<Q as Tail>::Out>,
    <<P as Head>::Out as CmpLeaf<<Q as Head>::Out>>::Out:
        Combine<<<P as Tail>::Out as CmpN<<Q as Tail>::Out>>::Out>,
{
    type Out = <<<P as Head>::Out as CmpLeaf<<Q as Head>::Out>>::Out as Combine<
        <<P as Tail>::Out as CmpN<<Q as Tail>::Out>>::Out,
    >>::Out;
}

/// `Self` compared with `Rhs`, on forms.
pub trait CmpForm<Rhs> {
    /// The ordering.
    type Out: Ordering;
}
// Gated like the digit tables it depends on. Every other impl here is generic
// enough for its obligations to be deferred; this one is wholly concrete, so
// rustdoc resolves it eagerly and finds no `StaticCmp` to resolve it with —
// those impls being `#[cfg(not(doc))]` themselves.
#[cfg(not(doc))]
impl CmpForm<CNil> for CNil {
    type Out = <CNil as CmpVia<CNil>>::Out;
}
impl<B, RB> CmpForm<CCons<B, RB>> for CNil
where
    CNil: CmpVia<CCons<B, RB>>,
{
    type Out = <CNil as CmpVia<CCons<B, RB>>>::Out;
}
impl<A, RA> CmpForm<CNil> for CCons<A, RA>
where
    CCons<A, RA>: CmpVia<CNil>,
{
    type Out = <CCons<A, RA> as CmpVia<CNil>>::Out;
}
impl<A, RA, B, RB> CmpForm<CCons<B, RB>> for CCons<A, RA>
where
    CCons<A, RA>: CmpVia<CCons<B, RB>>,
{
    type Out = <CCons<A, RA> as CmpVia<CCons<B, RB>>>::Out;
}

// ---------------------------------------------------------------------------
// Multiplication: the graded convolution
// ---------------------------------------------------------------------------
//
// Two levels. `MulB` multiplies one block by one block; `Conv` convolves the
// degree lists, since the product's degree-`n` block is the sum over
// `i + j == n` of block products.
//
// The block recursion peels the lowest label `b` from both operands. Writing
// `A = z*Ah + At` and `B = z*Bh + Bt` for `z = z_b`, with the heads ranging
// over labels `>= b` and the tails over labels `>= b+1`:
//
// ```text
// head = [Ah*Bh] + Ah*rebase(Bt) + rebase(At)*Bh
// tail = At*Bt
// ```
//
// where `[X]` is the one-element list, `z*X` in this layout. The `Rebase`
// calls matter because the cross terms multiply operands indexed from
// different labels; scaling is frame-free, so a degree-1 operand never
// exercises them.

/// Turns a block indexed from label `b+1` into one indexed from `b`, by adding
/// a zero slot in front. A plain number has no slots and is unchanged.
pub trait Rebase {
    /// The block in the outer frame.
    type Out;
}
impl Rebase for CNil {
    type Out = CNil;
}
impl<X0: ZeroOf, R> Rebase for CCons<X0, R> {
    type Out = CCons<<X0 as ZeroOf>::Zero, CCons<X0, R>>;
}

/// One block times one block, of any two degrees.
pub trait MulB<Rhs> {
    /// The product block, of the summed degree.
    type Out;
}
// Degree zero on either side is scaling, which is frame-free.
// Every entry times a static one goes through one impl, as for `AddN`.
impl<A: Static, B: Nat> MulB<B> for A
where
    B: TimesStatic<A>,
{
    type Out = <B as TimesStatic<A>>::Out;
}
impl<A: Static> MulB<CNil> for A {
    type Out = CNil;
}
impl<A: Static, B, R> MulB<CCons<B, R>> for A
where
    CCons<B, R>: ScaleN<A>,
{
    type Out = <CCons<B, R> as ScaleN<A>>::Out;
}
impl<A, R, B: Nat> MulB<B> for CCons<A, R>
where
    CCons<A, R>: ScaleN<B>,
{
    type Out = <CCons<A, R> as ScaleN<B>>::Out;
}
// Zero absorbs.
impl<B: Nat> MulB<B> for CNil {
    type Out = CNil;
}
impl MulB<CNil> for CNil {
    type Out = CNil;
}
impl<B, R> MulB<CCons<B, R>> for CNil {
    type Out = CNil;
}
impl<A, R> MulB<CNil> for CCons<A, R> {
    type Out = CNil;
}
// The recursion. It terminates on the summed degree: the three head products
// each drop a degree, and the tail product keeps the degree but shortens both
// lists.
impl<Ah, At, Bh, Bt> MulB<CCons<Bh, Bt>> for CCons<Ah, At>
where
    Ah: MulB<Bh> + MulB<<Bt as Rebase>::Out>,
    Bt: Rebase,
    At: Rebase + MulB<Bt>,
    <At as Rebase>::Out: MulB<Bh>,
    <Ah as MulB<<Bt as Rebase>::Out>>::Out: AddN<<<At as Rebase>::Out as MulB<Bh>>::Out>,
    CCons<<Ah as MulB<Bh>>::Out, CNil>:
        AddN<
            <<Ah as MulB<<Bt as Rebase>::Out>>::Out as AddN<
                <<At as Rebase>::Out as MulB<Bh>>::Out,
            >>::Out,
        >,
{
    type Out = CCons<
        <CCons<<Ah as MulB<Bh>>::Out, CNil> as AddN<
            <<Ah as MulB<<Bt as Rebase>::Out>>::Out as AddN<
                <<At as Rebase>::Out as MulB<Bh>>::Out,
            >>::Out,
        >>::Out,
        <At as MulB<Bt>>::Out,
    >;
}

/// Multiplies every block of a degree list by one fixed block.
pub trait MapMulB<K> {
    /// The mapped list.
    type Out;
}
impl<K> MapMulB<K> for CNil {
    type Out = CNil;
}
impl<K, A, R> MapMulB<K> for CCons<A, R>
where
    K: MulB<A>,
    R: MapMulB<K>,
{
    type Out = CCons<<K as MulB<A>>::Out, <R as MapMulB<K>>::Out>;
}

/// Raises every degree by one, putting `Zero` in the new slot. `Zero` must
/// match that degree (`U0` at degree zero, `CNil` above), so the caller passes
/// it in.
pub trait ShiftWith<Zero> {
    /// The shifted degree list.
    type Out;
}
impl<Zero> ShiftWith<Zero> for CNil {
    type Out = CNil;
}
impl<Zero, A, R> ShiftWith<Zero> for CCons<A, R> {
    type Out = CCons<Zero, CCons<A, R>>;
}

/// Multiplies two degree lists: `P * Q = P0 * Q + x * (P' * Q)`, where `x`
/// raises the degree by one.
pub trait Conv<Rhs> {
    /// The product's degree list.
    type Out;
}
impl<Q: Form> Conv<Q> for CNil {
    type Out = CNil;
}
impl<P0, P2, Q> Conv<Q> for CCons<P0, P2>
where
    Q: Form + MapMulB<P0>,
    P0: ZeroOf,
    P2: Conv<Q>,
    <P2 as Conv<Q>>::Out: ShiftWith<<P0 as ZeroOf>::Zero>,
    <Q as MapMulB<P0>>::Out: AddN<<<P2 as Conv<Q>>::Out as ShiftWith<<P0 as ZeroOf>::Zero>>::Out>,
{
    type Out = <<Q as MapMulB<P0>>::Out as AddN<
        <<P2 as Conv<Q>>::Out as ShiftWith<<P0 as ZeroOf>::Zero>>::Out,
    >>::Out;
}

/// `Self * Rhs` on forms, trimmed.
pub trait MulForm<Rhs> {
    /// The product form.
    type Out;
}
impl<P, Q> MulForm<Q> for P
where
    P: Conv<Q>,
    <P as Conv<Q>>::Out: Trim,
{
    type Out = <<P as Conv<Q>>::Out as Trim>::Out;
}

// ---------------------------------------------------------------------------
// Min and max, where the comparison decides them
// ---------------------------------------------------------------------------
//
// These have no normal form of their own, but they do not need one: whenever
// `CmpForm` decides which side is larger, the answer *is* one of the operands.
// `min(a, a + b) == a` falls out of `AtMost` — `b` may be zero, and `a` is
// still the smaller either way. An undecided comparison has no impl, so min
// and max of such numbers do not compile.

/// The smaller of `A` and `B`, when the ordering decides it.
pub trait PickMin<A, B>: Ordering {
    /// The smaller operand.
    type Out: Nat;
}

/// The larger of `A` and `B`, when the ordering decides it.
pub trait PickMax<A, B>: Ordering {
    /// The larger operand.
    type Out: Nat;
}

// `Equal` picks the left; the two are the same type, so the choice is not one.
impl<A: Nat, B> PickMin<A, B> for Less {
    type Out = A;
}
impl<A: Nat, B> PickMin<A, B> for Equal {
    type Out = A;
}
impl<A: Nat, B> PickMin<A, B> for AtMost {
    type Out = A;
}
impl<A, B: Nat> PickMin<A, B> for Greater {
    type Out = B;
}
impl<A, B: Nat> PickMin<A, B> for AtLeast {
    type Out = B;
}

impl<A, B: Nat> PickMax<A, B> for Less {
    type Out = B;
}
impl<A: Nat, B> PickMax<A, B> for Equal {
    type Out = A;
}
impl<A, B: Nat> PickMax<A, B> for AtMost {
    type Out = B;
}
impl<A: Nat, B> PickMax<A, B> for Greater {
    type Out = A;
}
impl<A: Nat, B> PickMax<A, B> for AtLeast {
    type Out = A;
}

// ---------------------------------------------------------------------------
// Coefficients from a lower context
// ---------------------------------------------------------------------------
//
// A coefficient may be a labeled number of a lower context, a `Poly`, in its
// own type; zero is still `Z` and one is still `U1`.
// These impls sit beside the ones for static coefficients and never overlap
// them, since a `Poly` is not `Static`. Each works a coefficient out with the
// arithmetic on numbers, which joins the contexts in turn, so a coefficient
// stays in the simplest type that fits. A static coefficient minus a labeled
// one is never proven, so it has no impl.
//
// Such a coefficient is not the zero type, but its value may be zero, so
// comparing it says "at most" or "at least" where a static one would say
// "less" or "greater"; `AsRel` and `Combine` take those answers.

macro_rules! lower_coefficients {
    ($([$($g:tt)*] $leaf:ty;)+) => {$(
        impl<$($g)*> IsZero for $leaf {
            type Out = crate::algebra::logic::False;
        }
        impl<$($g)*> Trim for $leaf {
            type Out = $leaf;
        }
        impl<$($g)*> ZeroOf for $leaf {
            type Zero = U0;
        }
        impl<$($g)*> Rebase for $leaf {
            type Out = $leaf;
        }

        impl<$($g)*, B: Nat> AddN<B> for $leaf
        where
            $leaf: core::ops::Add<B>,
        {
            type Out = Sum<$leaf, B>;
        }
        impl<$($g)*, A: Static> PlusStatic<A> for $leaf
        where
            A: core::ops::Add<$leaf>,
        {
            type Out = Sum<A, $leaf>;
        }

        impl<$($g)*, B: Nat> SubN<B> for $leaf
        where
            $leaf: core::ops::Sub<B>,
        {
            type Out = Diff<$leaf, B>;
        }

        impl<$($g)*, K: Nat> ScaleN<K> for $leaf
        where
            $leaf: core::ops::Mul<K>,
        {
            type Out = Prod<$leaf, K>;
        }
        impl<$($g)*, A: Static> TimesStatic<A> for $leaf
        where
            A: core::ops::Mul<$leaf>,
        {
            type Out = Prod<A, $leaf>;
        }

        impl<$($g)*, B: Nat> MulB<B> for $leaf
        where
            $leaf: core::ops::Mul<B>,
        {
            type Out = Prod<$leaf, B>;
        }
        impl<$($g)*> MulB<CNil> for $leaf {
            type Out = CNil;
        }
        impl<$($g)*, B, R> MulB<CCons<B, R>> for $leaf
        where
            CCons<B, R>: ScaleN<$leaf>,
        {
            type Out = <CCons<B, R> as ScaleN<$leaf>>::Out;
        }

        impl<$($g)*, B: Nat> CmpN<B> for $leaf
        where
            $leaf: NatCmp<B>,
            Compare<$leaf, B>: AsRel,
        {
            type Out = <Compare<$leaf, B> as AsRel>::Out;
        }
        impl<$($g)*, A: Static> CmpWithStatic<A> for $leaf
        where
            A: NatCmp<$leaf>,
        {
            type Out = Compare<A, $leaf>;
        }
        impl<$($g)*, B: Nat> CmpLeaf<B> for $leaf
        where
            $leaf: NatCmp<B>,
        {
            type Out = Compare<$leaf, B>;
        }
    )+};
}
lower_coefficients! {
    [Lc, Lt: Form] Poly<Lc, Lt>;
}

// The literal normal forms, pinned here rather than in `tests/label.rs` because
// `CCons` and `CNil` are not public. Spelling a form out is the point: a bug in
// the machinery that builds it changes the annotation and the test fails,
// where a `same_type` between two expressions that both walk the machinery
// would move with the bug. Clippy counts that nesting as complexity; here it
// is the assertion.
#[cfg(test)]
#[allow(clippy::type_complexity)]
mod tests {
    use super::*;
    use crate::algebra::{U2, U5};
    use crate::nat::{Dynamic, Label};
    #[allow(unused_imports)]
    use std::format;

    fn same_type<T>(_: T, _: T) {}

    // Readable spellings for the coefficient lists a form is made of.
    type L1<A> = CCons<A, CNil>;
    type L2<A, B> = CCons<A, CCons<B, CNil>>;
    type L3<A, B, C> = CCons<A, CCons<B, CCons<C, CNil>>>;
    type L6<A, B, C, D, E, F> = CCons<A, CCons<B, CCons<C, CCons<D, CCons<E, CCons<F, CNil>>>>>>;

    /// The context of these tests' labels: one that `#[entype]` could make.
    type Grid = crate::scope::__private::Ctx<'static, RootKey>;

    type Rows = Dynamic<Grid, U0>;
    type Cols = Dynamic<Grid, U1>;

    /// A label of the context `C` holding `value`, for these tests only.
    fn label<C>(value: usize) -> Dynamic<C, U0> {
        Dynamic::<C, U0>::trusted(value)
    }

    #[test]
    fn the_keys_decide_not_the_order_of_the_numbers() {
        type Lower = crate::scope::__private::Ctx<'static, RootKey>;
        type Higher = crate::scope::__private::Ctx<'static, After<RootKey>>;
        // The number with the larger key is made first here.
        let k = label::<Higher>(5);
        let n = label::<Lower>(3);
        let nk = n + k;
        same_type(nk, k + n);
        same_type(nk - k, n);
        same_type(nk - n, k);
        // The result is in `k`'s context, which has the larger key.
        let _: Poly<Higher, _> = nk;
    }

    #[test]
    fn site_keys_compare_by_their_digits_above_the_root_key() {
        use crate::scope::__private::site::{End, S2, S3, S15};
        type At<K> = crate::scope::__private::Ctx<'static, K>;
        type Root = At<RootKey>;
        type Short = At<SiteKey<S3<End>>>;
        type Low = At<SiteKey<S3<S2<End>>>>;
        type High = At<SiteKey<S3<S15<End>>>>;
        type AfterLow = At<After<SiteKey<S3<S2<End>>>>>;
        let r = label::<Root>(1);
        let s = label::<Short>(2);
        let x = label::<Low>(3);
        let y = label::<High>(4);
        let v = label::<AfterLow>(5);
        let _: Poly<Short, _> = r + s;
        // Digits that start another key's are the smaller key.
        let _: Poly<Low, _> = s + x;
        let _: Poly<High, _> = y + x;
        // One level deeper than `Low`: above it, and below what is above it.
        let _: Poly<AfterLow, _> = v + x;
        let _: Poly<High, _> = v + y;
        same_type(r + s + x + y, y + (x + (s + r)));
    }

    #[test]
    fn distinct_products_have_distinct_forms() {
        // The degree-2 block is indexed by a non-decreasing pair, so `r*r` and
        // `r*c` occupy different slots. Every other degree-2 assertion, in
        // `tests/label.rs`, is a `same_type` between two expressions that both
        // walk the same machinery, so both sides move together under a bug;
        // these pin the literal forms, which is what makes them able to fail.
        let r = Rows::trusted(2);
        let c = Cols::trusted(3);

        // r*r: degree 2, row 0, offset 0.
        let _: Poly<Grid, L3<Z, CNil, L1<L1<U1>>>> = r * r;
        // r*c: degree 2, row 0, offset 1 — a different slot.
        let _: Poly<Grid, L3<Z, CNil, L1<L2<Z, U1>>>> = r * c;
        // c*c: degree 2, row 1, offset 0.
        let _: Poly<Grid, L3<Z, CNil, L2<CNil, L1<U1>>>> = c * c;

        assert_eq!((r * r).value(), 4);
        assert_eq!((r * c).value(), 6);
        assert_eq!((c * c).value(), 9);
    }

    #[test]
    fn a_label_is_a_one_in_its_slot() {
        // `Dynamic<Cx, Ix>` is the `Poly` of this form, so arithmetic that
        // leaves one label gives exactly the label's type. These pin the form
        // itself, which `same_type` between two labels cannot.
        let _: Poly<Grid, L2<Z, L1<U1>>> = Rows::trusted(2);
        let _: Poly<Grid, L2<Z, L2<Z, U1>>> = Cols::trusted(3);
        let _: Poly<Grid, L2<Z, L6<Z, Z, Z, Z, Z, U1>>> = Dynamic::<Grid, U5>::trusted(4);
        // Higher indices: `Static::Zeros` builds the slot from the digits,
        // here `U9 = 8 + 1` and `U16 = 8 * 2`.
        type Z4<T> = CCons<Z, CCons<Z, CCons<Z, CCons<Z, T>>>>;
        let _: Poly<Grid, L2<Z, Z4<Z4<CCons<Z, L1<U1>>>>>> =
            Dynamic::<Grid, crate::algebra::U9>::trusted(1);
        let _: Poly<Grid, L2<Z, Z4<Z4<Z4<Z4<L1<U1>>>>>>> =
            Dynamic::<Grid, crate::algebra::U16>::trusted(1);
        // And arithmetic that leaves one label lands on the same form.
        let r = Rows::trusted(2);
        let _: Poly<Grid, L2<Z, L2<Z, U1>>> = r + Cols::trusted(3) - r;
    }

    // `Label` reads the index back out of a label's form, for any index.
    #[test]
    fn a_labels_index_comes_back_out_of_its_form() {
        use crate::algebra::{U9, U16, U63};
        fn index<B: Label>(_: B) -> usize {
            B::Ix::USIZE
        }
        fn context<B: Label<Cx = Grid>>(_: B) {}
        assert_eq!(index(Rows::trusted(1)), 0);
        assert_eq!(index(Cols::trusted(1)), 1);
        assert_eq!(index(Dynamic::<Grid, U9>::trusted(1)), 9);
        assert_eq!(index(Dynamic::<Grid, U16>::trusted(1)), 16);
        assert_eq!(index(Dynamic::<Grid, U63>::trusted(1)), 63);
        context(Rows::trusted(1));
        // A label that arithmetic gave back is the same label.
        let r = Rows::trusted(2);
        let c = Cols::trusted(3);
        assert_eq!(index(r + c - r), 1);
    }

    #[test]
    fn debug_prints_the_value() {
        let r = Rows::trusted(2);
        let c = Cols::trusted(3);
        assert_eq!(format!("{r:?}"), "Poly(2)");
        assert_eq!(format!("{:?}", r + c - r), "Poly(3)");
        assert_eq!(format!("{:?}", r + c), "Poly(5)");
        assert_eq!(format!("{:?}", U2 * r), "Poly(4)");
        assert_eq!(format!("{:?}", r + U1), "Poly(3)");
        assert_eq!(format!("{:?}", r * r), "Poly(4)");
    }

    #[test]
    fn a_scaled_label_keeps_its_slot() {
        // `2*r` must stay a one-label polynomial with coefficient 2, not
        // become the label `r`: the forms differ, and the `same_type` tests in
        // `tests/label.rs` cannot tell it from a collapse.
        let r = Rows::trusted(3);
        let _: Poly<Grid, L2<Z, L1<U2>>> = U2 * r;
        assert_eq!((U2 * r).value(), 6);
    }

    #[test]
    fn labels_beyond_the_first_two_land_in_their_own_slots() {
        // The whole suite otherwise uses only label numbers 0 and 1, so the
        // dense positional indexing the normal form rests on was verified at
        // two positions. These reach the zeros a digit puts in front of a slot
        // (`Static::Zeros`) and three labels in one degree-1 block.
        type A = Dynamic<Grid, U2>;
        type B = Dynamic<Grid, U5>;
        let a = A::trusted(4);
        let b = B::trusted(7);
        let r = Rows::trusted(2);

        // Label 2 owns slot 2, label 5 owns slot 5 — of a six-slot block.
        let sum = a + b;
        let _: Poly<Grid, L2<Z, L6<Z, Z, U1, Z, Z, U1>>> = sum;
        assert_eq!(sum.value(), 11);

        // Three labels at once, which is what makes the survey saturate.
        let three = r + a + b;
        assert_eq!(three.value(), 13);
        same_type(three, b + (a + r));

        // A product across non-adjacent slots.
        assert_eq!((a * b).value(), 28);
        same_type(a * b, b * a);

        // And a lone high label is still exactly its own type.
        let _: B = b + U0;
        let _: B = U1 * b;
    }

    // Pins the table in `Poly`'s docs, so the docs cannot drift from the forms.
    #[test]
    fn the_forms_in_polys_docs() {
        use crate::algebra::U3;
        let a = Rows::trusted(2);
        let b = Cols::trusted(5);
        let _: Poly<Grid, L2<Z, L1<U1>>> = a;
        let _: Poly<Grid, L2<Z, L2<Z, U1>>> = b;
        let _: Poly<Grid, L2<Z, L2<U1, U1>>> = a + b;
        let _: Poly<Grid, L2<U3, L1<U1>>> = a + U3;
        let _: Poly<Grid, L2<Z, L2<Z, U2>>> = U2 * b;
        let _: Poly<Grid, L3<Z, CNil, L1<L1<U1>>>> = a * a;
        let _: Poly<Grid, L3<Z, CNil, L1<L2<Z, U1>>>> = a * b;
        let _: Poly<Grid, L3<U1, CNil, L2<CNil, L1<U1>>>> = b * b + U1;
        let _: Poly<Grid, L3<Z, L2<U1, U1>, L1<L2<Z, U1>>>> = a + b + a * b;
        let _: Cols = b + U0;
    }

    #[test]
    fn differences_are_exact_forms() {
        use crate::algebra::U3;
        let a = Rows::trusted(2);
        let b = Cols::trusted(5);
        // Removing a term gives back the rest, in normal form.
        let _: Cols = a + b - a;
        let _: Rows = a + U3 - U3;
        let _: Poly<Grid, L2<U1, L1<U1>>> = a + U3 - U2;
        let _: U3 = a + U3 - a;
        let _: U0 = a - a;
        let _: Poly<Grid, L3<Z, L1<U1>, L1<L2<Z, U1>>>> = a + a * b + b - b;
        assert_eq!((a + b - a).value(), 5);
        assert_eq!((a + U3 - U2).value(), 3);
        assert_eq!((a + a * b + b - b).value(), 12);
    }
}
