// Type-level booleans, which are internal, and the rest of the ordering
// markers, which `algebra` re-exports.
//
// `IsLess` and `IsAtMost` live in `algebra` itself; this module holds the rest
// of that set — `IsGreater`, `IsAtLeast`, `IsNotEqual` and `IsEqual` — each
// satisfiable only when the comparison is decided at compile time.
//
// There are no `A < B`-shaped traits: a bound is written directly as
// `A: NatCmp<B>, <A as NatCmp<B>>::Out: IsLess`, which says the same thing
// without a second layer of names to keep in step with the first.

use crate::algebra::*;
use core::fmt::Debug;

// ---------------------------------------------------------------------------
// Type-level booleans. Internal: no public operation produces one; they feed
// the digit-parity table and `Poly`'s zero checks.
// ---------------------------------------------------------------------------

/// A compile-time boolean. Only [`True`] and [`False`] implement it.
pub trait Bool: sealed::Sealed + Copy + Default + Debug + 'static {
    /// The value as a `bool`.
    const VALUE: bool;
}

/// The type-level `true`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct True;

/// The type-level `false`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct False;

impl sealed::Sealed for True {}
impl sealed::Sealed for False {}

impl Bool for True {
    const VALUE: bool = true;
}

impl Bool for False {
    const VALUE: bool = false;
}

// ---------------------------------------------------------------------------
// Tie-breaking, internal: what lets `NatCmp` recurse over digits.
// ---------------------------------------------------------------------------

/// Keeps `Less` or `Greater`, and turns [`Equal`] into `Fallback`.
/// [`NatCmp`] uses it to compare digit by digit.
pub trait BreakTie<Fallback: Ordering>: Ordering {
    /// The result.
    type Out: Ordering;
}

impl<F: Ordering> BreakTie<F> for Less {
    type Out = Less;
}

impl<F: Ordering> BreakTie<F> for Greater {
    type Out = Greater;
}

impl<F: Ordering> BreakTie<F> for Equal {
    type Out = F;
}

// ---------------------------------------------------------------------------
// The ordering markers `algebra` does not define itself.
// ---------------------------------------------------------------------------

/// The comparison results that mean "greater than".
///
/// As a bound, `Compare<A, B>: IsGreater` holds only where the types prove
/// `A > B`. [`Greater`] implements it.
pub trait IsGreater: Ordering {}

impl IsGreater for Greater {}

/// The comparison results that mean "greater than or equal".
///
/// As a bound, `Compare<A, B>: IsAtLeast` holds only where the types prove
/// `A >= B`. [`Greater`], [`Equal`] and [`AtLeast`] implement it.
pub trait IsAtLeast: Ordering {}

impl IsAtLeast for Greater {}
impl IsAtLeast for Equal {}

/// The comparison results that mean "not equal".
///
/// As a bound, `Compare<A, B>: IsNotEqual` holds only where the types prove
/// `A != B`. [`Less`] and [`Greater`] implement it.
pub trait IsNotEqual: Ordering {}

impl IsNotEqual for Less {}
impl IsNotEqual for Greater {}

/// The comparison result that means "equal".
///
/// As a bound, `Compare<A, B>: IsEqual` holds only where the types prove
/// `A == B`. [`Equal`] implements it.
pub trait IsEqual: Ordering {}

impl IsEqual for Equal {}

#[cfg(test)]
mod tests {
    use super::*;

    // -- Ordering markers as bounds: positive direction -----------------
    //
    // The negative direction — that these reject a false case rather than
    // accepting everything — is a compile error by definition, so it lives
    // in `tests/ui/` rather than here.

    fn needs_gt<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsGreater,
    {
    }
    fn needs_ge<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsAtLeast,
    {
    }
    fn needs_ne<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsNotEqual,
    {
    }
    fn needs_eq<A: NatCmp<B>, B: Nat>()
    where
        <A as NatCmp<B>>::Out: IsEqual,
    {
    }

    #[test]
    fn ordering_markers_accept_true_cases() {
        needs_gt::<U5, U3>();
        needs_gt::<U1, U0>();
        needs_ge::<U5, U3>();
        needs_ge::<U3, U3>();
        needs_ne::<U5, U3>();
        needs_ne::<U0, U1>();
        needs_eq::<U3, U3>();
        needs_eq::<Z, Z>();
    }
}
