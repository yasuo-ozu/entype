//! [`RewriteMatrix`]: the cast of `entype::scope::Rewrite` for a
//! [`RowMajor`].

use crate::{RowMajor, cells};
use entype::algebra::{NatMul, NatSubst, Prod, Subst, Z};
use entype::iter::{FixedIterator, IntoFixedIterator, range};
use entype::nat::Nat;
use entype::scope::Rewrite;

/// Gives [`Rewrite`] a `matrix` method, as its `array` method is for an
/// array.
pub trait RewriteMatrix<B, A> {
    /// Returns `matrix` with `A` in place of `B` in the types of both its
    /// dimensions.
    #[allow(clippy::type_complexity)]
    fn matrix<R, C, T>(
        &self,
        matrix: RowMajor<R, C, T>,
    ) -> RowMajor<Subst<R, B, A>, Subst<C, B, A>, T>
    where
        R: NatMul<C> + NatSubst<B, A>,
        C: NatSubst<B, A>,
        Subst<R, B, A>: NatMul<Subst<C, B, A>>;
}

// Zero cost: `tests/zero_cost.rs` checks the casts.
impl<B, A> RewriteMatrix<B, A> for Rewrite<'_, B, A> {
    #[allow(unsafe_code)]
    fn matrix<R, C, T>(
        &self,
        matrix: RowMajor<R, C, T>,
    ) -> RowMajor<Subst<R, B, A>, Subst<C, B, A>, T>
    where
        R: NatMul<C> + NatSubst<B, A>,
        C: NatSubst<B, A>,
        Subst<R, B, A>: NatMul<Subst<C, B, A>>,
    {
        let RowMajor { rows, cols, cells } = matrix;
        // `number` keeps the values, so `rows * cols` is still the number of
        // cells.
        let (rows, cols) = (self.number(rows), self.number(cols));
        let before = <Prod<R, C>>::STATIC.is_some();
        let after = <Prod<Subst<R, B, A>, Subst<C, B, A>>>::STATIC.is_some();
        let cells = if before == after {
            // SAFETY: both lengths are static or both labeled, and the new
            // one holds the number of cells, as said above.
            unsafe { cells::relength(cells) }
        } else {
            // A labeled length became a static one, or the other way: the
            // elements move to the new storage.
            let mut items = cells.into_fixed_iter();
            // SAFETY: `items` came by value, and `collect` calls this
            // `rows * cols` times: the count of `items`.
            range(Z, rows * cols)
                .map(|_| unsafe { items.next_unchecked() })
                .collect()
        };
        RowMajor { rows, cols, cells }
    }
}
