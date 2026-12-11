//! `entype`' warning cases: what rustc says about code that `#[entype]` rewrote
//! and that compiles.
//!
//! The expansion has locals of its own, so a lint about the user's code could
//! name one of them, or name nothing the user wrote. These `#[subcrate]` cases
//! pin down that it does not: a label that is never used is rustc's own
//! "unused variable" warning, at the name the `let` binds, and the only
//! warning. Each case is a crate that compiles; this package's build script
//! checks its warnings, as it checks the errors of `compile_fail.rs`. The
//! `pass_*` case warns of nothing, so the others cannot pass by warning of
//! everything.

use subcrate::subcrate;

/// An unused label is rustc's own warning, at the name the `let` binds, and
/// the only warning: the expansion's own locals add none.
#[subcrate(
    ::entype,
    should_warn = "unused variable: `n`",
    should_spanned = "n",
    warn_count = 1
)]
mod warn_entype_unused_label {
    use entype::entype;

    #[entype]
    pub fn f(v: usize) -> usize {
        let n = entype!(v);
        v
    }
}

/// The same in a block inside the body, where the label also names the
/// block's place: one warning, at the label.
#[subcrate(
    ::entype,
    should_warn = "unused variable: `k`",
    should_spanned = "k",
    warn_count = 1
)]
mod warn_entype_unused_label_in_a_block {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, xs: &[usize]) -> usize {
        let n = entype!(v);
        let mut t = n.value();
        for &x in xs {
            let k = entype!(x);
            t += 1;
        }
        t
    }
}

/// A label with a type, the second of its block, and one of an iterator's
/// length: one warning each, at the name.
#[subcrate(
    ::entype,
    should_warn = "unused variable: `m`",
    should_warn = "unused variable: `it`",
    should_spanned = "m",
    should_spanned = "it",
    warn_count = 2
)]
mod warn_entype_unused_typed_and_iter_labels {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, xs: &[usize]) -> usize {
        let n = entype!(v);
        let m: _ = entype!(v);
        let it = entype!(iter xs.iter());
        n.value()
    }
}

/// A label taken out of a tuple and never used: one warning, at the name the
/// pattern binds.
#[subcrate(
    ::entype,
    should_warn = "unused variable: `n`",
    should_spanned = "n",
    warn_count = 1
)]
mod warn_entype_unused_label_of_a_tuple {
    use entype::entype;

    #[entype]
    pub fn f(v: usize) -> usize {
        let (x, n) = (1usize, entype!(v));
        x
    }
}

/// The same for a field of a struct pattern.
#[subcrate(
    ::entype,
    should_warn = "unused variable: `a`",
    should_spanned = "a",
    warn_count = 1
)]
mod warn_entype_unused_label_of_a_struct_field {
    use entype::entype;

    pub struct P<A> {
        pub a: A,
        pub b: usize,
    }

    #[entype]
    pub fn f(v: usize) -> usize {
        let P { a, b } = P {
            a: entype!(v),
            b: 2,
        };
        b
    }
}

/// Positive control for the warnings above: what rustc suggests, `_n`, and
/// `_` warn of nothing.
#[subcrate(::entype, warn_count = 0)]
mod pass_entype_unused_label_underscored {
    use entype::entype;

    #[entype]
    pub fn f(v: usize) -> usize {
        let _n = entype!(v);
        let _ = entype!(v);
        v
    }
}

/// A statement's `#[expect(..)]` is met where its pattern is, and the
/// statements the attribute writes before it have no attributes: no
/// expectation is left unmet. `#[allow(..)]` covers the whole statement.
#[subcrate(::entype, warn_count = 0)]
mod pass_entype_expect_on_a_statement {
    use entype::entype;
    use entype::nat::Nat;

    fn id<N: Nat>(n: N) -> usize {
        n.value()
    }

    #[entype]
    pub fn f(v: usize) -> usize {
        let r = {
            #[expect(unused_variables)]
            let a = entype!(v);
            #[expect(unused_variables)]
            let b: _ = entype!(v);
            #[expect(unused_variables)]
            let (x, c) = (id(entype!(v)), v + 1);
            #[allow(unused_variables)]
            let (y, d) = (v, entype!(v));
            c
        };
        r
    }
}

/// The local each block's first label makes, the function's body's too, is
/// named after the label for rustc's errors: `A1`, the variable `k`, or
/// `label`. No lint warns of those names, not `non_snake_case` for `A1`.
#[subcrate(::entype, warn_count = 0)]
mod pass_entype_place_names_warn_of_nothing {
    use entype::algebra::NatAdd;
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, xs: &[usize]) -> usize {
        let n = entype!(A1 @ v);
        let mut t = n.value();
        for &x in xs {
            let (k, _) = (entype!(x), 0);
            t += n.nat_add(k).value();
        }
        {
            t += Some(entype!(v)).map_or(0, |m| m.value());
        }
        t
    }
}

/// A crate that forbids `non_snake_case` compiles, with places named after
/// variables, unnamed ones, and a snake case `NAME @`: the attribute allows
/// `non_snake_case` only for a name such as `A1`.
#[subcrate(::entype, warn_count = 0)]
mod pass_entype_places_under_forbid {
    #![forbid(non_snake_case, unused_variables)]
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize, xs: &[usize]) -> usize {
        let n = entype!(v);
        let mut t = n.value();
        for &x in xs {
            let k = entype!(x + t);
            t += k.value();
        }
        {
            t += Some(entype!(v)).map_or(0, |m| m.value());
        }
        {
            let m = entype!(lower @ v);
            t += m.value();
        }
        t
    }
}

/// A doc comment on a statement that binds labels is rustc's own warning,
/// once for each comment.
#[subcrate(::entype, should_warn = "unused doc comment", warn_count = 2)]
mod warn_entype_doc_comment_on_a_statement {
    use entype::entype;
    use entype::nat::Nat;

    #[entype]
    pub fn f(v: usize) -> usize {
        /// a label
        let a = entype!(v);
        /// a tuple
        let t = (a.value(), v + 1, entype!(v));
        t.0 + t.2.value()
    }
}

#[test]
fn the_cases_link_and_run() {
    assert_eq!(warn_entype_unused_label::f(3), 3);
    assert_eq!(warn_entype_unused_label_in_a_block::f(2, &[5, 6]), 4);
    assert_eq!(warn_entype_unused_typed_and_iter_labels::f(2, &[1]), 2);
    assert_eq!(warn_entype_unused_label_of_a_tuple::f(2), 1);
    assert_eq!(warn_entype_unused_label_of_a_struct_field::f(2), 2);
    assert_eq!(pass_entype_unused_label_underscored::f(3), 3);
    assert_eq!(pass_entype_expect_on_a_statement::f(3), 4);
    assert_eq!(
        pass_entype_place_names_warn_of_nothing::f(2, &[1]),
        2 + 3 + 2
    );
    assert_eq!(pass_entype_places_under_forbid::f(2, &[1]), 2 + 3 + 2 + 2);
    assert_eq!(warn_entype_doc_comment_on_a_statement::f(3), 6);
}
