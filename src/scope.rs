//! Labels for numbers known only at run time, and checks on them.
//!
//! # Making labels
//!
//! Put [`#[entype]`][entype-attr] on a function. Then `entype!` makes labels in
//! its body:
//!
//! - `let n = entype!(v);` labels `v`, a `usize`. If `v` is an iterator of
//!   exact size, it labels its length instead, and makes `n` a
//!   [`FixedIterator`] of that length. `v` can be any expression.
//! - `entype!(3)`, an integer literal, is the static number `U3`, not a label.
//!
//! Each `entype!` makes a new label. You never write the type of a label.
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::Z;
//! use entype::array::Array;
//! use entype::entype;
//! use entype::iter::{FixedIterator, IntoFixedIterator, range};
//!
//! #[entype]
//! fn zip_both_ways(r: usize, c: usize) -> usize {
//!     let rows = entype!(r);
//!     let cols = entype!(c);
//!     // `rows + cols` and `cols + rows` have the same type, so `zip_exact` takes them.
//!     let a: Array<_, _> = range(Z, rows + cols).map(|i| i).collect();
//!     let b: Array<_, _> = range(Z, cols + rows).map(|i| i * 10).collect();
//!     let z: Array<_, _> = a.into_fixed_iter().zip_exact(b.into_fixed_iter()).collect();
//!     z.len()
//! }
//!
//! // Lengths known only at run time, for example read from input.
//! assert_eq!(zip_both_ways(2, 3), 5);
//! # }
//! ```
//!
//! `entype!(v)` takes the length of an iterator from
//! [`ExactSizeIterator::len`]. If an iterator has no exact size, collect it
//! into a `Vec` first. `entype!(iter v)` asks for the iterator form.
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::Z;
//! use entype::array::Array;
//! use entype::entype;
//! use entype::iter::{FixedIterator, IntoFixedIterator, range};
//!
//! #[entype]
//! fn weighted(words: Vec<&str>) -> usize {
//!     let words = entype!(words);
//!     let n = words.count(); // a label of its own
//!     let weights: Array<_, _> = range(Z, n).map(|i| i + 1).collect();
//!     // Both have length `n`, so the zip needs no check.
//!     let products = words.zip_exact(weights.into_fixed_iter()).map(|(w, k)| w.len() * k);
//!     products.into_iter().sum::<usize>()
//! }
//! assert_eq!(weighted(vec!["a", "bb", "ccc"]), 1 + 4 + 9);
//! # }
//! ```
//!
//! `entype!` goes in a statement directly inside a block of the function: as
//! the value of a `let`, or as an element, a field or a function argument in
//! the statement, as in `let (x, n) = (f(), entype!(v));` or
//! `total += g(n, entype!(w));`. It works like a function call there. Anywhere
//! else, such as in `n + entype!(v)`, it is a compile error that says what to
//! write instead. A `fn` inside the function needs its own `#[entype]`.
//!
//! # Blocks and contexts
//!
//! Each run of a block that makes labels has its own *context*,
//! the type `Ctx<'h, K>`: a lifetime `'h` that only this run has, and a *key*
//! `K`.
//!
//! Labels of two contexts combine when their keys differ. A block inside
//! another block has a larger key, so a label made in a loop or a closure
//! combines with the function's labels. The result belongs to the inner
//! context. When no inner label is left, as in `(n + k) - k`, it has the outer
//! type again.
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::Z;
//! use entype::array::Array;
//! use entype::entype;
//! use entype::iter::{FixedIterator, range};
//!
//! #[entype]
//! fn totals(len: usize, extras: &[usize]) -> Vec<u32> {
//!     let n = entype!(len);
//!     let mut total: Array<_, u32> = range(Z, n).map(|_| 0).collect(); // length n
//!     for &extra in extras {
//!         let k = entype!(extra); // a new context in each round, inside `n`'s
//!         let buf: Array<_, u32> = range(Z, n + k).map(|i| i as u32).collect();
//!         // The types show `n <= n + k`. `head` has length `n`, the same type
//!         // as the length of `total`, so the two meet with no check.
//!         let (head, _) = buf.split_at(n);
//!         total.iter_mut().zip(head.iter()).for_each(|(t, h)| *t += h);
//!     }
//!     total.to_vec()
//! }
//! assert_eq!(totals(3, &[1, 2]), [0, 2, 4]);
//! # }
//! ```
//!
//! A function's body gets the key `RootKey` if all its parameters have
//! primitive types, such as `usize` or `&[u8]`. Otherwise it gets the key of
//! the place where its `#[entype]` is written. `#[entype(root_key)]` and
//! `#[entype(id = N)]` choose the key instead.
//!
//! # Why a label cannot be wrong
//!
//! All numbers with the type of one label hold the same value. Each `entype!`
//! makes its label at most once per run, and no label leaves its block, so two
//! runs never share a lifetime, unless one block is inside the other. Then
//! only the inner block's larger key keeps their labels apart. A clash of keys
//! between two functions is a compile error, never a wrong result.
//!
//! # Generic code
//!
//! Generic code takes numbers as type parameters, `N: Nat`, and states what it
//! does with them as bounds, such as `N: NatAdd<M>` for `n + m` (see
//! [Operators](crate::algebra#operators)).
//!
//! A function that mixes its caller's number with a label of its own does not
//! know the order of the two contexts. So it names the label, as
//! `entype!(K @ v)`, and lists each such operation in the arguments of the
//! attribute: `#[entype(N + K)]` gives the bound for `n + k`.
//!
//! ```
//! # #[cfg(feature = "macros")] {
//! use entype::algebra::U3;
//! use entype::entype;
//! use entype::nat::Nat;
//!
//! #[entype(N + (K + K), N * K, N + K + K, N + K - K)]
//! fn widen<N>(n: N, extra: usize) -> usize {
//!     let k = entype!(K @ extra);
//!     let back = n + k - k; // the caller's value again
//!     (n + (k + k)).value() + (n * k).value() + (n + k + k).value() + back.value()
//! }
//!
//! #[entype]
//! fn caller(v: usize) -> usize {
//!     let n = entype!(v);
//!     widen(n, 2) + widen(U3::default(), 2)
//! }
//! assert_eq!(caller(3), (7 + 6 + 7 + 3) + (7 + 6 + 7 + 3));
//! # }
//! ```
//!
//! Put the type parameter on the left of each operation, as in `N + K` or
//! `(N + K) * K`, not `K + N`. Each operation gives one bound.
//!
//! ## Equations
//!
//! `#[entype(A = B + C)]` states how the type parameters relate, and turns into
//! bounds. An expression may use type parameters, integers, `+`, `-`, `*`,
//! parentheses, `max(..)` and `min(..)`. An expression alone, as
//! `#[entype(B + C)]`, gives only the bounds that make it valid.
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::{U1, U2, U3};
//! use entype::array::Array;
//! use entype::entype;
//! use entype::nat::Nat;
//!
//! /// Two arrays end to end: the length is the sum of theirs.
//! #[entype(A = B + C)]
//! fn joined<A, B, C>(x: Array<B, u8>, y: Array<C, u8>) -> Array<A, u8> {
//!     x.append(y)
//! }
//!
//! /// `D` is `2 * B + 1`, and `E` is `D - B`, which the types prove.
//! #[entype(D = 2 * B + 1, E = D - B)]
//! fn odd<B, D, E>(b: B) -> E {
//!     let d: D = U2 * b + U1;
//!     d - b
//! }
//!
//! let x: Array<U2, u8> = [1, 2].into();
//! let y: Array<U3, u8> = [3, 4, 5].into();
//! assert_eq!(*joined(x, y), [1, 2, 3, 4, 5]);
//! assert_eq!(odd(U3::default()).value(), 4);
//! # }
//! ```
//!
//! Equations also go on a struct, an enum, a union or an `impl` block, in its
//! where clause. Each `impl` block states the struct's equations again:
//!
//! ```
//! # #[cfg(all(feature = "alloc", feature = "macros"))] {
//! use entype::algebra::{U3, U4};
//! use entype::array::Array;
//! use entype::entype;
//!
//! /// `M` values, and their running sums from 0, which are one more.
//! #[entype(N = M + 1)]
//! struct Table<M, N> {
//!     xs: Array<M, u64>,
//!     sums: Array<N, u64>,
//! }
//!
//! #[entype(N = M + 1)]
//! impl<M, N> Table<M, N> {
//!     fn total(&self) -> u64 {
//!         (**self.sums)[self.sums.len() - 1]
//!     }
//! }
//!
//! let t: Table<U3, U4> = Table { xs: [1, 2, 3].into(), sums: [0, 1, 3, 6].into() };
//! assert_eq!(t.total(), 6);
//! # }
//! ```
//!
//! # Limits
//!
//! - A label cannot outlive its block. Keeping one, or anything whose type
//!   holds one, is a borrow error that names the block's first label.
//! - A function cannot pass its own labels to a call of itself.
//! - `max` and `min` need numbers whose order the types decide.
//! - In `entype!(iter ..)`, `iter` starts the iterator form only before a name,
//!   a literal, `&`, `::` or a block. Write an iterator that starts with `(` or
//!   `[` in a block, as in `entype!(iter { (0..n).map(f) })`.
//! - Functions that one `macro_rules!` or another proc macro writes share a
//!   key, so their labels do not combine. Give each its own
//!   `#[entype(id = N)]`.
//! - The macros need the `macros` feature and Rust 1.88. They write
//!   `::entype::` paths: use `#[entype(entype = PATH)]` if the crate has
//!   another name.
//!
//! # Checks at run time
//!
//! - [`if_equal`] checks that a label holds the value of a number. Then it can
//!   put the number in place of the label in types. See [`Rewrite`].
//! - `x.below(b)`, `x.at_most(b)`, `x.above(lb)` and `x.at_least(lb)`, the
//!   methods of a [number](trait@crate::nat::Nat), check `x` against a bound
//!   and give a [proof](crate::proof) of it.
//!
#![cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
#![cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]

// Notes for maintainers, taken out of the module docs above:
// - `'h` borrows a local that the attribute makes at the block's first label,
//   the block's place, which lasts at most to the end of the block. This is
//   the trick of the `generativity` crate; `__private` has the full argument.
// - A place's key comes through proc-macro-unique: the index of the
//   attribute's call among the calls of its file, which proc-macro-unique
//   finds by reading the file, and the file. A file of one of the build's
//   local packages is the package's number and the file's position in the
//   package; proc-macro-unique runs `cargo metadata` once per crate to number
//   the packages. Any other file is 32 bits of a hash of its path. In a
//   doctest, places get keys from a hash of the doctest's file and line, and
//   their own line and column. A key does not say which crate is compiled,
//   so the numbers hold for one build. `SiteKey` has the layout of the digits.
// - In an IDE, it is rust-analyzer's default proc-macro protocol that gives no
//   place.

#[cfg(feature = "alloc")]
use crate::algebra::NatMul;
use crate::algebra::form::{CCons, CNil};
use crate::algebra::{Inf, NatSubst, Subst, U1, Z};
use crate::array::Array;
use crate::iter::{FixedIterator, LabeledIter, Rewritten};
#[cfg(feature = "alloc")]
use crate::matrix::Matrix;
use crate::nat::{Label, Nat};
use crate::poly::Poly;
use crate::proof::InRange;
use __private::{After, Ctx, RootKey, SiteKey};
use core::marker::PhantomData;

impl<K: __private::KeyOf> __private::Context for Ctx<'_, K>
where
    K::Key: crate::algebra::form::KeyCmp<K::Key, Out = crate::algebra::Equal>,
{
    type Key = <K as __private::KeyOf>::Key;
}

impl<K> crate::sealed::Sealed for Ctx<'_, K> {}

impl<D> __private::KeyOf for SiteKey<D> {
    type Key = Self;
}

impl __private::KeyOf for RootKey {
    type Key = Self;
}

impl<K: __private::KeyOf> __private::KeyOf for After<K> {
    type Key = After<K::Key>;
}

/// A lifetime as a type, invariant in it.
type Brand<'h> = fn(&'h ()) -> &'h ();

/// The slot of the first label: `[U1]`.
type FirstSlot = CCons<U1, CNil>;

/// The form of the label in slot `S`, `[Z, S]`: what `<N as Linear>::Form`
/// is for its index `N`.
type LabelForm<S> = CCons<Z, CCons<S, CNil>>;

/// What `#[entype]` expands to. Not public API: use the attribute.
///
/// Each block that binds labels, the function's body too, makes its place
/// and its binder at its first label:
///
/// ```text
/// let n = Place; let n = &n;                     // the place, named after the label
/// let binder = unsafe { binder::<K>(n) };        // Binder<Ctx<'h, K>, [U1]>
/// let (n, binder) = binder.bind(v);              // `let n = entype!(v);`
/// let (slot1, binder) = binder.take();           // `let p = pair(x, entype!(w));`
/// let p = pair(x, slot1.bind(w));
/// ```
///
/// `K` is the function's key, inside [`After`] once for each block around
/// this one that binds labels. The place is named after the block's first
/// label, so that rustc's error about a label kept past the block names it.
/// When a variable takes that label, as `n` above, and no code between the
/// place and the label's statement names it, the place is that variable,
/// which the label then shadows. Otherwise, as for the name
/// `entype!(NAME @ ..)` gives, or `label` where no variable takes the label,
/// the place gets its name in a `macro_rules!` of the block, so it has that
/// macro's hygiene, and no code of the block can name it:
///
/// ```text
/// macro_rules! entype_place {                      // at the label's name
///     ($place:ident $($value:tt)*) => {
///         let mut A1 = $($value)*;               // the place
///         let $place = &mut A1;
///     };
/// }
/// entype_place!(place Place);
/// let binder = unsafe { binder::<K>(place) };
/// ```
///
/// The attribute gives `place`, `binder` and the slots mixed-site hygiene,
/// so the code around them cannot name them either.
///
/// Each label of a block takes the binder the label before left.
/// `let n = entype!(v);` binds with `bind` for a `usize` and with
/// `bind_iter` for an iterator, as the type of `v` picks (see
/// [`Kind`](__private::Kind)); `entype!(iter v)` binds with `bind_iter`.
/// `entype!(3)` is written as the static number first, and binds nothing. A
/// statement with `entype!` calls inside its value first takes
/// a [`Slot`](__private::Slot) for each call, in the order written, in
/// statements of their own; each `entype!(v)` then becomes `slot1.bind(v)`,
/// with the number of its slot, where it is written, so the code around it
/// runs as written. A `let n = entype!(v);` with a type or a `#[cfg(..)]`
/// takes a slot too, so that a `#[cfg(..)]` that leaves it out leaves the
/// slots of the later labels as they are. Each label or slot is given out
/// once and each slot is used up by one call, so no label is given out
/// twice in one run of the block.
///
/// Why two runs are two contexts: `'h` borrows the place, a local of the block,
/// so it cannot cover the place's drop at the end of the block, and a label
/// is live only where `'h` is. Two contexts can be one type only with one
/// key, and the labels of two contexts with one key never meet: a block's
/// key is one level deeper than those of the blocks around it, so contexts
/// with one key are side by side, or two runs of one block, or the bodies of
/// two functions, or of two calls of one function, which may both be alive
/// in a recursion. The points below show why none of these meet.
///
/// - Labels of two side-by-side blocks, or two runs, meet only if one is kept
///   past the end of its block, which keeps `'h` live past the place's drop.
///   A label kept across a loop's iterations is one case of this.
/// - A label of another function's body, or of another call of this one,
///   comes into the body only through a parameter, a global, or the result
///   of a call that took it in. Its type then names only lifetimes of the
///   function's signature or `'static`, and each of those covers the whole
///   body and its end, past the place's drop. No label leaves the body that
///   binds it, for the same reason: the body's place is dropped before the
///   function returns.
/// - Each block has one place and one binder, so no two contexts of one block
///   exist to be made one.
///
/// This is the trick of the `generativity` crate, without its drop guard: the
/// guard keeps two brands made in one scope apart, and `#[entype]` never makes
/// two in one scope. A block's context and those of the blocks around it are
/// alive together, so there the keys, not the lifetimes, keep them apart.
#[doc(hidden)]
pub mod __private {
    use super::FirstSlot;
    use core::marker::PhantomData;

    /// A context: the labels of one run of one block in a
    /// [`#[entype]`][entype-attr] function.
    ///
    /// - `'h` is a lifetime that only this run has.
    /// - `K` is the key: [`RootKey`] or a [`SiteKey`] for a function's body,
    ///   and [`After`] another key for a block inside another block.
    ///
    /// Two contexts are one only when both `'h` and `K` are the same. Two runs
    /// with one key never share a lifetime, so their labels never meet. See
    /// [Blocks and contexts](super#blocks-and-contexts).
    ///
    /// ```
    /// # #[cfg(feature = "macros")] {
    /// use entype::entype;
    /// use entype::nat::Nat;
    ///
    /// #[entype]
    /// fn inner_sum(a: usize, b: usize) -> usize {
    ///     let n = entype!(a);
    ///     let sum = {
    ///         let k = entype!(b); // a block inside `n`'s, so its key is the larger one
    ///         // A labeled number of `k`'s context.
    ///         let sum = n + k;
    ///         // No label of `k` is left, so this has `n`'s type again.
    ///         let back = sum - k;
    ///         assert_eq!((back + n).value(), 2 * a);
    ///         sum.value()
    ///     };
    ///     sum
    /// }
    /// assert_eq!(inner_sum(3, 4), 7);
    /// # }
    /// ```
    ///
    #[cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
    #[cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
    pub struct Ctx<'h, K>(PhantomData<(super::Brand<'h>, fn() -> K)>);

    /// The key of a block inside a block with the key `K`.
    ///
    /// Keys put contexts in order, so that a sum of labels of several contexts
    /// has one type, in whatever order it is written. Keys compare by their
    /// digits first, where [`RootKey`] is the smallest, then by their depth.
    /// `After<K>` is one level deeper than `K`, so it is larger, and the labels
    /// of an inner block combine with those of the blocks around it.
    pub struct After<K>(PhantomData<fn() -> K>);

    /// The key of the body of a [`#[entype]`][entype-attr] function whose
    /// parameters all have primitive types, such as `usize`, and whose
    /// attribute names none of its labels. `#[entype(root_key)]` gives this key
    /// too.
    ///
    /// No label can come into such a function. `RootKey` is smaller than every
    /// other key.
    ///
    #[cfg_attr(feature = "macros", doc = "[entype-attr]: macro@crate::entype")]
    #[cfg_attr(not(feature = "macros"), doc = "[entype-attr]: crate#features")]
    pub struct RootKey;

    /// The key of a place in the source code. `#[entype]` gives it to every
    /// function that does not get [`RootKey`].
    ///
    /// `Digits` is a list of the digits in [`site`], such as `S3<S11<End>>`.
    /// `#[entype(id = N)]` makes the digits from the number `N` instead, which
    /// never equal the digits of a place. Site keys compare by their digits,
    /// first digit first, and are all larger than [`RootKey`].
    // The digits hold the place in its file (where a macro call starts, as at
    // the macros' own call sites, its index among the calls of the file;
    // anywhere else, its line and column), the file (for a file of one of the
    // build's local packages, the package's number and the file's position in
    // it; else the low 32 bits of a hash of its path), and which of these kinds
    // the place and the file are, so that two places of one build have the same
    // digits only when all of these agree. Where the place is not known, which
    // happens only in IDEs, the key is one digit. `#[entype(id = N)]` writes
    // that digit and then the digits of `N`, which no place's key starts with.
    pub struct SiteKey<Digits>(PhantomData<fn() -> Digits>);

    /// The digits of a [`SiteKey`]. Each digit, `S0` to `S15`, takes the digits
    /// after it as its type parameter, and [`End`](site::End) ends the list.
    // A key is in every type of its function's body, and the compiler walks it
    // at each operation, so a key is few types: digits of 4 bits, not of 3 as
    // the static numbers have, compared in one step each, with a table of one
    // impl for each pair of digits. The table limits the width: 16 digits take
    // about 300 impls, and each bit more would take four times as many, which
    // costs the check of this crate more than the shorter keys save their
    // users.
    pub mod site {
        use crate::algebra::{Equal, Greater, Less, Ordering};
        use core::marker::PhantomData;

        /// Compares two lists of digits, first digit first. If one list is the
        /// start of the other, it is the smaller one.
        pub trait SiteCmp<Rhs> {
            /// The result: [`Less`], [`Equal`] or [`Greater`].
            type Out: Ordering;
        }

        /// The end of a list of digits.
        pub struct End;

        impl SiteCmp<End> for End {
            type Out = Equal;
        }

        macro_rules! site_digits {
            (@next [$($lo:ident)*] [$d:ident $($hi:ident)*]) => {
                /// A digit, followed by the digits `T`.
                pub struct $d<T>(PhantomData<fn() -> T>);
                impl<A> SiteCmp<End> for $d<A> {
                    type Out = Greater;
                }
                impl<B> SiteCmp<$d<B>> for End {
                    type Out = Less;
                }
                impl<A: SiteCmp<B>, B> SiteCmp<$d<B>> for $d<A> {
                    type Out = <A as SiteCmp<B>>::Out;
                }
                $(impl<A, B> SiteCmp<$lo<B>> for $d<A> {
                    type Out = Greater;
                })*
                $(impl<A, B> SiteCmp<$hi<B>> for $d<A> {
                    type Out = Less;
                })*
                site_digits!(@next [$($lo)* $d] [$($hi)*]);
            };
            (@next [$($lo:ident)*] []) => {};
            ($($d:ident)*) => {
                site_digits!(@next [] [$($d)*]);
            };
        }
        site_digits! {
            S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15
        }
    }

    /// The local that a binder's lifetime borrows.
    pub struct Place;

    /// The key a context's second parameter stands for: a
    /// [`SiteKey`](super::SiteKey), [`RootKey`](super::RootKey) or
    /// [`After`](super::After) is its own.
    pub trait KeyOf {
        /// The key.
        type Key;
    }

    /// A context of labels, with the key that orders it. Only
    /// [`Ctx`] is one: the contexts `#[entype]` makes.
    ///
    /// Numbers of two contexts combine when the order of their keys is known:
    /// the one with the larger key holds numbers of the other as its constant
    /// and coefficients. With one key, they combine only when they are one
    /// type.
    #[diagnostic::on_unimplemented(
        message = "`{Self}` is not a context with a known key",
        label = "no key known here",
        note = "in a generic function the key of a caller's context is not known: name the function's own label where `entype!` makes it, as `entype!(K @ v)`, and state each operation that mixes it with the caller's number `N` in the arguments of `#[entype]`, such as `#[entype(N + K)]`",
        note = "labeled numbers combine when the order of their contexts' keys is known here"
    )]
    pub trait Context: crate::sealed::Sealed {
        /// The key: a [`SiteKey`](super::SiteKey), [`RootKey`](super::RootKey)
        /// or [`After`](super::After) one.
        ///
        /// The bound says that the key equals itself, which every key does.
        type Key: crate::algebra::form::KeyCmp<Self::Key, Out = crate::algebra::Equal>;
    }

    /// Gives out the labels of one context `Cx`, in order, each as a label
    /// or as a [`Slot`] to bind later. `S` is the slot of the next label in
    /// the degree-one block of a form: `[Z, .., Z, U1]`, with one `Z` for
    /// each label given out before.
    ///
    /// It is not `Clone`: each label is given out once.
    pub struct Binder<Cx, S> {
        pub(super) next: PhantomData<fn() -> (Cx, S)>,
    }

    /// The label in slot `S` of the context `Cx`, not yet given to a number.
    /// Only [`Binder::take`] makes one, once for each slot.
    ///
    /// It is neither `Clone` nor `Copy`, and binding uses it up, so it labels
    /// one number.
    pub struct Slot<Cx, S> {
        pub(super) label: PhantomData<fn() -> (Cx, S)>,
    }

    /// The type of `v` in `entype!(v)`, which picks how `v` binds: as a
    /// `usize`, as an iterator of exact size, or as neither, an error. The
    /// method lookup of `(&&&kind_of(&v)).entype_kind()` tries
    /// `&&&Kind<V>`, then `&&Kind<V>`, then `&Kind<V>`, so the first of
    /// [`AsNumber`], [`AsIter`] and [`AsOther`] that applies picks it.
    pub struct Kind<V>(PhantomData<fn() -> V>);

    /// The [`Kind`] of the type of `value`.
    pub fn kind_of<V>(_value: &V) -> Kind<V> {
        Kind(PhantomData)
    }

    /// `entype!(v)` with `v` a `usize`: a label of that value.
    pub struct Number;

    /// `entype!(v)` with `v` an iterator of exact size: the iterator, with its
    /// length as a label.
    pub struct Length;

    /// `entype!(v)` with `v` neither: an error that says what `entype!` takes.
    pub struct Neither;

    /// Picks [`Number`] for a `usize`.
    pub trait AsNumber {
        /// How `v` binds.
        fn entype_kind(&self) -> Number;
    }

    impl AsNumber for &&Kind<usize> {
        fn entype_kind(&self) -> Number {
            Number
        }
    }

    /// Picks [`Length`] for an iterator of exact size.
    pub trait AsIter {
        /// How `v` binds.
        fn entype_kind(&self) -> Length;
    }

    impl<V> AsIter for &Kind<V>
    where
        V: IntoIterator,
        V::IntoIter: ExactSizeIterator,
    {
        fn entype_kind(&self) -> Length {
            Length
        }
    }

    /// Picks [`Neither`] for any other type.
    pub trait AsOther {
        /// How `v` binds.
        fn entype_kind(&self) -> Neither;
    }

    impl<V> AsOther for Kind<V> {
        fn entype_kind(&self) -> Neither {
            Neither
        }
    }

    /// What `entype!(v)` takes. No type implements it: [`Neither`] asks for
    /// it, so that the error says what to write.
    #[diagnostic::on_unimplemented(
        message = "`entype!` takes a `usize` or an iterator of exact size, not `{Self}`",
        label = "neither a `usize` nor an iterator of exact size",
        note = "an integer literal, as `entype!(3)`, gives a static number",
        note = "an iterator without an exact size, such as one with `filter`, can be collected into a `Vec` first"
    )]
    pub trait EntypeValue {
        /// Any value at all: there is no `Self` to call this on.
        fn absurd<U>(self) -> U;
    }

    /// The binder of a new context, with the key `K`.
    ///
    /// # Safety
    ///
    /// Only the macros call it, once per place, with one place per block: a
    /// new local of that block, not a promoted `&'static Place`. `K` differs
    /// from the key of each context around it in the same body. A second call
    /// with the same place would give out each label twice, and a second place
    /// in one block, or the place of a block around it with the same key, could
    /// be made the same context as the first.
    #[allow(unsafe_code)]
    pub unsafe fn binder<'h, K>(_place: &'h Place) -> Binder<Ctx<'h, K>, FirstSlot> {
        Binder { next: PhantomData }
    }
}

/// Runs `f` only if the label `b` holds the same value as `a`. Returns what
/// `f` returns, or `None` if the values differ.
///
/// - `a` can be any number: a static number, a label or a labeled number.
/// - `b` must be a single label, a [`Label`], as `entype!` makes it.
/// - `f` gets a [`Rewrite`]. It changes a value whose type holds `b` into the
///   same value, with `a` in place of `b` in its type. For example, `a + b`
///   becomes `2 * a`, and an array of length `a + b` becomes one of length
///   `2 * a`.
///
/// If `a` is a label too, swap the arguments to replace `a` instead.
///
/// ```
/// # #[cfg(all(feature = "alloc", feature = "macros"))] {
/// use entype::array::Array;
/// use entype::algebra::{U2, Z};
/// use entype::iter::{FixedIterator, IntoFixedIterator, range};
/// use entype::entype;
/// use entype::scope::if_equal;
///
/// #[entype]
/// fn zip_after_a_check() {
///     let a = entype!({ 3 });
///     let b = entype!({ 3 });
///     // The lengths `a + b` and `2 * a` have different types, so these do not zip.
///     let x: Array<_, _> = range(Z, a + b).map(|i| i).collect();
///     let y: Array<_, _> = range(Z, U2 * a).map(|i| i * 10).collect();
///     let sum = if_equal(a, b, |rw| {
///         // With `b` replaced by `a`, `x` has length `2 * a`.
///         let x = rw.array(x);
///         let z: Array<_, _> = x.into_fixed_iter().zip_exact(y.into_fixed_iter()).collect();
///         z.iter().map(|&(p, q)| p + q).sum::<usize>()
///     });
///     assert_eq!(sum, Some(11 * (0 + 1 + 2 + 3 + 4 + 5)));
/// }
/// zip_after_a_check();
/// # }
/// ```
pub fn if_equal<A: Nat, B: Label, R>(
    a: A,
    b: B,
    f: impl for<'w> FnOnce(Rewrite<'w, B, A>) -> R,
) -> Option<R> {
    (a.value() == b.value()).then(|| {
        f(Rewrite {
            brand: PhantomData,
            sides: PhantomData,
        })
    })
}

/// Proof that the label `B` holds the value of the number `A`. [`if_equal`]
/// gives it to its callback.
///
/// Its methods change a value whose type holds `B` into the same value, with
/// `A` in place of `B` in its type, as [`Subst`] defines. They work on
/// numbers, arrays, matrices, fixed iterators and [proofs](crate::proof).
/// The values stay the same. Only the types change.
///
/// This costs nothing at run time, with one exception: an array whose length
/// becomes a static number moves its elements off the heap.
///
/// `'w` is new for each call of the callback, so the proof cannot leave the
/// callback.
// `tests/zero_cost.rs` checks the compiled code of the casts.
pub struct Rewrite<'w, B, A> {
    // Invariant in `'w`, as `Ctx` is in `'h`.
    brand: PhantomData<fn(&'w ()) -> &'w ()>,
    sides: PhantomData<fn() -> (B, A)>,
}

impl<B, A> Clone for Rewrite<'_, B, A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<B, A> Copy for Rewrite<'_, B, A> {}

impl<B, A> Rewrite<'_, B, A> {
    /// Returns `n` with `A` in place of `B` in its type.
    #[allow(unsafe_code)]
    pub fn number<N: NatSubst<B, A>>(&self, n: N) -> Subst<N, B, A> {
        // SAFETY: `if_equal` checked that `B`'s value is `A`'s, and every
        // number of either type holds that value. `n` holds `N`'s terms worked
        // out at its labels' values; with `B`'s value equal to `A`'s, that is
        // also the value of `Subst<N, B, A>`'s terms, which every number of
        // that type holds.
        unsafe { <Subst<N, B, A> as crate::nat::Nat>::from_number_unchecked(n.value()) }
    }

    /// Returns `iter` with `A` in place of `B` in the type of its count.
    #[allow(unsafe_code)]
    pub fn fixed_iter<I>(&self, iter: I) -> Rewritten<I, Subst<I::COUNT, B, A>>
    where
        I: FixedIterator,
        I::COUNT: NatSubst<B, A>,
    {
        let count = self.number(iter.count());
        // SAFETY: `number` keeps the value.
        unsafe { Rewritten::new(iter, count) }
    }

    /// Returns `array` with `A` in place of `B` in the type of its length.
    ///
    /// If the new length is a labeled number, the elements stay where they
    /// are. If it is a static number, they move into the array.
    #[allow(unsafe_code)]
    pub fn array<D, T>(&self, array: Array<D, T>) -> Array<Subst<D, B, A>, T>
    where
        D: Nat + NatSubst<B, A>,
        Subst<D, B, A>: Nat,
    {
        if D::STATIC.is_some() {
            // SAFETY: `D::STATIC` is `Some`, so `D` is a static number.
            // `NatSubst` has an impl for every static number, with any `B` and
            // `A`, so coherence allows no other impl for `D`, in this crate or
            // another. That impl gives `Subst<D, B, A>` as `D`.
            return unsafe { same_type(array) };
        }
        let dim = self.number(array.dim());
        // SAFETY: `number` keeps the value, the array's length.
        unsafe { array.relength(dim) }
    }

    /// Returns `matrix` with `A` in place of `B` in the types of both its
    /// dimensions.
    #[cfg(feature = "alloc")]
    #[allow(unsafe_code)]
    pub fn matrix<R, C, T>(
        &self,
        matrix: Matrix<R, C, T>,
    ) -> Matrix<Subst<R, B, A>, Subst<C, B, A>, T>
    where
        R: NatMul<C> + NatSubst<B, A>,
        C: NatSubst<B, A>,
        Subst<R, B, A>: NatMul<Subst<C, B, A>>,
    {
        if R::STATIC.is_some() && C::STATIC.is_some() {
            // SAFETY: as in `array`, both dimensions are static numbers, which
            // `Subst` leaves as they are.
            return unsafe { same_type(matrix) };
        }
        let (rows, cols) = (self.number(matrix.rows()), self.number(matrix.cols()));
        // SAFETY: `number` keeps the values, the matrix's counts.
        unsafe { matrix.relength(rows, cols) }
    }

    /// Returns `proof` with `A` in place of `B` in the types of its five
    /// parts. A `usize` or [`Inf`] part stays as it is. The result is not tied
    /// to the callback, so code can keep it.
    #[allow(clippy::type_complexity)]
    pub fn in_range<LB, N, UB, DL, DU>(
        &self,
        proof: InRange<LB, N, UB, DL, DU>,
    ) -> InRange<
        <LB as SideSubst<B, A>>::Out,
        <N as SideSubst<B, A>>::Out,
        <UB as SideSubst<B, A>>::Out,
        <DL as SideSubst<B, A>>::Out,
        <DU as SideSubst<B, A>>::Out,
    >
    where
        LB: SideSubst<B, A>,
        N: SideSubst<B, A>,
        UB: SideSubst<B, A>,
        DL: SideSubst<B, A>,
        DU: SideSubst<B, A>,
    {
        // As for `number`, the values stay, so the range does too.
        InRange::trusted(
            proof.lb().subst(self),
            (*proof).subst(self),
            proof.ub().subst(self),
            proof.dl().subst(self),
            proof.du().subst(self),
        )
    }
}

/// A part of a proof that [`Rewrite::in_range`] can change:
///
/// - a number gets `A` in place of the label `B` in its type, as [`Subst`]
///   defines,
/// - a `usize` or [`Inf`] stays as it is.
///
/// Sealed: other crates cannot implement it.
pub trait SideSubst<B, A>: Copy + crate::sealed::ProofSeal {
    /// The part after the change.
    type Out: Copy;

    /// Changes the part, as [`Rewrite::number`] does for a number.
    fn subst(self, rewrite: &Rewrite<'_, B, A>) -> Self::Out;
}

impl<B, A, N: Nat + NatSubst<B, A>> SideSubst<B, A> for N {
    type Out = Subst<N, B, A>;

    fn subst(self, rewrite: &Rewrite<'_, B, A>) -> Self::Out {
        rewrite.number(self)
    }
}

impl<B, A> SideSubst<B, A> for usize {
    type Out = usize;

    fn subst(self, _: &Rewrite<'_, B, A>) -> usize {
        self
    }
}

impl<B, A> SideSubst<B, A> for Inf {
    type Out = Inf;

    fn subst(self, _: &Rewrite<'_, B, A>) -> Inf {
        self
    }
}

/// `x`, as the type `Y`, which the caller knows to be `X` when the compiler
/// does not.
///
/// # Safety
///
/// `Y` must be `X`.
#[allow(unsafe_code)]
unsafe fn same_type<X, Y>(x: X) -> Y {
    debug_assert_eq!(core::mem::size_of::<X>(), core::mem::size_of::<Y>());
    let x = core::mem::ManuallyDrop::new(x);
    // SAFETY: `Y` is `X`, and `x` is not dropped, so this moves it.
    unsafe { core::mem::transmute_copy(&*x) }
}

use __private::{Binder, Slot};

impl<Cx, S> Binder<Cx, S> {
    /// Labels `value` with the next label of this context, and returns it
    /// with the binder for the label after that.
    //
    // The signature spells out the label's form, `[Z, S]`, rather than
    // `<N as Linear>::Form`, and the next slot, `[Z, ..S]`, rather than
    // `Inc<N>`, so that it has no projection and no bound. The borrow checker
    // proves `WellFormed` of every input and output of a call whose signature
    // normalizing changed (rustc's HACK(#114936)); those goals mention the
    // context, so with a key per function each call paid one that no other
    // function could reuse. `take` and `Slot::bind` spell theirs out too.
    #[allow(clippy::type_complexity)]
    pub fn bind(self, value: usize) -> (Poly<Cx, LabelForm<S>>, Binder<Cx, CCons<Z, S>>) {
        // This label has not been given out before, and the binder that could
        // give it out again is used up, so no other number has it.
        (Poly::trusted(value), Binder { next: PhantomData })
    }

    /// Labels the length of `iter` with the next label of this context,
    /// making it a [`FixedIterator`] of that length: `entype!(iter v)`. The
    /// length is what [`ExactSizeIterator::len`] says now.
    #[allow(clippy::type_complexity)] // the same pair `bind` returns, with an iterator
    pub fn bind_iter<I, It>(
        self,
        iter: I,
    ) -> (
        LabeledIter<It, Poly<Cx, LabelForm<S>>>,
        Binder<Cx, CCons<Z, S>>,
    )
    where
        I: IntoIterator<IntoIter = It>,
        It: ExactSizeIterator,
    {
        let iter = iter.into_iter();
        let (len, next) = self.bind(iter.len());
        (LabeledIter::new(iter, len), next)
    }

    /// Takes the next slot of this context, whose label is not given out
    /// yet, and returns it with the binder for the slot after it: for a
    /// `entype!` inside a statement, which binds its label where it is
    /// written.
    pub fn take(self) -> (Slot<Cx, S>, Binder<Cx, CCons<Z, S>>) {
        (Slot { label: PhantomData }, Binder { next: PhantomData })
    }
}

impl __private::Number {
    /// `binder.bind(value)`, for `entype!(v)` with `v` a `usize`.
    #[allow(clippy::type_complexity)] // the pair `Binder::bind` returns
    pub fn bind<Cx, S>(
        self,
        binder: Binder<Cx, S>,
        value: usize,
    ) -> (Poly<Cx, LabelForm<S>>, Binder<Cx, CCons<Z, S>>) {
        binder.bind(value)
    }

    /// `slot.bind(value)`, for `entype!(v)` with `v` a `usize`.
    pub fn bind_slot<Cx, S>(self, slot: Slot<Cx, S>, value: usize) -> Poly<Cx, LabelForm<S>> {
        slot.bind(value)
    }
}

impl __private::Length {
    /// `binder.bind_iter(iter)`, for `entype!(v)` with `v` an iterator of
    /// exact size.
    #[allow(clippy::type_complexity)] // the pair `Binder::bind_iter` returns
    pub fn bind<Cx, S, I, It>(
        self,
        binder: Binder<Cx, S>,
        iter: I,
    ) -> (
        LabeledIter<It, Poly<Cx, LabelForm<S>>>,
        Binder<Cx, CCons<Z, S>>,
    )
    where
        I: IntoIterator<IntoIter = It>,
        It: ExactSizeIterator,
    {
        binder.bind_iter(iter)
    }

    /// `slot.bind_iter(iter)`, for `entype!(v)` with `v` an iterator of exact
    /// size.
    pub fn bind_slot<Cx, S, I, It>(
        self,
        slot: Slot<Cx, S>,
        iter: I,
    ) -> LabeledIter<It, Poly<Cx, LabelForm<S>>>
    where
        I: IntoIterator<IntoIter = It>,
        It: ExactSizeIterator,
    {
        slot.bind_iter(iter)
    }
}

impl __private::Neither {
    /// An error, for `entype!(v)` with `v` neither a `usize` nor an iterator
    /// of exact size: it asks for [`EntypeValue`](__private::EntypeValue).
    #[allow(clippy::type_complexity)] // the pair `Binder::bind` returns
    pub fn bind<Cx, S, V: __private::EntypeValue>(
        self,
        _binder: Binder<Cx, S>,
        value: V,
    ) -> (Poly<Cx, LabelForm<S>>, Binder<Cx, CCons<Z, S>>) {
        value.absurd()
    }

    /// As [`bind`](Self::bind), for a slot.
    pub fn bind_slot<Cx, S, V: __private::EntypeValue>(
        self,
        _slot: Slot<Cx, S>,
        value: V,
    ) -> Poly<Cx, LabelForm<S>> {
        value.absurd()
    }
}

impl<Cx, S> Slot<Cx, S> {
    /// Labels `value` with this slot's label.
    pub fn bind(self, value: usize) -> Poly<Cx, LabelForm<S>> {
        // Only this slot has this label, and binding uses the slot up, so no
        // other number has it.
        Poly::trusted(value)
    }

    /// Labels the length of `iter` with this slot's label, making it a
    /// [`FixedIterator`] of that length: `entype!(iter v)`. The length is what
    /// [`ExactSizeIterator::len`] says now.
    pub fn bind_iter<I, It>(self, iter: I) -> LabeledIter<It, Poly<Cx, LabelForm<S>>>
    where
        I: IntoIterator<IntoIter = It>,
        It: ExactSizeIterator,
    {
        let iter = iter.into_iter();
        let len = self.bind(iter.len());
        LabeledIter::new(iter, len)
    }
}
