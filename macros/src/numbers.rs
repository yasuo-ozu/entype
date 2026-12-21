//! `static_type!` and `nat_type!`, which `entype::nat::Static!` and
//! `entype::nat::Nat!` call with the path of `entype` in front, their `$crate`:
//! the type of an integer literal, and the type of an expression over
//! numbers.
//!
//! Each part made only of integers is worked out here and written as its
//! digits, `Dk<..>` around `Z`. A bound on a type parameter can hold such a
//! type. It cannot hold an operation over constants that rustc still has to
//! work out, such as `Sum<U1, U2>`: rustc works out the bounds that `NatAdd`
//! implies (the sum is a number) against the bounds as written, so for
//! `N: NatAdd<Sum<U1, U2>>` it looks for `N: Add<U3>`, which no bound states
//! as written. A part with any other operand stays an operation, as
//! `Sum<N, R>`, with its integer parts worked out.

use crate::error_call;
use proc_macro2::{Delimiter, Ident, Literal, Spacing, Span, TokenStream, TokenTree};
use std::cmp::Ordering;
use std::fmt;
use template_quote::quote;

/// A natural number of any size, as its base-8 digits, the lowest first, with
/// no zero at the top: zero has no digits. A static number's type spells the
/// same digits, `Dk<..>` around `Z`, the lowest outermost.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Octal(Vec<u8>);

impl Octal {
    pub(crate) fn from_u128(mut n: u128) -> Octal {
        let mut digits = Vec::new();
        while n > 0 {
            digits.push((n % 8) as u8);
            n /= 8;
        }
        Octal(digits)
    }

    /// `self`, without zeros at the top.
    fn trimmed(mut self) -> Octal {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        self
    }

    fn add(&self, other: &Octal) -> Octal {
        let mut digits = Vec::new();
        let mut carry = 0;
        for k in 0..self.0.len().max(other.0.len()) {
            let sum = self.0.get(k).unwrap_or(&0) + other.0.get(k).unwrap_or(&0) + carry;
            digits.push(sum % 8);
            carry = sum / 8;
        }
        if carry > 0 {
            digits.push(carry);
        }
        Octal(digits)
    }

    /// `self - other`, or `None` if that is below zero.
    fn sub(&self, other: &Octal) -> Option<Octal> {
        if self < other {
            return None;
        }
        let mut digits = Vec::new();
        let mut borrow = 0;
        for (k, &d) in self.0.iter().enumerate() {
            let take = other.0.get(k).unwrap_or(&0) + borrow;
            borrow = u8::from(d < take);
            digits.push(d + 8 * borrow - take);
        }
        Some(Octal(digits).trimmed())
    }

    fn mul(&self, other: &Octal) -> Octal {
        let mut sums = vec![0u64; self.0.len() + other.0.len()];
        for (j, &a) in self.0.iter().enumerate() {
            for (k, &b) in other.0.iter().enumerate() {
                sums[j + k] += u64::from(a) * u64::from(b);
            }
        }
        let mut carry = 0;
        let digits = sums
            .into_iter()
            .map(|sum| {
                let sum = sum + carry;
                carry = sum / 8;
                (sum % 8) as u8
            })
            .collect();
        Octal(digits).trimmed()
    }
}

impl Ord for Octal {
    fn cmp(&self, other: &Octal) -> Ordering {
        // More digits is larger, since neither has a zero at the top.
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for Octal {
    fn partial_cmp(&self, other: &Octal) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// In decimal, for messages.
impl fmt::Display for Octal {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mut rest = self.0.clone();
        let mut decimal = Vec::new();
        while !rest.is_empty() {
            // `rest / 10`, from the top digit down, and its remainder.
            let mut remainder = 0;
            for d in rest.iter_mut().rev() {
                let n = remainder * 8 + *d;
                *d = n / 10;
                remainder = n % 10;
            }
            decimal.push(char::from(b'0' + remainder));
            while rest.last() == Some(&0) {
                rest.pop();
            }
        }
        if decimal.is_empty() {
            decimal.push('0');
        }
        f.write_str(&decimal.iter().rev().collect::<String>())
    }
}

/// The static number `n` as its type, in the crate at `krate`: `Dk<..>`
/// around `Z`, `8 * N + k` for `Dk<N>`, the lowest digit outermost. It holds
/// no projection, so a bound on a type parameter can hold it.
pub(crate) fn digits_type(n: &Octal, krate: &TokenStream) -> TokenStream {
    let digits: Vec<Ident> =
        n.0.iter()
            .map(|d| Ident::new(&format!("D{d}"), Span::call_site()))
            .collect();
    quote!(#(#krate::algebra::#digits<)* #krate::algebra::Z #(for _ in &digits) { > })
}

/// Why a literal is not a number that `Static!` and `Nat!` take.
#[derive(Debug, PartialEq)]
enum NotANumber {
    /// Not an integer: a string, a character, a float.
    NotAnInteger,
    /// An integer with a suffix other than `u128`, such as `u8`.
    Suffix,
    /// An integer above `u128::MAX`.
    TooLarge,
}

/// The value of the integer literal `text`: digits in base 10, 16 (`0x`), 8
/// (`0o`) or 2 (`0b`), with `_` between them, no suffix but `u128`, and at
/// most `u128::MAX`. These are the literals that the macros of `entype`
/// without its `macros` feature take: they work a literal out as a `u128`.
fn literal_value(text: &str) -> Result<u128, NotANumber> {
    if !text.starts_with(|c: char| c.is_ascii_digit()) {
        return Err(NotANumber::NotAnInteger);
    }
    let (radix, body) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, text),
    };
    // The digits run to the first character that is neither a digit of the
    // base nor `_`; a suffix starts with `u` or `i`, which no base has.
    let end = body
        .find(|c: char| c != '_' && !c.is_digit(radix))
        .unwrap_or(body.len());
    let (digits, suffix) = body.split_at(end);
    let digits: String = digits.chars().filter(|&c| c != '_').collect();
    if digits.is_empty() {
        return Err(NotANumber::NotAnInteger);
    }
    const SUFFIXES: &[&str] = &[
        "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
    ];
    match suffix {
        "" | "u128" => {}
        s if SUFFIXES.contains(&s) => return Err(NotANumber::Suffix),
        // A float, as `1.5`, `1e3` or `1f32`.
        _ => return Err(NotANumber::NotAnInteger),
    }
    u128::from_str_radix(&digits, radix).map_err(|_| NotANumber::TooLarge)
}

/// The value of `lit` when it is an integer literal with no suffix or
/// `usize`, as in `entype!(3)`, which gives the static number: `None` for any
/// other literal.
pub(crate) fn usize_literal(lit: &proc_macro2::Literal) -> Option<Octal> {
    let text = lit.to_string();
    let text = text.strip_suffix("usize").unwrap_or(&text);
    literal_value(text).ok().map(Octal::from_u128)
}

/// `compile_error!(msg)` at the tokens from `start` to `end`, in place of a
/// type.
fn error(start: Span, end: Span, msg: &str) -> TokenStream {
    error_call(start, end, msg, Delimiter::Parenthesis)
}

/// The tokens `toks`, without the invisible groups around them that a
/// `macro_rules!` puts around a fragment it passes on, as `$n:literal`.
fn unwrap_none(toks: &[TokenTree]) -> Vec<TokenTree> {
    match toks {
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::None => {
            unwrap_none(&g.stream().into_iter().collect::<Vec<_>>())
        }
        _ => toks.to_vec(),
    }
}

/// The value of the literal `lit`, or the error at it. `of` names the macro.
fn number(lit: &Literal, of: &str) -> Result<Octal, TokenStream> {
    let text = lit.to_string();
    let msg = match literal_value(&text) {
        Ok(n) => return Ok(Octal::from_u128(n)),
        Err(NotANumber::NotAnInteger) => {
            format!("`{text}` is not a number: `{of}` takes integers, such as `3` or `100`")
        }
        Err(NotANumber::Suffix) => format!(
            "`{of}` takes an integer with no suffix, as `100`: `{text}` has a suffix of a \
             primitive type"
        ),
        Err(NotANumber::TooLarge) => format!(
            "`{text}` is larger than `u128::MAX`, the largest integer that `{of}` takes \
             as a literal"
        ),
    };
    Err(error(lit.span(), lit.span(), &msg))
}

/// The path of `entype` that the macro is called with, its first token, which
/// is `$crate`, and the tokens after it. `$crate` keeps the span that says
/// which crate it names, so that the paths work whatever name `entype` has.
fn split_krate(input: TokenStream) -> (TokenStream, Vec<TokenTree>) {
    let mut toks = input.into_iter();
    let krate = toks.next().into_iter().collect();
    (krate, toks.collect())
}

/// `Static!(n)`: the type of the integer literal `n`, as its digits. The
/// input is the path of `entype`, as `$crate`, and the literal.
pub(crate) fn static_type(input: TokenStream) -> TokenStream {
    let (krate, toks) = split_krate(input);
    match unwrap_none(&toks).as_slice() {
        [TokenTree::Literal(lit)] => match number(lit, "Static!") {
            Ok(n) => digits_type(&n, &krate),
            Err(e) => e,
        },
        _ => {
            let msg = "`Static!` takes an integer literal, such as `Static!(100)`";
            let (start, end) = match (toks.first(), toks.last()) {
                (Some(first), Some(last)) => (first.span(), last.span()),
                _ => (Span::call_site(), Span::call_site()),
            };
            error(start, end, msg)
        }
    }
}

/// `Nat!(expr)`: the type of the expression `expr` over numbers. The input
/// is the path of `entype`, as `$crate`, and the expression.
pub(crate) fn nat_type(input: TokenStream) -> TokenStream {
    let (krate, toks) = split_krate(input);
    let reader = Reader { krate: &krate };
    match reader.sum(&toks, Span::call_site()) {
        Ok(part) => reader.ty(part.value),
        Err(e) => e,
    }
}

const SHAPE: &str = "`Nat!` takes an expression of numbers: types, as `N` or `U3`, integers, \
    `+`, `-`, `*`, parentheses, `max(..)` and `min(..)`, as `N + 2 * M`";

/// An operation of `Nat!`.
#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Max,
    Min,
}

impl Op {
    /// The alias in `entype::algebra` that names the result.
    fn alias(self) -> &'static str {
        match self {
            Op::Add => "Sum",
            Op::Sub => "Diff",
            Op::Mul => "Prod",
            Op::Max => "Max",
            Op::Min => "Min",
        }
    }
}

/// A part of an expression, read.
enum Value {
    /// Made only of integers: worked out.
    Const(Octal),
    /// With another operand: its type, as an operation such as `Sum<L, R>`
    /// around the operands, or the operand as written.
    Type(TokenStream),
}

/// A part of an expression, and the spans of its first and last tokens.
struct Part {
    value: Value,
    first: Span,
    last: Span,
}

/// Reads the expression of `Nat!`: `+` and `-` bind least, then `*`, each
/// from left to right, as in Rust.
struct Reader<'a> {
    krate: &'a TokenStream,
}

impl Reader<'_> {
    /// The type of `value`.
    fn ty(&self, value: Value) -> TokenStream {
        match value {
            Value::Const(n) => digits_type(&n, self.krate),
            Value::Type(ty) => ty,
        }
    }

    /// `left op right`: worked out if both are made only of integers.
    /// `first` and `last` are the spans of the operation's first and last
    /// tokens.
    fn apply(
        &self,
        left: Part,
        op: Op,
        right: Part,
        first: Span,
        last: Span,
    ) -> Result<Part, TokenStream> {
        let value = match (left.value, right.value) {
            (Value::Const(a), Value::Const(b)) => Value::Const(match op {
                Op::Add => a.add(&b),
                Op::Sub => a.sub(&b).ok_or_else(|| {
                    let msg = format!(
                        "`Nat!` cannot subtract {b} from {a}: the result would be below zero, \
                         and a number is never negative"
                    );
                    error(first, last, &msg)
                })?,
                Op::Mul => a.mul(&b),
                Op::Max => a.max(b),
                Op::Min => a.min(b),
            }),
            (l, r) => {
                let (l, r) = (self.ty(l), self.ty(r));
                let alias = Ident::new(op.alias(), Span::call_site());
                let krate = self.krate;
                Value::Type(quote!(#krate::algebra::#alias<#l, #r>))
            }
        };
        Ok(Part { value, first, last })
    }

    /// A sum: `toks` split at the `+` and `-` outside groups. `around` is
    /// where to report an empty expression.
    fn sum(&self, toks: &[TokenTree], around: Span) -> Result<Part, TokenStream> {
        let terms = split(toks, |k| match &toks[k] {
            TokenTree::Punct(p) if p.as_char() == '+' => Some(Op::Add),
            // Not the `-` of `->`.
            TokenTree::Punct(p) if p.as_char() == '-' && !is_arrow(toks, k) => Some(Op::Sub),
            _ => None,
        });
        self.fold(terms, around, |toks| self.product(toks))
    }

    /// A product: `toks`, a term with no `+` or `-` outside groups, split at
    /// its `*`s.
    fn product(&self, toks: &[TokenTree]) -> Result<Part, TokenStream> {
        let factors = split(toks, |k| match &toks[k] {
            TokenTree::Punct(p) if p.as_char() == '*' => Some(Op::Mul),
            _ => None,
        });
        self.fold(factors, toks[0].span(), |toks| self.factor(toks))
    }

    /// The `pieces` that `split` gives, each read by `read`, with their
    /// operations applied from left to right. A piece that is empty, as in
    /// `1 + + 2` or `-1`, is an error at the operator next to it, or at
    /// `around` if there is none.
    fn fold(
        &self,
        pieces: Vec<Piece<'_>>,
        around: Span,
        read: impl Fn(&[TokenTree]) -> Result<Part, TokenStream>,
    ) -> Result<Part, TokenStream> {
        if let Some(k) = pieces.iter().position(|(_, toks)| toks.is_empty()) {
            let next = pieces.get(k + 1).and_then(|(op, _)| *op);
            let at = pieces[k].0.or(next).map_or(around, |(_, span)| span);
            return Err(error(at, at, SHAPE));
        }
        let mut acc: Option<Part> = None;
        for (op, toks) in pieces {
            let part = read(toks)?;
            acc = Some(match (acc, op) {
                (Some(left), Some((op, _))) => {
                    let (first, last) = (left.first, part.last);
                    self.apply(left, op, part, first, last)?
                }
                _ => part,
            });
        }
        acc.ok_or_else(|| error(around, around, SHAPE))
    }

    /// One factor: a parenthesized expression, `max(..)` or `min(..)` of two,
    /// an integer, or a type, as written.
    fn factor(&self, toks: &[TokenTree]) -> Result<Part, TokenStream> {
        let first = toks[0].span();
        let last = toks[toks.len() - 1].span();
        let part = |value| Ok(Part { value, first, last });
        match toks {
            // A parenthesized expression, or a fragment that a `macro_rules!`
            // passes on, as `$n:literal`, `$t:ty` or `$e:expr`, which is one
            // operand too: `$e * 2` with `$e` = `1 + 2` is `(1 + 2) * 2`.
            [TokenTree::Group(g)]
                if matches!(g.delimiter(), Delimiter::Parenthesis | Delimiter::None) =>
            {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                if inner.is_empty() {
                    return Err(error(g.span(), g.span(), SHAPE));
                }
                part(self.sum(&inner, g.span())?.value)
            }
            [TokenTree::Literal(lit)] => part(Value::Const(number(lit, "Nat!")?)),
            [TokenTree::Ident(f), TokenTree::Group(g)]
                if g.delimiter() == Delimiter::Parenthesis =>
            {
                let op = match f.to_string().as_str() {
                    "max" => Op::Max,
                    "min" => Op::Min,
                    other => {
                        let msg = format!(
                            "`{other}(..)` is not a function of `Nat!`: they are `max(..)` and \
                             `min(..)`"
                        );
                        return Err(error(f.span(), f.span(), &msg));
                    }
                };
                let args = split_args(g.stream());
                let [a, b] = args.as_slice() else {
                    let msg = "`max(..)` and `min(..)` take two arguments, as `max(A, B)`";
                    return Err(error(f.span(), g.span(), msg));
                };
                let a = self.sum(a, g.span())?;
                let b = self.sum(b, g.span())?;
                self.apply(a, op, b, first, last)
            }
            _ => part(Value::Type(toks.iter().cloned().collect())),
        }
    }
}

/// A piece of an expression between its operators: the operation before it,
/// with the operator's span, and its tokens.
type Piece<'a> = (Option<(Op, Span)>, &'a [TokenTree]);

/// `toks` split at the tokens `at` gives an operation for, outside groups:
/// each piece with the operation before it and that operator's span.
fn split(toks: &[TokenTree], at: impl Fn(usize) -> Option<Op>) -> Vec<Piece<'_>> {
    let mut pieces = Vec::new();
    let (mut start, mut before) = (0, None);
    for k in 0..toks.len() {
        if let Some(op) = at(k) {
            pieces.push((before, &toks[start..k]));
            before = Some((op, toks[k].span()));
            start = k + 1;
        }
    }
    pieces.push((before, &toks[start..]));
    pieces
}

/// Whether `toks[k]` is the `-` of `->`.
fn is_arrow(toks: &[TokenTree], k: usize) -> bool {
    matches!(&toks[k], TokenTree::Punct(p) if p.spacing() == Spacing::Joint)
        && matches!(toks.get(k + 1), Some(TokenTree::Punct(q)) if q.as_char() == '>')
}

/// The arguments of `max(..)` or `min(..)`: `ts` split at its commas outside
/// groups, or nothing if one of them is empty. A comma in a type's generic
/// arguments splits too, as in `Nat!` without the `macros` feature of `entype`;
/// such a type goes in parentheses.
fn split_args(ts: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut args = vec![Vec::new()];
    for tt in ts {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == ',' => args.push(Vec::new()),
            _ => args.last_mut().expect("never empty").push(tt),
        }
    }
    if args.iter().any(Vec::is_empty) {
        return Vec::new();
    }
    args
}

#[cfg(test)]
mod tests {
    use super::*;

    fn octal(n: u128) -> Octal {
        Octal::from_u128(n)
    }

    #[test]
    fn arithmetic_matches_u128() {
        let values = [
            0u128,
            1,
            2,
            7,
            8,
            9,
            63,
            64,
            65,
            100,
            511,
            512,
            4097,
            1 << 40,
            u64::MAX as u128,
        ];
        for &a in &values {
            for &b in &values {
                assert_eq!(octal(a).add(&octal(b)), octal(a + b), "{a} + {b}");
                assert_eq!(octal(a).mul(&octal(b)), octal(a * b), "{a} * {b}");
                assert_eq!(
                    octal(a).sub(&octal(b)),
                    a.checked_sub(b).map(octal),
                    "{a} - {b}"
                );
                assert_eq!(octal(a).cmp(&octal(b)), a.cmp(&b), "{a} cmp {b}");
            }
            assert_eq!(octal(a).to_string(), a.to_string());
        }
        // Past `u128`.
        let max = octal(u128::MAX);
        let square = max.mul(&max);
        assert_eq!(
            square.to_string(),
            "115792089237316195423570985008687907852589419931798687112530834793049593217025"
        );
        assert_eq!(square.sub(&max.mul(&max)), Some(octal(0)));
        assert_eq!(max.add(&octal(1)).sub(&octal(1)), Some(max));
    }

    #[test]
    fn literals_as_static_takes_them() {
        assert_eq!(literal_value("0"), Ok(0));
        assert_eq!(literal_value("100"), Ok(100));
        assert_eq!(literal_value("1_000"), Ok(1000));
        assert_eq!(literal_value("0x64"), Ok(100));
        assert_eq!(literal_value("0x1f32"), Ok(0x1f32));
        assert_eq!(literal_value("0o144"), Ok(100));
        assert_eq!(literal_value("0b1100100"), Ok(100));
        assert_eq!(literal_value("100u128"), Ok(100));
        assert_eq!(literal_value("007"), Ok(7));
        assert_eq!(
            literal_value("340282366920938463463374607431768211455"),
            Ok(u128::MAX)
        );
        assert_eq!(
            literal_value("340282366920938463463374607431768211456"),
            Err(NotANumber::TooLarge)
        );
        assert_eq!(literal_value("100u8"), Err(NotANumber::Suffix));
        assert_eq!(literal_value("100usize"), Err(NotANumber::Suffix));
        for bad in [
            "1.5", "1e3", "1f32", "\"7\"", "'a'", "0x", "b'a'", "1.", "true",
        ] {
            assert_eq!(literal_value(bad), Err(NotANumber::NotAnInteger), "{bad}");
        }
    }

    #[test]
    fn digits_lowest_outermost() {
        let krate = quote!(::entype);
        let ty = |n| digits_type(&octal(n), &krate).to_string().replace(' ', "");
        assert_eq!(ty(0), "::entype::algebra::Z");
        assert_eq!(
            ty(8),
            "::entype::algebra::D0<::entype::algebra::D1<::entype::algebra::Z>>"
        );
        assert_eq!(
            ty(100),
            "::entype::algebra::D4<::entype::algebra::D4<::entype::algebra::D1<::entype::algebra::Z>>>"
        );
    }
}
