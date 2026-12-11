# entype-macros

`#[entype]` for the `entype` crate. Use it through `entype`, which re-exports it
as `#[entype::entype]`. See `entype::scope` for what it does.

It also has `static_type!` and `nat_type!`, which `entype::nat::Static!` and
`entype::nat::Nat!` call. These two exist only with the feature `macros` of
`entype`. They are not for use on their own. Each takes the path of `entype`
first, the `$crate` of the `macro_rules!` that calls it, so they work whatever
name `entype` has. Then `static_type!` takes an integer literal, and writes its
type: its digits in base 8, `Dk<..>` around `Z`, the lowest digit outermost.
`nat_type!` takes an expression of numbers, reads it as Rust does (`*` before
`+` and `-`, each from left to right), and works out each part made only of
integers. It writes such a part as its digits, and any other operation as
`Sum<L, R>`, `Diff`, `Prod`, `Max` or `Min` of `entype::algebra`, with the
operands as written. A subtraction of integers below zero is an error at it. A
fragment that a `macro_rules!` passes on, as `$e:expr`, is one operand, as in
parentheses. A literal must be an integer with no suffix but `u128`, up to
`u128::MAX`. Results may be larger.

`#[entype]` on a function that does not have the root key (see below) makes a
key of its own, from the number proc-macro-unique gives the place it is
written at, as the type `entype::scope::__private::SiteKey<Digits>`. The
digits, of 4 bits each (`entype::scope::__private::site`), hold:

- the place in its file: when it is where a macro call starts, as it is for
  an attribute written in the file, the call's index among the macro calls
  of the file, which proc-macro-unique finds by reading the file; for any
  other place, its line and column;
- the file: for a file of one of the build's local packages (the workspace's
  members and path dependencies), the package's number and the file's
  position among the package's files; for any other file, the low 32 bits of
  the hash of its path;
- which of these kinds the file and the place are, or that the place is not
  known.

No digit says which crate is being compiled, so a place gets the same key in
every crate of a build, and two places of one build have the same digits only
when all of these agree, or when two hashed files' low 32 bits clash. The
expansions name `::entype`, so the crate must be a dependency under that name,
unless `#[entype(entype = PATH)]` gives another path.

`#[entype]` gives its function one key, `K`:
`entype::scope::__private::RootKey`, shared by every such function, when its
parameters all have primitive types and its arguments name no label of its own,
and the key of its place otherwise. `#[entype(root_key)]` gives it `RootKey`
whatever its parameters, and `#[entype(id = N)]` the key made from `N`: the
digit of an unknown place, 15, then the digits of `N`, which no place's key
starts with.

An equation in the arguments, `#[entype(A = B + C)]`, or an expression alone,
`#[entype(B + C)]`, becomes where-predicates added last to the item's where
clause, a function's or that of a struct, an enum, a union or an `impl` block
(for a tuple or unit struct, before its `;`): `A: Nat` for each type parameter
it names, and for each operation `L op R` of the right side `L: NatAdd<R>` (or
`NatSub`, `NatMul`, `NatMax`, `NatMin`), with `Output = A` (`Out = A` for
`NatMax` and `NatMin`) on the last of an equation and none for an expression
alone. `Output` is that of `core::ops::Add`, `Sub` or `Mul`, the supertrait that
gives generic code the operator. An operand is a type parameter, an integer
written as its digits (`D2<Z>`, as `Static!(2)` writes it, not a projection such
as `Sum<U1, U1>`, which a where-predicate is not matched against), a function's
label (see below), an operation of labels and integers alone (see below), an
inner operation that an equation names, as `A` for `B + C` with `A = B + C`, or
the result of another inner operation, `Sum<L, R>` and the like. rustc works out
the bounds that a bound such as `L: NatAdd<R>` implies (the sum is a number)
against the bounds as written, so an `R` or an `L` that holds a projection rustc
can work out, such as `Sum<B, C>` where an equation says it is `A`, or
`Sum<K, K>` for labels, would fail. Each bound, `NatAdd<R>`, has the span of its
operator in the attribute, so that rustc's "required by this bound" under a
caller's error underlines that operator, not the whole attribute; the one with
`Output = A` runs from `A` to the equation's last token, so it underlines the
equation. `L` keeps the attribute's span, at which clippy does not take the
predicate for one the user wrote. Each block of the function that binds labels,
`let n = entype!(v);` at its own top level, or a statement there with `entype!`
calls as elements, fields or arguments in its value, is a context: the
function's body has the key `K`, and a block inside `d` such blocks
`After<..After<K>..>`, `d` times, so its labels combine with theirs. A
`const fn` whose body binds labels gets an error at `const`, and is written
without it, so that the body adds no errors of its own. The attribute parses the
body's tokens by hand. It does not rewrite the arguments of other macros, since
it cannot know what they expand to: each `entype!` there gets an error at the
start of the body, and the same error in its place, which rustc reports as one
when the macro expands its arguments as code. In a `macro_rules!` body only the
second is written, in what a rule expands to, so the error comes where the macro
is used. It passes items nested in the function (`fn`, `impl`, `mod`, `trait`,
`const`, `static`) on as they are, whatever their attributes: a nested `fn`'s
attribute may be `#[entype]` under another name.

Each label of a block takes the binder the label before left, which is not
`Clone`. A plain `let n = entype!(v);` becomes
`let (n, binder) = binder.bind(v);`. A statement with `entype!` calls inside
its value first takes a slot for each call, a
`entype::scope::__private::Slot`, which is not `Copy` and is used up when it
binds, in statements of the macro's: `let (slot0, binder) = binder.take();`
and so on, in the order the calls are written. Each `entype!(v)` then becomes
`slot0.bind(v)`, with the number of its slot, where it is written, and
`entype!(iter v)` `slot0.bind_iter(v)`. So `let (x, n) = (f(), entype!(v));`
becomes the `take` and `let (x, n) = (f(), slot0.bind(v));`, and the
statement runs as written: its values in the order written, with the
borrows, temporaries and closure types a function call there would give. A
`entype!` call beside another element of an array, or as a field of a struct
update (`..base`), gets an error in its place instead, since its label's
type fits neither: one error per call, and nothing for rustc to add.

The statement keeps its outer attributes, as written, and its own `let` and
`;`; the statements the attribute writes for the block (the place, the
binder and the slots) get none. A `let n = entype!(v);` with a type or a
`#[cfg(..)]` takes a slot first too, and binds it in its own statement,
`let n: T = slot0.bind(v);`. So when `#[cfg(..)]` attributes, of the
statement or of the struct field a `entype!` is in, leave a label out, its
slot is taken but not used, and each later label keeps the slot that the
types of labels named in the arguments are written with.

In every block that binds labels, the function's body too, the block's first
label also makes the block's place, a local that the block's lifetime
borrows, and the binder. The place is named after that label, so that a
label kept past its block is "`A1` does not live long enough" at that name:
`A1` of `entype!(A1 @ v)`; else `n` of `let n = entype!(v);`, or, for a `let`
whose pattern has the value's shape down to the first label, the variable
that takes it; else `label`, at the `entype!` call. rustc names a local in
such an error only when the local comes from the user's code or from a
`macro_rules!` of the user's crate, and a local with the user's own name is
a variable the code after it can read. So a place named after a variable
that takes the label is that variable, written as the user wrote it, when
the label's statement shadows it and no code between names it: the value
does not name it (a string literal that has the name as a word counts, for
`format!("{n}")`), the statement has no `#[cfg(..)]`, nor its struct fields,
and no `else`. Any other place is made by a `macro_rules! entype_place` that
the attribute writes into the block, with the span of the name: the place's
name comes from the macro's body, which gives it a hygiene of its own. The
macro's name is visible to the code after it in the block. Its place is
`mut`, so that a name that is also a constant, a static or a unit or tuple
struct or variant is rustc's error "let bindings cannot shadow ..." rather
than a pattern, and its statement allows `unused_mut`, and `non_snake_case`
when the name is not snake case.

The macros write their code with template-quote's `quote!` and
`quote_spanned!`, on `proc_macro2` tokens, which the entry points convert from
and to the compiler's.

A `macro_rules!` passes each fragment it fills in, except `ident`, `lifetime`
and `tt`, in a group without delimiters. The attribute looks through such a
group wherever it reads the code's shape: the visibility before `fn` (maybe
empty), the ABI, the body, the start and end of a statement, a `let`'s
pattern and value, a `entype!` call, a path that is called, the inside of an
attribute, and an operand of an equation, where the group counts as
parentheses. rustc reads a group that a proc macro writes as if it had no
delimiters, so the attribute writes such a group in parentheses where an
operator stands next to it and it holds more than one token: `$e * 2` with
`$e` = `a + b` stays `(a + b) * 2`. It leaves out the parentheses for a path
and a negative literal, which no operator splits. A `let` statement or an
item passed in whole, or a group that is a whole statement, is written
without its group.

The macros' own locals, other than the place, have mixed-site hygiene, so
code around them cannot name them, and names that end in a suffix of 16 hex
digits, a hash of the function's signature, so they are not names code would
write.

`entype!(NAME @ v)` gives the label a name, which an expression in the arguments
may use: `#[entype(N + A1)]` for `entype!(A1 @ x)`. The attribute first expands
the body, noting each name with its label's block's depth, its slot in the block
and the blocks around it that make contexts; then it reads the arguments, and
writes each operation that names a type parameter as a where-predicate, with
each label's type, `Poly<Ctx<'h, KEY>, FORM>`, in place of its name, the form,
`[Z, [Z, .., Z, U1]]`, spelled out in `CCons` and `CNil`, and `for<'h0, ..>` in
front over the lifetimes of the blocks of the labels the predicate names (`'h0`
for the body's, `'h1` for a block one level in, and so on). Spelling the form
out, rather than writing `Dynamic<.., U0>`, whose form is a projection, lets a
predicate name the result of mixing, as
`for<'h0> Sum<N, L<'h0>>: NatMul<L<'h0>>` for `(N + A1) * A1`: rustc does not
work out that projection inside such a bound. An operation of labels and
integers alone gets no predicate, and is spelled out too, as the polynomial in
the labels it is: the attribute adds and multiplies the labels' terms itself,
and writes the result in the crate's normal form (see `entype::poly::Poly`), a
static number when no label is left, else a `Poly` of the context of the deepest
block, with the coefficients of the other blocks' labels as numbers of their own
contexts. A difference, `max(..)` or `min(..)` of labels alone is worked out
where the types decide it, the right side at most the left in every term (or the
other way round), and left as `Diff<..>` and the like otherwise, for the crate's
error. A predicate two expressions share is written once. The attribute writes
nothing else into the signature: the name is not a type, and in the body it
names nothing but the place of its block, when the label is the block's first. A
name given by two `entype!` calls, or that is also a generic parameter's, is an
error at the name, and the expressions that use it are left out. An expression
of labels and integers alone, one that mixes labels of two blocks side by side,
an equation that names a label, and a name that is neither a type parameter nor
a label's are errors in the arguments.
