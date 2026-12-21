#![doc = include_str!("../README.md")]

use proc_macro_unique::{Cache, FileKey, Place, SiteUnique, file_unique, site_unique};
use proc_macro2::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};
use std::cell::RefCell;
use std::hash::{DefaultHasher, Hash, Hasher};
use template_quote::{quote, quote_spanned};

mod numbers;

/// What proc-macro-unique keeps across the macro calls of one rustc process:
/// the calls it found in each file it read, and, for the file keys, the
/// build's local packages (it runs `cargo metadata` once), their file lists
/// and the paths it looked up. No key depends on it.
static CACHE: Cache = Cache::new();

/// The prefix of the locals the macros make. They get mixed-site hygiene, so
/// the code around them cannot name them, and each `#[entype]` ends their names
/// with a suffix of its own (see `SUFFIX`), so they are not names code would
/// write either.
const LOCAL: &str = "__entype_";

thread_local! {
    /// The suffix of the locals of the `#[entype]` being expanded: 16 hex
    /// digits of a hash of the function's signature. It looks random, but the
    /// same function gets the same names in every build.
    static SUFFIX: RefCell<String> = const { RefCell::new(String::new()) };
}

/// Sets the suffix of the locals for the function with the tokens `head`
/// before its body.
fn set_suffix(head: &TokenStream) {
    let mut hasher = DefaultHasher::new();
    head.to_string().hash(&mut hasher);
    let suffix = format!("{:016x}", hasher.finish());
    SUFFIX.with(|s| *s.borrow_mut() = suffix);
}

/// The name of the macro's local `name`: `LOCAL`, `name`, `_` and the suffix.
fn local_name(name: &str) -> String {
    SUFFIX.with(|s| format!("{LOCAL}{name}_{}", s.borrow()))
}

/// The low 32 bits of `n`.
fn low32(n: u64) -> u64 {
    n & 0xffff_ffff
}

/// Appends `n` as digits of 3 bits, the low ones first, each with a fourth
/// bit set when more follow: no number's digits start another's.
fn varint(mut n: u64, digits: &mut Vec<u64>) {
    loop {
        let low = n & 7;
        n >>= 3;
        if n == 0 {
            digits.push(low);
            break;
        }
        digits.push(low | 8);
    }
}

/// For an index of 8 or more of a call in a local file: the first digit of
/// the key, and the least index it holds. After the `n`th, `n + 1` digits
/// follow, the index less that least one, highest digit first; after the
/// last, the rest as a `varint`. An index below 8 is the first digit itself.
const INDEX_DIGITS: [(u64, u64); 4] = [(8, 8), (9, 24), (10, 280), (11, 4376)];

/// The first digit of a key with the index of a call in a hashed file, then
/// the index as a `varint`.
const HASHED_INDEX: u64 = 12;

/// The first digit of a key with a line and a column in a local file, then
/// each as a `varint`.
const LOCAL_POSITION: u64 = 13;

/// As `LOCAL_POSITION`, for a hashed file.
const HASHED_POSITION: u64 = 14;

/// The key of every place when no place is known: this digit alone. Followed
/// by a number as a `varint`, it is the key `#[entype(id = N)]` gives (see
/// `id_digits`).
const NO_PLACE: u64 = 15;

/// For a local package or file number of 13 or more: the digit that comes
/// first, and the least number it holds. After the `n`th, `n + 1` digits
/// follow, the number less that least one, highest digit first; after the
/// last, the rest as a `varint`. A number below 13 is the digit itself.
const NUMBER_DIGITS: [(u64, u64); 3] = [(13, 13), (14, 29), (15, 285)];

/// The key of a place, `entype::scope::__private::SiteKey<..>`: a list of
/// digits of 4 bits, which only have to differ between two places and compare
/// cheaply.
///
/// - The first digit says which kind the file and the place are, and holds
///   a small index. For an index in a local file, the usual case, it is the
///   index itself below 8, and else says how many digits of the index follow
///   (1 to 3, more as a `varint`): an index below 24 takes two digits in all,
///   below 280 three. Other places follow it as `varint`s: an index in a
///   hashed file, or a line and a column.
/// - The file. A local file: the package's number, then the file's position
///   in the package, each one digit when below 13, two below 29, three below
///   285 (see `NUMBER_DIGITS`). A hashed file: the low 32 bits of the hash,
///   in 8 digits.
///
/// No place, as in an IDE that gives none, is the one digit `NO_PLACE`.
///
/// Each part ends where the next begins, and the first digit says what
/// follows, so no key is the start of another, and two places have the same
/// digits only when their file and place agree, up to the 32 bits a hashed
/// file keeps.
fn site_digits(id: Option<SiteUnique>) -> Vec<u64> {
    match id {
        None => vec![NO_PLACE],
        Some(id) => {
            let file = file_unique(&id.path, Some(&CACHE));
            key_digits(file.key, id.place)
        }
    }
}

/// The digits of the key `#[entype(id = N)]` gives: `NO_PLACE`, then `N` as a
/// `varint`. The only place key that starts with `NO_PLACE` is that digit
/// alone, so no id's key is a place's, and two ids' keys differ.
fn id_digits(id: u64) -> Vec<u64> {
    let mut digits = vec![NO_PLACE];
    varint(id, &mut digits);
    digits
}

/// `<krate>::scope::SiteKey<..>` with the digits `digits`, where `krate` is
/// the path of the `entype` crate.
fn key_type(digits: &[u64], krate: &TokenStream) -> TokenStream {
    let digits: Vec<Ident> = digits
        .iter()
        .map(|d| Ident::new(&format!("S{d}"), Span::call_site()))
        .collect();
    quote! {
        #krate::scope::__private::SiteKey
            #(<#krate::scope::__private::site::#digits)*
            <#krate::scope::__private::site::End
            #(for _ in &digits) { > }
        >
    }
}

/// The digits of the key of `place` in the file `file`.
fn key_digits(file: FileKey, place: Place) -> Vec<u64> {
    let mut digits = Vec::new();
    let local = file.is_local();
    match (place, local) {
        (Place::Index(index), true) => local_index(u64::from(index), &mut digits),
        (Place::Index(index), false) => {
            digits.push(HASHED_INDEX);
            varint(u64::from(index), &mut digits);
        }
        (Place::Position { line, column }, _) => {
            digits.push(if local {
                LOCAL_POSITION
            } else {
                HASHED_POSITION
            });
            varint(u64::from(line), &mut digits);
            varint(u64::from(column), &mut digits);
        }
    }
    match file {
        FileKey::Local { package, file } => {
            number(u64::from(package), &mut digits);
            number(u64::from(file), &mut digits);
        }
        FileKey::Hashed(hash) => {
            let low = low32(hash);
            digits.extend((0..8).rev().map(|i| (low >> (4 * i)) & 15));
        }
    }
    digits
}

/// Appends a local package or file number (see `NUMBER_DIGITS`).
fn number(n: u64, digits: &mut Vec<u64>) {
    digits_from(n, &NUMBER_DIGITS, digits);
}

/// Appends the first digit and the index of a call in a local file (see
/// `INDEX_DIGITS`).
fn local_index(index: u64, digits: &mut Vec<u64>) {
    digits_from(index, &INDEX_DIGITS, digits);
}

/// Appends `n` as the digit itself when it is below the least number of
/// `table`, else as the table's digit for it and the digits that follow
/// (see `INDEX_DIGITS`).
fn digits_from(n: u64, table: &[(u64, u64)], digits: &mut Vec<u64>) {
    let Some((count, (first, base))) = table
        .iter()
        .copied()
        .enumerate()
        .take_while(|&(_, (_, base))| base <= n)
        .last()
    else {
        digits.push(n);
        return;
    };
    digits.push(first);
    let rest = n - base;
    if count + 1 == table.len() {
        varint(rest, digits);
    } else {
        digits.extend((0..=count).rev().map(|i| (rest >> (4 * i)) & 15));
    }
}

/// The key of the place of the macro call being expanded.
fn site_key(krate: &TokenStream) -> TokenStream {
    let id = site_unique(proc_macro::Span::call_site(), Some(&CACHE));
    key_type(&site_digits(id), krate)
}

/// `::entype`, the path of the `entype` crate unless `#[entype(entype = PATH)]`
/// gives another.
fn default_krate() -> TokenStream {
    quote!(::entype)
}

/// `ts` as one stream on the compiler's side of the proc-macro bridge. A
/// stream that proc-macro2 builds keeps its trees on the macro's side until
/// they are needed on the other, and each copy of it sends them across again.
/// A key is spliced more than once, and a `SiteKey` is a few hundred tokens,
/// so a key is sent once, and each copy is then one stream, spliced without
/// being walked.
fn on_compiler_side(ts: TokenStream) -> TokenStream {
    proc_macro::TokenStream::from(ts).into()
}

/// `compile_error!(msg);` at `span`.
fn error(span: Span, msg: &str) -> TokenStream {
    let call = error_call(span, span, msg, Delimiter::Parenthesis);
    quote_spanned!(span => #call;)
}

/// `compile_error!(msg)` from `start` to `end`, with `delimiter` around the
/// message, so that it stands where the user's `entype!` with that delimiter
/// stood. The path gets the span `start` and the group `end`: rustc spans a
/// macro call from its first token to its last. A template cannot take a
/// group's delimiter from a variable, so the group is made here.
fn error_call(start: Span, end: Span, msg: &str, delimiter: Delimiter) -> TokenStream {
    let mut message = Group::new(delimiter, quote!(#msg));
    message.set_span(end);
    quote_spanned!(start => ::core::compile_error! #message)
}

/// The key of every function whose parameters all have primitive types and
/// whose arguments name no label of its own, and of every
/// `#[entype(root_key)]`.
fn root_key(krate: &TokenStream) -> TokenStream {
    quote!(#krate::scope::__private::RootKey)
}

/// The group `g` with the tokens `stream` in place of its own.
fn regroup(g: &Group, stream: TokenStream) -> TokenTree {
    let mut new = Group::new(g.delimiter(), stream);
    new.set_span(g.span());
    TokenTree::Group(new)
}

/// The macro's local `name` (see `local_name`), with mixed-site hygiene: the
/// code around it cannot name it.
fn local(name: &str) -> Ident {
    Ident::new(&local_name(name), Span::mixed_site())
}

fn is_ident(tt: Option<&TokenTree>, name: &str) -> bool {
    matches!(tt, Some(TokenTree::Ident(id)) if id == name)
}

fn is_punct(tt: Option<&TokenTree>, ch: char) -> bool {
    matches!(tt, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn is_group(tt: Option<&TokenTree>, delimiter: Delimiter) -> bool {
    matches!(tt, Some(TokenTree::Group(g)) if g.delimiter() == delimiter)
}

/// Whether `tt` is the name `entype` or `r#entype`.
fn is_entype(tt: Option<&TokenTree>) -> bool {
    is_ident(tt, "entype") || is_ident(tt, "r#entype")
}

/// Whether the tokens of `g` may name `entype`: a `entype!` call. One trip
/// across the proc-macro bridge prints the group; walking it costs a trip per
/// token, so a group without the word, which the attribute never changes, is
/// passed on as it is, unwalked. (It is printed as a `proc_macro` stream, which
/// saves the copy that printing a `proc_macro2` stream makes.)
fn may_name_entype(g: &Group) -> bool {
    proc_macro::TokenStream::from(g.stream())
        .to_string()
        .contains("entype")
}

/// Whether `toks[i]` and `toks[i + 1]` are `::`.
fn is_path_sep(toks: &[TokenTree], i: usize) -> bool {
    matches!(toks.get(i), Some(TokenTree::Punct(p)) if p.as_char() == ':' && p.spacing() == Spacing::Joint)
        && is_punct(toks.get(i + 1), ':')
}

/// A call `entype!(..)` starting at `toks[i]`, written `entype!`,
/// `entype::entype!` or `::entype::entype!`, each `entype` also as `r#entype`:
/// how many tokens it takes, the last being the group. A `entype` that ends a
/// longer path, as in `other::entype!`, is another macro.
fn entype_call(toks: &[TokenTree], i: usize) -> Option<usize> {
    // After `::`, as in `other::entype!`; not after one `:`, as in a struct
    // literal's field `a: entype!(v)`.
    let after_path = i >= 2 && is_path_sep(toks, i - 2);
    let call_at = |j: usize| {
        is_entype(toks.get(j))
            && is_punct(toks.get(j + 1), '!')
            && matches!(toks.get(j + 2), Some(TokenTree::Group(_)))
    };
    if after_path {
        return None;
    }
    if call_at(i) {
        return Some(3);
    }
    if is_entype(toks.get(i)) && is_path_sep(toks, i + 1) && call_at(i + 3) {
        return Some(6);
    }
    if is_path_sep(toks, i)
        && !matches!(toks.get(i.wrapping_sub(1)), Some(TokenTree::Ident(_)))
        && is_entype(toks.get(i + 2))
        && is_path_sep(toks, i + 3)
        && call_at(i + 5)
    {
        return Some(8);
    }
    None
}

/// A `entype!` call at `toks[i]` (see `entype_call`), also the whole of a group
/// without delimiters, as `$e:expr` passes it in: how many tokens of `toks`
/// it takes, and the call's own tokens.
fn entype_call_at(toks: &[TokenTree], i: usize) -> Option<(usize, Vec<TokenTree>)> {
    if let Some(n) = entype_call(toks, i) {
        return Some((n, toks[i..i + n].to_vec()));
    }
    if !is_group(toks.get(i), Delimiter::None) {
        return None;
    }
    let inner = unwrap_none(&toks[i..=i]);
    (entype_call(&inner, 0) == Some(inner.len())).then_some((1, inner))
}

/// The number of tokens of the inner attributes (`#![...]`) at the start.
fn inner_attributes(toks: &[TokenTree]) -> usize {
    let mut i = 0;
    while is_punct(toks.get(i), '#')
        && is_punct(toks.get(i + 1), '!')
        && is_group(toks.get(i + 2), Delimiter::Bracket)
    {
        i += 3;
    }
    i
}

/// The index of the last token of the item whose keyword is `toks[i]`: its
/// body in braces, or its `;`. A brace group inside `<..>` is a constant in
/// its signature, as in `Foo<{ N }>`, not the body; one outside is the body,
/// even right after the `,` that ends a `where` clause. With `value`, the
/// item is a `const` or a `static`, whose value may hold braces, and only the
/// `;` ends it.
fn item_end(toks: &[TokenTree], i: usize, value: bool) -> usize {
    let mut depth = 0usize;
    let mut j = i + 1;
    while j < toks.len() {
        match &toks[j] {
            TokenTree::Punct(p) if p.as_char() == ';' && (depth == 0 || value) => return j,
            _ if value => {}
            TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
            // Not the `>` of `->`.
            TokenTree::Punct(p) if p.as_char() == '>' && !is_punct(toks.get(j - 1), '-') => {
                depth = depth.saturating_sub(1);
            }
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace && depth == 0 => return j,
            _ => {}
        }
        j += 1;
    }
    toks.len() - 1
}

/// The index of the last token of the item nested in the function whose keyword
/// is `toks[i]`, if it is one: `fn NAME` (`fn(..)` is a type), `impl`,
/// `mod NAME`, `trait NAME`, `const NAME` or `static NAME`. `#[entype]` passes
/// such an item on as it is, whatever its attributes: it cannot use the
/// function's labels, and a nested `fn` binds labels of its own only with an
/// attribute of its own, which may be `#[entype]` under another name, as after
/// `use entype::entype as labels;`. Its attributes and qualifiers come before
/// the keyword, and are passed on as they are anyway.
fn nested_item(toks: &[TokenTree], i: usize) -> Option<usize> {
    let TokenTree::Ident(keyword) = &toks[i] else {
        return None;
    };
    let named = matches!(toks.get(i + 1), Some(TokenTree::Ident(_)));
    let before = i.checked_sub(1).and_then(|k| toks.get(k));
    match keyword.to_string().as_str() {
        "fn" | "mod" | "trait" if named => Some(item_end(toks, i, false)),
        "impl" => Some(item_end(toks, i, false)),
        // Not `*const T`, `&raw const x`, `'static`, `const { .. }`, nor the
        // qualifier of `const fn`.
        "const" | "static"
            if named
                && !is_punct(before, '*')
                && !is_punct(before, '\'')
                && !is_ident(before, "raw")
                && !["fn", "unsafe", "async", "extern", "move"]
                    .iter()
                    .any(|w| is_ident(toks.get(i + 1), w)) =>
        {
            Some(item_end(toks, i, true))
        }
        _ => None,
    }
}

/// Whether `toks[i]` is the name of a macro called there, `name!(..)`, other
/// than `entype!`: how many tokens the call takes from `toks[i]`, and whether
/// it is `macro_rules!`.
fn macro_call(toks: &[TokenTree], i: usize) -> Option<(usize, bool)> {
    let TokenTree::Ident(name) = toks.get(i)? else {
        return None;
    };
    if !is_punct(toks.get(i + 1), '!') {
        return None;
    }
    if name == "macro_rules" {
        return match (toks.get(i + 2), toks.get(i + 3)) {
            (Some(TokenTree::Ident(_)), Some(TokenTree::Group(_))) => Some((4, true)),
            _ => None,
        };
    }
    matches!(toks.get(i + 2), Some(TokenTree::Group(_))).then_some((3, false))
}

/// Says what to do instead of a `entype!` the attribute cannot rewrite.
const IN_EXPRESSION: &str = "`entype!` cannot be here: it binds a label only in a statement of its \
    block, as the value of a `let`, or as an element of a tuple or array, a field of a struct, or an \
    argument of a call in one; bind it first, `let n = entype!(..);`, and use `n` here";
const IN_ARRAY: &str = "`entype!` cannot share an array with another element: each `entype!` makes \
    a label with a type of its own, and the elements of an array have one type; use a tuple, as \
    `(entype!(v), entype!(w))`, or bind each label first, `let n = entype!(..);`";
const IN_UPDATE: &str = "`entype!` cannot fill a field of a struct update: `..base` keeps the \
    base's type, and nothing has the type of the label this `entype!` makes; write every field, as \
    `Pair { a: entype!(v), b: base.b }`";
const IN_CONDITION: &str = "`entype!` cannot be the value of `if let`, `while let` or a let chain: \
    bind it first, `let n = entype!(..);`, and use `n` in the condition";
const IN_MACRO: &str = "`#[entype]` cannot see what another macro makes of its arguments, so \
    `entype!` does not work in them: bind the label before the call, `let n = entype!(..);`, and \
    pass `n`";
const IN_MACRO_RULES: &str = "`#[entype]` cannot see what a `macro_rules!` body expands to, so \
    `entype!` does not work in it: bind the label in the function, `let n = entype!(..);`, and pass \
    `n` to the macro";
const IN_CONST_FN: &str = "`#[entype]` cannot bind labels in a `const fn`: the code it writes for \
    `entype!` calls functions that are not `const`; remove `const`";
const NO_VALUE: &str = "`entype!` takes a value: a `usize` or an iterator of exact size, as \
    `entype!(v)`, or an integer literal, as `entype!(3)`";
const NO_NAME: &str = "`entype!` names its label with one identifier before `@`, as \
    `entype!(A1 @ v)` or `entype!(A1 @ iter v)`";

/// A statement `let PAT = entype!(ARGS);` or `let PAT: TYPE = entype!(ARGS);`.
struct EntypeLet {
    /// The index of its first token, its first outer attribute or `let`.
    start: usize,
    /// The index of its `;`.
    end: usize,
    /// Its `let` and its `;`, as written, so that the statement `#[entype]`
    /// writes in its place has its span.
    keyword: TokenTree,
    semi: TokenTree,
    /// Its outer attributes, `#[..]`.
    attrs: Vec<TokenTree>,
    pat: Vec<TokenTree>,
    ty: Option<Vec<TokenTree>>,
    /// `NAME` of `entype!(NAME @ ..)`: what `#[entype(..)]` names the label by.
    label_name: Option<Ident>,
    /// The value, without `NAME @` and `iter`.
    args: Vec<TokenTree>,
    /// `entype!(iter EXPR)`: the length of an iterator.
    iter: bool,
    /// Where `entype` is written.
    span: Span,
}

impl EntypeLet {
    /// The name `PAT` binds, if it is `[ref] [mut] name`, also as `$p:pat`
    /// passes it in. `_` binds none.
    fn name(&self) -> Option<Ident> {
        let pat = unwrap_none(&self.pat);
        let mut pat = pat.as_slice();
        if is_ident(pat.first(), "ref") {
            pat = &pat[1..];
        }
        if is_ident(pat.first(), "mut") {
            pat = &pat[1..];
        }
        match pat {
            [TokenTree::Ident(name)] if name != "_" => Some(name.clone()),
            _ => None,
        }
    }

    /// The name of the place a context made at this label borrows, which
    /// rustc's errors about the label's lifetime name (see `Expander::open`):
    /// `NAME` of `entype!(NAME @ ..)`, else the name `PAT` binds, else
    /// `UNNAMED` at `entype`. The name `PAT` binds is the place's as written
    /// when the label shadows the place: when the value does not name it,
    /// and no `#[cfg(..)]` may leave the label out.
    fn place_name(&self) -> PlaceName {
        if let Some(name) = &self.label_name {
            return PlaceName::Hidden(name.clone());
        }
        match self.name() {
            Some(name) if cfgs(&self.attrs).is_empty() && !mentions(&self.args, &name) => {
                PlaceName::Shadowed(name)
            }
            Some(name) => PlaceName::Hidden(name),
            None => PlaceName::Hidden(unnamed_place(self.span)),
        }
    }
}

/// The name of a block's place, which rustc's errors about a label kept past
/// the block name (see `Expander::open`).
enum PlaceName {
    /// The variable that takes the block's first label, as written. The place
    /// is that variable until the label's statement shadows it, and no code
    /// between names it.
    Shadowed(Ident),
    /// A name that a `macro_rules!` gives the place, with that macro's
    /// hygiene, so that no code of the block can name it.
    Hidden(Ident),
}

/// The name of a place where no name of the user's says which label it is
/// for: rustc's errors then speak of "`label`", at the `entype!` call. It is
/// what the docs call what `entype!` makes, and since the place has a hygiene
/// of its own (see `PlaceName::Hidden`), it hides no variable of that name.
const UNNAMED: &str = "label";

/// The name `UNNAMED` at `span`, a `entype` the user wrote.
fn unnamed_place(span: Span) -> Ident {
    Ident::new(UNNAMED, span)
}

/// Whether `toks` name `name`, also in a group, or in a string literal,
/// where `format!("{name}")` reads a variable of that name.
fn mentions(toks: &[TokenTree], name: &Ident) -> bool {
    let name = name.to_string();
    let word = |text: &str| {
        text.match_indices(name.as_str()).any(|(i, _)| {
            let part = |c: Option<char>| c.is_some_and(|c| c == '_' || c.is_alphanumeric());
            !part(text[..i].chars().next_back()) && !part(text[i + name.len()..].chars().next())
        })
    };
    fn walk(toks: &[TokenTree], word: &impl Fn(&str) -> bool) -> bool {
        toks.iter().any(|t| match t {
            TokenTree::Ident(id) => word(&id.to_string()),
            TokenTree::Literal(lit) => word(&lit.to_string()),
            TokenTree::Group(g) => walk(&g.stream().into_iter().collect::<Vec<_>>(), word),
            TokenTree::Punct(_) => false,
        })
    }
    walk(toks, &word)
}

/// Whether rustc's `non_snake_case` lint takes `name` as snake case, tested
/// as rustc tests it: no `__` inside, and no letter that lower case changes.
fn is_snake_case(name: &str) -> bool {
    let name = name.trim_start_matches("r#").trim_matches('_');
    !name.contains("__") && name.chars().all(|c| c.to_lowercase().eq([c]))
}

/// Where a label's binder comes from (see `Expander::open`).
enum Binder {
    /// The block's first label makes it, with a place of this name.
    New(PlaceName),
    /// The local `binder`, which the label before left.
    Local,
}

/// The `let` statement starting at `toks[at]` (`let`) and ending at
/// `toks[end]` (`;`), if it is `let PAT [: TYPE] = entype!(ARGS);`.
fn entype_let(toks: &[TokenTree], start: usize, at: usize, end: usize) -> Option<EntypeLet> {
    // A `let` with no `;` yet, as one still being typed at the end of a
    // block, is not such a statement: `toks[end]` is then the block's last
    // token, which may be the `let` itself.
    if !is_punct(toks.get(end), ';') {
        return None;
    }
    let stmt = &toks[at + 1..end];
    // The `=`: before `entype!`, `entype::entype!` or `::entype::entype!`, also
    // in a group without delimiters, as `$e:expr` passes it in.
    let mut value = Vec::new();
    let eq = (0..stmt.len()).rev().find(|&k| {
        is_punct(stmt.get(k), '=') && {
            value = unwrap_none(&stmt[k + 1..]);
            entype_call(&value, 0) == Some(value.len())
        }
    })?;
    let TokenTree::Group(group) = value.last()? else {
        return None;
    };
    // Not the end of `==`, `<=`, `!=` and the like.
    if eq == 0 || matches!(&stmt[eq - 1], TokenTree::Punct(p) if p.spacing() == Spacing::Joint) {
        return None;
    }
    let head = &stmt[..eq];
    // `PAT: TYPE`: the first `:` that is not part of `::`.
    let colon = (0..head.len()).find(|&k| {
        is_punct(head.get(k), ':') && !is_path_sep(head, k) && !(k > 0 && is_path_sep(head, k - 1))
    });
    let (pat, ty) = match colon {
        Some(k) => (head[..k].to_vec(), Some(head[k + 1..].to_vec())),
        None => (head.to_vec(), None),
    };
    // A `=` in the pattern, or in the type outside `<..>`, means the value is
    // not `entype!` alone, as in `let a = b = entype!(..);`.
    let mut angles = 0i32;
    for (k, tt) in head.iter().enumerate() {
        if let TokenTree::Punct(p) = tt {
            match p.as_char() {
                '<' => angles += 1,
                '>' if !(k > 0 && is_punct(head.get(k - 1), '-')) => angles -= 1,
                '=' if angles <= 0 => return None,
                _ => {}
            }
        }
    }
    if pat.is_empty() || ty.as_ref().is_some_and(Vec::is_empty) {
        return None;
    }
    let entype_at = value.len() - 3;
    let (label_name, args, iter) = entype_args(group);
    Some(EntypeLet {
        start,
        end,
        keyword: toks[at].clone(),
        semi: toks[end].clone(),
        attrs: toks[start..at].to_vec(),
        pat,
        ty,
        label_name,
        args,
        iter,
        span: value[entype_at].span(),
    })
}

/// The arguments of a `entype!` call, its group `group`: the name its label
/// gets, if `NAME @` comes first; the value; and whether the value is
/// `iter EXPR`, the length of an iterator, after which it is `EXPR`. No
/// expression starts with a name and `@`, so `NAME @` is never part of the
/// value. `iter` starts the iterator form when it is followed by a name other
/// than `as`, a literal, `&`, `::` or a block `{ .. }`. After anything else
/// `iter` starts the value itself, as in `iter[0]`, `iter(x)`, `iter.len()`,
/// `iter as usize` or `iter + 1`. With no value, or a name that is not one,
/// an error that says what to write takes the value's place.
fn entype_args(group: &Group) -> (Option<Ident>, Vec<TokenTree>, bool) {
    let mut args: Vec<TokenTree> = group.stream().into_iter().collect();
    let refused = |at: Span, msg: &str| {
        let error = error_call(at, at, msg, Delimiter::Parenthesis);
        (None, error.into_iter().collect(), false)
    };
    let mut name = None;
    // `@` first, or after a path such as `a::b`, which no expression is
    // either: rustc's error would be about `@` alone.
    let path = path_len(&args);
    if is_punct(args.first(), '@') || (path > 1 && is_punct(args.get(path), '@')) {
        return refused(args[0].span(), NO_NAME);
    }
    if is_punct(args.get(1), '@') {
        match &args[0] {
            TokenTree::Ident(id) if is_label_name(id) => name = Some(id.clone()),
            other => return refused(other.span(), NO_NAME),
        }
        let at = args[1].span();
        args.drain(..2);
        if args.is_empty() {
            return refused(at, NO_VALUE);
        }
    }
    if args.is_empty() {
        return refused(group.span(), NO_VALUE);
    }
    let iter = is_ident(args.first(), "iter")
        && match args.get(1) {
            Some(TokenTree::Ident(id)) => id != "as",
            Some(TokenTree::Literal(_)) => true,
            // A `None` group is an expression a `macro_rules!` passed in.
            Some(TokenTree::Group(g)) => {
                matches!(g.delimiter(), Delimiter::Brace | Delimiter::None)
            }
            Some(TokenTree::Punct(p)) => p.as_char() == '&' || is_path_sep(&args, 1),
            None => false,
        };
    if iter {
        args.remove(0);
    }
    (name, args, iter)
}

/// Whether `id` may name a label: an identifier, not a keyword or `_`.
fn is_label_name(id: &Ident) -> bool {
    let s = id.to_string();
    !KEYWORDS.contains(&s.as_str())
        && !["_", "self", "Self", "super", "crate", "true", "false"].contains(&s.as_str())
}

/// A `entype!(..)` call in a statement's value (see `Stmt`).
struct EntypeCall {
    /// The call's tokens, for an error in its place.
    call: Vec<TokenTree>,
    /// `NAME` of `entype!(NAME @ ..)`.
    label_name: Option<Ident>,
    /// The value, without `NAME @` and `iter`.
    args: Vec<TokenTree>,
    /// `entype!(iter EXPR)`.
    iter: bool,
    /// Where `entype` is written.
    span: Span,
}

/// An expression with `entype!` calls in it that `#[entype]` can rewrite: each
/// call becomes a call that binds a label, where it is written, and the rest
/// stays as written (see `Expander::statement`).
enum Expr {
    /// `entype!(..)`.
    Entype(EntypeCall),
    /// `(a, b)`, `[a, b]` or `(a)`: the group, its elements, and whether a
    /// comma ends them.
    List(Group, Vec<Elem>, bool),
    /// `PATH { name: value, name, ..base }`: the path, the group, the
    /// fields (what comes before the value, the field's attributes and
    /// `name:`, or its attributes alone, and the value), the base after `..`,
    /// and whether a comma ends the fields.
    Struct {
        path: Vec<TokenTree>,
        group: Group,
        fields: Vec<(Vec<TokenTree>, Elem)>,
        base: Option<Vec<TokenTree>>,
        comma: bool,
    },
    /// `PATH(args)`, a call of a function, a tuple struct or a variant, or
    /// `PLACE.name(args)`, a method called on a name or a field of one:
    /// what comes before the arguments, the group, the arguments, and
    /// whether a comma ends them.
    Call(Vec<TokenTree>, Group, Vec<Elem>, bool),
    /// `&EXPR` or `&mut EXPR`.
    Ref(Vec<TokenTree>, Box<Expr>),
    /// `[x; n]`: the group, `x`, and `; n`.
    Repeat(Group, Box<Elem>, Vec<TokenTree>),
    /// A `entype!` call where its label can never fit, and why: an error takes
    /// its place (see `refuse`).
    Refused(EntypeCall, &'static str),
    /// An expression and what follows it with no `entype!` this rewrites:
    /// `.field`, `.method(..)`, `?`, `[index]`.
    Then(Box<Expr>, Vec<TokenTree>),
}

/// An element of a list, the value of a field, or an argument: an
/// expression with `entype!` calls this rewrites, or other code, as written.
enum Elem {
    Expr(Expr),
    Code(Vec<TokenTree>),
}

/// The keywords that start no path of an expression.
const KEYWORDS: &[&str] = &[
    "as", "async", "await", "box", "break", "const", "continue", "dyn", "else", "enum", "extern",
    "fn", "for", "gen", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "static", "struct", "trait", "try", "type", "unsafe", "use", "where", "while",
    "yield",
];

/// How many tokens from `toks[0]` on make a path: `a`, `::a::b`,
/// `Vec::<u8>::new`, `self`, or a group without delimiters that holds one,
/// as `$p:path` passes in (see `unwrap_none`). 0 if none does.
fn path_len(toks: &[TokenTree]) -> usize {
    if is_group(toks.first(), Delimiter::None) {
        let inner = unwrap_none(&toks[..1]);
        return usize::from(!inner.is_empty() && path_len(&inner) == inner.len());
    }
    let mut i = if is_path_sep(toks, 0) { 2 } else { 0 };
    match toks.get(i) {
        Some(TokenTree::Ident(id)) if !KEYWORDS.contains(&id.to_string().as_str()) => i += 1,
        _ => return 0,
    }
    while is_path_sep(toks, i) {
        match toks.get(i + 2) {
            Some(TokenTree::Ident(_)) => i += 3,
            Some(TokenTree::Punct(p)) if p.as_char() == '<' => match angles_len(&toks[i + 2..]) {
                Some(n) => i += 2 + n,
                None => return 0,
            },
            _ => return 0,
        }
    }
    i
}

/// How many tokens from `toks[0]`, a `<`, on make `<..>`, up to the `>` that
/// closes it. A `>` after `-` is the arrow of `Fn() -> T`.
fn angles_len(toks: &[TokenTree]) -> Option<usize> {
    let mut depth = 0usize;
    for (k, tt) in toks.iter().enumerate() {
        match tt {
            TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
            TokenTree::Punct(p)
                if p.as_char() == '>' && !(k > 0 && is_punct(toks.get(k - 1), '-')) =>
            {
                depth -= 1;
                if depth == 0 {
                    return Some(k + 1);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether `prev`, the token before a `<` or a `|`, can end an operand, so
/// that the `<` compares or the `|` is an or. After anything else (nothing,
/// an operator, or a keyword that starts an expression) a `<` starts a
/// qualified path, `<T as Trait>::f`, and a `|` a closure's parameters.
fn ends_operand(prev: Option<&TokenTree>) -> bool {
    const STARTS_EXPR: &[&str] = &[
        "as", "async", "break", "dyn", "else", "for", "if", "impl", "in", "let", "match", "move",
        "mut", "ref", "return", "static", "while", "yield",
    ];
    match prev {
        None => false,
        Some(TokenTree::Literal(_) | TokenTree::Group(_)) => true,
        Some(TokenTree::Ident(id)) => !STARTS_EXPR.contains(&id.to_string().as_str()),
        Some(TokenTree::Punct(p)) => p.as_char() == '?',
    }
}

/// Pushes onto `item` the head of the closure whose first `|` is `toks[k]`:
/// its parameters, to the next `|` (none for `||`), and a return type
/// `-> T` with the block that must follow it, so that no comma in them ends
/// the element. Returns the index after them.
fn closure_head(toks: &[TokenTree], mut k: usize, item: &mut Vec<TokenTree>) -> usize {
    let empty = matches!(&toks[k], TokenTree::Punct(p) if p.spacing() == Spacing::Joint)
        && is_punct(toks.get(k + 1), '|');
    item.push(toks[k].clone());
    k += 1;
    if !empty {
        while k < toks.len() && !is_punct(toks.get(k), '|') {
            item.push(toks[k].clone());
            k += 1;
        }
    }
    if let Some(close) = toks.get(k) {
        item.push(close.clone());
        k += 1;
    }
    // `-> T { .. }`: the type runs to the body, a block outside `<..>`.
    if is_punct(toks.get(k), '-') && is_punct(toks.get(k + 1), '>') {
        let mut angles = 0usize;
        while let Some(tt) = toks.get(k) {
            let after_minus = is_punct(item.last(), '-');
            item.push(tt.clone());
            k += 1;
            match tt {
                TokenTree::Group(g) if g.delimiter() == Delimiter::Brace && angles == 0 => break,
                TokenTree::Punct(p) if p.as_char() == '<' => angles += 1,
                TokenTree::Punct(p) if p.as_char() == '>' && angles > 0 && !after_minus => {
                    angles -= 1
                }
                _ => {}
            }
        }
    }
    k
}

/// `toks` split at the commas that end elements of a list, and whether a
/// comma ends the last. A comma inside `<..>` ends none: the generic
/// arguments of a path, `::<..>`, of a type after `as`, or of a qualified
/// path `<T as Trait<..>>::`; nor one in a closure's parameters `|a, b|` or
/// its return type `-> T`.
fn split_list(toks: &[TokenTree]) -> (Vec<Vec<TokenTree>>, bool) {
    let mut items = Vec::new();
    let mut item: Vec<TokenTree> = Vec::new();
    let mut angles = 0usize;
    // After `as`, the tokens are a type, in which every `<` opens arguments,
    // until a token at the top that no type has: an operator, a comma.
    let mut in_type = false;
    let mut k = 0;
    while k < toks.len() {
        let tt = &toks[k];
        if angles == 0 && is_punct(Some(tt), '|') && !ends_operand(item.last()) {
            k = closure_head(toks, k, &mut item);
            in_type = false;
            continue;
        }
        if let TokenTree::Punct(p) = tt {
            let c = p.as_char();
            let arrow = (c == '-' && is_punct(toks.get(k + 1), '>'))
                || (c == '>' && k > 0 && is_punct(toks.get(k - 1), '-'));
            if in_type && angles == 0 && !arrow && !matches!(c, '<' | '*' | '&' | '\'' | ':') {
                in_type = false;
            }
            match c {
                '<' if angles > 0 || in_type || !ends_operand(item.last()) => angles += 1,
                '>' if angles > 0 && !(k > 0 && is_punct(toks.get(k - 1), '-')) => angles -= 1,
                ',' if angles == 0 => {
                    items.push(std::mem::take(&mut item));
                    in_type = false;
                    k += 1;
                    continue;
                }
                _ => {}
            }
        } else if angles == 0 && is_ident(Some(tt), "as") {
            in_type = true;
        }
        item.push(tt.clone());
        k += 1;
    }
    let comma = item.is_empty() && !items.is_empty();
    if !item.is_empty() {
        items.push(item);
    }
    (items, comma)
}

/// The elements of `toks`, a list's or arguments', and whether a comma ends
/// them.
fn parse_elems(toks: &[TokenTree]) -> (Vec<Elem>, bool) {
    let (items, comma) = split_list(toks);
    (items.iter().map(|item| parse_elem(item)).collect(), comma)
}

/// `toks`, an element, a field's value or an argument.
fn parse_elem(toks: &[TokenTree]) -> Elem {
    match parse_expr(toks) {
        Some(expr) => Elem::Expr(expr),
        None => Elem::Code(toks.to_vec()),
    }
}

/// `toks`, the whole of an expression, if it has `entype!` calls this rewrites
/// (see `Expr`) and nothing else stops it.
fn parse_expr(toks: &[TokenTree]) -> Option<Expr> {
    let expr = parse_postfix(toks)?;
    (count_entype(&expr) + count_refused(&expr) > 0).then_some(expr)
}

/// `toks` as an `Expr`, with or without `entype!` calls in it.
fn parse_postfix(toks: &[TokenTree]) -> Option<Expr> {
    // `&EXPR`, `&mut EXPR`.
    if is_punct(toks.first(), '&') {
        let n = if is_ident(toks.get(1), "mut") { 2 } else { 1 };
        let inner = parse_expr(&toks[n..])?;
        return Some(Expr::Ref(toks[..n].to_vec(), Box::new(inner)));
    }
    let (expr, n) = if let Some(n) = entype_call(toks, 0) {
        let TokenTree::Group(group) = &toks[n - 1] else {
            return None;
        };
        let (label_name, args, iter) = entype_args(group);
        let span = toks[n - 3].span();
        let call = toks[..n].to_vec();
        (
            Expr::Entype(EntypeCall {
                call,
                label_name,
                args,
                iter,
                span,
            }),
            n,
        )
    } else if let Some(TokenTree::Group(g)) = toks.first()
        && path_len(toks) == 0
    {
        let inner: Vec<TokenTree> = g.stream().into_iter().collect();
        match g.delimiter() {
            // `$e:expr` and the like: one operand, so it goes out in
            // parentheses (see `invisible`).
            Delimiter::None => {
                let mut parens = Group::new(Delimiter::Parenthesis, g.stream());
                parens.set_span(g.span());
                (Expr::List(parens, vec![parse_elem(&inner)], false), 1)
            }
            Delimiter::Parenthesis => {
                let (elems, comma) = parse_elems(&inner);
                (Expr::List(g.clone(), elems, comma), 1)
            }
            Delimiter::Bracket => match inner.iter().position(|t| is_punct(Some(t), ';')) {
                // `[x; n]`: `x` runs once, and `n` is a constant.
                Some(semi) => {
                    let elem = parse_elem(&inner[..semi]);
                    (
                        Expr::Repeat(g.clone(), Box::new(elem), inner[semi..].to_vec()),
                        1,
                    )
                }
                None => {
                    let (mut elems, comma) = parse_elems(&inner);
                    // A label has a type of its own, which no other element
                    // has: an array of it and anything else never compiles.
                    if elems.len() > 1 {
                        for elem in &mut elems {
                            refuse(elem, IN_ARRAY);
                        }
                    }
                    (Expr::List(g.clone(), elems, comma), 1)
                }
            },
            _ => return None,
        }
    } else {
        let p = path_len(toks);
        if p == 0 {
            return None;
        }
        match toks.get(p) {
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => {
                (parse_struct(&toks[..p], g)?, p + 1)
            }
            Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let (args, comma) = parse_elems(&inner);
                (
                    Expr::Call(toks[..p].to_vec(), g.clone(), args, comma),
                    p + 1,
                )
            }
            _ => {
                // `PLACE.name(args)`: field accesses, then a method's name
                // and its arguments.
                let mut k = p;
                loop {
                    if !is_punct(toks.get(k), '.') {
                        return None;
                    }
                    match toks.get(k + 1) {
                        Some(TokenTree::Literal(_)) => k += 2,
                        Some(TokenTree::Ident(_)) => {
                            let mut m = k + 2;
                            if is_path_sep(toks, m) && is_punct(toks.get(m + 2), '<') {
                                m += 2 + angles_len(&toks[m + 2..])?;
                            }
                            match toks.get(m) {
                                Some(TokenTree::Group(g))
                                    if g.delimiter() == Delimiter::Parenthesis =>
                                {
                                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                                    let (args, comma) = parse_elems(&inner);
                                    break (
                                        Expr::Call(toks[..m].to_vec(), g.clone(), args, comma),
                                        m + 1,
                                    );
                                }
                                _ => k += 2,
                            }
                        }
                        _ => return None,
                    }
                }
            }
        }
    };
    let rest = &toks[n..];
    if rest.is_empty() {
        return Some(expr);
    }
    // What follows: field accesses, method calls, `?` and indexing, which run
    // after the expression; a `entype!` in them is not rewritten.
    let mut k = 0;
    while k < rest.len() {
        match &rest[k] {
            TokenTree::Punct(p) if p.as_char() == '?' => k += 1,
            TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => k += 1,
            TokenTree::Punct(p) if p.as_char() == '.' => {
                match rest.get(k + 1) {
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_)) => k += 2,
                    _ => return None,
                }
                if is_path_sep(rest, k) && is_punct(rest.get(k + 2), '<') {
                    k += 2 + angles_len(&rest[k + 2..])?;
                }
                if is_group(rest.get(k), Delimiter::Parenthesis) {
                    k += 1;
                }
            }
            _ => return None,
        }
    }
    Some(Expr::Then(Box::new(expr), rest.to_vec()))
}

/// `PATH { .. }`, the path `path` and the group `g`, as a struct literal.
fn parse_struct(path: &[TokenTree], g: &Group) -> Option<Expr> {
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let (items, comma) = split_list(&inner);
    let mut fields = Vec::new();
    let mut base = None;
    for (k, item) in items.iter().enumerate() {
        if base.is_some() {
            return None;
        }
        // Outer attributes, as `#[cfg(..)]`, stay in front of the field.
        let mut a = 0;
        while is_punct(item.get(a), '#') && is_group(item.get(a + 1), Delimiter::Bracket) {
            a += 2;
        }
        let (attrs, item) = item.split_at(a);
        if is_punct(item.first(), '.') && is_punct(item.get(1), '.') {
            if a > 0 {
                return None;
            }
            // `..base`, the last: it runs after the fields.
            if k + 1 != items.len() || comma {
                return None;
            }
            base = Some(item[2..].to_vec());
            continue;
        }
        let colon = (0..item.len()).find(|&j| {
            is_punct(item.get(j), ':')
                && !is_path_sep(item, j)
                && !(j > 0 && is_path_sep(item, j - 1))
        });
        match colon {
            Some(j) => fields.push(([attrs, &item[..=j]].concat(), parse_elem(&item[j + 1..]))),
            // `name`, a field with the value of the name.
            None if item.len() == 1 => fields.push((attrs.to_vec(), Elem::Code(item.to_vec()))),
            None => return None,
        }
    }
    // `..base` keeps the base's type, which no field with a new label fits.
    if base.is_some() {
        for (_, value) in &mut fields {
            refuse(value, IN_UPDATE);
        }
    }
    Some(Expr::Struct {
        path: path.to_vec(),
        group: g.clone(),
        fields,
        base,
        comma,
    })
}

/// The name of a struct literal's field, from what comes before its value
/// (see `Expr::Struct`): its first token after its attributes.
fn field_name(prefix: &[TokenTree]) -> Option<String> {
    let mut a = 0;
    while is_punct(prefix.get(a), '#') && is_group(prefix.get(a + 1), Delimiter::Bracket) {
        a += 2;
    }
    prefix.get(a).map(ToString::to_string)
}

/// Puts an error in place of `elem`'s `entype!` call, if `elem` is one, also in
/// parentheses or after `&`: its label can never fit there, and `msg` says
/// why and what to write.
fn refuse(elem: &mut Elem, msg: &'static str) {
    if let Elem::Expr(expr) = elem {
        let empty = Group::new(Delimiter::Parenthesis, TokenStream::new());
        let taken = std::mem::replace(expr, Expr::List(empty, Vec::new(), false));
        *expr = refuse_expr(taken, msg);
    }
}

/// `expr`, with an error in place of its `entype!` call if it is one (see
/// `refuse`).
fn refuse_expr(expr: Expr, msg: &'static str) -> Expr {
    match expr {
        Expr::Entype(call) => Expr::Refused(call, msg),
        Expr::List(g, mut items, false)
            if items.len() == 1 && g.delimiter() == Delimiter::Parenthesis =>
        {
            refuse(&mut items[0], msg);
            Expr::List(g, items, false)
        }
        Expr::Ref(prefix, inner) => Expr::Ref(prefix, Box::new(refuse_expr(*inner, msg))),
        other => other,
    }
}

/// Calls `f` with `expr` and each expression in it, in the order written.
fn visit<'a>(expr: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    f(expr);
    let elem = |e: &'a Elem, f: &mut _| {
        if let Elem::Expr(e) = e {
            visit(e, f);
        }
    };
    match expr {
        Expr::List(_, items, _) | Expr::Call(_, _, items, _) => {
            for item in items {
                elem(item, f);
            }
        }
        Expr::Struct { fields, .. } => {
            for (_, value) in fields {
                elem(value, f);
            }
        }
        Expr::Repeat(_, item, _) => elem(item, f),
        Expr::Ref(_, inner) | Expr::Then(inner, _) => visit(inner, f),
        Expr::Entype(_) | Expr::Refused(..) => {}
    }
}

/// How many `entype!` calls `expr` has that this rewrites.
fn count_entype(expr: &Expr) -> usize {
    let mut n = 0;
    visit(expr, &mut |e| {
        n += usize::from(matches!(e, Expr::Entype(_)))
    });
    n
}

/// How many `entype!` calls `expr` has that an error takes the place of.
fn count_refused(expr: &Expr) -> usize {
    let mut n = 0;
    visit(expr, &mut |e| {
        n += usize::from(matches!(e, Expr::Refused(..)))
    });
    n
}

/// A statement at a block's top level with `entype!` calls in its value that
/// are not the whole value of a `let` (see `EntypeLet`): `#[entype]` binds each
/// call's label where the call is (see `Expander::statement`). The value is
/// a `let`'s, the right side of `PLACE = ..` or `PLACE op= ..` with `PLACE`
/// a path, or the whole statement, `..;` or the block's last expression.
struct Stmt {
    /// The index of its first token, its first outer attribute or the rest.
    start: usize,
    /// The index of its last token: its `;`, or the block's last.
    end: usize,
    /// Its outer attributes, `#[..]`.
    attrs: Vec<TokenTree>,
    /// What comes before the value, as written: `let PAT [: TYPE] =`,
    /// `PLACE =`, `PLACE op=`, or nothing.
    head: Vec<TokenTree>,
    value: Expr,
    /// What comes after the value, as written: a `let`'s `else { .. }`, and
    /// the `;` if there is one.
    tail: Vec<TokenTree>,
    /// Where the first `entype` is written.
    span: Span,
}

/// Where `expr`'s first `entype` is written: of a call this rewrites, else of
/// one an error takes the place of.
fn first_span(expr: &Expr) -> Option<Span> {
    let (mut bound, mut refused) = (None, None);
    visit(expr, &mut |e| match e {
        Expr::Entype(call) => bound = bound.or(Some(call.span)),
        Expr::Refused(call, _) => refused = refused.or(Some(call.span)),
        _ => {}
    });
    bound.or(refused)
}

/// `NAME` of `expr`'s first call that this rewrites, if it is
/// `entype!(NAME @ ..)`: the call that binds the first of `expr`'s labels.
fn first_label_name(expr: &Expr) -> Option<Ident> {
    let mut first: Option<&EntypeCall> = None;
    visit(expr, &mut |e| {
        if let Expr::Entype(call) = e {
            first = first.or(Some(call));
        }
    });
    first?.label_name.clone()
}

/// The statement `toks[start..=end]`, whose outer attributes end at
/// `toks[at]`, if its value has `entype!` calls this rewrites. `end` is its
/// `;`, or for the block's last expression, its last token.
fn stmt_at(toks: &[TokenTree], start: usize, at: usize, end: usize) -> Option<Stmt> {
    let semi = is_punct(toks.get(end), ';');
    let body = &toks[at..end + usize::from(!semi)];
    let (head, value, tail_at) = if is_ident(body.first(), "let") {
        // The `=` after the pattern and its type, outside `<..>`; not part of
        // `==`, `<=` and the like.
        let mut angles = 0i32;
        let eq = (1..body.len()).find(|&k| match &body[k] {
            TokenTree::Punct(p) => match p.as_char() {
                '<' => {
                    angles += 1;
                    false
                }
                '>' if !is_punct(body.get(k - 1), '-') => {
                    angles -= 1;
                    false
                }
                '=' => {
                    angles <= 0
                        && p.spacing() == Spacing::Alone
                        && !matches!(&body[k - 1], TokenTree::Punct(q) if q.spacing() == Spacing::Joint)
                }
                _ => false,
            },
            _ => false,
        })?;
        // `let .. = VALUE else { .. }`.
        let tail_at = match body.len().checked_sub(2) {
            Some(k)
                if k > eq + 1
                    && is_ident(body.get(k), "else")
                    && is_group(body.get(k + 1), Delimiter::Brace) =>
            {
                k
            }
            _ => body.len(),
        };
        (&body[..=eq], &body[eq + 1..tail_at], tail_at)
    } else {
        // `PLACE = VALUE` or `PLACE op= VALUE`, the place a path.
        let p = path_len(body);
        // `=`, or `+=` and the other compound assignments; not `==`, `<=`.
        let joint = |k: usize, ch: char| matches!(body.get(k), Some(TokenTree::Punct(q)) if q.as_char() == ch && q.spacing() == Spacing::Joint);
        let eq_at = |k: usize| matches!(body.get(k), Some(TokenTree::Punct(q)) if q.as_char() == '=' && q.spacing() == Spacing::Alone);
        let op = if p == 0 {
            None
        } else if eq_at(p) {
            Some(0)
        } else if "+-*/%^&|".chars().any(|ch| joint(p, ch)) && eq_at(p + 1) {
            Some(1)
        } else if ((joint(p, '<') && joint(p + 1, '<')) || (joint(p, '>') && joint(p + 1, '>')))
            && eq_at(p + 2)
        {
            Some(2)
        } else {
            None
        };
        match op {
            Some(n) => (&body[..=p + n], &body[p + n + 1..], body.len()),
            None => (&body[..0], body, body.len()),
        }
    };
    let value = parse_expr(value)?;
    let span = first_span(&value)?;
    let mut tail = body[tail_at..].to_vec();
    if semi {
        tail.push(toks[end].clone());
    }
    Some(Stmt {
        start,
        end,
        attrs: toks[start..at].to_vec(),
        head: head.to_vec(),
        value,
        tail,
        span,
    })
}

/// A statement of a block that binds labels: `let PAT = entype!(..);`, or one
/// with `entype!` calls in its value.
enum Site {
    Let(EntypeLet),
    Stmt(Stmt),
}

impl Site {
    /// How many labels the site binds: the slots of its block it takes.
    fn slots(&self) -> usize {
        match self {
            Site::Let(_) => 1,
            Site::Stmt(s) => count_entype(&s.value),
        }
    }

    /// Whether it binds a label: not if an error takes the place of each of
    /// its `entype!` calls.
    fn binds(&self) -> bool {
        match self {
            Site::Let(_) => true,
            Site::Stmt(s) => count_entype(&s.value) > 0,
        }
    }

    fn start(&self) -> usize {
        match self {
            Site::Let(l) => l.start,
            Site::Stmt(s) => s.start,
        }
    }

    fn end(&self) -> usize {
        match self {
            Site::Let(l) => l.end,
            Site::Stmt(s) => s.end,
        }
    }

    /// The name of the place a context made at this site borrows (see
    /// `EntypeLet::place_name`). For a statement, it is `NAME` of its first
    /// call if that is `entype!(NAME @ ..)`, else the name `named_place`
    /// gives, else `UNNAMED` at the first call's `entype`.
    fn place_name(&self) -> PlaceName {
        match self {
            Site::Let(l) => l.place_name(),
            Site::Stmt(s) => match (first_label_name(&s.value), named_place(s)) {
                (Some(name), _) => PlaceName::Hidden(name),
                (None, Some(name)) if shadows_place(s, &name) => PlaceName::Shadowed(name),
                (None, Some(name)) => PlaceName::Hidden(name),
                (None, None) => PlaceName::Hidden(unnamed_place(s.span)),
            },
        }
    }
}

/// What `Expander::statement` keeps while it rewrites a statement's `entype!`
/// calls.
struct Lowering {
    /// How many contexts the block is in.
    depth: usize,
    /// The slot of the block the statement's first label takes.
    slot: usize,
    /// How many of the statement's `entype!` calls are rewritten so far.
    seen: usize,
}

/// The name of the outer attribute `#[..]` whose group is `attr`: the first
/// word of its path, as `cfg`, `allow` or `doc`.
fn attr_name(attr: &TokenTree) -> Option<String> {
    match attr {
        TokenTree::Group(g) => match attr_tokens(g).first() {
            Some(TokenTree::Ident(id)) => Some(id.to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// The tokens of `g`, the group of an outer attribute `#[..]`, also as
/// `#[$m]` passes in a `$m:meta`, in a group without delimiters.
fn attr_tokens(g: &Group) -> Vec<TokenTree> {
    unwrap_none(&g.stream().into_iter().collect::<Vec<_>>())
}

/// The `#[cfg(..)]` among `attrs`, outer attributes.
fn cfgs(attrs: &[TokenTree]) -> Vec<TokenTree> {
    attrs
        .chunks(2)
        .filter(|a| a.len() == 2 && attr_name(&a[1]).as_deref() == Some("cfg"))
        .flatten()
        .cloned()
        .collect()
}

/// The pattern of `head`, `let PAT [: TYPE] =`.
fn pattern_of(head: &[TokenTree]) -> &[TokenTree] {
    let pat = &head[1..head.len() - 1];
    let colon = (0..pat.len()).find(|&k| {
        is_punct(pat.get(k), ':') && !is_path_sep(pat, k) && !(k > 0 && is_path_sep(pat, k - 1))
    });
    &pat[..colon.unwrap_or(pat.len())]
}

/// The name in the pattern `pat` that takes `expr`'s first label, if `pat`
/// has `expr`'s shape down to it: `pat` is one name, `[ref] [mut] n`, which
/// takes all of `expr`; or a tuple, an array or a struct pattern that matches
/// a tuple, an array or a struct literal, element by element or field by
/// field, down to a name.
fn match_name(pat: &[TokenTree], expr: &Expr) -> Option<Ident> {
    let mut one = pat;
    if is_ident(one.first(), "ref") {
        one = &one[1..];
    }
    if is_ident(one.first(), "mut") {
        one = &one[1..];
    }
    if let [TokenTree::Ident(name)] = one
        && name != "_"
    {
        return Some(name.clone());
    }
    // The element or field that has the first label.
    let has_entype = |e: &Elem| matches!(e, Elem::Expr(e) if count_entype(e) > 0);
    fn expr_of(e: &Elem) -> Option<&Expr> {
        match e {
            Elem::Expr(e) => Some(e),
            Elem::Code(_) => None,
        }
    }
    match (pat, expr) {
        // `(PAT)` and `(EXPR)`.
        ([TokenTree::Group(pg)], _) if pg.delimiter() == Delimiter::Parenthesis => {
            let inner: Vec<TokenTree> = pg.stream().into_iter().collect();
            let (pats, pcomma) = split_list(&inner);
            match expr {
                Expr::List(g, items, comma)
                    if g.delimiter() == Delimiter::Parenthesis && (items.len() != 1 || *comma) =>
                {
                    let k = items.iter().position(has_entype)?;
                    (pats.len() == items.len() && !pats.iter().any(|p| is_rest(p)))
                        .then(|| match_name(&pats[k], expr_of(&items[k])?))
                        .flatten()
                }
                Expr::List(g, items, false)
                    if g.delimiter() == Delimiter::Parenthesis && items.len() == 1 =>
                {
                    match_name(pat, expr_of(&items[0])?)
                }
                _ if pats.len() == 1 && !pcomma => match_name(&pats[0], expr),
                _ => None,
            }
        }
        ([TokenTree::Group(pg)], Expr::List(g, items, _))
            if pg.delimiter() == Delimiter::Bracket && g.delimiter() == Delimiter::Bracket =>
        {
            let inner: Vec<TokenTree> = pg.stream().into_iter().collect();
            let (pats, _) = split_list(&inner);
            let k = items.iter().position(has_entype)?;
            (pats.len() == items.len() && !pats.iter().any(|p| is_rest(p)))
                .then(|| match_name(&pats[k], expr_of(&items[k])?))
                .flatten()
        }
        ([.., TokenTree::Group(pg)], Expr::Struct { fields, .. })
            if pg.delimiter() == Delimiter::Brace =>
        {
            let (field, value) = fields.iter().find(|(_, v)| has_entype(v))?;
            let field = field_name(field)?;
            let inner: Vec<TokenTree> = pg.stream().into_iter().collect();
            let (pats, _) = split_list(&inner);
            pats.iter().find_map(|p| {
                let colon = (0..p.len()).find(|&j| {
                    is_punct(p.get(j), ':')
                        && !is_path_sep(p, j)
                        && !(j > 0 && is_path_sep(p, j - 1))
                });
                match colon {
                    // `field: PAT`.
                    Some(j) if p.first()?.to_string() == field => {
                        match_name(&p[j + 1..], expr_of(value)?)
                    }
                    Some(_) => None,
                    // `field`, `ref field`, `mut field`: the field's own name.
                    None => match p.last() {
                        Some(TokenTree::Ident(n)) if *n == field => Some(n.clone()),
                        _ => None,
                    },
                }
            })
        }
        _ => None,
    }
}

/// Whether `pat` is `..` or `name @ ..`, which takes any number of elements.
fn is_rest(pat: &[TokenTree]) -> bool {
    pat.windows(2)
        .any(|w| is_punct(w.first(), '.') && is_punct(w.get(1), '.'))
}

/// The user's name for the block's place when the statement `s` makes it
/// (see `Site::place_name`): the variable its first label goes to, if `s` is
/// a `let` whose pattern has its value's shape down to that label
/// (`match_name`).
fn named_place(s: &Stmt) -> Option<Ident> {
    if !is_ident(s.head.first(), "let") {
        return None;
    }
    match_name(pattern_of(&s.head), &s.value)
}

/// Whether the place `named_place` names `name` can be that variable as
/// written (`PlaceName::Shadowed`): if `s` is `let PAT = VALUE;` (no
/// `else`, whose block would see the place), and `VALUE`, which runs after
/// the place is made, does not name it (`mentions`). Not when `s` or a field
/// in it has attributes, which may be `#[cfg(..)]`: that may leave the label
/// out but not the place, which would then hide the variable.
fn shadows_place(s: &Stmt, name: &Ident) -> bool {
    s.tail.len() == 1
        && cfgs(&s.attrs).is_empty()
        && !has_field_attrs(&s.value)
        && !reads_name(&s.value, name)
}

/// Whether a struct literal in `expr` has a field with attributes.
fn has_field_attrs(expr: &Expr) -> bool {
    let mut found = false;
    visit(expr, &mut |e| {
        if let Expr::Struct { fields, .. } = e {
            found |= fields.iter().any(|(name, _)| is_punct(name.first(), '#'));
        }
    });
    found
}

/// Whether the code of `expr` names `name` (see `mentions`) where it could
/// read a variable of that name: anywhere but the path of a struct literal
/// and the names of its fields (a shorthand field, `P { name }`, reads it).
fn reads_name(expr: &Expr, name: &Ident) -> bool {
    let code = |e: &Elem| matches!(e, Elem::Code(toks) if mentions(toks, name));
    let mut found = false;
    visit(expr, &mut |e| {
        found |= match e {
            Expr::Entype(call) => mentions(&call.args, name),
            Expr::List(_, items, _) => items.iter().any(code),
            Expr::Call(head, _, args, _) => mentions(head, name) || args.iter().any(code),
            Expr::Struct { fields, base, .. } => {
                fields.iter().any(|(_, value)| code(value))
                    || base.as_ref().is_some_and(|base| mentions(base, name))
            }
            Expr::Repeat(_, item, rest) => code(item) || mentions(rest, name),
            Expr::Then(_, rest) => mentions(rest, name),
            Expr::Ref(..) | Expr::Refused(..) => false,
        }
    });
    found
}

/// Whether the `entype!` at `toks[i]` is in the value of a `let` in a
/// condition: `if let`, `while let`, or a let chain.
fn in_condition(toks: &[TokenTree], i: usize) -> bool {
    for j in (0..i).rev() {
        match &toks[j] {
            TokenTree::Punct(p) if p.as_char() == ';' => return false,
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => return false,
            TokenTree::Ident(id) if id == "let" => {
                return match j.checked_sub(1).map(|k| &toks[k]) {
                    Some(TokenTree::Ident(k)) => matches!(k.to_string().as_str(), "if" | "while"),
                    Some(TokenTree::Punct(p)) => matches!(p.as_char(), '&' | '|'),
                    _ => false,
                };
            }
            _ => {}
        }
    }
    false
}

/// The keys `#[entype]` writes, all in one place: the function's key, made once
/// from the attribute's place, and the keys of the contexts in its body. The
/// rest of the expansion only passes on how many contexts a block is in, its
/// `depth`, which nothing but the key depends on.
struct Keys {
    /// `levels[d]`: the key of a context in `d` others, `After` `d` times
    /// around the function's key, `levels[0]`. Each is on the compiler's
    /// side (see `on_compiler_side`).
    levels: Vec<TokenStream>,
    /// The path of the `entype` crate, `::entype` unless
    /// `#[entype(entype = PATH)]` gives another, which every path the expansion
    /// writes starts with.
    krate: TokenStream,
}

impl Keys {
    /// The keys of the function with the key `key`, written with the path
    /// `krate` of the `entype` crate.
    fn new(key: TokenStream, krate: TokenStream) -> Self {
        Keys {
            levels: vec![on_compiler_side(key)],
            krate: on_compiler_side(krate),
        }
    }

    /// The key of a context in `depth` others.
    fn at(&mut self, depth: usize) -> TokenStream {
        while self.levels.len() <= depth {
            let outer = &self.levels[self.levels.len() - 1];
            let krate = &self.krate;
            let deeper = quote!(#krate::scope::__private::After<#outer>);
            self.levels.push(on_compiler_side(deeper));
        }
        self.levels[depth].clone()
    }

    /// The call that makes the binder of a context in `depth` others, whose
    /// lifetime borrows `place`.
    fn binder_call(&mut self, depth: usize, place: &Ident) -> TokenStream {
        let key = self.at(depth);
        let krate = &self.krate;
        quote!(#krate::scope::__private::binder::<#key>(#place))
    }
}

/// Rewrites the body of a function with `#[entype]`.
struct Expander {
    keys: Keys,
    /// Errors about `entype!` calls in other macros' arguments: they go at the
    /// start of the function's body (see `refuse_calls`).
    late: Vec<TokenStream>,
    /// Each label that `entype!(NAME @ ..)` names, with where it is: what the
    /// attribute's arguments may name it by (see `NamedLabel`).
    labels: Vec<NamedLabel>,
    /// The blocks being expanded that make contexts, from the body in, each
    /// as a number of its own; and the number the next such block gets.
    blocks: Vec<usize>,
    next_block: usize,
    /// Whether a block of the body binds a label.
    binds: bool,
}

/// A label that `entype!(NAME @ ..)` names: the name, how many contexts its
/// block is in and its slot in the block, which together give the label's
/// type (see `label_type`), and the blocks that make those contexts and its
/// own, from the function's body in (see `Expander::blocks`). Two labels can
/// meet only when the blocks of one start with those of the other: a label
/// never leaves its block.
struct NamedLabel {
    name: Ident,
    depth: usize,
    slot: usize,
    blocks: Vec<usize>,
}

impl Expander {
    /// A brace group in `d = depth` contexts: a block, or something else in
    /// braces, which has no `let` statements. A block with `let .. =
    /// entype!(..);` statements at its top level is a context, with the key
    /// `keys.at(depth)`, and what is inside it is in `depth + 1` contexts.
    /// `None` if nothing changes. A function's body is such a block too.
    fn block(&mut self, stream: TokenStream, depth: usize) -> Option<TokenStream> {
        let mut toks: Vec<TokenTree> = stream.into_iter().collect();
        let start = inner_attributes(&toks);
        open_statements(&mut toks, start);
        let sites = find_sites(&toks, start);
        // The first site that binds a label makes the context.
        let first = sites.iter().position(Site::binds);
        self.binds |= first.is_some();
        let inner = depth + usize::from(first.is_some());
        let mut out = TokenStream::new();
        let mut changed = !sites.is_empty();
        let mut i = start;
        // The slot of the block's binder the next label takes.
        let mut slot = 0;
        if first.is_some() {
            self.blocks.push(self.next_block);
            self.next_block += 1;
        }
        for (n, site) in sites.iter().enumerate() {
            changed |= self.tokens(&toks[i..site.start()], inner, &mut out);
            let from = if Some(n) == first {
                Binder::New(site.place_name())
            } else {
                Binder::Local
            };
            match site {
                Site::Let(l) => self.label(l, from, depth, slot, &mut out),
                Site::Stmt(s) => self.statement(s, from, depth, slot, &mut out),
            }
            slot += site.slots();
            i = site.end() + 1;
        }
        changed |= self.tokens(&toks[i..], inner, &mut out);
        if first.is_some() {
            self.blocks.pop();
        }
        if !changed {
            return None;
        }
        let attrs = &toks[..start];
        Some(quote!(#(#attrs)* #out))
    }

    /// Tokens in `depth` contexts, outside `let .. = entype!(..);` statements
    /// of their own level. Whether anything changed.
    fn tokens(&mut self, toks: &[TokenTree], depth: usize, out: &mut TokenStream) -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < toks.len() {
            if let Some((n, call)) = entype_call_at(toks, i) {
                let msg = if in_condition(toks, i) {
                    IN_CONDITION
                } else {
                    IN_EXPRESSION
                };
                out.extend([error_at(&call, msg)]);
                changed = true;
                i += n;
            } else if let Some(end) = nested_item(toks, i) {
                out.extend(toks[i..=end].iter().cloned());
                i = end + 1;
            } else if let Some((n, rules)) = macro_call(toks, i) {
                // Only the arguments, the last token: the name is no call of
                // `entype!`, even when it is `other::entype!`.
                out.extend(toks[i..i + n - 1].iter().cloned());
                let args = &toks[i + n - 1];
                changed |= if rules {
                    refuse_in_rules(args, out)
                } else {
                    // An error for each call goes at the start of the body,
                    // and the same error in the call's place: when the macro
                    // expands its arguments as code, rustc reports the two,
                    // one message at one place, once; when it does not, as
                    // `stringify!`, the first is still there.
                    refuse_calls(std::slice::from_ref(args), IN_MACRO, out, &mut self.late)
                };
                i += n;
            } else {
                match &toks[i] {
                    // What a `macro_rules!` passed in, as `$e:expr`.
                    TokenTree::Group(g) if g.delimiter() == Delimiter::None => {
                        let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                        let mut code = TokenStream::new();
                        let new = may_name_entype(g) && self.tokens(&inner, depth, &mut code);
                        changed |= new;
                        let stream = if new { code } else { g.stream() };
                        out.extend([invisible(toks, i, g, stream)]);
                    }
                    TokenTree::Group(g) if !may_name_entype(g) => out.extend([toks[i].clone()]),
                    TokenTree::Group(g) => {
                        let new = if g.delimiter() == Delimiter::Brace {
                            self.block(g.stream(), depth)
                        } else {
                            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                            let mut code = TokenStream::new();
                            self.tokens(&inner, depth, &mut code).then_some(code)
                        };
                        match new {
                            Some(stream) => {
                                out.extend([regroup(g, stream)]);
                                changed = true;
                            }
                            None => out.extend([toks[i].clone()]),
                        }
                    }
                    other => out.extend([other.clone()]),
                }
                i += 1;
            }
        }
        changed
    }

    /// The binder a label of a context in `depth` others takes its label or
    /// its slot from, from `from`, and for `Binder::New`, the statements
    /// that make the context, at the block's first label: its place and the
    /// binder.
    ///
    /// ```text
    /// let n = Place; let n = &n;                      // `Shadowed`, at `n`
    ///
    /// macro_rules! entype_place {                       // `Hidden`, all at `A1`
    ///     ($place:ident $($value:tt)*) => {
    ///         #[allow(unused_mut, non_snake_case)]    // the latter for `A1`
    ///         let mut A1 = $($value)*;                // the place
    ///         let $place = &A1;
    ///     };
    /// }
    /// entype_place!(place Place);
    ///
    /// let binder = unsafe { binder::<KEY>(n) };       // or `(place)`
    /// ```
    ///
    /// The `unsafe` call is the one `entype::scope::__private` documents: one
    /// binder per place, and one place per block. The binder is not `Clone`:
    /// each label or slot of the block takes the binder the one before left,
    /// so each has a slot of its own, and no two numbers have one label.
    ///
    /// The place is named after the block's first label (see `PlaceName`),
    /// with the span of the user's token the name comes from, or of the
    /// `entype` of the call for `UNNAMED`, so that a label kept past its block
    /// makes rustc report "`n` does not live long enough" at that token, and
    /// "`n` dropped here" at the block's end. rustc gives a local's name in a
    /// borrow error only when the local's span is the user's code, or comes
    /// from a `macro_rules!` of the user's crate: a local with the span of a
    /// proc macro is "a temporary value", with a `let` suggested.
    ///
    /// A place with the user's own span is a variable the code after it can
    /// name. A `Shadowed` place is the variable that takes the label, which
    /// the label's statement shadows, and no code between names it. Any other
    /// name, `A1` or `label`, comes from the body of a `macro_rules!` that the
    /// attribute writes into the block, and has that macro's hygiene, which
    /// no code outside the macro sees. The macro, its name and its call have
    /// the span of the name too, so rustc's error has no note about the
    /// macro: rustc adds one only for a macro defined away from the error and
    /// called away from it (rustc before 1.100 adds "this error originates in
    /// the macro `entype_place`" all the same). The name `entype_place` is seen
    /// by the code after it in the block, as a macro's name. The place is
    /// `mut`, so that a name that is also a constant, a static, a unit or
    /// tuple struct or an enum variant in scope is rustc's error "let
    /// bindings cannot shadow ..." at the name, not a pattern of that
    /// constant, with `unused_mut` allowed on that statement alone, and
    /// `non_snake_case` too for a name such as `A1`. (A mutable borrow would
    /// use the `mut`, but costs the borrow checker more: 1.3% of a check of a
    /// crate whose every block makes such a place.) A `#![forbid(..)]` of the
    /// user's refuses these `#[allow(..)]`s.
    ///
    /// The `unsafe` blocks keep the macro's spans, so `unsafe_code` lints in
    /// the user's crate do not see them. These statements have no attributes:
    /// later labels need them.
    fn open(&mut self, from: Binder, depth: usize, out: &mut TokenStream) -> Ident {
        let binder = local("binder");
        let Binder::New(name) = from else {
            return binder;
        };
        let krate = &self.keys.krate;
        let place = match name {
            PlaceName::Shadowed(name) => {
                out.extend(quote_spanned! {name.span() =>
                    let #name = #krate::scope::__private::Place;
                    let #name = &#name;
                });
                name
            }
            PlaceName::Hidden(name) => {
                let place = local("place");
                let value = quote!(#krate::scope::__private::Place);
                let snake = is_snake_case(&name.to_string());
                out.extend(quote_spanned! {name.span() =>
                    macro_rules! entype_place {
                        ($place:ident $($value:tt)*) => {
                            #[allow(unused_mut #(if !snake) { , non_snake_case })]
                            let mut #name = $($value)*;
                            let $place = &#name;
                        };
                    }
                    entype_place!(#place #value);
                });
                place
            }
        };
        let call = self.keys.binder_call(depth, &place);
        out.extend(quote!(let #binder = unsafe { #call };));
        binder
    }

    /// The statements that take `count` slots of the block, from its slot
    /// `slot` on, in order, from the binder `from`, each from the binder the
    /// one before left: `let (slot0, binder) = binder.take();` and so on.
    /// A slot is not `Copy`, and binding uses it up (see `bind`).
    fn take(from: Ident, slot: usize, count: usize) -> TokenStream {
        let binder = local("binder");
        let mut out = TokenStream::new();
        let mut from = from;
        for k in slot..slot + count {
            let slot = local(&format!("slot{k}"));
            out.extend(quote!(let (#slot, #binder) = #from.take();));
            from = binder.clone();
        }
        out
    }

    /// The call that binds the label of the block's slot `slot` to `args`, as
    /// `entype!(args)` is written at `span`, its `entype`: `slot.bind(args)`,
    /// or `slot.bind_iter(args)` for `entype!(iter args)`. It is all at the
    /// user's `entype`, so that rustc's errors about the value or the label
    /// point there, not at the attribute.
    fn bind(
        krate: &TokenStream,
        slot: usize,
        iter: bool,
        span: Span,
        args: TokenStream,
    ) -> TokenStream {
        let slot = Ident::new(
            &local_name(&format!("slot{slot}")),
            Span::mixed_site().located_at(span),
        );
        if !iter {
            return bind_by_kind(krate, quote!(#slot), true, span, args);
        }
        let args = unbraced(args);
        quote_spanned!(span => #slot.bind_iter(#args))
    }

    /// The statements of the label `l` of a context in `depth` others, in the
    /// block's slot `slot`. The block's first label also makes the context
    /// (see `open`).
    ///
    /// ```text
    /// let place = Place; ..                           // `Binder::New` only:
    /// let binder = unsafe { binder::<KEY>(place) };   //   `open`
    /// let (PAT, binder) = binder.bind(ARGS);
    /// ```
    ///
    /// The statement keeps its outer attributes, on the statement with `PAT`.
    ///
    /// A `let` with a type, or with a `#[cfg(..)]`, takes its slot first, in
    /// a statement without attributes, and binds it in its own statement,
    /// `let PAT: TYPE = slot.bind(value);` (see `take` and `bind`). So when a
    /// `#[cfg(..)]` leaves the label out, its slot is taken but not used, and
    /// each later label keeps its slot, the one the types of labels named in
    /// the attribute's arguments are written with (see `label_type`).
    fn label(
        &mut self,
        l: &EntypeLet,
        from: Binder,
        depth: usize,
        slot: usize,
        out: &mut TokenStream,
    ) {
        if let Some(name) = &l.label_name {
            self.labels.push(NamedLabel {
                name: name.clone(),
                depth,
                slot,
                blocks: self.blocks.clone(),
            });
        }
        let mut value = TokenStream::new();
        self.tokens(&l.args, depth + 1, &mut value);
        let (attrs, pat) = (&l.attrs, &l.pat);
        let from = self.open(from, depth, out);
        let (keyword, semi) = (&l.keyword, &l.semi);
        if l.ty.is_none() && cfgs(attrs).is_empty() {
            let binder = local("binder");
            // All at the user's `entype`, as in `bind`.
            let from = Ident::new(&from.to_string(), from.span().located_at(l.span));
            let bind = if l.iter {
                let value = unbraced(value);
                quote_spanned!(l.span => #from.bind_iter(#value))
            } else {
                bind_by_kind(&self.keys.krate, quote!(#from), false, l.span, value)
            };
            out.extend([quote! {
                #(#attrs)*
                #keyword (#(#pat)*, #binder) = #bind #semi
            }]);
        } else {
            out.extend([Self::take(from, slot, 1)]);
            let bind = Self::bind(&self.keys.krate, slot, l.iter, l.span, value);
            out.extend([quote! {
                #(#attrs)*
                #keyword #(#pat)* #(if let Some(ty) = &l.ty) { : #(#ty)* } = #bind #semi
            }]);
        }
    }

    /// The statement `s`, whose value has `entype!` calls, in a context in
    /// `depth` others, its first label in the block's slot `slot`; the
    /// block's first label also makes the context (see `open`). Before it,
    /// in statements without attributes, it takes a slot for each call, in
    /// the order written (see `take`). Each call then becomes a call that
    /// binds its label with its slot, where it is written (see `bind`), and
    /// the rest of the statement stays as written, with its attributes:
    ///
    /// ```text
    /// let (x, a) = (f(), entype!(v));
    /// // becomes
    /// let (slot0, binder) = binder.take();
    /// let (x, a) = (f(), slot0.bind(v));
    /// ```
    ///
    /// So the statement runs as written: the values in the order written,
    /// with the borrows, temporaries and closure types a function call in
    /// the place of each `entype!` would give. A `#[cfg(..)]` that leaves the
    /// statement or a field out leaves its slots taken but not used, so each
    /// later label keeps its slot.
    fn statement(
        &mut self,
        s: &Stmt,
        from: Binder,
        depth: usize,
        slot: usize,
        out: &mut TokenStream,
    ) {
        let from = self.open(from, depth, out);
        out.extend([Self::take(from, slot, count_entype(&s.value))]);
        let mut lw = Lowering {
            depth,
            slot,
            seen: 0,
        };
        let value = self.lower(&s.value, &mut lw);
        let mut tail = TokenStream::new();
        self.tokens(&s.tail, depth + 1, &mut tail);
        let (attrs, head) = (&s.attrs, &s.head);
        out.extend([quote!(#(#attrs)* #(#head)* #value #tail)]);
    }

    /// `expr`, with each of its `entype!` calls rewritten (see `statement`).
    fn lower(&mut self, expr: &Expr, lw: &mut Lowering) -> TokenStream {
        match expr {
            Expr::Entype(call) => {
                let slot = lw.slot + lw.seen;
                if let Some(name) = &call.label_name {
                    self.labels.push(NamedLabel {
                        name: name.clone(),
                        depth: lw.depth,
                        slot,
                        blocks: self.blocks.clone(),
                    });
                }
                lw.seen += 1;
                let mut args = TokenStream::new();
                self.tokens(&call.args, lw.depth + 1, &mut args);
                Self::bind(&self.keys.krate, slot, call.iter, call.span, args)
            }
            Expr::List(g, items, comma) => {
                let inner = self.lower_elems(items, *comma, lw);
                TokenStream::from(regroup(g, inner))
            }
            Expr::Struct {
                path,
                group,
                fields,
                base,
                comma,
            } => {
                let mut inner = TokenStream::new();
                for (k, (name, value)) in fields.iter().enumerate() {
                    if k > 0 {
                        inner.extend(quote!(,));
                    }
                    inner.extend(name.iter().cloned());
                    inner.extend(self.lower_elem(value, lw));
                }
                if let Some(base) = base {
                    let mut code = TokenStream::new();
                    self.tokens(base, lw.depth + 1, &mut code);
                    if !fields.is_empty() {
                        inner.extend(quote!(,));
                    }
                    inner.extend(quote!(..#code));
                } else if *comma {
                    inner.extend(quote!(,));
                }
                let group = regroup(group, inner);
                quote!(#(#path)* #group)
            }
            Expr::Call(head, g, args, comma) => {
                let inner = self.lower_elems(args, *comma, lw);
                let group = regroup(g, inner);
                quote!(#(#head)* #group)
            }
            Expr::Ref(prefix, inner) => {
                let inner = self.lower(inner, lw);
                quote!(#(#prefix)* #inner)
            }
            Expr::Repeat(g, item, rest) => {
                let item = self.lower_elem(item, lw);
                let mut code = TokenStream::new();
                self.tokens(rest, lw.depth + 1, &mut code);
                TokenStream::from(regroup(g, quote!(#item #code)))
            }
            Expr::Refused(call, msg) => error_at(&call.call, msg),
            Expr::Then(inner, rest) => {
                let inner = self.lower(inner, lw);
                let mut code = TokenStream::new();
                self.tokens(rest, lw.depth + 1, &mut code);
                quote!(#inner #code)
            }
        }
    }

    /// `items`, elements of a list or arguments, each with its `entype!` calls
    /// rewritten, joined by commas.
    fn lower_elems(&mut self, items: &[Elem], comma: bool, lw: &mut Lowering) -> TokenStream {
        let mut out = TokenStream::new();
        for (k, item) in items.iter().enumerate() {
            if k > 0 {
                out.extend(quote!(,));
            }
            out.extend(self.lower_elem(item, lw));
        }
        if comma {
            out.extend(quote!(,));
        }
        out
    }

    /// `elem` with its `entype!` calls rewritten; other code is in the
    /// contexts inside the block's, as any code of the statement is.
    fn lower_elem(&mut self, elem: &Elem, lw: &mut Lowering) -> TokenStream {
        match elem {
            Elem::Expr(expr) => self.lower(expr, lw),
            Elem::Code(toks) => {
                let mut code = TokenStream::new();
                self.tokens(toks, lw.depth + 1, &mut code);
                code
            }
        }
    }
}

/// The statements that bind labels at the top level of a block's tokens, from
/// `toks[start]` on, in order: `let .. = entype!(..);`, and the statements with
/// `entype!` calls in their values (see `Stmt`).
fn find_sites(toks: &[TokenTree], start: usize) -> Vec<Site> {
    let mut sites = Vec::new();
    // Where the statement at `i` starts, and where it starts after its outer
    // attributes.
    let (mut stmt, mut body) = (start, start);
    let mut i = start;
    while i < toks.len() {
        if i == body {
            if is_punct(toks.get(i), '#') && is_group(toks.get(i + 1), Delimiter::Bracket) {
                i += 2;
                body = i;
                continue;
            }
            let end = (i..toks.len())
                .find(|&j| is_punct(toks.get(j), ';'))
                .unwrap_or(toks.len() - 1);
            if is_ident(toks.get(i), "let") {
                if let Some(l) = entype_let(toks, stmt, i, end) {
                    sites.push(Site::Let(l));
                } else if may_have_entype(&toks[i..=end])
                    && let Some(s) = stmt_at(toks, stmt, i, end)
                {
                    sites.push(Site::Stmt(s));
                }
                i = end + 1;
                (stmt, body) = (i, i);
                continue;
            }
            if !is_punct(toks.get(i), ';')
                && may_have_entype(&toks[i..=end])
                && let Some(s) = stmt_at(toks, stmt, i, end)
            {
                sites.push(Site::Stmt(s));
                i = end + 1;
                (stmt, body) = (i, i);
                continue;
            }
        }
        let ends = is_punct(toks.get(i), ';') || is_block(&toks[i]);
        i += 1;
        if ends {
            (stmt, body) = (i, i);
        }
    }
    sites
}

/// Whether `tt` is a block `{ .. }`, also as `$b:block` passes it in.
fn is_block(tt: &TokenTree) -> bool {
    match tt {
        TokenTree::Group(g) if g.delimiter() == Delimiter::None => {
            matches!(unwrap_none(std::slice::from_ref(tt)).as_slice(), [b] if is_group(Some(b), Delimiter::Brace))
        }
        _ => is_group(Some(tt), Delimiter::Brace),
    }
}

/// Takes each statement that a `macro_rules!` passed in whole, as `$s:stmt`
/// or `$i:item`, out of the group without delimiters it came in, so that
/// `find_sites` reads it as any other: a group at the start of a statement,
/// from `toks[start]` on, that holds a `let` statement, an item or a
/// statement with outer attributes, or that `;` or the block's end follows.
/// No operator stands next to such a group, so its tokens mean the same out
/// of it (see `invisible`).
fn open_statements(toks: &mut Vec<TokenTree>, start: usize) {
    let mut i = start;
    let mut at_start = true;
    while i < toks.len() {
        if at_start {
            if is_punct(toks.get(i), '#') && is_group(toks.get(i + 1), Delimiter::Bracket) {
                i += 2;
                continue;
            }
            if is_group(toks.get(i), Delimiter::None) {
                let inner = unwrap_none(&toks[i..=i]);
                let whole = toks.len() == i + 1 || is_punct(toks.get(i + 1), ';');
                if !inner.is_empty() && (whole || is_statement(&inner)) {
                    toks.splice(i..=i, inner);
                    continue;
                }
            }
        }
        at_start = is_punct(toks.get(i), ';') || is_block(&toks[i]);
        i += 1;
    }
}

/// Whether `toks` is a statement that starts with `let` or an outer
/// attribute, or an item: `fn`, `struct`, `use` and the others, after their
/// attributes and qualifiers (see `item_keyword`).
fn is_statement(toks: &[TokenTree]) -> bool {
    if is_ident(toks.first(), "let") || is_punct(toks.first(), '#') {
        return true;
    }
    let Some((at, kw)) = item_keyword(toks) else {
        return false;
    };
    let named = matches!(toks.get(at + 1), Some(TokenTree::Ident(_)));
    match kw.as_str() {
        "fn" | "impl" | "trait" | "mod" | "use" | "type" | "struct" | "enum" => true,
        // Not `const { .. }`, `static || ..` or a variable `union`.
        "const" | "static" | "union" => named,
        // `extern crate`, not a path `crate::..`.
        "crate" => at > 0,
        "macro_rules" => is_punct(toks.get(at + 1), '!'),
        _ => false,
    }
}

/// The group without delimiters `toks[i]`, with the tokens `stream`, as
/// `#[entype]` writes it out. A `macro_rules!` passes in each fragment but
/// `ident`, `lifetime` and `tt` in such a group, and rustc reads the group a
/// `macro_rules!` writes as one operand: `$e * 2` with `$e` = `a + b` is
/// `(a + b) * 2`. But rustc reads the tokens of such a group that a proc
/// macro writes as if the group were not there, and `#[entype]` writes anew
/// each token of a block it changes. So where an operator stands next to
/// the group, it goes out in parentheses, which keep an expression, a type
/// or a pattern one operand alike. Not a group of one token, a path or a
/// negative literal, which no operator splits, and which may stand where
/// parentheses may not, as the path of `$p(..)` in a pattern or an end of a
/// range pattern.
fn invisible(toks: &[TokenTree], i: usize, g: &Group, stream: TokenStream) -> TokenTree {
    let inner = unwrap_none(&toks[i..=i]);
    let negative = matches!(inner.as_slice(), [TokenTree::Punct(p), TokenTree::Literal(_)] if p.as_char() == '-');
    if inner.len() > 1 && path_len(&inner) != inner.len() && !negative && next_to_operator(toks, i)
    {
        operand(g, stream)
    } else {
        regroup(g, stream)
    }
}

/// Whether an operator next to `toks[i]` binds more tightly than `,`, `;`,
/// `:`, `=` and `=>`: an operator before it, or `mut` or `const`, as in
/// `&mut $e`; an operator, `.`, `?`, `as`, a call or an index after it, or
/// the `else` of `let .. else`, before which a value cannot end in `}`.
fn next_to_operator(toks: &[TokenTree], i: usize) -> bool {
    let loose = |p: &Punct| matches!(p.as_char(), ',' | ';' | ':');
    let joint = |k: Option<usize>, chars: &str| {
        matches!(k.and_then(|k| toks.get(k)), Some(TokenTree::Punct(q))
            if q.spacing() == Spacing::Joint && chars.contains(q.as_char()))
    };
    let before = match i.checked_sub(1).map(|k| &toks[k]) {
        // `==`, `!=`, `<=`, `>=`; not an assignment.
        Some(TokenTree::Punct(p)) if p.as_char() == '=' => joint(i.checked_sub(2), "=!<>"),
        // Not `=>`.
        Some(TokenTree::Punct(p)) if p.as_char() == '>' => !joint(i.checked_sub(2), "="),
        Some(TokenTree::Punct(p)) => !loose(p),
        Some(t) => is_ident(Some(t), "mut") || is_ident(Some(t), "const"),
        None => false,
    };
    let after = match toks.get(i + 1) {
        // `==`; not an assignment, nor `=>`.
        Some(TokenTree::Punct(p)) if p.as_char() == '=' => {
            p.spacing() == Spacing::Joint && is_punct(toks.get(i + 2), '=')
        }
        Some(TokenTree::Punct(p)) => !loose(p),
        Some(TokenTree::Group(g)) => {
            matches!(g.delimiter(), Delimiter::Parenthesis | Delimiter::Bracket)
        }
        Some(t) => is_ident(Some(t), "as") || is_ident(Some(t), "else"),
        None => false,
    };
    before || after
}

/// The group without delimiters `g`, with the tokens `stream`, as one
/// operand: in parentheses, unless it is one token (see `invisible`).
fn operand(g: &Group, stream: TokenStream) -> TokenTree {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    if unwrap_none(&trees).len() < 2 {
        return regroup(g, stream);
    }
    let mut group = Group::new(Delimiter::Parenthesis, stream);
    group.set_span(g.span());
    TokenTree::Group(group)
}

/// Whether `toks`, a statement, may hold a `entype!` call: one trip across the
/// proc-macro bridge prints it (see `may_name_entype`).
fn may_have_entype(toks: &[TokenTree]) -> bool {
    let stream: TokenStream = toks.iter().cloned().collect();
    proc_macro::TokenStream::from(stream)
        .to_string()
        .contains("entype")
}

/// `compile_error!(msg)` in place of the call `call`, with its delimiter.
fn error_at(call: &[TokenTree], msg: &str) -> TokenStream {
    let (start, end) = call_spans(call);
    let delimiter = match call.last() {
        Some(TokenTree::Group(g)) => g.delimiter(),
        _ => Delimiter::Parenthesis,
    };
    error_call(start, end, msg, delimiter)
}

/// `compile_error!(msg);` about the call `call`.
fn error_stmt(call: &[TokenTree], msg: &str) -> TokenStream {
    let (start, end) = call_spans(call);
    let call = error_call(start, end, msg, Delimiter::Parenthesis);
    quote_spanned!(end => #call;)
}

/// The spans of a call's first and last tokens.
fn call_spans(call: &[TokenTree]) -> (Span, Span) {
    let first = call[0].span();
    (first, call.last().map_or(first, TokenTree::span))
}

/// Writes `toks` to `out` with `compile_error!(msg)` in place of each
/// `entype!` call, in groups too but not in nested items (see `nested_item`),
/// and pushes the same error, as a statement, to `late`. Whether there was a
/// call.
fn refuse_calls(
    toks: &[TokenTree],
    msg: &str,
    out: &mut TokenStream,
    late: &mut Vec<TokenStream>,
) -> bool {
    let mut changed = false;
    let mut i = 0;
    while i < toks.len() {
        if let Some(n) = entype_call(toks, i) {
            let call = &toks[i..i + n];
            late.push(error_stmt(call, msg));
            out.extend([error_at(call, msg)]);
            changed = true;
            i += n;
        } else if let Some(end) = nested_item(toks, i) {
            out.extend(toks[i..=end].iter().cloned());
            i = end + 1;
        } else {
            match &toks[i] {
                TokenTree::Group(g) if may_name_entype(g) => {
                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                    let mut code = TokenStream::new();
                    if refuse_calls(&inner, msg, &mut code, late) {
                        out.extend([regroup(g, code)]);
                        changed = true;
                    } else {
                        out.extend([toks[i].clone()]);
                    }
                }
                other => out.extend([other.clone()]),
            }
            i += 1;
        }
    }
    changed
}

/// Writes `rules`, the rules of a `macro_rules!`, to `out` with an error in
/// place of each `entype!` call in what a rule expands to, the group after its
/// `=>`, and whether there was one. The error comes where the macro is used,
/// once for each use; the rules' patterns stay as written.
fn refuse_in_rules(rules: &TokenTree, out: &mut TokenStream) -> bool {
    let TokenTree::Group(g) = rules else {
        out.extend([rules.clone()]);
        return false;
    };
    let toks: Vec<TokenTree> = g.stream().into_iter().collect();
    let mut inner = TokenStream::new();
    let mut changed = false;
    for (k, tt) in toks.iter().enumerate() {
        let expands = k >= 2 && is_punct(toks.get(k - 1), '>') && is_punct(toks.get(k - 2), '=');
        if expands && matches!(tt, TokenTree::Group(_)) {
            let once = std::slice::from_ref(tt);
            changed |= refuse_calls(once, IN_MACRO_RULES, &mut inner, &mut Vec::new());
        } else {
            inner.extend([tt.clone()]);
        }
    }
    out.extend([if changed {
        regroup(g, inner)
    } else {
        rules.clone()
    }]);
    changed
}

/// Where the parameter list `(..)` is in `head`, the tokens of a function
/// before its body: after `fn`, its name and its generic parameters `<..>`,
/// in which a `>` after `-` is the arrow of a bound such as `F: Fn() -> T`.
fn parameters_at(head: &[TokenTree]) -> Option<usize> {
    let mut i = head.iter().position(|t| is_ident(Some(t), "fn"))? + 2;
    if is_punct(head.get(i), '<') {
        let mut depth = 0usize;
        loop {
            match head.get(i)? {
                TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
                TokenTree::Punct(p) if p.as_char() == '>' && !is_punct(head.get(i - 1), '-') => {
                    depth -= 1
                }
                _ => {}
            }
            i += 1;
            if depth == 0 {
                break;
            }
        }
    }
    is_group(head.get(i), Delimiter::Parenthesis).then_some(i)
}

/// Whether every parameter of the function with the tokens `head` before its
/// body has a primitive type (see [`is_primitive`]), so that no label can come
/// in through one: true with no parameters, false for a receiver (`self`,
/// `&self`, ..., whose type is `Self`) and for a list it cannot follow.
fn parameters_are_primitive(head: &[TokenTree]) -> bool {
    let Some(TokenTree::Group(list)) = parameters_at(head).and_then(|i| head.get(i)) else {
        return false;
    };
    split_commas(list.stream()).iter().all(|param| {
        // Outer attributes, `#[..]`, then the pattern and its type, split at
        // the first `:` that is not half of a `::`.
        let mut toks = &param[..];
        while is_punct(toks.first(), '#') && is_group(toks.get(1), Delimiter::Bracket) {
            toks = &toks[2..];
        }
        let colon = (0..toks.len()).find(|&j| {
            matches!(&toks[j], TokenTree::Punct(p) if p.as_char() == ':' && p.spacing() == Spacing::Alone)
                && !matches!(j.checked_sub(1).map(|k| &toks[k]), Some(TokenTree::Punct(p)) if p.as_char() == ':')
        });
        match colon {
            Some(j) => {
                !toks[..j].iter().any(|t| is_ident(Some(t), "self")) && is_primitive(&toks[j + 1..])
            }
            None => false,
        }
    })
}

/// The tokens of `ts` split at the commas outside `<..>` (commas in groups are
/// inside the group already), without empty pieces.
fn split_commas(ts: TokenStream) -> Vec<Vec<TokenTree>> {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = vec![Vec::new()];
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate() {
        match t {
            TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
            TokenTree::Punct(p)
                if p.as_char() == '>'
                    && depth > 0
                    && !(i > 0 && is_punct(toks.get(i - 1), '-')) =>
            {
                depth -= 1
            }
            TokenTree::Punct(p) if p.as_char() == ',' && depth == 0 => {
                out.push(Vec::new());
                continue;
            }
            _ => {}
        }
        if let Some(last) = out.last_mut() {
            last.push(t.clone());
        }
    }
    out.retain(|piece| !piece.is_empty());
    out
}

/// Whether the type `ty` is primitive, so that no value of it holds a label:
/// a number, `bool`, `char`, `str` or `!`; a reference or raw pointer to a
/// primitive type; a tuple of them (`()` too) or an array or slice of one. It
/// reads only the spelling: a path, an alias, a generic parameter or `impl
/// Trait` is not primitive, even when it names one.
fn is_primitive(ty: &[TokenTree]) -> bool {
    const NAMES: &[&str] = &[
        "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32",
        "i64", "i128", "isize", "f32", "f64",
    ];
    match ty {
        [TokenTree::Ident(id)] => NAMES.contains(&id.to_string().as_str()),
        [TokenTree::Punct(p)] => p.as_char() == '!',
        [TokenTree::Group(g)] => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            match g.delimiter() {
                Delimiter::Parenthesis => split_commas(g.stream()).iter().all(|t| is_primitive(t)),
                Delimiter::Bracket => {
                    let end = inner
                        .iter()
                        .position(|t| is_punct(Some(t), ';'))
                        .unwrap_or(inner.len());
                    is_primitive(&inner[..end])
                }
                // A type a `macro_rules!` passed in as `$t:ty`.
                Delimiter::None => is_primitive(&inner),
                Delimiter::Brace => false,
            }
        }
        // `&T`, `&'a T`, `&mut T`: a lifetime is a `'` joined to a name.
        [TokenTree::Punct(p), rest @ ..] if p.as_char() == '&' => {
            let rest = match rest {
                [TokenTree::Punct(q), TokenTree::Ident(_), more @ ..] if q.as_char() == '\'' => {
                    more
                }
                _ => rest,
            };
            let rest = match rest {
                [m, more @ ..] if is_ident(Some(m), "mut") => more,
                _ => rest,
            };
            is_primitive(rest)
        }
        // `*const T`, `*mut T`.
        [TokenTree::Punct(p), q, rest @ ..]
            if p.as_char() == '*' && (is_ident(Some(q), "const") || is_ident(Some(q), "mut")) =>
        {
            is_primitive(rest)
        }
        _ => false,
    }
}

/// Makes labels for run-time numbers in a function, and turns equations of
/// type parameters into bounds.
///
/// # Making labels
///
/// In a function with `#[entype]`, a block makes labels with `entype!`. The
/// function's body is such a block too. In a statement at the top level of
/// the block:
///
/// - `let n = entype!(v);` makes a label from `v`, a `usize`. It is the next
///   label of the block. If `v` is an iterator of exact size, it makes a label
///   from its length, and gives back the iterator as a fixed iterator of that
///   length. `v` can be any expression; its type picks which, when the code is
///   built. `entype!(iter v)` asks for the iterator form.
/// - `entype!(3)`, an integer literal with no suffix or `usize`, is the
///   static number `U3`, not a label. It takes no place in the block's
///   labels, and it may stand anywhere. `entype!(NAME @ 3)` is a label.
///
/// `entype!` can also sit deeper in the statement, nested as deep as you like:
///
/// - as an element of a tuple or an array.
/// - as a field of a struct literal.
/// - as an argument of a call, or of a method called on a name.
///
/// Each `entype!` makes the next label of the block, in the order written, at
/// the place of the call. So the statement runs as it would with a function
/// call in that place.
///
/// Each label has a type of its own, which no other element and no base has.
/// So these are errors that say what to write instead:
///
/// - `entype!` beside another element of an array.
/// - `entype!` as a field of a struct update, with `..base`.
///
/// `entype!` anywhere else is also an error that says what to write instead.
///
/// `iter` starts the iterator form when one of these follows it: a name other
/// than `as`, a literal, `&`, `::`, or a block `{ .. }`. Otherwise `iter` is
/// the start of the value, as in `entype!(iter[0])`, `entype!(iter(x))` or
/// `entype!(iter.len())`. Put an iterator that starts with `(` or `[` in a
/// block, as in `entype!(iter { (0..n).map(f) })`.
///
/// You may also write `entype!` as `r#entype!`, `entype::entype!` or
/// `::entype::entype!`.
///
/// # Contexts and keys
///
/// Each run of a block that makes labels has a context of its own. Keys order
/// the contexts:
///
/// - The function gets the shared `RootKey` if all its parameters have
///   primitive types. The attribute's arguments must also name none of its
///   labels.
/// - Otherwise the function gets the key of the attribute's place.
/// - The function's body has the function's key. A block inside `d` blocks
///   that make labels has that key wrapped in `After` `d` times. So its labels
///   combine with the labels of the blocks around it.
///
/// # Label names
///
/// `entype!(NAME @ v)` and `entype!(NAME @ iter v)` give the label a name. The
/// name is an identifier. These docs write names in CamelCase, as `A1`. Only
/// the attribute's arguments read the name. It is not a variable or a type
/// that code can use.
///
/// - One name names one label. A second `entype!` with the same name is an
///   error at the name.
/// - A name that is also a generic parameter of the function is an error at
///   the name.
/// - A name that the arguments do not use is fine.
///
/// # A label cannot leave its block
///
/// No label outlives its block. If code keeps a label past its block, rustc
/// gives a borrow error. The error points at the `entype!` call of the block's
/// first label. It names that label by the first of these that the label has:
///
/// - its `NAME @`.
/// - the variable that takes it.
/// - `label`.
///
/// The attribute makes a local with that name, which code cannot use. So the
/// `NAME @` of a block's first label must not be the name of any of these in
/// scope:
///
/// - a constant or a static.
/// - a unit or tuple struct.
/// - an enum variant.
///
/// See the limits in `entype::scope`.
///
/// # Attributes, nested items and macros
///
/// A statement that makes labels keeps its outer attributes:
///
/// - `#[allow(..)]` and the other lint levels cover the whole statement.
/// - `#[cfg(..)]` leaves out the labels of the statement with it. Each later
///   label of the block keeps its place in the order. `#[cfg(..)]` also works
///   on a field of a struct literal.
///
/// The attribute does not look into items nested in the function: `fn`,
/// `impl`, `mod`, `trait`, `const` and `static`. A nested `fn` needs its own
/// `#[entype]` to make labels.
///
/// On a `const fn` whose body makes labels, the attribute gives an error at
/// `const`.
///
/// A `macro_rules!` can write a function with `#[entype]`. Then what the macro
/// fills in, such as `$e:expr`, `$b:block`, `$s:stmt` or `$v:vis`, works as if
/// written in place. This includes `entype!`. An expression stays one operand:
/// `$e * 2` with `$e` = `a + b` is `(a + b) * 2`. This holds in an equation
/// too.
///
/// # Arguments
///
/// The attribute leaves the signature as written. It only adds
/// where-predicates at the end of the where clause, for its arguments.
///
/// The arguments are separated by commas, and all are optional:
///
/// - `entype = PATH`: the path of the `entype` crate in the code the attribute
///   writes. Without it, the path is `::entype`.
/// - `id = N`, with an integer `N`: the function's key is made from `N`. It is
///   not made from the attribute's place, and the attribute does not look at
///   the parameters. Two functions with the same `id` have the same key.
/// - `root_key`: the function's key is `RootKey`, whatever its parameters.
///   It cannot go with `id`.
/// - Equations of the function's type parameters, as `A = B + 2 * C` or
///   `A = max(B, C) + 1`. The right side may use type parameters, integers,
///   `+`, `-`, `*`, parentheses, `max(..)` and `min(..)`. Each equation
///   becomes where-predicates: `A: Nat` for each type parameter it names, and
///   one bound for each operation. For example, `A = B + C` gives
///   `B: NatAdd<C, Output = A>`. `Output` is the one of `core::ops::Add`,
///   which `NatAdd` has as a supertrait; `max` and `min` set `Out`. When an
///   equation names an operation, the other bounds use the equation's type
///   parameter for it. For example, with `A = B + C`, `D = (B + C) * 2` gives
///   `A: NatMul<U2, Output = D>`.
/// - Expressions alone, as `A + B` or `max(A, B) * 2`. They give the same
///   bounds with no `Output`. So the expression must be valid, but its result
///   is left free. A type parameter alone, `A`, gives `A: Nat`.
/// - Expressions that mix type parameters with the function's labels, by the
///   names that `entype!(NAME @ ..)` gives, as `N + A1` or `(N + A1) * M + 1`.
///   They give the same bounds, with the label's type in place of its name.
///   Each bound starts with `for<..>` over the lifetimes of its labels'
///   blocks. So it holds for every run of those blocks. For example, `N + A1`
///   gives `for<'h> N: NatAdd<L<'h>>`, where `L<'h>` is the type of `A1`.
///   The bound also lets the body write the operator, as `n + a1`.
///
/// The rules for labels in the arguments:
///
/// - An operation of labels and integers alone gets no bound, as `A1 + A1` in
///   `N + (A1 + A1)`. The body already knows how its own labels combine. So an
///   expression of labels and integers alone is an error.
/// - Inside a bound, such an operation is written as the type its arithmetic
///   gives. For example, `A1 + A1` is the label `A1` times 2. A difference,
///   `max(..)` or `min(..)` of labels alone that the types cannot decide is
///   left as `Diff<..>` or the like, and the bound fails.
/// - The labels of one expression must come from blocks that nest, such as a
///   block and the body of a loop inside it. Labels of two blocks side by side
///   never meet. So an expression that mixes them is an error.
/// - An equation cannot name a label. A label is a new number on each run of
///   its block. A type parameter is one number for the whole call.
///
/// # Structs, enums, unions and `impl` blocks
///
/// `#[entype]` also goes on a struct, an enum, a union or an `impl` block.
/// There it takes equations and expressions of the item's type parameters, and
/// `entype = PATH`. They become predicates of the item's where clause, as on a
/// function.
///
/// - Rust does not carry the where clause of a struct into its `impl` blocks.
///   So an `impl` block states the equations of the struct again.
/// - The methods of an `impl` block take their own `#[entype]`.
/// - `id` and `root_key` are for functions only.
/// - On such an item, `#[entype]` with no equation and no expression is an
///   error, since it would do nothing.
///
/// See `entype::scope` for more.
//
// How a block keeps its labels in: each block that binds labels, the
// function's body too, makes a local at its first label, which the labels'
// lifetime borrows, so no label outlives the block. rustc's error about a
// label kept past its block names that local. Code cannot name the local: it
// is the variable that takes the label, before the label shadows it, or has
// the hygiene of a `macro_rules!` that the attribute writes into the block.
#[proc_macro_attribute]
pub fn entype(
    attr: proc_macro::TokenStream,
    item: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    expand(attr.into(), item.into()).into()
}

/// What `entype::nat::Static!(n)` calls, as `static_type!($crate n)`: the type
/// of the integer literal `n`, as its digits, with the paths starting at the
/// one token given first, the `$crate` of `entype`. Not for use outside
/// `entype`.
#[doc(hidden)]
#[proc_macro]
pub fn static_type(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    numbers::static_type(input.into()).into()
}

/// What `entype::nat::Nat!(expr)` calls, as `nat_type!($crate expr)`: the type
/// of the expression `expr` over numbers, with each part made only of
/// integers worked out to its digits, and the paths starting at the one
/// token given first, the `$crate` of `entype`. Not for use outside `entype`.
#[doc(hidden)]
#[proc_macro]
pub fn nat_type(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    numbers::nat_type(input.into()).into()
}

/// The arguments of `#[entype(..)]`.
struct Args {
    /// `entype = PATH`: the path of the `entype` crate, `::entype` without it.
    krate: TokenStream,
    /// `id = N`: the function's key is made from `N`, not from its place.
    id: Option<u64>,
    /// `root_key`: the function's key is `RootKey`, whatever its parameters.
    root_key: bool,
    /// Where `id` and `root_key` are written, for the error on an item that
    /// is not a function.
    id_at: Option<Span>,
    root_key_at: Option<Span>,
    /// `A = B + C`, `A + B` and `N + A1`: equations and expressions over the
    /// item's type parameters and a function's labels, as written;
    /// `equation_predicates` reads them against the item's type parameters
    /// and the labels its body names.
    equations: Vec<Equation>,
}

/// An equation `A = B + C` of `#[entype(..)]`, or an expression `A + B` alone,
/// as written: the tokens before the equation's `=`, the `=` (for an
/// expression, its first token), and the tokens after it.
struct Equation {
    lhs: Option<Vec<TokenTree>>,
    eq: Span,
    rhs: Vec<TokenTree>,
}

const ARGS: &str = "`#[entype]` takes `entype = PATH`, `id = N`, `root_key` and equations or \
    expressions of its type parameters, as `A = B + C` or `A + B`, an expression also of the \
    labels `entype!(NAME @ ..)` names, as `N + A1`, separated by commas";

/// The arguments `attr` of `#[entype(..)]`, and an error for each one that is
/// wrong, which is then left out.
fn parse_args(attr: TokenStream) -> (Args, Vec<TokenStream>) {
    let mut args = Args {
        krate: default_krate(),
        id: None,
        root_key: false,
        id_at: None,
        root_key_at: None,
        equations: Vec::new(),
    };
    let mut errors = Vec::new();
    let mut seen: Vec<String> = Vec::new();
    for piece in split_commas(attr) {
        // A piece a `macro_rules!` passed in whole, as `$e:expr`, reads as
        // written here; an empty one, as a `$v:vis` that matched nothing, is
        // left out as an empty piece is.
        let piece = unwrap_none(&piece);
        if piece.is_empty() {
            continue;
        }
        // An equation: anything with an `=` of its own that is not one of the
        // arguments below.
        let eq = (0..piece.len()).find(|&k| is_assign(&piece, k));
        let argument = matches!(&piece[0], TokenTree::Ident(name)
            if ["entype", "id", "root_key"].contains(&name.to_string().as_str()));
        if let (Some(k), false) = (eq, argument) {
            args.equations.push(Equation {
                lhs: Some(piece[..k].to_vec()),
                eq: piece[k].span(),
                rhs: piece[k + 1..].to_vec(),
            });
            continue;
        }
        // An expression alone: anything with no `=` that is not an argument.
        if eq.is_none() && !argument {
            args.equations.push(Equation {
                lhs: None,
                eq: piece[0].span(),
                rhs: piece,
            });
            continue;
        }
        let TokenTree::Ident(name) = &piece[0] else {
            errors.push(error(piece[0].span(), ARGS));
            continue;
        };
        let key = name.to_string();
        if seen.contains(&key) {
            errors.push(error(name.span(), &format!("`{key}` is given twice")));
            continue;
        }
        let value = (is_punct(piece.get(1), '=') && piece.len() > 2).then(|| &piece[2..]);
        match (key.as_str(), value) {
            ("root_key", None) if piece.len() == 1 => {
                args.root_key = true;
                args.root_key_at = Some(name.span());
            }
            ("entype", Some(path)) => args.krate = path.iter().cloned().collect(),
            ("id", Some(value)) => match unwrap_none(value).as_slice() {
                [TokenTree::Literal(lit)] if parse_id(&lit.to_string()).is_some() => {
                    args.id = parse_id(&lit.to_string());
                    args.id_at = Some(name.span());
                }
                _ => {
                    let msg = "`id` takes a number that fits in a `u64`, such as `id = 1`";
                    errors.push(error(value[0].span(), msg));
                    continue;
                }
            },
            _ => {
                errors.push(error(name.span(), ARGS));
                continue;
            }
        }
        seen.push(key);
    }
    if args.root_key && args.id.is_some() {
        let msg = "`root_key` and `id` cannot both be given: `root_key` gives the function the \
            key every such function shares, `id` one made from the number";
        errors.push(error(Span::call_site(), msg));
        args.id = None;
    }
    (args, errors)
}

/// Whether `toks[k]` is an `=` of its own: not half of `==`, `<=`, `>=`, `!=`
/// or `=>`.
fn is_assign(toks: &[TokenTree], k: usize) -> bool {
    let joined_before =
        k > 0 && matches!(&toks[k - 1], TokenTree::Punct(p) if p.spacing() == Spacing::Joint);
    matches!(&toks[k], TokenTree::Punct(p) if p.as_char() == '=' && p.spacing() == Spacing::Alone)
        && !joined_before
}

/// `toks`, or the tokens of the group without delimiters it is, seen through
/// such groups: what a `macro_rules!` passes in for each fragment but
/// `ident`, `lifetime` and `tt`, as `$x:literal`, `$e:expr`, `$b:block` or
/// `$v:vis`, which may be empty.
fn unwrap_none(toks: &[TokenTree]) -> Vec<TokenTree> {
    match toks {
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::None => {
            unwrap_none(&g.stream().into_iter().collect::<Vec<_>>())
        }
        _ => toks.to_vec(),
    }
}

/// The number an integer literal such as `7`, `1_000`, `0x2a` or `3u8`
/// writes, if it is one and fits in a `u64`.
fn parse_id(lit: &str) -> Option<u64> {
    let text: String = lit.chars().filter(|&c| c != '_').collect();
    let (radix, digits) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, &text[..]),
    };
    // A suffix such as `u8` or `usize`: in hex, `u` and `i` are not digits.
    let end = digits.find(['u', 'i']).unwrap_or(digits.len());
    if end == 0 {
        return None;
    }
    let suffix = &digits[end..];
    const SUFFIXES: &[&str] = &[
        "", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
    ];
    if !SUFFIXES.contains(&suffix) {
        return None;
    }
    u64::from_str_radix(&digits[..end], radix).ok()
}

// ---------------------------------------------------------------------------
// Labels named in the arguments
// ---------------------------------------------------------------------------
//
// A function generic over its caller's numbers states each operation that mixes
// one with a label of its own in the attribute's arguments, naming the label
// where `entype!` makes it: `#[entype(N + A1)]` for `entype!(A1 @ x)`. The
// attribute writes the bounds with the label's type spelled out (see
// `label_type`), and `for<..>` over the lifetimes of the labels' blocks in
// front of each (see `with_lifetimes`). It does not change the signature the
// user wrote: it only adds predicates to the where clause.

/// The lifetime of the context of a block in `depth` others, as the bounds
/// that name its labels write it.
fn label_lifetime(depth: usize) -> TokenStream {
    let tick = Punct::new('\'', Spacing::Joint);
    let name = Ident::new(&format!("__entype_h{depth}"), Span::call_site());
    quote!(#tick #name)
}

/// The parts of a function's signature, as indices into its tokens: the
/// generic parameters' `<` and `>`, and `where`.
struct SigParts {
    generics: Option<(usize, usize)>,
    where_at: Option<usize>,
}

/// The parts of the signature `toks`, if it has the shape this follows.
fn sig_parts(toks: &[TokenTree]) -> Option<SigParts> {
    let fn_at = toks.iter().position(|t| is_ident(Some(t), "fn"))?;
    let params = parameters_at(toks)?;
    let generics = is_punct(toks.get(fn_at + 2), '<').then(|| (fn_at + 2, params - 1));
    let where_at = (params + 1..toks.len()).find(|&j| is_ident(toks.get(j), "where"));
    Some(SigParts { generics, where_at })
}

/// The names of the generic parameters among `toks`, those between `<` and
/// `>`: of types and constants, not lifetimes.
fn generic_names(toks: &[TokenTree]) -> Vec<String> {
    split_commas(toks.iter().cloned().collect())
        .iter()
        .filter_map(|p| match p.as_slice() {
            [TokenTree::Punct(q), ..] if q.as_char() == '\'' => None,
            [c, TokenTree::Ident(n), ..] if is_ident(Some(c), "const") => Some(n.to_string()),
            [TokenTree::Ident(n), ..] => Some(n.to_string()),
            _ => None,
        })
        .collect()
}

/// `pred`, a where-predicate, with `for<..>` over the lifetimes of the blocks
/// in `depths` in front: it then holds for every run of those blocks.
fn with_lifetimes(pred: TokenStream, depths: &[usize]) -> TokenStream {
    if depths.is_empty() {
        return pred;
    }
    let lifetimes: Vec<TokenStream> = depths.iter().map(|&d| label_lifetime(d)).collect();
    quote!(for<#(#lifetimes),*> #pred)
}

/// The type of the label in slot `slot` of a block in `depth` others:
/// `Poly<Ctx<'h, KEY>, FORM>`, with the form, `[Z, [Z, .., Z, U1]]`, written
/// out, which rustc does not work out from `Dynamic`'s projection in a bound
/// on the result of another.
fn label_type(keys: &mut Keys, depth: usize, slot: usize) -> TokenStream {
    let krate = keys.krate.clone();
    let ctx = label_context(keys, depth);
    let p = quote!(#krate::nat::__private);
    let mut list = quote!(#p::CCons<#krate::algebra::U1, #p::CNil>);
    for _ in 0..slot {
        list = quote!(#p::CCons<#krate::algebra::Z, #list>);
    }
    quote! {
        #krate::poly::Poly<
            #ctx,
            #p::CCons<#krate::algebra::Z, #p::CCons<#list, #p::CNil>>
        >
    }
}

/// The context of the labels of a block in `depth` others: `Ctx<'h, KEY>`.
fn label_context(keys: &mut Keys, depth: usize) -> TokenStream {
    let krate = keys.krate.clone();
    let key = keys.at(depth);
    let life = label_lifetime(depth);
    quote!(#krate::scope::__private::Ctx<#life, #key>)
}

/// A label that the arguments of `#[entype(..)]` may name, by the name one
/// `entype!(NAME @ ..)` gives it: its type, the type of its block's context,
/// `Ctx<'h, KEY>`, its block's depth, its slot in the block, and its blocks
/// (see `NamedLabel`).
#[derive(Clone)]
struct FoundLabel {
    name: String,
    ty: TokenStream,
    ctx: TokenStream,
    depth: usize,
    slot: usize,
    blocks: Vec<usize>,
}

/// The labels of a function that its `#[entype(..)]` arguments may name.
struct LabelNames {
    /// Each name that one `entype!(NAME @ ..)` gives, with its label.
    found: Vec<FoundLabel>,
    /// The names with an error of their own: given by two `entype!` calls, or
    /// also a generic parameter's. An expression that names one is left out
    /// with no second error.
    refused: Vec<String>,
}

/// The labels `labels` of a function's body, as its arguments may name them,
/// and an error at each name that a `entype!` before gives too, or that is
/// also one of the function's generic parameters `generics`.
fn label_names(
    labels: &[NamedLabel],
    generics: &[String],
    keys: &mut Keys,
) -> (LabelNames, Vec<TokenStream>) {
    let mut refused: Vec<String> = Vec::new();
    let mut errors = Vec::new();
    for (k, label) in labels.iter().enumerate() {
        let name = label.name.to_string();
        let msg = if generics.contains(&name) {
            format!(
                "`{name}` is a generic parameter of this function, so it cannot name a label \
                 too: give the label another name"
            )
        } else if labels[..k].iter().any(|l| l.name == label.name) {
            format!(
                "`{name}` names another label of this function already: give each `entype!` a \
                 name of its own"
            )
        } else {
            continue;
        };
        errors.push(error(label.name.span(), &msg));
        if !refused.contains(&name) {
            refused.push(name);
        }
    }
    let found = labels
        .iter()
        .filter(|l| !refused.contains(&l.name.to_string()))
        .map(|l| FoundLabel {
            name: l.name.to_string(),
            ty: label_type(keys, l.depth, l.slot),
            ctx: label_context(keys, l.depth),
            depth: l.depth,
            slot: l.slot,
            blocks: l.blocks.clone(),
        })
        .collect();
    (LabelNames { found, refused }, errors)
}

/// Whether the arguments `args` may name a label: a name in an equation or
/// an expression that is none of the type parameters `params` and is not
/// called, as `max(..)` is. A function whose arguments name labels gets the
/// key of its place (see `expand_with`).
fn args_name_labels(args: &Args, params: &[String]) -> bool {
    fn names(toks: &[TokenTree], params: &[String]) -> bool {
        (0..toks.len()).any(|i| match &toks[i] {
            TokenTree::Ident(id) => {
                !params.contains(&id.to_string())
                    && !is_group(toks.get(i + 1), Delimiter::Parenthesis)
            }
            TokenTree::Group(g) => names(&g.stream().into_iter().collect::<Vec<_>>(), params),
            _ => false,
        })
    }
    args.equations
        .iter()
        .any(|eq| eq.lhs.as_deref().is_some_and(|lhs| names(lhs, params)) || names(&eq.rhs, params))
}

/// An operation of an equation: the trait that states it and the alias of
/// its result, both in `entype::algebra`.
#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Max,
    Min,
}

impl Op {
    /// The trait, the alias of the result, and the associated type of the
    /// result that an equation's bound binds: `Output`, of the operator's
    /// `core::ops` trait, which `NatAdd`, `NatSub` and `NatMul` have as a
    /// supertrait, and `Out` for `max` and `min`.
    fn names(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Op::Add => ("NatAdd", "Sum", "Output"),
            Op::Sub => ("NatSub", "Diff", "Output"),
            Op::Mul => ("NatMul", "Prod", "Output"),
            Op::Max => ("NatMax", "Max", "Out"),
            Op::Min => ("NatMin", "Min", "Out"),
        }
    }
}

/// The right side of an equation, or an expression, read.
enum Term {
    /// A type parameter of the item.
    Param(Ident),
    /// A label of the function, by the name `entype!(NAME @ ..)` gives it.
    Label(Ident, FoundLabel),
    /// An integer literal, a static number.
    Lit(TokenTree),
    /// `left op right`, or `max(left, right)` / `min(left, right)`, with the
    /// span of the operator, or of `max` / `min`.
    Op(Box<Term>, Op, Span, Box<Term>),
}

const EQ_SHAPE: &str = "an equation of `#[entype]` is a type parameter, `=`, and an expression \
    of type parameters, integers, `+`, `-`, `*`, parentheses, `max(..)` and `min(..)`, as \
    `A = B + 2 * C`";

const EXPR_SHAPE: &str = "an expression of `#[entype]` is made of type parameters, integers, \
    `+`, `-`, `*`, parentheses, `max(..)` and `min(..)`, and on a function the names of its \
    labels, as `A + 2 * B` or `N + A1`";

/// What an equation or an expression of `#[entype]` is read against: the
/// item's type parameters, a function's labels, what to call the item in
/// errors, and the message for a side that is not an expression.
struct EqCtx<'a> {
    params: &'a [String],
    /// The labels of a function; `None` for an item with no body.
    labels: Option<&'a LabelNames>,
    /// `function`, `struct`, `enum`, `union` or `` `impl` block ``.
    what: &'a str,
    shape: &'static str,
}

/// Reads the equation's right side `toks`, a sum of products, whose names
/// must be in `ctx.params` or `ctx.labels`; or the error, at the user's token.
fn read_sum(toks: &[TokenTree], ctx: &EqCtx, at: Span) -> Result<Term, TokenStream> {
    // Split at the `+` and `-` outside groups, left to right: each term with
    // the operator before it and that operator's span.
    let mut terms = Vec::new();
    let (mut start, mut op) = (0, None);
    for (k, tt) in toks.iter().enumerate() {
        if let TokenTree::Punct(p) = tt
            && matches!(p.as_char(), '+' | '-')
        {
            terms.push((op, &toks[start..k]));
            let add = p.as_char() == '+';
            op = Some((if add { Op::Add } else { Op::Sub }, p.span()));
            start = k + 1;
        }
    }
    terms.push((op, &toks[start..]));
    let mut sum: Option<Term> = None;
    for (op, toks) in terms {
        if toks.is_empty() {
            return Err(error(at, ctx.shape));
        }
        let term = read_product(toks, ctx)?;
        sum = Some(match (sum, op) {
            (None, _) => term,
            (Some(left), Some((op, span))) => Term::Op(Box::new(left), op, span, Box::new(term)),
            (Some(_), None) => unreachable!("every term after the first follows an operator"),
        });
    }
    sum.ok_or_else(|| error(at, ctx.shape))
}

/// Reads a product, `toks` split at its `*`s.
fn read_product(toks: &[TokenTree], ctx: &EqCtx) -> Result<Term, TokenStream> {
    let mut product: Option<Term> = None;
    // The `*` before each factor after the first.
    let mut stars = toks.iter().filter(|tt| is_punct(Some(tt), '*'));
    for factor in toks.split(|tt| is_punct(Some(tt), '*')) {
        let at = toks[0].span();
        if factor.is_empty() {
            return Err(error(at, ctx.shape));
        }
        let factor = read_factor(factor, ctx)?;
        product = Some(match product {
            None => factor,
            Some(left) => {
                let span = stars.next().map_or(at, TokenTree::span);
                Term::Op(Box::new(left), Op::Mul, span, Box::new(factor))
            }
        });
    }
    product.ok_or_else(|| error(toks[0].span(), ctx.shape))
}

/// Reads one factor: a type parameter, a label's name, an integer, a
/// parenthesized expression, or `max(..)` / `min(..)` of two. A name of a
/// label with an error of its own (see `LabelNames::refused`) is an error
/// with no message.
fn read_factor(toks: &[TokenTree], ctx: &EqCtx) -> Result<Term, TokenStream> {
    match toks {
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::None => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            // Empty, as a `$v:vis` of a `macro_rules!` that matched nothing.
            if inner.is_empty() {
                return Err(error(g.span(), ctx.shape));
            }
            // One operand, as in parentheses: `$e * 2` with `$e` = `B + C`
            // is `(B + C) * 2`.
            read_sum(&inner, ctx, g.span())
        }
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis => {
            read_sum(&g.stream().into_iter().collect::<Vec<_>>(), ctx, g.span())
        }
        [lit @ TokenTree::Literal(l)] if parse_id(&l.to_string()).is_some() => {
            Ok(Term::Lit(lit.clone()))
        }
        [TokenTree::Ident(name)] => {
            let s = name.to_string();
            if ctx.params.contains(&s) {
                return Ok(Term::Param(name.clone()));
            }
            let what = ctx.what;
            let Some(labels) = ctx.labels else {
                let msg = format!(
                    "`{name}` is not a type parameter of this {what}: an equation or an \
                     expression of `#[entype]` relates the {what}'s type parameters"
                );
                return Err(error(name.span(), &msg));
            };
            if let Some(label) = labels.found.iter().find(|l| l.name == s) {
                return Ok(Term::Label(name.clone(), label.clone()));
            }
            if labels.refused.contains(&s) {
                return Err(TokenStream::new());
            }
            let msg = format!(
                "`{name}` is neither a type parameter of this function nor the name of one of \
                 its labels: an expression of `#[entype]` relates the function's type parameters \
                 and labels, and a label gets its name where `entype!` makes it, as \
                 `entype!({name} @ v)`"
            );
            Err(error(name.span(), &msg))
        }
        [TokenTree::Ident(f), TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis => {
            let op = match f.to_string().as_str() {
                "max" => Op::Max,
                "min" => Op::Min,
                other => {
                    let msg = format!(
                        "`{other}(..)` is not a function of an equation of `#[entype]`: they are \
                         `max(..)` and `min(..)`"
                    );
                    return Err(error(f.span(), &msg));
                }
            };
            let args = split_commas(g.stream());
            if args.len() != 2 {
                let msg = format!("`{f}(..)` takes two arguments, as `{f}(A, B)`");
                return Err(error(g.span(), &msg));
            }
            let left = read_sum(&args[0], ctx, g.span())?;
            let right = read_sum(&args[1], ctx, g.span())?;
            Ok(Term::Op(Box::new(left), op, f.span(), Box::new(right)))
        }
        _ => {
            // An operator other than `+`, `-` and `*`, or something else.
            let other = toks.iter().find_map(|tt| match tt {
                TokenTree::Punct(p) if "/%&|^<>!".contains(p.as_char()) => Some(p),
                _ => None,
            });
            Err(match other {
                Some(p) => {
                    let msg = format!(
                        "`{}` is not an operator of an equation of `#[entype]`: they are `+`, `-` \
                         and `*`, with `max(..)` and `min(..)`",
                        p.as_char()
                    );
                    error(p.span(), &msg)
                }
                None => error(toks[0].span(), ctx.shape),
            })
        }
    }
}

/// The operations that equations name, for `term_type`: each equation's
/// right side, by `term_key`, with its left side, and the left side of the
/// equation being read, if any.
///
/// `#[entype(A = B + C, D = (B + C) * 2)]` writes `D`'s bound on `A`, as
/// `A: NatMul<U2, Output = D>`, not on `Sum<B, C>`: rustc works the second
/// out to `A` through the first equation's bound, and then fails to find the
/// bounds that `NatMul` implies, which it worked out against the bounds as
/// written, on `Sum<B, C>`.
struct Names<'a> {
    named: &'a [(String, Ident)],
    own: Option<Ident>,
}

/// `term` as text, the same for two terms that are the same expression.
fn term_key(term: &Term) -> String {
    match term {
        Term::Param(name) => name.to_string(),
        Term::Label(name, _) => name.to_string(),
        Term::Lit(lit) => {
            parse_id(&lit.to_string()).map_or_else(|| lit.to_string(), |n| n.to_string())
        }
        Term::Op(left, op, _, right) => {
            let (tr, _, _) = op.names();
            format!("{tr}({}, {})", term_key(left), term_key(right))
        }
    }
}

/// The type of `term`, the depths of the blocks of the labels it names, and
/// whether it names a type parameter; its predicates are pushed to `preds`.
/// Each operation that names a type parameter is one, `L: NatAdd<R>`, with
/// `Output = A` (`Out = A` for `max` and `min`) at the root when `out` is
/// `A`, and with `for<..>` in front over the lifetimes of the blocks of the
/// labels it names, so that it holds for every run of those blocks. An
/// operation of labels and integers alone needs none of its own: the crate's
/// impls give it. Its type is spelled out (see `Polynomial`), and an
/// operation an equation names is that equation's type parameter (see
/// `Names`).
///
/// The bound, `NatAdd<R>`, is at the operator, so that rustc's "required by
/// this bound" underlines that operator in the attribute rather than the
/// whole attribute. The bound with `Output = A` runs from `A` to `end`, the
/// equation's last token, so that it underlines the equation: rustc spans a
/// bound from its first token to its last, and `Output = A` from `Output` to
/// `A`.
/// `L` stays at the attribute (see `generated`).
///
/// A type parameter that is `L` of such a bound goes to `lefts`: the bound
/// makes it a number, as `Nat` is a supertrait of each operation's trait, so
/// it needs no `L: Nat` of its own. `R` does: a bound on a trait's parameter
/// is a condition, which rustc does not assume.
fn term_type(
    term: &Term,
    out: Option<(&Ident, Span)>,
    names: &Names,
    krate: &TokenStream,
    preds: &mut Vec<TokenStream>,
    lefts: &mut Vec<String>,
) -> (TokenStream, Vec<usize>, bool) {
    // An operation that an equation names, as `B + C` for `A = B + C`, is that
    // type parameter, but at the root of its own equation.
    if let (Term::Op(..), None) = (term, out) {
        let key = term_key(term);
        if let Some((_, name)) = names
            .named
            .iter()
            .find(|(k, n)| *k == key && Some(n) != names.own.as_ref())
        {
            let name = generated(name);
            return (quote!(#name), Vec::new(), true);
        }
    }
    match term {
        Term::Param(name) => {
            let name = generated(name);
            (quote!(#name), Vec::new(), true)
        }
        Term::Label(_, label) => (label.ty.clone(), vec![label.depth], false),
        Term::Lit(lit) => {
            let ty = number_type(parse_id(&lit.to_string()).unwrap_or_default(), krate);
            (ty, Vec::new(), false)
        }
        Term::Op(left, op, span, right) => {
            let (l, mut depths, l_param) = term_type(left, None, names, krate, preds, lefts);
            let (r, r_depths, r_param) = term_type(right, None, names, krate, preds, lefts);
            for d in r_depths {
                if !depths.contains(&d) {
                    depths.push(d);
                }
            }
            depths.sort_unstable();
            let (tr, alias, out_name) = op.names();
            let (tr, alias) = (Ident::new(tr, *span), Ident::new(alias, Span::call_site()));
            let param = l_param || r_param;
            // An operation of labels and integers alone is spelled in the
            // normal form, not through `Sum<..>` and the like: see
            // `Polynomial`.
            let spelled = (!param)
                .then(|| Polynomial::of(term))
                .flatten()
                .map(|p| p.spell(&term_contexts(term), krate));
            if param || out.is_some() {
                let bound = match out {
                    Some((a, end)) => {
                        let start = a.span();
                        let k = respan(krate, start);
                        let name = Ident::new(out_name, end);
                        let mut close = Punct::new('>', Spacing::Alone);
                        close.set_span(end);
                        quote_spanned!(start => #k::algebra::#tr<#r, #name = #a #close)
                    }
                    None => {
                        let k = respan(krate, *span);
                        quote_spanned!(*span => #k::algebra::#tr<#r>)
                    }
                };
                preds.push(with_lifetimes(quote!(#l: #bound), &depths));
                if let Some(name) = plain_param(left, names) {
                    lefts.push(name);
                }
            }
            let ty = spelled.unwrap_or_else(|| quote!(#krate::algebra::#alias<#l, #r>));
            (ty, depths, param)
        }
    }
}

/// The type parameter that `term` is, as `term_type` spells it, if it is
/// one: a type parameter, or an operation that an equation names.
fn plain_param(term: &Term, names: &Names) -> Option<String> {
    match term {
        Term::Param(name) => Some(name.to_string()),
        Term::Op(..) => {
            let key = term_key(term);
            names
                .named
                .iter()
                .find(|(k, n)| *k == key && Some(n) != names.own.as_ref())
                .map(|(_, n)| n.to_string())
        }
        Term::Label(..) | Term::Lit(_) => None,
    }
}

/// The context of each depth whose labels `term` names, `Ctx<'h, KEY>`.
fn term_contexts(term: &Term) -> std::collections::BTreeMap<usize, TokenStream> {
    let mut out = std::collections::BTreeMap::new();
    fn walk(term: &Term, out: &mut std::collections::BTreeMap<usize, TokenStream>) {
        match term {
            Term::Label(_, label) => {
                out.insert(label.depth, label.ctx.clone());
            }
            Term::Param(_) | Term::Lit(_) => {}
            Term::Op(left, _, _, right) => {
                walk(left, out);
                walk(right, out);
            }
        }
    }
    walk(term, &mut out);
    out
}

/// A polynomial in the labels of a function with natural coefficients: the
/// value of an expression of labels and integers alone, as `K + K` or
/// `2 * A * B` in `N + 2 * A * B`. Each monomial is its labels, as `(depth,
/// slot)`, sorted, a label as often as its power; the constant has none.
///
/// `#[entype]` writes such an expression in a bound as the type the
/// arithmetic gives, spelled out (`spell`), not as `Sum<A, A>` and the
/// like: rustc works out the bounds that `NatAdd` implies (`N + R` is a
/// number) against the bounds as written, so a bound `N: NatAdd<R>` whose
/// `R` is a projection still to be worked out fails, as `N: NatAdd<Sum<A,
/// A>>` would.
#[derive(Clone, PartialEq)]
struct Polynomial(std::collections::BTreeMap<Vec<(usize, usize)>, u64>);

impl Polynomial {
    fn constant(n: u64) -> Polynomial {
        let mut terms = std::collections::BTreeMap::new();
        if n > 0 {
            terms.insert(Vec::new(), n);
        }
        Polynomial(terms)
    }

    /// The value of `term`, if it is of labels and integers alone, and the
    /// arithmetic defines it: a difference only where the right side is at
    /// most the left in every term, `max` and `min` only where one side is
    /// at least the other in every term, and no coefficient past `u64`. Else
    /// `None`, and the bound names the operation by its alias, for the
    /// crate's own error.
    fn of(term: &Term) -> Option<Polynomial> {
        match term {
            Term::Param(_) => None,
            Term::Lit(lit) => parse_id(&lit.to_string()).map(Polynomial::constant),
            Term::Label(_, label) => {
                let mut terms = std::collections::BTreeMap::new();
                terms.insert(vec![(label.depth, label.slot)], 1);
                Some(Polynomial(terms))
            }
            Term::Op(left, op, _, right) => {
                let (a, b) = (Polynomial::of(left)?, Polynomial::of(right)?);
                match op {
                    Op::Add => a.add(&b),
                    Op::Mul => a.mul(&b),
                    Op::Sub => a.sub(&b),
                    Op::Max => match a.dominates(&b) {
                        Some(true) => Some(a),
                        Some(false) => Some(b),
                        None => None,
                    },
                    Op::Min => match a.dominates(&b) {
                        Some(true) => Some(b),
                        Some(false) => Some(a),
                        None => None,
                    },
                }
            }
        }
    }

    fn add(&self, other: &Polynomial) -> Option<Polynomial> {
        let mut terms = self.0.clone();
        for (m, c) in &other.0 {
            let e = terms.entry(m.clone()).or_insert(0);
            *e = e.checked_add(*c)?;
        }
        Some(Polynomial(terms))
    }

    fn mul(&self, other: &Polynomial) -> Option<Polynomial> {
        let mut out = Polynomial::constant(0);
        for (ma, ca) in &self.0 {
            for (mb, cb) in &other.0 {
                let mut m: Vec<(usize, usize)> = ma.iter().chain(mb).copied().collect();
                m.sort_unstable();
                let e = out.0.entry(m).or_insert(0);
                *e = e.checked_add(ca.checked_mul(*cb)?)?;
            }
        }
        Some(out)
    }

    /// `self - other`, if `other` is at most `self` in every term.
    fn sub(&self, other: &Polynomial) -> Option<Polynomial> {
        let mut terms = self.0.clone();
        for (m, c) in &other.0 {
            let e = terms.get_mut(m)?;
            *e = e.checked_sub(*c)?;
            if *e == 0 {
                terms.remove(m);
            }
        }
        Some(Polynomial(terms))
    }

    /// Whether `self` is at least `other` in every term (`Some(true)`), at
    /// most (`Some(false)`), or neither (`None`), as the crate's comparison
    /// of normal forms decides it: a label may hold zero, so only terms
    /// compare.
    fn dominates(&self, other: &Polynomial) -> Option<bool> {
        let get = |p: &Polynomial, m: &Vec<(usize, usize)>| p.0.get(m).copied().unwrap_or(0);
        let monomials = self.0.keys().chain(other.0.keys());
        let (mut ge, mut le) = (true, true);
        for m in monomials {
            let (a, b) = (get(self, m), get(other, m));
            ge &= a >= b;
            le &= a <= b;
        }
        if ge {
            Some(true)
        } else if le {
            Some(false)
        } else {
            None
        }
    }

    /// The number type of this polynomial, as the crate's arithmetic gives
    /// it (see `entype::poly::Poly`): a static number when no label is left,
    /// else a `Poly` of the context of the deepest label, `ctxs[depth]`,
    /// whose form lists the constant, then a block per degree. A block of
    /// degree `d` from label `b` has a slot per label `b + k`, which holds
    /// the block of degree `d - 1` from that label; a block of degree 0 is a
    /// coefficient, a number of the lower contexts in its own type. A zero
    /// coefficient is `Z`, an empty block `CNil`, and a block ends at its
    /// last entry that is not one.
    fn spell(
        &self,
        ctxs: &std::collections::BTreeMap<usize, TokenStream>,
        krate: &TokenStream,
    ) -> TokenStream {
        let Some(depth) = self.0.keys().flatten().map(|(d, _)| *d).max() else {
            return number_type(self.0.get(&Vec::new()).copied().unwrap_or(0), krate);
        };
        // The terms by their labels of `depth`, with the rest as coefficient.
        let mut by_degree: Vec<Vec<(Vec<usize>, Polynomial)>> = Vec::new();
        for (m, c) in &self.0 {
            let slots: Vec<usize> = m.iter().filter(|l| l.0 == depth).map(|l| l.1).collect();
            let rest: Vec<(usize, usize)> = m.iter().filter(|l| l.0 != depth).copied().collect();
            if by_degree.len() <= slots.len() {
                by_degree.resize(slots.len() + 1, Vec::new());
            }
            let group = &mut by_degree[slots.len()];
            let at = match group.iter().position(|(s, _)| *s == slots) {
                Some(at) => at,
                None => {
                    group.push((slots, Polynomial::constant(0)));
                    group.len() - 1
                }
            };
            group[at].1.0.insert(rest, *c);
        }
        let entries: Vec<TokenStream> = by_degree
            .iter()
            .enumerate()
            .map(|(degree, terms)| Polynomial::block(degree, 0, terms, ctxs, krate))
            .collect();
        let ctx = &ctxs[&depth];
        let form = list(&entries, krate);
        quote!(#krate::poly::Poly<#ctx, #form>)
    }

    /// The block of degree `degree` from label `base` of the terms `terms`,
    /// each its slots, sorted, and its coefficient.
    fn block(
        degree: usize,
        base: usize,
        terms: &[(Vec<usize>, Polynomial)],
        ctxs: &std::collections::BTreeMap<usize, TokenStream>,
        krate: &TokenStream,
    ) -> TokenStream {
        if degree == 0 {
            return match terms.first() {
                Some((_, c)) => c.spell(ctxs, krate),
                None => number_type(0, krate),
            };
        }
        let Some(last) = terms.iter().map(|(s, _)| s[0]).max() else {
            return list(&[], krate);
        };
        let entries: Vec<TokenStream> = (base..=last)
            .map(|slot| {
                let rest: Vec<(Vec<usize>, Polynomial)> = terms
                    .iter()
                    .filter(|(s, _)| s[0] == slot)
                    .map(|(s, c)| (s[1..].to_vec(), c.clone()))
                    .collect();
                Polynomial::block(degree - 1, slot, &rest, ctxs, krate)
            })
            .collect();
        list(&entries, krate)
    }
}

/// The list of `entries`: `CCons<e0, CCons<e1, .. CNil>>`.
fn list(entries: &[TokenStream], krate: &TokenStream) -> TokenStream {
    let p = quote!(#krate::nat::__private);
    entries
        .iter()
        .rev()
        .fold(quote!(#p::CNil), |tail, e| quote!(#p::CCons<#e, #tail>))
}

/// The static number `n` as its digits, `Dk<..>` around `Z`, `8 * N + k` for
/// `Dk<N>`, as `Static!(n)` writes it: a where-predicate that holds a
/// projection rustc can work out, as `Sum<U1, U2>`, is not matched against
/// the type it normalizes to, so the predicates built on it would fail.
fn number_type(n: u64, krate: &TokenStream) -> TokenStream {
    numbers::digits_type(&numbers::Octal::from_u128(n.into()), krate)
}

/// The type parameters' names among the generic parameters `toks`: not
/// lifetimes or constants.
fn type_param_names(toks: &[TokenTree]) -> Vec<String> {
    split_commas(toks.iter().cloned().collect())
        .iter()
        .filter_map(|p| match p.as_slice() {
            [TokenTree::Ident(n), ..] if n != "const" => Some(n.to_string()),
            _ => None,
        })
        .collect()
}

/// The names of the type parameters in `term`, in order, each once.
fn term_params(term: &Term, out: &mut Vec<Ident>) {
    match term {
        Term::Param(name) => {
            if !out.iter().any(|n| n == name) {
                out.push(name.clone());
            }
        }
        Term::Label(..) | Term::Lit(_) => {}
        Term::Op(left, _, _, right) => {
            term_params(left, out);
            term_params(right, out);
        }
    }
}

/// The labels `term` names, in order, as written, with their blocks.
fn term_labels<'a>(term: &'a Term, out: &mut Vec<(&'a Ident, &'a [usize])>) {
    match term {
        Term::Label(name, label) => out.push((name, &label.blocks)),
        Term::Param(_) | Term::Lit(_) => {}
        Term::Op(left, _, _, right) => {
            term_labels(left, out);
            term_labels(right, out);
        }
    }
}

/// An error at the second of two labels in `labels` whose blocks are side by
/// side, if two are: neither block is in the other, so the labels never meet.
fn labels_apart(labels: &[(&Ident, &[usize])]) -> Option<TokenStream> {
    for (k, (b, b_blocks)) in labels.iter().enumerate() {
        for (a, a_blocks) in &labels[..k] {
            if !a_blocks.starts_with(b_blocks) && !b_blocks.starts_with(a_blocks) {
                let msg = format!(
                    "`{a}` and `{b}` are labels of two blocks side by side, so they never \
                     meet: neither outlives its block"
                );
                return Some(error(b.span(), &msg));
            }
        }
    }
    None
}

/// The type parameter `name` as a predicate the attribute writes names it: at
/// the attribute, where the predicate starts. At the user's token, clippy's
/// `multiple_bound_locations` would read the predicate as one the user
/// wrote, and warn of `<N: Nat>` with a predicate on `N`.
fn generated(name: &Ident) -> Ident {
    Ident::new(&name.to_string(), Span::call_site())
}

/// `stream` with each token at `span`, but `$crate`, whose span says which
/// crate it names: the crate's path in a bound placed at the user's token.
fn respan(stream: &TokenStream, span: Span) -> TokenStream {
    stream
        .clone()
        .into_iter()
        .map(|tt| match tt {
            TokenTree::Group(g) => {
                let mut group = Group::new(g.delimiter(), respan(&g.stream(), span));
                group.set_span(span);
                TokenTree::Group(group)
            }
            TokenTree::Ident(ref id) if id == "$crate" => tt,
            mut tt => {
                tt.set_span(span);
                tt
            }
        })
        .collect()
}

/// `compile_error!(msg);` from `start` to `end`: rustc underlines all the
/// tokens between.
fn error_between(start: Span, end: Span, msg: &str) -> TokenStream {
    let call = error_call(start, end, msg, Delimiter::Parenthesis);
    quote_spanned!(end => #call;)
}

/// The where-predicates the `equations` of an item with the type parameters
/// `params` and, for a function, the labels `labels` state, and an error for
/// each equation that is wrong, which is then left out: `A = B + C` is
/// `A: Nat`, `B: Nat`, `C: Nat` and `B: NatAdd<C, Output = A>`; each operation
/// of a longer right side is a predicate of its own, on the types of its
/// operands. An expression alone, `A + B`, is the same with no `Output`; a type
/// parameter alone, `A`, is `A: Nat`. An expression may name labels too, as
/// `N + A1`, for which `term_type` writes `for<..>` in front of each predicate;
/// an equation may not. Each predicate is written once. `what` names the item
/// in errors.
fn equation_predicates(
    equations: &[Equation],
    params: &[String],
    labels: Option<&LabelNames>,
    what: &str,
    krate: &TokenStream,
) -> (Vec<TokenStream>, Vec<TokenStream>) {
    let (mut numbers, mut ops, mut errors) = (Vec::new(), Vec::new(), Vec::new());
    let mut lefts = Vec::new();
    let is_label = |a: &Ident| {
        let s = a.to_string();
        labels.is_some_and(|l| l.found.iter().any(|f| f.name == s) || l.refused.contains(&s))
    };
    // The operations the equations name (see `Names`), read once more below
    // with their errors.
    let equation_names: Vec<(String, Ident)> = equations
        .iter()
        .filter_map(|eq| {
            let lhs_toks = unwrap_none(eq.lhs.as_ref()?);
            let [TokenTree::Ident(lhs)] = lhs_toks.as_slice() else {
                return None;
            };
            if !params.contains(&lhs.to_string()) {
                return None;
            }
            let ctx = EqCtx {
                params,
                labels,
                what,
                shape: EQ_SHAPE,
            };
            let term = read_sum(&eq.rhs, &ctx, eq.eq).ok()?;
            let mut named = Vec::new();
            term_labels(&term, &mut named);
            (matches!(term, Term::Op(..)) && named.is_empty())
                .then(|| (term_key(&term), lhs.clone()))
        })
        .collect();
    for eq in equations {
        let Some(lhs) = &eq.lhs else {
            // An expression alone.
            let ctx = EqCtx {
                params,
                labels,
                what,
                shape: EXPR_SHAPE,
            };
            let rhs = unwrap_none(&eq.rhs);
            match rhs.as_slice() {
                // A lowercase name that is no type parameter or label is more
                // likely an argument misspelled, as `rootkey`, than an
                // expression.
                [TokenTree::Ident(a)]
                    if !params.contains(&a.to_string())
                        && !is_label(a)
                        && a.to_string().starts_with(|c: char| c.is_lowercase()) =>
                {
                    errors.push(error(a.span(), ARGS));
                    continue;
                }
                [lit @ TokenTree::Literal(_)] => {
                    let msg = format!(
                        "`{lit}` alone states nothing: an expression of `#[entype]` names type \
                         parameters, as `A + 1`"
                    );
                    errors.push(error(lit.span(), &msg));
                    continue;
                }
                _ => {}
            }
            let term = match read_sum(&rhs, &ctx, eq.eq) {
                Ok(term) => term,
                Err(e) => {
                    errors.push(e);
                    continue;
                }
            };
            let mut names = Vec::new();
            term_params(&term, &mut names);
            let mut named = Vec::new();
            term_labels(&term, &mut named);
            if let Some(e) = labels_apart(&named) {
                errors.push(e);
                continue;
            }
            if names.is_empty() && !named.is_empty() {
                let text: TokenStream = rhs.iter().cloned().collect();
                let msg = format!(
                    "`{text}` names no type parameter, so it states nothing: the function's \
                     body knows how its own labels combine; an expression of `#[entype]` mixes \
                     them with a type parameter, as `N + {}`",
                    named[0].0
                );
                let end = rhs.last().map_or(eq.eq, TokenTree::span);
                errors.push(error_between(rhs[0].span(), end, &msg));
                continue;
            }
            for name in names {
                if !numbers.iter().any(|n: &Ident| n == &name) {
                    numbers.push(name);
                }
            }
            let names = Names {
                named: &equation_names,
                own: None,
            };
            term_type(&term, None, &names, krate, &mut ops, &mut lefts);
            continue;
        };
        let ctx = EqCtx {
            params,
            labels,
            what,
            shape: EQ_SHAPE,
        };
        let lhs = match unwrap_none(lhs).as_slice() {
            [TokenTree::Ident(a)] if params.contains(&a.to_string()) => a.clone(),
            [TokenTree::Ident(a)] if is_label(a) => {
                let msg = format!(
                    "`{a}` names a label: the left side of an equation of `#[entype]` is one of \
                     the function's type parameters, as `A = B + C`"
                );
                errors.push(error(a.span(), &msg));
                continue;
            }
            // A lowercase name that is no type parameter is more likely an
            // argument misspelled, as `key = 1`, than an equation.
            [TokenTree::Ident(a)] if a.to_string().starts_with(|c: char| c.is_lowercase()) => {
                errors.push(error(a.span(), ARGS));
                continue;
            }
            [TokenTree::Ident(a)] => {
                let msg = format!(
                    "`{a}` is not a type parameter of this {what}: the left side of an \
                     equation of `#[entype]` is one of its type parameters, as `A = B + C`"
                );
                errors.push(error(a.span(), &msg));
                continue;
            }
            [] => {
                errors.push(error(eq.eq, EQ_SHAPE));
                continue;
            }
            [first, ..] => {
                let msg = "the left side of an equation of `#[entype]` is one type parameter, \
                    as `A = B + C`";
                errors.push(error(first.span(), msg));
                continue;
            }
        };
        let term = match read_sum(&eq.rhs, &ctx, eq.eq) {
            Ok(term) => term,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        let mut named = Vec::new();
        term_labels(&term, &mut named);
        if let Some((label, _)) = named.first() {
            // `for<'h> N: NatAdd<L<'h>, Output = M>` asks one `M` to be the
            // result for every run of the label's block.
            let text: TokenStream = eq.rhs.iter().cloned().collect();
            let msg = format!(
                "an equation of `#[entype]` cannot name a label, as `{label}` here: a label is \
                 a new number on each run of its block, so in general the result is too, \
                 while a type parameter is one number for the whole call; drop `{lhs} =` and \
                 give the expression alone, as `#[entype({text})]`, whose result is then left \
                 free"
            );
            errors.push(error_between(lhs.span(), eq.eq, &msg));
            continue;
        }
        if !matches!(term, Term::Op(..)) {
            let msg = format!(
                "`{lhs} = ..` has no operation: an equation of `#[entype]` states the result \
                 of `+`, `-`, `*`, `max(..)` or `min(..)`; where two numbers are the same, \
                 use one type parameter, or the static number, for both"
            );
            errors.push(error(eq.rhs[0].span(), &msg));
            continue;
        }
        let mut names = vec![lhs.clone()];
        term_params(&term, &mut names);
        for name in names {
            if !numbers.iter().any(|n: &Ident| n == &name) {
                numbers.push(name);
            }
        }
        let end = eq.rhs.last().map_or(eq.eq, TokenTree::span);
        let names = Names {
            named: &equation_names,
            own: Some(lhs.clone()),
        };
        term_type(
            &term,
            Some((&lhs, end)),
            &names,
            krate,
            &mut ops,
            &mut lefts,
        );
    }
    // A number that is the left operand of an operation's bound is one by
    // that bound (see `term_type`).
    let mut preds: Vec<TokenStream> = numbers
        .iter()
        .filter(|n| !lefts.contains(&n.to_string()))
        .map(|n| {
            let n = generated(n);
            quote!(#n: #krate::nat::Nat)
        })
        .collect();
    // Two expressions that share an operation, as `N + A1` and `N + A1 - A1`
    // do, state it once.
    let mut seen = std::collections::HashSet::new();
    preds.extend(ops.into_iter().filter(|p| seen.insert(p.to_string())));
    (preds, errors)
}

/// The signature `sig` with `preds` added to its where clause, or with a
/// where clause of them when it has none.
fn add_predicates(sig: TokenStream, preds: &[TokenStream]) -> TokenStream {
    if preds.is_empty() {
        return sig;
    }
    let toks: Vec<TokenTree> = sig.into_iter().collect();
    let has_where = sig_parts(&toks).is_some_and(|parts| parts.where_at.is_some());
    if !has_where {
        return quote!(#(#toks)* where #(#preds),*);
    }
    let open = is_punct(toks.last(), ',') || is_ident(toks.last(), "where");
    quote!(#(#toks)* #(if !open) { , } #(#preds),*)
}

/// `#[entype]` with the arguments `attr` on `item`.
fn expand(attr: TokenStream, item: TokenStream) -> TokenStream {
    let (args, errors) = parse_args(attr);
    let expanded = expand_with(&args, item);
    quote!(#(#errors)* #expanded)
}

const ITEMS: &str = "`#[entype]` goes on a function with a body, a struct, an enum, a union or \
    an `impl` block";

/// The keyword of the item `toks` and where it is: `fn`, `struct`, `enum`,
/// `union`, `impl`, or another, after the item's attributes, its visibility
/// and qualifiers such as `unsafe`, `const` (before `fn`) and an ABI, also
/// as a `macro_rules!` passes them in: `$v:vis`, maybe empty, and
/// `$abi:literal`.
fn item_keyword(toks: &[TokenTree]) -> Option<(usize, String)> {
    let mut i = 0;
    while i < toks.len() {
        match &toks[i] {
            TokenTree::Punct(p) if p.as_char() == '#' => i += 2,
            TokenTree::Literal(_) => i += 1,
            TokenTree::Group(g) if g.delimiter() == Delimiter::None => {
                match unwrap_none(&toks[i..=i]).first() {
                    None | Some(TokenTree::Literal(_)) => i += 1,
                    Some(first) if is_ident(Some(first), "pub") => i += 1,
                    Some(_) => return None,
                }
            }
            TokenTree::Ident(id) => {
                let word = id.to_string();
                match word.as_str() {
                    "pub" => {
                        i += 1;
                        if is_group(toks.get(i), Delimiter::Parenthesis) {
                            i += 1;
                        }
                    }
                    "unsafe" | "default" | "async" | "extern" | "safe" => i += 1,
                    // `const fn`, but not a constant `const X: T = ..;`.
                    "const"
                        if matches!(toks.get(i + 1), Some(TokenTree::Ident(n))
                            if ["fn", "unsafe", "async", "extern"]
                                .contains(&n.to_string().as_str())) =>
                    {
                        i += 1
                    }
                    _ => return Some((i, word)),
                }
            }
            _ => return None,
        }
    }
    None
}

/// The index of the `>` that closes the `<` at `toks[lt]`, outside `->`.
fn angle_end(toks: &[TokenTree], lt: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, tt) in toks.iter().enumerate().skip(lt) {
        match tt {
            TokenTree::Punct(p) if p.as_char() == '<' => depth += 1,
            TokenTree::Punct(p) if p.as_char() == '>' && !is_punct(toks.get(i - 1), '-') => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// `#[entype]` on a struct, an enum, a union or an `impl` block, `toks`, whose
/// keyword `kw` is at `toks[at]`: its equations and expressions become
/// predicates of the item's where clause. Its body, fields or items, stays
/// as it is: the methods of an `impl` block have `#[entype]` of their own.
fn expand_item(args: &Args, toks: Vec<TokenTree>, at: usize, kw: &str) -> TokenStream {
    let what = if kw == "impl" { "`impl` block" } else { kw };
    let mut errors = Vec::new();
    for (span, arg) in [(args.id_at, "id"), (args.root_key_at, "root_key")] {
        if let Some(span) = span {
            let msg = format!(
                "`{arg}` applies only to a function: it chooses the key of the function's \
                 labels, and a {what} has none"
            );
            errors.push(error(span, &msg));
        }
    }
    if args.equations.is_empty() {
        let msg = format!(
            "`#[entype]` on a {what} states equations or expressions of its type parameters, as \
             `#[entype(N = M + 1)]` or `#[entype(N + 1)]`; with none, it has nothing to do"
        );
        errors.push(error(Span::call_site(), &msg));
        return quote!(#(#errors)* #(#toks)*);
    }
    // The generic parameters: after the name, or after `impl`.
    let lt = if kw == "impl" { at + 1 } else { at + 2 };
    let params = if is_punct(toks.get(lt), '<') {
        angle_end(&toks, lt)
            .map(|gt| type_param_names(&toks[lt + 1..gt]))
            .unwrap_or_default()
    } else {
        Vec::new()
    };
    let (preds, eq_errors) = equation_predicates(&args.equations, &params, None, what, &args.krate);
    errors.extend(eq_errors);
    // The where clause goes before the body in braces, or before the `;` of
    // a tuple or unit struct, after its fields.
    let last = toks.len().saturating_sub(1);
    let ends = matches!(toks.last(), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace)
        || is_punct(toks.last(), ';');
    if preds.is_empty() || !ends {
        return quote!(#(#errors)* #(#toks)*);
    }
    let (head, tail) = toks.split_at(last);
    let has_where = head[at..].iter().any(|t| is_ident(Some(t), "where"));
    let open = is_punct(head.last(), ',') || is_ident(head.last(), "where");
    quote! {
        #(#errors)*
        #(#head)*
        #(if !has_where) { where }
        #(if has_where && !open) { , }
        #(#preds),*
        #(#tail)*
    }
}

/// `#[entype]` with the arguments `args` on `item`.
fn expand_with(args: &Args, item: TokenStream) -> TokenStream {
    let mut toks: Vec<TokenTree> = item.clone().into_iter().collect();
    match item_keyword(&toks) {
        Some((at, kw)) if matches!(kw.as_str(), "struct" | "enum" | "union" | "impl") => {
            return expand_item(args, toks, at, &kw);
        }
        Some((_, kw)) if kw == "fn" => {}
        _ => {
            let error = error(Span::call_site(), ITEMS);
            return quote!(#error #item);
        }
    }
    // The body, also as `$b:block` passes it in.
    let body = toks.pop().map(|last| unwrap_none(&[last]));
    let body = match body.as_deref() {
        Some([TokenTree::Group(g)])
            if g.delimiter() == Delimiter::Brace
                && toks.iter().any(|t| is_ident(Some(t), "fn")) =>
        {
            g.clone()
        }
        _ => {
            let error = error(Span::call_site(), ITEMS);
            return quote!(#error #item);
        }
    };
    // A function's labels can meet another function's only when they come in
    // through a parameter. So a function whose parameters all have primitive
    // types, which hold no labels, and whose arguments name no label of its
    // own, shares the one `root_key()`: the goals of such bodies are the same
    // types in every function, which rustc proves once. Every other function
    // gets the key of its place, which differs from every other function's,
    // so its labels combine with those of any caller. The parameters' types
    // and the arguments decide only which kind of key, never the key itself.
    // `root_key` and `id` choose the key without looking at either.
    let sig: TokenStream = toks.iter().cloned().collect();
    set_suffix(&sig);
    let parts = sig_parts(&toks);
    let generics = parts.as_ref().and_then(|parts| parts.generics);
    let params = generics
        .map(|(lt, gt)| type_param_names(&toks[lt + 1..gt]))
        .unwrap_or_default();
    let generic = generics
        .map(|(lt, gt)| generic_names(&toks[lt + 1..gt]))
        .unwrap_or_default();
    let named = args_name_labels(args, &params);
    let krate = &args.krate;
    let key = if args.root_key {
        root_key(krate)
    } else if let Some(id) = args.id {
        key_type(&id_digits(id), krate)
    } else if !named && parameters_are_primitive(&toks) {
        root_key(krate)
    } else {
        site_key(krate)
    };
    let keys = Keys::new(key, krate.clone());
    let mut ex = Expander {
        keys,
        late: Vec::new(),
        labels: Vec::new(),
        blocks: Vec::new(),
        next_block: 0,
        binds: false,
    };
    // `entype!(3)` is the static number, not a label: it is written out
    // first, so that the rest sees only the labels.
    let body_stream = static_literals(body.stream(), krate);
    let stream = ex.block(body_stream.clone(), 0).unwrap_or(body_stream);
    // A `const fn` cannot call what makes a label: an error at `const`, and
    // the function without it, so that its body adds no errors of its own. A
    // `const fn` that binds no label stays as it is.
    let mut const_error = None;
    let fn_at = toks.iter().position(|t| is_ident(Some(t), "fn"));
    let const_at = fn_at.and_then(|f| toks[..f].iter().position(|t| is_ident(Some(t), "const")));
    if let Some(k) = const_at.filter(|_| ex.binds) {
        const_error = Some(error(toks[k].span(), IN_CONST_FN));
        toks.remove(k);
    }
    // Equations and expressions, `#[entype(A = B + C, N + A1)]`, now that the
    // body says which labels the names are: predicates added to the where
    // clause last.
    let (labels, label_errors) = label_names(&ex.labels, &generic, &mut ex.keys);
    let (eq_preds, eq_errors) =
        equation_predicates(&args.equations, &params, Some(&labels), "function", krate);
    let stream = if ex.late.is_empty() {
        stream
    } else {
        let toks: Vec<TokenTree> = stream.into_iter().collect();
        let (attrs, rest) = toks.split_at(inner_attributes(&toks));
        let late = &ex.late;
        quote!(#(#attrs)* #(#late)* #(#rest)*)
    };
    let sig = add_predicates(toks.into_iter().collect(), &eq_preds);
    let new_body = quote_spanned!(body.span() => { #stream });
    quote!(#const_error #(#label_errors)* #(#eq_errors)* #sig #new_body)
}

/// `toks`, with each `entype!(LIT)`, whose argument is an integer literal
/// with no suffix or `usize`, written as that static number's value. It is
/// no label: it takes no slot and makes no context, so it may stand anywhere,
/// also where a label may not. `entype!(NAME @ LIT)` stays a label.
fn static_literals(toks: TokenStream, krate: &TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = toks.into_iter().collect();
    let mut out = Vec::with_capacity(toks.len());
    let mut i = 0;
    while i < toks.len() {
        if let Some(n) = static_call(&toks, i) {
            let ty = numbers::digits_type(&n, krate);
            let span = toks[i].span();
            out.extend(quote_spanned!(span =>
                <#ty as ::core::default::Default>::default()
            ));
            i += 3;
            continue;
        }
        match &toks[i] {
            TokenTree::Group(g) => {
                let mut inner = Group::new(g.delimiter(), static_literals(g.stream(), krate));
                inner.set_span(g.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other.clone()),
        }
        i += 1;
    }
    out.into_iter().collect()
}

/// The static number of the call `entype!(LIT)` at `toks[i]`, if its
/// argument is an integer literal with no suffix or `usize`.
fn static_call(toks: &[TokenTree], i: usize) -> Option<numbers::Octal> {
    if !is_ident(toks.get(i), "entype") || !is_punct(toks.get(i + 1), '!') {
        return None;
    }
    let Some(TokenTree::Group(g)) = toks.get(i + 2) else {
        return None;
    };
    if g.delimiter() != Delimiter::Parenthesis {
        return None;
    }
    match unwrap_none(&g.stream().into_iter().collect::<Vec<_>>()).as_slice() {
        [TokenTree::Literal(lit)] => numbers::usize_literal(lit),
        _ => None,
    }
}

/// `entype!(v)` without `iter`: binds `v` through `to`, a binder or, with
/// `slot`, a slot, by the type of `v`: a label of a `usize`, or an iterator of
/// exact size with its length as a label. The method lookup picks which, when
/// the code is built (see `scope::__private::Kind`); any other type is an
/// error that says what `entype!` takes. `v` is the value of a `match`, as in
/// `assert_eq!`, so its temporaries live to the end of the statement, as in a
/// call. It is all at the user's `entype`, as in `Expander::bind`, with names
/// that no code of the user's can see.
fn bind_by_kind(
    krate: &TokenStream,
    to: TokenStream,
    slot: bool,
    span: Span,
    value: TokenStream,
) -> TokenStream {
    let s = Span::mixed_site().located_at(span);
    // The call and the value's name have the user's span itself, so that an
    // error about the value's type stands at `entype`, not in the attribute's
    // expansion. Only code that this writes sees the name: the arm holds no
    // code of the user's.
    let v = Ident::new("__entype_value", span);
    let p = quote_spanned!(s => #krate::scope::__private);
    let method = Ident::new(if slot { "bind_slot" } else { "bind" }, span);
    let call = quote_spanned!(span => (&&&#p::kind_of(&#v)).entype_kind().#method(#to, #v));
    quote_spanned! {s=>
        match #value {
            #v => {
                use #p::{AsIter as _, AsNumber as _, AsOther as _};
                #call
            }
        }
    }
}

/// `value`, the iterator of `entype!(iter { .. })`, without its braces when
/// they hold one expression and nothing else. The iterator form needs them
/// around a value that starts with `(` or `[`, but as the only argument of
/// the call the attribute writes, they would get an `unused_braces` warning
/// on older compilers.
fn unbraced(value: TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = value.clone().into_iter().collect();
    let [TokenTree::Group(g)] = toks.as_slice() else {
        return value;
    };
    if g.delimiter() != Delimiter::Brace {
        return value;
    }
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    const STARTS_STATEMENT: &[&str] = &[
        "let",
        "fn",
        "struct",
        "enum",
        "union",
        "use",
        "const",
        "static",
        "impl",
        "mod",
        "trait",
        "type",
        "extern",
        "macro_rules",
        "pub",
        "unsafe",
    ];
    let starts_statement = match inner.first() {
        None => true,
        Some(TokenTree::Punct(p)) => p.as_char() == '#',
        Some(TokenTree::Ident(id)) => STARTS_STATEMENT.contains(&id.to_string().as_str()),
        _ => false,
    };
    if starts_statement || inner.iter().any(|t| is_punct(Some(t), ';')) {
        return value;
    }
    g.stream()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Keys of many places: every kind, indices around each change of
    /// length, local packages and files around each change of length,
    /// hashed files that agree in their low 32 bits.
    fn keys() -> Vec<((FileKey, Place), Vec<u64>)> {
        let mut indices: Vec<u32> = (0..300).collect();
        indices.extend([4375, 4376, 4377, 65535, 65536, u32::MAX]);
        let mut places: Vec<Place> = indices.into_iter().map(Place::Index).collect();
        for line in [1, 7, 8, 63, 64, 100_000] {
            for column in [1, 8, 64] {
                places.push(Place::Position { line, column });
            }
        }
        let numbers = [0, 1, 12, 13, 14, 28, 29, 30, 284, 285, 286, 800, u32::MAX];
        let mut files = Vec::new();
        for package in numbers {
            for file in numbers {
                files.push(FileKey::Local { package, file });
            }
        }
        for hash in [0, 1, 15, 16, 0xffff_ffff, 0x1_0000_0000, u64::MAX] {
            files.push(FileKey::Hashed(hash));
        }
        let mut keys = Vec::new();
        for &file in &files {
            for &place in &places {
                keys.push(((file, place), key_digits(file, place)));
            }
        }
        keys
    }

    /// The low 32 bits of a hashed file: what a key keeps of it.
    fn kept(file: FileKey) -> FileKey {
        match file {
            FileKey::Hashed(hash) => FileKey::Hashed(low32(hash)),
            local => local,
        }
    }

    #[test]
    fn keys_are_digits() {
        for (parts, digits) in keys() {
            assert!(digits.iter().all(|&d| d < 16), "{parts:?}: {digits:?}");
        }
    }

    #[test]
    fn no_key_starts_another() {
        // Sorted, a key that starts another comes right before one it starts,
        // so it is enough to compare neighbours. Equal keys must have equal
        // parts, up to the bits of a hashed file the key keeps.
        let mut keys = keys();
        keys.sort_by(|a, b| a.1.cmp(&b.1));
        for pair in keys.windows(2) {
            let (((fa, pa), da), ((fb, pb), db)) = (&pair[0], &pair[1]);
            if da == db {
                assert_eq!((kept(*fa), pa), (kept(*fb), pb));
            } else {
                assert!(
                    !db.starts_with(da),
                    "{:?} starts {:?}: {da:?}, {db:?}",
                    pair[0].0,
                    pair[1].0
                );
            }
        }
    }

    #[test]
    fn small_numbers_are_short() {
        let file = |package, file| FileKey::Local { package, file };
        let length = |index| key_digits(file(0, 0), Place::Index(index)).len() - 2;
        assert_eq!(length(0), 1);
        assert_eq!(length(7), 1);
        assert_eq!(length(8), 2);
        assert_eq!(length(23), 2);
        assert_eq!(length(24), 3);
        assert_eq!(length(279), 3);
        assert_eq!(length(280), 4);
        assert_eq!(length(4375), 4);
        let file_length = |n| key_digits(file(0, n), Place::Index(0)).len() - 2;
        assert_eq!(file_length(12), 1);
        assert_eq!(file_length(13), 2);
        assert_eq!(file_length(28), 2);
        assert_eq!(file_length(29), 3);
        assert_eq!(file_length(284), 3);
        // From 285 on, a `varint` of the number less 285.
        assert_eq!(file_length(285), 2);
        assert_eq!(file_length(293), 3);
        assert_eq!(key_digits(file(3, 20), Place::Index(5)), [5, 3, 13, 7]);
        assert_eq!(
            key_digits(FileKey::Hashed(0x1234_5678_9abc_def0), Place::Index(2)),
            [12, 2, 9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0]
        );
        assert_eq!(site_digits(None), [NO_PLACE]);
        let ty = key_type(&site_digits(None), &default_krate()).to_string();
        assert_eq!(ty.matches("S15").count(), 1);
    }

    #[test]
    fn ids_have_keys_of_their_own() {
        let places: Vec<Vec<u64>> = keys().into_iter().map(|(_, digits)| digits).collect();
        let mut ids: Vec<u64> = (0..600).collect();
        ids.extend([4095, 4096, u64::from(u32::MAX), u64::MAX]);
        let id_keys: Vec<Vec<u64>> = ids.iter().map(|&id| id_digits(id)).collect();
        for (id, key) in ids.iter().zip(&id_keys) {
            assert!(key.iter().all(|&d| d < 16), "{id}: {key:?}");
            assert!(!places.contains(key), "{id}: {key:?} is a place's key");
            assert_ne!(key, &site_digits(None), "{id}");
        }
        let mut sorted = id_keys.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), id_keys.len(), "two ids share a key");
        assert_eq!(id_digits(5), [15, 5]);
        assert_eq!(id_digits(9), [15, 9, 1]);
    }

    #[test]
    fn literals_of_equations_are_their_digits() {
        let ty = |n| {
            number_type(n, &default_krate())
                .to_string()
                .replace(' ', "")
        };
        assert_eq!(ty(0), "::entype::algebra::Z");
        assert_eq!(ty(7), "::entype::algebra::D7<::entype::algebra::Z>");
        // 100 is 8 * (8 * 1 + 4) + 4: the lowest digit outermost.
        assert_eq!(
            ty(100),
            "::entype::algebra::D4<::entype::algebra::D4<::entype::algebra::D1<::entype::algebra::Z>>>"
        );
    }

    #[test]
    fn ids_are_integer_literals() {
        assert_eq!(parse_id("7"), Some(7));
        assert_eq!(parse_id("1_000"), Some(1000));
        assert_eq!(parse_id("0x2a"), Some(42));
        assert_eq!(parse_id("0x2Au8"), Some(42));
        assert_eq!(parse_id("0o17"), Some(15));
        assert_eq!(parse_id("0b101"), Some(5));
        assert_eq!(parse_id("3usize"), Some(3));
        assert_eq!(parse_id("18446744073709551615"), Some(u64::MAX));
        for bad in [
            "18446744073709551616",
            "1.5",
            "\"7\"",
            "'a'",
            "7f32",
            "0x",
            "u8",
            "-1",
        ] {
            assert_eq!(parse_id(bad), None, "{bad}");
        }
    }
}
