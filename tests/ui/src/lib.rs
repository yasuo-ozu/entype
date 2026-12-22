//! `entype`' compile-failure suite, as a package of its own.
//!
//! The suite is `tests/compile_fail.rs`, `tests/compile_pass.rs` and
//! `tests/warnings.rs`; this library itself is empty.

// Only the suite uses these, but subcrate needs them as normal dependencies.
// Naming them here keeps nightly Cargo's unused-dependency lint quiet without a
// `[lints.cargo]` key, which stable Cargo does not recognise. Not in the suite:
// there they would load this build's `serde` next to the nested build's, which
// has the same crate ID but not the same contents, and rustc rejects the pair.
use entype as _;
use entype_matrix as _;
use serde_json as _;
