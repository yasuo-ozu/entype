// Sets `cfg(nightly)` when the compiler is a nightly or locally built one. Doc
// builds use it to show the docs-only `const Static<S>` in `nat`, which needs an
// unstable feature (see `src/lib.rs`). Cargo passes the cfg to rustdoc too.
//
// Also writes `const_numbers.rs`, which `src/nat.rs` includes: the static number
// of each length up to `CONST_LIMIT`, for Rust arrays.

use std::env;
use std::path::Path;
use std::process::Command;

/// The longest Rust array that has a static number: as in typenum.
const CONST_LIMIT: usize = 1024;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-env-changed=RUSTC");
    println!("cargo::rustc-check-cfg=cfg(nightly)");

    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = Command::new(rustc)
        .arg("--version")
        .output()
        .map(|out| String::from_utf8_lossy(&out.stdout).into_owned())
        .unwrap_or_default();
    if version.contains("-nightly") || version.contains("-dev") {
        println!("cargo::rustc-cfg=nightly");
    }

    let mut impls = String::new();
    for n in 0..=CONST_LIMIT {
        impls.push_str(&format!(
            "#[doc(hidden)]\nimpl ToStatic for Const<{n}> {{\n    type Output = {};\n}}\n",
            digits(n)
        ));
    }
    let out = env::var_os("OUT_DIR").expect("cargo sets OUT_DIR");
    std::fs::write(Path::new(&out).join("const_numbers.rs"), impls)
        .expect("writes const_numbers.rs");
}

/// `n` as the crate's digit types: base 8, `Dk<..>` around `Z`, the lowest
/// digit outermost.
fn digits(mut n: usize) -> String {
    let mut lowest_first = Vec::new();
    while n > 0 {
        lowest_first.push(n % 8);
        n /= 8;
    }
    let mut ty = String::from("crate::digits::Z");
    for d in lowest_first.iter().rev() {
        ty = format!("crate::digits::D{d}<{ty}>");
    }
    ty
}
