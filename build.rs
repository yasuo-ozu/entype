// Sets `cfg(nightly)` when the compiler is a nightly or locally built one. Doc
// builds use it to show the docs-only `const Static<S>` in `nat`, which needs an
// unstable feature (see `src/lib.rs`). Cargo passes the cfg to rustdoc too.

use std::env;
use std::process::Command;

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
}
