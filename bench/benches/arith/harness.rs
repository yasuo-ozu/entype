//! The libraries, built once, and rustc runs on the generated crates.
//!
//! entype and typenum are built with cargo in a generated workspace, as
//! dependencies of a dev build are, with typenum pinned to [`TYPENUM`]. Each
//! generated crate is then compiled by rustc directly, `--emit=metadata` as
//! `cargo check` runs it, against their metadata, so a sample times rustc
//! alone.
//!
//! entype is built with `alloc` only. The `generic` bench also uses a second
//! build of the same libraries, with entype built without any features, from
//! [`Harness::featureless`]. It has its own folder, so the two builds and
//! their crates stay apart.
//!
//! The peak memory of a compile is that rustc process's own maximum resident
//! set, which the kernel reports when the process is reaped with `wait4`.
//! Only Linux is supported: elsewhere the memory columns stay empty, and the
//! run says so once.

use crate::common::{criterion_dir, repo, target_dir};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime};

/// The libraries the generated crates use, as `--extern` names.
pub const LIBS: [&str; 2] = ["entype", "typenum"];

/// The typenum release entype is measured against.
pub const TYPENUM: &str = "1.20.1";

/// The build directory: the libraries, the generated sources and rustc's
/// output.
pub struct Harness {
    rustc: String,
    pub root: PathBuf,
    pub criterion: PathBuf,
    pub started: SystemTime,
    externs: Vec<(String, PathBuf)>,
    built: Mutex<HashSet<String>>,
    /// The crates whose peak memory this run has measured.
    measured: Mutex<HashSet<String>>,
}

static HARNESS: OnceLock<Harness> = OnceLock::new();
static FEATURELESS: OnceLock<Harness> = OnceLock::new();

/// Builds the libraries in the workspace `libs` with cargo's dev profile and
/// returns, for each, its `--extern` name and metadata file.
fn build_libraries(libs: &std::path::Path) -> Vec<(String, PathBuf)> {
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let out = Command::new(cargo)
        .args(["build", "--message-format=json"])
        .current_dir(libs)
        .env("CARGO_TARGET_DIR", libs.join("target"))
        .output()
        .expect("cannot run cargo");
    assert!(
        out.status.success(),
        "the libraries did not build:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut found = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        let name = v["target"]["name"].as_str().unwrap_or_default();
        if v["reason"] != "compiler-artifact" || !LIBS.contains(&name) {
            continue;
        }
        let rmeta = v["filenames"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|f| f.as_str().map(PathBuf::from))
            .find(|f| f.extension().is_some_and(|e| e == "rmeta"))
            .expect("a library without metadata");
        found.push((name.to_owned(), rmeta));
    }
    found
}

impl Harness {
    /// Builds the libraries on the first call, with entype's `alloc` feature.
    pub fn get() -> &'static Harness {
        HARNESS.get_or_init(|| Harness::new("entype-bench", &["alloc"]))
    }

    /// The harness, if any benchmark ran (a filter can skip all of them).
    pub fn try_get() -> Option<&'static Harness> {
        HARNESS.get()
    }

    /// Like [`get`](Harness::get), but entype is built without any features,
    /// so without `alloc`. Its folder is `entype-bench-featureless`.
    #[allow(dead_code)] // only `generic` uses it
    pub fn featureless() -> &'static Harness {
        FEATURELESS.get_or_init(|| Harness::new("entype-bench-featureless", &[]))
    }

    /// The featureless harness, if any benchmark used it.
    #[allow(dead_code)] // only `generic` uses it
    pub fn try_featureless() -> Option<&'static Harness> {
        FEATURELESS.get()
    }

    /// The harness in the folder `dir` of the target folder, with entype built
    /// with `features`.
    fn new(dir: &str, features: &[&str]) -> Harness {
        let started = SystemTime::now();
        let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let root = target_dir().join(dir);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("out")).unwrap();

        // The libraries, as cargo's dev profile builds them. `entype` has
        // `alloc` at most, so no timed compile loads its macro crate: the
        // generated crates name types and use no macro.
        let libs = root.join("libs");
        fs::create_dir_all(libs.join("src")).unwrap();
        let repo = fs::canonicalize(repo()).expect("no entype checkout around this folder");
        fs::write(
            libs.join("Cargo.toml"),
            format!(
                "[package]\nname = \"bench-libs\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n\
                 [dependencies]\nentype = {{ path = {:?}, default-features = false, features = {:?} }}\n\
                 typenum = \"={}\"\n\n[workspace]\n",
                repo.display().to_string(),
                features,
                TYPENUM
            ),
        )
        .unwrap();
        fs::write(libs.join("src/lib.rs"), "").unwrap();
        let externs = build_libraries(&libs);
        assert_eq!(externs.len(), LIBS.len(), "missing libraries");
        Harness {
            rustc,
            criterion: criterion_dir(),
            root,
            started,
            externs,
            built: Mutex::new(HashSet::new()),
            measured: Mutex::new(HashSet::new()),
        }
    }

    /// Writes the crate `name` and compiles it once, untimed, so a wrong
    /// check stops the run before any timing.
    pub fn ensure(&self, name: &str, source: impl FnOnce() -> String) {
        if self.built.lock().unwrap().contains(name) {
            return;
        }
        fs::write(self.root.join("src").join(format!("{name}.rs")), source()).unwrap();
        let out = self.command(name).output().expect("cannot run rustc");
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let head: String = stderr.lines().take(40).collect::<Vec<_>>().join("\n");
            panic!("{name} did not compile:\n{head}");
        }
        self.built.lock().unwrap().insert(name.to_owned());
    }

    fn command(&self, name: &str) -> Command {
        let mut cmd = Command::new(&self.rustc);
        cmd.args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--crate-name",
            name,
            "--emit=metadata",
        ]);
        for (lib, path) in &self.externs {
            cmd.arg("--extern").arg(format!("{lib}={}", path.display()));
            cmd.arg("-L")
                .arg(format!("dependency={}", path.parent().unwrap().display()));
        }
        cmd.arg("-o")
            .arg(self.root.join("out").join(format!("lib{name}.rmeta")))
            .arg(self.root.join("src").join(format!("{name}.rs")));
        cmd
    }

    /// The file that holds the peak memory of a compile of `name`.
    fn peak_file(&self, name: &str) -> PathBuf {
        self.root.join("out").join(format!("{name}.peak-kib"))
    }

    /// Compiles `name` once more, untimed, and records the peak resident
    /// memory of that rustc process. Once per crate and run: it varies by well
    /// under a MiB from run to run. The crate must have been compiled with
    /// [`ensure`](Harness::ensure) first.
    pub fn measure_peak(&self, name: &str) {
        if !self.measured.lock().unwrap().insert(name.to_owned()) {
            return;
        }
        match peak::run(self.command(name)) {
            Some(kib) => fs::write(self.peak_file(name), kib.to_string()).unwrap(),
            None => peak::warn_once(),
        }
    }

    /// The peak resident memory of a compile of `name`, in KiB, if it was
    /// measured during this run.
    pub fn peak(&self, name: &str) -> Option<u64> {
        let file = self.peak_file(name);
        if fs::metadata(&file).ok()?.modified().ok()? < self.started {
            return None;
        }
        fs::read_to_string(file).ok()?.trim().parse().ok()
    }

    /// One timed compile of the crate `name`: wall time, start-up included.
    pub fn compile(&self, name: &str) -> Duration {
        let mut cmd = self.command(name);
        let start = Instant::now();
        let out = cmd.output().expect("cannot run rustc");
        let time = start.elapsed();
        assert!(out.status.success(), "{name} stopped compiling");
        time
    }
}

/// The peak resident memory of one child process.
mod peak {
    use std::process::{Command, Stdio};

    /// Runs `cmd` to the end and returns its peak resident memory in KiB, or
    /// `None` off Linux. Panics if the command fails: the crate compiled once
    /// already, in `ensure`.
    #[cfg(target_os = "linux")]
    pub fn run(mut cmd: Command) -> Option<u64> {
        // `struct rusage` on Linux: two `struct timeval`s, then fourteen
        // `long`s, of which `ru_maxrss` is the first, in KiB.
        #[repr(C)]
        struct Timeval {
            sec: i64,
            usec: i64,
        }
        #[repr(C)]
        struct Rusage {
            utime: Timeval,
            stime: Timeval,
            maxrss: i64,
            rest: [i64; 13],
        }
        unsafe extern "C" {
            fn wait4(pid: i32, status: *mut i32, options: i32, rusage: *mut Rusage) -> i32;
        }

        let child = cmd
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("cannot run rustc");
        let pid = child.id() as i32;
        let mut status = 0;
        let mut usage = Rusage {
            utime: Timeval { sec: 0, usec: 0 },
            stime: Timeval { sec: 0, usec: 0 },
            maxrss: 0,
            rest: [0; 13],
        };
        // SAFETY: `wait4` writes the status and a `struct rusage`, whose Linux
        // layout `Rusage` repeats, through pointers to locals of those types.
        // It reaps the child, so `child` is only dropped afterwards, which
        // neither waits nor kills.
        let reaped = unsafe { wait4(pid, &mut status, 0, &mut usage) };
        drop(child);
        assert_eq!(
            reaped,
            pid,
            "wait4 failed: {}",
            std::io::Error::last_os_error()
        );
        // Exited normally, with code 0.
        assert!(
            status & 0xffff == 0,
            "rustc failed while measuring its memory"
        );
        Some(usage.maxrss as u64)
    }

    #[cfg(not(target_os = "linux"))]
    pub fn run(_: Command) -> Option<u64> {
        None
    }

    /// Says once that this platform gives no memory numbers.
    pub fn warn_once() {
        static ONCE: std::sync::Once = std::sync::Once::new();
        ONCE.call_once(|| {
            eprintln!("peak memory is measured on Linux only; its columns stay empty")
        });
    }
}
