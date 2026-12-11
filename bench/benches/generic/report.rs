//! `entype-generic.csv`: per case and build of entype, the cost of one item
//! (one generic function, or one call), in µs of compile time and KiB of the
//! compiler's peak memory. One item's cost is the crate of the case minus its
//! control, over the number of items. Only estimates and measurements written
//! during this run are used, so a filtered run writes only what it ran.

use crate::cases::{Build, Case};
use crate::common::{cell, criterion_dir, kib_per_check, median_ms, per_check};
use crate::harness::Harness;
use std::fmt::Write;
use std::fs;

/// The criterion group of every crate of this bench.
pub const GROUP: &str = "generic";

/// The benchmark name of a crate within the group.
pub fn id(case: Case, control: bool) -> String {
    if control {
        format!("{}_control", case.name())
    } else {
        case.name().to_owned()
    }
}

/// The generated crate of one case, build and kind.
pub fn crate_name(case: Case, build: Build, control: bool) -> String {
    format!("generic_{}_{}", id(case, control), build.name())
}

/// The harness of a build, if this run used it.
fn harness(build: Build) -> Option<&'static Harness> {
    match build {
        Build::Alloc => Harness::try_get(),
        Build::Featureless => Harness::try_featureless(),
    }
}

pub fn write() {
    let mut csv = String::from("case,alloc,us_per_item,kib_per_item\n");
    let mut any = false;
    for case in Case::ALL {
        for build in Build::ALL {
            let Some(h) = harness(build) else { continue };
            let n = case.items();
            let time = [false, true].map(|control| {
                let dir = h
                    .criterion
                    .join(GROUP)
                    .join(id(case, control))
                    .join(build.name());
                median_ms(&dir, h.started)
            });
            if time.iter().all(Option::is_none) {
                continue;
            }
            any = true;
            let kib = [false, true].map(|control| h.peak(&crate_name(case, build, control)));
            writeln!(
                csv,
                "{},{},{},{}",
                case.name(),
                if build == Build::Alloc { "yes" } else { "no" },
                cell(per_check(time[0], time[1], n)),
                cell(kib_per_check(kib[0], kib[1], n))
            )
            .unwrap();
        }
    }
    if !any {
        // `--test`, or a filter that matched nothing: keep the last CSV.
        println!("No estimates from this run, so the last CSV is kept.");
        return;
    }
    let dir = criterion_dir();
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("entype-generic.csv");
    fs::write(&path, csv).unwrap();
    println!("written: {}", path.display());
}
