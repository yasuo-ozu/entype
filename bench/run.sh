#!/bin/sh
# Runs the three benches and draws their charts into the workspace's
# target/plots, or into $CARGO_TARGET_DIR/plots if that is set, then copies
# the charts that the crate's README shows into plots/, which is tracked. A
# short run (ENTYPE_BENCH_QUICK=1) leaves plots/ alone. ENTYPE_BENCH_SAMPLES sets
# the compiles per crate (10 by default); see README.md.
set -e
# A relative CARGO_TARGET_DIR is taken from where this was run, as cargo does.
case "${CARGO_TARGET_DIR:-}" in
"" | /*) ;;
*) CARGO_TARGET_DIR="$PWD/$CARGO_TARGET_DIR" && export CARGO_TARGET_DIR ;;
esac
cd "$(dirname "$0")"
cargo bench --bench arith
cargo bench --bench arith-poly
cargo bench --bench generic
python3 plot.py
if [ "${ENTYPE_BENCH_QUICK:-}" != 1 ]; then
    mkdir -p plots
    for chart in poly-add poly-mul static-add-us static-sub-us static-mul-us \
        static-min-us static-max-us static-cmp-us; do
        cp "${CARGO_TARGET_DIR:-../target}/plots/$chart.svg" plots/
    done
    echo "copied the README's charts to $(pwd)/plots"
fi
