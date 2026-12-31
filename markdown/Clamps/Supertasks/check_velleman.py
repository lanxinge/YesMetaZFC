"""Rebuild ordered-series or two-envelope statements and check the exported proofs with Nanoda.

Run after the root Lake build and the downstream mathlib cache setup.
Only external prebuilt packages are taken from --packages, at pinned revisions.
No prebuilt YesMetaZFC modules are used from another worktree.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
BRIDGE = ROOT / "MathlibBridge"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
CORE = "YesMetaZFC.Model.SetTheory.Supertasks.Peak.FullShape"
TARGETS = {
    "Velleman": ["velleman_real_l"],
    "Growing": ["countable_simulation_l", "full_range_l"],
    "Riemann": ["riemann_l", "growing_real_l", "fixed_vs_growing_l"],
    "Band": ["sharp_bound_l", "conditional_iff_l", "divergent_band_iff_l"],
    "BlockTests": ["test_family_l"],
    "CommonSums": ["transport_iff_l", "obstruction_l"],
    "Bounding": ["common_trichotomy_l", "failure_card_l"],
    "Intervals": ["interval_tests_l"],
    "ReturnTests": ["subsequence_obstruction_l", "dominant_obstruction_l", "joint_iff_l"],
    "Visits": ["prescribed_visits_l"],
    "ProductCard": ["four_levels_l", "product_gap_l"],
    "Dual": ["hard_l", "dual_l"],
    "Packets": ["packet_spectrum_l", "pad_width_l", "keeps_l"],
    "Matching": ["chase_error_l"],
    "Universal": ["universal_l", "universal_divergent_l"],
    "LargeBlocks": ["one_two_three_l"],
    "Catalogue": ["same_catalogue_l", "three_outcomes_l"],
    "Tagged": ["Tagged.fixed_sample_l", "Tagged.all_targets_l"],
}
ENVELOPES = {
    "FairSwap": ["cutoff_l", "strict_exchange_iff_l"],
    "SwapProfile": ["profile_iff_l", "strict_profile_iff_l", "inverse_l", "observed_l"],
    "SwapCutoff": ["two_point_l", "finite_obs_limit_l", "peak_limit_l", "fixed_observation_l"],
    "UnitGain": ["reversal_l"],
    "SwapRates": ["rates_iff_l", "unit_by_rate_l"],
    "FlowVisit": ["OrderedKernel_l.visits_le_l"],
    "FlowChoice": ["GraphLaw_l.select_l"],
    "FlowPath": ["graph_to_path_l"],
    "FlowTable": ["graph_series_l", "network_iff_l"],
    "Petersburg": ["petersburg_l", "geometric_iff_l", "base_earnings_l"],
}
PEAKS = {
    "PeakSeries": ["fraction_bounds_l", "sum_three_l"],
    "PeakMotion": ["double_uniform_l", "double_weak_l"],
    "PeakSource": ["sample_l", "Source_l.rational_l", "round_series_l"],
    "PeakCircle": ["circle_l", "arc_l"],
    "PeakCode": ["code_finite_l", "code_bound_l"],
    "PeakRealize": ["Source_l.realize_l", "Source_l.shadow_l"],
    "PeakProjection": ["three_end_l", "Source_l.view_error_l"],
    "PeakRecover": ["Source_l.norm_iff_l", "Source_l.weak_iff_l"],
    "PeakGuard": ["guard_barrier_l", "Guarded_l.barrier_l"],
    "PeakFinite": ["two_exists_l", "fine_code_l"],
    "PeakAnalytic": ["analytic_arc_l", "all_tests_l"],
    "PeakBanach": ["banach_arc_l"],
    "AnalyticCodes": ["universal_analytic_l", "diagonal_l"],
    "PeakUniversal": ["universal_arc_l"],
    "PeakRates": ["analytic_limits_l", "read_continuous_l", "analytic_sums_l"],
    "PeakComplete": ["complete_arc_l", "projection_analytic_l"],
    "LinePanel": ["Panel_l.lock_l", "locked_tail_l"],
    "LineSource": ["line_sample_l"],
    "LineTable": ["LineSource_l.only_zero_l", "LineSource_l.line_fine_l"],
    "LineAdjacent": ["adjacent_l"],
    "LineAttain": ["LineSource_l.attain_l", "LineSource_l.coordinate_l"],
    "LineColumn": ["marker_level_l", "column_step_l"],
    "LineLocks": ["fix_column_l", "full_panel_l"],
    "LineReturn": ["same_word_l"],
    "LineRecover": ["LineSource_l.necessary_l"],
    "LineSection": ["analytic_line_l", "affine_l", "line_injective_l"],
    "LineComplete": ["complete_line_l"],
}


def read(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, encoding="utf-8").strip()


def libraries(packages):
    yield ROOT / ".lake/build/lib/lean"
    manifest = json.loads((BRIDGE / "lake-manifest.json").read_text(encoding="utf-8"))
    for dep in manifest["packages"]:
        if dep["name"] == "YesMetaZFC":
            continue
        path = packages / dep["name"]
        if read("git", "-C", path, "rev-parse", "HEAD") != dep["rev"]:
            raise RuntimeError(f"Wrong revision for {dep['name']}")
        lib = path / ".lake/build/lib/lean"
        if lib.is_dir():  # the manifest also lists build tools with no imported modules
            yield lib


def check(args, temp):
    prefix = Path(read("lean", "--print-prefix"))
    paths = [temp, *libraries(args.packages.resolve())]
    for path in paths:
        if not path.is_dir():
            raise FileNotFoundError(f"Build the libraries or fetch the cache first: {path}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
               LEAN_NUM_THREADS=str(args.threads))

    def run(name, *params, **kw):
        print(name, *params, flush=True)
        exe = prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
        subprocess.run([exe, *params], check=True, env=env, cwd=ROOT, **kw)

    if not args.envelopes:
        run("leanchecker", "--fresh", "-v", CORE)
    group = ENVELOPES if args.envelopes else PEAKS if args.peaks else TARGETS
    ns = "Envelopes" if args.envelopes else "PeakLimits" if args.peaks else "VellemanReal"
    if args.peaks:
        for dep in ("Velleman", "Growing", "Riemann", "Band"):
            run("lean", "--trust=0", "-DwarningAsError=true", "--root=" + str(BRIDGE),
                "-o", temp / (dep + ".olean"), BRIDGE / (dep + ".lean"))
    for mod, targets in group.items():
        if mod == "Tagged":
            for dep in ("FairSwap", "SwapProfile", "SwapCutoff", "UnitGain"):
                run("lean", "--trust=0", "-DwarningAsError=true", "--root=" + str(BRIDGE),
                    "-o", temp / (dep + ".olean"), BRIDGE / (dep + ".lean"))
        names = [f"YesMetaZFC.{ns}.{n}" for n in targets]
        run("lean", "--trust=0", "-DwarningAsError=true", "--root=" + str(BRIDGE),
            "-o", temp / (mod + ".olean"), BRIDGE / (mod + ".lean"))
        if args.focus and mod not in args.focus:
            continue
        run("leanchecker", *(["--fresh"] if args.fresh else []), "-v", mod)
        export = temp / (mod + ".export")
        with export.open("wb") as data:
            run("leanexport", mod, "--", *names, stdout=data)
        for tool in ("leanchecker", "leanchecker-paranoid"):
            run(tool, "--from-export", export)
        config = temp / (mod + ".json")
        config.write_text(json.dumps(dict(
            export_file_path=str(export), num_threads=args.threads, stack_size_bytes=67108864,
            permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True, nat_extension=True,
            string_extension=True, pp_declars=names, pp_to_stdout=True, print_success_message=True
        )), encoding="utf-8")
        run("nanoda_bin", config)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--packages", type=Path, default=BRIDGE / ".lake/packages")
    parser.add_argument("--threads", type=int, default=3)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--peaks", action="store_true", help="check the analytic projection and line-section proofs")
    group.add_argument("--envelopes", action="store_true", help="check the two-envelope proofs")
    parser.add_argument("--focus", nargs="+", choices=list(TARGETS) + list(ENVELOPES) + list(PEAKS),
                        help="compile all statements but only replay and export named files")
    parser.add_argument("--fresh", action="store_true",
                        help="also replay the complete import closure of each real version")
    opts = parser.parse_args()
    if opts.focus and not set(opts.focus) <= set(ENVELOPES if opts.envelopes else PEAKS if opts.peaks else TARGETS):
        parser.error("--focus modules must belong to the requested group")
    with tempfile.TemporaryDirectory(prefix="ordered-series-") as directory:
        check(opts, Path(directory))
