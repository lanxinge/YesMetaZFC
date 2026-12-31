"""Replay the real Hilbert space result from sources with only Lean and Mathlib.

No YesMetaZFC build products are on the search path. Dependencies are taken
from a Lake checkout of Mathlib at the pinned revisions. The exported proof
is checked again with Lean, leanchecker-paranoid and Nanoda.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
BRIDGE = ROOT / "MathlibBridge"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TOP = "HilbertComplete"
CHECK = [
    "non_borel_sum_range", "slice_analytic", "realize_l2", "analytic_range",
    "closed_slice", "target_cont", "target_inj", "Settles.layers",
    "Walk.bit", "by_packets", "groups_shrink", "read_codes", "realizes",
]
NAMES = ["YesMetaZFC.HilbertRange." + name for name in CHECK]


def closure(module):
    seen = {}
    def visit(name):
        if name.startswith("Mathlib."):
            return
        if name in seen:
            return
        if not re.fullmatch("[A-Za-z0-9_]+", name):
            raise ValueError("Unexpected import: " + name)
        p = BRIDGE / (name + ".lean")
        source = p.read_text(encoding="utf8")
        for sub in re.findall(r"^import (\S+)", source, re.MULTILINE):
            visit(sub)
        seen[name] = p
    visit(module)
    return seen


def read(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True, encoding="utf-8").strip()


def libraries(packages):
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

    modules = closure(TOP)
    print(f"{len(modules)} source modules", flush=True)
    for name, file in modules.items():
        run("lean", "--trust=0", "-DwarningAsError=true", "--root=" + str(BRIDGE),
            "-o", temp / (name + ".olean"), file)
    review = temp / "Review.lean"
    review.write_text("import " + TOP + "\n" +
        "\n".join("#print axioms " + n for n in NAMES) + "\n", encoding="utf8")
    run("lean", "--trust=0", "-DwarningAsError=true", review)
    run("leanchecker", "--fresh", "-v", TOP)
    export = temp / (TOP + ".export")
    with export.open("wb") as data:
        run("leanexport", TOP, "--", *NAMES, stdout=data)
    for tool in ("leanchecker", "leanchecker-paranoid"):
        run(tool, "--from-export", export)
    config = temp / (TOP + ".json")
    config.write_text(json.dumps(dict(
        export_file_path=str(export), num_threads=args.threads, stack_size_bytes=67108864,
        permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True, nat_extension=True,
        string_extension=True, pp_declars=NAMES, pp_to_stdout=True, print_success_message=True
    )), encoding="utf-8")
    run("nanoda_bin", config)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--packages", type=Path, default=BRIDGE / ".lake/packages")
    parser.add_argument("--threads", type=int, default=3)
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hilbert-proof-") as directory:
        check(opts, Path(directory))
