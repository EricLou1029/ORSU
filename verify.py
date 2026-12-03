"""Build the Lean projects and compare the kernel replay results with the stored reference values."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
VERIFICATION = ROOT / "verification"
CHECKS = ROOT / "checks"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def run(args, cwd, env, *, capture=False):
    print(f"[{cwd.name}] {' '.join(str(arg) for arg in args)}", flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None,
                            encoding="utf-8", errors="replace")
    if result.returncode:
        if result.stdout:
            print(result.stdout, file=sys.stderr)
        raise RuntimeError(f"{args[0]} exited with status {result.returncode}")
    return result.stdout or ""


def check_statements(project, cwd, env):
    prefix = f"checks/{project}/"
    manifest = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    recorded = {line.split("  ", 1)[1] for line in manifest}
    expected = {name for name in recorded if name.startswith(prefix) and name.endswith(".lean")}
    checks = sorted((CHECKS / project).glob("*.lean"))
    actual = {path.relative_to(ROOT).as_posix() for path in checks}
    if expected != actual:
        raise ValueError(f"Statement check inventory for {project}: "
                         f"missing {sorted(expected - actual)}, unlisted {sorted(actual - expected)}")
    if not checks:
        raise ValueError(f"No statement checks found for {project}")
    for path in checks:
        targets = re.findall(r"(?m)^#print axioms (\S+)\s*$", path.read_text(encoding="utf-8-sig"))
        output = run(["lake", "env", "lean", "-j", "2", path], cwd, env, capture=True)
        if re.search(r"warning:.*\bsorry\b", output, re.IGNORECASE):
            raise ValueError(f"Unfinished proof in {path.name}:\n{output}")
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
        names = [name for name, _ in reports]
        if not targets or len(reports) != len(targets):
            raise ValueError(f"Incomplete axiom report for {path.name}:\n{output}")
        for target, name in zip(targets, names):
            if name != target and not name.endswith("." + target):
                raise ValueError(f"Expected axiom report for {target}, got {name}")
        for name, axioms in reports:
            extra = {ax.strip() for ax in axioms.split(",") if ax.strip()} - ALLOWED_AXIOMS
            if extra:
                raise ValueError(f"Unexpected axioms in {name}: {extra}")
        print(f"Checked {len(targets)} axiom reports in {path.name}.", flush=True)


def verify_project(project, statements, fetch_cache):
    cwd = ROOT if project == "main" else ROOT / "Topology"
    record_path = VERIFICATION / f"{project}.json"
    record = read_json(record_path)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["PAPER_REPLAY_RECORD"] = str(record_path)
    version = (cwd / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    reported = run(["lake", "env", "lean", "--version"], cwd, env, capture=True)
    if f"version {version}," not in reported:
        raise ValueError(f"Expected Lean {version}, got {reported.strip()}")

    packages = cwd / ".lake" / "packages"
    mathlib_math = packages / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib"
    if fetch_cache and not (mathlib_math / "Data" / "Real" / "Basic.olean").is_file():
        run(["lake", "exe", "cache", "get"], cwd, env)
    run(["lake", "build", *record["build_targets"]], cwd, env)
    for package in read_json(cwd / "lake-manifest.json")["packages"]:
        revision = run(["git", "-C", packages / package["name"], "rev-parse", "HEAD"],
                       cwd, env, capture=True).strip()
        if revision != package["rev"]:
            raise ValueError(f"Dependency revision mismatch for {package['name']}: {revision}")

    result = run(["lake", "env", "lean", "-j", "2", VERIFICATION / "FreshReplay.lean"],
                 cwd, env, capture=True)
    summaries = [json.loads(line[len("KL_KERNEL_RESULT "):]) for line in result.splitlines()
                 if line.startswith("KL_KERNEL_RESULT ")]
    if len(summaries) != 1:
        raise ValueError("Kernel replay did not emit exactly one result")
    summary = summaries[0]
    if summary != record["expected"] or set(summary["axioms"]) != ALLOWED_AXIOMS:
        raise ValueError(f"Kernel replay differs from {record_path.name}: {summary}")
    if summary["theorem_proofs_and_types_matched"] != summary["theorems_total"]:
        raise ValueError(f"Incomplete theorem replay: {summary}")
    print(f"{project}: {summary['theorems_total']} theorem types and proof terms matched "
          f"in {summary['modules']} modules. Axioms: {', '.join(summary['axioms'])}.", flush=True)
    if statements:
        check_statements(project, cwd, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", choices=["both", "main", "topology"], default="both",
                        help="select a project (default: both)")
    parser.add_argument("--statements", action="store_true",
                        help="also compile the checks for the paper's statements in each selected project")
    parser.add_argument("--no-cache-fetch", action="store_true",
                        help="let Lake build missing dependencies without explicitly fetching the Mathlib cache")
    args = parser.parse_args()
    for project in (["main", "topology"] if args.project == "both" else [args.project]):
        verify_project(project, args.statements, not args.no_cache_fetch)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError) as exc:
        sys.exit(f"Verification failed: {exc}")
