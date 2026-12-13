"""Build the three Lean libraries and check the published finite certificates."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SINGLE = "Standalone/SunLucas.lean"


def run(*cmd, capture=False):
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        if capture:
            print(result.stdout, file=sys.stderr)
        raise SystemExit(f"Command failed with exit code {result.returncode}")
    return result.stdout


def audit(path, expected):
    log = run("lake", "env", "lean", "-DwarningAsError=true", path, capture=True)
    matches = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", log)
    found = {name: set(re.split(r",\s*", deps.strip())) for name, deps in matches}
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms", log):
        found[name] = set()
    if set(found) != expected:
        print(log)
        raise SystemExit(f"Unexpected or missing axiom reports in {path}: {set(found) ^ expected}")
    for name, deps in found.items():
        if deps - ALLOWED:
            raise SystemExit(f"{name} depends on {deps - ALLOWED}")
    print(f"{path} passed the axiom audit for {len(found)} declarations", flush=True)


def lean(fetch):
    sources = [file for folder in ("Sun", "Waldschmidt", "Wiener")
               for file in (ROOT / folder).glob("*.lean")]
    if fetch:
        modules = {imp for file in sources for imp in
                   re.findall(r"^(?:public )?import (Mathlib\.\S+)$", file.read_text("utf-8"), re.M)}
        run("lake", "exe", "cache", "get", *sorted(modules))
    names = set(re.findall(r"^#print axioms ([\w.]+)$", (ROOT / "Audit.lean").read_text("utf-8"), re.M))
    sun = {name for name in names if name.startswith("Sun.")}
    if len(names) != 31 or len(sun) != 17:
        raise SystemExit("Unexpected audit roster")
    run("lake", "build")
    audit("Audit.lean", names)
    audit(SINGLE, sun)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--fetch", action="store_true", help="download the required Mathlib cache first")
    group.add_argument("--checks-only", action="store_true", help="run just the Python checks")
    p.add_argument("--census", action="store_true", help="recompute both tree searches using PowerShell 7")
    args = p.parse_args()
    if not __debug__:
        p.error("Run Python without -O")
    if not args.checks_only:
        lean(args.fetch)
    for script in ("Sun/check_recurrence.py", "Sun/check.py", "Waldschmidt/check34.py", "Wiener/check.py"):
        run(sys.executable, script)
    if args.census:
        for script in ("Run", "CrossCheck"):
            log = run("pwsh", "-NoProfile", "-File", f"Wiener/{script}.ps1", capture=True)
            if script == "Run" and log.splitlines() != (ROOT / "Wiener/Report.txt").read_text("utf-8").splitlines():
                raise SystemExit("Tree report mismatch")
            if script == "CrossCheck" and "PASS. Reciprocal sieve" not in log:
                raise SystemExit("Missing reciprocal sieve confirmation")
            print(f"{script} matched the archived results")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
