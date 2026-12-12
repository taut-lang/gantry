#!/usr/bin/env python3
"""Verify Plumb's Lean 4 exported compiler specs AND metatheory proofs (fail-closed, 0 sorry)."""

import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TAUT = os.path.expanduser("~/.local/bin/taut")
if not os.path.exists(TAUT):
    TAUT = shutil.which("taut") or "taut"
LEAN = shutil.which("lean") or os.path.expanduser("~/.elan/bin/lean")

FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bunsafe\b", r"\bnative_decide\b"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd=ROOT):
    print(f"$ {' '.join(cmd)}")
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.stdout:
        print(p.stdout.rstrip())
    if p.stderr:
        print(p.stderr.rstrip(), file=sys.stderr)
    return p


def main() -> int:
    # 1. Export Plumb's core verified Taut contracts directly to Lean 4 & audit via `taut verify-proofs`
    export_dir = os.path.join(ROOT, "build", "lean4_export")
    os.makedirs(export_dir, exist_ok=True)
    r1 = run([
        TAUT, "check", "proofs/plumb_lean_core.taut",
        "--strict-overflow", "--export-lean4", export_dir,
    ])
    if r1.returncode != 0:
        print("FAIL: taut check --export-lean4 failed", file=sys.stderr)
        return 1

    r2 = run([TAUT, "verify-proofs", export_dir, "--solver", "lean4"])
    if r2.returncode != 0:
        print("FAIL: taut verify-proofs --solver lean4 failed", file=sys.stderr)
        return 1

    # 2. Static audit of `proofs/lean4/PlumbMetatheory.lean` (0 sorry / admit / axiom / native_decide)
    meta_file = os.path.join(ROOT, "proofs", "lean4", "PlumbMetatheory.lean")
    with open(meta_file, "r", encoding="utf-8") as fh:
        raw = fh.read()
    # Strip block and line comments before checking forbidden tokens
    stripped = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for pat in FORBIDDEN:
        if re.search(pat, stripped):
            print(f"FAIL: forbidden Lean 4 token matching `{pat}` found in {meta_file}", file=sys.stderr)
            return 1

    # 3. Machine-check `PlumbMetatheory.lean` LIVE with Lean 4 kernel & audit `#print axioms`
    r3 = run([LEAN, meta_file])
    if r3.returncode != 0:
        print("FAIL: lean kernel rejected PlumbMetatheory.lean", file=sys.stderr)
        return 1

    axioms_seen = set()
    theorem_count = 0
    for line in r3.stdout.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
        if m:
            theorem_count += 1
            ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
            for ax in ax_list:
                axioms_seen.add(ax)
                if ax not in ALLOWED_AXIOMS:
                    print(f"FAIL: disallowed axiom `{ax}` in `{m.group(1)}`", file=sys.stderr)
                    return 1
        elif "does not depend on any axioms" in line:
            theorem_count += 1

    print(
        f"\nLEAN 4 VERIFICATION PASSED: PlumbMetatheory ({theorem_count} audited theorems, "
        f"axioms={sorted(axioms_seen) or ['none']}, 0 sorry) + TautSpec Lean 4 export audit PASS!"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
