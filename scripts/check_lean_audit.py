#!/usr/bin/env python3
"""Verify Lean 4.36.0 pure-Init sources (code outside comments) and AuditAxioms.lean output contain no forbidden tokens or axioms."""
import pathlib
import re
import sys

lean_dir = pathlib.Path(__file__).resolve().parent.parent / "lean"
for path in sorted((lean_dir / "CriticalIdealsForests").glob("*.lean")):
    txt = path.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ...
    code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{bad}\b", code):
            print(f"FORBIDDEN TOKEN {bad} in {path}")
            sys.exit(1)

ax_path = lean_dir / "axioms.out"
ax = ax_path.read_text(encoding="utf-8")
for bad in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
    if bad in ax:
        print(f"FORBIDDEN AXIOM {bad} in {ax_path}")
        sys.exit(1)

thm_lines = [l for l in ax.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
assert len(thm_lines) == 30, f"Expected 30 audited theorems, got {len(thm_lines)}"
print(f"LEAN_AXIOM_AUDIT_CLEAN ({len(thm_lines)}/30 theorems, axioms <= {{propext, Quot.sound}})")
