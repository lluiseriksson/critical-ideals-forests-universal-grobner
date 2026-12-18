#!/usr/bin/env python3
"""
Strict whitelist audit of Lean 4.36.0 pure-Init sources and AuditAxioms.lean output:
  1. Verifies zero forbidden tokens (sorry, admit, native_decide) outside comments.
  2. Parses every '#print axioms' line across all 33 theorem declarations and enforces
     an exhaustive whitelist: axioms subseteq {"propext", "Quot.sound"}.
"""
import pathlib
import re
import sys

ALLOWED_AXIOMS = {"propext", "Quot.sound"}

lean_dir = pathlib.Path(__file__).resolve().parent.parent / "lean"
declared_theorems = set()
for path in sorted((lean_dir / "CriticalIdealsForests").glob("*.lean")):
    txt = path.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{bad}\b", code):
            print(f"FORBIDDEN TOKEN {bad} in {path}")
            sys.exit(1)
    for m in re.finditer(r"\btheorem\s+([A-Za-z0-9_']+)", code):
        declared_theorems.add(m.group(1))

ax_path = lean_dir / "axioms.out"
ax_lines = ax_path.read_text(encoding="utf-8").splitlines()
audited = {}
for line in ax_lines:
    m_none = re.match(r"^'CriticalIdealsForests\.([^']+)' does not depend on any axioms$", line.strip())
    if m_none:
        audited[m_none.group(1)] = set()
        continue
    m_some = re.match(r"^'CriticalIdealsForests\.([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
    if m_some:
        ax_set = {tok.strip() for tok in m_some.group(2).split(",") if tok.strip()}
        disallowed = ax_set - ALLOWED_AXIOMS
        if disallowed:
            print(f"DISALLOWED AXIOMS {disallowed} in {m_some.group(1)}")
            sys.exit(1)
        audited[m_some.group(1)] = ax_set

missing = declared_theorems - set(audited.keys())
if missing:
    print(f"UNAUDITED THEOREMS: {sorted(missing)}")
    sys.exit(1)

assert len(audited) == 33, f"Expected 33 audited theorem declarations, got {len(audited)}"
print(f"LEAN_WHITELIST_AUDIT_CLEAN ({len(audited)}/33 declarations, all axioms <= {sorted(ALLOWED_AXIOMS)})")
