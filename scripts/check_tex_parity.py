#!/usr/bin/env python3
"""
Parse real Table 1 cells (all 8 columns including graph names) and structured
Table 2 verification counts from paper/main.tex and verify exact parity against
verify/results.json, plus prose hygiene (canonical author 'Lluis Eriksson',
zero tilde, zero em/en-dashes in prose, single \\documentclass).
"""

import json
import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")
JSON_PATH = os.path.join(REPO_ROOT, "verify", "results.json")


def normalize_graph_name(raw: str) -> str:
    """Normalize LaTeX math wrappers and non-breaking spaces for exact graph-name comparison."""
    s = raw.strip()
    s = s.replace("$", "")
    s = s.replace(r"\calC", r"\mathcal{C}")
    s = s.replace("~", " ")
    s = re.sub(r"\s+", " ", s)
    return s


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(JSON_PATH, "r", encoding="utf-8") as f:
        res = json.load(f)

    # 1. Single documentclass and canonical author hygiene
    assert tex.count(r"\documentclass") == 1, "Multiple or missing \\documentclass"
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and "Llu\\'is" not in tex and 'Llu\\"is' not in tex, "Forbidden tilde in author name"
    for lineno, line in enumerate(tex.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("%"):
            continue
        assert "\u2014" not in line and "\u2013" not in line, f"Unicode dash on line {lineno}: {line}"
        cleaned = re.sub(r"\\texttt\{[^}]*\}", "", line)
        assert "--" not in cleaned, f"Double-hyphen dash in prose on line {lineno}: {line}"
    print("[PASS] Prose hygiene (canonical author, zero dashes, single \\documentclass)")

    # 2. Parse Table 1 real cells (ALL 8 columns including graph name!)
    m = re.search(r"\\label\{tab:benchmarks\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m, "Table 1 (tab:benchmarks) not found"
    body = m.group(1)
    rows_tex = []
    for line in body.splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        assert line.endswith(r"\\"), f"Unexpected table line: {line}"
        cells = [c.strip() for c in line[:-2].split("&")]
        assert len(cells) == 8, f"Expected 8 columns, got {len(cells)}: {cells}"
        gname = normalize_graph_name(cells[0])
        n = int(cells[1])
        nu2 = int(cells[2])
        j = int(cells[3])
        num_gen = int(cells[4])
        dim = int(cells[5])
        deg = int(cells[6])
        h_str = cells[7].strip("$() ")
        h_vals = [int(x.strip()) for x in h_str.split(",")]
        rows_tex.append((gname, n, nu2, j, num_gen, dim, deg, h_vals))

    rows_json = [
        (
            normalize_graph_name(r["graph"]),
            r["n"], r["nu2"], r["j"], r["num_generators"], r["krull_dim"], r["degree"], r["H_0_to_4"],
        )
        for r in res["table1"]
    ]
    assert len(rows_tex) == len(rows_json), f"Row count mismatch: tex={len(rows_tex)} json={len(rows_json)}"
    for idx, (rt, rj) in enumerate(zip(rows_tex, rows_json)):
        assert rt == rj, f"Table 1 row {idx} mismatch: tex={rt} != json={rj}"
    print(f"[PASS] Table 1 exact 8-column parity ({len(rows_tex)} rows, graph names + all 7 numerical columns matched)")

    # 3. Parse Table 2 (tab:coverage) explicitly and verify ALL structured Scope 1A-4 counts against verify/results.json
    m2 = re.search(r"\\label\{tab:coverage\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m2, "Table 2 (tab:coverage) not found"
    t2 = m2.group(1)

    def fmt_num(x: int) -> str:
        return f"{x:,}".replace(",", "{,}")

    s1a = res["scope_1a"]
    s1b = res["scope_1b"]
    s2 = res["scope_2"]
    s3 = res["scope_3"]
    s4 = res["scope_4"]
    per_order = s3["total_s_pairs_Z"] // 4
    assert per_order * 4 == s3["total_s_pairs_Z"]

    structured_checks = [
        ("Scope 1A trees+pairs", f"Scope~1A: Parter identity on all {s1a['trees']} trees $n=2..9$ (${fmt_num(s1a['ts_pairs'])}$ pairs)"),
        ("Scope 1B trees+pairs+t", f"all {s1b['trees']} trees $n=2..7$ (${fmt_num(s1b['ts_pairs'])}$ pairs) at $t={s1b['t_val']}$"),
        ("Scope 2 minors+tj+char", f"Scope~2: all ${fmt_num(s2['minors_reduced_Z'])}$ nonzero minors across {s2['tj_pairs']} pairs ($n=2..7$) reduced to $0$ over $\\Z[X]$, plus {s2['char_checks']} field GB checks"),
        ("Scope 3 tree+forest+spairs", f"Scope~3: {s3['tree_tj_pairs']} interior tree pairs ($n=2..10$, $\\nu_2 < j < n$) + {s3['forest_tj_pairs']} forest pairs under 4 orders, reducing $4 \\times {fmt_num(per_order)} = {fmt_num(s3['total_s_pairs_Z'])}$ noncoprime S-pairs"),
        ("Scope 4 hilbert", f"Scope~4: {s4['hilbert_checks']} $\\Haff$ counts"),
        ("Lean 33/33 audit", "all 33 repo declarations audited"),
    ]
    for label, phrase in structured_checks:
        assert phrase in t2, f"Table 2 missing structured entry [{label}]: {phrase}"
    print(f"[PASS] Table 2 structured coverage parity ({len(structured_checks)}/6 structured phrases verified)")


if __name__ == "__main__":
    main()
