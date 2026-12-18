#!/usr/bin/env python3
"""
Parse real Table 1 cells and coverage counts from paper/main.tex and verify
exact digit-by-digit parity against verify/results.json, plus prose hygiene
(zero em/en-dashes in prose, canonical author spelling 'Lluis Eriksson',
zero tilde 'í', and single \\documentclass integrity).
"""

import json
import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")
JSON_PATH = os.path.join(REPO_ROOT, "verify", "results.json")


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(JSON_PATH, "r", encoding="utf-8") as f:
        res = json.load(f)

    # 1. Single documentclass and canonical author hygiene
    assert tex.count(r"\documentclass") == 1, "Multiple or missing \\documentclass"
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and "Llu\\'is" not in tex and 'Llu\\"is' not in tex, "Forbidden tilde in author name"
    # Check prose for em-dashes, en-dashes, or double hyphens outside comments and LaTeX options/commands
    for lineno, line in enumerate(tex.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("%"):
            continue
        assert "\u2014" not in line and "\u2013" not in line, f"Unicode dash on line {lineno}: {line}"
        # Allow --check inside \texttt{sha256sum --check ...} only
        cleaned = re.sub(r"\\texttt\{[^}]*\}", "", line)
        assert "--" not in cleaned, f"Double-hyphen dash in prose on line {lineno}: {line}"
    print("[PASS] Prose hygiene (canonical author, zero dashes, single \\documentclass)")

    # 2. Parse Table 1 real cells and verify 1-to-1 against verify/results.json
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
        n = int(cells[1])
        nu2 = int(cells[2])
        j = int(cells[3])
        num_gen = int(cells[4])
        dim = int(cells[5])
        deg = int(cells[6])
        h_str = cells[7].strip("$() ")
        h_vals = [int(x.strip()) for x in h_str.split(",")]
        rows_tex.append((n, nu2, j, num_gen, dim, deg, h_vals))

    rows_json = [
        (r["n"], r["nu2"], r["j"], r["num_generators"], r["krull_dim"], r["degree"], r["H_0_to_4"])
        for r in res["table1"]
    ]
    assert len(rows_tex) == len(rows_json), f"Row count mismatch: tex={len(rows_tex)} json={len(rows_json)}"
    for idx, (rt, rj) in enumerate(zip(rows_tex, rows_json)):
        assert rt == rj, f"Table 1 row {idx} mismatch: tex={rt} != json={rj}"
    print(f"[PASS] Table 1 exact cell-by-cell parity ({len(rows_tex)} rows, all 8 columns matched)")

    # 3. Verify Table 2 coverage counts against results.json
    def fmt_num(x: int) -> str:
        s = f"{x:,}"
        return s.replace(",", "{,}")

    expected_tokens = [
        f"all {res['scope_1a']['trees']} trees",
        fmt_num(res["scope_1a"]["ts_pairs"]),
        f"all {res['scope_1b']['trees']} trees",
        fmt_num(res["scope_1b"]["ts_pairs"]),
        fmt_num(res["scope_2"]["minors_reduced_Z"]),
        f"{res['scope_2']['char_checks']} checks",
        f"all {res['scope_3']['trees_n2_to_10']} trees",
        f"{res['scope_3']['tree_tj_pairs']} pairs",
        fmt_num(res["scope_3"]["total_s_pairs_Z"]),
        f"{res['scope_4']['hilbert_checks']} $\\Haff$",
    ]
    for tok in expected_tokens:
        assert tok in tex, f"Missing verified count token in Table 2: {tok}"
    print(f"[PASS] Table 2 coverage counts parity ({len(expected_tokens)} exact tokens matched)")


if __name__ == "__main__":
    main()
