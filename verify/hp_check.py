#!/usr/bin/env python3
"""
50-digit high-precision mpmath verification of the real-analytic asymptotic
minimum-rank construction (Theorem A) and leading-monomial dominance.
Author: Lluis Eriksson
"""

import mpmath as mp
import networkx as nx
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))
from verify_zero_float import tree_dp_rooted, construct_weighted_x, find_parter_vertex

mp.mp.dps = 50


def build_L_mp(T: nx.Graph, x_map: dict) -> mp.matrix:
    nodes = sorted(T.nodes())
    n = len(nodes)
    idx = {w: i for i, w in enumerate(nodes)}
    L = mp.matrix(n, n)
    for i, w in enumerate(nodes):
        val = x_map[w]
        L[i, i] = mp.mpf(val.numerator) / mp.mpf(val.denominator)
        for nb in T.neighbors(w):
            L[i, idx[nb]] = mp.mpf(-1)
    return L


def check_mmatrix_and_rank_hp(name: str, T: nx.Graph, S: set, weights: dict, t_vals: list):
    nodes = sorted(T.nodes())
    n = len(nodes)
    nu2, _, _ = tree_dp_rooted(T, S, nodes[0])
    corank = n - nu2
    for t_val in t_vals:
        x_map = construct_weighted_x(T, S, weights, t_val)
        # Verify bounds in 50-digit arithmetic
        for w in nodes:
            xv = mp.mpf(x_map[w].numerator) / mp.mpf(x_map[w].denominator)
            if w in S:
                expected = mp.mpf(t_val) ** weights[w]
                assert abs(xv - expected) == 0
            else:
                assert mp.mpf(0) <= xv <= mp.mpf(n)
        # Verify exact eigenvalues of symmetric matrix L(T, x(t)) at 50 digits
        L = build_L_mp(T, x_map)
        evals = sorted([abs(ev) for ev in mp.eigsy(L, eigvals_only=True)])
        # First `corank` eigenvalues must vanish (< 10^-35); remaining `nu2` must be >= 10^-6
        for k in range(corank):
            assert evals[k] < mp.mpf("1e-35"), f"{name} t={t_val}: zero-eig #{k} too large: {evals[k]}"
        if nu2 > 0:
            assert evals[corank] > mp.mpf("1e-6"), f"{name} t={t_val}: nonzero-eig too small: {evals[corank]}"
    print(f"  [HP-PASS] {name:20s} n={n} |S|={len(S)} nu2={nu2} corank={corank} across t={t_vals}")


def main():
    print(f"Running 50-digit mpmath verification (mp.dps={mp.mp.dps})...")
    cases = [
        ("K13_center", nx.Graph([(0,1),(0,2),(0,3)]), {0}, {0:2, 1:1, 2:3, 3:4}),
        ("K13_leaves", nx.Graph([(0,1),(0,2),(0,3)]), {1,2,3}, {0:1, 1:2, 2:3, 3:5}),
        ("S22_spine", nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5)]), {0,1}, {0:2,1:3,2:1,3:4,4:5,5:2}),
        ("S22_parter_c2", nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5)]), set(), {0:1,1:2,2:3,3:4,4:5,5:6}),
        ("J221_partial", nx.Graph([(0,1),(1,2),(0,3),(3,4),(0,5)]), {1,3,5}, {0:1,1:2,2:3,3:2,4:4,5:3}),
        ("Cat9_S_leaves3", nx.Graph([(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)]), {0,2,6}, {i: (i % 3) + 1 for i in range(9)}),
        ("Cat9_S_spine", nx.Graph([(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)]), {1,4,5}, {i: (i % 2) + 1 for i in range(9)}),
    ]
    for name, T, S, w in cases:
        check_mmatrix_and_rank_hp(name, T, S, w, [20, 100])

    # Verify asymptotic leading-term convergence for non-ideal polynomial f = 3 x_0 x_2 - 7 x_1 x_4 + 5 x_0
    # on Cat9 with S = {0, 2}, weights w = {0: 3, 2: 2, others: 1}, alpha* = x_0 x_2 (w.alpha* = 5)
    T_cat = nx.Graph([(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)])
    S_cat = {0, 2}
    w_cat = {0: 3, 2: 2, 1: 1, 3: 1, 4: 1, 5: 1, 6: 1, 7: 1, 8: 1}
    prev_err = mp.mpf("1")
    for t_val in [100, 1000, 10000]:
        xm = construct_weighted_x(T_cat, S_cat, w_cat, t_val)
        xv = {k: mp.mpf(v.numerator) / mp.mpf(v.denominator) for k, v in xm.items()}
        f_val = 3 * xv[0] * xv[2] - 7 * xv[1] * xv[4] + 5 * xv[0]
        scaled = f_val / (mp.mpf(t_val) ** 5)
        err = abs(scaled - mp.mpf(3))
        assert err < prev_err, f"Asymptotic error did not shrink: {err} >= {prev_err}"
        prev_err = err
    assert prev_err < mp.mpf("1e-7")
    print(f"  [HP-PASS] Asymptotic leading-term convergence verified (final |t^-5 f(x(t)) - 3| = {mp.nstr(prev_err, 6)})")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
