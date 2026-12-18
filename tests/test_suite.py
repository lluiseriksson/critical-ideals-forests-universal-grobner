#!/usr/bin/env python3
"""
Pytest verification suite (including adversarial negative controls) for:
  Universal Reduced Grobner Bases of Critical Ideals of Trees and Forests
Author: Lluis Eriksson
"""

import os
import sys
from fractions import Fraction
from itertools import combinations

import networkx as nx
import pytest
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

from verify_zero_float import (
    audit_zero_float,
    tree_dp_rooted,
    nu2_forest_S,
    minimal_loop_sets,
    simplicial_complex_Delta,
    construct_weighted_x,
    exact_rank_and_nullspace,
    minor_poly_int_dict,
    monic_reduce_Z,
    check_universal_monic_gb_Z,
    affine_hilbert_formula,
    affine_hilbert_direct_count,
    make_orders,
)


def test_ast_zero_float_contract():
    vpath = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert audit_zero_float(vpath) == (0, 0, 0)


def test_parter_identity_all_trees_n2_to_7():
    for n in range(2, 8):
        for T in nx.nonisomorphic_trees(n):
            nodes = sorted(T.nodes())
            for mask in range(1 << n):
                S = {nodes[i] for i in range(n) if (mask & (1 << i))}
                d2, d1, exc = tree_dp_rooted(T, S, nodes[0])
                g = 1 + d1 - d2
                c = n - d2
                assert c == g + exc
                if c >= 2:
                    assert exc >= 1
                assert (c == 0) == (len(S) == n)


def test_weighted_theorem_A_all_trees_n2_to_6():
    for n in range(2, 7):
        for T in nx.nonisomorphic_trees(n):
            nodes = sorted(T.nodes())
            w = {u: i + 1 for i, u in enumerate(nodes)}
            for mask in range(1 << n):
                S = {nodes[i] for i in range(n) if (mask & (1 << i))}
                nu2 = nu2_forest_S(T, S)
                x_map = construct_weighted_x(T, S, w, 15)
                rk, ns, nlist = exact_rank_and_nullspace(T, x_map)
                assert rk == nu2
                for v in nodes:
                    if v not in S:
                        assert Fraction(0, 1) <= x_map[v] <= Fraction(n, 1)


def test_universal_gb_forests_and_cat9():
    orders = make_orders()
    # Disconnected forest K_{1,3} + K_{1,3}
    F = nx.Graph([(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)])
    for j in [5, 6, 7]:
        cnt, _ = check_universal_monic_gb_Z(F, j, orders)
        assert cnt >= 6
    # Corrales-Valencia 9-vertex caterpillar C
    C9 = nx.Graph([(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)])
    expected_counts = {5: 7, 6: 21, 7: 29, 8: 15}
    for j, exp_cnt in expected_counts.items():
        cnt, _ = check_universal_monic_gb_Z(C9, j, orders)
        assert cnt == exp_cnt


def test_affine_hilbert_exact_match():
    T = nx.Graph([(0,1),(0,2),(0,5),(2,3),(2,4),(5,6)])
    for j in [6, 7]:
        Us = minimal_loop_sets(T, j)
        faces = simplicial_complex_Delta(T, j)
        for d in range(6):
            assert affine_hilbert_direct_count(7, Us, d) == affine_hilbert_formula(faces, d)


def test_characteristic_independence_F2_F3_F5():
    T = nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5)])
    xs = sp.symbols("x0:6")
    Us = minimal_loop_sets(T, 5)
    B_dicts = [minor_poly_int_dict(T, U, 6) for U in Us]
    B_sym = []
    for b in B_dicts:
        expr = sp.Integer(0)
        for m, c in b.items():
            term = sp.Integer(c)
            for idx_v, e in enumerate(m):
                if e:
                    term *= xs[idx_v] ** e
            expr += term
        B_sym.append(sp.expand(expr))
    for dom in (sp.QQ, sp.GF(2), sp.GF(3), sp.GF(5)):
        gb = sp.groebner(B_sym, *xs, order="lex", domain=dom)
        got = {sp.Poly(p, *xs, domain=dom).as_expr() for p in gb.exprs}
        exp = {sp.Poly(p, *xs, domain=dom).as_expr() for p in B_sym}
        assert got == exp


# ============================================================================
# Adversarial Negative Controls
# ============================================================================

def test_negative_control_C3_breaks_principal_generation_and_corank():
    xs = sp.symbols("x0:3")
    L = sp.Matrix([[xs[0], -1, -1], [-1, xs[1], -1], [-1, -1, xs[2]]])
    minors = [sp.expand(L.extract(list(r), list(c)).det())
              for r in combinations(range(3), 2) for c in combinations(range(3), 2)]
    gb = sp.groebner(minors, *xs, order="grlex", domain=sp.QQ)
    assert set(gb.exprs) == {xs[0] + 1, xs[1] + 1, xs[2] + 1}
    assert sp.Integer(1) not in set(gb.exprs)


def test_negative_control_C4_breaks_order_invariance():
    xs = sp.symbols("x0:4")
    L = sp.Matrix([
        [xs[0], -1, 0, -1],
        [-1, xs[1], -1, 0],
        [0, -1, xs[2], -1],
        [-1, 0, -1, xs[3]],
    ])
    minors = [sp.expand(L.extract(list(r), list(c)).det())
              for r in combinations(range(4), 3) for c in combinations(range(4), 3)]
    gb1 = sp.groebner(minors, xs[0], xs[1], xs[2], xs[3], order="grlex", domain=sp.QQ)
    gb2 = sp.groebner(minors, xs[2], xs[3], xs[0], xs[1], order="grlex", domain=sp.QQ)
    in1 = {sp.LM(p, xs[0], xs[1], xs[2], xs[3], order="grlex") for p in gb1.exprs}
    in2 = {sp.LM(p, xs[2], xs[3], xs[0], xs[1], order="grlex") for p in gb2.exprs}
    assert in1 != in2


def test_negative_control_dropping_generator_breaks_gb():
    T = nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5)])
    xs = sp.symbols("x0:6")
    Us = minimal_loop_sets(T, 5)
    B_dicts = [minor_poly_int_dict(T, U, 6) for U in Us]
    kfn = make_orders()[0][1]
    # Drop the first generator and verify it does NOT reduce to 0 modulo the rest
    dropped = B_dicts[0]
    rest = [(max(b.keys(), key=kfn), b) for b in B_dicts[1:]]
    rem = monic_reduce_Z(dropped, rest, kfn)
    assert len(rem) > 0
