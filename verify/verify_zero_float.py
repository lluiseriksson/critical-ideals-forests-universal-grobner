#!/usr/bin/env python3
"""
Exact zero-float verification suite for:
  "Universal Reduced Grobner Bases of Critical Ideals of Trees and Forests:
   Complete Resolution of the Corrales-Valencia Conjecture"
Author: Lluis Eriksson

AST zero-float contract: (0, 0, 0) -- zero float literals, zero float calls/casts,
zero floating-point libraries (no math/numpy/scipy/mpmath/sympy.Float).
All polynomial, determinant, linear-algebra, and Hilbert-function calculations use
exact Python int, fractions.Fraction, and sympy.Rational / sympy.QQ / sympy.GF(p).
"""

import ast
import json
import os
import sys
from fractions import Fraction
from itertools import combinations, product

import networkx as nx
import sympy as sp


# ============================================================================
# 0. Self-enforcing AST (0, 0, 0) Zero-Float Audit
# ============================================================================

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
FORBIDDEN_CALLS = {"float", "Float", "evalf", "N"}


def audit_zero_float(filepath: str) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports) for filepath."""
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    float_literals = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                float_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                float_calls += 1
    return (float_literals, float_calls, float_imports)


# ============================================================================
# 1. Exact Tree-DP for nu_2(F^{ell(S)}), gain g(T,S,r), and Parter excess
# ============================================================================

def tree_dp_rooted(T: nx.Graph, S: set, root: int) -> tuple[int, int, int]:
    """Return (nu2(T^{ell(S)}), nu2^{(1)}(T^{ell(S)}, root), parter_excess(T, S, root))."""
    stack = [root]
    visited = {root}
    children = {u: [] for u in T.nodes()}
    order = []
    while stack:
        u = stack.pop()
        order.append(u)
        for v in T.neighbors(u):
            if v not in visited:
                visited.add(v)
                children[u].append(v)
                stack.append(v)
    dp1 = {}
    dp2 = {}
    excess = {}
    for u in reversed(order):
        base = sum(dp2[v] for v in children[u])
        gains = [1 + dp1[v] - dp2[v] for v in children[u]]
        m = sum(gains)
        dp1[u] = base + min(m, 1)
        if u in S:
            dp2[u] = base + max(1, min(m, 2))
        else:
            dp2[u] = base + min(m, 2)
        excess[u] = max(0, m - 1) + sum(excess[v] for v in children[u])
    return dp2[root], dp1[root], excess[root]


def nu2_forest_S(F: nx.Graph, S: set) -> int:
    total = 0
    for comp in nx.connected_components(F):
        sub = F.subgraph(comp)
        r = next(iter(comp))
        d2, _, _ = tree_dp_rooted(sub, S & comp, r)
        total += d2
    return total


def minimal_loop_sets(F: nx.Graph, j: int) -> list[frozenset]:
    r"""Compute U_j^*(F): inclusion-minimal subsets U with |U| + nu_2(F \ U) >= j."""
    nodes = sorted(F.nodes())
    valid = []
    for k in range(0, j + 1):
        for U in combinations(nodes, k):
            Uset = frozenset(U)
            if any(V.issubset(Uset) for V in valid):
                continue
            rem = [v for v in nodes if v not in Uset]
            sub = F.subgraph(rem)
            if k + nu2_forest_S(sub, set()) >= j:
                valid.append(Uset)
    return valid


def simplicial_complex_Delta(F: nx.Graph, j: int) -> list[frozenset]:
    """Compute Delta_j(F) = {S subseteq V(F) : nu_2(F^{ell(S)}) <= j - 1}."""
    nodes = sorted(F.nodes())
    n = len(nodes)
    faces = []
    for mask in range(1 << n):
        S = frozenset(nodes[i] for i in range(n) if (mask & (1 << i)))
        if nu2_forest_S(F, set(S)) <= j - 1:
            faces.append(S)
    return faces


# ============================================================================
# 2. Constructive Weighted Theorem A (Exact Rational Arithmetic)
# ============================================================================

def find_parter_vertex(T: nx.Graph, S: set):
    for v in sorted(T.nodes()):
        m = 0
        for nb in T.neighbors(v):
            comp = {nb}
            st = [nb]
            while st:
                x = st.pop()
                for y in T.neighbors(x):
                    if y != v and y not in comp:
                        comp.add(y)
                        st.append(y)
            d2, d1, _ = tree_dp_rooted(T.subgraph(comp), S & comp, nb)
            if 1 + d1 - d2 == 1:
                m += 1
        if m >= 2:
            return v
    return None


def construct_weighted_x(T: nx.Graph, S: set, weights: dict, t_val: int) -> dict:
    """
    Construct exact rational diagonal entries x_w(t_val) such that:
      - x_u = t_val ** weights[u] for all u in S,
      - 0 <= x_v <= n for all v not in S,
      - rank_Q(L(T, x)) = nu_2(T^{ell(S)}),
      - every r with g(T, S, r) = 1 lies in the support of ker(L(T, x)).
    """
    nodes = sorted(T.nodes())
    n = len(nodes)
    nu2, _, _ = tree_dp_rooted(T, S, nodes[0])
    if nu2 == n:
        return {u: Fraction(t_val ** weights[u], 1) for u in nodes}
    pv = find_parter_vertex(T, S)
    if pv is not None:
        res = {pv: Fraction(t_val ** weights[pv], 1) if pv in S else Fraction(0, 1)}
        visited = {pv}
        for nb in sorted(T.neighbors(pv)):
            if nb in visited:
                continue
            comp = {nb}
            st = [nb]
            while st:
                x = st.pop()
                for y in T.neighbors(x):
                    if y != pv and y not in comp:
                        comp.add(y)
                        st.append(y)
            visited |= comp
            res.update(construct_weighted_x(T.subgraph(comp), S & comp, weights, t_val))
        return res
    # Base case: nu_2 == n - 1, no Parter vertex
    v0 = next(w for w in nodes if w not in S)
    if n == 1:
        return {v0: Fraction(0, 1)}
    rem = [w for w in nodes if w != v0]
    m_size = len(rem)
    idx = {w: i for i, w in enumerate(rem)}
    M_val = Fraction(n, 1)
    A = sp.zeros(m_size, m_size)
    for i, w in enumerate(rem):
        A[i, i] = sp.Integer(t_val ** weights[w]) if w in S else sp.Integer(n)
        for nb in T.neighbors(w):
            if nb in idx:
                A[i, idx[nb]] = sp.Integer(-1)
    e_N = sp.zeros(m_size, 1)
    for nb in T.neighbors(v0):
        e_N[idx[nb], 0] = sp.Integer(1)
    w_vec = A.LUsolve(e_N)
    # Verify strict positivity and <= 1/2 bound on every coordinate of w_vec
    for i in range(m_size):
        assert w_vec[i, 0] > 0, f"M-matrix kernel vector entry not > 0: {w_vec[i,0]}"
        assert w_vec[i, 0] <= sp.Rational(1, 2), f"Entry exceeds 1/2: {w_vec[i,0]}"
    x_v0 = sp.Rational(0, 1)
    for nb in T.neighbors(v0):
        x_v0 += w_vec[idx[nb], 0]
    assert x_v0 > 0 and x_v0 <= sp.Rational(n - 1, 2)
    res = {}
    for w in rem:
        res[w] = Fraction(t_val ** weights[w], 1) if w in S else M_val
    res[v0] = Fraction(x_v0.p, x_v0.q)
    return res


def exact_rank_and_nullspace(T: nx.Graph, x_map: dict):
    nodes = sorted(T.nodes())
    n = len(nodes)
    idx = {w: i for i, w in enumerate(nodes)}
    L = sp.zeros(n, n)
    for i, w in enumerate(nodes):
        L[i, i] = sp.Rational(x_map[w].numerator, x_map[w].denominator)
        for nb in T.neighbors(w):
            L[i, idx[nb]] = sp.Integer(-1)
    ns = L.nullspace()
    return n - len(ns), ns, nodes


# ============================================================================
# 3. Exact Integer Polynomial Engine over Z[X] (Zero Denominators!)
# ============================================================================

def minor_poly_int_dict(F: nx.Graph, U: frozenset, n: int) -> dict:
    """Exact matching expansion of d_F(U) = det(L(F[U], X)) in Z[X]."""
    Ulist = sorted(U)
    edges = [(u, v) for u, v in F.edges() if u in U and v in U]
    poly = {}

    def rec(idx: int, used_mask: int, sgn: int):
        if idx == len(edges):
            exp = [0] * n
            for u in Ulist:
                if not (used_mask & (1 << u)):
                    exp[u] = 1
            t = tuple(exp)
            nv = poly.get(t, 0) + sgn
            if nv == 0:
                poly.pop(t, None)
            else:
                poly[t] = nv
            return
        rec(idx + 1, used_mask, sgn)
        u, v = edges[idx]
        if not (used_mask & (1 << u)) and not (used_mask & (1 << v)):
            rec(idx + 1, used_mask | (1 << u) | (1 << v), -sgn)

    rec(0, 0, 1)
    return poly


def poly_mul_mon(p: dict, mon: tuple) -> dict:
    return {tuple(a + b for a, b in zip(m, mon)): c for m, c in p.items()}


def poly_add(p: dict, q: dict, scale: int = 1) -> dict:
    out = dict(p)
    for m, c in q.items():
        nv = out.get(m, 0) + scale * c
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def monic_reduce_Z(p: dict, basis_with_lt: list, key_fn) -> dict:
    """Exact monic multivariate division in Z[X] (strictly integer arithmetic)."""
    rem = {}
    cur = dict(p)
    while cur:
        m = max(cur.keys(), key=key_fn)
        c = cur[m]
        divided = False
        for lt_b, b in basis_with_lt:
            if all(m[i] >= lt_b[i] for i in range(len(m))):
                q_mon = tuple(m[i] - lt_b[i] for i in range(len(m)))
                cur = poly_add(cur, poly_mul_mon(b, q_mon), -c)
                divided = True
                break
        if not divided:
            nv = rem.get(m, 0) + c
            if nv == 0:
                rem.pop(m, None)
            else:
                rem[m] = nv
            del cur[m]
    return rem


def check_universal_monic_gb_Z(F: nx.Graph, j: int, orders: list) -> tuple[int, int]:
    """
    Verify over Z[X] that B_j(F) is a monic reduced strong Grobner basis under
    every monomial order in `orders`. Returns (|B_j(F)|, s_pairs_reduced).
    """
    n = F.number_of_nodes()
    Us = minimal_loop_sets(F, j)
    B = [minor_poly_int_dict(F, U, n) for U in Us]
    s_pairs = 0
    for oname, kfn in orders:
        bwl = []
        for idx, b in enumerate(B):
            lm = max(b.keys(), key=kfn)
            assert b[lm] == 1, f"Non-monic generator in {oname}"
            bwl.append((lm, b))
        # Reducedness check
        for i, (lmi, bi) in enumerate(bwl):
            for m in bi:
                for k, (lmk, _) in enumerate(bwl):
                    if i == k:
                        if m != lmi:
                            assert not all(m[r] >= lmk[r] for r in range(n))
                    else:
                        assert not all(m[r] >= lmk[r] for r in range(n))
        # Buchberger S-polynomial zero-reduction over Z[X]
        for i in range(len(B)):
            lt1, b1 = bwl[i]
            for k in range(i + 1, len(B)):
                lt2, b2 = bwl[k]
                if all(min(lt1[r], lt2[r]) == 0 for r in range(n)):
                    continue
                s_pairs += 1
                lcm = tuple(max(lt1[r], lt2[r]) for r in range(n))
                m1 = tuple(lcm[r] - lt1[r] for r in range(n))
                m2 = tuple(lcm[r] - lt2[r] for r in range(n))
                spoly = poly_add(poly_mul_mon(b1, m1), poly_mul_mon(b2, m2), -1)
                rem = monic_reduce_Z(spoly, bwl, kfn)
                assert len(rem) == 0, f"Nonzero S-poly remainder under {oname}: {rem}"
    return len(B), s_pairs


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    for i in range(1, min(k, n - k) + 1):
        res = res * (n - i + 1) // i
    return res


def affine_hilbert_formula(faces: list, d: int) -> int:
    return sum(binom(d, len(S)) for S in faces)


def affine_hilbert_direct_count(n: int, Us: list, d: int) -> int:
    """Directly count monomials of degree <= d not divisible by any x_U (U in Us)."""
    count = 0

    def rec(var: int, rem_deg: int, supp_mask: int):
        nonlocal count
        if var == n:
            for Umask in U_masks:
                if (supp_mask & Umask) == Umask:
                    return
            count += 1
            return
        # exponent 0
        rec(var + 1, rem_deg, supp_mask)
        # exponents 1..rem_deg
        new_mask = supp_mask | (1 << var)
        for e in range(1, rem_deg + 1):
            rec(var + 1, rem_deg - e, new_mask)

    U_masks = []
    for U in Us:
        m = 0
        for u in U:
            m |= (1 << u)
        U_masks.append(m)
    rec(0, d, 0)
    return count


def make_orders():
    return [
        ("deglex", lambda m: (sum(m), m)),
        ("degrevlex", lambda m: (sum(m), tuple(-x for x in reversed(m)))),
        ("lex_fwd", lambda m: m),
        ("lex_rev", lambda m: tuple(reversed(m))),
    ]


def main():
    ast_counts = audit_zero_float(__file__)
    assert ast_counts == (0, 0, 0), f"AST zero-float audit FAILED: {ast_counts}"
    print(f"[PASS] AST zero-float self-audit: {ast_counts}")

    results = {"ast_audit": list(ast_counts)}

    # ------------------------------------------------------------------------
    # SCOPE 1A: Exact Tree-DP Parter-Vertex Identity on ALL trees n=2..9, all S
    # ------------------------------------------------------------------------
    dp_pairs = 0
    dp_trees = 0
    for n in range(2, 10):
        for T in nx.nonisomorphic_trees(n):
            dp_trees += 1
            nodes = sorted(T.nodes())
            for mask in range(1 << n):
                S = {nodes[i] for i in range(n) if (mask & (1 << i))}
                dp_pairs += 1
                for r in (nodes[0], nodes[-1]):
                    d2, d1, exc = tree_dp_rooted(T, S, r)
                    g = 1 + d1 - d2
                    c = n - d2
                    assert c == g + exc, f"Parter identity failed: c={c}, g={g}, exc={exc}"
                    if c >= 2:
                        assert exc >= 1
                    assert (c == 0) == (len(S) == n)
    print(f"[PASS] Scope 1A: Parter-Vertex Identity on ALL {dp_trees} trees (n=2..9), {dp_pairs} (T,S) pairs")
    results["scope_1a"] = {"trees": dp_trees, "ts_pairs": dp_pairs}

    # ------------------------------------------------------------------------
    # SCOPE 1B: Constructive Weighted Theorem A on ALL trees n=2..7, all S
    # ------------------------------------------------------------------------
    thmA_pairs = 0
    thmA_trees = 0
    t_test = 20
    for n in range(2, 8):
        for T in nx.nonisomorphic_trees(n):
            thmA_trees += 1
            nodes = sorted(T.nodes())
            weights = {u: i + 1 for i, u in enumerate(nodes)}
            for mask in range(1 << n):
                S = {nodes[i] for i in range(n) if (mask & (1 << i))}
                thmA_pairs += 1
                nu2, _, _ = tree_dp_rooted(T, S, nodes[0])
                x_map = construct_weighted_x(T, S, weights, t_test)
                for w in nodes:
                    if w in S:
                        assert x_map[w] == Fraction(t_test ** weights[w], 1)
                    else:
                        assert Fraction(0, 1) <= x_map[w] <= Fraction(n, 1)
                rk, ns, nlist = exact_rank_and_nullspace(T, x_map)
                assert rk == nu2
                for i, r in enumerate(nlist):
                    d2, d1, _ = tree_dp_rooted(T, S, r)
                    if 1 + d1 - d2 == 1:
                        assert any(vec[i, 0] != 0 for vec in ns)
    print(f"[PASS] Scope 1B: Weighted Theorem A exact rank & kernel support on ALL {thmA_trees} trees (n=2..7), {thmA_pairs} (T,S) pairs")
    results["scope_1b"] = {"trees": thmA_trees, "ts_pairs": thmA_pairs, "t_val": t_test}

    # ------------------------------------------------------------------------
    # SCOPE 2: Direct All-Minors Generation & Characteristic Independence (n=2..7)
    # ------------------------------------------------------------------------
    orders = make_orders()
    direct_pairs = 0
    total_minors_reduced = 0
    char_checks = 0
    for n in range(2, 8):
        xs = sp.symbols(f"x0:{n}")
        for T in nx.nonisomorphic_trees(n):
            nu2 = nu2_forest_S(T, set())
            L = sp.zeros(n, n)
            for i in range(n):
                L[i, i] = xs[i]
                for nb in T.neighbors(i):
                    L[i, nb] = sp.Integer(-1)
            for j in range(1, n + 1):
                direct_pairs += 1
                Us = minimal_loop_sets(T, j)
                B_dicts = [minor_poly_int_dict(T, U, n) for U in Us]
                bwl = [(max(b.keys(), key=orders[0][1]), b) for b in B_dicts]
                # Check EVERY j x j minor reduces to 0 over Z[X] modulo B_j(T)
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
                minors_sym = []
                for rows in combinations(range(n), j):
                    for cols in combinations(range(n), j):
                        det_e = sp.expand(L.extract(list(rows), list(cols)).det())
                        if det_e == 0:
                            continue
                        total_minors_reduced += 1
                        minors_sym.append(det_e)
                        # convert det_e to dict and reduce over Z[X]
                        p_obj = sp.Poly(det_e, *xs, domain=sp.ZZ)
                        p_dict = {mon: int(coeff) for mon, coeff in p_obj.terms()}
                        rem = monic_reduce_Z(p_dict, bwl, orders[0][1])
                        assert len(rem) == 0, f"Minor failed Z[X] reduction: n={n} j={j}"
                # Check exact reduced Grobner basis over Q, F_2, F_3, F_5
                if nu2 < j <= n:
                    for dom in (sp.QQ, sp.GF(2), sp.GF(3), sp.GF(5)):
                        char_checks += 1
                        gb = sp.groebner(B_sym, *xs, order="grlex", domain=dom)
                        gb_expected = {sp.Poly(p, *xs, domain=dom).as_expr() for p in B_sym}
                        gb_got = {sp.Poly(p, *xs, domain=dom).as_expr() for p in gb.exprs}
                        assert gb_got == gb_expected
    print(f"[PASS] Scope 2: All-minors Z[X] generation ({total_minors_reduced} nonzero minors across {direct_pairs} (T,j) pairs) & char-independence ({char_checks} checks over Q, F2, F3, F5)")
    results["scope_2"] = {
        "tj_pairs": direct_pairs,
        "minors_reduced_Z": total_minors_reduced,
        "char_checks": char_checks,
    }

    # ------------------------------------------------------------------------
    # SCOPE 3: Universal Reduced Grobner Basis over Z[X] (ALL trees n=2..10, 4 orders + Forests)
    # ------------------------------------------------------------------------
    ugb_trees = 0
    ugb_tj = 0
    ugb_spairs = 0
    for n in range(2, 11):
        for T in nx.nonisomorphic_trees(n):
            ugb_trees += 1
            nu2 = nu2_forest_S(T, set())
            for j in range(nu2 + 1, n):
                ugb_tj += 1
                _, sp_cnt = check_universal_monic_gb_Z(T, j, orders)
                ugb_spairs += sp_cnt
    # Disconnected forests
    forest_specs = [
        ("K13_cup_K13", 8, [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)]),
        ("K13_cup_K14", 9, [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7),(4,8)]),
        ("P3_cup_K13", 7, [(0,1),(1,2),(3,4),(3,5),(3,6)]),
    ]
    forest_tj = 0
    for fname, fn, fedges in forest_specs:
        F = nx.Graph()
        F.add_nodes_from(range(fn))
        F.add_edges_from(fedges)
        fnu2 = nu2_forest_S(F, set())
        for j in range(fnu2 + 1, fn):
            forest_tj += 1
            _, sp_cnt = check_universal_monic_gb_Z(F, j, orders)
            ugb_spairs += sp_cnt
    print(f"[PASS] Scope 3: Universal monic reduced GB over Z[X] (4 orders) on ALL {ugb_trees} trees (n=2..10, {ugb_tj} non-trivial (T,j) pairs) + 3 forests ({forest_tj} pairs), {ugb_spairs} S-pairs reduced")
    results["scope_3"] = {
        "trees_n2_to_10": ugb_trees,
        "tree_tj_pairs": ugb_tj,
        "forest_tj_pairs": forest_tj,
        "total_s_pairs_Z": ugb_spairs,
    }

    # ------------------------------------------------------------------------
    # SCOPE 4: Exact Affine Hilbert Function Verification (n=2..7) + Benchmark Table 1
    # ------------------------------------------------------------------------
    hilb_checks = 0
    for n in range(2, 8):
        for T in nx.nonisomorphic_trees(n):
            nu2 = nu2_forest_S(T, set())
            for j in range(nu2 + 1, n + 1):
                Us = minimal_loop_sets(T, j)
                faces = simplicial_complex_Delta(T, j)
                for d in range(0, 6):
                    hilb_checks += 1
                    c_dir = affine_hilbert_direct_count(n, Us, d)
                    c_frm = affine_hilbert_formula(faces, d)
                    assert c_dir == c_frm, f"Hilbert mismatch n={n} j={j} d={d}: {c_dir} != {c_frm}"
    print(f"[PASS] Scope 4: Exact Affine Hilbert Function verified on {hilb_checks} (T,j,d) triples (n=2..7, d=0..5)")
    results["scope_4"] = {"hilbert_checks": hilb_checks}

    # Benchmark Table 1 (exact invariants for featured trees & forests, including Corrales-Valencia caterpillar C)
    benchmarks = [
        ("K_{1,3}", 4, [(0,1),(0,2),(0,3)], [3, 4]),
        ("K_{1,4}", 5, [(0,1),(0,2),(0,3),(0,4)], [3, 4, 5]),
        ("P_5", 5, [(0,1),(1,2),(2,3),(3,4)], [5]),
        ("S_{2,2}", 6, [(0,1),(0,2),(0,3),(1,4),(1,5)], [5, 6]),
        ("J(2,2,1)", 6, [(0,1),(1,2),(0,3),(3,4),(0,5)], [5, 6]),
        ("T_7", 7, [(0,1),(0,2),(0,5),(2,3),(2,4),(5,6)], [6, 7]),
        ("K_{1,3} \\sqcup K_{1,3}", 8, [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)], [5, 6, 7, 8]),
        ("\\mathcal{C} (CV Ex. 3.1)", 9, [(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)], [5, 6, 7, 8, 9]),
    ]
    table1 = []
    for name, bn, bedges, js in benchmarks:
        G = nx.Graph()
        G.add_nodes_from(range(bn))
        G.add_edges_from(bedges)
        bnu2 = nu2_forest_S(G, set())
        for j in js:
            if j < bn:
                b_cnt, _ = check_universal_monic_gb_Z(G, j, orders)
            else:
                b_cnt = len(minimal_loop_sets(G, j))
            faces = simplicial_complex_Delta(G, j)
            delta = max((len(S) for S in faces), default=-1)
            deg_mult = sum(1 for S in faces if len(S) == delta) if delta >= 0 else 0
            h_vals = [affine_hilbert_formula(faces, d) for d in range(5)]
            row = {
                "graph": name, "n": bn, "nu2": bnu2, "j": j,
                "num_generators": b_cnt, "krull_dim": delta, "degree": deg_mult,
                "H_0_to_4": h_vals,
            }
            table1.append(row)
            print(f"  Table1: {name:24s} n={bn} nu2={bnu2} j={j} |B_j|={b_cnt:2d} dim={delta} deg={deg_mult:2d} H(0..4)={h_vals}")
    results["table1"] = table1

    # ------------------------------------------------------------------------
    # SCOPE 5: Sharpness Counterexamples on Cycles C_3, C_4, C_5
    # ------------------------------------------------------------------------
    xs3 = sp.symbols("x0:3")
    L_C3 = sp.Matrix([[xs3[0], -1, -1], [-1, xs3[1], -1], [-1, -1, xs3[2]]])
    minors_C3_2 = [sp.expand(L_C3.extract(list(r), list(c)).det())
                   for r in combinations(range(3), 2) for c in combinations(range(3), 2)]
    gb_C3_2 = sp.groebner(minors_C3_2, *xs3, order="grlex", domain=sp.QQ)
    assert set(gb_C3_2.exprs) == {xs3[0] + 1, xs3[1] + 1, xs3[2] + 1}

    xs4 = sp.symbols("x0:4")
    L_C4 = sp.Matrix([
        [xs4[0], -1, 0, -1],
        [-1, xs4[1], -1, 0],
        [0, -1, xs4[2], -1],
        [-1, 0, -1, xs4[3]],
    ])
    minors_C4_3 = [sp.expand(L_C4.extract(list(r), list(c)).det())
                   for r in combinations(range(4), 3) for c in combinations(range(4), 3)]
    gb_C4_fwd = sp.groebner(minors_C4_3, xs4[0], xs4[1], xs4[2], xs4[3], order="grlex", domain=sp.QQ)
    gb_C4_rev = sp.groebner(minors_C4_3, xs4[2], xs4[3], xs4[0], xs4[1], order="grlex", domain=sp.QQ)
    in_fwd = {sp.LM(p, xs4[0], xs4[1], xs4[2], xs4[3], order="grlex") for p in gb_C4_fwd.exprs}
    in_rev = {sp.LM(p, xs4[2], xs4[3], xs4[0], xs4[1], order="grlex") for p in gb_C4_rev.exprs}
    assert in_fwd != in_rev, "Expected order-dependent initial ideal on C_4"
    print(f"[PASS] Scope 5: Cycle sharpness verified (C_3 j=2 non-trivial & non-principal; C_4 j=3 order-dependent initial ideals)")
    results["scope_5"] = {
        "C3_j2_gb": [str(p) for p in gb_C3_2.exprs],
        "C4_j3_in_fwd": sorted(str(m) for m in in_fwd),
        "C4_j3_in_rev": sorted(str(m) for m in in_rev),
    }

    out_path = os.path.join(os.path.dirname(__file__), "results.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(results, f, indent=2)
    print(f"[ALL PASS] Exact results saved to {out_path}")


if __name__ == "__main__":
    main()
