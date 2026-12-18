# Universal Reduced Grobner Bases of Critical Ideals of Trees and Forests

Complete unconditional resolution of **Conjecture 4.11** of Hugo Corrales and Carlos E. Valencia (*Critical ideals of trees*, `arXiv:1504.06239v2`, 2015/2017) for every finite simple forest $F = (V, E)$ on $n \ge 1$ vertices, every $1 \le j \le n$, every nonzero commutative ring $R$ with unity (in particular $R = \mathbb{Z}$ and every field $\mathbb{F}$ of arbitrary characteristic), and every monomial order $\prec$ on $R[X]$.

**Author:** Lluis Eriksson  
**License:** MIT (`LICENSE`)

## Main Result

Let $\mathcal{U}_j^*(F) = \min_\subseteq \{U \subseteq V : |U| + \nu_2(F \setminus U) \ge j\}$ and $\mathcal{B}_j(F) = \{d_F(U) : U \in \mathcal{U}_j^*(F)\}$, where $d_F(U) = \det L(F[U], X)$. Then:

1. **Exact generation & corank:** $I_j(F, X) = \langle \mathcal{B}_j(F) \rangle_{R[X]}$, and $I_j(F, X) = R[X] \iff j \le \nu_2(F)$.
2. **Universal strong reduced Grobner basis:** For every monomial order $\prec$, $\mathcal{B}_j(F)$ is a strong monic reduced Grobner basis of $I_j(F, X)$ over $R[X]$ (the unique reduced Grobner basis when $R$ is a field).
3. **Order- and ring-independent squarefree initial ideal:** $\operatorname{in}_\prec(I_j(F, X)) = \operatorname{in}_w(I_j(F, X)) = I_{\Delta_j(F)}$ for every monomial order $\prec$ and every strictly positive weight vector $w \in \mathbb{R}_{>0}^V$ (maximum-weight convention), where $\Delta_j(F) = \{S \subseteq V : \nu_2(F^{\ell(S)}) \le j - 1\}$.
4. **Radicality, affine Hilbert function, Krull dimension, and affine degree:** Over every field $\mathbb{F}$, $I_j(F, X)$ is radical, $H^{\mathrm{aff}}_{\mathbb{F}[X]/I_j(F,X)}(d) = \sum_{S \in \Delta_j(F)} \binom{d}{|S|}$ identically for all $d \ge 0$, and for $\nu_2(F) < j \le n$, $\dim(\mathbb{F}[X]/I_j(F,X)) = \delta = \max\{|S| : \nu_2(F^{\ell(S)}) \le j - 1\}$ with Hilbert-polynomial multiplicity (affine degree) $f_{\delta - 1}(\Delta_j(F))$.
5. **Sharpness:** Fails on cycles $C_3$ ($j = 2$) and $C_4$ ($j = 3$).

## Reproducibility

```bash
sha256sum --check SHA256SUMS
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -q tests/test_suite.py
python scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean > axioms.out && cd .. && python scripts/check_lean_audit.py
```
