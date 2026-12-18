/-
  CriticalIdealsForests/RootedTree.lean
  Pure-Init Lean 4.36.0 formalization of the exact Tree-DP Parter-Vertex
  Identity and Dichotomy for partially-looped trees T^{\ell(S)}.
-/

namespace CriticalIdealsForests

/-- A rooted tree whose vertices carry a Boolean membership flag for S ⊆ V(T). -/
inductive RTree : Type where
  | node (inS : Bool) (children : List RTree) : RTree
  deriving Repr

mutual
  /-- Number of vertices in a rooted tree. -/
  def verts : RTree → Nat
    | .node _ cs => 1 + vertsList cs

  def vertsList : List RTree → Nat
    | [] => 0
    | c :: cs => verts c + vertsList cs
end

mutual
  /-- Maximum 2-matching size ν_2(T^{\ell(S)}). -/
  def nu2 : RTree → Nat
    | .node inS cs =>
      let b := nu2List cs
      let m := mDownList cs
      if inS then b + max 1 (min m 2) else b + min m 2

  /-- Maximum 2-matching size ν_2^{(1)}(T^{\ell(S)}, r) with deg(r) ≤ 1. -/
  def nu2_1 : RTree → Nat
    | .node _ cs => nu2List cs + min (mDownList cs) 1

  def nu2List : List RTree → Nat
    | [] => 0
    | c :: cs => nu2 c + nu2List cs

  /-- Number of children with gain(c) = 1 + ν_2^{(1)}(c) - ν_2(c) = 1. -/
  def mDownList : List RTree → Nat
    | [] => 0
    | c :: cs => (1 + nu2_1 c - nu2 c) + mDownList cs
end

/-- Root gain g(T, S, r) = 1 + ν_2^{(1)}(T^{\ell(S)}, r) - ν_2(T^{\ell(S)}). -/
def gain (t : RTree) : Nat :=
  1 + nu2_1 t - nu2 t

/-- Combinatorial corank c(T, S) = |V(T)| - ν_2(T^{\ell(S)}). -/
def corank (t : RTree) : Nat :=
  verts t - nu2 t

mutual
  /-- Total Parter excess ∑_{u ∈ V(T)} max(0, m_down(u) - 1). -/
  def parterExcess : RTree → Nat
    | .node _ cs => (mDownList cs - 1) + parterExcessList cs

  def parterExcessList : List RTree → Nat
    | [] => 0
    | c :: cs => parterExcess c + parterExcessList cs
end

mutual
  /-- Predicate: every vertex of the tree belongs to S. -/
  def allInS : RTree → Bool
    | .node inS cs => inS && allInSList cs

  def allInSList : List RTree → Bool
    | [] => true
    | c :: cs => allInS c && allInSList cs
end

/-- Basic inequalities on ν_2 and ν_2^{(1)} for every rooted tree. -/
theorem nu2_1_le_nu2 : (t : RTree) → nu2_1 t ≤ nu2 t
  | .node inS cs => by
    cases inS <;> simp only [nu2_1, nu2, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem nu2_le_nu2_1_succ : (t : RTree) → nu2 t ≤ nu2_1 t + 1
  | .node inS cs => by
    cases inS <;> simp only [nu2_1, nu2, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem gain_le_one (t : RTree) : gain t ≤ 1 := by
  have h := nu2_1_le_nu2 t
  unfold gain
  omega

-- Combined induction proving ν_2(t) ≤ verts(t) and the exact Parter-vertex identity.
mutual
  theorem nu2_le_verts_and_identity :
      (t : RTree) → (nu2 t ≤ verts t) ∧ (corank t = gain t + parterExcess t)
    | .node inS cs => by
      have ih := nu2List_le_vertsList_and_identity cs
      have hle : nu2List cs ≤ vertsList cs := ih.1
      have hid : vertsList cs - nu2List cs = mDownList cs + parterExcessList cs := ih.2
      constructor
      · cases inS <;> simp only [nu2, verts, Bool.false_eq_true, ↓reduceIte] <;> omega
      · cases inS <;> simp only [corank, gain, parterExcess, nu2, nu2_1, verts, Bool.false_eq_true, ↓reduceIte] <;> omega

  theorem nu2List_le_vertsList_and_identity :
      (cs : List RTree) →
        (nu2List cs ≤ vertsList cs) ∧
        (vertsList cs - nu2List cs = mDownList cs + parterExcessList cs)
    | [] => by
      simp [nu2List, vertsList, mDownList, parterExcessList]
    | c :: cs => by
      have ih1 := nu2_le_verts_and_identity c
      have ih2 := nu2List_le_vertsList_and_identity cs
      have hc1 : nu2 c ≤ verts c := ih1.1
      have hc2 : verts c - nu2 c = gain c + parterExcess c := ih1.2
      have hcs1 : nu2List cs ≤ vertsList cs := ih2.1
      have hcs2 : vertsList cs - nu2List cs = mDownList cs + parterExcessList cs := ih2.2
      constructor
      · simp only [nu2List, vertsList]
        omega
      · simp only [nu2List, vertsList, mDownList, parterExcessList]
        unfold gain at hc2
        omega
end

/-- For every rooted tree and subset S, ν_2(T^{\ell(S)}) ≤ |V(T)|. -/
theorem nu2_le_verts (t : RTree) : nu2 t ≤ verts t :=
  (nu2_le_verts_and_identity t).1

/-- Master Tree-DP Parter-Vertex Identity: c(T, S) = g(T, S, r) + ∑_u max(0, m_down(u) - 1). -/
theorem corank_identity (t : RTree) : corank t = gain t + parterExcess t :=
  (nu2_le_verts_and_identity t).2

/-- Parter-Vertex Dichotomy: if c(T, S) ≥ 2, then some vertex has m_down(u) ≥ 2. -/
theorem parter_vertex_dichotomy (t : RTree) (h : 2 ≤ corank t) : 1 ≤ parterExcess t := by
  have hid := corank_identity t
  have hg := gain_le_one t
  omega

/-- If no vertex has m_down(u) ≥ 2, then c(T, S) ≤ 1. -/
theorem no_parter_corank_le_one (t : RTree) (h : parterExcess t = 0) : corank t ≤ 1 := by
  have hid := corank_identity t
  have hg := gain_le_one t
  omega

/-- If no vertex has m_down(u) ≥ 2 and c(T, S) = 1, then the root has gain 1. -/
theorem no_parter_root_gain (t : RTree) (h0 : parterExcess t = 0) (h1 : corank t = 1) :
    gain t = 1 := by
  have hid := corank_identity t
  omega

-- Corank vanishes if and only if S = V(T).
mutual
  theorem corank_zero_iff_allInS : (t : RTree) → (corank t = 0 ↔ allInS t = true)
    | .node inS cs => by
      have ih := corankList_zero_iff_allInSList cs
      have hle := (nu2List_le_vertsList_and_identity cs).1
      have hid := (nu2List_le_vertsList_and_identity cs).2
      cases inS with
      | false =>
        simp only [corank, verts, nu2, allInS, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        constructor
        · intro h
          omega
        · intro h
          cases h
      | true =>
        simp only [corank, verts, nu2, allInS, ↓reduceIte, Bool.true_and]
        constructor
        · intro h
          exact ih.mp (by omega)
        · intro h
          have hsub : vertsList cs - nu2List cs = 0 := ih.mpr h
          omega

  theorem corankList_zero_iff_allInSList :
      (cs : List RTree) → (vertsList cs - nu2List cs = 0 ↔ allInSList cs = true)
    | [] => by simp [vertsList, nu2List, allInSList]
    | c :: cs => by
      have ih1 := corank_zero_iff_allInS c
      have ih2 := corankList_zero_iff_allInSList cs
      have hle1 := nu2_le_verts c
      have hle2 := (nu2List_le_vertsList_and_identity cs).1
      simp only [vertsList, nu2List, allInSList, Bool.and_eq_true]
      unfold corank at ih1
      constructor
      · intro h
        exact ⟨ih1.mp (by omega), ih2.mp (by omega)⟩
      · intro ⟨h1, h2⟩
        have a1 := ih1.mpr h1
        have a2 := ih2.mpr h2
        omega
end

end CriticalIdealsForests
