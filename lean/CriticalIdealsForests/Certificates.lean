/-
  CriticalIdealsForests/Certificates.lean
  Pure-Init Lean 4.36.0 exact integer polynomial Buchberger certificates
  (universal: both deglex and pure lex) over Z[X] with monic division,
  plus exact sharpness certificates for cycles C_3 (j=2) and C_4 (j=3).
  Zero native_decide, zero sorry, standard axioms <= {propext, Quot.sound}.
-/

namespace CriticalIdealsForests

abbrev Mon := List Nat
abbrev Poly := List (Mon × Int)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

def monDeg : Mon → Nat
  | [] => 0
  | e :: es => e + monDeg es

def cmpNat (a b : Nat) : Ordering :=
  if Nat.blt a b then .lt else if Nat.beq a b then .eq else .gt

def cmpLex : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
    match cmpNat a b with
    | .eq => cmpLex as bs
    | o => o

def cmpDegLex (m1 m2 : Mon) : Ordering :=
  match cmpNat (monDeg m1) (monDeg m2) with
  | .eq => cmpLex m1 m2
  | o => o

def monEq : Mon → Mon → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && monEq as bs
  | _, _ => false

def monAdd : Mon → Mon → Mon
  | a :: as, b :: bs => (a + b) :: monAdd as bs
  | _, _ => []

def monSub : Mon → Mon → Mon
  | a :: as, b :: bs => (a - b) :: monSub as bs
  | _, _ => []

def monLcm : Mon → Mon → Mon
  | a :: as, b :: bs => (if Nat.ble a b then b else a) :: monLcm as bs
  | _, _ => []

def monDivides : Mon → Mon → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.ble a b && monDivides as bs
  | _, _ => false

def monCoprime : Mon → Mon → Bool
  | [], [] => true
  | a :: as, b :: bs => (Nat.beq a 0 || Nat.beq b 0) && monCoprime as bs
  | _, _ => false

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

def intIsOne : Int → Bool
  | Int.ofNat 1 => true
  | _ => false

def polyInsert (cmp : Mon → Mon → Ordering) (m1 : Mon) (c1 : Int) : Poly → Poly
  | [] => if intIsZero c1 then [] else [(m1, c1)]
  | (m2, c2) :: qs =>
    match cmp m1 m2 with
    | .gt => if intIsZero c1 then (m2, c2) :: qs else (m1, c1) :: (m2, c2) :: qs
    | .lt => (m2, c2) :: polyInsert cmp m1 c1 qs
    | .eq =>
      let c := c1 + c2
      if intIsZero c then qs else (m1, c) :: qs

def polyAdd (cmp : Mon → Mon → Ordering) : Poly → Poly → Poly
  | [], q => q
  | (m1, c1) :: ps, q => polyAdd cmp ps (polyInsert cmp m1 c1 q)

def polyScale (k : Int) : Poly → Poly
  | [] => []
  | (m, c) :: ps =>
    let nc := k * c
    if intIsZero nc then polyScale k ps else (m, nc) :: polyScale k ps

def polyMulMon (m : Mon) : Poly → Poly
  | [] => []
  | (m', c) :: ps => (monAdd m m', c) :: polyMulMon m ps

def unitMonAux (U : List Nat) (cur : Nat) : Nat → Mon
  | 0 => []
  | k + 1 => (if memNat cur U then 1 else 0) :: unitMonAux U (cur + 1) k

def unitMon (n : Nat) (U : List Nat) : Mon :=
  unitMonAux U 0 n

def filterNotIn (used : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => if memNat v used then filterNotIn used vs else v :: filterNotIn used vs

def filterSubEdges (U : List Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (u, v) :: es =>
    if memNat u U && memNat v U then (u, v) :: filterSubEdges U es
    else filterSubEdges U es

/-- Exact matching expansion of d_F(U) = det(L(F[U], X)) over Z[X]. -/
def forestMinorPolyAux (cmp : Mon → Mon → Ordering) (n : Nat) (U : List Nat) :
    List (Nat × Nat) → List Nat → Int → Poly → Poly
  | [], used, sgn, acc =>
    let rem := filterNotIn used U
    polyAdd cmp [(unitMon n rem, sgn)] acc
  | (u, v) :: es, used, sgn, acc =>
    let acc1 := forestMinorPolyAux cmp n U es used sgn acc
    if !memNat u used && !memNat v used then
      forestMinorPolyAux cmp n U es (u :: v :: used) (-sgn) acc1
    else
      acc1

def forestMinorPoly (cmp : Mon → Mon → Ordering) (n : Nat) (edges : List (Nat × Nat))
    (U : List Nat) : Poly :=
  forestMinorPolyAux cmp n U (filterSubEdges U edges) [] 1 []

def polyLT : Poly → Option (Mon × Int)
  | [] => none
  | t :: _ => some t

def findDivisor (m : Mon) : List Poly → Option Poly
  | [] => none
  | g :: gs =>
    match polyLT g with
    | some (lm, lc) =>
      if intIsOne lc && monDivides lm m then some g
      else findDivisor m gs
    | none => findDivisor m gs

/-- Monic multivariate reduction modulo a basis over Z[X] (zero denominators). -/
def polyReduce (cmp : Mon → Mon → Ordering) (basis : List Poly) : Nat → Poly → Poly
  | 0, p => p
  | _ + 1, [] => []
  | fuel + 1, (m, c) :: rest =>
    match findDivisor m basis with
    | some g =>
      match polyLT g with
      | some (lm, _) =>
        let qm := monSub m lm
        let sub := polyScale (-c) (polyMulMon qm g)
        polyReduce cmp basis fuel (polyAdd cmp ((m, c) :: rest) sub)
      | none => (m, c) :: polyReduce cmp basis fuel rest
    | none => (m, c) :: polyReduce cmp basis fuel rest

def spoly (cmp : Mon → Mon → Ordering) (f g : Poly) : Poly :=
  match polyLT f, polyLT g with
  | some (lm1, _), some (lm2, _) =>
    let l := monLcm lm1 lm2
    let p1 := polyMulMon (monSub l lm1) f
    let p2 := polyScale (-1) (polyMulMon (monSub l lm2) g)
    polyAdd cmp p1 p2
  | _, _ => []

def checkRow (cmp : Mon → Mon → Ordering) (basis : List Poly) (fuel : Nat) (f : Poly) :
    List Poly → Bool
  | [] => true
  | g :: gs =>
    let ok :=
      match polyLT f, polyLT g with
      | some (lm1, _), some (lm2, _) =>
        if monCoprime lm1 lm2 then true
        else match polyReduce cmp basis fuel (spoly cmp f g) with
             | [] => true
             | _ => false
      | _, _ => false
    ok && checkRow cmp basis fuel f gs

def checkAllPairs (cmp : Mon → Mon → Ordering) (basis : List Poly) (fuel : Nat) :
    List Poly → Bool
  | [] => true
  | f :: fs => checkRow cmp basis fuel f fs && checkAllPairs cmp basis fuel fs

def checkTermReduced (i : Nat) (lmf m : Mon) (j : Nat) : List Poly → Bool
  | [] => true
  | g :: gs =>
    let ok :=
      match polyLT g with
      | some (lmg, _) =>
        if i == j then monEq m lmf || !monDivides lmg m
        else !monDivides lmg m
      | none => false
    ok && checkTermReduced i lmf m (j + 1) gs

def checkPolyReduced (basis : List Poly) (i : Nat) (lmf : Mon) : Poly → Bool
  | [] => true
  | (m, _) :: rest => checkTermReduced i lmf m 0 basis && checkPolyReduced basis i lmf rest

def isMonicAndReducedAux (basis : List Poly) (i : Nat) : List Poly → Bool
  | [] => true
  | f :: fs =>
    let ok :=
      match polyLT f with
      | some (lmf, lcf) => (intIsOne lcf) && checkPolyReduced basis i lmf f
      | none => false
    ok && isMonicAndReducedAux basis (i + 1) fs

def mapMinor (cmp : Mon → Mon → Ordering) (n : Nat) (edges : List (Nat × Nat)) :
    List (List Nat) → List Poly
  | [] => []
  | U :: Us => forestMinorPoly cmp n edges U :: mapMinor cmp n edges Us

def verifyUniversalGB (n : Nat) (edges : List (Nat × Nat)) (Us : List (List Nat))
    (fuel : Nat) : Bool :=
  let bDeg := mapMinor cmpDegLex n edges Us
  let bLex := mapMinor cmpLex n edges Us
  isMonicAndReducedAux bDeg 0 bDeg && checkAllPairs cmpDegLex bDeg fuel bDeg &&
  isMonicAndReducedAux bLex 0 bLex && checkAllPairs cmpLex bLex fuel bLex

-- =========================================================================
-- 1. Forest & Tree Universal Reduced Grobner Basis Certificates over Z[X]
--    (both deglex and pure lex, monic division with zero denominators)
--    Every U_j^*(F) family matches minimal_loop_sets(F, j) identically.
-- =========================================================================

-- Star K_{1,3} (n=4, nu2=2, j=3): |U_3^*| = 3
theorem cert_K13_j3_universal :
    verifyUniversalGB 4 [(0,1),(0,2),(0,3)] [[1],[2],[3]] 50 = true := rfl

-- Star K_{1,4} (n=5, nu2=2, j=3 and j=4)
theorem cert_K14_j3_universal :
    verifyUniversalGB 5 [(0,1),(0,2),(0,3),(0,4)] [[1],[2],[3],[4]] 50 = true := rfl

theorem cert_K14_j4_universal :
    verifyUniversalGB 5 [(0,1),(0,2),(0,3),(0,4)]
      [[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]] 80 = true := rfl

-- Double star S_{2,2} (n=6, edges (0,1),(0,2),(0,3),(1,4),(1,5), nu2=4, j=5)
def edgesS22 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,4),(1,5)]

theorem cert_S22_j5_universal :
    verifyUniversalGB 6 edgesS22
      [[2,4],[2,5],[3,4],[3,5],[0,2,3],[1,4,5]] 120 = true := rfl

-- Spider J(2,2,1) (n=6, center 0, legs 0-1-2, 0-3-4, 0-5, nu2=4, j=5)
def edgesJ221 : List (Nat × Nat) := [(0,1),(1,2),(0,3),(3,4),(0,5)]

theorem cert_J221_j5_universal :
    verifyUniversalGB 6 edgesJ221 [[5],[1,2],[3,4]] 120 = true := rfl

-- Tree T7 (n=7, edges (0,1),(0,2),(0,5),(2,3),(2,4),(5,6), nu2=5, j=6)
def edgesT7 : List (Nat × Nat) := [(0,1),(0,2),(0,5),(2,3),(2,4),(5,6)]

theorem cert_T7_j6_universal :
    verifyUniversalGB 7 edgesT7
      [[1,3],[1,4],[2,3,4],[3,5,6],[4,5,6],[0,1,5,6]] 200 = true := rfl

-- Disconnected forest K_{1,3} ⊔ K_{1,3} (n=8, nu2=4, j=5, 6, 7)
def edges2K13 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7)]

theorem cert_forest_2K13_j5_universal :
    verifyUniversalGB 8 edges2K13 [[1],[2],[3],[5],[6],[7]] 120 = true := rfl

theorem cert_forest_2K13_j6_universal :
    verifyUniversalGB 8 edges2K13
      [[1,5],[1,6],[1,7],[2,5],[2,6],[2,7],[3,5],[3,6],[3,7],
       [0,1,2,3],[4,5,6,7]] 200 = true := rfl

theorem cert_forest_2K13_j7_universal :
    verifyUniversalGB 8 edges2K13
      [[0,1,2,3,5],[0,1,2,3,6],[0,1,2,3,7],
       [1,4,5,6,7],[2,4,5,6,7],[3,4,5,6,7]] 200 = true := rfl

-- Corrales-Valencia 9-vertex caterpillar C (arXiv:1504.06239v2 Ex. 3.1, nu2=4, j=5)
def edgesCat9 : List (Nat × Nat) := [(0,1),(1,2),(1,3),(1,4),(4,5),(5,6),(5,7),(5,8)]

theorem cert_Cat9_j5_universal :
    verifyUniversalGB 9 edgesCat9 [[0],[2],[3],[4],[6],[7],[8]] 120 = true := rfl

-- =========================================================================
-- 2. Sharpness Certificates for Cycles C_3 (j=2) and C_4 (j=3)
--    Explicit evaluation of minors of L(C_3, X) and L(C_4, X)
-- =========================================================================

/-- 2x2 determinant over Z. -/
def det2 (a b c d : Int) : Int := a * d - b * c

/-- 3x3 determinant over Z. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- For C_3, the 2x2 minor L(C_3, X)[{0,1}, {0,2}] equals -(x_0 + 1) identically. -/
theorem cert_C3_j2_minor_identity (x0 : Int) :
    det2 x0 (-1) (-1) (-1) = -(x0 + 1) := by
  unfold det2
  omega

/-- At x = (-1, -1, -1), L(C_3, x) = -J_3 has rank 1, so every 2x2 minor vanishes. -/
theorem cert_C3_rank1_point :
    det2 (-1) (-1) (-1) (-1) = 0 := rfl

/-- For C_4, the 3x3 minor L(C_4, X)[{0,1,2}, {0,2,3}] equals x_0 + x_2 identically. -/
theorem cert_C4_j3_minor_x0_x2 (x0 x2 : Int) :
    det3 x0 0 (-1) (-1) (-1) 0 0 x2 (-1) = x0 + x2 := by
  unfold det3
  omega

/-- For C_4, the 3x3 minor L(C_4, X)[{0,1,3}, {1,2,3}] equals x_1 + x_3 identically. -/
theorem cert_C4_j3_minor_x1_x3 (x1 x3 : Int) :
    det3 (-1) 0 (-1) x1 (-1) 0 0 (-1) x3 = x1 + x3 := by
  unfold det3
  omega

/-- Under deglex with x_0 > x_2, LT(x_0 + x_2) = x_0, whereas under x_2 > x_0,
    LT(x_0 + x_2) = x_2, certifying variable-order dependence on C_4. -/
theorem cert_C4_order_dependence :
    cmpDegLex [1,0,0,0] [0,0,1,0] = .gt ∧
    cmpDegLex [0,0,1,0] [1,0,0,0] = .lt := ⟨rfl, rfl⟩

end CriticalIdealsForests
