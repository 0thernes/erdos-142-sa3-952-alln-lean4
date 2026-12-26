import SA3AllN.DisjointEasyAnd111

/-!
# Base Definitions & Fast Closed-Form Evaluator for Disjoint Mask `000`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
-/

namespace SA3AllN

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## Section 1. Fast Closed-Form Mask-000 Evaluator -/

def lift8_000_fast (d x y z : Int) : Int :=
  16860 - 2 * triW952 (triTag952 x y z)
    - (triW952 (triTag952 x y 0) + triW952 (triTag952 x z 0) + triW952 (triTag952 y z 0) - quadW952 x y z 0)
    - (triW952 (triTag952 x y d) + triW952 (triTag952 x z d) + triW952 (triTag952 y z d) - quadW952 x y z d)
    - (triW952 (triTag952 x y (2 * d)) + triW952 (triTag952 x z (2 * d)) + triW952 (triTag952 y z (2 * d)) - quadW952 x y z (2 * d))

theorem lift8_000_fast_eq (d x y z : Int)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    lift8_952 0 d x y z false false false = lift8_000_fast d x y z := by
  have h := lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 false false false
  dsimp only at h
  unfold lift8_000_fast
  omega

/-! ## Section 2. Universal 4-Point Bound (324 cases) -/

theorem pos1237_168_nonzero :
    pos1237_168.all (fun r => decide (r ≠ 0 ∧ r ≠ 168)) = true := by decide

theorem fourPt_2hits_ok :
    pos1237_168.all (fun r1 =>
      pos1237_168.all (fun r2 =>
        if r1 == 0 || r1 == 168 || r2 == 0 || r2 == 168 || r1 == r2 then true
        else
          let tU := triTag952 168 r1 r2
          let lhs := 2 * triW952 tU + triW952 (triTag952 0 168 r1) +
            triW952 (triTag952 0 168 r2) + triW952 (triTag952 0 r1 r2) - quadW952 0 168 r1 r2
          let rhs := if tU == 4 then (8748 : Int) else 7780
          decide (lhs ≤ rhs))) = true := by decide

/-! ## Section 3. Exact Integer Cramer Certificates for Subcase 1c (`(1,1,1)` with `tU ∈ {4,5,6}`) -/

def check111Triple (r0 r1 r2 : Int) : Bool :=
  let det := (168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2
  if det == 0 then true
  else
    let X0 := 168 * r0 * (r2 - 2 * r1)
    let Y0 := -168 * (168 - r0) * (r2 - 2 * r1)
    let Z0 := 168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1))
    let (D, X, Y, Z) := if det < 0 then (-det, -X0, -Y0, -Z0) else (det, X0, Y0, Z0)
    if X == 0 || X == D || X == 2 * D || Y == 0 || Y == D || Y == 2 * D ||
       Z == 0 || Z == D || Z == 2 * D || X == Y || X == Z || Y == Z then true
    else
      let tU := triTag952 X Y Z
      if tU == 4 || tU == 5 || tU == 6 then
        decide (0 ≤ lift8_952 0 D X Y Z false false false)
      else true

def check111Degen (r0 r1 r2 : Int) : Bool :=
  let det := (168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2
  if det != 0 || r2 != 2 * r1 then true
  else
    pos1237_168.all (fun r3 =>
      let det2 := 168 * r0 - r1 * r3
      if det2 == 0 then true
      else
        let X0 := 168 * r0
        let Y0 := -168 * (168 - r0)
        let Z0 := 168 * (r0 - r3)
        let (D, X, Y, Z) := if det2 < 0 then (-det2, -X0, -Y0, -Z0) else (det2, X0, Y0, Z0)
        if X == 0 || X == D || X == 2 * D || Y == 0 || Y == D || Y == 2 * D ||
           Z == 0 || Z == D || Z == 2 * D || X == Y || X == Z || Y == Z then true
        else decide (0 ≤ lift8_952 0 D X Y Z false false false))

theorem case1c_111_c0 :
    (pos1237_168.take 6).all (fun r0 =>
      pos1237_168.all (fun r1 =>
        pos1237_168.all (fun r2 => check111Triple r0 r1 r2))) = true := by decide

theorem case1c_111_c1 :
    ((pos1237_168.drop 6).take 6).all (fun r0 =>
      pos1237_168.all (fun r1 =>
        pos1237_168.all (fun r2 => check111Triple r0 r1 r2))) = true := by decide

theorem case1c_111_c2 :
    (pos1237_168.drop 12).all (fun r0 =>
      pos1237_168.all (fun r1 =>
        pos1237_168.all (fun r2 => check111Triple r0 r1 r2))) = true := by decide

theorem case1c_111_all_ok :
    pos1237_168.all (fun r0 =>
      pos1237_168.all (fun r1 =>
        pos1237_168.all (fun r2 => check111Triple r0 r1 r2))) = true := by
  have hgen : ∀ (P : Int → Bool),
      (pos1237_168.take 6).all P = true →
      ((pos1237_168.drop 6).take 6).all P = true →
      (pos1237_168.drop 12).all P = true →
      pos1237_168.all P = true := by
    intro P h0 h1 h2
    have hcov : pos1237_168 =
        pos1237_168.take 6 ++ ((pos1237_168.drop 6).take 6 ++ pos1237_168.drop 12) := by decide
    rw [hcov, List.all_append, List.all_append, h0, h1, h2]
    rfl
  exact hgen _ case1c_111_c0 case1c_111_c1 case1c_111_c2

theorem case1c_111_degen_ok :
    pos1237_168.all (fun r0 =>
      pos1237_168.all (fun r1 =>
        pos1237_168.all (fun r2 => check111Degen r0 r1 r2))) = true := by decide

/-! ## Section 4. Case 2b Pair Chunks & Fast/Exact Bridge -/

def pairs1237Raw : List (Int × Int × Int) := pairsRawFromPos 168 pos1237_168

def pairs1237Chunk0 : List (Int × Int × Int) := [(1, -16, -4), (1, -16, 8), (1, -12, 4), (1, -8, -2), (1, -8, 4), (1, -7, -1), (1, -7, 5), (1, -6, -4), (1, -5, 3), (1, -3, -2), (1, -2, -1), (1, -2, 4), (1, -1, 3), (2, -24, -3), (2, -4, -3), (2, -2, 1), (2, -1, 3), (2, 1, 3), (3, -6, -2), (3, -6, 2)]
def pairs1237Chunk1 : List (Int × Int × Int) := [(3, -3, -1), (3, -3, 1), (3, -2, 4), (3, -1, 2), (3, -1, 7), (3, 1, 4), (4, -24, -3), (4, -20, 1), (4, -4, -3), (4, -4, -1), (4, -1, 2), (4, 1, 3), (5, -32, -4), (5, -32, 16), (5, -16, -2), (5, -16, 8), (5, -14, 2), (5, -14, 7), (5, -11, 3), (5, -11, 13)]
def pairs1237Chunk2 : List (Int × Int × Int) := [(5, -8, -2), (5, -8, 4), (5, -8, 16), (5, -7, 1), (5, -6, -4), (5, -6, -2), (5, -4, -1), (5, -4, 2), (5, -4, 8), (5, -4, 12), (5, -3, -2), (5, -3, -1), (5, -3, 9), (5, -2, 1), (5, -2, 6), (5, -1, 3), (5, -1, 7), (5, 1, 4), (5, 1, 7), (5, 2, 3)]
def pairs1237Chunk3 : List (Int × Int × Int) := [(5, 2, 4), (5, 2, 6), (5, 2, 8), (5, 4, 6), (6, -1, 7), (6, 2, 3), (6, 3, 4), (7, -18, 6), (7, -9, 3), (7, -4, 2), (7, -4, 8), (7, -2, 1), (7, -2, 4), (7, -2, 10), (7, 1, 3), (7, 2, 6), (7, 3, 4), (7, 3, 9), (7, 4, 6), (7, 5, 8)]
def pairs1237Chunk4 : List (Int × Int × Int) := [(7, 6, 8), (8, -4, -1), (8, -1, 2), (8, 4, 7), (8, 6, 9), (9, -6, 2), (9, -3, 1), (9, 1, 3), (9, 1, 8), (9, 2, 6), (9, 2, 16), (9, 6, 8), (9, 6, 10), (10, -14, 7), (10, -8, -1), (10, -4, -1), (10, -4, 17), (10, -2, 1), (10, 1, 4), (10, 2, 3)]
def pairs1237Chunk5 : List (Int × Int × Int) := [(10, 6, 9), (10, 7, 8), (10, 8, 11), (11, -42, 6), (11, -42, 14), (11, -21, 3), (11, -21, 7), (11, -10, 14), (11, -10, 18), (11, -2, 1), (11, -2, 4), (11, -2, 6), (11, -2, 14), (11, -1, 2), (11, -1, 3), (11, -1, 7), (11, 1, 8), (11, 2, 8), (11, 3, 4), (11, 3, 9)]
def pairs1237Chunk6 : List (Int × Int × Int) := [(11, 4, 12), (11, 4, 16), (11, 6, 8), (11, 7, 8), (11, 8, 12), (11, 9, 12), (13, -16, -2), (13, -16, 32), (13, -8, -1), (13, -8, 16), (13, -6, -2), (13, -6, 2), (13, -6, 18), (13, -3, -1), (13, -3, 1), (13, -3, 9), (13, -3, 21), (13, 1, 4), (13, 2, 8), (13, 4, 16)]
def pairs1237Chunk7 : List (Int × Int × Int) := [(13, 5, 12), (13, 9, 12), (13, 10, 12), (13, 10, 14), (15, -98, 14), (15, -49, 7), (15, -34, 22), (15, -2, 6), (15, -1, 3), (15, 7, 8), (15, 12, 16), (15, 14, 16), (17, -14, 2), (17, -14, 28), (17, -7, 1), (17, -7, 14), (17, 1, 3), (17, 2, 6), (17, 3, 24), (17, 10, 18)]
def pairs1237Chunk8 : List (Int × Int × Int) := [(17, 14, 16), (20, -8, -1), (20, -4, -1), (20, 12, 19), (20, 16, 19), (22, -2, 1), (22, 1, 8), (22, 14, 21), (22, 20, 23), (23, -2, 4), (23, -2, 14), (23, -1, 2), (23, -1, 7), (23, 2, 16), (23, 4, 32), (23, 7, 21), (23, 16, 24), (23, 21, 24), (24, -8, -1), (25, -14, 2)]
def pairs1237Chunk9 : List (Int × Int × Int) := [(25, -14, 42), (25, -7, 1), (25, -7, 21), (25, 1, 4), (25, 2, 8), (25, 4, 32), (25, 18, 26), (25, 21, 24), (29, -6, 2), (29, -6, 42), (29, -3, 1), (29, -3, 21), (29, 1, 8), (29, 2, 16), (29, 8, 32), (29, 21, 28), (29, 26, 30), (31, -2, 6), (31, -2, 14), (31, -1, 3)]
def pairs1237Chunk10 : List (Int × Int × Int) := [(31, -1, 7), (31, 3, 24), (31, 6, 48), (31, 7, 28), (31, 24, 32), (31, 28, 32), (48, -8, -1), (48, 40, 47), (57, -14, 2), (57, -14, 98), (57, -7, 1), (57, -7, 49), (57, 1, 8), (57, 2, 16), (57, 8, 64), (57, 49, 56), (57, 50, 58), (63, -2, 14), (63, -1, 7), (63, 56, 64)]

def pairs1237Half : List (Int × Int × Int) :=
  pairs1237Chunk0 ++ pairs1237Chunk1 ++ pairs1237Chunk2 ++ pairs1237Chunk3 ++ pairs1237Chunk4 ++ pairs1237Chunk5 ++ pairs1237Chunk6 ++ pairs1237Chunk7 ++ pairs1237Chunk8 ++ pairs1237Chunk9 ++ pairs1237Chunk10

def pairValid000 (p : Int × Int × Int) : Bool :=
  let (D, U, V) := p
  decide (0 < D) && U != 0 && U != D && U != 2 * D && V != 0 && V != D && V != 2 * D

theorem pairs1237Half_valid : pairs1237Half.all pairValid000 = true := by decide +kernel

theorem pairs1237Half_pos :
    pairs1237Half.all (fun (D, _, _) => decide (0 < D)) = true := by decide +kernel

def candZ1237Raw (D U V : Int) : List Int :=
  pos1237_168.map (fun r => (168 - r) * U + r * V) ++
  pos1237_168.map (fun r => (168 - r) * U) ++
  pos1237_168.map (fun r => (168 - r) * U + r * D) ++
  pos1237_168.map (fun r => (168 - r) * U + 2 * r * D) ++
  pos1237_168.map (fun r => (168 - r) * V) ++
  pos1237_168.map (fun r => (168 - r) * V + r * D) ++
  pos1237_168.map (fun r => (168 - r) * V + 2 * r * D)

def candZ1237Clean (D U V : Int) : List Int :=
  dedupInt ((candZ1237Raw D U V).filter (fun Z =>
    Z != 0 && Z != 168 * D && Z != 336 * D && Z != 168 * U && Z != 168 * V))

theorem mem_candZ1237Clean (D U V Z : Int) (hmem : Z ∈ candZ1237Raw D U V)
    (h0 : Z ≠ 0) (h1 : Z ≠ 168 * D) (h2 : Z ≠ 336 * D) (hx : Z ≠ 168 * U) (hy : Z ≠ 168 * V) :
    Z ∈ candZ1237Clean D U V := by
  rw [candZ1237Clean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx, hy]

def checkPair000 (p : Int × Int × Int) : Bool :=
  let (D, U, V) := p
  (candZ1237Clean D U V).all (fun Z =>
    decide (0 ≤ lift8_952 0 (168 * D) (168 * U) (168 * V) Z false false false))

def checkPair000Fast (p : Int × Int × Int) : Bool :=
  let (D, U, V) := p
  (candZ1237Clean D U V).all (fun Z =>
    decide (0 ≤ lift8_000_fast (168 * D) (168 * U) (168 * V) Z))

theorem checkPair000_of_fast (p : Int × Int × Int)
    (hv : pairValid000 p = true) (hf : checkPair000Fast p = true) :
    checkPair000 p = true := by
  rcases p with ⟨D, U, V⟩
  unfold pairValid000 at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
  unfold checkPair000Fast at hf
  unfold checkPair000
  rw [List.all_eq_true]
  intro Z hZ
  have hZ' := hZ
  rw [candZ1237Clean, mem_dedupInt_iff, List.mem_filter] at hZ'
  have hflt := hZ'.2
  simp only [Bool.and_eq_true, bne_iff_ne] at hflt
  have hok := of_decide_eq_true (List.all_eq_true.mp hf Z hZ)
  have heq := lift8_000_fast_eq (168 * D) (168 * U) (168 * V) Z
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hflt.1.1.1.1 hflt.1.1.1.2 (by omega)
  rw [heq]
  exact decide_eq_true hok

end SA3AllN
