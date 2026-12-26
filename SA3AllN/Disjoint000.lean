import SA3AllN.Disjoint000Cert

/-!
# Complete Unconditional All-`N` Proof of Disjoint Mask `000` (`lift8_disjoint_000`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Proves `lift8_disjoint_000` and the unified `lift8_952_all_nonneg` theorem:
for EVERY `d > 0`, EVERY distinct integers `x, y, z`, and EVERY `(b0, b1, b2) : Bool^3`,
`0 ≤ lift8_952 0 d x y z b0 b1 b2`.
-/

namespace SA3AllN

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Section 1. Edge Cost Decomposition and Universal `quadMinLB` Arithmetic Bounds -/

def is1237 (t : Nat) : Nat :=
  if t == 4 || t == 5 || t == 6 then 1 else 0

private theorem is1237_le_one (t : Nat) : is1237 t ≤ 1 := by
  unfold is1237; split <;> omega

private theorem is1237_eq_one_imp (t : Nat) (h : is1237 t = 1) : t = 4 ∨ t = 5 ∨ t = 6 := by
  unfold is1237 at h; split at h
  · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq] at hc; rcases hc with (h | h) | h <;> simp [h]
  · omega

private theorem is1237_eq_zero_imp (t : Nat) (h : is1237 t = 0) : t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 6 := by
  unfold is1237 at h; split at h
  · omega
  · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩

private theorem is1237_ne_zero_imp (t : Nat) (h : is1237 t ≠ 0) : is1237 t = 1 := by
  have := is1237_le_one t; omega

def edgeCost (x y z e : Int) : Int :=
  triW952 (triTag952 x y e) + triW952 (triTag952 x z e) + triW952 (triTag952 y z e) -
  quadW952 x y z e

def edgeMaxBound (tU c : Nat) : Int :=
  match c with
  | 0 => if tU == 0 then 3708 else if tU == 4 then 3496 else 3620
  | 1 => if tU == 0 then 4848 else if tU == 4 then 4280 else if tU == 5 then 4760 else 4636
  | 2 => if tU == 0 then 5988 else if tU == 5 then 5460 else 5420
  | _ => if tU == 0 then 7128 else 6560

private def validTags952 : List Nat := [0, 3, 4, 5, 6, 7, 8, 9]

private theorem triTag952_mem_valid (a b c : Int) : triTag952 a b c ∈ validTags952 := by
  have hv := triTag952_valid a b c
  unfold validTags952
  rcases hv with h | h | h | h | h | h | h | h <;> simp [h]

private theorem chk_edgeMaxBound :
    validTags952.all (fun tU =>
      validTags952.all (fun f1 =>
        validTags952.all (fun f2 =>
          validTags952.all (fun f3 =>
            decide (triW952 f1 + triW952 f2 + triW952 f3 - quadMinLB tU f1 f2 f3 ≤
              edgeMaxBound tU (is1237 f1 + is1237 f2 + is1237 f3)))))) = true := by decide

private theorem edgeCost_le_edgeMaxBound (x y z e : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxe : x ≠ e) (hye : y ≠ e) (hze : z ≠ e) :
    edgeCost x y z e ≤ edgeMaxBound (triTag952 x y z)
      (is1237 (triTag952 x y e) + is1237 (triTag952 x z e) + is1237 (triTag952 y z e)) := by
  unfold edgeCost
  have hqb := (quadW952_bounds x y z e ⟨hxy, hxz, hxe, hyz, hye, hze⟩).1
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    chk_edgeMaxBound (triTag952 x y z) (triTag952_mem_valid x y z))
    (triTag952 x y e) (triTag952_mem_valid x y e))
    (triTag952 x z e) (triTag952_mem_valid x z e))
    (triTag952 y z e) (triTag952_mem_valid y z e)
  have hle := of_decide_eq_true hchk
  omega

private theorem chk_arith_not456_le3 :
    validTags952.all (fun t =>
      if is1237 t != 0 then true
      else ([0, 1, 2, 3] : List Nat).all (fun c0 =>
        ([0, 1, 2, 3] : List Nat).all (fun c1 =>
          ([0, 1, 2, 3] : List Nat).all (fun c2 =>
            if c0 + c1 + c2 ≤ 3 then
              decide (2 * triW952 t + edgeMaxBound t c0 + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860)
            else true)))) = true := by decide

private theorem arith_not456_le3 (t c0 c1 c2 : Nat)
    (ht : t ∈ validTags952) (hn : is1237 t = 0) (hs : c0 + c1 + c2 ≤ 3) :
    2 * triW952 t + edgeMaxBound t c0 + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860 := by
  have hc0 : c0 ∈ ([0, 1, 2, 3] : List Nat) := by
    have : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hc1 : c1 ∈ ([0, 1, 2, 3] : List Nat) := by
    have : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hc2 : c2 ∈ ([0, 1, 2, 3] : List Nat) := by
    have : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp chk_arith_not456_le3 t ht
  simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 c0 hc0) c1 hc1) c2 hc2
  simp only [hs, ↓reduceIte] at h2
  exact of_decide_eq_true h2

private theorem chk_arith_456_2hit :
    ([4, 5, 6] : List Nat).all (fun t =>
      ([0, 1] : List Nat).all (fun c1 =>
        ([0, 1] : List Nat).all (fun c2 =>
          if c1 + c2 ≤ 1 then
            decide ((if t == 4 then (8748 : Int) else 7780) + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860)
          else true))) = true := by decide

private theorem arith_456_2hit (t c1 c2 : Nat)
    (ht : t = 4 ∨ t = 5 ∨ t = 6) (hs : c1 + c2 ≤ 1) :
    (if t == 4 then (8748 : Int) else 7780) + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860 := by
  have htm : t ∈ ([4, 5, 6] : List Nat) := by rcases ht with rfl | rfl | rfl <;> decide
  have hc1 : c1 ∈ ([0, 1] : List Nat) := by
    have : c1 = 0 ∨ c1 = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hc2 : c2 ∈ ([0, 1] : List Nat) := by
    have : c2 = 0 ∨ c2 = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp chk_arith_456_2hit t htm) c1 hc1) c2 hc2
  simp only [hs, ↓reduceIte] at h
  exact of_decide_eq_true h

private theorem chk_arith_456_le2 :
    ([4, 5, 6] : List Nat).all (fun t =>
      ([0, 1] : List Nat).all (fun c0 =>
        ([0, 1] : List Nat).all (fun c1 =>
          ([0, 1] : List Nat).all (fun c2 =>
            if c0 + c1 + c2 ≤ 2 then
              decide (2 * triW952 t + edgeMaxBound t c0 + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860)
            else true)))) = true := by decide

private theorem arith_456_le2 (t c0 c1 c2 : Nat)
    (ht : t = 4 ∨ t = 5 ∨ t = 6) (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (hs : c0 + c1 + c2 ≤ 2) :
    2 * triW952 t + edgeMaxBound t c0 + edgeMaxBound t c1 + edgeMaxBound t c2 ≤ 16860 := by
  have htm : t ∈ ([4, 5, 6] : List Nat) := by rcases ht with rfl | rfl | rfl <;> decide
  have hc0 : c0 ∈ ([0, 1] : List Nat) := by
    have : c0 = 0 ∨ c0 = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hc1 : c1 ∈ ([0, 1] : List Nat) := by
    have : c1 = 0 ∨ c1 = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hc2 : c2 ∈ ([0, 1] : List Nat) := by
    have : c2 = 0 ∨ c2 = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp chk_arith_456_le2 t htm) c0 hc0) c1 hc1) c2 hc2
  simp only [hs, ↓reduceIte] at h
  exact of_decide_eq_true h

private theorem lift8_disjoint_000_eq (d x y z : Int)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    lift8_952 0 d x y z false false false =
      16860 - 2 * triW952 (triTag952 x y z) -
      edgeCost x y z 0 - edgeCost x y z d - edgeCost x y z (2 * d) := by
  have h := lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 false false false
  dsimp only at h
  unfold edgeCost
  omega

private theorem lift8_000_of_scaled (d S x y z X Y Z : Int) (hd : 0 < d) (hS : 0 < S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hX : S * x = X * d) (hY : S * y = Y * d) (hZ : S * z = Z * d)
    (hok : 0 ≤ lift8_952 0 S X Y Z false false false) :
    0 ≤ lift8_952 0 d x y z false false false := by
  have h1 := lift8_952_scale 0 d x y z S hS hxy hxz hyz false false false
  have h2 := lift8_952_scale 0 S X Y Z d hd
    (fun he => hxy (by have : S * x = S * y := by rw [hX, hY, he]
                       have : S * (x - y) = 0 := by rw [Int.mul_sub]; omega
                       exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)))
    (fun he => hxz (by have : S * x = S * z := by rw [hX, hZ, he]
                       have : S * (x - z) = 0 := by rw [Int.mul_sub]; omega
                       exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)))
    (fun he => hyz (by have : S * y = S * z := by rw [hY, hZ, he]
                       have : S * (y - z) = 0 := by rw [Int.mul_sub]; omega
                       exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)))
    false false false
  have hmul0 : S * (0 : Int) = 0 := by omega
  have hmul0' : d * (0 : Int) = 0 := by omega
  rw [hmul0] at h1
  rw [hmul0'] at h2
  have hsd : S * d = d * S := Int.mul_comm S d
  have hXd : X * d = d * X := Int.mul_comm X d
  have hYd : Y * d = d * Y := Int.mul_comm Y d
  have hZd : Z * d = d * Z := Int.mul_comm Z d
  rw [← h1, hX, hY, hZ, hsd, hXd, hYd, hZd, h2]
  exact hok

/-! ## Section 2. Universal 4-Point Bound (Closing `(0,0,2)`, `(0,0,3)`, `(0,1,2)`) -/

private theorem fourPt_shared_vertex_bound (e x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxe : x ≠ e) (hye : y ≠ e) (hze : z ≠ e)
    (h1 : is1237 (triTag952 x y e) = 1) (h2 : is1237 (triTag952 x z e) = 1) :
    2 * triW952 (triTag952 x y z) + edgeCost x y z e ≤
      if triTag952 x y z == 4 then 8748 else 7780 := by
  have hin1 : triTag952 e x y = 4 ∨ triTag952 e x y = 5 ∨ triTag952 e x y = 6 := by
    rw [triTag952_swap01, triTag952_swap12]
    exact is1237_eq_one_imp _ h1
  have hin2 : triTag952 e x z = 4 ∨ triTag952 e x z = 5 ∨ triTag952 e x z = 6 := by
    rw [triTag952_swap01, triTag952_swap12]
    exact is1237_eq_one_imp _ h2
  rcases triTag952_in1237_imp_pos168 e x y hin1 with ⟨r1, hr1, heq1⟩
  rcases triTag952_in1237_imp_pos168 e x z hin2 with ⟨r2, hr2, heq2⟩
  -- Reduce `(e, x, y, z)` to `(0, 168, r1, r2)` via shift `-e`, scale `168`, and scale `|x - e|`.
  let s := x - e
  have hs_ne : s ≠ 0 := by omega
  have h168 : (0 : Int) < 168 := by decide
  have hr1_ne0 : r1 ≠ 0 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r1 hr1)).1
  have hr1_ne168 : r1 ≠ 168 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r1 hr1)).2
  have hr2_ne0 : r2 ≠ 0 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r2 hr2)).1
  have hr2_ne168 : r2 ≠ 168 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r2 hr2)).2
  have hr12_ne : r1 ≠ r2 := by
    intro heq; subst heq
    have : 168 * (y - z) = 0 := by
      have : 168 * (y - e) = 168 * (z - e) := by rw [heq1, heq2]
      rw [Int.mul_sub, Int.mul_sub] at this; rw [Int.mul_sub]; omega
    exact hyz (by omega)
  have h_red : ∀ (a b c : Int) (ha : a = x ∨ a = y ∨ a = z ∨ a = e)
      (hb : b = x ∨ b = y ∨ b = z ∨ b = e) (hc : c = x ∨ c = y ∨ c = z ∨ c = e),
      True := fun _ _ _ _ _ _ => trivial
  -- Helper for scaling by `s ≠ 0` (handling `s > 0` via `scale` and `s < 0` via `reflect 0` + `scale (-s)`)
  have htri_s : ∀ (A B C : Int),
      triTag952 (A * s) (B * s) (C * s) = triTag952 A B C := by
    intro A B C
    by_cases hspos : 0 < s
    · rw [Int.mul_comm A s, Int.mul_comm B s, Int.mul_comm C s]
      exact triTag952_scale A B C s hspos
    · have hns : 0 < -s := by omega
      have h1' : A * s = 0 - (-s) * A := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      have h2' : B * s = 0 - (-s) * B := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      have h3' : C * s = 0 - (-s) * C := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      rw [h1', h2', h3', triTag952_reflect, triTag952_scale A B C (-s) hns]
  have hquad_s : quadW952 (0 * s) (168 * s) (r1 * s) (r2 * s) = quadW952 0 168 r1 r2 := by
    have hnd0 : (0 : Int) ≠ 168 ∧ (0 : Int) ≠ r1 ∧ (0 : Int) ≠ r2 ∧
        (168 : Int) ≠ r1 ∧ (168 : Int) ≠ r2 ∧ r1 ≠ r2 :=
      ⟨by decide, Ne.symm hr1_ne0, Ne.symm hr2_ne0, Ne.symm hr1_ne168, Ne.symm hr2_ne168, hr12_ne⟩
    by_cases hspos : 0 < s
    · rw [Int.mul_comm 0 s, Int.mul_comm 168 s, Int.mul_comm r1 s, Int.mul_comm r2 s]
      exact quadW952_scale 0 168 r1 r2 s hspos hnd0
    · have hns : 0 < -s := by omega
      have h0' : (0 : Int) * s = 0 - (-s) * 0 := by omega
      have h1' : (168 : Int) * s = 0 - (-s) * 168 := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      have h2' : r1 * s = 0 - (-s) * r1 := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      have h3' : r2 * s = 0 - (-s) * r2 := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]; omega
      have hmul_ne : ∀ a b : Int, a ≠ b → (-s) * a ≠ (-s) * b := by
        intro a b hab h
        have : (-s) * (a - b) = 0 := by rw [Int.mul_sub]; omega
        exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
      have hnd_ns : (-s) * 0 ≠ (-s) * 168 ∧ (-s) * 0 ≠ (-s) * r1 ∧ (-s) * 0 ≠ (-s) * r2 ∧
          (-s) * 168 ≠ (-s) * r1 ∧ (-s) * 168 ≠ (-s) * r2 ∧ (-s) * r1 ≠ (-s) * r2 :=
        ⟨hmul_ne _ _ hnd0.1, hmul_ne _ _ hnd0.2.1, hmul_ne _ _ hnd0.2.2.1,
         hmul_ne _ _ hnd0.2.2.2.1, hmul_ne _ _ hnd0.2.2.2.2.1, hmul_ne _ _ hnd0.2.2.2.2.2⟩
      rw [h0', h1', h2', h3', quadW952_reflect _ _ _ _ 0 hnd_ns, quadW952_scale 0 168 r1 r2 (-s) hns hnd0]
  have hx_sc : 168 * (x + -e) = 168 * s := by dsimp only [s]; omega
  have hy_sc : 168 * (y + -e) = r1 * s := by
    have : y + -e = y - e := by omega
    rw [this]; exact heq1
  have hz_sc : 168 * (z + -e) = r2 * s := by
    have : z + -e = z - e := by omega
    rw [this]; exact heq2
  have he_sc : 168 * (e + -e) = 0 * s := by omega
  have ht_xyz : triTag952 x y z = triTag952 168 r1 r2 := by
    rw [← triTag952_shift x y z (-e), ← triTag952_scale _ _ _ 168 h168, hx_sc, hy_sc, hz_sc, htri_s]
  have ht_xye : triTag952 x y e = triTag952 0 168 r1 := by
    rw [triTag952_swap12, triTag952_swap01, ← triTag952_shift e x y (-e),
        ← triTag952_scale _ _ _ 168 h168, he_sc, hx_sc, hy_sc, htri_s]
  have ht_xze : triTag952 x z e = triTag952 0 168 r2 := by
    rw [triTag952_swap12, triTag952_swap01, ← triTag952_shift e x z (-e),
        ← triTag952_scale _ _ _ 168 h168, he_sc, hx_sc, hz_sc, htri_s]
  have ht_yze : triTag952 y z e = triTag952 0 r1 r2 := by
    rw [triTag952_swap12, triTag952_swap01, ← triTag952_shift e y z (-e),
        ← triTag952_scale _ _ _ 168 h168, he_sc, hy_sc, hz_sc, htri_s]
  have hq_xyze : quadW952 x y z e = quadW952 0 168 r1 r2 := by
    have hperm : quadW952 x y z e = quadW952 e x y z :=
      quadW952_perm
        (fun u => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
        ⟨hxy, hxz, hxe, hyz, hye, hze⟩
        ⟨Ne.symm hxe, Ne.symm hye, Ne.symm hze, hxy, hxz, hyz⟩
    have hnd_sh : e + -e ≠ x + -e ∧ e + -e ≠ y + -e ∧ e + -e ≠ z + -e ∧
        x + -e ≠ y + -e ∧ x + -e ≠ z + -e ∧ y + -e ≠ z + -e := by omega
    rw [hperm, ← quadW952_shift e x y z (-e) ⟨Ne.symm hxe, Ne.symm hye, Ne.symm hze, hxy, hxz, hyz⟩,
        ← quadW952_scale _ _ _ _ 168 h168 hnd_sh, he_sc, hx_sc, hy_sc, hz_sc, hquad_s]
  unfold edgeCost
  rw [ht_xyz, ht_xye, ht_xze, ht_yze, hq_xyze]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp fourPt_2hits_ok r1 hr1) r2 hr2
  simp only [beq_false_of_ne hr1_ne0, beq_false_of_ne hr1_ne168,
    beq_false_of_ne hr2_ne0, beq_false_of_ne hr2_ne168, beq_false_of_ne hr12_ne,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
  have hle := of_decide_eq_true hchk
  omega

private theorem fourPt_any_2hits_bound (e x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxe : x ≠ e) (hye : y ≠ e) (hze : z ≠ e)
    (h2 : 2 ≤ is1237 (triTag952 x y e) + is1237 (triTag952 x z e) + is1237 (triTag952 y z e)) :
    2 * triW952 (triTag952 x y z) + edgeCost x y z e ≤
      if triTag952 x y z == 4 then 8748 else 7780 := by
  have h1_le : ∀ t, is1237 t ≤ 1 := is1237_le_one
  have b1 := h1_le (triTag952 x y e)
  have b2 := h1_le (triTag952 x z e)
  have b3 := h1_le (triTag952 y z e)
  by_cases c12 : is1237 (triTag952 x y e) = 1 ∧ is1237 (triTag952 x z e) = 1
  · exact fourPt_shared_vertex_bound e x y z hxy hxz hyz hxe hye hze c12.1 c12.2
  · by_cases c13 : is1237 (triTag952 x y e) = 1 ∧ is1237 (triTag952 y z e) = 1
    · have h := fourPt_shared_vertex_bound e y x z (Ne.symm hxy) hyz hxz hye hxe hze
        (by rw [triTag952_swap01]; exact c13.1) c13.2
      have ht : triTag952 y x z = triTag952 x y z := triTag952_swap01 x y z
      have hq : quadW952 y x z e = quadW952 x y z e :=
        quadW952_perm
          (fun u => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
          ⟨Ne.symm hxy, hyz, hye, hxz, hxe, hze⟩ ⟨hxy, hxz, hxe, hyz, hye, hze⟩
      unfold edgeCost at h ⊢
      rw [ht, triTag952_swap01 x y e, hq] at h
      omega
    · have c23 : is1237 (triTag952 x z e) = 1 ∧ is1237 (triTag952 y z e) = 1 := by omega
      have h := fourPt_shared_vertex_bound e z x y (Ne.symm hxz) (Ne.symm hyz) hxy hze hxe hye
        (by rw [triTag952_swap01]; exact c23.1) (by rw [triTag952_swap01]; exact c23.2)
      have ht : triTag952 z x y = triTag952 x y z := by
        rw [triTag952_swap01, triTag952_swap12]
      have hq : quadW952 z x y e = quadW952 x y z e :=
        quadW952_perm
          (fun u => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
          ⟨Ne.symm hxz, Ne.symm hyz, hze, hxy, hxe, hye⟩ ⟨hxy, hxz, hxe, hyz, hye, hze⟩
      unfold edgeCost at h ⊢
      rw [ht, triTag952_swap01 x z e, triTag952_swap01 y z e, hq] at h
      omega

/-! ## Section 3. Subcase 1c (`(1, 1, 1)` Bijection with `tU ∈ {4, 5, 6}`) -/

private theorem lift8_000_case1c_111 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hU : is1237 (triTag952 x y z) = 1)
    (h0 : is1237 (triTag952 x y 0) = 1)
    (h1 : is1237 (triTag952 x z d) = 1)
    (h2 : is1237 (triTag952 y z (2 * d)) = 1) :
    0 ≤ lift8_952 0 d x y z false false false := by
  have to_in : ∀ t, is1237 t = 1 → t = 4 ∨ t = 5 ∨ t = 6 := is1237_eq_one_imp
  rcases triTag952_in1237_imp_pos168 x y 0 (to_in _ h0) with ⟨r0, hr0, heq0⟩
  rcases triTag952_in1237_imp_pos168 x z d (to_in _ h1) with ⟨r1, hr1, heq1⟩
  rcases triTag952_in1237_imp_pos168 y z (2 * d) (to_in _ h2) with ⟨r2, hr2, heq2⟩
  have hr0_ne0 : r0 ≠ 0 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r0 hr0)).1
  have hr1_ne0 : r1 ≠ 0 := (of_decide_eq_true (List.all_eq_true.mp pos1237_168_nonzero r1 hr1)).1
  -- Linear relations:
  -- e0: (168 - r0) * x + r0 * y = 0
  -- e1: (168 - r1) * x + r1 * z = 168 * d
  -- e2: (168 - r2) * y + r2 * z = 336 * d
  have e0 : (168 - r0) * x + r0 * y = 0 := by
    rw [Int.sub_mul]
    have : 168 * (0 - x) = - (168 * x) := by omega
    rw [this, Int.mul_sub] at heq0; omega
  have e1 : (168 - r1) * x + r1 * z = 168 * d := by
    rw [Int.sub_mul]
    rw [Int.mul_sub, Int.mul_sub] at heq1; omega
  have e2 : (168 - r2) * y + r2 * z = 336 * d := by
    rw [Int.sub_mul]
    rw [Int.mul_sub, Int.mul_sub] at heq2; omega
  let det : Int := (168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2
  have hdet_x : det * x = (168 * r0 * (r2 - 2 * r1)) * d := by
    have hcomb : (168 - r2) * r1 * ((168 - r0) * x + r0 * y) +
        r0 * r2 * ((168 - r1) * x + r1 * z) - r0 * r1 * ((168 - r2) * y + r2 * z) =
        det * x := by
      dsimp only [det]
      have t1 : (168 - r2) * r1 * ((168 - r0) * x + r0 * y) =
          (168 - r0) * r1 * (168 - r2) * x + r0 * r1 * ((168 - r2) * y) := by
        rw [Int.mul_add]
        have a : (168 - r2) * r1 * ((168 - r0) * x) = (168 - r0) * r1 * (168 - r2) * x := by ac_rfl
        have b : (168 - r2) * r1 * (r0 * y) = r0 * r1 * ((168 - r2) * y) := by ac_rfl
        rw [a, b]
      have t2 : r0 * r2 * ((168 - r1) * x + r1 * z) =
          r0 * (168 - r1) * r2 * x + r0 * r1 * (r2 * z) := by
        rw [Int.mul_add]
        have a : r0 * r2 * ((168 - r1) * x) = r0 * (168 - r1) * r2 * x := by ac_rfl
        have b : r0 * r2 * (r1 * z) = r0 * r1 * (r2 * z) := by ac_rfl
        rw [a, b]
      rw [t1, t2, Int.mul_add, Int.add_mul]; omega
    rw [e0, e1, e2] at hcomb
    have hrhs : (168 - r2) * r1 * 0 + r0 * r2 * (168 * d) - r0 * r1 * (336 * d) =
        (168 * r0 * (r2 - 2 * r1)) * d := by
      have s1 : r0 * r2 * (168 * d) = 168 * r0 * r2 * d := by ac_rfl
      have s2 : r0 * r1 * (336 * d) = 168 * r0 * (2 * r1) * d := by
        have : (336 : Int) = 168 * 2 := by decide
        rw [this]; ac_rfl
      rw [Int.mul_zero, Int.zero_add, s1, s2, Int.mul_sub, Int.sub_mul]
    omega
  by_cases hdet0 : det = 0
  · -- Degenerate line: `r2 = 2 * r1`, intersect with `triTag952 x y z ∈ {4, 5, 6}`!
    have hr2_eq : r2 = 2 * r1 := by
      rw [hdet0, Int.zero_mul] at hdet_x
      have h168r0 : 168 * r0 * (r2 - 2 * r1) = 0 :=
        (Int.mul_eq_zero.mp hdet_x.symm).elim (fun h => h) (by omega)
      have hsub0 : r2 - 2 * r1 = 0 :=
        (Int.mul_eq_zero.mp h168r0).elim (by omega) (fun h => h)
      omega
    rcases triTag952_in1237_imp_pos168 x y z (to_in _ hU) with ⟨r3, hr3, heq3⟩
    let det2 : Int := 168 * r0 - r1 * r3
    have hdet2_x : det2 * x = (168 * r0) * d := by
      -- Multiply `168 * (z - x) = r3 * (y - x)` by `r0 * r1`
      have hmul : 168 * r0 * (r1 * z - r1 * x) = r3 * r1 * (r0 * y - r0 * x) := by
        have l1 : 168 * r0 * (r1 * z - r1 * x) = (r0 * r1) * (168 * (z - x)) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; ac_rfl
        have l2 : r3 * r1 * (r0 * y - r0 * x) = (r0 * r1) * (r3 * (y - x)) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]; ac_rfl
        rw [l1, l2, heq3]
      have hry : r0 * y - r0 * x = -(168 * x) := by
        rw [Int.sub_mul] at e0; omega
      have hrz : r1 * z - r1 * x = 168 * d - 168 * x := by
        rw [Int.sub_mul] at e1; omega
      rw [hry, hrz] at hmul
      have h168mul : 168 * (det2 * x - 168 * r0 * d) = 0 := by
        dsimp only [det2]
        rw [Int.mul_sub, Int.sub_mul, Int.mul_sub]
        have s1 : 168 * (168 * r0 * x) = 168 * r0 * (168 * x) := by ac_rfl
        have s2 : 168 * (r1 * r3 * x) = r3 * r1 * (168 * x) := by ac_rfl
        have s3 : 168 * (168 * r0 * d) = 168 * r0 * (168 * d) := by ac_rfl
        rw [Int.mul_sub, Int.mul_neg] at hmul
        rw [s1, s2, s3]; omega
      have : det2 * x - 168 * r0 * d = 0 := (Int.mul_eq_zero.mp h168mul).elim (by omega) (fun h => h)
      omega
    have hdet2_ne0 : det2 ≠ 0 := by
      intro h0'; rw [h0', Int.zero_mul] at hdet2_x
      have : 168 * r0 * d ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) hr0_ne0) (by omega)
      exact this hdet2_x.symm
    have hdet2_y : det2 * y = (-168 * (168 - r0)) * d := by
      have hm : r0 * (det2 * y - (-168 * (168 - r0)) * d) = 0 := by
        rw [Int.mul_sub]
        have s1 : r0 * (det2 * y) = det2 * (r0 * y) := by ac_rfl
        have hry : r0 * y = -(168 - r0) * x := by rw [Int.neg_mul]; omega
        rw [s1, hry]
        have s2 : det2 * (-(168 - r0) * x) = -(168 - r0) * (det2 * x) := by ac_rfl
        rw [s2, hdet2_x]
        have s3 : -(168 - r0) * (168 * r0 * d) = r0 * (-168 * (168 - r0) * d) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg]; ac_rfl
        rw [s3]; omega
      have : det2 * y - (-168 * (168 - r0)) * d = 0 := (Int.mul_eq_zero.mp hm).elim (by omega) (fun h => h)
      omega
    have hdet2_z : det2 * z = (168 * (r0 - r3)) * d := by
      have hm : r1 * (det2 * z - (168 * (r0 - r3)) * d) = 0 := by
        rw [Int.mul_sub]
        have s1 : r1 * (det2 * z) = det2 * (r1 * z) := by ac_rfl
        have hrz : r1 * z = 168 * d - (168 - r1) * x := by omega
        rw [s1, hrz, Int.mul_sub]
        have s2 : det2 * ((168 - r1) * x) = (168 - r1) * (det2 * x) := by ac_rfl
        rw [s2, hdet2_x]
        dsimp only [det2]
        simp only [Int.sub_mul, Int.mul_sub]
        have a1 : 168 * r0 * (168 * d) = 168 * 168 * r0 * d := by ac_rfl
        have a2 : r1 * r3 * (168 * d) = r1 * (168 * r3 * d) := by ac_rfl
        have a3 : 168 * (168 * r0 * d) = 168 * 168 * r0 * d := by ac_rfl
        have a4 : r1 * (168 * r0 * d) = r1 * (168 * r0 * d) := rfl
        have a5 : r1 * (168 * r0 * d - 168 * r3 * d) = r1 * (168 * r0 * d) - r1 * (168 * r3 * d) :=
          Int.mul_sub _ _ _
        rw [a1, a2, a3]; omega
      have : det2 * z - (168 * (r0 - r3)) * d = 0 := (Int.mul_eq_zero.mp hm).elim (by omega) (fun h => h)
      omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp case1c_111_degen_ok r0 hr0) r1 hr1) r2 hr2
    unfold check111Degen at hchk
    dsimp only at hchk
    have hd0b : (((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) != 0) = false := by
      dsimp only [det] at hdet0; simp [hdet0]
    have hr2b : (r2 != 2 * r1) = false := by simp [hr2_eq]
    simp only [hd0b, hr2b, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
    have h3 := List.all_eq_true.mp hchk r3 hr3
    have hdet2_ne0' : (168 * r0 - r1 * r3) ≠ 0 := hdet2_ne0
    simp only [beq_false_of_ne hdet2_ne0', Bool.false_eq_true, ↓reduceIte] at h3
    let D := if det2 < 0 then -det2 else det2
    let X := if det2 < 0 then -(168 * r0) else 168 * r0
    let Y := if det2 < 0 then -(-168 * (168 - r0)) else -168 * (168 - r0)
    let Z := if det2 < 0 then -(168 * (r0 - r3)) else 168 * (r0 - r3)
    have hDpos : 0 < D := by dsimp only [D]; split <;> omega
    have hDX : D * x = X * d := by
      by_cases hneg : det2 < 0
      · simp only [D, X, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet2_x]
      · simp only [D, X, hneg, ↓reduceIte]; exact hdet2_x
    have hDY : D * y = Y * d := by
      by_cases hneg : det2 < 0
      · simp only [D, Y, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet2_y]
      · simp only [D, Y, hneg, ↓reduceIte]; exact hdet2_y
    have hDZ : D * z = Z * d := by
      by_cases hneg : det2 < 0
      · simp only [D, Z, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet2_z]
      · simp only [D, Z, hneg, ↓reduceIte]; exact hdet2_z
    have ne_of_sc : ∀ u v U V : Int, u ≠ v → D * u = U * d → D * v = V * d → U ≠ V := by
      intro u v U V huv hU' hV' he
      have : D * (u - v) = 0 := by rw [Int.mul_sub, hU', hV', he]; omega
      exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
    have hX0 := ne_of_sc x 0 X 0 hx0 hDX (by omega)
    have hX1 := ne_of_sc x d X D hx1 hDX rfl
    have hX2 := ne_of_sc x (2 * d) X (2 * D) hx2 hDX (by ac_rfl)
    have hY0 := ne_of_sc y 0 Y 0 hy0 hDY (by omega)
    have hY1 := ne_of_sc y d Y D hy1 hDY rfl
    have hY2 := ne_of_sc y (2 * d) Y (2 * D) hy2 hDY (by ac_rfl)
    have hZ0 := ne_of_sc z 0 Z 0 hz0 hDZ (by omega)
    have hZ1 := ne_of_sc z d Z D hz1 hDZ rfl
    have hZ2 := ne_of_sc z (2 * d) Z (2 * D) hz2 hDZ (by ac_rfl)
    have hXY := ne_of_sc x y X Y hxy hDX hDY
    have hXZ := ne_of_sc x z X Z hxz hDX hDZ
    have hYZ := ne_of_sc y z Y Z hyz hDY hDZ
    have hok : 0 ≤ lift8_952 0 D X Y Z false false false := by
      by_cases hneg : det2 < 0
      · have hneg' : (168 * r0 - r1 * r3) < 0 := hneg
        simp only [D, X, Y, Z, det2, hneg', ↓reduceIte] at h3 hX0 hX1 hX2 hY0 hY1 hY2 hZ0 hZ1 hZ2 hXY hXZ hYZ ⊢
        simp only [beq_false_of_ne hX0, beq_false_of_ne hX1, beq_false_of_ne hX2,
          beq_false_of_ne hY0, beq_false_of_ne hY1, beq_false_of_ne hY2,
          beq_false_of_ne hZ0, beq_false_of_ne hZ1, beq_false_of_ne hZ2,
          beq_false_of_ne hXY, beq_false_of_ne hXZ, beq_false_of_ne hYZ,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h3
        exact of_decide_eq_true h3
      · have hneg' : ¬ (168 * r0 - r1 * r3) < 0 := hneg
        simp only [D, X, Y, Z, det2, hneg', ↓reduceIte] at h3 hX0 hX1 hX2 hY0 hY1 hY2 hZ0 hZ1 hZ2 hXY hXZ hYZ ⊢
        simp only [beq_false_of_ne hX0, beq_false_of_ne hX1, beq_false_of_ne hX2,
          beq_false_of_ne hY0, beq_false_of_ne hY1, beq_false_of_ne hY2,
          beq_false_of_ne hZ0, beq_false_of_ne hZ1, beq_false_of_ne hZ2,
          beq_false_of_ne hXY, beq_false_of_ne hXZ, beq_false_of_ne hYZ,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h3
        exact of_decide_eq_true h3
    exact lift8_000_of_scaled d D x y z X Y Z hd hDpos hxy hxz hyz hDX hDY hDZ hok
  · -- Non-degenerate 3x3 Cramer system (`det ≠ 0`)!
    have hdet_y : det * y = (-168 * (168 - r0) * (r2 - 2 * r1)) * d := by
      have hm : r0 * (det * y - (-168 * (168 - r0) * (r2 - 2 * r1)) * d) = 0 := by
        rw [Int.mul_sub]
        have s1 : r0 * (det * y) = det * (r0 * y) := by ac_rfl
        have hry : r0 * y = -(168 - r0) * x := by rw [Int.neg_mul]; omega
        rw [s1, hry]
        have s2 : det * (-(168 - r0) * x) = -(168 - r0) * (det * x) := by ac_rfl
        rw [s2, hdet_x]
        have s3 : -(168 - r0) * (168 * r0 * (r2 - 2 * r1) * d) =
            r0 * (-168 * (168 - r0) * (r2 - 2 * r1) * d) := by
          rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg]; ac_rfl
        rw [s3]; omega
      have : det * y - (-168 * (168 - r0) * (r2 - 2 * r1)) * d = 0 :=
        (Int.mul_eq_zero.mp hm).elim (by omega) (fun h => h)
      omega
    have hdet_z : det * z = (168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1))) * d := by
      have hm : r1 * (det * z - (168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1))) * d) = 0 := by
        rw [Int.mul_sub]
        have s1 : r1 * (det * z) = det * (r1 * z) := by ac_rfl
        have hrz : r1 * z = 168 * d - (168 - r1) * x := by omega
        rw [s1, hrz, Int.mul_sub]
        have s2 : det * ((168 - r1) * x) = (168 - r1) * (det * x) := by ac_rfl
        rw [s2, hdet_x]
        dsimp only [det]
        have hident : ((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) * (168 * d) -
            (168 - r1) * (168 * r0 * (r2 - 2 * r1) * d) =
            r1 * (168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1)) * d) := by
          have lhs1 : ((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) * (168 * d) =
              (168 - r0) * r1 * (168 - r2) * (168 * d) + r0 * (168 - r1) * r2 * (168 * d) :=
            Int.add_mul _ _ _
          have lhs2 : (168 - r1) * (168 * r0 * (r2 - 2 * r1) * d) =
              (168 - r1) * (168 * r0 * r2 * d) - (168 - r1) * (168 * r0 * (2 * r1) * d) := by
            rw [Int.mul_sub (168 * r0), Int.sub_mul (168 * r0 * r2), Int.mul_sub (168 - r1)]
          have rhs1 : r1 * (168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1)) * d) =
              r1 * (168 * ((168 - r0) * (168 - r2)) * d) + r1 * (168 * (2 * r0 * (168 - r1)) * d) := by
            rw [Int.mul_add 168, Int.add_mul, Int.mul_add r1]
          have c1 : (168 - r0) * r1 * (168 - r2) * (168 * d) =
              r1 * (168 * ((168 - r0) * (168 - r2)) * d) := by ac_rfl
          have c2 : r0 * (168 - r1) * r2 * (168 * d) =
              (168 - r1) * (168 * r0 * r2 * d) := by ac_rfl
          have c3 : (168 - r1) * (168 * r0 * (2 * r1) * d) =
              r1 * (168 * (2 * r0 * (168 - r1)) * d) := by ac_rfl
          rw [lhs1, lhs2, rhs1, c1, c2, c3]; omega
        rw [hident]; omega
      have : det * z - (168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1))) * d = 0 :=
        (Int.mul_eq_zero.mp hm).elim (by omega) (fun h => h)
      omega
    let X0 : Int := 168 * r0 * (r2 - 2 * r1)
    let Y0 : Int := -168 * (168 - r0) * (r2 - 2 * r1)
    let Z0 : Int := 168 * ((168 - r0) * (168 - r2) + 2 * r0 * (168 - r1))
    let D := if det < 0 then -det else det
    let X := if det < 0 then -X0 else X0
    let Y := if det < 0 then -Y0 else Y0
    let Z := if det < 0 then -Z0 else Z0
    have hDpos : 0 < D := by dsimp only [D]; split <;> omega
    have hDX : D * x = X * d := by
      by_cases hneg : det < 0
      · simp only [D, X, X0, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet_x]
      · simp only [D, X, X0, hneg, ↓reduceIte]; exact hdet_x
    have hDY : D * y = Y * d := by
      by_cases hneg : det < 0
      · simp only [D, Y, Y0, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet_y]
      · simp only [D, Y, Y0, hneg, ↓reduceIte]; exact hdet_y
    have hDZ : D * z = Z * d := by
      by_cases hneg : det < 0
      · simp only [D, Z, Z0, hneg, ↓reduceIte]; rw [Int.neg_mul, Int.neg_mul, hdet_z]
      · simp only [D, Z, Z0, hneg, ↓reduceIte]; exact hdet_z
    have ne_of_sc : ∀ u v U V : Int, u ≠ v → D * u = U * d → D * v = V * d → U ≠ V := by
      intro u v U V huv hU' hV' he
      have : D * (u - v) = 0 := by rw [Int.mul_sub, hU', hV', he]; omega
      exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
    have hX0 := ne_of_sc x 0 X 0 hx0 hDX (by omega)
    have hX1 := ne_of_sc x d X D hx1 hDX rfl
    have hX2 := ne_of_sc x (2 * d) X (2 * D) hx2 hDX (by ac_rfl)
    have hY0 := ne_of_sc y 0 Y 0 hy0 hDY (by omega)
    have hY1 := ne_of_sc y d Y D hy1 hDY rfl
    have hY2 := ne_of_sc y (2 * d) Y (2 * D) hy2 hDY (by ac_rfl)
    have hZ0 := ne_of_sc z 0 Z 0 hz0 hDZ (by omega)
    have hZ1 := ne_of_sc z d Z D hz1 hDZ rfl
    have hZ2 := ne_of_sc z (2 * d) Z (2 * D) hz2 hDZ (by ac_rfl)
    have hXY := ne_of_sc x y X Y hxy hDX hDY
    have hXZ := ne_of_sc x z X Z hxz hDX hDZ
    have hYZ := ne_of_sc y z Y Z hyz hDY hDZ
    have htU_eq : triTag952 X Y Z = triTag952 x y z := by
      rw [← triTag952_scale X Y Z d hd, Int.mul_comm d X, Int.mul_comm d Y, Int.mul_comm d Z,
          ← hDX, ← hDY, ← hDZ, triTag952_scale x y z D hDpos]
    have htU_b : (triTag952 X Y Z == 4 || triTag952 X Y Z == 5 || triTag952 X Y Z == 6) = true := by
      rw [htU_eq]
      rcases to_in _ hU with h | h | h <;> simp [h]
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp case1c_111_all_ok r0 hr0) r1 hr1) r2 hr2
    unfold check111Triple at hchk
    dsimp only at hchk
    have hdet0' : ((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) ≠ 0 := hdet0
    simp only [beq_false_of_ne hdet0', Bool.false_eq_true, ↓reduceIte] at hchk
    have hok : 0 ≤ lift8_952 0 D X Y Z false false false := by
      by_cases hneg : det < 0
      · have hneg' : ((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) < 0 := hneg
        simp only [D, X, Y, Z, X0, Y0, Z0, det, hneg', ↓reduceIte] at hchk htU_b hX0 hX1 hX2 hY0 hY1 hY2 hZ0 hZ1 hZ2 hXY hXZ hYZ ⊢
        simp only [beq_false_of_ne hX0, beq_false_of_ne hX1, beq_false_of_ne hX2,
          beq_false_of_ne hY0, beq_false_of_ne hY1, beq_false_of_ne hY2,
          beq_false_of_ne hZ0, beq_false_of_ne hZ1, beq_false_of_ne hZ2,
          beq_false_of_ne hXY, beq_false_of_ne hXZ, beq_false_of_ne hYZ,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, htU_b] at hchk
        exact of_decide_eq_true hchk
      · have hneg' : ¬ ((168 - r0) * r1 * (168 - r2) + r0 * (168 - r1) * r2) < 0 := hneg
        simp only [D, X, Y, Z, X0, Y0, Z0, det, hneg', ↓reduceIte] at hchk htU_b hX0 hX1 hX2 hY0 hY1 hY2 hZ0 hZ1 hZ2 hXY hXZ hYZ ⊢
        simp only [beq_false_of_ne hX0, beq_false_of_ne hX1, beq_false_of_ne hX2,
          beq_false_of_ne hY0, beq_false_of_ne hY1, beq_false_of_ne hY2,
          beq_false_of_ne hZ0, beq_false_of_ne hZ1, beq_false_of_ne hZ2,
          beq_false_of_ne hXY, beq_false_of_ne hXZ, beq_false_of_ne hYZ,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, htU_b] at hchk
        exact of_decide_eq_true hchk
    exact lift8_000_of_scaled d D x y z X Y Z hd hDpos hxy hxz hyz hDX hDY hDZ hok

/-! ## Section 4. Case 2 (`(x, y)` hits `≥ 2` in `{4, 5, 6}`) -/

private theorem lift8_000_case2_half (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hsum_le : x + y ≤ 2 * d)
    (h2xy : 2 ≤ is1237 (triTag952 x y 0) + is1237 (triTag952 x y d) + is1237 (triTag952 x y (2 * d))) :
    0 ≤ lift8_952 0 d x y z false false false := by
  by_cases hgen : is1237 (triTag952 x y z) = 0 ∧
      is1237 (triTag952 x z 0) = 0 ∧ is1237 (triTag952 x z d) = 0 ∧ is1237 (triTag952 x z (2 * d)) = 0 ∧
      is1237 (triTag952 y z 0) = 0 ∧ is1237 (triTag952 y z d) = 0 ∧ is1237 (triTag952 y z (2 * d)) = 0
  · -- Case 2a: `z` is completely generic (`+480` slack universally!)
    rcases hgen with ⟨hu0, hxz0, hxz1, hxz2, hyz0, hyz1, hyz2⟩
    rw [lift8_disjoint_000_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2]
    have b0 := edgeCost_le_edgeMaxBound x y z 0 hxy hxz hyz hx0 hy0 hz0
    have b1 := edgeCost_le_edgeMaxBound x y z d hxy hxz hyz hx1 hy1 hz1
    have b2 := edgeCost_le_edgeMaxBound x y z (2 * d) hxy hxz hyz hx2 hy2 hz2
    have h1_le : ∀ t, is1237 t ≤ 1 := is1237_le_one
    have m0 := h1_le (triTag952 x y 0)
    have m1 := h1_le (triTag952 x y d)
    have m2 := h1_le (triTag952 x y (2 * d))
    rw [hxz0, hyz0] at b0; rw [hxz1, hyz1] at b1; rw [hxz2, hyz2] at b2
    have htot := arith_not456_le3 (triTag952 x y z)
      (is1237 (triTag952 x y 0) + 0 + 0) (is1237 (triTag952 x y d) + 0 + 0)
      (is1237 (triTag952 x y (2 * d)) + 0 + 0)
      (triTag952_mem_valid x y z) hu0 (by omega)
    omega
  · -- Case 2b: `(x, y)` hits `≥ 2` in `{4, 5, 6}` AND `z` hits `≥ 1` of the 7 lines in `{4, 5, 6}`!
    have to_in : ∀ t, is1237 t = 1 → t = 4 ∨ t = 5 ∨ t = 6 := is1237_eq_one_imp
    have h1_le : ∀ t, is1237 t ≤ 1 := is1237_le_one
    have m0 := h1_le (triTag952 x y 0)
    have m1 := h1_le (triTag952 x y d)
    have m2 := h1_le (triTag952 x y (2 * d))
    have hraw : ∃ t ∈ pairs1237Raw, 0 < t.1 ∧ t.1 * x = t.2.1 * d ∧ t.1 * y = t.2.2 * d := by
      by_cases c01 : is1237 (triTag952 x y 0) = 1 ∧ is1237 (triTag952 x y d) = 1
      · rcases triTag952_in1237_imp_pos168 x y 0 (to_in _ c01.1) with ⟨r1, hr1, he1⟩
        rcases triTag952_in1237_imp_pos168 x y d (to_in _ c01.2) with ⟨r2, hr2, he2⟩
        exact solve_two_pos_mem_raw 168 d x y 0 1 r1 r2 pos1237_168 (by decide) hd (by decide)
          (by simp) hr1 hr2 (by simpa using he1) (by simpa using he2)
      · by_cases c02 : is1237 (triTag952 x y 0) = 1 ∧ is1237 (triTag952 x y (2 * d)) = 1
        · rcases triTag952_in1237_imp_pos168 x y 0 (to_in _ c02.1) with ⟨r1, hr1, he1⟩
          rcases triTag952_in1237_imp_pos168 x y (2 * d) (to_in _ c02.2) with ⟨r2, hr2, he2⟩
          exact solve_two_pos_mem_raw 168 d x y 0 2 r1 r2 pos1237_168 (by decide) hd (by decide)
            (by simp) hr1 hr2 (by simpa using he1) (by simpa using he2)
        · have c12 : is1237 (triTag952 x y d) = 1 ∧ is1237 (triTag952 x y (2 * d)) = 1 := by omega
          rcases triTag952_in1237_imp_pos168 x y d (to_in _ c12.1) with ⟨r1, hr1, he1⟩
          rcases triTag952_in1237_imp_pos168 x y (2 * d) (to_in _ c12.2) with ⟨r2, hr2, he2⟩
          exact solve_two_pos_mem_raw 168 d x y 1 2 r1 r2 pos1237_168 (by decide) hd (by decide)
            (by simp) hr1 hr2 (by simpa using he1) (by simpa using he2)
    rcases hraw with ⟨⟨D0, U0, V0⟩, hmem_raw, hD0_pos, hU0_eq, hV0_eq⟩
    dsimp only at hD0_pos hU0_eq hV0_eq
    have ne_raw : ∀ u v U V : Int, u ≠ v → D0 * u = U * d → D0 * v = V * d → U ≠ V := by
      intro u v U V huv hU' hV' he
      have : D0 * (u - v) = 0 := by rw [Int.mul_sub, hU', hV', he]; omega
      exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
    have hU0_0 := ne_raw x 0 U0 0 hx0 hU0_eq (by omega)
    have hU0_1 := ne_raw x d U0 D0 hx1 hU0_eq rfl
    have hU0_2 := ne_raw x (2 * d) U0 (2 * D0) hx2 hU0_eq (by ac_rfl)
    have hV0_0 := ne_raw y 0 V0 0 hy0 hV0_eq (by omega)
    have hV0_1 := ne_raw y d V0 D0 hy1 hV0_eq rfl
    have hV0_2 := ne_raw y (2 * d) V0 (2 * D0) hy2 hV0_eq (by ac_rfl)
    have hUV0 := ne_raw x y U0 V0 hxy hU0_eq hV0_eq
    have hUV_le : U0 + V0 ≤ 2 * D0 := by
      have hm : (U0 + V0) * d ≤ (2 * D0) * d := by
        rw [Int.add_mul, ← hU0_eq, ← hV0_eq, ← Int.mul_add]
        have : (2 * D0) * d = D0 * (2 * d) := by ac_rfl
        rw [this]
        have := Int.mul_nonneg (by omega : 0 ≤ D0) (by omega : 0 ≤ 2 * d - (x + y))
        rw [Int.mul_sub] at this; omega
      exact if hle : U0 + V0 ≤ 2 * D0 then hle else False.elim (by
        have hpos : 0 < (U0 + V0 - 2 * D0) * d := Int.mul_pos (by omega) hd
        rw [Int.sub_mul] at hpos; omega)
    have hsound := List.all_eq_true.mp pairs1237_raw_sound_half (D0, U0, V0) hmem_raw
    dsimp only at hsound
    have hD0_notle : ¬ (D0 ≤ 0) := by omega
    simp only [hD0_notle, decide_false, beq_false_of_ne hU0_0, beq_false_of_ne hU0_1,
      beq_false_of_ne hU0_2, beq_false_of_ne hV0_0, beq_false_of_ne hV0_1,
      beq_false_of_ne hV0_2, beq_false_of_ne hUV0, hUV_le, decide_true, Bool.not_true,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsound
    rcases List.any_eq_true.mp hsound with ⟨⟨D, U, V⟩, hmem_half, hmatch⟩
    dsimp only at hmatch
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
    rcases hmatch with ⟨hD_pos, hord | hswap⟩
    · -- Ordered: `D * x = U * d` and `D * y = V * d`
      rcases eq_of_scaled_rat D0 U0 V0 D U V d x y hD0_pos hU0_eq hV0_eq hord.1 hord.2 with ⟨hDx, hDy⟩
      have hZ_mem : ∃ Z ∈ candZ1237Raw D U V, 168 * D * z = Z * d := by
        have mkZ : ∀ (a b A B : Int), D * a = A * d → D * b = B * d →
            is1237 (triTag952 a b z) = 1 →
            ∃ r ∈ pos1237_168, 168 * D * z = ((168 - r) * A + r * B) * d := by
          intro a b A B hDa hDb hit
          rcases triTag952_in1237_imp_pos168 a b z (to_in _ hit) with ⟨r, hr, heq⟩
          refine ⟨r, hr, ?_⟩
          have h1 : 168 * z = (168 - r) * a + r * b := by
            rw [Int.mul_sub, Int.mul_sub] at heq; rw [Int.sub_mul]; omega
          have h2 : 168 * D * z = D * (168 * z) := by ac_rfl
          rw [h2, h1, Int.mul_add]
          have s1 : D * ((168 - r) * a) = (168 - r) * (D * a) := by ac_rfl
          have s2 : D * (r * b) = r * (D * b) := by ac_rfl
          rw [s1, s2, hDa, hDb, Int.add_mul]; ac_rfl
        have hD0 : D * 0 = 0 * d := by omega
        have hD1 : D * d = D * d := rfl
        have hD2 : D * (2 * d) = (2 * D) * d := by ac_rfl
        by_cases c1 : is1237 (triTag952 x y z) = 1
        · rcases mkZ x y U V hDx hDy c1 with ⟨r, hr, hZ⟩
          refine ⟨_, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)))))
        by_cases c2 : is1237 (triTag952 x z 0) = 1
        · rcases mkZ x 0 U 0 hDx hD0 (by rw [triTag952_swap12]; exact c2) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U, ?_, by simpa using hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))))
        by_cases c3 : is1237 (triTag952 x z d) = 1
        · rcases mkZ x d U D hDx hD1 (by rw [triTag952_swap12]; exact c3) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U + r * D, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))))
        by_cases c4 : is1237 (triTag952 x z (2 * d)) = 1
        · rcases mkZ x (2 * d) U (2 * D) hDx hD2 (by rw [triTag952_swap12]; exact c4) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U + 2 * r * D, ?_, by
            have : r * (2 * D) = 2 * r * D := by ac_rfl
            rw [← this]; exact hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))
        by_cases c5 : is1237 (triTag952 y z 0) = 1
        · rcases mkZ y 0 V 0 hDy hD0 (by rw [triTag952_swap12]; exact c5) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V, ?_, by simpa using hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
        by_cases c6 : is1237 (triTag952 y z d) = 1
        · rcases mkZ y d V D hDy hD1 (by rw [triTag952_swap12]; exact c6) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V + r * D, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
        · have c7 : is1237 (triTag952 y z (2 * d)) = 1 := by
            have b1 := h1_le (triTag952 x y z); have b2 := h1_le (triTag952 x z 0)
            have b3 := h1_le (triTag952 x z d); have b4 := h1_le (triTag952 x z (2 * d))
            have b5 := h1_le (triTag952 y z 0); have b6 := h1_le (triTag952 y z d)
            have b7 := h1_le (triTag952 y z (2 * d))
            exact if h7 : is1237 (triTag952 y z (2 * d)) = 1 then h7
              else False.elim (hgen ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
          rcases mkZ y (2 * d) V (2 * D) hDy hD2 (by rw [triTag952_swap12]; exact c7) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V + 2 * r * D, ?_, by
            have : r * (2 * D) = 2 * r * D := by ac_rfl
            rw [← this]; exact hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inr ⟨r, hr, rfl⟩
      rcases hZ_mem with ⟨Z, hZ_raw, hZ_eq⟩
      have h168D_pos : 0 < 168 * D := Int.mul_pos (by decide) hD_pos
      have hX168 : 168 * D * x = (168 * U) * d := by
        have s1 : 168 * D * x = 168 * (D * x) := by ac_rfl
        rw [s1, hDx]; ac_rfl
      have hY168 : 168 * D * y = (168 * V) * d := by
        have s1 : 168 * D * y = 168 * (D * y) := by ac_rfl
        rw [s1, hDy]; ac_rfl
      have ne168 : ∀ u v A B : Int, u ≠ v → 168 * D * u = A * d → 168 * D * v = B * d → A ≠ B := by
        intro u v A B huv hA hB he
        have : (168 * D) * (u - v) = 0 := by rw [Int.mul_sub, hA, hB, he]; omega
        exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
      have hZ_clean : Z ∈ candZ1237Clean D U V := mem_candZ1237Clean D U V Z hZ_raw
        (ne168 z 0 Z 0 hz0 hZ_eq (by omega))
        (ne168 z d Z (168 * D) hz1 hZ_eq rfl)
        (ne168 z (2 * d) Z (336 * D) hz2 hZ_eq (by have h336 : (336 : Int) = 168 * 2 := rfl; rw [h336]; ac_rfl))
        (ne168 z x Z (168 * U) (Ne.symm hxz) hZ_eq hX168)
        (ne168 z y Z (168 * V) (Ne.symm hyz) hZ_eq hY168)
      have hpair := List.all_eq_true.mp case2b_all_ok (D, U, V) hmem_half
      unfold checkPair000 at hpair
      have hok := of_decide_eq_true (List.all_eq_true.mp hpair Z hZ_clean)
      exact lift8_000_of_scaled d (168 * D) x y z (168 * U) (168 * V) Z hd h168D_pos hxy hxz hyz
        hX168 hY168 hZ_eq hok
    · -- Swapped: `D * x = V * d` and `D * y = U * d` -> swap `x ↔ y`!
      rcases eq_of_scaled_rat D0 U0 V0 D V U d x y hD0_pos hU0_eq hV0_eq hswap.2 hswap.1 with ⟨hDx, hDy⟩
      rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
      have hZ_mem : ∃ Z ∈ candZ1237Raw D U V, 168 * D * z = Z * d := by
        have mkZ : ∀ (a b A B : Int), D * a = A * d → D * b = B * d →
            is1237 (triTag952 a b z) = 1 →
            ∃ r ∈ pos1237_168, 168 * D * z = ((168 - r) * A + r * B) * d := by
          intro a b A B hDa hDb hit
          rcases triTag952_in1237_imp_pos168 a b z (to_in _ hit) with ⟨r, hr, heq⟩
          refine ⟨r, hr, ?_⟩
          have h1 : 168 * z = (168 - r) * a + r * b := by
            rw [Int.mul_sub, Int.mul_sub] at heq; rw [Int.sub_mul]; omega
          have h2 : 168 * D * z = D * (168 * z) := by ac_rfl
          rw [h2, h1, Int.mul_add]
          have s1 : D * ((168 - r) * a) = (168 - r) * (D * a) := by ac_rfl
          have s2 : D * (r * b) = r * (D * b) := by ac_rfl
          rw [s1, s2, hDa, hDb, Int.add_mul]; ac_rfl
        have hD0 : D * 0 = 0 * d := by omega
        have hD1 : D * d = D * d := rfl
        have hD2 : D * (2 * d) = (2 * D) * d := by ac_rfl
        by_cases c1 : is1237 (triTag952 x y z) = 1
        · rcases mkZ y x U V hDy hDx (by rw [triTag952_swap01]; exact c1) with ⟨r, hr, hZ⟩
          refine ⟨_, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨r, hr, rfl⟩)))))
        by_cases c2 : is1237 (triTag952 y z 0) = 1
        · rcases mkZ y 0 U 0 hDy hD0 (by rw [triTag952_swap12]; exact c2) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U, ?_, by simpa using hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))))
        by_cases c3 : is1237 (triTag952 y z d) = 1
        · rcases mkZ y d U D hDy hD1 (by rw [triTag952_swap12]; exact c3) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U + r * D, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))))
        by_cases c4 : is1237 (triTag952 y z (2 * d)) = 1
        · rcases mkZ y (2 * d) U (2 * D) hDy hD2 (by rw [triTag952_swap12]; exact c4) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * U + 2 * r * D, ?_, by
            have : r * (2 * D) = 2 * r * D := by ac_rfl
            rw [← this]; exact hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))
        by_cases c5 : is1237 (triTag952 x z 0) = 1
        · rcases mkZ x 0 V 0 hDx hD0 (by rw [triTag952_swap12]; exact c5) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V, ?_, by simpa using hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
        by_cases c6 : is1237 (triTag952 x z d) = 1
        · rcases mkZ x d V D hDx hD1 (by rw [triTag952_swap12]; exact c6) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V + r * D, ?_, hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
        · have c7 : is1237 (triTag952 x z (2 * d)) = 1 := by
            have b1 := h1_le (triTag952 x y z); have b2 := h1_le (triTag952 x z 0)
            have b3 := h1_le (triTag952 x z d); have b4 := h1_le (triTag952 x z (2 * d))
            have b5 := h1_le (triTag952 y z 0); have b6 := h1_le (triTag952 y z d)
            have b7 := h1_le (triTag952 y z (2 * d))
            exact if h7 : is1237 (triTag952 x z (2 * d)) = 1 then h7
              else False.elim (hgen ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
          rcases mkZ x (2 * d) V (2 * D) hDx hD2 (by rw [triTag952_swap12]; exact c7) with ⟨r, hr, hZ⟩
          refine ⟨(168 - r) * V + 2 * r * D, ?_, by
            have : r * (2 * D) = 2 * r * D := by ac_rfl
            rw [← this]; exact hZ⟩
          unfold candZ1237Raw; simp only [List.mem_append, List.mem_map]
          exact Or.inr ⟨r, hr, rfl⟩
      rcases hZ_mem with ⟨Z, hZ_raw, hZ_eq⟩
      have h168D_pos : 0 < 168 * D := Int.mul_pos (by decide) hD_pos
      have hY168 : 168 * D * y = (168 * U) * d := by
        have s1 : 168 * D * y = 168 * (D * y) := by ac_rfl
        rw [s1, hDy]; ac_rfl
      have hX168 : 168 * D * x = (168 * V) * d := by
        have s1 : 168 * D * x = 168 * (D * x) := by ac_rfl
        rw [s1, hDx]; ac_rfl
      have ne168 : ∀ u v A B : Int, u ≠ v → 168 * D * u = A * d → 168 * D * v = B * d → A ≠ B := by
        intro u v A B huv hA hB he
        have : (168 * D) * (u - v) = 0 := by rw [Int.mul_sub, hA, hB, he]; omega
        exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
      have hZ_clean : Z ∈ candZ1237Clean D U V := mem_candZ1237Clean D U V Z hZ_raw
        (ne168 z 0 Z 0 hz0 hZ_eq (by omega))
        (ne168 z d Z (168 * D) hz1 hZ_eq rfl)
        (ne168 z (2 * d) Z (336 * D) hz2 hZ_eq (by have h336 : (336 : Int) = 168 * 2 := rfl; rw [h336]; ac_rfl))
        (ne168 z y Z (168 * U) (Ne.symm hyz) hZ_eq hY168)
        (ne168 z x Z (168 * V) (Ne.symm hxz) hZ_eq hX168)
      have hpair := List.all_eq_true.mp case2b_all_ok (D, U, V) hmem_half
      unfold checkPair000 at hpair
      have hok := of_decide_eq_true (List.all_eq_true.mp hpair Z hZ_clean)
      exact lift8_000_of_scaled d (168 * D) y x z (168 * U) (168 * V) Z hd h168D_pos (Ne.symm hxy) hyz hxz
        hY168 hX168 hZ_eq hok

private theorem lift8_000_case2_xy (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (h2xy : 2 ≤ is1237 (triTag952 x y 0) + is1237 (triTag952 x y d) + is1237 (triTag952 x y (2 * d))) :
    0 ≤ lift8_952 0 d x y z false false false := by
  by_cases hle : x + y ≤ 2 * d
  · exact lift8_000_case2_half d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hle h2xy
  · rw [← lift8_952_reflect d x y z hxy hxz hyz false false false]
    have ht0 : triTag952 (2 * d - x) (2 * d - y) 0 = triTag952 x y (2 * d) := by
      have : (0 : Int) = 2 * d - 2 * d := by omega
      rw [this, triTag952_reflect]
    have ht1 : triTag952 (2 * d - x) (2 * d - y) d = triTag952 x y d := by
      have h := triTag952_reflect x y d (2 * d)
      have he : 2 * d - d = d := by omega
      rw [he] at h; exact h
    have ht2 : triTag952 (2 * d - x) (2 * d - y) (2 * d) = triTag952 x y 0 := by
      have h := triTag952_reflect x y 0 (2 * d)
      have he : 2 * d - 0 = 2 * d := by omega
      rw [he] at h; exact h
    exact lift8_000_case2_half d (2 * d - x) (2 * d - y) (2 * d - z) hd
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by rw [ht0, ht1, ht2]; omega)

/-! ## Section 5. Master Disjoint Mask `000` Theorem and Unified All-`N` `lift8_952_all_nonneg` -/

theorem lift8_disjoint_000 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    0 ≤ lift8_952 0 d x y z false false false := by
  let p01 := is1237 (triTag952 x y 0) + is1237 (triTag952 x y d) + is1237 (triTag952 x y (2 * d))
  let p02 := is1237 (triTag952 x z 0) + is1237 (triTag952 x z d) + is1237 (triTag952 x z (2 * d))
  let p12 := is1237 (triTag952 y z 0) + is1237 (triTag952 y z d) + is1237 (triTag952 y z (2 * d))
  by_cases h01 : 2 ≤ p01
  · exact lift8_000_case2_xy d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 h01
  by_cases h02 : 2 ≤ p02
  · rw [← lift8_952_swap12 0 d x y z hxy hxz hyz false false false]
    exact lift8_000_case2_xy d x z y hd hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2 h02
  by_cases h12 : 2 ≤ p12
  · rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
    rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz false false false]
    exact lift8_000_case2_xy d y z x hd hyz (Ne.symm hxy) (Ne.symm hxz) hy0 hy1 hy2 hz0 hz1 hz2 hx0 hx1 hx2 h12
  -- Now Case 1: EVERY pair has `≤ 1` hit in `{4, 5, 6}`!
  let e0 := is1237 (triTag952 x y 0) + is1237 (triTag952 x z 0) + is1237 (triTag952 y z 0)
  let e1 := is1237 (triTag952 x y d) + is1237 (triTag952 x z d) + is1237 (triTag952 y z d)
  let e2 := is1237 (triTag952 x y (2 * d)) + is1237 (triTag952 x z (2 * d)) + is1237 (triTag952 y z (2 * d))
  have hsum_eq : e0 + e1 + e2 = p01 + p02 + p12 := by dsimp only [e0, e1, e2, p01, p02, p12]; omega
  have htot_le3 : e0 + e1 + e2 ≤ 3 := by omega
  have b0 := edgeCost_le_edgeMaxBound x y z 0 hxy hxz hyz hx0 hy0 hz0
  have b1 := edgeCost_le_edgeMaxBound x y z d hxy hxz hyz hx1 hy1 hz1
  have b2 := edgeCost_le_edgeMaxBound x y z (2 * d) hxy hxz hyz hx2 hy2 hz2
  have hmain := lift8_disjoint_000_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
  by_cases htU456 : is1237 (triTag952 x y z) = 0
  · -- Subcase 1a: `tU ∉ {4, 5, 6}` and `e0 + e1 + e2 ≤ 3` -> pure arithmetic!
    have htot := arith_not456_le3 (triTag952 x y z) e0 e1 e2
      (triTag952_mem_valid x y z) htU456 htot_le3
    dsimp only [e0, e1, e2] at htot
    omega
  · -- `tU ∈ {4, 5, 6}`!
    have hU1 : is1237 (triTag952 x y z) = 1 := is1237_ne_zero_imp _ htU456
    have htU_mem : triTag952 x y z = 4 ∨ triTag952 x y z = 5 ∨ triTag952 x y z = 6 :=
      is1237_eq_one_imp _ hU1
    -- Subcase 1b: some edge has `≥ 2` hits -> 4-point lemma closes with `+336` slack!
    by_cases he0 : 2 ≤ e0
    · have hf := fourPt_any_2hits_bound 0 x y z hxy hxz hyz hx0 hy0 hz0 he0
      have hbd := arith_456_2hit (triTag952 x y z) e1 e2 htU_mem (by omega)
      dsimp only [e1, e2] at hbd; omega
    by_cases he1 : 2 ≤ e1
    · have hf := fourPt_any_2hits_bound d x y z hxy hxz hyz hx1 hy1 hz1 he1
      have hbd := arith_456_2hit (triTag952 x y z) e0 e2 htU_mem (by omega)
      dsimp only [e0, e2] at hbd; omega
    by_cases he2 : 2 ≤ e2
    · have hf := fourPt_any_2hits_bound (2 * d) x y z hxy hxz hyz hx2 hy2 hz2 he2
      have hbd := arith_456_2hit (triTag952 x y z) e0 e1 htU_mem (by omega)
      dsimp only [e0, e1] at hbd; omega
    -- Every edge has `≤ 1` hit! If `e0 + e1 + e2 ≤ 2`, pure arithmetic closes!
    by_cases hle2 : e0 + e1 + e2 ≤ 2
    · have hbd := arith_456_le2 (triTag952 x y z) e0 e1 e2 htU_mem (by omega) (by omega) (by omega) hle2
      dsimp only [e0, e1, e2] at hbd; omega
    -- Subcase 1c: `e0 = e1 = e2 = 1` AND `p01 = p02 = p12 = 1` -> exact bijection between 3 pairs and 3 edges!
    have he_all : e0 = 1 ∧ e1 = 1 ∧ e2 = 1 := by omega
    have hp_all : p01 = 1 ∧ p02 = 1 ∧ p12 = 1 := by omega
    have h1_le : ∀ t, is1237 t ≤ 1 := is1237_le_one
    -- 6 permutations of `(x, y, z)` send the bijection to `(x,y,0), (x,z,d), (y,z,2d)`!
    have b_xy0 := h1_le (triTag952 x y 0); have b_xy1 := h1_le (triTag952 x y d); have b_xy2 := h1_le (triTag952 x y (2 * d))
    have b_xz0 := h1_le (triTag952 x z 0); have b_xz1 := h1_le (triTag952 x z d); have b_xz2 := h1_le (triTag952 x z (2 * d))
    have b_yz0 := h1_le (triTag952 y z 0); have b_yz1 := h1_le (triTag952 y z d); have b_yz2 := h1_le (triTag952 y z (2 * d))
    by_cases c1 : is1237 (triTag952 x y 0) = 1
    · by_cases c2 : is1237 (triTag952 x z d) = 1
      · have c3 : is1237 (triTag952 y z (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
        exact lift8_000_case1c_111 d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hU1 c1 c2 c3
      · -- (x,y,0), (y,z,d), (x,z,2d) -> swap x <-> y!
        have c2' : is1237 (triTag952 y z d) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
        have c3' : is1237 (triTag952 x z (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
        rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
        exact lift8_000_case1c_111 d y x z hd (Ne.symm hxy) hyz hxz hy0 hy1 hy2 hx0 hx1 hx2 hz0 hz1 hz2
          (by rw [triTag952_swap01]; exact hU1) (by rw [triTag952_swap01]; exact c1) c2' c3'
    · by_cases c1' : is1237 (triTag952 x z 0) = 1
      · by_cases c2 : is1237 (triTag952 x y d) = 1
        · -- (x,z,0), (x,y,d), (y,z,2d) -> swap y <-> z!
          have c3 : is1237 (triTag952 y z (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          rw [← lift8_952_swap12 0 d x y z hxy hxz hyz false false false]
          exact lift8_000_case1c_111 d x z y hd hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2
            (by rw [triTag952_swap12]; exact hU1) c1' c2 (by rw [triTag952_swap01]; exact c3)
        · -- (x,z,0), (y,z,d), (x,y,2d) -> map (x,y,z) -> (z,x,y)
          have c2' : is1237 (triTag952 y z d) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          have c3' : is1237 (triTag952 x y (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
          rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz false false false]
          rw [← lift8_952_swap01 0 d y z x hyz (Ne.symm hxy) (Ne.symm hxz) false false false]
          rw [← lift8_952_swap12 0 d z y x (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) false false false]
          exact lift8_000_case1c_111 d z x y hd (Ne.symm hxz) (Ne.symm hyz) hxy hz0 hz1 hz2 hx0 hx1 hx2 hy0 hy1 hy2
            (by rw [triTag952_swap01, triTag952_swap12]; exact hU1)
            (by rw [triTag952_swap01]; exact c1') (by rw [triTag952_swap01]; exact c2') c3'
      · -- (y,z,0) = 1
        have c1'' : is1237 (triTag952 y z 0) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
        by_cases c2 : is1237 (triTag952 x y d) = 1
        · -- (y,z,0), (x,y,d), (x,z,2d) -> map (x,y,z) -> (y,z,x)
          have c3 : is1237 (triTag952 x z (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
          rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz false false false]
          exact lift8_000_case1c_111 d y z x hd hyz (Ne.symm hxy) (Ne.symm hxz) hy0 hy1 hy2 hz0 hz1 hz2 hx0 hx1 hx2
            (by rw [triTag952_swap12, triTag952_swap01]; exact hU1)
            c1'' (by rw [triTag952_swap01]; exact c2) (by rw [triTag952_swap01]; exact c3)
        · -- (y,z,0), (x,z,d), (x,y,2d) -> map (x,y,z) -> (z,y,x)
          have c2' : is1237 (triTag952 x z d) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          have c3' : is1237 (triTag952 x y (2 * d)) = 1 := by dsimp only [e0, e1, e2, p01, p02, p12] at he_all hp_all; omega
          rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false false]
          rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz false false false]
          rw [← lift8_952_swap01 0 d y z x hyz (Ne.symm hxy) (Ne.symm hxz) false false false]
          exact lift8_000_case1c_111 d z y x hd (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hz0 hz1 hz2 hy0 hy1 hy2 hx0 hx1 hx2
            (by rw [triTag952_swap01, triTag952_swap12, triTag952_swap01]; exact hU1)
            (by rw [triTag952_swap01]; exact c1'') (by rw [triTag952_swap01]; exact c2') (by rw [triTag952_swap01]; exact c3')

/-- **UNCONDITIONAL ALL-`N` UNIVERSAL LIFT NONNEGATIVITY (`lift8_952_all_nonneg`)**:
    For EVERY `d > 0`, EVERY distinct integers `x, y, z`, and EVERY `(b0, b1, b2) : Bool^3`,
    `0 ≤ lift8_952 0 d x y z b0 b1 b2`. -/
theorem lift8_952_all_nonneg (d x y z : Int) (b0 b1 b2 : Bool)
    (hd : 0 < d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  by_cases hov : (x = 0 ∨ x = d ∨ x = 2 * d) ∨ (y = 0 ∨ y = d ∨ y = 2 * d) ∨ (z = 0 ∨ z = d ∨ z = 2 * d)
  · exact lift8_952_overlap_ge1 d x y z hd hxy hxz hyz hov b0 b1 b2
  · have hx0 : x ≠ 0 := fun h => hov (Or.inl (Or.inl h))
    have hx1 : x ≠ d := fun h => hov (Or.inl (Or.inr (Or.inl h)))
    have hx2 : x ≠ 2 * d := fun h => hov (Or.inl (Or.inr (Or.inr h)))
    have hy0 : y ≠ 0 := fun h => hov (Or.inr (Or.inl (Or.inl h)))
    have hy1 : y ≠ d := fun h => hov (Or.inr (Or.inl (Or.inr (Or.inl h))))
    have hy2 : y ≠ 2 * d := fun h => hov (Or.inr (Or.inl (Or.inr (Or.inr h))))
    have hz0 : z ≠ 0 := fun h => hov (Or.inr (Or.inr (Or.inl h)))
    have hz1 : z ≠ d := fun h => hov (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hz2 : z ≠ 2 * d := fun h => hov (Or.inr (Or.inr (Or.inr (Or.inr h))))
    by_cases h000 : b0 = false ∧ b1 = false ∧ b2 = false
    · rcases h000 with ⟨rfl, rfl, rfl⟩
      exact lift8_disjoint_000 d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
    · exact lift8_disjoint_not000 d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 b0 b1 b2 h000

end SA3AllN
