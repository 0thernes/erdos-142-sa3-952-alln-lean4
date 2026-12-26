import SA3AllN.Overlap1Cert

/-!
# Complete All-`N` Proof for Overlaps 3, 2, and 1 (`{x, y, z} ∩ {0, d, 2d} ≠ ∅`)

Proves `lift8_952_overlap_ge1`: for every `d > 0`, distinct `x, y, z : Int` with at least one
element in `{0, d, 2*d}`, and all 8 sign patterns `(b0, b1, b2) : Bool`,
`0 ≤ lift8_952 0 d x y z b0 b1 b2`.
-/

namespace SA3AllN

/-! ## Section 1. Shared Symmetry and Scaling Bridge Helpers -/

theorem lift8_of_scaled (d S x y z X Y Z : Int) (hd : 0 < d) (hS : 0 < S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : S * x = X * d) (hy : S * y = Y * d) (hz : S * z = Z * d)
    (hok : lift8AllNonneg S X Y Z = true) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  have hXY : X ≠ Y := by
    intro h; subst h
    have h0 : S * (x - y) = 0 := by rw [Int.mul_sub]; omega
    exact (Int.mul_eq_zero.mp h0).elim (by omega) (by omega)
  have hXZ : X ≠ Z := by
    intro h; subst h
    have h0 : S * (x - z) = 0 := by rw [Int.mul_sub]; omega
    exact (Int.mul_eq_zero.mp h0).elim (by omega) (by omega)
  have hYZ : Y ≠ Z := by
    intro h; subst h
    have h0 : S * (y - z) = 0 := by rw [Int.mul_sub]; omega
    exact (Int.mul_eq_zero.mp h0).elim (by omega) (by omega)
  intro b0 b1 b2
  have h1 := lift8_952_scale 0 d x y z S hS hxy hxz hyz b0 b1 b2
  rw [Int.mul_zero, hx, hy, hz] at h1
  have h2 := lift8_952_scale 0 S X Y Z d hd hXY hXZ hYZ b0 b1 b2
  rw [Int.mul_zero, Int.mul_comm d S, Int.mul_comm d X, Int.mul_comm d Y, Int.mul_comm d Z] at h2
  rw [← h1, h2]
  exact lift8_of_lift8AllNonneg S X Y Z hok b0 b1 b2

theorem lift8_nonneg_swap01 {d x y z : Int} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ b0 b1 b2, 0 ≤ lift8_952 0 d y x z b0 b1 b2) :
    ∀ b0 b1 b2, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  intro b0 b1 b2
  rw [← lift8_952_swap01 0 d x y z hxy hxz hyz b0 b1 b2]
  exact h b1 b0 b2

theorem lift8_nonneg_swap12 {d x y z : Int} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ b0 b1 b2, 0 ≤ lift8_952 0 d x z y b0 b1 b2) :
    ∀ b0 b1 b2, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  intro b0 b1 b2
  rw [← lift8_952_swap12 0 d x y z hxy hxz hyz b0 b1 b2]
  exact h b0 b2 b1

theorem lift8_nonneg_swap02 {d x y z : Int} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ b0 b1 b2, 0 ≤ lift8_952 0 d z y x b0 b1 b2) :
    ∀ b0 b1 b2, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  apply lift8_nonneg_swap01 hxy hxz hyz
  apply lift8_nonneg_swap12 (Ne.symm hxy) hyz hxz
  apply lift8_nonneg_swap01 hyz (Ne.symm hxy) (Ne.symm hxz)
  exact h

theorem lift8_nonneg_reflect {d x y z : Int} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ b0 b1 b2, 0 ≤ lift8_952 0 d (2 * d - x) (2 * d - y) (2 * d - z) b0 b1 b2) :
    ∀ b0 b1 b2, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  intro b0 b1 b2
  rw [← lift8_952_reflect d x y z hxy hxz hyz b0 b1 b2]
  exact h b0 b1 b2

private theorem triTag952_0_d_2d (d : Int) (hd : 0 < d) : triTag952 0 d (2 * d) = 0 := by
  have h := triTag952_scale 0 1 2 d hd
  rw [Int.mul_zero, Int.mul_one] at h
  have h2 : d * 2 = 2 * d := Int.mul_comm d 2
  rw [h2] at h; rw [h]; decide

private theorem quadW952_contains_ap (d w : Int) (hd : 0 < d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d) :
    quadW952 0 d w (2 * d) = 0 ∧ quadW952 0 (2 * d) w d = 0 := by
  have h1 : quadW952 0 d w (2 * d) = 0 := by
    have hb := quadW952_bounds 0 d w (2 * d)
      ⟨by omega, Ne.symm hw0, by omega, Ne.symm hw1, by omega, hw2⟩
    have hap : triTag952 0 d (2 * d) = 0 := triTag952_0_d_2d d hd
    have hlo : quadMinLB (triTag952 0 d w) (triTag952 0 d (2 * d)) (triTag952 0 w (2 * d)) (triTag952 d w (2 * d)) = 0 := by
      unfold quadMinLB; simp [hap]
    have hhi : quadMaxUB (triTag952 0 d w) (triTag952 0 d (2 * d)) (triTag952 0 w (2 * d)) (triTag952 d w (2 * d)) = 0 := by
      unfold quadMaxUB; simp [hap]
    omega
  have h2 : quadW952 0 (2 * d) w d = quadW952 0 d w (2 * d) :=
    quadW952_perm
      (by intro u; constructor <;> (intro hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
      ⟨by omega, Ne.symm hw0, by omega, Ne.symm hw2, by omega, hw1⟩
      ⟨by omega, Ne.symm hw0, by omega, Ne.symm hw1, by omega, hw2⟩
  exact ⟨h1, by rw [h2, h1]⟩

/-! ## Section 2. Overlap 3 (`{x, y, z} = {0, d, 2d}`) -/

private theorem lift8_ov3_sorted (d : Int) (hd : 0 < d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d 0 d (2 * d) b0 b1 b2 :=
  lift8_of_scaled d 1 0 d (2 * d) 0 1 2 hd (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ov3_lift8_ok

private theorem ne_of_scale_eq (S d a b A B : Int) (hS : 0 < S)
    (hab : a ≠ b) (ha : S * a = A * d) (hb : S * b = B * d) : A ≠ B := by
  intro h; subst h
  have : S * (a - b) = 0 := by rw [Int.mul_sub]; omega
  exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)

set_option maxRecDepth 4096 in
private theorem ov1Light1_sym :
    ov1Light1Clean_504.all (fun U => ov1Light1Clean_504.contains (1008 - U)) = true := by decide

theorem lift8_ov3 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = 0 ∨ x = d ∨ x = 2 * d)
    (hy : y = 0 ∨ y = d ∨ y = 2 * d)
    (hz : z = 0 ∨ z = d ∨ z = 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz
  all_goals try exact False.elim (by omega)
  · rw [hx, hy, hz]; exact lift8_ov3_sorted d hd
  · rw [hx, hy, hz]; exact lift8_nonneg_swap12 (by omega) (by omega) (by omega) (lift8_ov3_sorted d hd)
  · rw [hx, hy, hz]; exact lift8_nonneg_swap01 (by omega) (by omega) (by omega) (lift8_ov3_sorted d hd)
  · rw [hx, hy, hz]; apply lift8_nonneg_swap01 (by omega) (by omega) (by omega)
    exact lift8_nonneg_swap02 (by omega) (by omega) (by omega) (lift8_ov3_sorted d hd)
  · rw [hx, hy, hz]; apply lift8_nonneg_swap02 (by omega) (by omega) (by omega)
    exact lift8_nonneg_swap01 (by omega) (by omega) (by omega) (lift8_ov3_sorted d hd)
  · rw [hx, hy, hz]; exact lift8_nonneg_swap02 (by omega) (by omega) (by omega) (lift8_ov3_sorted d hd)

/-! ## Section 3. Overlap 2 (Two Elements in `{0, d, 2d}`, One Outside) -/

private theorem ov2_non_generic_W (d w : Int) (_hd : 0 < d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d)
    (hng : ¬ (triTag952 0 d w = 3 ∧ triTag952 0 (2 * d) w = 3 ∧ triTag952 d (2 * d) w = 3)) :
    ∃ W ∈ ov2Clean_504, 504 * w = W * d := by
  have hraw : ∃ W ∈ ov2Raw_504, 504 * w = W * d := by
    by_cases h1 : triTag952 0 d w = 3
    · by_cases h2 : triTag952 0 (2 * d) w = 3
      · have h3 : triTag952 d (2 * d) w ≠ 3 := fun h => hng ⟨h1, h2, h⟩
        rcases triTag952_ne3_imp_pos504 d (2 * d) w h3 with ⟨r, hr, heq⟩
        refine ⟨504 + r, ?_, ?_⟩
        · unfold ov2Raw_504
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
        · rw [show 2 * d - d = d by omega] at heq
          rw [Int.add_mul]; omega
      · rcases triTag952_ne3_imp_pos504 0 (2 * d) w h2 with ⟨r, hr, heq⟩
        refine ⟨2 * r, ?_, ?_⟩
        · unfold ov2Raw_504
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))
        · simp only [Int.sub_zero] at heq
          have : 2 * r * d = r * (2 * d) := by ac_rfl
          omega
    · rcases triTag952_ne3_imp_pos504 0 d w h1 with ⟨r, hr, heq⟩
      refine ⟨r, ?_, ?_⟩
      · unfold ov2Raw_504
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hr)))
      · simp only [Int.sub_zero] at heq; exact heq
  rcases hraw with ⟨W, hW, heq⟩
  have hW0 : W ≠ 0 := ne_of_scale_eq 504 d w 0 W 0 (by omega) hw0 heq (by omega)
  have hW1 : W ≠ 504 := ne_of_scale_eq 504 d w d W 504 (by omega) hw1 heq (by omega)
  have hW2 : W ≠ 1008 := ne_of_scale_eq 504 d w (2 * d) W 1008 (by omega) hw2 heq (by omega)
  exact ⟨W, mem_ov2Clean_of_raw W hW hW0 hW1 hW2, heq⟩

private theorem lift8_ov2_01 (d w : Int) (hd : 0 < d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d 0 d w b0 b1 b2 := by
  by_cases hgen : triTag952 0 d w = 3 ∧ triTag952 0 (2 * d) w = 3 ∧ triTag952 d (2 * d) w = 3
  · rcases hgen with ⟨t1, t2, t3⟩
    have hq := (quadW952_contains_ap d w hd hw0 hw1 hw2).1
    have hap := triTag952_0_d_2d d hd
    have hdw : triTag952 d w (2 * d) = 3 := by rw [triTag952_swap12, t3]
    have h0w : triTag952 0 w (2 * d) = 3 := by rw [triTag952_swap12, t2]
    have h0wd : triTag952 0 w d = 3 := by rw [triTag952_swap12, t1]
    have hdw0 : triTag952 d w 0 = 3 := by rw [triTag952_swap12, triTag952_swap01, t1]
    intro b0 b1 b2
    unfold lift8_952 liftMom baseMom extMom
    simp only [Int.zero_add, beq_self_eq_true, beq_false_of_ne (show (0 : Int) ≠ d by omega),
      beq_false_of_ne (show d ≠ 0 by omega), beq_false_of_ne (show (0 : Int) ≠ 2 * d by omega),
      beq_false_of_ne (show d ≠ 2 * d by omega), beq_false_of_ne hw0, beq_false_of_ne hw1,
      beq_false_of_ne hw2, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, t1, h0w, hdw, h0wd, hdw0, hap, hq, triW952, W_unit, W_single, W_pair]
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  · rcases ov2_non_generic_W d w hd hw0 hw1 hw2 hgen with ⟨W, hW, heq⟩
    exact lift8_of_scaled d 504 0 d w 0 504 W hd (by omega) (by omega) (Ne.symm hw0) (Ne.symm hw1)
      (by omega) (by omega) heq (List.all_eq_true.mp ov2_01_all_ok W hW)

private theorem lift8_ov2_02 (d w : Int) (hd : 0 < d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d 0 (2 * d) w b0 b1 b2 := by
  by_cases hgen : triTag952 0 d w = 3 ∧ triTag952 0 (2 * d) w = 3 ∧ triTag952 d (2 * d) w = 3
  · rcases hgen with ⟨t1, t2, t3⟩
    have hq := (quadW952_contains_ap d w hd hw0 hw1 hw2).2
    have hap : triTag952 0 (2 * d) d = 0 := by rw [triTag952_swap12, triTag952_0_d_2d d hd]
    have h0w : triTag952 0 w d = 3 := by rw [triTag952_swap12, t1]
    have h0w2 : triTag952 0 w (2 * d) = 3 := by rw [triTag952_swap12, t2]
    have h2w0 : triTag952 (2 * d) w 0 = 3 := by rw [triTag952_swap12, triTag952_swap01, t2]
    have h2w : triTag952 (2 * d) w d = 3 := by rw [triTag952_swap12, triTag952_swap01, t3]
    intro b0 b1 b2
    unfold lift8_952 liftMom baseMom extMom
    simp only [Int.zero_add, beq_self_eq_true, beq_false_of_ne (show (0 : Int) ≠ d by omega),
      beq_false_of_ne (show (2 * d : Int) ≠ 0 by omega), beq_false_of_ne (show (0 : Int) ≠ 2 * d by omega),
      beq_false_of_ne (show (2 * d : Int) ≠ d by omega), beq_false_of_ne hw0, beq_false_of_ne hw1,
      beq_false_of_ne hw2, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, t2, h0w, h0w2, h2w0, h2w, hap, hq, triW952, W_unit, W_single, W_pair]
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  · rcases ov2_non_generic_W d w hd hw0 hw1 hw2 hgen with ⟨W, hW, heq⟩
    exact lift8_of_scaled d 504 0 (2 * d) w 0 1008 W hd (by omega) (by omega) (Ne.symm hw0) (Ne.symm hw2)
      (by omega) (by omega) heq (List.all_eq_true.mp ov2_02_all_ok W hW)

private theorem lift8_ov2_12 (d w : Int) (hd : 0 < d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d d (2 * d) w b0 b1 b2 := by
  apply lift8_nonneg_reflect (by omega) (Ne.symm hw1) (Ne.symm hw2)
  have e1 : 2 * d - d = d := by omega
  have e2 : 2 * d - 2 * d = 0 := by omega
  rw [e1, e2]
  apply lift8_nonneg_swap01 (by omega) (by omega) (by omega)
  exact lift8_ov2_01 d (2 * d - w) hd (by omega) (by omega) (by omega)

theorem lift8_ov2_last (d x y w : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx : x = 0 ∨ x = d ∨ x = 2 * d) (hy : y = 0 ∨ y = d ∨ y = 2 * d)
    (hw0 : w ≠ 0) (hw1 : w ≠ d) (hw2 : w ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y w b0 b1 b2 := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  all_goals try exact False.elim (by omega)
  · rw [hx, hy]; exact lift8_ov2_01 d w hd hw0 hw1 hw2
  · rw [hx, hy]; exact lift8_ov2_02 d w hd hw0 hw1 hw2
  · rw [hx, hy]; exact lift8_nonneg_swap01 (by omega) (Ne.symm hw1) (Ne.symm hw0) (lift8_ov2_01 d w hd hw0 hw1 hw2)
  · rw [hx, hy]; exact lift8_ov2_12 d w hd hw0 hw1 hw2
  · rw [hx, hy]; exact lift8_nonneg_swap01 (by omega) (Ne.symm hw2) (Ne.symm hw0) (lift8_ov2_02 d w hd hw0 hw1 hw2)
  · rw [hx, hy]; exact lift8_nonneg_swap01 (by omega) (Ne.symm hw2) (Ne.symm hw1) (lift8_ov2_12 d w hd hw0 hw1 hw2)

/-! ## Section 4. Overlap 1 Exact 8-Mask Formulas and Pure-Tag Theorems -/

private theorem lift8_ov1_z0_eq (d x y : Int) (hd : 0 < d)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d) (b0 b1 b2 : Bool) :
    let tx1 := triW952 (triTag952 x 0 d)
    let tx2 := triW952 (triTag952 x 0 (2 * d))
    let ty1 := triW952 (triTag952 y 0 d)
    let ty2 := triW952 (triTag952 y 0 (2 * d))
    let tU := triW952 (triTag952 x y 0)
    let txy1 := triW952 (triTag952 x y d)
    let txy2 := triW952 (triTag952 x y (2 * d))
    let q1 := quadW952 x y 0 d
    let q2 := quadW952 x y 0 (2 * d)
    lift8_952 0 d x y 0 b0 b1 b2 =
      match b0, b1, b2 with
      | false, false, false => 18056 - 2 * tU - tx1 - tx2 - ty1 - ty2 - txy1 - txy2 + q1 + q2
      | true,  false, false => 2392 + 2 * tU + tx1 + tx2 + txy1 + txy2 - q1 - q2
      | false, true,  false => 2392 + 2 * tU + ty1 + ty2 + txy1 + txy2 - q1 - q2
      | true,  true,  false => 11896 - 2 * tU - txy1 - txy2 + q1 + q2
      | false, false, true  => -4752 + tU + tx1 + tx2 + ty1 + ty2 - q1 - q2
      | true,  false, true  => 5948 - tU - tx1 - tx2 + q1 + q2
      | false, true,  true  => 5948 - tU - ty1 - ty2 + q1 + q2
      | true,  true,  true  => tU - q1 - q2 := by
  dsimp only
  unfold lift8_952 liftMom baseMom extMom
  simp only [Int.zero_add, beq_self_eq_true, beq_false_of_ne hx0, beq_false_of_ne hx1,
    beq_false_of_ne hx2, beq_false_of_ne hy0, beq_false_of_ne hy1, beq_false_of_ne hy2,
    beq_false_of_ne (show (0 : Int) ≠ d by omega), beq_false_of_ne (show (0 : Int) ≠ 2 * d by omega),
    Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    W_unit, W_single, W_pair]
  cases b0 <;> cases b1 <;> cases b2 <;> (dsimp only; omega)

private theorem lift8_ov1_zd_eq (d x y : Int) (hd : 0 < d)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d) (b0 b1 b2 : Bool) :
    let tx1 := triW952 (triTag952 x d 0)
    let tx2 := triW952 (triTag952 x d (2 * d))
    let ty1 := triW952 (triTag952 y d 0)
    let ty2 := triW952 (triTag952 y d (2 * d))
    let tU := triW952 (triTag952 x y d)
    let txy1 := triW952 (triTag952 x y 0)
    let txy2 := triW952 (triTag952 x y (2 * d))
    let q1 := quadW952 x y d 0
    let q2 := quadW952 x y d (2 * d)
    lift8_952 0 d x y d b0 b1 b2 =
      match b0, b1, b2 with
      | false, false, false => 18056 - 2 * tU - tx1 - tx2 - ty1 - ty2 - txy1 - txy2 + q1 + q2
      | true,  false, false => 2392 + 2 * tU + tx1 + tx2 + txy1 + txy2 - q1 - q2
      | false, true,  false => 2392 + 2 * tU + ty1 + ty2 + txy1 + txy2 - q1 - q2
      | true,  true,  false => 11896 - 2 * tU - txy1 - txy2 + q1 + q2
      | false, false, true  => -4752 + tU + tx1 + tx2 + ty1 + ty2 - q1 - q2
      | true,  false, true  => 5948 - tU - tx1 - tx2 + q1 + q2
      | false, true,  true  => 5948 - tU - ty1 - ty2 + q1 + q2
      | true,  true,  true  => tU - q1 - q2 := by
  dsimp only
  unfold lift8_952 liftMom baseMom extMom
  simp only [Int.zero_add, beq_self_eq_true, beq_false_of_ne hx0, beq_false_of_ne hx1,
    beq_false_of_ne hx2, beq_false_of_ne hy0, beq_false_of_ne hy1, beq_false_of_ne hy2,
    beq_false_of_ne (show d ≠ 0 by omega), beq_false_of_ne (show d ≠ 2 * d by omega),
    Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    W_unit, W_single, W_pair]
  cases b0 <;> cases b1 <;> cases b2 <;> (dsimp only; omega)

private theorem ov1_case1a_arith (fx1 fx2 fy1 fy2 fU fxy1 fxy2 : Nat) (q1 q2 : Int)
    (hx1 : fx1 = 3) (hx2 : fx2 = 3)
    (hy1 : coarseTag fy1 = 3) (hy2 : coarseTag fy2 = 3)
    (vy1 : fy1 = 0 ∨ fy1 = 3 ∨ fy1 = 4 ∨ fy1 = 5 ∨ fy1 = 6 ∨ fy1 = 7 ∨ fy1 = 8 ∨ fy1 = 9)
    (vy2 : fy2 = 0 ∨ fy2 = 3 ∨ fy2 = 4 ∨ fy2 = 5 ∨ fy2 = 6 ∨ fy2 = 7 ∨ fy2 = 8 ∨ fy2 = 9)
    (vU  : fU  = 0 ∨ fU  = 3 ∨ fU  = 4 ∨ fU  = 5 ∨ fU  = 6 ∨ fU  = 7 ∨ fU  = 8 ∨ fU  = 9)
    (v1  : fxy1 = 0 ∨ fxy1 = 3 ∨ fxy1 = 4 ∨ fxy1 = 5 ∨ fxy1 = 6 ∨ fxy1 = 7 ∨ fxy1 = 8 ∨ fxy1 = 9)
    (v2  : fxy2 = 0 ∨ fxy2 = 3 ∨ fxy2 = 4 ∨ fxy2 = 5 ∨ fxy2 = 6 ∨ fxy2 = 7 ∨ fxy2 = 8 ∨ fxy2 = 9)
    (hq1l : quadMinLB fU fx1 fy1 fxy1 ≤ q1) (hq1h : q1 ≤ quadMaxUB fU fx1 fy1 fxy1)
    (hq2l : quadMinLB fU fx2 fy2 fxy2 ≤ q2) (hq2h : q2 ≤ quadMaxUB fU fx2 fy2 fxy2) :
    let tx1 := triW952 fx1; let tx2 := triW952 fx2
    let ty1 := triW952 fy1; let ty2 := triW952 fy2
    let tU := triW952 fU; let txy1 := triW952 fxy1; let txy2 := triW952 fxy2
    0 ≤ 18056 - 2 * tU - tx1 - tx2 - ty1 - ty2 - txy1 - txy2 + q1 + q2 ∧
    0 ≤ 2392 + 2 * tU + tx1 + tx2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 2392 + 2 * tU + ty1 + ty2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 11896 - 2 * tU - txy1 - txy2 + q1 + q2 ∧
    0 ≤ -4752 + tU + tx1 + tx2 + ty1 + ty2 - q1 - q2 ∧
    0 ≤ 5948 - tU - tx1 - tx2 + q1 + q2 ∧
    0 ≤ 5948 - tU - ty1 - ty2 + q1 + q2 ∧
    0 ≤ tU - q1 - q2 := by
  subst hx1; subst hx2
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ov1Case1aCheck_all
    (coarseTag fU) (coarseTag_mem fU)) (coarseTag fxy1) (coarseTag_mem fxy1)) (coarseTag fxy2) (coarseTag_mem fxy2)
  unfold ov1Case1aCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [quadMinLB_coarse fU 3 fy1 fxy1, hy1] at hq1l
  rw [quadMaxUB_coarse fU 3 fy1 fxy1, hy1] at hq1h
  rw [quadMinLB_coarse fU 3 fy2 fxy2, hy2] at hq2l
  rw [quadMaxUB_coarse fU 3 fy2 fxy2, hy2] at hq2h
  have hc3 : coarseTag 3 = 3 := rfl
  rw [hc3] at hq1l hq1h hq2l hq2h
  have by1 := triW952_coarse_bounds fy1 vy1; rw [hy1] at by1
  have by2 := triW952_coarse_bounds fy2 vy2; rw [hy2] at by2
  have bU := triW952_coarse_bounds fU vU
  have b1 := triW952_coarse_bounds fxy1 v1
  have b2 := triW952_coarse_bounds fxy2 v2
  have ht3 : triW952 3 = 1236 := rfl
  have hcl3 : coarseLo 3 = 1140 := rfl
  have hch3 : coarseHi 3 = 1236 := rfl
  rw [hcl3, hch3] at by1 by2
  dsimp only; rw [ht3]
  omega

private theorem ov1_case1b_arith (fx1 fx2 fy1 fy2 fU fxy1 fxy2 : Nat) (q1 q2 : Int)
    (hgood : !((fx1 == 0 && fx2 != 4 && fx2 != 6) || (fx2 == 0 && fx1 != 4 && fx1 != 6)) = true)
    (hy1 : coarseTag fy1 = 3) (hy2 : coarseTag fy2 = 3)
    (hU  : coarseTag fU  = 3) (h1  : coarseTag fxy1 = 3) (h2 : coarseTag fxy2 = 3)
    (vx1 : fx1 = 0 ∨ fx1 = 3 ∨ fx1 = 4 ∨ fx1 = 5 ∨ fx1 = 6 ∨ fx1 = 7 ∨ fx1 = 8 ∨ fx1 = 9)
    (vx2 : fx2 = 0 ∨ fx2 = 3 ∨ fx2 = 4 ∨ fx2 = 5 ∨ fx2 = 6 ∨ fx2 = 7 ∨ fx2 = 8 ∨ fx2 = 9)
    (vy1 : fy1 = 0 ∨ fy1 = 3 ∨ fy1 = 4 ∨ fy1 = 5 ∨ fy1 = 6 ∨ fy1 = 7 ∨ fy1 = 8 ∨ fy1 = 9)
    (vy2 : fy2 = 0 ∨ fy2 = 3 ∨ fy2 = 4 ∨ fy2 = 5 ∨ fy2 = 6 ∨ fy2 = 7 ∨ fy2 = 8 ∨ fy2 = 9)
    (vU  : fU  = 0 ∨ fU  = 3 ∨ fU  = 4 ∨ fU  = 5 ∨ fU  = 6 ∨ fU  = 7 ∨ fU  = 8 ∨ fU  = 9)
    (v1  : fxy1 = 0 ∨ fxy1 = 3 ∨ fxy1 = 4 ∨ fxy1 = 5 ∨ fxy1 = 6 ∨ fxy1 = 7 ∨ fxy1 = 8 ∨ fxy1 = 9)
    (v2  : fxy2 = 0 ∨ fxy2 = 3 ∨ fxy2 = 4 ∨ fxy2 = 5 ∨ fxy2 = 6 ∨ fxy2 = 7 ∨ fxy2 = 8 ∨ fxy2 = 9)
    (hq1l : quadMinLB fU fx1 fy1 fxy1 ≤ q1) (hq1h : q1 ≤ quadMaxUB fU fx1 fy1 fxy1)
    (hq2l : quadMinLB fU fx2 fy2 fxy2 ≤ q2) (hq2h : q2 ≤ quadMaxUB fU fx2 fy2 fxy2) :
    let tx1 := triW952 fx1; let tx2 := triW952 fx2
    let ty1 := triW952 fy1; let ty2 := triW952 fy2
    let tU := triW952 fU; let txy1 := triW952 fxy1; let txy2 := triW952 fxy2
    0 ≤ 18056 - 2 * tU - tx1 - tx2 - ty1 - ty2 - txy1 - txy2 + q1 + q2 ∧
    0 ≤ 2392 + 2 * tU + tx1 + tx2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 2392 + 2 * tU + ty1 + ty2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 11896 - 2 * tU - txy1 - txy2 + q1 + q2 ∧
    0 ≤ -4752 + tU + tx1 + tx2 + ty1 + ty2 - q1 - q2 ∧
    0 ≤ 5948 - tU - tx1 - tx2 + q1 + q2 ∧
    0 ≤ 5948 - tU - ty1 - ty2 + q1 + q2 ∧
    0 ≤ tU - q1 - q2 := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp ov1Case1bCheck_all
    (coarseTag fx1) (coarseTag_mem fx1)) (coarseTag fx2) (coarseTag_mem fx2)
  have hc_good : ((coarseTag fx1 == 0 && coarseTag fx2 != 4 && coarseTag fx2 != 6) ||
                  (coarseTag fx2 == 0 && coarseTag fx1 != 4 && coarseTag fx1 != 6)) = false := by
    rcases vx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases vx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (simp at hgood)
  unfold ov1Case1bCheck at hchk
  rw [hc_good] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [quadMinLB_coarse fU fx1 fy1 fxy1, hU, hy1, h1] at hq1l
  rw [quadMaxUB_coarse fU fx1 fy1 fxy1, hU, hy1, h1] at hq1h
  rw [quadMinLB_coarse fU fx2 fy2 fxy2, hU, hy2, h2] at hq2l
  rw [quadMaxUB_coarse fU fx2 fy2 fxy2, hU, hy2, h2] at hq2h
  have bx1 := triW952_coarse_bounds fx1 vx1
  have bx2 := triW952_coarse_bounds fx2 vx2
  have by1 := triW952_coarse_bounds fy1 vy1; rw [hy1] at by1
  have by2 := triW952_coarse_bounds fy2 vy2; rw [hy2] at by2
  have bU  := triW952_coarse_bounds fU  vU;  rw [hU]  at bU
  have b1  := triW952_coarse_bounds fxy1 v1; rw [h1]  at b1
  have b2  := triW952_coarse_bounds fxy2 v2; rw [h2]  at b2
  have hcl3 : coarseLo 3 = 1140 := rfl
  have hch3 : coarseHi 3 = 1236 := rfl
  rw [hcl3, hch3] at by1 by2 bU b1 b2
  dsimp only
  omega

private theorem ov1_case1b_exc_arith (fx1 fx2 fy1 fy2 fU fxy1 fxy2 : Nat) (q1 q2 : Int)
    (hexc : (fx1 = 0 ∧ fx2 = 5) ∨ (fx1 = 5 ∧ fx2 = 0))
    (hy1 : fy1 = 3) (hy2 : fy2 = 3) (hU : fU = 3)
    (h1 : coarseTag fxy1 = 3) (h2 : coarseTag fxy2 = 3)
    (v1 : fxy1 = 0 ∨ fxy1 = 3 ∨ fxy1 = 4 ∨ fxy1 = 5 ∨ fxy1 = 6 ∨ fxy1 = 7 ∨ fxy1 = 8 ∨ fxy1 = 9)
    (v2 : fxy2 = 0 ∨ fxy2 = 3 ∨ fxy2 = 4 ∨ fxy2 = 5 ∨ fxy2 = 6 ∨ fxy2 = 7 ∨ fxy2 = 8 ∨ fxy2 = 9)
    (hq1l : quadMinLB fU fx1 fy1 fxy1 ≤ q1) (hq1h : q1 ≤ quadMaxUB fU fx1 fy1 fxy1)
    (hq2l : quadMinLB fU fx2 fy2 fxy2 ≤ q2) (hq2h : q2 ≤ quadMaxUB fU fx2 fy2 fxy2) :
    let tx1 := triW952 fx1; let tx2 := triW952 fx2
    let ty1 := triW952 fy1; let ty2 := triW952 fy2
    let tU := triW952 fU; let txy1 := triW952 fxy1; let txy2 := triW952 fxy2
    0 ≤ 18056 - 2 * tU - tx1 - tx2 - ty1 - ty2 - txy1 - txy2 + q1 + q2 ∧
    0 ≤ 2392 + 2 * tU + tx1 + tx2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 2392 + 2 * tU + ty1 + ty2 + txy1 + txy2 - q1 - q2 ∧
    0 ≤ 11896 - 2 * tU - txy1 - txy2 + q1 + q2 ∧
    0 ≤ -4752 + tU + tx1 + tx2 + ty1 + ty2 - q1 - q2 ∧
    0 ≤ 5948 - tU - tx1 - tx2 + q1 + q2 ∧
    0 ≤ 5948 - tU - ty1 - ty2 + q1 + q2 ∧
    0 ≤ tU - q1 - q2 := by
  subst hy1; subst hy2; subst hU
  have b1 := triW952_coarse_bounds fxy1 v1; rw [h1] at b1
  have b2 := triW952_coarse_bounds fxy2 v2; rw [h2] at b2
  have hcl3 : coarseLo 3 = 1140 := rfl
  have hch3 : coarseHi 3 = 1236 := rfl
  rw [hcl3, hch3] at b1 b2
  rw [quadMinLB_coarse 3 fx1 3 fxy1, h1] at hq1l
  rw [quadMaxUB_coarse 3 fx1 3 fxy1, h1] at hq1h
  rw [quadMinLB_coarse 3 fx2 3 fxy2, h2] at hq2l
  rw [quadMaxUB_coarse 3 fx2 3 fxy2, h2] at hq2h
  rcases hexc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (have e1 : quadMinLB (coarseTag 3) (coarseTag 0) (coarseTag 3) 3 = 0 := by decide
     have e2 : quadMaxUB (coarseTag 3) (coarseTag 0) (coarseTag 3) 3 = 0 := by decide
     have e3 : quadMinLB (coarseTag 3) (coarseTag 5) (coarseTag 3) 3 = 88 := by decide
     have e4 : quadMaxUB (coarseTag 3) (coarseTag 5) (coarseTag 3) 3 = 88 := by decide
     simp only [e1, e2, e3, e4] at hq1l hq1h hq2l hq2h
     have ht0 : triW952 0 = 0 := rfl
     have ht3 : triW952 3 = 1236 := rfl
     have ht5 : triW952 5 = 1408 := rfl
     dsimp only; rw [ht0, ht3, ht5]; omega)

/-! ## Section 5. Overlap 1 Main Proof (`z = 0` and `z = d`) -/

private theorem coarseTag_eq3_iff (f : Nat) :
    coarseTag f = 3 ↔ ¬ (f = 0 ∨ f = 4 ∨ f = 5 ∨ f = 6) := by
  unfold coarseTag
  by_cases c0 : f = 0; · simp [c0]
  by_cases c4 : f = 4; · simp [c4]
  by_cases c5 : f = 5; · simp [c5]
  by_cases c6 : f = 6; · simp [c6]
  simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6, c0, c4, c5, c6]

private theorem tag_eq3_of_coarse3_not_light (f : Nat)
    (hv : f = 0 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9)
    (hc : coarseTag f = 3) (hl : ¬ (f = 7 ∨ f = 8 ∨ f = 9)) : f = 3 := by
  have hnc := (coarseTag_eq3_iff f).mp hc
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hnc (Or.inl rfl))
  · rfl
  · exact False.elim (hnc (Or.inr (Or.inl rfl)))
  · exact False.elim (hnc (Or.inr (Or.inr (Or.inl rfl))))
  · exact False.elim (hnc (Or.inr (Or.inr (Or.inr rfl))))
  · exact False.elim (hl (Or.inl rfl))
  · exact False.elim (hl (Or.inr (Or.inl rfl)))
  · exact False.elim (hl (Or.inr (Or.inr rfl)))

private theorem lift8_ov1_z0_heavy_x (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hxh : (triTag952 x 0 d = 0 ∨ triTag952 x 0 d = 4 ∨ triTag952 x 0 d = 5 ∨ triTag952 x 0 d = 6) ∨
           (triTag952 x 0 (2 * d) = 0 ∨ triTag952 x 0 (2 * d) = 4 ∨ triTag952 x 0 (2 * d) = 5 ∨ triTag952 x 0 (2 * d) = 6)) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y 0 b0 b1 b2 := by
  -- Extract X ∈ ov1Heavy0Clean_168 with 168 * x = X * d
  have hXex : ∃ X ∈ ov1Heavy0Clean_168, 168 * x = X * d := by
    have hraw : ∃ X ∈ ov1Heavy0Raw_168, 168 * x = X * d := by
      rcases hxh with h1 | h2
      · rw [triTag952_swap01, triTag952_swap12] at h1
        rcases triTag952_in1237AP_imp_pos168 0 d x h1 with ⟨r, hr, heq⟩
        simp only [Int.sub_zero] at heq
        exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
      · rw [triTag952_swap01, triTag952_swap12] at h2
        rcases triTag952_in1237AP_imp_pos168 0 (2 * d) x h2 with ⟨r, hr, heq⟩
        simp only [Int.sub_zero] at heq
        refine ⟨2 * r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
        rw [heq]; ac_rfl
    rcases hraw with ⟨X, hX, heq⟩
    have hX0 : X ≠ 0 := ne_of_scale_eq 168 d x 0 X 0 (by omega) hx0 heq (by omega)
    have hX1 : X ≠ 168 := ne_of_scale_eq 168 d x d X 168 (by omega) hx1 heq (by omega)
    have hX2 : X ≠ 336 := ne_of_scale_eq 168 d x (2 * d) X 336 (by omega) hx2 heq (by omega)
    exact ⟨X, mem_ov1Heavy0Clean X hX hX0 hX1 hX2, heq⟩
  rcases hXex with ⟨X, hX, hXeq⟩
  -- Check whether y hits {0,4,5,6} on any of the 5 pairs!
  by_cases hyh :
      (triTag952 y 0 d = 0 ∨ triTag952 y 0 d = 4 ∨ triTag952 y 0 d = 5 ∨ triTag952 y 0 d = 6) ∨
      (triTag952 y 0 (2 * d) = 0 ∨ triTag952 y 0 (2 * d) = 4 ∨ triTag952 y 0 (2 * d) = 5 ∨ triTag952 y 0 (2 * d) = 6) ∨
      (triTag952 x y 0 = 0 ∨ triTag952 x y 0 = 4 ∨ triTag952 x y 0 = 5 ∨ triTag952 x y 0 = 6) ∨
      (triTag952 x y d = 0 ∨ triTag952 x y d = 4 ∨ triTag952 x y d = 5 ∨ triTag952 x y d = 6) ∨
      (triTag952 x y (2 * d) = 0 ∨ triTag952 x y (2 * d) = 4 ∨ triTag952 x y (2 * d) = 5 ∨ triTag952 x y (2 * d) = 6)
  · have hYraw : ∃ Y ∈ ov1Heavy0YRaw X, 28224 * y = Y * d := by
      rcases hyh with h1 | h2 | h3 | h4 | h5
      · rw [triTag952_swap01, triTag952_swap12] at h1
        rcases triTag952_in1237AP_imp_pos168 0 d y h1 with ⟨r, hr, heq⟩
        simp only [Int.sub_zero] at heq
        refine ⟨168 * r, ?_, ?_⟩
        · unfold ov1Heavy0YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))
        · rw [show (28224 : Int) * y = 168 * (168 * y) by omega, heq]; ac_rfl
      · rw [triTag952_swap01, triTag952_swap12] at h2
        rcases triTag952_in1237AP_imp_pos168 0 (2 * d) y h2 with ⟨r, hr, heq⟩
        simp only [Int.sub_zero] at heq
        refine ⟨336 * r, ?_, ?_⟩
        · unfold ov1Heavy0YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))
        · rw [show (28224 : Int) * y = 168 * (168 * y) by omega, heq]
          have : 168 * (r * (2 * d)) = 336 * r * d := by ac_rfl
          exact this
      · rw [triTag952_swap12, triTag952_swap01] at h3
        rcases triTag952_in1237AP_imp_pos168 0 x y h3 with ⟨r, hr, heq⟩
        refine ⟨r * X, ?_, ?_⟩
        · unfold ov1Heavy0YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
        · have e1 : 28224 * y = 168 * (168 * (y - 0)) := by omega
          rw [e1, heq, Int.sub_zero, show 168 * (r * x) = r * (168 * x) by ac_rfl, hXeq]; ac_rfl
      · rw [triTag952_swap12] at h4
        rcases triTag952_in1237AP_imp_pos168 x d y h4 with ⟨r, hr, heq⟩
        refine ⟨(168 - r) * X + 168 * r, ?_, ?_⟩
        · unfold ov1Heavy0YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))
        · have e1 : 28224 * y = 168 * (168 * (y - x)) + 168 * (168 * x) := by omega
          rw [e1, heq, hXeq, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : 168 * (r * d) = 168 * r * d := by ac_rfl
          have s2 : 168 * (r * x) = r * (168 * x) := by ac_rfl
          rw [s2, hXeq, s1]; have s3 : r * (X * d) = r * X * d := by ac_rfl
          have s4 : 168 * (X * d) = 168 * X * d := by ac_rfl
          rw [s3, s4]; omega
      · rw [triTag952_swap12] at h5
        rcases triTag952_in1237AP_imp_pos168 x (2 * d) y h5 with ⟨r, hr, heq⟩
        refine ⟨(168 - r) * X + 336 * r, ?_, ?_⟩
        · unfold ov1Heavy0YRaw
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
        · have e1 : 28224 * y = 168 * (168 * (y - x)) + 168 * (168 * x) := by omega
          rw [e1, heq, hXeq, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : 168 * (r * (2 * d)) = 336 * r * d := by ac_rfl
          have s2 : 168 * (r * x) = r * (168 * x) := by ac_rfl
          rw [s2, hXeq, s1]; have s3 : r * (X * d) = r * X * d := by ac_rfl
          have s4 : 168 * (X * d) = 168 * X * d := by ac_rfl
          rw [s3, s4]; omega
    rcases hYraw with ⟨Y, hY, hYeq⟩
    have hX28 : 28224 * x = (168 * X) * d := by
      rw [show (28224 : Int) * x = 168 * (168 * x) by omega, hXeq]; ac_rfl
    have hY0 : Y ≠ 0 := ne_of_scale_eq 28224 d y 0 Y 0 (by omega) hy0 hYeq (by omega)
    have hY1 : Y ≠ 28224 := ne_of_scale_eq 28224 d y d Y 28224 (by omega) hy1 hYeq (by omega)
    have hY2 : Y ≠ 56448 := ne_of_scale_eq 28224 d y (2 * d) Y 56448 (by omega) hy2 hYeq (by omega)
    have hYX : Y ≠ 168 * X := ne_of_scale_eq 28224 d y x Y (168 * X) (by omega) (Ne.symm hxy) hYeq hX28
    have hYc := mem_ov1Heavy0YClean X Y hY hY0 hY1 hY2 hYX
    exact lift8_of_scaled d 28224 x y 0 (168 * X) Y 0 hd (by omega) hxy hx0 hy0
      hX28 hYeq (by omega) (ov1_heavy0_all_ok X hX Y hYc)
  · -- y avoids {0, 4, 5, 6} on ALL 5 pairs!
    have cy1 : coarseTag (triTag952 y 0 d) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inl h))
    have cy2 : coarseTag (triTag952 y 0 (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inl h)))
    have cU  : coarseTag (triTag952 x y 0) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inl h))))
    have c1  : coarseTag (triTag952 x y d) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have c2  : coarseTag (triTag952 x y (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hq1 := quadW952_bounds x y 0 d ⟨hxy, hx0, hx1, hy0, hy1, by omega⟩
    have hq2 := quadW952_bounds x y 0 (2 * d) ⟨hxy, hx0, hx2, hy0, hy2, by omega⟩
    have htag_x1 : triTag952 x 0 d = triTag952 X 0 168 := by
      have h1 := triTag952_scale x 0 d 168 (by omega)
      rw [Int.mul_zero, hXeq] at h1
      have h2 := triTag952_scale X 0 168 d hd
      rw [Int.mul_zero, Int.mul_comm d X, Int.mul_comm d 168] at h2
      rw [← h1, h2]
    have htag_x2 : triTag952 x 0 (2 * d) = triTag952 X 0 336 := by
      have h1 := triTag952_scale x 0 (2 * d) 168 (by omega)
      rw [Int.mul_zero, hXeq, show 168 * (2 * d) = 336 * d by omega] at h1
      have h2 := triTag952_scale X 0 336 d hd
      rw [Int.mul_zero, Int.mul_comm d X, Int.mul_comm d 336] at h2
      rw [← h1, h2]
    by_cases hXexc : X = 84 ∨ X = 672
    · -- Check if y hits {7, 8, 9} on (0, d), (0, 2d), or (0, x)!
      by_cases hyl :
          (triTag952 y 0 d = 7 ∨ triTag952 y 0 d = 8 ∨ triTag952 y 0 d = 9) ∨
          (triTag952 y 0 (2 * d) = 7 ∨ triTag952 y 0 (2 * d) = 8 ∨ triTag952 y 0 (2 * d) = 9) ∨
          (triTag952 x y 0 = 7 ∨ triTag952 x y 0 = 8 ∨ triTag952 x y 0 = 9)
      · rcases hXexc with rfl | rfl
        · -- X = 84 -> 2*x = d -> 1008*x = 504*d
          have hx2d : 2 * x = d := by clear hX; omega
          have hYraw : ∃ Y ∈ ov1ExcYRaw 504, 1008 * y = Y * d := by
            rcases hyl with l1 | l2 | l3
            · rw [triTag952_swap01, triTag952_swap12] at l1
              rcases triTag952_inLight_imp_pos504 0 d y l1 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨2 * r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)))), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq]; ac_rfl
            · rw [triTag952_swap01, triTag952_swap12] at l2
              rcases triTag952_inLight_imp_pos504 0 (2 * d) y l2 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨4 * r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)))), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq]
              have h4 : 2 * (r * (2 * d)) = 4 * r * d := by ac_rfl
              exact h4
            · rw [triTag952_swap12, triTag952_swap01] at l3
              rcases triTag952_inLight_imp_pos504 0 x y l3 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq, ← hx2d]; ac_rfl
          rcases hYraw with ⟨Y, hY, hYeq⟩
          have hYc := mem_ov1ExcYClean 504 Y hY
            (ne_of_scale_eq 1008 d y 0 Y 0 (by omega) hy0 hYeq (by omega))
            (ne_of_scale_eq 1008 d y d Y 1008 (by omega) hy1 hYeq (by omega))
            (ne_of_scale_eq 1008 d y (2 * d) Y 2016 (by omega) hy2 hYeq (by omega))
            (ne_of_scale_eq 1008 d y x Y 504 (by omega) (Ne.symm hxy) hYeq (by omega))
          exact lift8_of_scaled d 1008 x y 0 504 Y 0 hd (by omega) hxy hx0 hy0
            (by omega) hYeq (by omega) (List.all_eq_true.mp ov1_exc_half_ok Y hYc)
        · -- X = 672 -> x = 4*d -> 1008*x = 4032*d
          have hx4d : x = 4 * d := by clear hX; omega
          have hYraw : ∃ Y ∈ ov1ExcYRaw 4032, 1008 * y = Y * d := by
            rcases hyl with l1 | l2 | l3
            · rw [triTag952_swap01, triTag952_swap12] at l1
              rcases triTag952_inLight_imp_pos504 0 d y l1 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨2 * r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)))), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq]; ac_rfl
            · rw [triTag952_swap01, triTag952_swap12] at l2
              rcases triTag952_inLight_imp_pos504 0 (2 * d) y l2 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨4 * r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)))), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq]
              have h4 : 2 * (r * (2 * d)) = 4 * r * d := by ac_rfl
              exact h4
            · rw [triTag952_swap12, triTag952_swap01] at l3
              rcases triTag952_inLight_imp_pos504 0 x y l3 with ⟨r, hr, heq⟩
              simp only [Int.sub_zero] at heq
              refine ⟨8 * r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
              rw [show (1008 : Int) * y = 2 * (504 * y) by omega, heq, hx4d]
              have h8 : 2 * (r * (4 * d)) = 8 * r * d := by ac_rfl
              exact h8
          rcases hYraw with ⟨Y, hY, hYeq⟩
          have hYc := mem_ov1ExcYClean 4032 Y hY
            (ne_of_scale_eq 1008 d y 0 Y 0 (by omega) hy0 hYeq (by omega))
            (ne_of_scale_eq 1008 d y d Y 1008 (by omega) hy1 hYeq (by omega))
            (ne_of_scale_eq 1008 d y (2 * d) Y 2016 (by omega) hy2 hYeq (by omega))
            (ne_of_scale_eq 1008 d y x Y 4032 (by omega) (Ne.symm hxy) hYeq (by omega))
          exact lift8_of_scaled d 1008 x y 0 4032 Y 0 hd (by omega) hxy hx0 hy0
            (by omega) hYeq (by omega) (List.all_eq_true.mp ov1_exc_four_ok Y hYc)
      · -- y also avoids {7, 8, 9} on (0, d), (0, 2d), (0, x) -> fy1 = fy2 = fU = 3!
        have ey1 : triTag952 y 0 d = 3 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy1 (fun h => hyl (Or.inl h))
        have ey2 : triTag952 y 0 (2 * d) = 3 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy2 (fun h => hyl (Or.inr (Or.inl h)))
        have eU  : triTag952 x y 0 = 3 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cU (fun h => hyl (Or.inr (Or.inr h)))
        have hexc_tags : (triTag952 x 0 d = 0 ∧ triTag952 x 0 (2 * d) = 5) ∨
                         (triTag952 x 0 d = 5 ∧ triTag952 x 0 (2 * d) = 0) := by
          rw [htag_x1, htag_x2]
          rcases hXexc with rfl | rfl
          · exact Or.inl ⟨by decide, by decide⟩
          · exact Or.inr ⟨by decide, by decide⟩
        have hlb1 : quadMinLB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) ≤ quadW952 x y 0 d := by
          have := hq1.1
          have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
                     (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
            cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
            cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
          rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
        have hub1 : quadW952 x y 0 d ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) := by
          have := hq1.2.1
          have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
                     (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
            cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
            cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
          rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
        have hlb2 : quadMinLB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) ≤ quadW952 x y 0 (2 * d) := by
          have := hq2.1
          have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
                     (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
            cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
            cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
          rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
        have hub2 : quadW952 x y 0 (2 * d) ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) := by
          have := hq2.2.1
          have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
                     (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
            cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
            cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
          rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
        have hres := ov1_case1b_exc_arith _ _ _ _ _ _ _ _ _ hexc_tags ey1 ey2 eU c1 c2
          (triTag952_valid ..) (triTag952_valid ..) hlb1 hub1 hlb2 hub2
        intro b0 b1 b2
        rw [lift8_ov1_z0_eq d x y hd hx0 hx1 hx2 hy0 hy1 hy2 b0 b1 b2]
        cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hres ⊢ <;> omega
    · -- Non-exceptional X: ov1Heavy0_nonExc_good gives hgood!
      have hgood : !((triTag952 x 0 d == 0 && triTag952 x 0 (2 * d) != 4 && triTag952 x 0 (2 * d) != 6) ||
                     (triTag952 x 0 (2 * d) == 0 && triTag952 x 0 d != 4 && triTag952 x 0 d != 6)) = true := by
        rw [htag_x1, htag_x2]
        have hg := List.all_eq_true.mp ov1Heavy0_nonExc_good X hX
        have hne1 : (X == 84) = false := beq_false_of_ne (fun h => hXexc (Or.inl h))
        have hne2 : (X == 672) = false := beq_false_of_ne (fun h => hXexc (Or.inr h))
        simp only [hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hg
        exact hg
      have hlb1 : quadMinLB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) ≤ quadW952 x y 0 d := by
        have := hq1.1
        have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
                   (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
          cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
          cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
        rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
      have hub1 : quadW952 x y 0 d ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) := by
        have := hq1.2.1
        have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
                   (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
          cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
          cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
        rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
      have hlb2 : quadMinLB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) ≤ quadW952 x y 0 (2 * d) := by
        have := hq2.1
        have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
                   (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
          cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
          cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
        rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
      have hub2 : quadW952 x y 0 (2 * d) ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) := by
        have := hq2.2.1
        have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
                   (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
          cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
          cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
        rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
      have hres := ov1_case1b_arith _ _ _ _ _ _ _ _ _ hgood cy1 cy2 cU c1 c2
        (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..)
        (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) hlb1 hub1 hlb2 hub2
      intro b0 b1 b2
      rw [lift8_ov1_z0_eq d x y hd hx0 hx1 hx2 hy0 hy1 hy2 b0 b1 b2]
      cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hres ⊢ <;> omega

private theorem lift8_ov1_z0_case1a (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (ex1 : triTag952 x 0 d = 3) (ex2 : triTag952 x 0 (2 * d) = 3)
    (cy1 : coarseTag (triTag952 y 0 d) = 3) (cy2 : coarseTag (triTag952 y 0 (2 * d)) = 3) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y 0 b0 b1 b2 := by
  have hq1 := quadW952_bounds x y 0 d ⟨hxy, hx0, hx1, hy0, hy1, by omega⟩
  have hq2 := quadW952_bounds x y 0 (2 * d) ⟨hxy, hx0, hx2, hy0, hy2, by omega⟩
  have hlb1 : quadMinLB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) ≤ quadW952 x y 0 d := by
    have := hq1.1
    have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
               (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
      cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
      cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
    rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
  have hub1 : quadW952 x y 0 d ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 d) (triTag952 y 0 d) (triTag952 x y d) := by
    have := hq1.2.1
    have hor : (triTag952 x y 0 == 0 || triTag952 x y d == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0) =
               (triTag952 x y 0 == 0 || triTag952 x 0 d == 0 || triTag952 y 0 d == 0 || triTag952 x y d == 0) := by
      cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y d == 0) <;>
      cases (triTag952 x 0 d == 0) <;> cases (triTag952 y 0 d == 0) <;> rfl
    rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
  have hlb2 : quadMinLB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) ≤ quadW952 x y 0 (2 * d) := by
    have := hq2.1
    have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
               (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
      cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
      cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
    rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
  have hub2 : quadW952 x y 0 (2 * d) ≤ quadMaxUB (triTag952 x y 0) (triTag952 x 0 (2 * d)) (triTag952 y 0 (2 * d)) (triTag952 x y (2 * d)) := by
    have := hq2.2.1
    have hor : (triTag952 x y 0 == 0 || triTag952 x y (2 * d) == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0) =
               (triTag952 x y 0 == 0 || triTag952 x 0 (2 * d) == 0 || triTag952 y 0 (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
      cases (triTag952 x y 0 == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
      cases (triTag952 x 0 (2 * d) == 0) <;> cases (triTag952 y 0 (2 * d) == 0) <;> rfl
    rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
  have hres := ov1_case1a_arith _ _ _ _ _ _ _ _ _ ex1 ex2 cy1 cy2
    (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..)
    hlb1 hub1 hlb2 hub2
  intro b0 b1 b2
  rw [lift8_ov1_z0_eq d x y hd hx0 hx1 hx2 hy0 hy1 hy2 b0 b1 b2]
  cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hres ⊢ <;> omega

private theorem lift8_ov1_z0 (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y 0 b0 b1 b2 := by
  by_cases hxh :
      (triTag952 x 0 d = 0 ∨ triTag952 x 0 d = 4 ∨ triTag952 x 0 d = 5 ∨ triTag952 x 0 d = 6) ∨
      (triTag952 x 0 (2 * d) = 0 ∨ triTag952 x 0 (2 * d) = 4 ∨ triTag952 x 0 (2 * d) = 5 ∨ triTag952 x 0 (2 * d) = 6)
  · exact lift8_ov1_z0_heavy_x d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 hxh
  by_cases hyh :
      (triTag952 y 0 d = 0 ∨ triTag952 y 0 d = 4 ∨ triTag952 y 0 d = 5 ∨ triTag952 y 0 d = 6) ∨
      (triTag952 y 0 (2 * d) = 0 ∨ triTag952 y 0 (2 * d) = 4 ∨ triTag952 y 0 (2 * d) = 5 ∨ triTag952 y 0 (2 * d) = 6)
  · exact lift8_nonneg_swap01 hxy hx0 hy0 (lift8_ov1_z0_heavy_x d y x hd (Ne.symm hxy) hy0 hy1 hy2 hx0 hx1 hx2 hyh)
  have cx1 : coarseTag (triTag952 x 0 d) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hxh (Or.inl h))
  have cx2 : coarseTag (triTag952 x 0 (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hxh (Or.inr h))
  have cy1 : coarseTag (triTag952 y 0 d) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inl h))
  have cy2 : coarseTag (triTag952 y 0 (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr h))
  by_cases hxl :
      (triTag952 x 0 d = 7 ∨ triTag952 x 0 d = 8 ∨ triTag952 x 0 d = 9) ∨
      (triTag952 x 0 (2 * d) = 7 ∨ triTag952 x 0 (2 * d) = 8 ∨ triTag952 x 0 (2 * d) = 9)
  · by_cases hyl :
        (triTag952 y 0 d = 7 ∨ triTag952 y 0 d = 8 ∨ triTag952 y 0 d = 9) ∨
        (triTag952 y 0 (2 * d) = 7 ∨ triTag952 y 0 (2 * d) = 8 ∨ triTag952 y 0 (2 * d) = 9)
    · -- Both x and y are in ov1Light0Clean_504!
      have mkLight : ∀ u : Int, u ≠ 0 → u ≠ d → u ≠ 2 * d →
          ((triTag952 u 0 d = 7 ∨ triTag952 u 0 d = 8 ∨ triTag952 u 0 d = 9) ∨
           (triTag952 u 0 (2 * d) = 7 ∨ triTag952 u 0 (2 * d) = 8 ∨ triTag952 u 0 (2 * d) = 9)) →
          ∃ U ∈ ov1Light0Clean_504, 504 * u = U * d := by
        intro u hu0 hu1 hu2 hul
        have hraw : ∃ U ∈ ov1Light0Raw_504, 504 * u = U * d := by
          rcases hul with l1 | l2
          · rw [triTag952_swap01, triTag952_swap12] at l1
            rcases triTag952_inLight_imp_pos504 0 d u l1 with ⟨r, hr, heq⟩
            simp only [Int.sub_zero] at heq
            exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
          · rw [triTag952_swap01, triTag952_swap12] at l2
            rcases triTag952_inLight_imp_pos504 0 (2 * d) u l2 with ⟨r, hr, heq⟩
            simp only [Int.sub_zero] at heq
            refine ⟨2 * r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
            rw [heq]; ac_rfl
        rcases hraw with ⟨U, hU, heq⟩
        exact ⟨U, mem_ov1Light0Clean U hU (ne_of_scale_eq 504 d u 0 U 0 (by omega) hu0 heq (by omega))
          (ne_of_scale_eq 504 d u d U 504 (by omega) hu1 heq (by omega))
          (ne_of_scale_eq 504 d u (2 * d) U 1008 (by omega) hu2 heq (by omega)), heq⟩
      rcases mkLight x hx0 hx1 hx2 hxl with ⟨X, hX, hXeq⟩
      rcases mkLight y hy0 hy1 hy2 hyl with ⟨Y, hY, hYeq⟩
      clear mkLight
      have hXYne : X ≠ Y := ne_of_scale_eq 504 d x y X Y (by omega) hxy hXeq hYeq
      by_cases hlt : X < Y
      · have hok := List.all_eq_true.mp (List.all_eq_true.mp ov1_light0_all_ok X hX) Y hY
        simp only [hlt, ↓reduceIte] at hok
        exact lift8_of_scaled d 504 x y 0 X Y 0 hd (by omega) hxy hx0 hy0 hXeq hYeq (by omega) hok
      · have hgt : Y < X := by clear hX hY; omega
        have hok := List.all_eq_true.mp (List.all_eq_true.mp ov1_light0_all_ok Y hY) X hX
        simp only [hgt, ↓reduceIte] at hok
        exact lift8_nonneg_swap01 hxy hx0 hy0
          (lift8_of_scaled d 504 y x 0 Y X 0 hd (by omega) (Ne.symm hxy) hy0 hx0 hYeq hXeq (by omega) hok)
    · have ey1 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy1 (fun h => hyl (Or.inl h))
      have ey2 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy2 (fun h => hyl (Or.inr h))
      exact lift8_nonneg_swap01 hxy hx0 hy0
        (lift8_ov1_z0_case1a d y x hd (Ne.symm hxy) hy0 hy1 hy2 hx0 hx1 hx2 ey1 ey2 cx1 cx2)
  · have ex1 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cx1 (fun h => hxl (Or.inl h))
    have ex2 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cx2 (fun h => hxl (Or.inr h))
    exact lift8_ov1_z0_case1a d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 ex1 ex2 cy1 cy2

private theorem lift8_ov1_zd_heavy_x_lt (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxlt : x < d)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hxh : (triTag952 x d 0 = 0 ∨ triTag952 x d 0 = 4 ∨ triTag952 x d 0 = 5 ∨ triTag952 x d 0 = 6) ∨
           (triTag952 x d (2 * d) = 0 ∨ triTag952 x d (2 * d) = 4 ∨ triTag952 x d (2 * d) = 5 ∨ triTag952 x d (2 * d) = 6)) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  have hXex : ∃ X ∈ ov1Heavy1Clean_168, 168 * x = X * d := by
    have hraw : ∃ X ∈ ov1Heavy1Raw_168, 168 * x = X * d := by
      rcases hxh with h1 | h2
      · rw [triTag952_swap01, triTag952_swap12] at h1
        rcases triTag952_in1237AP_imp_pos168 d 0 x h1 with ⟨r, hr, heq⟩
        refine ⟨168 - r, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
        rw [Int.zero_sub, Int.mul_neg] at heq; rw [Int.sub_mul]; omega
      · rw [triTag952_swap01, triTag952_swap12] at h2
        rcases triTag952_in1237AP_imp_pos168 d (2 * d) x h2 with ⟨r, hr, heq⟩
        refine ⟨168 + r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
        rw [show 2 * d - d = d by omega] at heq; rw [Int.add_mul]; omega
    rcases hraw with ⟨X, hX, heq⟩
    have hXlt : X < 168 := by
      clear hX
      by_cases h : X < 168; · exact h
      · have : 168 * d ≤ X * d := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    have hX0 : X ≠ 0 := ne_of_scale_eq 168 d x 0 X 0 (by omega) hx0 heq (by omega)
    exact ⟨X, mem_ov1Heavy1Clean X hX hXlt hX0, heq⟩
  rcases hXex with ⟨X, hX, hXeq⟩
  by_cases hyh :
      (triTag952 y d 0 = 0 ∨ triTag952 y d 0 = 4 ∨ triTag952 y d 0 = 5 ∨ triTag952 y d 0 = 6) ∨
      (triTag952 y d (2 * d) = 0 ∨ triTag952 y d (2 * d) = 4 ∨ triTag952 y d (2 * d) = 5 ∨ triTag952 y d (2 * d) = 6) ∨
      (triTag952 x y d = 0 ∨ triTag952 x y d = 4 ∨ triTag952 x y d = 5 ∨ triTag952 x y d = 6) ∨
      (triTag952 x y 0 = 0 ∨ triTag952 x y 0 = 4 ∨ triTag952 x y 0 = 5 ∨ triTag952 x y 0 = 6) ∨
      (triTag952 x y (2 * d) = 0 ∨ triTag952 x y (2 * d) = 4 ∨ triTag952 x y (2 * d) = 5 ∨ triTag952 x y (2 * d) = 6)
  · have hYraw : ∃ Y ∈ ov1Heavy1YRaw X, 28224 * y = Y * d := by
      rcases hyh with h1 | h2 | h3 | h4 | h5
      · rw [triTag952_swap01, triTag952_swap12] at h1
        rcases triTag952_in1237AP_imp_pos168 d 0 y h1 with ⟨r, hr, heq⟩
        refine ⟨28224 - 168 * r, ?_, ?_⟩
        · unfold ov1Heavy1YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))
        · rw [Int.sub_mul]; have : 168 * r * d = 168 * (r * d) := by ac_rfl
          have : r * (0 - d) = -(r * d) := by rw [Int.zero_sub, Int.mul_neg]
          omega
      · rw [triTag952_swap01, triTag952_swap12] at h2
        rcases triTag952_in1237AP_imp_pos168 d (2 * d) y h2 with ⟨r, hr, heq⟩
        refine ⟨28224 + 168 * r, ?_, ?_⟩
        · unfold ov1Heavy1YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))
        · rw [Int.add_mul]; have : 168 * r * d = 168 * (r * d) := by ac_rfl
          have : 2 * d - d = d := by omega
          rw [this] at heq; omega
      · rw [triTag952_swap12, triTag952_swap01] at h3
        rcases triTag952_in1237AP_imp_pos168 d x y h3 with ⟨r, hr, heq⟩
        refine ⟨28224 + r * (X - 168), ?_, ?_⟩
        · unfold ov1Heavy1YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
        · have e1 : 28224 * y = 28224 * d + 168 * (168 * (y - d)) := by omega
          rw [e1, heq, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_sub, Int.sub_mul]
          have s1 : 168 * (r * x) = r * (168 * x) := by ac_rfl
          have s2 : 168 * (r * d) = r * 168 * d := by ac_rfl
          rw [s1, hXeq, s2]; have s3 : r * (X * d) = r * X * d := by ac_rfl
          rw [s3]
      · rw [triTag952_swap12] at h4
        rcases triTag952_in1237AP_imp_pos168 x 0 y h4 with ⟨r, hr, heq⟩
        refine ⟨(168 - r) * X, ?_, ?_⟩
        · unfold ov1Heavy1YRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))
        · have e1 : 28224 * y = 168 * (168 * (y - x)) + 168 * (168 * x) := by omega
          rw [e1, heq, Int.zero_sub, Int.mul_neg, Int.sub_mul, Int.sub_mul]
          have s1 : 168 * (-(r * x)) = -(r * (168 * x)) := by rw [Int.mul_neg]; congr 1; ac_rfl
          rw [s1, hXeq]
          have s2 : r * (X * d) = r * X * d := by ac_rfl
          have s3 : 168 * (X * d) = 168 * X * d := by ac_rfl
          rw [s2, s3]; omega
      · rw [triTag952_swap12] at h5
        rcases triTag952_in1237AP_imp_pos168 x (2 * d) y h5 with ⟨r, hr, heq⟩
        refine ⟨(168 - r) * X + 336 * r, ?_, ?_⟩
        · unfold ov1Heavy1YRaw
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
        · have e1 : 28224 * y = 168 * (168 * (y - x)) + 168 * (168 * x) := by omega
          rw [e1, heq, hXeq, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : 168 * (r * (2 * d)) = 336 * r * d := by ac_rfl
          have s2 : 168 * (r * x) = r * (168 * x) := by ac_rfl
          rw [s2, hXeq, s1]; have s3 : r * (X * d) = r * X * d := by ac_rfl
          have s4 : 168 * (X * d) = 168 * X * d := by ac_rfl
          rw [s3, s4]; omega
    rcases hYraw with ⟨Y, hY, hYeq⟩
    have hX28 : 28224 * x = (168 * X) * d := by
      rw [show (28224 : Int) * x = 168 * (168 * x) by omega, hXeq]; ac_rfl
    have hY0 : Y ≠ 0 := ne_of_scale_eq 28224 d y 0 Y 0 (by omega) hy0 hYeq (by omega)
    have hY1 : Y ≠ 28224 := ne_of_scale_eq 28224 d y d Y 28224 (by omega) hy1 hYeq (by omega)
    have hY2 : Y ≠ 56448 := ne_of_scale_eq 28224 d y (2 * d) Y 56448 (by omega) hy2 hYeq (by omega)
    have hYX : Y ≠ 168 * X := ne_of_scale_eq 28224 d y x Y (168 * X) (by omega) (Ne.symm hxy) hYeq hX28
    have hYc := mem_ov1Heavy1YClean X Y hY hY0 hY1 hY2 hYX
    exact lift8_of_scaled d 28224 x y d (168 * X) Y 28224 hd (by omega) hxy hx1 hy1
      hX28 hYeq (by omega) (ov1_heavy1_all_ok X hX Y hYc)
  · have cy1 : coarseTag (triTag952 y d 0) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inl h))
    have cy2 : coarseTag (triTag952 y d (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inl h)))
    have cU  : coarseTag (triTag952 x y d) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inl h))))
    have c1  : coarseTag (triTag952 x y 0) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have c2  : coarseTag (triTag952 x y (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hq1 := quadW952_bounds x y d 0 ⟨hxy, hx1, hx0, hy1, hy0, by omega⟩
    have hq2 := quadW952_bounds x y d (2 * d) ⟨hxy, hx1, hx2, hy1, hy2, by omega⟩
    have htag_x1 : triTag952 x d 0 = triTag952 X 168 0 := by
      have h1 := triTag952_scale x d 0 168 (by omega)
      rw [Int.mul_zero, hXeq] at h1
      have h2 := triTag952_scale X 168 0 d hd
      rw [Int.mul_zero, Int.mul_comm d X, Int.mul_comm d 168] at h2
      rw [← h1, h2]
    have htag_x2 : triTag952 x d (2 * d) = triTag952 X 168 336 := by
      have h1 := triTag952_scale x d (2 * d) 168 (by omega)
      rw [hXeq, show 168 * (2 * d) = 336 * d by omega] at h1
      have h2 := triTag952_scale X 168 336 d hd
      rw [Int.mul_comm d X, Int.mul_comm d 168, Int.mul_comm d 336] at h2
      rw [← h1, h2]
    have hgood : !((triTag952 x d 0 == 0 && triTag952 x d (2 * d) != 4 && triTag952 x d (2 * d) != 6) ||
                   (triTag952 x d (2 * d) == 0 && triTag952 x d 0 != 4 && triTag952 x d 0 != 6)) = true := by
      rw [htag_x1, htag_x2]
      exact List.all_eq_true.mp ov1Heavy1_all_good X hX
    have hlb1 : quadMinLB (triTag952 x y d) (triTag952 x d 0) (triTag952 y d 0) (triTag952 x y 0) ≤ quadW952 x y d 0 := by
      have := hq1.1
      have hor : (triTag952 x y d == 0 || triTag952 x y 0 == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0) =
                 (triTag952 x y d == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0 || triTag952 x y 0 == 0) := by
        cases (triTag952 x y d == 0) <;> cases (triTag952 x y 0 == 0) <;>
        cases (triTag952 x d 0 == 0) <;> cases (triTag952 y d 0 == 0) <;> rfl
      rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
    have hub1 : quadW952 x y d 0 ≤ quadMaxUB (triTag952 x y d) (triTag952 x d 0) (triTag952 y d 0) (triTag952 x y 0) := by
      have := hq1.2.1
      have hor : (triTag952 x y d == 0 || triTag952 x y 0 == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0) =
                 (triTag952 x y d == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0 || triTag952 x y 0 == 0) := by
        cases (triTag952 x y d == 0) <;> cases (triTag952 x y 0 == 0) <;>
        cases (triTag952 x d 0 == 0) <;> cases (triTag952 y d 0 == 0) <;> rfl
      rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
    have hlb2 : quadMinLB (triTag952 x y d) (triTag952 x d (2 * d)) (triTag952 y d (2 * d)) (triTag952 x y (2 * d)) ≤ quadW952 x y d (2 * d) := by
      have := hq2.1
      have hor : (triTag952 x y d == 0 || triTag952 x y (2 * d) == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0) =
                 (triTag952 x y d == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
        cases (triTag952 x y d == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
        cases (triTag952 x d (2 * d) == 0) <;> cases (triTag952 y d (2 * d) == 0) <;> rfl
      rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
    have hub2 : quadW952 x y d (2 * d) ≤ quadMaxUB (triTag952 x y d) (triTag952 x d (2 * d)) (triTag952 y d (2 * d)) (triTag952 x y (2 * d)) := by
      have := hq2.2.1
      have hor : (triTag952 x y d == 0 || triTag952 x y (2 * d) == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0) =
                 (triTag952 x y d == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
        cases (triTag952 x y d == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
        cases (triTag952 x d (2 * d) == 0) <;> cases (triTag952 y d (2 * d) == 0) <;> rfl
      rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
    have hres := ov1_case1b_arith _ _ _ _ _ _ _ _ _ hgood cy1 cy2 cU c1 c2
      (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..)
      (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) hlb1 hub1 hlb2 hub2
    intro b0 b1 b2
    rw [lift8_ov1_zd_eq d x y hd hx0 hx1 hx2 hy0 hy1 hy2 b0 b1 b2]
    cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hres ⊢ <;> omega

private theorem lift8_ov1_zd_heavy_x (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hxh : (triTag952 x d 0 = 0 ∨ triTag952 x d 0 = 4 ∨ triTag952 x d 0 = 5 ∨ triTag952 x d 0 = 6) ∨
           (triTag952 x d (2 * d) = 0 ∨ triTag952 x d (2 * d) = 4 ∨ triTag952 x d (2 * d) = 5 ∨ triTag952 x d (2 * d) = 6)) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  by_cases hlt : x < d
  · exact lift8_ov1_zd_heavy_x_lt d x y hd hxy hlt hx0 hx1 hx2 hy0 hy1 hy2 hxh
  · apply lift8_nonneg_reflect hxy hx1 hy1
    have ed : 2 * d - d = d := by omega
    rw [ed]
    have hxh' : (triTag952 (2 * d - x) d 0 = 0 ∨ triTag952 (2 * d - x) d 0 = 4 ∨ triTag952 (2 * d - x) d 0 = 5 ∨ triTag952 (2 * d - x) d 0 = 6) ∨
                (triTag952 (2 * d - x) d (2 * d) = 0 ∨ triTag952 (2 * d - x) d (2 * d) = 4 ∨ triTag952 (2 * d - x) d (2 * d) = 5 ∨ triTag952 (2 * d - x) d (2 * d) = 6) := by
      have r1 : triTag952 (2 * d - x) d 0 = triTag952 x d (2 * d) := by
        have := triTag952_reflect x d (2 * d) (2 * d)
        rw [show 2 * d - d = d by omega, show 2 * d - 2 * d = 0 by omega] at this; exact this
      have r2 : triTag952 (2 * d - x) d (2 * d) = triTag952 x d 0 := by
        have := triTag952_reflect x d 0 (2 * d)
        rw [show 2 * d - d = d by omega, show 2 * d - 0 = 2 * d by omega] at this; exact this
      rw [r1, r2]; exact hxh.symm
    exact lift8_ov1_zd_heavy_x_lt d (2 * d - x) (2 * d - y) hd (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hxh'

private theorem lift8_ov1_zd_case1a (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (ex1 : triTag952 x d 0 = 3) (ex2 : triTag952 x d (2 * d) = 3)
    (cy1 : coarseTag (triTag952 y d 0) = 3) (cy2 : coarseTag (triTag952 y d (2 * d)) = 3) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  have hq1 := quadW952_bounds x y d 0 ⟨hxy, hx1, hx0, hy1, hy0, by omega⟩
  have hq2 := quadW952_bounds x y d (2 * d) ⟨hxy, hx1, hx2, hy1, hy2, by omega⟩
  have hlb1 : quadMinLB (triTag952 x y d) (triTag952 x d 0) (triTag952 y d 0) (triTag952 x y 0) ≤ quadW952 x y d 0 := by
    have := hq1.1
    have hor : (triTag952 x y d == 0 || triTag952 x y 0 == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0) =
               (triTag952 x y d == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0 || triTag952 x y 0 == 0) := by
      cases (triTag952 x y d == 0) <;> cases (triTag952 x y 0 == 0) <;>
      cases (triTag952 x d 0 == 0) <;> cases (triTag952 y d 0 == 0) <;> rfl
    rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
  have hub1 : quadW952 x y d 0 ≤ quadMaxUB (triTag952 x y d) (triTag952 x d 0) (triTag952 y d 0) (triTag952 x y 0) := by
    have := hq1.2.1
    have hor : (triTag952 x y d == 0 || triTag952 x y 0 == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0) =
               (triTag952 x y d == 0 || triTag952 x d 0 == 0 || triTag952 y d 0 == 0 || triTag952 x y 0 == 0) := by
      cases (triTag952 x y d == 0) <;> cases (triTag952 x y 0 == 0) <;>
      cases (triTag952 x d 0 == 0) <;> cases (triTag952 y d 0 == 0) <;> rfl
    rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
  have hlb2 : quadMinLB (triTag952 x y d) (triTag952 x d (2 * d)) (triTag952 y d (2 * d)) (triTag952 x y (2 * d)) ≤ quadW952 x y d (2 * d) := by
    have := hq2.1
    have hor : (triTag952 x y d == 0 || triTag952 x y (2 * d) == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0) =
               (triTag952 x y d == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
      cases (triTag952 x y d == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
      cases (triTag952 x d (2 * d) == 0) <;> cases (triTag952 y d (2 * d) == 0) <;> rfl
    rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)] at this; exact this
  have hub2 : quadW952 x y d (2 * d) ≤ quadMaxUB (triTag952 x y d) (triTag952 x d (2 * d)) (triTag952 y d (2 * d)) (triTag952 x y (2 * d)) := by
    have := hq2.2.1
    have hor : (triTag952 x y d == 0 || triTag952 x y (2 * d) == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0) =
               (triTag952 x y d == 0 || triTag952 x d (2 * d) == 0 || triTag952 y d (2 * d) == 0 || triTag952 x y (2 * d) == 0) := by
      cases (triTag952 x y d == 0) <;> cases (triTag952 x y (2 * d) == 0) <;>
      cases (triTag952 x d (2 * d) == 0) <;> cases (triTag952 y d (2 * d) == 0) <;> rfl
    rw [quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at this; exact this
  have hres := ov1_case1a_arith _ _ _ _ _ _ _ _ _ ex1 ex2 cy1 cy2
    (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..) (triTag952_valid ..)
    hlb1 hub1 hlb2 hub2
  intro b0 b1 b2
  rw [lift8_ov1_zd_eq d x y hd hx0 hx1 hx2 hy0 hy1 hy2 b0 b1 b2]
  cases b0 <;> cases b1 <;> cases b2 <;> dsimp only at hres ⊢ <;> omega

private theorem ov1_light1_get (X Y : Int) (hX : X ∈ ov1Light1Clean_504) (hY : Y ∈ ov1Light1Clean_504)
    (hlt : X < Y) (hXlt : X < 504) : lift8AllNonneg 504 X Y 504 = true := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp ov1_light1_all_ok X hX) Y hY
  have hc : (decide (X < Y) && decide (X < 504)) = true := by simp [hlt, hXlt]
  rw [hc] at hok; exact hok

private theorem lift8_ov1_zd_light_refl_swap (d x y X Y : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hx1 : x ≠ d) (hy1 : y ≠ d)
    (hXeq : 504 * x = X * d) (hYeq : 504 * y = Y * d)
    (hok : lift8AllNonneg 504 (1008 - Y) (1008 - X) 504 = true) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  apply lift8_nonneg_reflect hxy hx1 hy1
  rw [show 2 * d - d = d by omega]
  apply lift8_nonneg_swap01 (by omega) (by omega) (by omega)
  exact lift8_of_scaled d 504 (2 * d - y) (2 * d - x) d (1008 - Y) (1008 - X) 504 hd
    (by omega) (by omega) (by omega) (by omega)
    (by rw [Int.mul_sub, Int.sub_mul]; omega)
    (by rw [Int.mul_sub, Int.sub_mul]; omega)
    (by omega) hok

private theorem lift8_ov1_zd_light_refl_noswap (d x y X Y : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hx1 : x ≠ d) (hy1 : y ≠ d)
    (hXeq : 504 * x = X * d) (hYeq : 504 * y = Y * d)
    (hok : lift8AllNonneg 504 (1008 - X) (1008 - Y) 504 = true) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  apply lift8_nonneg_reflect hxy hx1 hy1
  rw [show 2 * d - d = d by omega]
  exact lift8_of_scaled d 504 (2 * d - x) (2 * d - y) d (1008 - X) (1008 - Y) 504 hd
    (by omega) (by omega) (by omega) (by omega)
    (by rw [Int.mul_sub, Int.sub_mul]; omega)
    (by rw [Int.mul_sub, Int.sub_mul]; omega)
    (by omega) hok

private theorem lift8_ov1_zd (d x y : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y d b0 b1 b2 := by
  by_cases hxh :
      (triTag952 x d 0 = 0 ∨ triTag952 x d 0 = 4 ∨ triTag952 x d 0 = 5 ∨ triTag952 x d 0 = 6) ∨
      (triTag952 x d (2 * d) = 0 ∨ triTag952 x d (2 * d) = 4 ∨ triTag952 x d (2 * d) = 5 ∨ triTag952 x d (2 * d) = 6)
  · exact lift8_ov1_zd_heavy_x d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 hxh
  by_cases hyh :
      (triTag952 y d 0 = 0 ∨ triTag952 y d 0 = 4 ∨ triTag952 y d 0 = 5 ∨ triTag952 y d 0 = 6) ∨
      (triTag952 y d (2 * d) = 0 ∨ triTag952 y d (2 * d) = 4 ∨ triTag952 y d (2 * d) = 5 ∨ triTag952 y d (2 * d) = 6)
  · exact lift8_nonneg_swap01 hxy hx1 hy1 (lift8_ov1_zd_heavy_x d y x hd (Ne.symm hxy) hy0 hy1 hy2 hx0 hx1 hx2 hyh)
  have cx1 : coarseTag (triTag952 x d 0) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hxh (Or.inl h))
  have cx2 : coarseTag (triTag952 x d (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hxh (Or.inr h))
  have cy1 : coarseTag (triTag952 y d 0) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inl h))
  have cy2 : coarseTag (triTag952 y d (2 * d)) = 3 := (coarseTag_eq3_iff _).mpr (fun h => hyh (Or.inr h))
  by_cases hxl :
      (triTag952 x d 0 = 7 ∨ triTag952 x d 0 = 8 ∨ triTag952 x d 0 = 9) ∨
      (triTag952 x d (2 * d) = 7 ∨ triTag952 x d (2 * d) = 8 ∨ triTag952 x d (2 * d) = 9)
  · by_cases hyl :
        (triTag952 y d 0 = 7 ∨ triTag952 y d 0 = 8 ∨ triTag952 y d 0 = 9) ∨
        (triTag952 y d (2 * d) = 7 ∨ triTag952 y d (2 * d) = 8 ∨ triTag952 y d (2 * d) = 9)
    · have mkLight : ∀ u : Int, u ≠ 0 → u ≠ d → u ≠ 2 * d →
          ((triTag952 u d 0 = 7 ∨ triTag952 u d 0 = 8 ∨ triTag952 u d 0 = 9) ∨
           (triTag952 u d (2 * d) = 7 ∨ triTag952 u d (2 * d) = 8 ∨ triTag952 u d (2 * d) = 9)) →
          ∃ U ∈ ov1Light1Clean_504, 504 * u = U * d := by
        intro u hu0 hu1 hu2 hul
        have hraw : ∃ U ∈ ov1Light1Raw_504, 504 * u = U * d := by
          rcases hul with l1 | l2
          · rw [triTag952_swap01, triTag952_swap12] at l1
            rcases triTag952_inLight_imp_pos504 d 0 u l1 with ⟨r, hr, heq⟩
            refine ⟨504 - r, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
            rw [Int.zero_sub, Int.mul_neg] at heq; rw [Int.sub_mul]; omega
          · rw [triTag952_swap01, triTag952_swap12] at l2
            rcases triTag952_inLight_imp_pos504 d (2 * d) u l2 with ⟨r, hr, heq⟩
            refine ⟨504 + r, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩)), ?_⟩
            rw [show 2 * d - d = d by omega] at heq; rw [Int.add_mul]; omega
        rcases hraw with ⟨U, hU, heq⟩
        exact ⟨U, mem_ov1Light1Clean U hU (ne_of_scale_eq 504 d u 0 U 0 (by omega) hu0 heq (by omega))
          (ne_of_scale_eq 504 d u d U 504 (by omega) hu1 heq (by omega))
          (ne_of_scale_eq 504 d u (2 * d) U 1008 (by omega) hu2 heq (by omega)), heq⟩
      have hsym : ∀ U ∈ ov1Light1Clean_504, 1008 - U ∈ ov1Light1Clean_504 :=
        fun U hU => List.contains_iff_mem.mp (List.all_eq_true.mp ov1Light1_sym U hU)
      rcases mkLight x hx0 hx1 hx2 hxl with ⟨X, hX, hXeq⟩
      rcases mkLight y hy0 hy1 hy2 hyl with ⟨Y, hY, hYeq⟩
      clear mkLight
      have hXne504 : X ≠ 504 := ne_of_scale_eq 504 d x d X 504 (by omega) hx1 hXeq (by omega)
      have hYne504 : Y ≠ 504 := ne_of_scale_eq 504 d y d Y 504 (by omega) hy1 hYeq (by omega)
      have hXYne : X ≠ Y := ne_of_scale_eq 504 d x y X Y (by omega) hxy hXeq hYeq
      by_cases hlt : X < Y
      · by_cases hXlt : X < 504
        · exact lift8_of_scaled d 504 x y d X Y 504 hd (by omega) hxy hx1 hy1 hXeq hYeq (by omega)
            (ov1_light1_get X Y hX hY hlt hXlt)
        · exact lift8_ov1_zd_light_refl_swap d x y X Y hd hxy hx1 hy1 hXeq hYeq
            (ov1_light1_get (1008 - Y) (1008 - X) (hsym Y hY) (hsym X hX) (by clear hX hY hsym; omega) (by clear hX hY hsym; omega))
      · by_cases hYlt : Y < 504
        · exact lift8_nonneg_swap01 hxy hx1 hy1
            (lift8_of_scaled d 504 y x d Y X 504 hd (by omega) (Ne.symm hxy) hy1 hx1 hYeq hXeq (by omega)
              (ov1_light1_get Y X hY hX (by clear hX hY hsym; omega) hYlt))
        · exact lift8_ov1_zd_light_refl_noswap d x y X Y hd hxy hx1 hy1 hXeq hYeq
            (ov1_light1_get (1008 - X) (1008 - Y) (hsym X hX) (hsym Y hY) (by clear hX hY hsym; omega) (by clear hX hY hsym; omega))
    · have ey1 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy1 (fun h => hyl (Or.inl h))
      have ey2 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cy2 (fun h => hyl (Or.inr h))
      exact lift8_nonneg_swap01 hxy hx1 hy1
        (lift8_ov1_zd_case1a d y x hd (Ne.symm hxy) hy0 hy1 hy2 hx0 hx1 hx2 ey1 ey2 cx1 cx2)
  · have ex1 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cx1 (fun h => hxl (Or.inl h))
    have ex2 := tag_eq3_of_coarse3_not_light _ (triTag952_valid ..) cx2 (fun h => hxl (Or.inr h))
    exact lift8_ov1_zd_case1a d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 ex1 ex2 cy1 cy2

private theorem lift8_ov1_last (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz : z = 0 ∨ z = d ∨ z = 2 * d) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  rcases hz with hz | hz | hz <;> rw [hz]
  · exact lift8_ov1_z0 d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2
  · exact lift8_ov1_zd d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2
  · apply lift8_nonneg_reflect hxy hx2 hy2
    rw [show 2 * d - 2 * d = 0 by omega]
    exact lift8_ov1_z0 d (2 * d - x) (2 * d - y) hd (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## Section 6. Unified Overlap ≥ 1 Theorem -/

/-- **Complete Overlap ≥ 1 Theorem**: Whenever `d > 0`, `x, y, z` are distinct integers,
    and at least one of `x, y, z` belongs to `{0, d, 2*d}`, all 8 `lift8_952` patterns are ≥ 0. -/
theorem lift8_952_overlap_ge1 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hov : (x = 0 ∨ x = d ∨ x = 2 * d) ∨ (y = 0 ∨ y = d ∨ y = 2 * d) ∨ (z = 0 ∨ z = d ∨ z = 2 * d)) :
    ∀ b0 b1 b2 : Bool, 0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  by_cases hx : x = 0 ∨ x = d ∨ x = 2 * d
  · by_cases hy : y = 0 ∨ y = d ∨ y = 2 * d
    · by_cases hz : z = 0 ∨ z = d ∨ z = 2 * d
      · exact lift8_ov3 d x y z hd hxy hxz hyz hx hy hz
      · exact lift8_ov2_last d x y z hd hxy hx hy (fun h => hz (Or.inl h)) (fun h => hz (Or.inr (Or.inl h))) (fun h => hz (Or.inr (Or.inr h)))
    · by_cases hz : z = 0 ∨ z = d ∨ z = 2 * d
      · exact lift8_nonneg_swap12 hxy hxz hyz
          (lift8_ov2_last d x z y hd hxz hx hz (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl h))) (fun h => hy (Or.inr (Or.inr h))))
      · exact lift8_nonneg_swap02 hxy hxz hyz
          (lift8_ov1_last d z y x hd (Ne.symm hyz)
            (fun h => hz (Or.inl h)) (fun h => hz (Or.inr (Or.inl h))) (fun h => hz (Or.inr (Or.inr h)))
            (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl h))) (fun h => hy (Or.inr (Or.inr h))) hx)
  · by_cases hy : y = 0 ∨ y = d ∨ y = 2 * d
    · by_cases hz : z = 0 ∨ z = d ∨ z = 2 * d
      · exact lift8_nonneg_swap02 hxy hxz hyz
          (lift8_ov2_last d z y x hd (Ne.symm hyz) hz hy (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h))) (fun h => hx (Or.inr (Or.inr h))))
      · exact lift8_nonneg_swap12 hxy hxz hyz
          (lift8_ov1_last d x z y hd hxz
            (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h))) (fun h => hx (Or.inr (Or.inr h)))
            (fun h => hz (Or.inl h)) (fun h => hz (Or.inr (Or.inl h))) (fun h => hz (Or.inr (Or.inr h))) hy)
    · have hz : z = 0 ∨ z = d ∨ z = 2 * d := by
        rcases hov with h | h | h
        · exact False.elim (hx h)
        · exact False.elim (hy h)
        · exact h
      exact lift8_ov1_last d x y z hd hxy
        (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h))) (fun h => hx (Or.inr (Or.inr h)))
        (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl h))) (fun h => hy (Or.inr (Or.inr h))) hz

end SA3AllN
