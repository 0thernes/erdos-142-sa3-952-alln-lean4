import SA3AllN.DisjointEasyCert

/-!
# Complete All-`N` Proof for Overlap 0 (Disjoint): Masks `110, 101, 011, 100, 010, 001, 111`

Proves `lift8_disjoint_not000`: for every `d > 0`, distinct `x, y, z : Int` disjoint from
`{0, d, 2*d}`, and every sign pattern `(b0, b1, b2) ≠ (false, false, false)`,
`0 ≤ lift8_952 0 d x y z b0 b1 b2`.
-/

namespace SA3AllN

/-! ## Section 1. Disjoint 8-Mask Algebraic Identity and Universal Bounds -/

theorem lift8_disjoint_eq (d x y z : Int)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) (b0 b1 b2 : Bool) :
    let tU := triW952 (triTag952 x y z)
    let S01 := triW952 (triTag952 x y 0) + triW952 (triTag952 x y d) + triW952 (triTag952 x y (2 * d))
    let S02 := triW952 (triTag952 x z 0) + triW952 (triTag952 x z d) + triW952 (triTag952 x z (2 * d))
    let S12 := triW952 (triTag952 y z 0) + triW952 (triTag952 y z d) + triW952 (triTag952 y z (2 * d))
    let SQ := quadW952 x y z 0 + quadW952 x y z d + quadW952 x y z (2 * d)
    lift8_952 0 d x y z b0 b1 b2 =
      match b0, b1, b2 with
      | false, false, false => 16860 - 2 * tU - S01 - S02 - S12 + SQ
      | true,  false, false => -3556 + 2 * tU + S01 + S02 - SQ
      | false, true,  false => -3556 + 2 * tU + S01 + S12 - SQ
      | true,  true,  false => 11896 - 2 * tU - S01 + SQ
      | false, false, true  => -3556 + 2 * tU + S02 + S12 - SQ
      | true,  false, true  => 11896 - 2 * tU - S02 + SQ
      | false, true,  true  => 11896 - 2 * tU - S12 + SQ
      | true,  true,  true  => 2 * tU - SQ := by
  dsimp only
  unfold lift8_952 liftMom baseMom extMom
  simp only [Int.zero_add, beq_false_of_ne hx0, beq_false_of_ne hx1, beq_false_of_ne hx2,
    beq_false_of_ne hy0, beq_false_of_ne hy1, beq_false_of_ne hy2,
    beq_false_of_ne hz0, beq_false_of_ne hz1, beq_false_of_ne hz2,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, W_unit, W_single, W_pair]
  cases b0 <;> cases b1 <;> cases b2 <;> dsimp only <;> omega

theorem triW952_ge_1140_of_ne0 (a b c : Int) (h : triTag952 a b c ≠ 0) :
    1140 ≤ triW952 (triTag952 a b c) := by
  rcases triTag952_valid a b c with h0 | hrest
  · exact False.elim (h h0)
  · exact (triW952_bounds _).2.2.1 h hrest

theorem quadMinLB_nonneg (f0 f1 f2 f3 : Nat) : 0 ≤ quadMinLB f0 f1 f2 f3 := by
  unfold quadMinLB; dsimp only
  by_cases h0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
  · simp [h0]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
    split; · omega
    · split; · split <;> omega
      · omega

theorem quadMaxUB_le_1320 (f0 f1 f2 f3 : Nat) : quadMaxUB f0 f1 f2 f3 ≤ 1320 := by
  unfold quadMaxUB; dsimp only
  by_cases h0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
  · simp [h0]
  · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
    split; · split <;> omega
    · split; · split <;> omega
      · split <;> omega

theorem quadW952_nonneg_and_le_1320 (a b c d : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    0 ≤ quadW952 a b c d ∧ quadW952 a b c d ≤ 1320 := by
  have hb := quadW952_bounds a b c d hnd
  have h1 := quadMinLB_nonneg (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d)
  have h2 := quadMaxUB_le_1320 (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d)
  omega

theorem quadW952_eq_zero_of_ap (a b c d : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hap : triTag952 a b c = 0 ∨ triTag952 a b d = 0 ∨ triTag952 a c d = 0 ∨ triTag952 b c d = 0) :
    quadW952 a b c d = 0 := by
  have hb := quadW952_bounds a b c d hnd
  have hor : (triTag952 a b c == 0 || triTag952 a b d == 0 || triTag952 a c d == 0 || triTag952 b c d == 0) = true := by
    rcases hap with h | h | h | h <;> simp [h]
  have hlo : quadMinLB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) = 0 := by
    unfold quadMinLB; simp [hor]
  have hhi : quadMaxUB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) = 0 := by
    unfold quadMaxUB; simp [hor]
  omega

/-- Helper: any 4 distinct integers can be sorted into strictly increasing order. -/
private theorem sort4_distinct_exists (a b c d : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ u0 u1 u2 u3 : Int, u0 < u1 ∧ u1 < u2 ∧ u2 < u3 ∧
      (∀ x, (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d)) := by
  have ins : ∀ x0 x1 x2 w : Int, x0 < x1 → x1 < x2 → x0 ≠ w → x1 ≠ w → x2 ≠ w →
      ∃ u0 u1 u2 u3 : Int, u0 < u1 ∧ u1 < u2 ∧ u2 < u3 ∧
        (∀ x, (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) ↔ (x = x0 ∨ x = x1 ∨ x = x2 ∨ x = w)) := by
    intro x0 x1 x2 w h01 h12 hw0 hw1 hw2
    by_cases h0 : w < x0
    · exact ⟨w, x0, x1, x2, h0, h01, h12, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)⟩
    by_cases h1 : w < x1
    · exact ⟨x0, w, x1, x2, by omega, h1, h12, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)⟩
    by_cases h2 : w < x2
    · exact ⟨x0, x1, w, x2, h01, by omega, h2, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)⟩
    · exact ⟨x0, x1, x2, w, h01, h12, by omega, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp)⟩
  have h3 : ∃ x0 x1 x2 : Int, x0 < x1 ∧ x1 < x2 ∧
      (∀ x, (x = x0 ∨ x = x1 ∨ x = x2) ↔ (x = a ∨ x = b ∨ x = c)) := by
    by_cases hab : a < b
    · by_cases hbc : b < c
      · exact ⟨a, b, c, hab, hbc, by intro x; rfl⟩
      by_cases hac : a < c
      · exact ⟨a, c, b, hac, by omega, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)⟩
      · exact ⟨c, a, b, by omega, hab, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)⟩
    · by_cases hac : a < c
      · exact ⟨b, a, c, by omega, hac, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)⟩
      by_cases hbc : b < c
      · exact ⟨b, c, a, hbc, by omega, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)⟩
      · exact ⟨c, b, a, by omega, by omega, by intro x; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)⟩
  rcases h3 with ⟨x0, x1, x2, h01, h12, hmem3⟩
  have hd_not : x0 ≠ d ∧ x1 ≠ d ∧ x2 ≠ d := by
    have m0 := (hmem3 x0).mp (Or.inl rfl)
    have m1 := (hmem3 x1).mp (Or.inr (Or.inl rfl))
    have m2 := (hmem3 x2).mp (Or.inr (Or.inr rfl))
    refine ⟨?_, ?_, ?_⟩
    · rcases m0 with rfl | rfl | rfl <;> omega
    · rcases m1 with rfl | rfl | rfl <;> omega
    · rcases m2 with rfl | rfl | rfl <;> omega
  rcases ins x0 x1 x2 d h01 h12 hd_not.1 hd_not.2.1 hd_not.2.2 with ⟨u0, u1, u2, u3, hu01, hu12, hu23, hm4⟩
  refine ⟨u0, u1, u2, u3, hu01, hu12, hu23, fun x => ?_⟩
  rw [hm4]
  have hm := hmem3 x
  constructor
  · intro h; rcases h with h1 | h2 | h3 | h4
    · rcases hm.mp (Or.inl h1) with rfl | rfl | rfl <;> simp
    · rcases hm.mp (Or.inr (Or.inl h2)) with rfl | rfl | rfl <;> simp
    · rcases hm.mp (Or.inr (Or.inr h3)) with rfl | rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr h4))
  · intro h; rcases h with h1 | h2 | h3 | h4
    · rcases hm.mpr (Or.inl h1) with rfl | rfl | rfl <;> simp
    · rcases hm.mpr (Or.inr (Or.inl h2)) with rfl | rfl | rfl <;> simp
    · rcases hm.mpr (Or.inr (Or.inr h3)) with rfl | rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr h4))

private theorem face6_in_sorted4 (a b c d u0 u1 u2 u3 : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hmem : ∀ x, (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) ↔ (x = a ∨ x = b ∨ x = c ∨ x = d))
    (h6 : triTag952 a b c = 6) :
    triTag952 u0 u1 u2 = 6 ∨ triTag952 u0 u1 u3 = 6 ∨ triTag952 u0 u2 u3 = 6 ∨ triTag952 u1 u2 u3 = 6 := by
  have ha := (hmem a).mpr (Or.inl rfl)
  have hb' := (hmem b).mpr (Or.inr (Or.inl rfl))
  have hc := (hmem c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hperm3 : ∀ x y z p q r : Int,
      (x = p ∧ y = q ∧ z = r) ∨ (x = p ∧ y = r ∧ z = q) ∨
      (x = q ∧ y = p ∧ z = r) ∨ (x = q ∧ y = r ∧ z = p) ∨
      (x = r ∧ y = p ∧ z = q) ∨ (x = r ∧ y = q ∧ z = p) →
      triTag952 x y z = triTag952 p q r := by
    intro x y z p q r h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · exact triTag952_swap12 _ _ _
    · exact triTag952_swap01 _ _ _
    · rw [triTag952_swap12, triTag952_swap01]
    · rw [triTag952_swap01, triTag952_swap12]
    · rw [triTag952_swap01, triTag952_swap12, triTag952_swap01]
  rcases ha with ha | ha | ha | ha <;>
  rcases hb' with hb' | hb' | hb' | hb' <;>
  rcases hc with hc | hc | hc | hc <;>
  first
    | (exfalso; omega)
    | (rw [ha, hb', hc] at h6
       try simp only [triTag952_swap01, triTag952_swap12] at h6
       try simp only [triTag952_swap01, triTag952_swap12]
       simp only [h6, eq_self_iff_true, true_or, or_true])

/-- Whenever any face of a quadruple has tag `6` (`1:7`), `quadW952 a b c d ≤ 968`. -/
theorem quadW952_le_968_of_tag6 (a b c d : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h6 : triTag952 a b c = 6) : quadW952 a b c d ≤ 968 := by
  rcases sort4_distinct_exists a b c d hnd with ⟨u0, u1, u2, u3, hu01, hu12, hu23, hmem⟩
  have hface6 := face6_in_sorted4 a b c d u0 u1 u2 u3 hnd hmem h6
  have hndu : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hqeq : quadW952 a b c d = quadW952 u0 u1 u2 u3 :=
    quadW952_perm (fun x => (hmem x).symm) hnd hndu
  rw [hqeq]
  have hp : 0 < (u1 - u0).natAbs := by omega
  have hq : 0 < (u2 - u1).natAbs := by omega
  have hr : 0 < (u3 - u2).natAbs := by omega
  have hval := quad_ijk_valid_of_pos (u1 - u0).natAbs (u2 - u1).natAbs (u3 - u2).natAbs hp hq hr
  have hb := quadW952Gaps_bounds (u1 - u0).natAbs (u2 - u1).natAbs (u3 - u2).natAbs hp hq hr
  have hf0 : triTagGaps (u1 - u0).natAbs (u2 - u1).natAbs = triTag952 u0 u1 u2 := by
    unfold triTag952; rw [sort3Int_of_le u0 u1 u2 (by omega) (by omega)]
  have hf1 : triTagGaps (u1 - u0).natAbs ((u2 - u1).natAbs + (u3 - u2).natAbs) = triTag952 u0 u1 u3 := by
    unfold triTag952; rw [sort3Int_of_le u0 u1 u3 (by omega) (by omega)]
    rw [show (u2 - u1).natAbs + (u3 - u2).natAbs = (u3 - u1).natAbs by omega]
  have hf2 : triTagGaps ((u1 - u0).natAbs + (u2 - u1).natAbs) (u3 - u2).natAbs = triTag952 u0 u2 u3 := by
    unfold triTag952; rw [sort3Int_of_le u0 u2 u3 (by omega) (by omega)]
    rw [show (u1 - u0).natAbs + (u2 - u1).natAbs = (u2 - u0).natAbs by omega]
  have hf3 : triTagGaps (u2 - u1).natAbs (u3 - u2).natAbs = triTag952 u1 u2 u3 := by
    unfold triTag952; rw [sort3Int_of_le u1 u2 u3 (by omega) (by omega)]
  have hsort : sort4Int u0 u1 u2 u3 = (u0, u1, u2, u3) := by
    unfold sort4Int
    rw [sort3Int_of_le u0 u1 u2 (by omega) (by omega)]
    simp only [show ¬(u3 ≤ u0) by omega, show ¬(u3 ≤ u1) by omega, show ¬(u3 ≤ u2) by omega, ↓reduceIte]
  unfold quadW952; rw [hsort]; dsimp only
  dsimp only at hval
  rw [hf0, hf1, hf2, hf3] at hval hb
  have hk_ge1 : (if triTag952 u0 u1 u2 == 6 then 1 else 0) + (if triTag952 u0 u1 u3 == 6 then 1 else 0) +
                (if triTag952 u0 u2 u3 == 6 then 1 else 0) + (if triTag952 u1 u2 u3 == 6 then 1 else 0) ≥ 1 := by
    rcases hface6 with h | h | h | h <;> (rw [h]; simp; try omega)
  rcases hval with h0 | h0 | h0 | h0 | hijk
  · have : quadMaxUB (triTag952 u0 u1 u2) (triTag952 u0 u1 u3) (triTag952 u0 u2 u3) (triTag952 u1 u2 u3) = 0 := by
      unfold quadMaxUB; simp [h0]
    omega
  · have : quadMaxUB (triTag952 u0 u1 u2) (triTag952 u0 u1 u3) (triTag952 u0 u2 u3) (triTag952 u1 u2 u3) = 0 := by
      unfold quadMaxUB; simp [h0]
    omega
  · have : quadMaxUB (triTag952 u0 u1 u2) (triTag952 u0 u1 u3) (triTag952 u0 u2 u3) (triTag952 u1 u2 u3) = 0 := by
      unfold quadMaxUB; simp [h0]
    omega
  · have : quadMaxUB (triTag952 u0 u1 u2) (triTag952 u0 u1 u3) (triTag952 u0 u2 u3) (triTag952 u1 u2 u3) = 0 := by
      unfold quadMaxUB; simp [h0]
    omega
  · have hub : quadMaxUB (triTag952 u0 u1 u2) (triTag952 u0 u1 u3) (triTag952 u0 u2 u3) (triTag952 u1 u2 u3) ≤ 968 := by
      unfold quadMaxUB; dsimp only
      by_cases hap : (triTag952 u0 u1 u2 == 0 || triTag952 u0 u1 u3 == 0 ||
                      triTag952 u0 u2 u3 == 0 || triTag952 u1 u2 u3 == 0) = true
      · simp [hap]
      · simp only [Bool.eq_false_iff.mpr hap, Bool.false_eq_true, ↓reduceIte]
        rcases hijk with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
                         ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
                         ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
        all_goals (rw [hi, hj, hk]; try omega; try decide)
    omega

/-! ## Section 2. Sound Extraction Lemmas for `pairs2AP` and `pairs2Heavy` -/

private theorem extract_from_raw_sound (S d u v : Int) (P : List Int)
    (clean : List (Int × Int × Int))
    (hS : 0 < S) (hd : 0 < d) (huv : u ≠ v)
    (hu0 : u ≠ 0) (hu1 : u ≠ d) (hu2 : u ≠ 2 * d)
    (hv0 : v ≠ 0) (hv1 : v ≠ d) (hv2 : v ≠ 2 * d)
    (hsound : (pairsRawFromPos S P).all (fun (D, U, V) =>
      if D ≤ 0 || U == 0 || U == D || U == 2 * D || V == 0 || V == D || V == 2 * D || U == V then true
      else clean.any (fun (D', U', V') =>
        0 < D' && ((D * U' == D' * U && D * V' == D' * V) || (D * U' == D' * V && D * V' == D' * U)))) = true)
    (h2 : ∃ e1c e2c r1 r2 : Int, e1c < e2c ∧
          (e1c, e2c) ∈ ([(0, 1), (0, 2), (1, 2)] : List (Int × Int)) ∧
          r1 ∈ P ∧ r2 ∈ P ∧ S * (e1c * d - u) = r1 * (v - u) ∧ S * (e2c * d - u) = r2 * (v - u)) :
    ∃ p ∈ clean, 0 < p.1 ∧ ((p.1 * u = p.2.1 * d ∧ p.1 * v = p.2.2 * d) ∨
                             (p.1 * u = p.2.2 * d ∧ p.1 * v = p.2.1 * d)) := by
  rcases h2 with ⟨e1c, e2c, r1, r2, he, hem, hr1, hr2, eq1, eq2⟩
  rcases solve_two_pos_mem_raw S d u v e1c e2c r1 r2 P hS hd he hem hr1 hr2 eq1 eq2 with
    ⟨⟨D, U, V⟩, hraw, hD, hDu, hDv⟩
  have hchk := List.all_eq_true.mp hsound (D, U, V) hraw
  dsimp only at hchk hD hDu hDv
  have hDpos : ¬ (D ≤ 0) := by omega
  have hne_mul : ∀ w W a A : Int, w ≠ a → D * w = W * d → D * a = A * d → W ≠ A := by
    intro w W a A hne hw ha h; subst h
    have : D * (w - a) = 0 := by rw [Int.mul_sub]; omega
    exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
  have hU0 : U ≠ 0 := hne_mul u U 0 0 hu0 hDu (by omega)
  have hU1 : U ≠ D := hne_mul u U d D hu1 hDu (by omega)
  have hU2 : U ≠ 2 * D := hne_mul u U (2 * d) (2 * D) hu2 hDu (by ac_rfl)
  have hV0 : V ≠ 0 := hne_mul v V 0 0 hv0 hDv (by omega)
  have hV1 : V ≠ D := hne_mul v V d D hv1 hDv (by omega)
  have hV2 : V ≠ 2 * D := hne_mul v V (2 * d) (2 * D) hv2 hDv (by ac_rfl)
  have hUV : U ≠ V := hne_mul u U v V huv hDu hDv
  have hskip : (decide (D ≤ 0) || (U == 0) || (U == D) || (U == 2 * D) ||
                (V == 0) || (V == D) || (V == 2 * D) || (U == V)) = false := by
    simp [decide_eq_false hDpos, beq_false_of_ne hU0, beq_false_of_ne hU1, beq_false_of_ne hU2,
          beq_false_of_ne hV0, beq_false_of_ne hV1, beq_false_of_ne hV2, beq_false_of_ne hUV]
  rw [hskip] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  rcases List.any_eq_true.mp hchk with ⟨⟨D', U', V'⟩, hmem', hm⟩
  dsimp only at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  refine ⟨(D', U', V'), hmem', hm.1, ?_⟩
  rcases hm.2 with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · exact Or.inl (eq_of_scaled_rat D U V D' U' V' d u v hD hDu hDv m1 m2)
  · have hsw := eq_of_scaled_rat D U V D' V' U' d u v hD hDu hDv m2 m1
    exact Or.inr ⟨hsw.1, hsw.2⟩

private theorem pair_2ap_imp_oriented (d u v : Int) (hd : 0 < d) (huv : u ≠ v)
    (hu0 : u ≠ 0) (hu1 : u ≠ d) (hu2 : u ≠ 2 * d)
    (hv0 : v ≠ 0) (hv1 : v ≠ d) (hv2 : v ≠ 2 * d)
    (hcnt : (if triTag952 u v 0 == 0 then 1 else 0) +
            (if triTag952 u v d == 0 then 1 else 0) +
            (if triTag952 u v (2 * d) == 0 then 1 else 0) ≥ 2) :
    ∃ p ∈ pairs2APOriented, 0 < p.1 ∧ p.1 * u = p.2.1 * d ∧ p.1 * v = p.2.2 * d := by
  have h2 : ∃ e1c e2c r1 r2 : Int, e1c < e2c ∧
      (e1c, e2c) ∈ ([(0, 1), (0, 2), (1, 2)] : List (Int × Int)) ∧
      r1 ∈ posAP_2 ∧ r2 ∈ posAP_2 ∧ 2 * (e1c * d - u) = r1 * (v - u) ∧ 2 * (e2c * d - u) = r2 * (v - u) := by
    by_cases a0 : triTag952 u v 0 = 0
    · by_cases a1 : triTag952 u v d = 0
      · rcases triTag952_eq0_imp_pos2 u v 0 a0 with ⟨r1, hr1, eq1⟩
        rcases triTag952_eq0_imp_pos2 u v d a1 with ⟨r2, hr2, eq2⟩
        exact ⟨0, 1, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
      · have a2 : triTag952 u v (2 * d) = 0 := by
          by_cases h : triTag952 u v (2 * d) = 0; · exact h
          · simp [a0, beq_false_of_ne a1, beq_false_of_ne h] at hcnt
        rcases triTag952_eq0_imp_pos2 u v 0 a0 with ⟨r1, hr1, eq1⟩
        rcases triTag952_eq0_imp_pos2 u v (2 * d) a2 with ⟨r2, hr2, eq2⟩
        exact ⟨0, 2, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
    · have a1 : triTag952 u v d = 0 := by
        by_cases h : triTag952 u v d = 0; · exact h
        · simp [beq_false_of_ne a0, beq_false_of_ne h] at hcnt
          split at hcnt <;> omega
      have a2 : triTag952 u v (2 * d) = 0 := by
        by_cases h : triTag952 u v (2 * d) = 0; · exact h
        · simp [beq_false_of_ne a0, a1, beq_false_of_ne h] at hcnt
      rcases triTag952_eq0_imp_pos2 u v d a1 with ⟨r1, hr1, eq1⟩
      rcases triTag952_eq0_imp_pos2 u v (2 * d) a2 with ⟨r2, hr2, eq2⟩
      exact ⟨1, 2, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
  rcases extract_from_raw_sound 2 d u v posAP_2 pairs2APClean (by omega) hd huv hu0 hu1 hu2 hv0 hv1 hv2
    pairs2AP_raw_sound h2 with ⟨⟨D, U, V⟩, hmem, hD, hcase⟩
  rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨(D, U, V), List.mem_append.mpr (Or.inl hmem), hD, hu, hv⟩
  · exact ⟨(D, V, U), List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(D, U, V), hmem, rfl⟩)), hD, hu, hv⟩

private theorem pair_2heavy_imp_clean (d u v : Int) (hd : 0 < d) (huv : u ≠ v)
    (hu0 : u ≠ 0) (hu1 : u ≠ d) (hu2 : u ≠ 2 * d)
    (hv0 : v ≠ 0) (hv1 : v ≠ d) (hv2 : v ≠ 2 * d)
    (hcnt : (if triTag952 u v 0 == 4 || triTag952 u v 0 == 6 then 1 else 0) +
            (if triTag952 u v d == 4 || triTag952 u v d == 6 then 1 else 0) +
            (if triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6 then 1 else 0) ≥ 2) :
    ∃ p ∈ pairs2HeavyClean, 0 < p.1 ∧ ((p.1 * u = p.2.1 * d ∧ p.1 * v = p.2.2 * d) ∨
                                        (p.1 * u = p.2.2 * d ∧ p.1 * v = p.2.1 * d)) := by
  have to_or : ∀ t : Nat, (t == 4 || t == 6) = true → t = 4 ∨ t = 6 := by
    intro t h; simp only [Bool.or_eq_true, beq_iff_eq] at h; exact h
  have h2 : ∃ e1c e2c r1 r2 : Int, e1c < e2c ∧
      (e1c, e2c) ∈ ([(0, 1), (0, 2), (1, 2)] : List (Int × Int)) ∧
      r1 ∈ posHeavy_168 ∧ r2 ∈ posHeavy_168 ∧
      168 * (e1c * d - u) = r1 * (v - u) ∧ 168 * (e2c * d - u) = r2 * (v - u) := by
    by_cases a0 : (triTag952 u v 0 == 4 || triTag952 u v 0 == 6) = true
    · by_cases a1 : (triTag952 u v d == 4 || triTag952 u v d == 6) = true
      · rcases triTag952_inHeavy_imp_pos168 u v 0 (to_or _ a0) with ⟨r1, hr1, eq1⟩
        rcases triTag952_inHeavy_imp_pos168 u v d (to_or _ a1) with ⟨r2, hr2, eq2⟩
        exact ⟨0, 1, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
      · have a2 : (triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6) = true := by
          by_cases h : (triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6) = true; · exact h
          · simp [a0, Bool.eq_false_iff.mpr a1, Bool.eq_false_iff.mpr h] at hcnt
        rcases triTag952_inHeavy_imp_pos168 u v 0 (to_or _ a0) with ⟨r1, hr1, eq1⟩
        rcases triTag952_inHeavy_imp_pos168 u v (2 * d) (to_or _ a2) with ⟨r2, hr2, eq2⟩
        exact ⟨0, 2, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
    · have a1 : (triTag952 u v d == 4 || triTag952 u v d == 6) = true := by
        by_cases h : (triTag952 u v d == 4 || triTag952 u v d == 6) = true; · exact h
        · simp [Bool.eq_false_iff.mpr a0, Bool.eq_false_iff.mpr h] at hcnt
          split at hcnt <;> omega
      have a2 : (triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6) = true := by
        by_cases h : (triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6) = true; · exact h
        · simp [Bool.eq_false_iff.mpr a0, a1, Bool.eq_false_iff.mpr h] at hcnt
      rcases triTag952_inHeavy_imp_pos168 u v d (to_or _ a1) with ⟨r1, hr1, eq1⟩
      rcases triTag952_inHeavy_imp_pos168 u v (2 * d) (to_or _ a2) with ⟨r2, hr2, eq2⟩
      exact ⟨1, 2, r1, r2, by omega, by decide, hr1, hr2, by simpa using eq1, by simpa using eq2⟩
  exact extract_from_raw_sound 168 d u v posHeavy_168 pairs2HeavyClean (by omega) hd huv
    hu0 hu1 hu2 hv0 hv1 hv2 pairs2Heavy_raw_sound h2

private theorem pair_2heavy_imp_oriented (d u v : Int) (hd : 0 < d) (huv : u ≠ v)
    (hu0 : u ≠ 0) (hu1 : u ≠ d) (hu2 : u ≠ 2 * d)
    (hv0 : v ≠ 0) (hv1 : v ≠ d) (hv2 : v ≠ 2 * d)
    (hcnt : (if triTag952 u v 0 == 4 || triTag952 u v 0 == 6 then 1 else 0) +
            (if triTag952 u v d == 4 || triTag952 u v d == 6 then 1 else 0) +
            (if triTag952 u v (2 * d) == 4 || triTag952 u v (2 * d) == 6 then 1 else 0) ≥ 2) :
    ∃ p ∈ pairs2HeavyOriented, 0 < p.1 ∧ p.1 * u = p.2.1 * d ∧ p.1 * v = p.2.2 * d := by
  rcases pair_2heavy_imp_clean d u v hd huv hu0 hu1 hu2 hv0 hv1 hv2 hcnt with ⟨⟨D, U, V⟩, hmem, hD, hcase⟩
  rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨(D, U, V), List.mem_append.mpr (Or.inl hmem), hD, hu, hv⟩
  · exact ⟨(D, V, U), List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(D, U, V), hmem, rfl⟩)), hD, hu, hv⟩

/-! ## Section 3. Masks `110, 101, 011` (Zero Geometry, `≥ +16`) -/

theorem lift8_disjoint_110 (d x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    0 ≤ lift8_952 0 d x y z true true false := by
  rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true true false]
  dsimp only
  have tU := (triW952_bounds (triTag952 x y z)).2.1
  have t0 := (triW952_bounds (triTag952 x y 0)).2.1
  have t1 := (triW952_bounds (triTag952 x y d)).2.1
  have t2 := (triW952_bounds (triTag952 x y (2 * d))).2.1
  have q0 := (quadW952_nonneg_and_le_1320 x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩).1
  have q1 := (quadW952_nonneg_and_le_1320 x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩).1
  have q2 := (quadW952_nonneg_and_le_1320 x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩).1
  omega

/-! ## Section 4. Masks `100, 010, 001` (`pairs2AP`, `88` finite points) -/

private theorem lift8_disjoint_100_of_pair (d x y z D X Y : Int) (hd : 0 < d) (hD : 0 < D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hp : (D, X, Y) ∈ pairs2APOriented)
    (hDx : D * x = X * d) (hDy : D * y = Y * d)
    (hcnt : (if triTag952 x y 0 == 0 then 1 else 0) +
            (if triTag952 x y d == 0 then 1 else 0) +
            (if triTag952 x y (2 * d) == 0 then 1 else 0) ≥ 2) :
    0 ≤ lift8_952 0 d x y z true false false := by
  by_cases hzap : triTag952 x y z = 0 ∨ triTag952 x 0 z = 0 ∨ triTag952 x d z = 0 ∨ triTag952 x (2 * d) z = 0
  · have hZraw : ∃ Z ∈ mask100ZRaw D X Y, (2 * D) * z = Z * d := by
      rcases hzap with h1 | h2 | h3 | h4
      · rcases triTag952_eq0_imp_pos2 x y z h1 with ⟨r, hr, heq⟩
        refine ⟨(2 - r) * X + r * Y, ?_, ?_⟩
        · unfold mask100ZRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
        · have e1 : (2 * D) * z = D * (2 * (z - x)) + 2 * (D * x) := by
            rw [Int.mul_sub, Int.mul_sub]
            have a1 : D * (2 * z) = 2 * D * z := by ac_rfl
            have a2 : D * (2 * x) = 2 * (D * x) := by ac_rfl
            omega
          rw [e1, heq, hDx, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : D * (r * y) = r * (D * y) := by ac_rfl
          have s2 : D * (r * x) = r * (D * x) := by ac_rfl
          rw [s1, hDy, s2, hDx]
          have s3 : r * (Y * d) = r * Y * d := by ac_rfl
          have s4 : r * (X * d) = r * X * d := by ac_rfl
          have s5 : 2 * (X * d) = 2 * X * d := by ac_rfl
          rw [s3, s4, s5]; omega
      · rcases triTag952_eq0_imp_pos2 x 0 z h2 with ⟨r, hr, heq⟩
        refine ⟨(2 - r) * X, ?_, ?_⟩
        · unfold mask100ZRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
        · have e1 : (2 * D) * z = D * (2 * (z - x)) + 2 * (D * x) := by
            rw [Int.mul_sub, Int.mul_sub]
            have a1 : D * (2 * z) = 2 * D * z := by ac_rfl
            have a2 : D * (2 * x) = 2 * (D * x) := by ac_rfl
            omega
          rw [e1, heq, Int.zero_sub, Int.mul_neg, hDx, Int.sub_mul, Int.sub_mul]
          have s1 : D * -(r * x) = -(r * (D * x)) := by rw [Int.mul_neg]; congr 1; ac_rfl
          rw [s1, hDx]
          have s2 : r * (X * d) = r * X * d := by ac_rfl
          have s3 : 2 * (X * d) = 2 * X * d := by ac_rfl
          rw [s2, s3]; omega
      · rcases triTag952_eq0_imp_pos2 x d z h3 with ⟨r, hr, heq⟩
        refine ⟨(2 - r) * X + r * D, ?_, ?_⟩
        · unfold mask100ZRaw
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))
        · have e1 : (2 * D) * z = D * (2 * (z - x)) + 2 * (D * x) := by
            rw [Int.mul_sub, Int.mul_sub]
            have a1 : D * (2 * z) = 2 * D * z := by ac_rfl
            have a2 : D * (2 * x) = 2 * (D * x) := by ac_rfl
            omega
          rw [e1, heq, hDx, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : D * (r * d) = r * D * d := by ac_rfl
          have s2 : D * (r * x) = r * (D * x) := by ac_rfl
          rw [s1, s2, hDx]
          have s3 : r * (X * d) = r * X * d := by ac_rfl
          have s4 : 2 * (X * d) = 2 * X * d := by ac_rfl
          rw [s3, s4]; omega
      · rcases triTag952_eq0_imp_pos2 x (2 * d) z h4 with ⟨r, hr, heq⟩
        refine ⟨(2 - r) * X + 2 * r * D, ?_, ?_⟩
        · unfold mask100ZRaw
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
        · have e1 : (2 * D) * z = D * (2 * (z - x)) + 2 * (D * x) := by
            rw [Int.mul_sub, Int.mul_sub]
            have a1 : D * (2 * z) = 2 * D * z := by ac_rfl
            have a2 : D * (2 * x) = 2 * (D * x) := by ac_rfl
            omega
          rw [e1, heq, hDx, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
          have s1 : D * (r * (2 * d)) = 2 * r * D * d := by ac_rfl
          have s2 : D * (r * x) = r * (D * x) := by ac_rfl
          rw [s1, s2, hDx]
          have s3 : r * (X * d) = r * X * d := by ac_rfl
          have s4 : 2 * (X * d) = 2 * X * d := by ac_rfl
          rw [s3, s4]; omega
    rcases hZraw with ⟨Z, hZ, hZeq⟩
    have h2Dx : (2 * D) * x = (2 * X) * d := by rw [Int.mul_assoc, hDx]; ac_rfl
    have h2Dy : (2 * D) * y = (2 * Y) * d := by rw [Int.mul_assoc, hDy]; ac_rfl
    have hZne : ∀ u U : Int, z ≠ u → (2 * D) * u = U * d → Z ≠ U := by
      intro u U hne heq h; subst h
      have : (2 * D) * (z - u) = 0 := by rw [Int.mul_sub]; omega
      exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
    have hZc := mem_mask100ZClean D X Y Z hZ
      (hZne 0 0 hz0 (by omega))
      (hZne d (2 * D) hz1 (by omega))
      (hZne (2 * d) (4 * D) hz2 (by rw [show (4 : Int) * D = 2 * (2 * D) by omega]; ac_rfl))
      (hZne x (2 * X) (Ne.symm hxz) h2Dx)
      (hZne y (2 * Y) (Ne.symm hyz) h2Dy)
    exact lift8_of_scaled d (2 * D) x y z (2 * X) (2 * Y) Z hd (by clear hp hZ hZc; omega) hxy hxz hyz
      h2Dx h2Dy hZeq (List.all_eq_true.mp (List.all_eq_true.mp mask100_finite_ok (D, X, Y) hp) Z hZc) true false false
  · -- z avoids AP on all 4 pairs -> pure arithmetic (`+824 ≥ 0`)!
    have htU : 1140 ≤ triW952 (triTag952 x y z) :=
      triW952_ge_1140_of_ne0 x y z (fun h => hzap (Or.inl h))
    have ht0 : 1140 ≤ triW952 (triTag952 x z 0) := by
      rw [triTag952_swap12]
      exact triW952_ge_1140_of_ne0 x 0 z (fun h => hzap (Or.inr (Or.inl h)))
    have ht1 : 1140 ≤ triW952 (triTag952 x z d) := by
      rw [triTag952_swap12]
      exact triW952_ge_1140_of_ne0 x d z (fun h => hzap (Or.inr (Or.inr (Or.inl h))))
    have ht2 : 1140 ≤ triW952 (triTag952 x z (2 * d)) := by
      rw [triTag952_swap12]
      exact triW952_ge_1140_of_ne0 x (2 * d) z (fun h => hzap (Or.inr (Or.inr (Or.inr h))))
    have hs01 : 0 ≤ triW952 (triTag952 x y 0) + triW952 (triTag952 x y d) + triW952 (triTag952 x y (2 * d)) := by
      have := (triW952_bounds (triTag952 x y 0)).1
      have := (triW952_bounds (triTag952 x y d)).1
      have := (triW952_bounds (triTag952 x y (2 * d))).1
      omega
    -- At least 2 of the 3 quads are 0 because `(x, y)` has ≥ 2 APs in `{0, d, 2d}`!
    have hq_le : quadW952 x y z 0 + quadW952 x y z d + quadW952 x y z (2 * d) ≤ 1320 := by
      have qb0 := quadW952_nonneg_and_le_1320 x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩
      have qb1 := quadW952_nonneg_and_le_1320 x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩
      have qb2 := quadW952_nonneg_and_le_1320 x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩
      by_cases a0 : triTag952 x y 0 = 0
      · have z0 := quadW952_eq_zero_of_ap x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩ (Or.inr (Or.inl a0))
        by_cases a1 : triTag952 x y d = 0
        · have z1 := quadW952_eq_zero_of_ap x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩ (Or.inr (Or.inl a1))
          omega
        · have a2 : triTag952 x y (2 * d) = 0 := by
            by_cases h : triTag952 x y (2 * d) = 0; · exact h
            · simp [a0, beq_false_of_ne a1, beq_false_of_ne h] at hcnt
          have z2 := quadW952_eq_zero_of_ap x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩ (Or.inr (Or.inl a2))
          omega
      · have a1 : triTag952 x y d = 0 := by
          by_cases h : triTag952 x y d = 0; · exact h
          · simp [beq_false_of_ne a0, beq_false_of_ne h] at hcnt; split at hcnt <;> omega
        have a2 : triTag952 x y (2 * d) = 0 := by
          by_cases h : triTag952 x y (2 * d) = 0; · exact h
          · simp [beq_false_of_ne a0, a1, beq_false_of_ne h] at hcnt
        have z1 := quadW952_eq_zero_of_ap x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩ (Or.inr (Or.inl a1))
        have z2 := quadW952_eq_zero_of_ap x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩ (Or.inr (Or.inl a2))
        omega
    rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true false false]
    dsimp only; omega

private theorem mask100_no2ap_u0 :
    ∀ a0 a1 a2 b0 b1 b2 : Bool,
      (if a0 then (1 : Nat) else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) < 2 →
      (if b0 then (1 : Nat) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) < 2 →
      (3556 : Int) ≤ (if a0 then 0 else 1140) + (if a1 then 0 else 1140) + (if a2 then 0 else 1140) +
                     (if b0 then 0 else 1140) + (if b1 then 0 else 1140) + (if b2 then 0 else 1140) := by
  decide

private theorem mask100_no2ap_une0 :
    ∀ a0 a1 a2 b0 b1 b2 : Bool,
      (if a0 then (1 : Nat) else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) < 2 →
      (if b0 then (1 : Nat) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) < 2 →
      (3556 : Int) ≤ 2 * 1140 +
                     (if a0 || b0 then (if a0 then 0 else 1140) + (if b0 then 0 else 1140) else 960) +
                     (if a1 || b1 then (if a1 then 0 else 1140) + (if b1 then 0 else 1140) else 960) +
                     (if a2 || b2 then (if a2 then 0 else 1140) + (if b2 then 0 else 1140) else 960) := by
  decide

theorem lift8_disjoint_100 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    0 ≤ lift8_952 0 d x y z true false false := by
  by_cases h01 : (if triTag952 x y 0 == 0 then (1 : Nat) else 0) +
                 (if triTag952 x y d == 0 then 1 else 0) +
                 (if triTag952 x y (2 * d) == 0 then 1 else 0) ≥ 2
  · rcases pair_2ap_imp_oriented d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 h01 with ⟨⟨D, X, Y⟩, hp, hD, hDx, hDy⟩
    dsimp only at hD hDx hDy
    exact lift8_disjoint_100_of_pair d x y z D X Y hd hD hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hp hDx hDy h01
  by_cases h02 : (if triTag952 x z 0 == 0 then (1 : Nat) else 0) +
                 (if triTag952 x z d == 0 then 1 else 0) +
                 (if triTag952 x z (2 * d) == 0 then 1 else 0) ≥ 2
  · rw [← lift8_952_swap12 0 d x y z hxy hxz hyz true false false]
    rcases pair_2ap_imp_oriented d x z hd hxz hx0 hx1 hx2 hz0 hz1 hz2 h02 with ⟨⟨D, X, Z⟩, hp, hD, hDx, hDz⟩
    dsimp only at hD hDx hDz
    exact lift8_disjoint_100_of_pair d x z y D X Z hd hD hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2 hp hDx hDz h02
  · -- Neither `(x, y)` nor `(x, z)` has ≥ 2 APs -> pure arithmetic (`+644 ≥ 0`)!
    rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true false false]
    dsimp only
    by_cases hU0 : triTag952 x y z = 0
    · have q0 := quadW952_eq_zero_of_ap x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩ (Or.inl hU0)
      have q1 := quadW952_eq_zero_of_ap x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩ (Or.inl hU0)
      have q2 := quadW952_eq_zero_of_ap x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩ (Or.inl hU0)
      have t_ge : ∀ a b c : Int, (if triTag952 a b c == 0 then (0 : Int) else 1140) ≤ triW952 (triTag952 a b c) := by
        intro a b c; by_cases h : triTag952 a b c = 0
        · simp [h, triW952]
        · simp [beq_false_of_ne h]; exact triW952_ge_1140_of_ne0 a b c h
      have a0 := t_ge x y 0; have a1 := t_ge x y d; have a2 := t_ge x y (2 * d)
      have b0 := t_ge x z 0; have b1 := t_ge x z d; have b2 := t_ge x z (2 * d)
      have har := mask100_no2ap_u0 (triTag952 x y 0 == 0) (triTag952 x y d == 0) (triTag952 x y (2 * d) == 0)
        (triTag952 x z 0 == 0) (triTag952 x z d == 0) (triTag952 x z (2 * d) == 0) (by omega) (by omega)
      rw [hU0, q0, q1, q2]; have htU : triW952 0 = 0 := rfl; rw [htU]; omega
    · have htU := triW952_ge_1140_of_ne0 x y z hU0
      have per_e : ∀ e : Int, x ≠ e → y ≠ e → z ≠ e →
          (if triTag952 x y e == 0 || triTag952 x z e == 0 then
            (if triTag952 x y e == 0 then (0 : Int) else 1140) + (if triTag952 x z e == 0 then 0 else 1140)
          else 960) ≤ triW952 (triTag952 x y e) + triW952 (triTag952 x z e) - quadW952 x y z e := by
        intro e hxe hye hze
        by_cases h1 : triTag952 x y e = 0
        · have hq0 := quadW952_eq_zero_of_ap x y z e ⟨hxy, hxz, hxe, hyz, hye, hze⟩ (Or.inr (Or.inl h1))
          by_cases h2 : triTag952 x z e = 0
          · simp [h1, h2, hq0, triW952]
          · have t2 := triW952_ge_1140_of_ne0 x z e h2
            simp only [h1, beq_self_eq_true, beq_false_of_ne h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true, hq0]
            rw [show triW952 0 = 0 from rfl]; omega
        · by_cases h2 : triTag952 x z e = 0
          · have hq0 := quadW952_eq_zero_of_ap x y z e ⟨hxy, hxz, hxe, hyz, hye, hze⟩ (Or.inr (Or.inr (Or.inl h2)))
            have t1 := triW952_ge_1140_of_ne0 x y e h1
            simp only [beq_false_of_ne h1, h2, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.false_eq_true, hq0]
            rw [show triW952 0 = 0 from rfl]; omega
          · simp [beq_false_of_ne h1, beq_false_of_ne h2]
            have t1 := triW952_ge_1140_of_ne0 x y e h1
            have t2 := triW952_ge_1140_of_ne0 x z e h2
            have qb := (quadW952_nonneg_and_le_1320 x y z e ⟨hxy, hxz, hxe, hyz, hye, hze⟩).2
            omega
      have p0 := per_e 0 hx0 hy0 hz0
      have p1 := per_e d hx1 hy1 hz1
      have p2 := per_e (2 * d) hx2 hy2 hz2
      have har := mask100_no2ap_une0 (triTag952 x y 0 == 0) (triTag952 x y d == 0) (triTag952 x y (2 * d) == 0)
        (triTag952 x z 0 == 0) (triTag952 x z d == 0) (triTag952 x z (2 * d) == 0) (by omega) (by omega)
      omega

/-! ## Section 5. Mask `111` (`2*tU - SQ ≥ 0`, `pairs2Heavy` & `pairs3Heavy`) -/

private theorem quadMaxUB_coarse_heavy_bounds :
    ([0, 3, 5] : List Nat).all (fun cU =>
      ([0, 3, 4, 5, 6] : List Nat).all (fun c1 =>
        ([0, 3, 4, 5, 6] : List Nat).all (fun c2 =>
          ([0, 3, 4, 5, 6] : List Nat).all (fun c3 =>
            let q := quadMaxUB cU c1 c2 c3
            let h := (if c1 == 4 || c1 == 6 then (1 : Nat) else 0) +
                     (if c2 == 4 || c2 == 6 then 1 else 0) +
                     (if c3 == 4 || c3 == 6 then 1 else 0)
            (if h == 0 then decide (q ≤ 88) else true) &&
            (if h == 1 then decide (q ≤ 364) else true) &&
            (if cU != 5 then decide (q ≤ 1024) else true) &&
            decide (q ≤ 1320))))) = true := by decide

private theorem quad_le_by_heavy_cnt (fU f1 f2 f3 : Nat) (q : Int)
    (hfU4 : fU ≠ 4) (hfU6 : fU ≠ 6)
    (hhi : q ≤ quadMaxUB fU f1 f2 f3) :
    let h := (if f1 == 4 || f1 == 6 then (1 : Nat) else 0) +
             (if f2 == 4 || f2 == 6 then 1 else 0) +
             (if f3 == 4 || f3 == 6 then 1 else 0)
    (h = 0 → q ≤ 88) ∧
    (h = 1 → q ≤ 364) ∧
    (fU ≠ 5 → q ≤ 1024) ∧
    q ≤ 1320 := by
  have hc_mem : ∀ c : Nat, coarseTag c ∈ ([0, 3, 4, 5, 6] : List Nat) := by
    intro c; unfold coarseTag
    by_cases h0 : c = 0; · simp [h0]
    by_cases h4 : c = 4; · simp [h4]
    by_cases h5 : c = 5; · simp [h5]
    by_cases h6 : c = 6; · simp [h6]
    simp [beq_false_of_ne h0, beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6]
  have hcU_mem : coarseTag fU ∈ ([0, 3, 5] : List Nat) := by
    unfold coarseTag
    by_cases h0 : fU = 0; · simp [h0]
    by_cases h5 : fU = 5; · simp [h5]
    simp [beq_false_of_ne h0, beq_false_of_ne hfU4, beq_false_of_ne h5, beq_false_of_ne hfU6]
  have h46_eq : ∀ c : Nat, (coarseTag c == 4 || coarseTag c == 6) = (c == 4 || c == 6) := by
    intro c; unfold coarseTag
    by_cases h0 : c = 0; · simp [h0]
    by_cases h4 : c = 4; · simp [h4]
    by_cases h5 : c = 5; · simp [h5]
    by_cases h6 : c = 6; · simp [h6]
    simp [beq_false_of_ne h0, beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6]
  have h5_eq : (coarseTag fU != 5) = (fU != 5) := by
    unfold coarseTag
    by_cases h0 : fU = 0; · simp [h0]
    by_cases h5 : fU = 5; · simp [h5]
    simp [bne, beq_false_of_ne h0, beq_false_of_ne hfU4, beq_false_of_ne h5, beq_false_of_ne hfU6]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    quadMaxUB_coarse_heavy_bounds (coarseTag fU) hcU_mem) (coarseTag f1) (hc_mem f1)) (coarseTag f2) (hc_mem f2)) (coarseTag f3) (hc_mem f3)
  dsimp only at hchk
  rw [← quadMaxUB_coarse, h46_eq f1, h46_eq f2, h46_eq f3, h5_eq] at hchk
  simp only [Bool.and_eq_true] at hchk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; have hm := hchk.1.1.1; rw [h0] at hm; simp at hm; omega
  · intro h1; have hm := hchk.1.1.2; rw [h1] at hm; simp at hm; omega
  · intro h5; have hm := hchk.1.2; simp [bne_iff_ne, h5] at hm; omega
  · have hm := hchk.2; simp at hm; omega

private theorem lift8_disjoint_111_two_pairs (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hyz_lt : y < z)
    (c01 : (if triTag952 x y 0 == 4 || triTag952 x y 0 == 6 then 1 else 0) +
           (if triTag952 x y d == 4 || triTag952 x y d == 6 then 1 else 0) +
           (if triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6 then 1 else 0) ≥ 2)
    (c02 : (if triTag952 x z 0 == 4 || triTag952 x z 0 == 6 then 1 else 0) +
           (if triTag952 x z d == 4 || triTag952 x z d == 6 then 1 else 0) +
           (if triTag952 x z (2 * d) == 4 || triTag952 x z (2 * d) == 6 then 1 else 0) ≥ 2) :
    0 ≤ lift8_952 0 d x y z true true true := by
  rcases pair_2heavy_imp_oriented d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 c01 with ⟨⟨D1, U1, V1⟩, hp1, hD1, h1x, h1y⟩
  rcases pair_2heavy_imp_oriented d x z hd hxz hx0 hx1 hx2 hz0 hz1 hz2 c02 with ⟨⟨D2, U2, V2⟩, hp2, hD2, h2x, h2z⟩
  dsimp only at hD1 h1x h1y hD2 h2x h2z
  have hsh : D1 * U2 = D2 * U1 := by
    have hmul : (D1 * U2 - D2 * U1) * d = 0 := by
      rw [Int.sub_mul]
      have s1 : D1 * U2 * d = D1 * (U2 * d) := by ac_rfl
      have s2 : D2 * U1 * d = D2 * (U1 * d) := by ac_rfl
      rw [s1, ← h2x, s2, ← h1x]
      have s3 : D1 * (D2 * x) = D2 * (D1 * x) := by ac_rfl
      omega
    exact (Int.mul_eq_zero.mp hmul).elim (by omega) (by omega)
  have hlt : D2 * V1 < D1 * V2 := by
    have hpos : 0 < (D1 * V2 - D2 * V1) * d := by
      rw [Int.sub_mul]
      have s1 : D1 * V2 * d = D1 * (V2 * d) := by ac_rfl
      have s2 : D2 * V1 * d = D2 * (V1 * d) := by ac_rfl
      rw [s1, ← h2z, s2, ← h1y]
      have s3 : D1 * (D2 * z) - D2 * (D1 * y) = (D1 * D2) * (z - y) := by
        rw [Int.mul_sub]; have a1 : D1 * (D2 * z) = D1 * D2 * z := by ac_rfl
        have a2 : D2 * (D1 * y) = D1 * D2 * y := by ac_rfl
        rw [a1, a2]
      rw [s3]
      exact Int.mul_pos (Int.mul_pos hD1 hD2) (by omega)
    by_cases h : D2 * V1 < D1 * V2; · exact h
    · have : (D1 * V2 - D2 * V1) * d ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hS : 0 < D1 * D2 := Int.mul_pos hD1 hD2
  exact lift8_of_scaled d (D1 * D2) x y z (D2 * U1) (D2 * V1) (D1 * V2) hd hS hxy hxz hyz
    (by have h : D1 * D2 * x = D2 * (D1 * x) := by ac_rfl
        rw [h, h1x]; ac_rfl)
    (by have h : D1 * D2 * y = D2 * (D1 * y) := by ac_rfl
        rw [h, h1y]; ac_rfl)
    (by have h : D1 * D2 * z = D1 * (D2 * z) := by ac_rfl
        rw [h, h2z]; ac_rfl)
    (mask111_2heavy_all_ok (D1, U1, V1) (D2, U2, V2) hp1 hp2 hsh hlt) true true true

private theorem lift8_disjoint_111_3heavy_23 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hx : 5 * x = 2 * d) (hy : 5 * y = 3 * d)
    (hzh : (triTag952 x z 0 = 4 ∨ triTag952 x z 0 = 6) ∨
           (triTag952 x z d = 4 ∨ triTag952 x z d = 6) ∨
           (triTag952 x z (2 * d) = 4 ∨ triTag952 x z (2 * d) = 6) ∨
           (triTag952 y z 0 = 4 ∨ triTag952 y z 0 = 6) ∨
           (triTag952 y z d = 4 ∨ triTag952 y z d = 6) ∨
           (triTag952 y z (2 * d) = 4 ∨ triTag952 y z (2 * d) = 6)) :
    0 ≤ lift8_952 0 d x y z true true true := by
  have mk_z : ∀ u U e ec : Int, 5 * u = U * d → e = ec * d →
      (triTag952 u z e = 4 ∨ triTag952 u z e = 6) →
      ∃ r ∈ posHeavy_168, 840 * z = ((168 - r) * U + 5 * ec * r) * d := by
    intro u U e ec hu he ht
    rw [triTag952_swap12] at ht
    rcases triTag952_inHeavy_imp_pos168 u e z ht with ⟨r, hr, heq⟩
    refine ⟨r, hr, ?_⟩
    have e1 : 840 * z = 5 * (168 * (z - u)) + 168 * (5 * u) := by omega
    rw [e1, heq, hu, he, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul]
    have s1 : 5 * (r * (ec * d)) = 5 * ec * r * d := by ac_rfl
    have s2 : 5 * (r * u) = r * (5 * u) := by ac_rfl
    rw [s1, s2, hu]
    have s3 : r * (U * d) = r * U * d := by ac_rfl
    have s4 : 168 * (U * d) = 168 * U * d := by ac_rfl
    rw [s3, s4]; omega
  have hZraw : ∃ Z ∈ mask111_3heavyZRaw, 840 * z = Z * d := by
    rcases hzh with h1 | h2 | h3 | h4 | h5 | h6
    · rcases mk_z x 2 0 0 hx (by omega) h1 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 2, ?_, by simpa using heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))))
    · rcases mk_z x 2 d 1 hx (by omega) h2 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 2 + 5 * r, ?_, by simpa using heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))))
    · rcases mk_z x 2 (2 * d) 2 hx (by omega) h3 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 2 + 10 * r, ?_, by rw [show (10 : Int) * r = 5 * 2 * r by omega]; exact heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))))
    · rcases mk_z y 3 0 0 hy (by omega) h4 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 3, ?_, by simpa using heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
    · rcases mk_z y 3 d 1 hy (by omega) h5 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 3 + 5 * r, ?_, by simpa using heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))))
    · rcases mk_z y 3 (2 * d) 2 hy (by omega) h6 with ⟨r, hr, heq⟩
      refine ⟨(168 - r) * 3 + 10 * r, ?_, by rw [show (10 : Int) * r = 5 * 2 * r by omega]; exact heq⟩
      unfold mask111_3heavyZRaw
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  rcases hZraw with ⟨Z, hZ, hZeq⟩
  have hZne : ∀ u U : Int, z ≠ u → 840 * u = U * d → Z ≠ U := by
    intro u U hne heq h; subst h
    have : 840 * (z - u) = 0 := by rw [Int.mul_sub]; omega
    exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
  have hZc := mem_mask111_3heavyZClean Z hZ
    (hZne 0 0 hz0 (by omega)) (hZne d 840 hz1 (by omega)) (hZne (2 * d) 1680 hz2 (by omega))
    (hZne x 336 (Ne.symm hxz) (by omega)) (hZne y 504 (Ne.symm hyz) (by omega))
  exact lift8_of_scaled d 840 x y z 336 504 Z hd (by omega) hxy hxz hyz
    (by omega) (by omega) hZeq (List.all_eq_true.mp mask111_3heavy_ok Z hZc) true true true

private theorem lift8_disjoint_111_3heavy_78 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (hcase : (5 * x = 7 * d ∧ 5 * y = 8 * d) ∨ (5 * x = 8 * d ∧ 5 * y = 7 * d))
    (hzh : (triTag952 x z 0 = 4 ∨ triTag952 x z 0 = 6) ∨
           (triTag952 x z d = 4 ∨ triTag952 x z d = 6) ∨
           (triTag952 x z (2 * d) = 4 ∨ triTag952 x z (2 * d) = 6) ∨
           (triTag952 y z 0 = 4 ∨ triTag952 y z 0 = 6) ∨
           (triTag952 y z d = 4 ∨ triTag952 y z d = 6) ∨
           (triTag952 y z (2 * d) = 4 ∨ triTag952 y z (2 * d) = 6)) :
    0 ≤ lift8_952 0 d x y z true true true := by
  have hxy' : 2 * d - x ≠ 2 * d - y := by clear hzh hcase; omega
  have hxz' : 2 * d - x ≠ 2 * d - z := by clear hzh hcase; omega
  have hyz' : 2 * d - y ≠ 2 * d - z := by clear hzh hcase; omega
  have hz0' : 2 * d - z ≠ 0 := by clear hzh hcase; omega
  have hz1' : 2 * d - z ≠ d := by clear hzh hcase; omega
  have hz2' : 2 * d - z ≠ 2 * d := by clear hzh hcase; omega
  rw [← lift8_952_reflect d x y z hxy hxz hyz true true true]
  have refl_tag : ∀ u ec : Int, triTag952 (2 * d - u) (2 * d - z) ((2 - ec) * d) = triTag952 u z (ec * d) := by
    intro u ec
    have := triTag952_reflect u z (ec * d) (2 * d)
    rw [show (2 - ec) * d = 2 * d - ec * d by rw [Int.sub_mul]]
    exact this
  have hzh_r : (triTag952 (2 * d - x) (2 * d - z) 0 = 4 ∨ triTag952 (2 * d - x) (2 * d - z) 0 = 6) ∨
               (triTag952 (2 * d - x) (2 * d - z) d = 4 ∨ triTag952 (2 * d - x) (2 * d - z) d = 6) ∨
               (triTag952 (2 * d - x) (2 * d - z) (2 * d) = 4 ∨ triTag952 (2 * d - x) (2 * d - z) (2 * d) = 6) ∨
               (triTag952 (2 * d - y) (2 * d - z) 0 = 4 ∨ triTag952 (2 * d - y) (2 * d - z) 0 = 6) ∨
               (triTag952 (2 * d - y) (2 * d - z) d = 4 ∨ triTag952 (2 * d - y) (2 * d - z) d = 6) ∨
               (triTag952 (2 * d - y) (2 * d - z) (2 * d) = 4 ∨ triTag952 (2 * d - y) (2 * d - z) (2 * d) = 6) := by
    have rx2 := refl_tag x 2; simp only [show (2 - 2 : Int) * d = 0 by clear hzh hcase refl_tag; omega] at rx2
    have rx1 := refl_tag x 1; simp only [show (2 - 1 : Int) * d = d by clear hzh hcase refl_tag; omega, Int.one_mul] at rx1
    have rx0 := refl_tag x 0; simp only [show (2 - 0 : Int) * d = 2 * d by clear hzh hcase refl_tag; omega, Int.zero_mul] at rx0
    have ry2 := refl_tag y 2; simp only [show (2 - 2 : Int) * d = 0 by clear hzh hcase refl_tag; omega] at ry2
    have ry1 := refl_tag y 1; simp only [show (2 - 1 : Int) * d = d by clear hzh hcase refl_tag; omega, Int.one_mul] at ry1
    have ry0 := refl_tag y 0; simp only [show (2 - 0 : Int) * d = 2 * d by clear hzh hcase refl_tag; omega, Int.zero_mul] at ry0
    rw [rx2, rx1, rx0, ry2, ry1, ry0]
    rcases hzh with h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases hcase with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
  · rw [← lift8_952_swap01 0 d (2 * d - x) (2 * d - y) (2 * d - z) hxy' hxz' hyz' true true true]
    have hzh_r2 : (triTag952 (2 * d - y) (2 * d - z) 0 = 4 ∨ triTag952 (2 * d - y) (2 * d - z) 0 = 6) ∨
                  (triTag952 (2 * d - y) (2 * d - z) d = 4 ∨ triTag952 (2 * d - y) (2 * d - z) d = 6) ∨
                  (triTag952 (2 * d - y) (2 * d - z) (2 * d) = 4 ∨ triTag952 (2 * d - y) (2 * d - z) (2 * d) = 6) ∨
                  (triTag952 (2 * d - x) (2 * d - z) 0 = 4 ∨ triTag952 (2 * d - x) (2 * d - z) 0 = 6) ∨
                  (triTag952 (2 * d - x) (2 * d - z) d = 4 ∨ triTag952 (2 * d - x) (2 * d - z) d = 6) ∨
                  (triTag952 (2 * d - x) (2 * d - z) (2 * d) = 4 ∨ triTag952 (2 * d - x) (2 * d - z) (2 * d) = 6) := by
      rcases hzh_r with h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    exact lift8_disjoint_111_3heavy_23 d (2 * d - y) (2 * d - x) (2 * d - z) hd (Ne.symm hxy') hyz' hxz'
      hz0' hz1' hz2' (by clear hzh hzh_r hzh_r2 refl_tag; omega) (by clear hzh hzh_r hzh_r2 refl_tag; omega) hzh_r2
  · exact lift8_disjoint_111_3heavy_23 d (2 * d - x) (2 * d - y) (2 * d - z) hd hxy' hxz' hyz'
      hz0' hz1' hz2' (by clear hzh hzh_r refl_tag; omega) (by clear hzh hzh_r refl_tag; omega) hzh_r

private theorem lift8_disjoint_111_3heavy (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (c01 : (if triTag952 x y 0 == 4 || triTag952 x y 0 == 6 then 1 else 0) +
           (if triTag952 x y d == 4 || triTag952 x y d == 6 then 1 else 0) +
           (if triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6 then 1 else 0) = 3)
    (hzh : (triTag952 x z 0 = 4 ∨ triTag952 x z 0 = 6) ∨
           (triTag952 x z d = 4 ∨ triTag952 x z d = 6) ∨
           (triTag952 x z (2 * d) = 4 ∨ triTag952 x z (2 * d) = 6) ∨
           (triTag952 y z 0 = 4 ∨ triTag952 y z 0 = 6) ∨
           (triTag952 y z d = 4 ∨ triTag952 y z d = 6) ∨
           (triTag952 y z (2 * d) = 4 ∨ triTag952 y z (2 * d) = 6)) :
    0 ≤ lift8_952 0 d x y z true true true := by
  rcases pair_2heavy_imp_clean d x y hd hxy hx0 hx1 hx2 hy0 hy1 hy2 (by omega) with ⟨⟨D, U, V⟩, hmem, hD, hcase⟩
  dsimp only at hD hcase
  have hUV : U ≠ V := by
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    · intro h; subst h
      have : D * (x - y) = 0 := by rw [Int.mul_sub]; omega
      exact (Int.mul_eq_zero.mp this).elim (by omega) (by omega)
  have hchar := List.all_eq_true.mp pairs3Heavy_char (D, U, V) hmem
  dsimp only at hchar
  -- Show tags of (U, V, 0/D/2D) equal tags of (x, y, 0/d/2d), which are all in {4, 6}!
  have htag_eq : ∀ ec : Int, triTag952 U V (ec * D) = triTag952 x y (ec * d) := by
    intro ec
    have h1 := triTag952_scale x y (ec * d) D hD
    have h2 := triTag952_scale U V (ec * D) d hd
    have he : D * (ec * d) = d * (ec * D) := by ac_rfl
    rcases hcase with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · rw [hx', hy', he, Int.mul_comm U d, Int.mul_comm V d] at h1; rw [← h1, h2]
    · rw [hx', hy', he, Int.mul_comm V d, Int.mul_comm U d, triTag952_swap01] at h1; rw [← h1, h2]
  have h0 : (triTag952 U V 0 == 4 || triTag952 U V 0 == 6) = true := by
    have := htag_eq 0; simp only [Int.zero_mul] at this; rw [this]
    by_cases h : (triTag952 x y 0 == 4 || triTag952 x y 0 == 6) = true; · exact h
    · simp [Bool.eq_false_iff.mpr h] at c01; split at c01 <;> split at c01 <;> omega
  have h1 : (triTag952 U V D == 4 || triTag952 U V D == 6) = true := by
    have := htag_eq 1; simp only [Int.one_mul] at this; rw [this]
    by_cases h : (triTag952 x y d == 4 || triTag952 x y d == 6) = true; · exact h
    · simp [Bool.eq_false_iff.mpr h] at c01; split at c01 <;> split at c01 <;> omega
  have h2 : (triTag952 U V (2 * D) == 4 || triTag952 U V (2 * D) == 6) = true := by
    have := htag_eq 2; rw [this]
    by_cases h : (triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6) = true; · exact h
    · simp [Bool.eq_false_iff.mpr h] at c01; split at c01 <;> split at c01 <;> omega
  simp only [h0, h1, h2, Bool.and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchar
  clear hmem htag_eq h0 h1 h2
  rcases hchar with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  · rcases hcase with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact lift8_disjoint_111_3heavy_23 d x y z hd hxy hxz hyz hz0 hz1 hz2 hx' hy' hzh
    · rw [← lift8_952_swap01 0 d x y z hxy hxz hyz true true true]
      have hzh' : (triTag952 y z 0 = 4 ∨ triTag952 y z 0 = 6) ∨ (triTag952 y z d = 4 ∨ triTag952 y z d = 6) ∨
                  (triTag952 y z (2 * d) = 4 ∨ triTag952 y z (2 * d) = 6) ∨ (triTag952 x z 0 = 4 ∨ triTag952 x z 0 = 6) ∨
                  (triTag952 x z d = 4 ∨ triTag952 x z d = 6) ∨ (triTag952 x z (2 * d) = 4 ∨ triTag952 x z (2 * d) = 6) := by
        rcases hzh with h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      exact lift8_disjoint_111_3heavy_23 d y x z hd (Ne.symm hxy) hyz hxz hz0 hz1 hz2 hy' hx' hzh'
  · exact lift8_disjoint_111_3heavy_78 d x y z hd hxy hxz hyz hz0 hz1 hz2 hcase hzh

theorem lift8_disjoint_111 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d) :
    0 ≤ lift8_952 0 d x y z true true true := by
  by_cases hf0 : triTag952 x y z = 0
  · rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true true true]; dsimp only
    have q0 := quadW952_eq_zero_of_ap x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩ (Or.inl hf0)
    have q1 := quadW952_eq_zero_of_ap x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩ (Or.inl hf0)
    have q2 := quadW952_eq_zero_of_ap x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩ (Or.inl hf0)
    rw [hf0, q0, q1, q2]; decide
  by_cases hf4 : triTag952 x y z = 4
  · rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true true true]; dsimp only
    have q0 := (quadW952_nonneg_and_le_1320 x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩).2
    have q1 := (quadW952_nonneg_and_le_1320 x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩).2
    have q2 := (quadW952_nonneg_and_le_1320 x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩).2
    rw [hf4]; simp only [triW952]; omega
  by_cases hf6 : triTag952 x y z = 6
  · rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true true true]; dsimp only
    have q0 := quadW952_le_968_of_tag6 x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩ hf6
    have q1 := quadW952_le_968_of_tag6 x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩ hf6
    have q2 := quadW952_le_968_of_tag6 x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩ hf6
    rw [hf6]; simp only [triW952]; omega
  -- Now fU ∉ {0, 4, 6}! Count `{4, 6}` hits per pair.
  let c01 : Nat := (if triTag952 x y 0 == 4 || triTag952 x y 0 == 6 then 1 else 0) +
                   (if triTag952 x y d == 4 || triTag952 x y d == 6 then 1 else 0) +
                   (if triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6 then 1 else 0)
  let c02 : Nat := (if triTag952 x z 0 == 4 || triTag952 x z 0 == 6 then 1 else 0) +
                   (if triTag952 x z d == 4 || triTag952 x z d == 6 then 1 else 0) +
                   (if triTag952 x z (2 * d) == 4 || triTag952 x z (2 * d) == 6 then 1 else 0)
  let c12 : Nat := (if triTag952 y z 0 == 4 || triTag952 y z 0 == 6 then 1 else 0) +
                   (if triTag952 y z d == 4 || triTag952 y z d == 6 then 1 else 0) +
                   (if triTag952 y z (2 * d) == 4 || triTag952 y z (2 * d) == 6 then 1 else 0)
  by_cases hH : c01 + c02 + c12 ≤ 4
  · -- Pure arithmetic: at most 2 edges have ≥ 2 heavy hits -> SQ ≤ 2*tU!
    rw [lift8_disjoint_eq d x y z hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 true true true]; dsimp only
    have qb0 := quad_le_by_heavy_cnt _ _ _ _ _ hf4 hf6 (quadW952_bounds x y z 0 ⟨hxy, hxz, hx0, hyz, hy0, hz0⟩).2.1
    have qb1 := quad_le_by_heavy_cnt _ _ _ _ _ hf4 hf6 (quadW952_bounds x y z d ⟨hxy, hxz, hx1, hyz, hy1, hz1⟩).2.1
    have qb2 := quad_le_by_heavy_cnt _ _ _ _ _ hf4 hf6 (quadW952_bounds x y z (2 * d) ⟨hxy, hxz, hx2, hyz, hy2, hz2⟩).2.1
    dsimp only at qb0 qb1 qb2
    have hsum_e : ((if triTag952 x y 0 == 4 || triTag952 x y 0 == 6 then (1 : Nat) else 0) +
                   (if triTag952 x z 0 == 4 || triTag952 x z 0 == 6 then 1 else 0) +
                   (if triTag952 y z 0 == 4 || triTag952 y z 0 == 6 then 1 else 0)) +
                  ((if triTag952 x y d == 4 || triTag952 x y d == 6 then 1 else 0) +
                   (if triTag952 x z d == 4 || triTag952 x z d == 6 then 1 else 0) +
                   (if triTag952 y z d == 4 || triTag952 y z d == 6 then 1 else 0)) +
                  ((if triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6 then 1 else 0) +
                   (if triTag952 x z (2 * d) == 4 || triTag952 x z (2 * d) == 6 then 1 else 0) +
                   (if triTag952 y z (2 * d) == 4 || triTag952 y z (2 * d) == 6 then 1 else 0)) ≤ 4 := by
      dsimp only [c01, c02, c12] at hH; omega
    have harith : ∀ M q0 q1 q2 : Int, ∀ e0 e1 e2 : Nat,
        e0 + e1 + e2 ≤ 4 →
        (e0 = 0 → q0 ≤ 88) → (e0 = 1 → q0 ≤ 364) → q0 ≤ M →
        (e1 = 0 → q1 ≤ 88) → (e1 = 1 → q1 ≤ 364) → q1 ≤ M →
        (e2 = 0 → q2 ≤ 88) → (e2 = 1 → q2 ≤ 364) → q2 ≤ M →
        88 ≤ M → 640 ≤ M → q0 + q1 + q2 ≤ 2 * M + 88 := by
      intro M q0 q1 q2 e0 e1 e2 hle a0 b0 c0 a1 b1 c1 a2 b2 c2 hm1 hm2
      by_cases z0 : e0 = 0; · have := a0 z0; omega
      by_cases z1 : e1 = 0; · have := a1 z1; omega
      by_cases z2 : e2 = 0; · have := a2 z2; omega
      -- Now e0, e1, e2 ≥ 1 and sum ≤ 4, so at least TWO of e0, e1, e2 are 1!
      by_cases o0 : e0 = 1
      · have := b0 o0
        by_cases o1 : e1 = 1; · have := b1 o1; omega
        · have o2 : e2 = 1 := by omega
          have := b2 o2; omega
      · have o1 : e1 = 1 := by omega
        have o2 : e2 = 1 := by omega
        have := b1 o1; have := b2 o2; omega
    by_cases hf5 : triTag952 x y z = 5
    · have hsq := harith 1320 _ _ _ _ _ _ hsum_e qb0.1 qb0.2.1 qb0.2.2.2 qb1.1 qb1.2.1 qb1.2.2.2 qb2.1 qb2.2.1 qb2.2.2.2 (by omega) (by omega)
      rw [hf5]; simp only [triW952]; omega
    · have htU := triW952_ge_1140_of_ne0 x y z hf0
      have hsq := harith 1024 _ _ _ _ _ _ hsum_e qb0.1 qb0.2.1 (qb0.2.2.1 hf5) qb1.1 qb1.2.1 (qb1.2.2.1 hf5) qb2.1 qb2.2.1 (qb2.2.2.1 hf5) (by omega) (by omega)
      omega
  · -- H ≥ 5! Either ≥ 2 pairs have count ≥ 2, OR 1 pair has count = 3 and another has ≥ 1!
    have hge5 : c01 + c02 + c12 ≥ 5 := by omega
    have hle3 : c01 ≤ 3 ∧ c02 ≤ 3 ∧ c12 ≤ 3 := by
      dsimp only [c01, c02, c12]
      have b1 : ∀ b : Bool, (if b = true then (1 : Nat) else 0) ≤ 1 := by intro b; cases b <;> decide
      have := b1 (triTag952 x y 0 == 4 || triTag952 x y 0 == 6)
      have := b1 (triTag952 x y d == 4 || triTag952 x y d == 6)
      have := b1 (triTag952 x y (2 * d) == 4 || triTag952 x y (2 * d) == 6)
      have := b1 (triTag952 x z 0 == 4 || triTag952 x z 0 == 6)
      have := b1 (triTag952 x z d == 4 || triTag952 x z d == 6)
      have := b1 (triTag952 x z (2 * d) == 4 || triTag952 x z (2 * d) == 6)
      have := b1 (triTag952 y z 0 == 4 || triTag952 y z 0 == 6)
      have := b1 (triTag952 y z d == 4 || triTag952 y z d == 6)
      have := b1 (triTag952 y z (2 * d) == 4 || triTag952 y z (2 * d) == 6)
      omega
    have to_zh : ∀ a b c : Int,
        (if triTag952 a c 0 == 4 || triTag952 a c 0 == 6 then (1 : Nat) else 0) +
        (if triTag952 a c d == 4 || triTag952 a c d == 6 then 1 else 0) +
        (if triTag952 a c (2 * d) == 4 || triTag952 a c (2 * d) == 6 then 1 else 0) +
        ((if triTag952 b c 0 == 4 || triTag952 b c 0 == 6 then 1 else 0) +
         (if triTag952 b c d == 4 || triTag952 b c d == 6 then 1 else 0) +
         (if triTag952 b c (2 * d) == 4 || triTag952 b c (2 * d) == 6 then 1 else 0)) ≥ 1 →
        (triTag952 a c 0 = 4 ∨ triTag952 a c 0 = 6) ∨ (triTag952 a c d = 4 ∨ triTag952 a c d = 6) ∨
        (triTag952 a c (2 * d) = 4 ∨ triTag952 a c (2 * d) = 6) ∨ (triTag952 b c 0 = 4 ∨ triTag952 b c 0 = 6) ∨
        (triTag952 b c d = 4 ∨ triTag952 b c d = 6) ∨ (triTag952 b c (2 * d) = 4 ∨ triTag952 b c (2 * d) = 6) := by
      intro a b c h
      by_cases h1 : (triTag952 a c 0 == 4 || triTag952 a c 0 == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact Or.inl h1
      by_cases h2 : (triTag952 a c d == 4 || triTag952 a c d == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h2; exact Or.inr (Or.inl h2)
      by_cases h3 : (triTag952 a c (2 * d) == 4 || triTag952 a c (2 * d) == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h3; exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : (triTag952 b c 0 == 4 || triTag952 b c 0 == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h4; exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : (triTag952 b c d == 4 || triTag952 b c d == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      by_cases h6 : (triTag952 b c (2 * d) == 4 || triTag952 b c (2 * d) == 6) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h6; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
      simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3,
            Bool.eq_false_iff.mpr h4, Bool.eq_false_iff.mpr h5, Bool.eq_false_iff.mpr h6] at h
    by_cases p01_02 : c01 ≥ 2 ∧ c02 ≥ 2
    · by_cases hlt : y < z
      · exact lift8_disjoint_111_two_pairs d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 hlt p01_02.1 p01_02.2
      · rw [← lift8_952_swap12 0 d x y z hxy hxz hyz true true true]
        exact lift8_disjoint_111_two_pairs d x z y hd hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2 (by omega) p01_02.2 p01_02.1
    by_cases p01_12 : c01 ≥ 2 ∧ c12 ≥ 2
    · rw [← lift8_952_swap01 0 d x y z hxy hxz hyz true true true]
      have c01' : (if triTag952 y x 0 == 4 || triTag952 y x 0 == 6 then 1 else 0) +
                  (if triTag952 y x d == 4 || triTag952 y x d == 6 then 1 else 0) +
                  (if triTag952 y x (2 * d) == 4 || triTag952 y x (2 * d) == 6 then 1 else 0) ≥ 2 := by
        simp only [triTag952_swap01]; exact p01_12.1
      by_cases hlt : x < z
      · exact lift8_disjoint_111_two_pairs d y x z hd (Ne.symm hxy) hyz hxz hy0 hy1 hy2 hx0 hx1 hx2 hz0 hz1 hz2 hlt c01' p01_12.2
      · rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz true true true]
        exact lift8_disjoint_111_two_pairs d y z x hd hyz (Ne.symm hxy) (Ne.symm hxz) hy0 hy1 hy2 hz0 hz1 hz2 hx0 hx1 hx2 (by omega) p01_12.2 c01'
    by_cases p02_12 : c02 ≥ 2 ∧ c12 ≥ 2
    · rw [← lift8_952_swap01 0 d x y z hxy hxz hyz true true true]
      rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz true true true]
      rw [← lift8_952_swap01 0 d y z x hyz (Ne.symm hxy) (Ne.symm hxz) true true true]
      have c02' : (if triTag952 z x 0 == 4 || triTag952 z x 0 == 6 then 1 else 0) +
                  (if triTag952 z x d == 4 || triTag952 z x d == 6 then 1 else 0) +
                  (if triTag952 z x (2 * d) == 4 || triTag952 z x (2 * d) == 6 then 1 else 0) ≥ 2 := by
        simp only [triTag952_swap01]; exact p02_12.1
      have c12' : (if triTag952 z y 0 == 4 || triTag952 z y 0 == 6 then 1 else 0) +
                  (if triTag952 z y d == 4 || triTag952 z y d == 6 then 1 else 0) +
                  (if triTag952 z y (2 * d) == 4 || triTag952 z y (2 * d) == 6 then 1 else 0) ≥ 2 := by
        simp only [triTag952_swap01]; exact p02_12.2
      by_cases hlt : y < x
      · exact lift8_disjoint_111_two_pairs d z y x hd (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hz0 hz1 hz2 hy0 hy1 hy2 hx0 hx1 hx2 hlt c12' c02'
      · rw [← lift8_952_swap12 0 d z y x (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) true true true]
        exact lift8_disjoint_111_two_pairs d z x y hd (Ne.symm hxz) (Ne.symm hyz) hxy hz0 hz1 hz2 hx0 hx1 hx2 hy0 hy1 hy2 (by omega) c02' c12'
    · -- At most 1 pair has count ≥ 2, so one pair has count = 3 and the other two sum to ≥ 2!
      by_cases e01 : c01 = 3
      · exact lift8_disjoint_111_3heavy d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2 e01
          (to_zh x y z (by dsimp only [c02, c12] at hge5; omega))
      by_cases e02 : c02 = 3
      · rw [← lift8_952_swap12 0 d x y z hxy hxz hyz true true true]
        have hzh := to_zh x z y (by
          have hsw : (if triTag952 z y 0 == 4 || triTag952 z y 0 == 6 then (1 : Nat) else 0) +
                     (if triTag952 z y d == 4 || triTag952 z y d == 6 then 1 else 0) +
                     (if triTag952 z y (2 * d) == 4 || triTag952 z y (2 * d) == 6 then 1 else 0) = c12 := by
            dsimp only [c12]; simp only [triTag952_swap01]
          rw [hsw]; dsimp only [c01] at hge5; omega)
        exact lift8_disjoint_111_3heavy d x z y hd hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2 e02 hzh
      · have e12 : c12 = 3 := by omega
        rw [← lift8_952_swap01 0 d x y z hxy hxz hyz true true true]
        rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz true true true]
        have hzh := to_zh y z x (by
          have s1 : (if triTag952 y x 0 == 4 || triTag952 y x 0 == 6 then (1 : Nat) else 0) +
                    (if triTag952 y x d == 4 || triTag952 y x d == 6 then 1 else 0) +
                    (if triTag952 y x (2 * d) == 4 || triTag952 y x (2 * d) == 6 then 1 else 0) = c01 := by
            dsimp only [c01]; simp only [triTag952_swap01]
          have s2 : (if triTag952 z x 0 == 4 || triTag952 z x 0 == 6 then (1 : Nat) else 0) +
                    (if triTag952 z x d == 4 || triTag952 z x d == 6 then 1 else 0) +
                    (if triTag952 z x (2 * d) == 4 || triTag952 z x (2 * d) == 6 then 1 else 0) = c02 := by
            dsimp only [c02]; simp only [triTag952_swap01]
          rw [s1, s2]; omega)
        exact lift8_disjoint_111_3heavy d y z x hd hyz (Ne.symm hxy) (Ne.symm hxz) hy0 hy1 hy2 hz0 hz1 hz2 hx0 hx1 hx2 e12 hzh

/-! ## Section 6. Unified Disjoint Non-`000` Theorem -/

theorem lift8_disjoint_not000 (d x y z : Int) (hd : 0 < d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ≠ 0) (hx1 : x ≠ d) (hx2 : x ≠ 2 * d)
    (hy0 : y ≠ 0) (hy1 : y ≠ d) (hy2 : y ≠ 2 * d)
    (hz0 : z ≠ 0) (hz1 : z ≠ d) (hz2 : z ≠ 2 * d)
    (b0 b1 b2 : Bool) (hnot : ¬ (b0 = false ∧ b1 = false ∧ b2 = false)) :
    0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  cases b0 <;> cases b1 <;> cases b2
  · exact False.elim (hnot ⟨rfl, rfl, rfl⟩)
  · -- 001 -> swap02 -> 100
    rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false false true]
    rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz false false true]
    rw [← lift8_952_swap01 0 d y z x hyz (Ne.symm hxy) (Ne.symm hxz) false true false]
    exact lift8_disjoint_100 d z y x hd (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hz0 hz1 hz2 hy0 hy1 hy2 hx0 hx1 hx2
  · -- 010 -> swap01 -> 100
    rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false true false]
    exact lift8_disjoint_100 d y x z hd (Ne.symm hxy) hyz hxz hy0 hy1 hy2 hx0 hx1 hx2 hz0 hz1 hz2
  · -- 011 -> swap01, swap12 -> 110
    rw [← lift8_952_swap01 0 d x y z hxy hxz hyz false true true]
    rw [← lift8_952_swap12 0 d y x z (Ne.symm hxy) hyz hxz true false true]
    exact lift8_disjoint_110 d y z x hyz (Ne.symm hxy) (Ne.symm hxz) hy0 hy1 hy2 hz0 hz1 hz2 hx0 hx1 hx2
  · -- 100
    exact lift8_disjoint_100 d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
  · -- 101 -> swap12 -> 110
    rw [← lift8_952_swap12 0 d x y z hxy hxz hyz true false true]
    exact lift8_disjoint_110 d x z y hxz hxy (Ne.symm hyz) hx0 hx1 hx2 hz0 hz1 hz2 hy0 hy1 hy2
  · -- 110
    exact lift8_disjoint_110 d x y z hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
  · -- 111
    exact lift8_disjoint_111 d x y z hd hxy hxz hyz hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2

end SA3AllN
