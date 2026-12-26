import SA3AllN.SA3Defs

/-!
# Pure-Kernel Certificate Checks for Overlaps 3, 2, and 1

Every finite check list in this file is constructed *inside Lean* directly from the
proven ratio-position lists (`posAll_504`, `pos1237AP_168`, `posLight_504`), with
kernel-checked deduplication soundness (`raw ⊆ clean ∪ excluded`) and pure-kernel
`decide` verification of `lift8AllNonneg`. Zero external lists, zero `native_decide`.
-/

namespace SA3AllN

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Section 1. Common `168`-Scaled List for `{0, 4, 5, 6}` (AP, 1:2, 1:3, 1:7) -/

/-- All 21 rational positions (scaled by `168`) where `triTag952 u v w ∈ {0, 4, 5, 6}`. -/
def pos1237AP_168 : List Int :=
  posAP_2.map (84 * ·) ++ pos12_168 ++ pos13_168 ++ pos17_168

theorem triTag952_in1237AP_imp_pos168 (u v w : Int)
    (h : triTag952 u v w = 0 ∨ triTag952 u v w = 4 ∨ triTag952 u v w = 5 ∨ triTag952 u v w = 6) :
    ∃ r ∈ pos1237AP_168, 168 * (w - u) = r * (v - u) := by
  rcases h with h0 | h4 | h5 | h6
  · rcases triTag952_eq0_imp_pos2 u v w h0 with ⟨r, hr, heq⟩
    have hm : 84 * r ∈ pos1237AP_168 := by
      unfold pos1237AP_168
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))))))
    exact ⟨84 * r, hm, by rw [Int.mul_assoc, ← heq]; omega⟩
  · rcases triTag952_eq4_imp_pos168 u v w h4 with ⟨r, hr, heq⟩
    have hm : r ∈ pos1237AP_168 := by
      unfold pos1237AP_168
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr)))))
    exact ⟨r, hm, heq⟩
  · rcases triTag952_eq5_imp_pos168 u v w h5 with ⟨r, hr, heq⟩
    have hm : r ∈ pos1237AP_168 := by
      unfold pos1237AP_168
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr)))
    exact ⟨r, hm, heq⟩
  · rcases triTag952_eq6_imp_pos168 u v w h6 with ⟨r, hr, heq⟩
    have hm : r ∈ pos1237AP_168 := by
      unfold pos1237AP_168
      exact List.mem_append.mpr (Or.inr hr)
    exact ⟨r, hm, heq⟩

/-- Helper to deduplicate an integer list while preserving membership. -/
def dedupInt : List Int → List Int
  | [] => []
  | x :: xs =>
    let rest := dedupInt xs
    if rest.contains x then rest else x :: rest

theorem mem_dedupInt_iff (x : Int) (L : List Int) : x ∈ dedupInt L ↔ x ∈ L := by
  induction L generalizing x with
  | nil => simp [dedupInt]
  | cons a as ih =>
    simp only [dedupInt, List.mem_cons]
    by_cases hc : (dedupInt as).contains a = true
    · simp only [hc, ↓reduceIte, ih]
      have ha : a ∈ as := (ih a).mp (List.contains_iff_mem.mp hc)
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | h'; exact ha; exact h'
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-! ## Section 2. Overlap 3 and Overlap 2 Kernel Checks -/

theorem ov3_lift8_ok : lift8AllNonneg 1 0 1 2 = true := by decide

/-- All `504`-scaled positions `W` where `w = (W/504) d` hits a non-generic triple with `{0, d, 2d}`. -/
def ov2Raw_504 : List Int :=
  posAll_504 ++ posAll_504.map (2 * ·) ++ posAll_504.map (504 + ·)

def ov2Clean_504 : List Int :=
  dedupInt (ov2Raw_504.filter (fun w => w != 0 && w != 504 && w != 1008))

theorem mem_ov2Clean_of_raw (W : Int) (hmem : W ∈ ov2Raw_504)
    (h0 : W ≠ 0) (h1 : W ≠ 504) (h2 : W ≠ 1008) : W ∈ ov2Clean_504 := by
  rw [ov2Clean_504, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2]

theorem ov2_01_all_ok :
    ov2Clean_504.all (fun W => lift8AllNonneg 504 0 504 W) = true := by decide

theorem ov2_02_all_ok :
    ov2Clean_504.all (fun W => lift8AllNonneg 504 0 1008 W) = true := by decide

/-! ## Section 3. Overlap 1 Pure-Tag Arithmetic Lemmas -/

/-- Coarse tag representative: collapses `{3, 7, 8, 9}` to `3` since `quadMinLB/quadMaxUB`
    depend only on membership in `{0, 4, 5, 6}`. -/
def coarseTag (f : Nat) : Nat :=
  if f == 0 || f == 4 || f == 5 || f == 6 then f else 3

theorem quadMinLB_coarse (f0 f1 f2 f3 : Nat) :
    quadMinLB f0 f1 f2 f3 = quadMinLB (coarseTag f0) (coarseTag f1) (coarseTag f2) (coarseTag f3) := by
  have h0 : ∀ c, (c == 0) = (coarseTag c == 0) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  have h4 : ∀ c, (c == 4) = (coarseTag c == 4) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  have h5 : ∀ c, (c == 5) = (coarseTag c == 5) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  unfold quadMinLB
  rw [h0 f0, h0 f1, h0 f2, h0 f3, h4 f0, h4 f1, h4 f2, h4 f3, h5 f0, h5 f1, h5 f2, h5 f3]

theorem quadMaxUB_coarse (f0 f1 f2 f3 : Nat) :
    quadMaxUB f0 f1 f2 f3 = quadMaxUB (coarseTag f0) (coarseTag f1) (coarseTag f2) (coarseTag f3) := by
  have h0 : ∀ c, (c == 0) = (coarseTag c == 0) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  have h4 : ∀ c, (c == 4) = (coarseTag c == 4) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  have h5 : ∀ c, (c == 5) = (coarseTag c == 5) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  have h6 : ∀ c, (c == 6) = (coarseTag c == 6) := by
    intro c; unfold coarseTag
    by_cases c0 : c = 0; · simp [c0]
    by_cases c4 : c = 4; · simp [c4]
    by_cases c5 : c = 5; · simp [c5]
    by_cases c6 : c = 6; · simp [c6]
    simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]
  unfold quadMaxUB
  rw [h0 f0, h0 f1, h0 f2, h0 f3, h4 f0, h4 f1, h4 f2, h4 f3,
      h5 f0, h5 f1, h5 f2, h5 f3, h6 f0, h6 f1, h6 f2, h6 f3]

def coarseLo (c : Nat) : Int := if c == 3 then 1140 else triW952 c
def coarseHi (c : Nat) : Int := if c == 3 then 1236 else triW952 c

theorem triW952_coarse_bounds (f : Nat)
    (hv : f = 0 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9) :
    coarseLo (coarseTag f) ≤ triW952 f ∧ triW952 f ≤ coarseHi (coarseTag f) := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def coarseTags : List Nat := [0, 3, 4, 5, 6]

theorem coarseTag_mem (f : Nat) : coarseTag f ∈ coarseTags := by
  unfold coarseTag coarseTags
  by_cases c0 : f = 0; · simp [c0]
  by_cases c4 : f = 4; · simp [c4]
  by_cases c5 : f = 5; · simp [c5]
  by_cases c6 : f = 6; · simp [c6]
  simp [beq_false_of_ne c0, beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6]

/-- Exact 8-mask lower-bound check for Overlap 1 Case 1a (`fx1 = fx2 = 3`, `fy1, fy2 ∉ {0,4,5,6}`). -/
def ov1Case1aCheck (cU c1 c2 : Nat) : Bool :=
  let q1l := quadMinLB cU 3 3 c1
  let q1h := quadMaxUB cU 3 3 c1
  let q2l := quadMinLB cU 3 3 c2
  let q2h := quadMaxUB cU 3 3 c2
  let tUl := coarseLo cU; let tUh := coarseHi cU
  let t1l := coarseLo c1; let t1h := coarseHi c1
  let t2l := coarseLo c2; let t2h := coarseHi c2
  (0 ≤ 18056 - 2 * tUh - 2472 - 2472 - t1h - t2h + q1l + q2l) &&
  (0 ≤ 2392 + 2 * tUl + 2472 + t1l + t2l - q1h - q2h) &&
  (0 ≤ 2392 + 2 * tUl + 2280 + t1l + t2l - q1h - q2h) &&
  (0 ≤ 11896 - 2 * tUh - t1h - t2h + q1l + q2l) &&
  (0 ≤ -4752 + tUl + 2472 + 2280 - q1h - q2h) &&
  (0 ≤ 5948 - tUh - 2472 + q1l + q2l) &&
  (0 ≤ tUl - q1h - q2h)

theorem ov1Case1aCheck_all :
    coarseTags.all (fun cU =>
      coarseTags.all (fun c1 =>
        coarseTags.all (fun c2 => ov1Case1aCheck cU c1 c2))) = true := by decide

/-- Exact 8-mask lower-bound check for Overlap 1 Case 1b (`fy1, fy2, fU, fxy1, fxy2 ∉ {0,4,5,6}`,
    and `(fx1, fx2)` satisfies `fx1 = 0 → fx2 ∈ {4, 6}` and `fx2 = 0 → fx1 ∈ {4, 6}`). -/
def ov1Case1bCheck (cx1 cx2 : Nat) : Bool :=
  if (cx1 == 0 && cx2 != 4 && cx2 != 6) || (cx2 == 0 && cx1 != 4 && cx1 != 6) then true
  else
    let q1l := quadMinLB 3 cx1 3 3
    let q1h := quadMaxUB 3 cx1 3 3
    let q2l := quadMinLB 3 cx2 3 3
    let q2h := quadMaxUB 3 cx2 3 3
    let tx1l := coarseLo cx1; let tx1h := coarseHi cx1
    let tx2l := coarseLo cx2; let tx2h := coarseHi cx2
    (0 ≤ 18056 - 2 * 1236 - tx1h - tx2h - 4 * 1236 + q1l + q2l) &&
    (0 ≤ 2392 + 2 * 1140 + tx1l + tx2l + 2 * 1140 - q1h - q2h) &&
    (0 ≤ 2392 + 2 * 1140 + 4 * 1140 - q1h - q2h) &&
    (0 ≤ 11896 - 4 * 1236 + q1l + q2l) &&
    (0 ≤ -4752 + 1140 + tx1l + tx2l + 2 * 1140 - q1h - q2h) &&
    (0 ≤ 5948 - 1236 - tx1h - tx2h + q1l + q2l) &&
    (0 ≤ 5948 - 3 * 1236 + q1l + q2l) &&
    (0 ≤ 1140 - q1h - q2h)

theorem ov1Case1bCheck_all :
    coarseTags.all (fun cx1 =>
      coarseTags.all (fun cx2 => ov1Case1bCheck cx1 cx2)) = true := by decide

/-! ## Section 4. Overlap 1 Case 1a Light-Light Finite Kernel Checks -/

/-- `504`-scaled light positions for `z = 0` (`e1 = 504, e2 = 1008`). -/
def ov1Light0Raw_504 : List Int :=
  posLight_504 ++ posLight_504.map (2 * ·)

def ov1Light0Clean_504 : List Int :=
  dedupInt (ov1Light0Raw_504.filter (fun w => w != 0 && w != 504 && w != 1008))

theorem mem_ov1Light0Clean (W : Int) (hmem : W ∈ ov1Light0Raw_504)
    (h0 : W ≠ 0) (h1 : W ≠ 504) (h2 : W ≠ 1008) : W ∈ ov1Light0Clean_504 := by
  rw [ov1Light0Clean_504, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2]

theorem ov1_light0_all_ok :
    ov1Light0Clean_504.all (fun X =>
      ov1Light0Clean_504.all (fun Y =>
        if X < Y then lift8AllNonneg 504 X Y 0 else true)) = true := by decide

/-- `504`-scaled light positions for `z = 1` (`e1 = 0, e2 = 1008`). -/
def ov1Light1Raw_504 : List Int :=
  posLight_504.map (504 - ·) ++ posLight_504.map (504 + ·)

def ov1Light1Clean_504 : List Int :=
  dedupInt (ov1Light1Raw_504.filter (fun w => w != 0 && w != 504 && w != 1008))

theorem mem_ov1Light1Clean (W : Int) (hmem : W ∈ ov1Light1Raw_504)
    (h0 : W ≠ 0) (h1 : W ≠ 504) (h2 : W ≠ 1008) : W ∈ ov1Light1Clean_504 := by
  rw [ov1Light1Clean_504, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2]

theorem ov1_light1_all_ok :
    ov1Light1Clean_504.all (fun X =>
      ov1Light1Clean_504.all (fun Y =>
        if X < Y && X < 504 then lift8AllNonneg 504 X Y 504 else true)) = true := by decide

/-! ## Section 5. Overlap 1 Case 1b Heavy-`x` Finite Kernel Checks -/

/-- `168`-scaled heavy positions `X` for `z = 0` (`e1 = 168, e2 = 336`). -/
def ov1Heavy0Raw_168 : List Int :=
  pos1237AP_168 ++ pos1237AP_168.map (2 * ·)

def ov1Heavy0Clean_168 : List Int :=
  dedupInt (ov1Heavy0Raw_168.filter (fun w => w != 0 && w != 168 && w != 336))

theorem mem_ov1Heavy0Clean (X : Int) (hmem : X ∈ ov1Heavy0Raw_168)
    (h0 : X ≠ 0) (h1 : X ≠ 168) (h2 : X ≠ 336) : X ∈ ov1Heavy0Clean_168 := by
  rw [ov1Heavy0Clean_168, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2]

/-- Verify that every `X ∈ ov1Heavy0Clean_168` EXCEPT `84` (`1/2`) and `672` (`4`) satisfies
    the non-bad `(fx1, fx2)` condition (`fx1 = 0 → fx2 ∈ {4,6}` and `fx2 = 0 → fx1 ∈ {4,6}`)! -/
theorem ov1Heavy0_nonExc_good :
    ov1Heavy0Clean_168.all (fun X =>
      if X == 84 || X == 672 then true
      else
        let fx1 := triTag952 X 0 168
        let fx2 := triTag952 X 0 336
        !((fx1 == 0 && fx2 != 4 && fx2 != 6) || (fx2 == 0 && fx1 != 4 && fx1 != 6))) = true := by decide

/-- Given `X` (scaled by `168`, for `z = 0`), generate ALL deduplicated `28224`-scaled (`168*168`)
    candidate `Y` values where `y` hits `{0, 4, 5, 6}` on any of `(0,1), (0,2), (x,0), (x,1), (x,2)`. -/
def ov1Heavy0YRaw (X : Int) : List Int :=
  pos1237AP_168.map (168 * ·) ++
  pos1237AP_168.map (336 * ·) ++
  pos1237AP_168.map (fun r => r * X) ++
  pos1237AP_168.map (fun r => (168 - r) * X + 168 * r) ++
  pos1237AP_168.map (fun r => (168 - r) * X + 336 * r)

def ov1Heavy0YClean (X : Int) : List Int :=
  dedupInt ((ov1Heavy0YRaw X).filter (fun Y => Y != 0 && Y != 28224 && Y != 56448 && Y != 168 * X))

theorem mem_ov1Heavy0YClean (X Y : Int) (hmem : Y ∈ ov1Heavy0YRaw X)
    (h0 : Y ≠ 0) (h1 : Y ≠ 28224) (h2 : Y ≠ 56448) (hx : Y ≠ 168 * X) :
    Y ∈ ov1Heavy0YClean X := by
  rw [ov1Heavy0YClean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx]

/-- Chunk `ov1Heavy0Clean_168` (`30` elements) into 3 chunks of 10 for fast kernel `decide`. -/
def ov1Heavy0_c0 : List Int := ov1Heavy0Clean_168.take 10
def ov1Heavy0_c1 : List Int := (ov1Heavy0Clean_168.drop 10).take 10
def ov1Heavy0_c2 : List Int := ov1Heavy0Clean_168.drop 20

theorem ov1Heavy0_chunks_cover :
    ov1Heavy0Clean_168 = ov1Heavy0_c0 ++ ov1Heavy0_c1 ++ ov1Heavy0_c2 := by decide

theorem ov1_heavy0_c0_ok :
    ov1Heavy0_c0.all (fun X =>
      (ov1Heavy0YClean X).all (fun Y => lift8AllNonneg 28224 (168 * X) Y 0)) = true := by decide

theorem ov1_heavy0_c1_ok :
    ov1Heavy0_c1.all (fun X =>
      (ov1Heavy0YClean X).all (fun Y => lift8AllNonneg 28224 (168 * X) Y 0)) = true := by decide

theorem ov1_heavy0_c2_ok :
    ov1Heavy0_c2.all (fun X =>
      (ov1Heavy0YClean X).all (fun Y => lift8AllNonneg 28224 (168 * X) Y 0)) = true := by decide

theorem ov1_heavy0_all_ok (X : Int) (hX : X ∈ ov1Heavy0Clean_168)
    (Y : Int) (hY : Y ∈ ov1Heavy0YClean X) :
    lift8AllNonneg 28224 (168 * X) Y 0 = true := by
  rw [ov1Heavy0_chunks_cover] at hX
  simp only [List.mem_append] at hX
  rcases hX with (h0 | h1) | h2
  · exact List.all_eq_true.mp (List.all_eq_true.mp ov1_heavy0_c0_ok X h0) Y hY
  · exact List.all_eq_true.mp (List.all_eq_true.mp ov1_heavy0_c1_ok X h1) Y hY
  · exact List.all_eq_true.mp (List.all_eq_true.mp ov1_heavy0_c2_ok X h2) Y hY

/-- Extra light-`y` check for the two exceptions `X = 84` (`x = d/2`) and `X = 672` (`x = 4d`)
    when `z = 0`, scaled by `1008` (so `x = 504` or `4032`, and `y` hits `posLight_504` on
    `(0, 1), (0, 2), (0, x)`!). -/
def ov1ExcYRaw (X2 : Int) : List Int :=
  posLight_504.map (2 * ·) ++
  posLight_504.map (4 * ·) ++
  posLight_504.map (fun r => if X2 == 504 then r else 8 * r)

def ov1ExcYClean (X2 : Int) : List Int :=
  dedupInt ((ov1ExcYRaw X2).filter (fun Y => Y != 0 && Y != 1008 && Y != 2016 && Y != X2))

theorem mem_ov1ExcYClean (X2 Y : Int) (hmem : Y ∈ ov1ExcYRaw X2)
    (h0 : Y ≠ 0) (h1 : Y ≠ 1008) (h2 : Y ≠ 2016) (hx : Y ≠ X2) :
    Y ∈ ov1ExcYClean X2 := by
  rw [ov1ExcYClean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx]

theorem ov1_exc_half_ok :
    (ov1ExcYClean 504).all (fun Y => lift8AllNonneg 1008 504 Y 0) = true := by decide

theorem ov1_exc_four_ok :
    (ov1ExcYClean 4032).all (fun Y => lift8AllNonneg 1008 4032 Y 0) = true := by decide

/-- `168`-scaled heavy positions `X < 168` for `z = 1` (`e1 = 0, e2 = 336`, using reflection `u ↦ 2d - u`). -/
def ov1Heavy1Raw_168 : List Int :=
  pos1237AP_168.map (168 - ·) ++ pos1237AP_168.map (168 + ·)

def ov1Heavy1Clean_168 : List Int :=
  dedupInt (ov1Heavy1Raw_168.filter (fun w => w < 168 && w != 0))

theorem mem_ov1Heavy1Clean (X : Int) (hmem : X ∈ ov1Heavy1Raw_168)
    (hlt : X < 168) (h0 : X ≠ 0) : X ∈ ov1Heavy1Clean_168 := by
  rw [ov1Heavy1Clean_168, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, hlt, h0]

/-- Every `X ∈ ov1Heavy1Clean_168` satisfies the non-bad `(fx1, fx2)` condition! -/
theorem ov1Heavy1_all_good :
    ov1Heavy1Clean_168.all (fun X =>
      let fx1 := triTag952 X 168 0
      let fx2 := triTag952 X 168 336
      !((fx1 == 0 && fx2 != 4 && fx2 != 6) || (fx2 == 0 && fx1 != 4 && fx1 != 6))) = true := by decide

/-- Given `X` (`168`-scaled, for `z = 1`), generate ALL deduplicated `28224`-scaled candidate `Y`
    values where `y` hits `{0, 4, 5, 6}` on `(1,0), (1,2), (1,x), (x,0), (x,2)`. -/
def ov1Heavy1YRaw (X : Int) : List Int :=
  pos1237AP_168.map (fun r => 28224 - 168 * r) ++
  pos1237AP_168.map (fun r => 28224 + 168 * r) ++
  pos1237AP_168.map (fun r => 28224 + r * (X - 168)) ++
  pos1237AP_168.map (fun r => (168 - r) * X) ++
  pos1237AP_168.map (fun r => (168 - r) * X + 336 * r)

def ov1Heavy1YClean (X : Int) : List Int :=
  dedupInt ((ov1Heavy1YRaw X).filter (fun Y => Y != 0 && Y != 28224 && Y != 56448 && Y != 168 * X))

theorem mem_ov1Heavy1YClean (X Y : Int) (hmem : Y ∈ ov1Heavy1YRaw X)
    (h0 : Y ≠ 0) (h1 : Y ≠ 28224) (h2 : Y ≠ 56448) (hx : Y ≠ 168 * X) :
    Y ∈ ov1Heavy1YClean X := by
  rw [ov1Heavy1YClean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx]

def ov1Heavy1_c0 : List Int := ov1Heavy1Clean_168.take 8
def ov1Heavy1_c1 : List Int := ov1Heavy1Clean_168.drop 8

theorem ov1Heavy1_chunks_cover :
    ov1Heavy1Clean_168 = ov1Heavy1_c0 ++ ov1Heavy1_c1 := by decide

theorem ov1_heavy1_c0_ok :
    ov1Heavy1_c0.all (fun X =>
      (ov1Heavy1YClean X).all (fun Y => lift8AllNonneg 28224 (168 * X) Y 28224)) = true := by decide

theorem ov1_heavy1_c1_ok :
    ov1Heavy1_c1.all (fun X =>
      (ov1Heavy1YClean X).all (fun Y => lift8AllNonneg 28224 (168 * X) Y 28224)) = true := by decide

theorem ov1_heavy1_all_ok (X : Int) (hX : X ∈ ov1Heavy1Clean_168)
    (Y : Int) (hY : Y ∈ ov1Heavy1YClean X) :
    lift8AllNonneg 28224 (168 * X) Y 28224 = true := by
  rw [ov1Heavy1_chunks_cover] at hX
  simp only [List.mem_append] at hX
  rcases hX with h0 | h1
  · exact List.all_eq_true.mp (List.all_eq_true.mp ov1_heavy1_c0_ok X h0) Y hY
  · exact List.all_eq_true.mp (List.all_eq_true.mp ov1_heavy1_c1_ok X h1) Y hY

end SA3AllN
