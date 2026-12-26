import SA3AllN.Overlap321

/-!
# Pure-Kernel Certificate Checks for Disjoint Easy Masks (`100/010/001`) and Mask `111`

Constructs exact rational pair lists directly inside Lean from `posAP_2`, `posHeavy_168`,
and `pos1237_168`, proves kernel-checked deduplication/reduction soundness via cross-multiplication
(`eq_of_scaled_rat`), and checks all finite configurations for Masks `100` (`≤ 168` points) and
`111` (`pairs_2heavy` + `pairs_3heavy`) purely inside Lean's kernel via `decide`.
-/

namespace SA3AllN

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Section 1. Position List Lemmas for `{4, 6}` and `{4, 5, 6}` -/

theorem triTag952_inHeavy_imp_pos168 (u v w : Int)
    (h : triTag952 u v w = 4 ∨ triTag952 u v w = 6) :
    ∃ r ∈ posHeavy_168, 168 * (w - u) = r * (v - u) := by
  rcases h with h4 | h6
  · rcases triTag952_eq4_imp_pos168 u v w h4 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
  · rcases triTag952_eq6_imp_pos168 u v w h6 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩

theorem triTag952_in1237_imp_pos168 (u v w : Int)
    (h : triTag952 u v w = 4 ∨ triTag952 u v w = 5 ∨ triTag952 u v w = 6) :
    ∃ r ∈ pos1237_168, 168 * (w - u) = r * (v - u) := by
  rcases h with h4 | h5 | h6
  · rcases triTag952_eq4_imp_pos168 u v w h4 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hr))), heq⟩
  · rcases triTag952_eq5_imp_pos168 u v w h5 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr))), heq⟩
  · rcases triTag952_eq6_imp_pos168 u v w h6 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩

/-! ## Section 2. Universal Rational Pair Solver & Reduced Deduplication -/

/-- Raw exact rational pairs `(D, U, V)` (with `D > 0`) arising from hitting two distinct
    edges `e1 < e2` in `{0, 1, 2}` at `S`-scaled positions `r1, r2 ∈ P`. -/
def pairsRawFromPos (S : Int) (P : List Int) : List (Int × Int × Int) :=
  ([(0, 1), (0, 2), (1, 2)] : List (Int × Int)).flatMap fun (e1, e2) =>
    P.flatMap fun r1 =>
      P.filterMap fun r2 =>
        if r1 == r2 then none
        else
          let D := r2 - r1
          let U := r2 * e1 - r1 * e2
          let V := (r2 - S) * e1 - (r1 - S) * e2
          if D < 0 then some (-D, -U, -V) else some (D, U, V)

/-- Reduce `(D, U, V)` to canonical positive-denominator unordered form `(D', min, max)`. -/
def normUnorderedPair (t : Int × Int × Int) : Int × Int × Int :=
  let (D, U, V) := t
  let (D, U, V) := if D < 0 then (-D, -U, -V) else (D, U, V)
  let (U, V) := if U ≤ V then (U, V) else (V, U)
  let g := Nat.gcd D.natAbs (Nat.gcd U.natAbs V.natAbs)
  let gi : Int := if g == 0 then 1 else (g : Int)
  (D / gi, U / gi, V / gi)

def dedupTriples : List (Int × Int × Int) → List (Int × Int × Int)
  | [] => []
  | x :: xs =>
    let rest := dedupTriples xs
    if rest.contains x then rest else x :: rest

/-- Deduplicated reduced unordered disjoint pairs `(D, U, V)` (`0 < D, U < V, U,V ∉ {0,D,2D}`). -/
def cleanUnorderedPairs (raw : List (Int × Int × Int)) : List (Int × Int × Int) :=
  let valid := raw.filter (fun (D, U, V) =>
    0 < D && U != 0 && U != D && U != 2 * D && V != 0 && V != D && V != 2 * D && U != V)
  dedupTriples (valid.map normUnorderedPair)

/-- Soundness bridge: cross-multiplication transfers `(D, U, V)` to any reduced `(D', U', V')`! -/
theorem eq_of_scaled_rat (D U V D' U' V' d u v : Int)
    (hD : 0 < D) (h1 : D * u = U * d) (h2 : D * v = V * d)
    (hmU : D * U' = D' * U) (hmV : D * V' = D' * V) :
    D' * u = U' * d ∧ D' * v = V' * d := by
  constructor
  · have hmul : D * (D' * u - U' * d) = 0 := by
      rw [Int.mul_sub]
      have s1 : D * (D' * u) = D' * (D * u) := by ac_rfl
      have s2 : D * (U' * d) = (D * U') * d := by ac_rfl
      rw [s1, h1, s2, hmU]; have s3 : D' * (U * d) = D' * U * d := by ac_rfl
      rw [s3]; omega
    exact (Int.mul_eq_zero.mp hmul).elim (by omega) (by omega)
  · have hmul : D * (D' * v - V' * d) = 0 := by
      rw [Int.mul_sub]
      have s1 : D * (D' * v) = D' * (D * v) := by ac_rfl
      have s2 : D * (V' * d) = (D * V') * d := by ac_rfl
      rw [s1, h2, s2, hmV]; have s3 : D' * (V * d) = D' * V * d := by ac_rfl
      rw [s3]; omega
    exact (Int.mul_eq_zero.mp hmul).elim (by omega) (by omega)

/-- Algebraic solver: if `(u, v)` (`u ≠ v`) hits `S`-scaled positions `r1, r2 ∈ P` on two
    distinct edges `e1_c < e2_c` in `{0, 1, 2}`, then `(u, v)` satisfies a raw pair in
    `pairsRawFromPos S P`! -/
theorem solve_two_pos_mem_raw (S d u v e1c e2c r1 r2 : Int) (P : List Int)
    (hS : 0 < S) (hd : 0 < d) (he : e1c < e2c)
    (he_mem : (e1c, e2c) ∈ ([(0, 1), (0, 2), (1, 2)] : List (Int × Int)))
    (hr1 : r1 ∈ P) (hr2 : r2 ∈ P)
    (h1 : S * (e1c * d - u) = r1 * (v - u))
    (h2 : S * (e2c * d - u) = r2 * (v - u)) :
    ∃ t ∈ pairsRawFromPos S P, 0 < t.1 ∧ t.1 * u = t.2.1 * d ∧ t.1 * v = t.2.2 * d := by
  have hne : r1 ≠ r2 := by
    intro h; subst h
    have : S * ((e2c - e1c) * d) = 0 := by
      rw [Int.sub_mul, Int.mul_sub]
      have : S * (e2c * d) - S * (e1c * d) = S * (e2c * d - u) - S * (e1c * d - u) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega
    have hpos : 0 < S * ((e2c - e1c) * d) := Int.mul_pos hS (Int.mul_pos (by omega) hd)
    omega
  -- Derive (r2 - r1) * u = (r2 * e1c - r1 * e2c) * d
  have hu_eq : (r2 - r1) * u = (r2 * e1c - r1 * e2c) * d := by
    have hmul : S * ((r2 - r1) * u - (r2 * e1c - r1 * e2c) * d) = 0 := by
      have c1 : r2 * (S * (e1c * d - u)) - r1 * (S * (e2c * d - u)) = 0 := by
        rw [h1, h2]
        have : r2 * (r1 * (v - u)) = r1 * (r2 * (v - u)) := by ac_rfl
        omega
      have c2 : S * ((r2 - r1) * u - (r2 * e1c - r1 * e2c) * d) =
                -(r2 * (S * (e1c * d - u)) - r1 * (S * (e2c * d - u))) := by
        simp only [Int.mul_sub, Int.sub_mul]
        have s1 : S * (r2 * u) = r2 * (S * u) := by ac_rfl
        have s2 : S * (r1 * u) = r1 * (S * u) := by ac_rfl
        have s3 : S * (r2 * e1c * d) = r2 * (S * (e1c * d)) := by ac_rfl
        have s4 : S * (r1 * e2c * d) = r1 * (S * (e2c * d)) := by ac_rfl
        rw [s1, s2, s3, s4]; omega
      omega
    exact (Int.mul_eq_zero.mp hmul).elim (by omega) (by omega)
  -- Derive (r2 - r1) * v = ((r2 - S) * e1c - (r1 - S) * e2c) * d
  have hv_eq : (r2 - r1) * v = ((r2 - S) * e1c - (r1 - S) * e2c) * d := by
    have hdiff : (r2 - r1) * (v - u) = S * ((e2c - e1c) * d) := by
      rw [Int.sub_mul, ← h2, ← h1, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
    rw [Int.mul_sub] at hdiff
    have hexp : ((r2 - S) * e1c - (r1 - S) * e2c) * d =
                (r2 * e1c - r1 * e2c) * d + S * ((e2c - e1c) * d) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have s1 : S * e1c * d = S * (e1c * d) := by ac_rfl
      have s2 : S * e2c * d = S * (e2c * d) := by ac_rfl
      rw [s1, s2]; omega
    omega
  -- Show the resulting tuple is in `pairsRawFromPos S P`
  have hmem_raw : (if r2 - r1 < 0 then (-(r2 - r1), -(r2 * e1c - r1 * e2c), -((r2 - S) * e1c - (r1 - S) * e2c))
                   else (r2 - r1, r2 * e1c - r1 * e2c, (r2 - S) * e1c - (r1 - S) * e2c)) ∈ pairsRawFromPos S P := by
    unfold pairsRawFromPos
    rw [List.mem_flatMap]
    refine ⟨(e1c, e2c), he_mem, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨r1, hr1, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨r2, hr2, ?_⟩
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  refine ⟨_, hmem_raw, ?_⟩
  by_cases hlt : r2 - r1 < 0
  · simp only [hlt, ↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Int.neg_mul, Int.neg_mul, hu_eq]
    · rw [Int.neg_mul, Int.neg_mul, hv_eq]
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, hu_eq, hv_eq⟩

/-! ## Section 3. Mask `100` (`pairs2AP`) Kernel Certificates -/

def pairs2APRaw : List (Int × Int × Int) := pairsRawFromPos 2 posAP_2
def pairs2APClean : List (Int × Int × Int) := cleanUnorderedPairs pairs2APRaw
def pairs2APOriented : List (Int × Int × Int) :=
  pairs2APClean ++ pairs2APClean.map (fun (D, U, V) => (D, V, U))

theorem pairs2AP_raw_sound :
    pairs2APRaw.all (fun (D, U, V) =>
      if D ≤ 0 || U == 0 || U == D || U == 2 * D || V == 0 || V == D || V == 2 * D || U == V then true
      else pairs2APClean.any (fun (D', U', V') =>
        0 < D' && ((D * U' == D' * U && D * V' == D' * V) || (D * U' == D' * V && D * V' == D' * U)))) = true := by
  decide

/-- For an oriented pair `(D, X, Y)` (with `D * x = X * d`, `D * y = Y * d`), generate all
    `(2 * D)`-scaled candidate `Z` values where `z` forms an AP (`posAP_2`) with
    `(x, y), (x, 0), (x, d), (x, 2d)`. -/
def mask100ZRaw (D X Y : Int) : List Int :=
  posAP_2.map (fun r => (2 - r) * X + r * Y) ++
  posAP_2.map (fun r => (2 - r) * X) ++
  posAP_2.map (fun r => (2 - r) * X + r * D) ++
  posAP_2.map (fun r => (2 - r) * X + 2 * r * D)

def mask100ZClean (D X Y : Int) : List Int :=
  dedupInt ((mask100ZRaw D X Y).filter (fun Z =>
    Z != 0 && Z != 2 * D && Z != 4 * D && Z != 2 * X && Z != 2 * Y))

theorem mem_mask100ZClean (D X Y Z : Int) (hmem : Z ∈ mask100ZRaw D X Y)
    (h0 : Z ≠ 0) (h1 : Z ≠ 2 * D) (h2 : Z ≠ 4 * D) (hx : Z ≠ 2 * X) (hy : Z ≠ 2 * Y) :
    Z ∈ mask100ZClean D X Y := by
  rw [mask100ZClean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx, hy]

theorem mask100_finite_ok :
    pairs2APOriented.all (fun (D, X, Y) =>
      (mask100ZClean D X Y).all (fun Z =>
        lift8AllNonneg (2 * D) (2 * X) (2 * Y) Z)) = true := by decide

/-! ## Section 4. Mask `111` (`pairs2Heavy` & `pairs3Heavy`) Kernel Certificates -/

def pairs2HeavyRaw : List (Int × Int × Int) := pairsRawFromPos 168 posHeavy_168
def pairs2HeavyClean : List (Int × Int × Int) := cleanUnorderedPairs pairs2HeavyRaw
def pairs2HeavyOriented : List (Int × Int × Int) :=
  pairs2HeavyClean ++ pairs2HeavyClean.map (fun (D, U, V) => (D, V, U))

theorem pairs2Heavy_raw_sound :
    pairs2HeavyRaw.all (fun (D, U, V) =>
      if D ≤ 0 || U == 0 || U == D || U == 2 * D || V == 0 || V == D || V == 2 * D || U == V then true
      else pairs2HeavyClean.any (fun (D', U', V') =>
        0 < D' && ((D * U' == D' * U && D * V' == D' * V) || (D * U' == D' * V && D * V' == D' * U)))) = true := by
  decide

/-- Every pair in `pairs2HeavyClean` has `0 < D`! -/
theorem pairs2HeavyClean_pos :
    pairs2HeavyClean.all (fun (D, _, _) => decide (0 < D)) = true := by decide

/-- Exact characterization of `pairs_3heavy`: among all `190` pairs in `pairs2HeavyClean`,
    the ONLY pairs with all 3 cross-triples `(u, v, e)` in `{4, 6}` are `(5, 2, 3)` and `(5, 7, 8)`! -/
theorem pairs3Heavy_char :
    pairs2HeavyClean.all (fun (D, U, V) =>
      let h0 := triTag952 U V 0 == 4 || triTag952 U V 0 == 6
      let h1 := triTag952 U V D == 4 || triTag952 U V D == 6
      let h2 := triTag952 U V (2 * D) == 4 || triTag952 U V (2 * D) == 6
      if h0 && h1 && h2 then (D == 5 && U == 2 && V == 3) || (D == 5 && U == 7 && V == 8)
      else true) = true := by decide

/-- All `pairs2HeavyOriented` sharing `x` (`D1 * U2 = D2 * U1`) with `y < z` (`D2 * V1 < D1 * V2`)
    satisfy `lift8AllNonneg`! Chunked into 2 halves for fast pure-kernel `decide`. -/
def pairs2HeavyOri_c0 : List (Int × Int × Int) := pairs2HeavyOriented.take 190
def pairs2HeavyOri_c1 : List (Int × Int × Int) := pairs2HeavyOriented.drop 190

theorem pairs2HeavyOri_chunks_cover :
    pairs2HeavyOriented = pairs2HeavyOri_c0 ++ pairs2HeavyOri_c1 := by decide

theorem mask111_2heavy_c0_ok :
    pairs2HeavyOri_c0.all (fun (D1, U1, V1) =>
      pairs2HeavyOriented.all (fun (D2, U2, V2) =>
        if D1 * U2 == D2 * U1 && D2 * V1 < D1 * V2 then
          lift8AllNonneg (D1 * D2) (D2 * U1) (D2 * V1) (D1 * V2)
        else true)) = true := by decide

theorem mask111_2heavy_c1_ok :
    pairs2HeavyOri_c1.all (fun (D1, U1, V1) =>
      pairs2HeavyOriented.all (fun (D2, U2, V2) =>
        if D1 * U2 == D2 * U1 && D2 * V1 < D1 * V2 then
          lift8AllNonneg (D1 * D2) (D2 * U1) (D2 * V1) (D1 * V2)
        else true)) = true := by decide

theorem mask111_2heavy_all_ok (p1 p2 : Int × Int × Int)
    (hp1 : p1 ∈ pairs2HeavyOriented) (hp2 : p2 ∈ pairs2HeavyOriented)
    (hsh : p1.1 * p2.2.1 = p2.1 * p1.2.1) (hlt : p2.1 * p1.2.2 < p1.1 * p2.2.2) :
    lift8AllNonneg (p1.1 * p2.1) (p2.1 * p1.2.1) (p2.1 * p1.2.2) (p1.1 * p2.2.2) = true := by
  rw [pairs2HeavyOri_chunks_cover] at hp1
  rcases List.mem_append.mp hp1 with h0 | h1
  · have h := List.all_eq_true.mp (List.all_eq_true.mp mask111_2heavy_c0_ok p1 h0) p2 hp2
    rcases p1 with ⟨D1, U1, V1⟩; rcases p2 with ⟨D2, U2, V2⟩
    dsimp only at hsh hlt h ⊢
    simp only [hsh, beq_self_eq_true, hlt, decide_true, Bool.and_self, ↓reduceIte] at h
    exact h
  · have h := List.all_eq_true.mp (List.all_eq_true.mp mask111_2heavy_c1_ok p1 h1) p2 hp2
    rcases p1 with ⟨D1, U1, V1⟩; rcases p2 with ⟨D2, U2, V2⟩
    dsimp only at hsh hlt h ⊢
    simp only [hsh, beq_self_eq_true, hlt, decide_true, Bool.and_self, ↓reduceIte] at h
    exact h

/-- For the unique-up-to-reflection `pairs_3heavy` pair `(5, 2, 3)` (`x = 2d/5, y = 3d/5`),
    generate all `840`-scaled (`5 * 168`) candidate `Z` values where `z` hits `{4, 6}` on any of
    `(x,0), (x,d), (x,2d), (y,0), (y,d), (y,2d)`! -/
def mask111_3heavyZRaw : List Int :=
  posHeavy_168.map (fun r => (168 - r) * 2) ++
  posHeavy_168.map (fun r => (168 - r) * 2 + 5 * r) ++
  posHeavy_168.map (fun r => (168 - r) * 2 + 10 * r) ++
  posHeavy_168.map (fun r => (168 - r) * 3) ++
  posHeavy_168.map (fun r => (168 - r) * 3 + 5 * r) ++
  posHeavy_168.map (fun r => (168 - r) * 3 + 10 * r)

def mask111_3heavyZClean : List Int :=
  dedupInt (mask111_3heavyZRaw.filter (fun Z =>
    Z != 0 && Z != 840 && Z != 1680 && Z != 336 && Z != 504))

theorem mem_mask111_3heavyZClean (Z : Int) (hmem : Z ∈ mask111_3heavyZRaw)
    (h0 : Z ≠ 0) (h1 : Z ≠ 840) (h2 : Z ≠ 1680) (hx : Z ≠ 336) (hy : Z ≠ 504) :
    Z ∈ mask111_3heavyZClean := by
  rw [mask111_3heavyZClean, mem_dedupInt_iff, List.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [bne_iff_ne, h0, h1, h2, hx, hy]

theorem mask111_3heavy_ok :
    mask111_3heavyZClean.all (fun Z => lift8AllNonneg 840 336 504 Z) = true := by decide

end SA3AllN
