module

/-!
# Round-3 Sherali-Adams (`SA_3(H_3(N))`) Definitions and Exact `952/2475` Pseudo-Distribution

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` definitions matching verbatim
the `SARoundFeasible` / `SARoundSymFeasible` specification of `SA3Record.SA3Defs`, together
with the exact integer-scaled (`D = 49500`, `a = 19040`, `b = 5948`) affine-invariant
6-ratio pseudo-distribution `y952` achieving singleton density `952 / 2475` for EVERY `N ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SA3AllN

/-! ## Section 1. Verbatim Sherali-Adams Feasibility Specification -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

/-- Inclusion-exclusion Sherali-Adams atom `E[∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)]`. -/
def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

/-- Multiply an atom by `x_e` using Boolean idempotence `x_e^2 = x_e`, `x_e(1 - x_e) = 0`. -/
def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

/-- Full Round-`r` Sherali-Adams LP relaxation of the `k`-AP hypergraph `H_k(N)` scaled by `D > 0`. -/
structure SARoundFeasible (k r N D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  y_empty : y [] = (D : Int)
  atom_nonneg : ∀ I J : List Nat, I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r + 1 → 0 ≤ saAtom y I J
  ap_lift_nonneg : ∀ (a d : Nat) (I J : List Nat),
    0 < d → a + (k - 1) * d < N →
    I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom y I J - sumR k (fun t => saAtomMulX y I J (a + t * d))

/-- Full Round-`r` Sherali-Adams feasibility with set-membership permutation invariance. -/
structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

/-! ## Section 2. Canonical Sorted Deduplication (Permutation Invariance) -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

/-! ## Section 3. Exact `952 / 2475` (`D = 49500`) Pseudo-Distribution (`y952`) -/

def D952 : Nat := 49500
def W_unit : Int := 49500
def W_single : Int := 19040
def W_pair : Int := 5948

/-- Triple ratio classification from positive gaps `(p, q)`:
    - `0`: 3-AP (`p = q`, moment `0`)
    - `3`: generic non-AP triple (`1236`)
    - `4`: `1:2` (`2376`)
    - `5`: `1:3` (`1408`)
    - `6`: `1:7` (`1936`)
    - `7`: `1:6` (`1172`)
    - `8`: `3:4` (`1172`)
    - `9`: `2:7` (`1140`) -/
def triTagGaps (p q : Nat) : Nat :=
  if p == q then 0
  else if 2 * p == q || p == 2 * q then 4
  else if 3 * p == q || p == 3 * q then 5
  else if 7 * p == q || p == 7 * q then 6
  else if 6 * p == q || p == 6 * q then 7
  else if 4 * p == 3 * q || 3 * p == 4 * q then 8
  else if 7 * p == 2 * q || 2 * p == 7 * q then 9
  else 3

def triW952 : Nat → Int
  | 0 => 0
  | 3 => 1236
  | 4 => 2376
  | 5 => 1408
  | 6 => 1936
  | 7 => 1172
  | 8 => 1172
  | 9 => 1140
  | _ => 0

/-- Exact `d_{i,j,k}` table from `refined.mjs` for AP-free non-exceptional quadruples. -/
def quadDTab952 (i j k : Nat) : Int :=
  match i, j, k with
  | 2, 0, 0 => 872
  | 2, 1, 0 => 968
  | 1, 2, 0 => 364
  | 1, 1, 0 => 364
  | 2, 2, 0 => 1320
  | 1, 0, 1 => 672
  | 0, 2, 0 => 88
  | 0, 1, 1 => 88
  | 0, 0, 2 => 968
  | 1, 0, 0 => 364
  | 0, 1, 0 => 88
  | 0, 0, 1 => 88
  | 0, 0, 0 => 88
  | _, _, _ => 0

/-- Exact quadruple weight from strictly increasing sites `x0 < x1 < x2 < x3` via positive gaps `(p, q, r)`. -/
def quadW952Gaps (p q r : Nat) : Int :=
  let f0 := triTagGaps p q
  let f1 := triTagGaps p (q + r)
  let f2 := triTagGaps (p + q) r
  let f3 := triTagGaps q r
  if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 then 0
  else
    let i := (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0)
    let j := (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
             (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0)
    let k := (if f0 == 6 then 1 else 0) + (if f1 == 6 then 1 else 0) +
             (if f2 == 6 then 1 else 0) + (if f3 == 6 then 1 else 0)
    let nonGen := (if f0 != 3 then 1 else 0) + (if f1 != 3 then 1 else 0) +
                  (if f2 != 3 then 1 else 0) + (if f3 != 3 then 1 else 0)
    if i == 1 && nonGen == 1 then 212
    else
      let a := if p ≤ r then p else r
      let c := if p ≤ r then r else p
      if q == 3 * a && c == 2 * a then 88
      else if a == 2 * q && c == 5 * q then 88
      else if q == 2 * a && 2 * c == 3 * a then 572
      else if a == 2 * q && c == 6 * q then 568
      else if q == 2 * a && c == 4 * a then 808
      else if q == 2 * a && c == 6 * a then 1024
      else if a == 3 * q && c == 8 * q then 212
      else quadDTab952 i j k

def y952Sorted : List Nat → Int
  | [] => W_unit
  | [_] => W_single
  | [_, _] => W_pair
  | [x0, x1, x2] => triW952 (triTagGaps (x1 - x0) (x2 - x1))
  | [x0, x1, x2, x3] => quadW952Gaps (x1 - x0) (x2 - x1) (x3 - x2)
  | _ => 0

/-- The `952/2475` (`D = 49500`, `a = 19040`) Round-3 Sherali-Adams pseudo-distribution. -/
def y952 (L : List Nat) : Int :=
  y952Sorted (sortDedup L)

/-! ## Section 4. Integer-Coordinate Triple/Quadruple Evaluators and `lift8_952` -/

def sort3Int (a b c : Int) : Int × Int × Int :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

def sort4Int (a b c d : Int) : Int × Int × Int × Int :=
  let t := sort3Int a b c
  if d ≤ t.1 then (d, t.1, t.2.1, t.2.2)
  else if d ≤ t.2.1 then (t.1, d, t.2.1, t.2.2)
  else if d ≤ t.2.2 then (t.1, t.2.1, d, t.2.2)
  else (t.1, t.2.1, t.2.2, d)

/-- Triple tag on any three distinct integers (invariant under all permutations and affine maps). -/
def triTag952 (a b c : Int) : Nat :=
  let (u, v, w) := sort3Int a b c
  triTagGaps (v - u).natAbs (w - v).natAbs

/-- Quadruple weight on any four distinct integers (invariant under all permutations and affine maps). -/
def quadW952 (a b c d : Int) : Int :=
  let (x0, x1, x2, x3) := sort4Int a b c d
  quadW952Gaps (x1 - x0).natAbs (x2 - x1).natAbs (x3 - x2).natAbs

/-- Base moment on subset of distinct `{x, y, z}` indexed by `(b0, b1, b2)`. -/
def baseMom (x y z : Int) (b0 b1 b2 : Bool) : Int :=
  match b0, b1, b2 with
  | false, false, false => W_unit
  | true,  false, false => W_single
  | false, true,  false => W_single
  | false, false, true  => W_single
  | true,  true,  false => W_pair
  | true,  false, true  => W_pair
  | false, true,  true  => W_pair
  | true,  true,  true  => triW952 (triTag952 x y z)

/-- Extended moment `y(S ∪ {e})` for `S ⊆ {x, y, z}` (handling possible overlap `e ∈ {x, y, z}`). -/
def extMom (x y z e : Int) (b0 b1 b2 : Bool) : Int :=
  match b0, b1, b2 with
  | false, false, false => W_single
  | true,  false, false => if x == e then W_single else W_pair
  | false, true,  false => if y == e then W_single else W_pair
  | false, false, true  => if z == e then W_single else W_pair
  | true,  true,  false => if x == e || y == e then W_pair else triW952 (triTag952 x y e)
  | true,  false, true  => if x == e || z == e then W_pair else triW952 (triTag952 x z e)
  | false, true,  true  => if y == e || z == e then W_pair else triW952 (triTag952 y z e)
  | true,  true,  true  =>
    if x == e || y == e || z == e then triW952 (triTag952 x y z)
    else quadW952 x y z e

/-- Lift raw coefficient `2 * y(S) - y(S ∪ {a}) - y(S ∪ {a+d}) - y(S ∪ {a+2d})`. -/
def liftMom (a d x y z : Int) (b0 b1 b2 : Bool) : Int :=
  2 * baseMom x y z b0 b1 b2
  - extMom x y z a b0 b1 b2
  - extMom x y z (a + d) b0 b1 b2
  - extMom x y z (a + 2 * d) b0 b1 b2

/-- Exact Round-3 Sherali-Adams 3-AP lift value for edge `(a, a+d, a+2d)` and 3-site multiplier
    with positive/negative literal bits `(b0, b1, b2)` on distinct sites `(x, y, z)`. -/
def lift8_952 (a d x y z : Int) (b0 b1 b2 : Bool) : Int :=
  let m0 := liftMom a d x y z false false false
  let m1 := liftMom a d x y z true  false false
  let m2 := liftMom a d x y z false true  false
  let m3 := liftMom a d x y z true  true  false
  let m4 := liftMom a d x y z false false true
  let m5 := liftMom a d x y z true  false true
  let m6 := liftMom a d x y z false true  true
  let m7 := liftMom a d x y z true  true  true
  match b0, b1, b2 with
  | false, false, false => m0 - m1 - m2 - m4 + m3 + m5 + m6 - m7
  | true,  false, false => m1 - m3 - m5 + m7
  | false, true,  false => m2 - m3 - m6 + m7
  | true,  true,  false => m3 - m7
  | false, false, true  => m4 - m5 - m6 + m7
  | true,  false, true  => m5 - m7
  | false, true,  true  => m6 - m7
  | true,  true,  true  => m7

/-- Fast Boolean check that all 8 literal patterns of `lift8_952 0 d x y z` are nonnegative. -/
def lift8AllNonneg (d x y z : Int) : Bool :=
  let m0 := liftMom 0 d x y z false false false
  let m1 := liftMom 0 d x y z true  false false
  let m2 := liftMom 0 d x y z false true  false
  let m3 := liftMom 0 d x y z true  true  false
  let m4 := liftMom 0 d x y z false false true
  let m5 := liftMom 0 d x y z true  false true
  let m6 := liftMom 0 d x y z false true  true
  let m7 := liftMom 0 d x y z true  true  true
  decide (0 ≤ m0 - m1 - m2 - m4 + m3 + m5 + m6 - m7) &&
  decide (0 ≤ m1 - m3 - m5 + m7) &&
  decide (0 ≤ m2 - m3 - m6 + m7) &&
  decide (0 ≤ m3 - m7) &&
  decide (0 ≤ m4 - m5 - m6 + m7) &&
  decide (0 ≤ m5 - m7) &&
  decide (0 ≤ m6 - m7) &&
  decide (0 ≤ m7)

theorem lift8_of_lift8AllNonneg (d x y z : Int)
    (h : lift8AllNonneg d x y z = true) (b0 b1 b2 : Bool) :
    0 ≤ lift8_952 0 d x y z b0 b1 b2 := by
  unfold lift8AllNonneg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  unfold lift8_952
  cases b0 <;> cases b1 <;> cases b2 <;> assumption

/-! ## Section 5. Fundamental Properties: Scaling, Reversal, Permutation, Affine Invariance -/

theorem triTagGaps_scale (g p q : Nat) (hg : 0 < g) :
    triTagGaps (g * p) (g * q) = triTagGaps p q := by
  have heq : ∀ a b : Nat, (a * (g * p) == b * (g * q)) = (a * p == b * q) := by
    intro a b
    have h1 : a * (g * p) = g * (a * p) := by ac_rfl
    have h2 : b * (g * q) = g * (b * q) := by ac_rfl
    rw [h1, h2]
    by_cases h : a * p = b * q
    · simp [h]
    · have hne : g * (a * p) ≠ g * (b * q) := fun he => h (Nat.eq_of_mul_eq_mul_left hg he)
      rw [beq_false_of_ne hne, beq_false_of_ne h]
  have h11 : (g * p == g * q) = (p == q) := by simpa using heq 1 1
  unfold triTagGaps
  rw [h11]
  have h21 := heq 2 1; have h12 := heq 1 2
  have h31 := heq 3 1; have h13 := heq 1 3
  have h71 := heq 7 1; have h17 := heq 1 7
  have h61 := heq 6 1; have h16 := heq 1 6
  have h43 := heq 4 3; have h34 := heq 3 4
  have h72 := heq 7 2; have h27 := heq 2 7
  simp only [Nat.one_mul] at h21 h12 h31 h13 h71 h17 h61 h16
  rw [h21, h12, h31, h13, h71, h17, h61, h16, h43, h34, h72, h27]

theorem triTagGaps_comm (p q : Nat) : triTagGaps p q = triTagGaps q p := by
  unfold triTagGaps
  by_cases h0 : p = q
  · simp [h0]
  · rw [beq_false_of_ne h0, beq_false_of_ne (Ne.symm h0)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have bcomm : ∀ a b : Nat,
        (a * p == b * q || b * p == a * q) = (a * q == b * p || b * q == a * p) := by
      intro a b
      by_cases h1 : a * p = b * q
      · rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h1.symm, Bool.true_or, Bool.or_true]
      · by_cases h2 : b * p = a * q
        · rw [beq_iff_eq.mpr h2, beq_iff_eq.mpr h2.symm, Bool.or_true, Bool.true_or]
        · rw [beq_false_of_ne h1, beq_false_of_ne h2,
              beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h1)]
    have b1 := bcomm 2 1; have b2 := bcomm 3 1; have b3 := bcomm 7 1
    have b4 := bcomm 6 1; have b5 := bcomm 4 3; have b6 := bcomm 7 2
    simp only [Nat.one_mul] at b1 b2 b3 b4
    rw [b1, b2, b3, b4, b5, b6]

theorem quadW952Gaps_scale (g p q r : Nat) (hg : 0 < g) :
    quadW952Gaps (g * p) (g * q) (g * r) = quadW952Gaps p q r := by
  unfold quadW952Gaps
  have h1 : g * q + g * r = g * (q + r) := (Nat.mul_add g q r).symm
  have h2 : g * p + g * q = g * (p + q) := (Nat.mul_add g p q).symm
  rw [h1, h2, triTagGaps_scale g p q hg, triTagGaps_scale g p (q + r) hg,
      triTagGaps_scale g (p + q) r hg, triTagGaps_scale g q r hg]
  have hle : (g * p ≤ g * r) ↔ (p ≤ r) := Nat.mul_le_mul_left_iff hg
  have heq : ∀ u v : Nat, (u * (g * p) == v * (g * q)) = (u * p == v * q) := by
    intro u v; have s1 : u * (g * p) = g * (u * p) := by ac_rfl
    have s2 : v * (g * q) = g * (v * q) := by ac_rfl
    rw [s1, s2]
    by_cases h : u * p = v * q
    · simp [h]
    · rw [beq_false_of_ne (fun he => h (Nat.eq_of_mul_eq_mul_left hg he)), beq_false_of_ne h]
  have heq3 : ∀ (x y : Nat) (u v : Nat),
      (u * (g * x) == v * (g * y)) = (u * x == v * y) := by
    intro x y u v
    have s1 : u * (g * x) = g * (u * x) := by ac_rfl
    have s2 : v * (g * y) = g * (v * y) := by ac_rfl
    rw [s1, s2]
    by_cases h : u * x = v * y
    · simp [h]
    · rw [beq_false_of_ne (fun he => h (Nat.eq_of_mul_eq_mul_left hg he)), beq_false_of_ne h]
  by_cases hpr : p ≤ r
  · have hgpr : g * p ≤ g * r := hle.mpr hpr
    simp only [hpr, hgpr, ↓reduceIte]
    have e1 := heq3 q p 1 3; have e2 := heq3 r p 1 2
    have e3 := heq3 p q 1 2; have e4 := heq3 r q 1 5
    have e5 := heq3 q p 1 2; have e6 := heq3 r p 2 3
    have e7 := heq3 r q 1 6; have e8 := heq3 r p 1 4
    have e9 := heq3 r p 1 6; have e10 := heq3 p q 1 3; have e11 := heq3 r q 1 8
    simp only [Nat.one_mul] at e1 e2 e3 e4 e5 e7 e8 e9 e10 e11
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  · have hgpr : ¬(g * p ≤ g * r) := fun h => hpr (hle.mp h)
    simp only [hpr, hgpr, ↓reduceIte]
    have e1 := heq3 q r 1 3; have e2 := heq3 p r 1 2
    have e3 := heq3 r q 1 2; have e4 := heq3 p q 1 5
    have e5 := heq3 q r 1 2; have e6 := heq3 p r 2 3
    have e7 := heq3 p q 1 6; have e8 := heq3 p r 1 4
    have e9 := heq3 p r 1 6; have e10 := heq3 r q 1 3; have e11 := heq3 p q 1 8
    simp only [Nat.one_mul] at e1 e2 e3 e4 e5 e7 e8 e9 e10 e11
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

theorem quadW952Gaps_rev (p q r : Nat) :
    quadW952Gaps r q p = quadW952Gaps p q r := by
  unfold quadW952Gaps
  have rf0 : triTagGaps r q = triTagGaps q r := triTagGaps_comm r q
  have rf1 : triTagGaps r (q + p) = triTagGaps (p + q) r := by
    rw [Nat.add_comm q p, triTagGaps_comm]
  have rf2 : triTagGaps (r + q) p = triTagGaps p (q + r) := by
    rw [Nat.add_comm r q, triTagGaps_comm]
  have rf3 : triTagGaps q p = triTagGaps p q := triTagGaps_comm q p
  rw [rf0, rf1, rf2, rf3]
  have hor : (triTagGaps q r == 0 || triTagGaps (p + q) r == 0 ||
              triTagGaps p (q + r) == 0 || triTagGaps p q == 0) =
             (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 ||
              triTagGaps (p + q) r == 0 || triTagGaps q r == 0) := by
    cases (triTagGaps p q == 0) <;> cases (triTagGaps p (q + r) == 0) <;>
    cases (triTagGaps (p + q) r == 0) <;> cases (triTagGaps q r == 0) <;> rfl
  have hsum4 : ∀ a b c d : Nat, d + c + b + a = a + b + c + d := fun a b c d => by omega
  have hi := hsum4 (if triTagGaps p q == 4 then 1 else 0)
                   (if triTagGaps p (q + r) == 4 then 1 else 0)
                   (if triTagGaps (p + q) r == 4 then 1 else 0)
                   (if triTagGaps q r == 4 then 1 else 0)
  have hj := hsum4 (if triTagGaps p q == 5 then 1 else 0)
                   (if triTagGaps p (q + r) == 5 then 1 else 0)
                   (if triTagGaps (p + q) r == 5 then 1 else 0)
                   (if triTagGaps q r == 5 then 1 else 0)
  have hk := hsum4 (if triTagGaps p q == 6 then 1 else 0)
                   (if triTagGaps p (q + r) == 6 then 1 else 0)
                   (if triTagGaps (p + q) r == 6 then 1 else 0)
                   (if triTagGaps q r == 6 then 1 else 0)
  have hng := hsum4 (if triTagGaps p q != 3 then 1 else 0)
                    (if triTagGaps p (q + r) != 3 then 1 else 0)
                    (if triTagGaps (p + q) r != 3 then 1 else 0)
                    (if triTagGaps q r != 3 then 1 else 0)
  dsimp only
  rw [hor, hi, hj, hk, hng]
  by_cases hpr : p ≤ r
  · by_cases hrp : r ≤ p
    · have hpeq : p = r := by omega
      subst hpeq; rfl
    · simp only [hpr, hrp, ↓reduceIte]
  · have hrp : r ≤ p := by omega
    simp only [hpr, hrp, ↓reduceIte]

/-! ### Properties of `sort3Int` and `sort4Int` -/

theorem sort3Int_ordered (a b c : Int) :
    (sort3Int a b c).1 ≤ (sort3Int a b c).2.1 ∧ (sort3Int a b c).2.1 ≤ (sort3Int a b c).2.2 := by
  unfold sort3Int
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    (simp only [h1, h2, h3, ↓reduceIte]; constructor <;> (first | trivial | omega))

theorem sort3Int_cases_pub (u v w : Int) :
    let t := sort3Int u v w
    (t.1 = u ∧ t.2.1 = v ∧ t.2.2 = w) ∨ (t.1 = u ∧ t.2.1 = w ∧ t.2.2 = v) ∨
    (t.1 = v ∧ t.2.1 = u ∧ t.2.2 = w) ∨ (t.1 = v ∧ t.2.1 = w ∧ t.2.2 = u) ∨
    (t.1 = w ∧ t.2.1 = u ∧ t.2.2 = v) ∨ (t.1 = w ∧ t.2.1 = v ∧ t.2.2 = u) := by
  unfold sort3Int
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ w <;> by_cases h3 : u ≤ w <;>
    simp [h1, h2, h3]

theorem sort3Int_of_le (a b c : Int) (hab : a ≤ b) (hbc : b ≤ c) :
    sort3Int a b c = (a, b, c) := by
  unfold sort3Int
  simp [hab, hbc]

theorem sort3Int_swap01 (a b c : Int) : sort3Int b a c = sort3Int a b c := by
  unfold sort3Int
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;>
  by_cases h3 : a ≤ c <;> by_cases h4 : b ≤ c <;>
    simp only [h1, h2, h3, h4, ↓reduceIte, Prod.mk.injEq] <;>
    (try (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega)) <;>
    (try trivial) <;>
    (try omega)

theorem sort3Int_swap12 (a b c : Int) : sort3Int a c b = sort3Int a b c := by
  unfold sort3Int
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> by_cases h4 : c ≤ b <;>
    simp only [h1, h2, h3, h4, ↓reduceIte, Prod.mk.injEq] <;>
    (try (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega)) <;>
    (try trivial) <;>
    (try omega)

theorem sort3Int_shift (a b c t : Int) :
    sort3Int (a + t) (b + t) (c + t) =
      ((sort3Int a b c).1 + t, (sort3Int a b c).2.1 + t, (sort3Int a b c).2.2 + t) := by
  unfold sort3Int
  have s1 : (a + t ≤ b + t) ↔ (a ≤ b) := by omega
  have s2 : (b + t ≤ c + t) ↔ (b ≤ c) := by omega
  have s3 : (a + t ≤ c + t) ↔ (a ≤ c) := by omega
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp only [h1, h2, h3, s1, s2, s3, ↓reduceIte]

theorem sort3Int_scale (a b c s : Int) (hs : 0 < s) :
    sort3Int (s * a) (s * b) (s * c) =
      (s * (sort3Int a b c).1, s * (sort3Int a b c).2.1, s * (sort3Int a b c).2.2) := by
  have smul_le : ∀ x y : Int, (s * x ≤ s * y) ↔ (x ≤ y) := by
    intro x y
    constructor
    · intro h
      have hsub : 0 ≤ s * (y - x) := by rw [Int.mul_sub]; omega
      by_cases hxy : x ≤ y
      · exact hxy
      · have hneg : y - x < 0 := by omega
        have hlt : s * (y - x) < 0 := Int.mul_neg_of_pos_of_neg hs hneg
        omega
    · intro h
      have hmul : 0 ≤ s * (y - x) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_sub] at hmul; omega
  unfold sort3Int
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp only [h1, h2, h3, smul_le, ↓reduceIte]

theorem sort3Int_reflect (a b c t : Int) :
    sort3Int (t - a) (t - b) (t - c) =
      (t - (sort3Int a b c).2.2, t - (sort3Int a b c).2.1, t - (sort3Int a b c).1) := by
  unfold sort3Int
  have r1 : (t - a ≤ t - b) ↔ (b ≤ a) := by omega
  have r2 : (t - b ≤ t - c) ↔ (c ≤ b) := by omega
  have r3 : (t - a ≤ t - c) ↔ (c ≤ a) := by omega
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
  by_cases h4 : b ≤ a <;> by_cases h5 : c ≤ b <;> by_cases h6 : c ≤ a <;>
    simp only [h1, h2, h3, h4, h5, h6, r1, r2, r3, ↓reduceIte, Prod.mk.injEq] <;>
    (try (refine ⟨?_, ?_, ?_⟩ <;> first | trivial | omega)) <;>
    (try trivial) <;>
    (try omega)

theorem triTag952_swap01 (a b c : Int) : triTag952 b a c = triTag952 a b c := by
  unfold triTag952; rw [sort3Int_swap01]

theorem triTag952_swap12 (a b c : Int) : triTag952 a c b = triTag952 a b c := by
  unfold triTag952; rw [sort3Int_swap12]

theorem triTag952_shift (a b c t : Int) :
    triTag952 (a + t) (b + t) (c + t) = triTag952 a b c := by
  unfold triTag952
  rw [sort3Int_shift]
  rcases sort3Int a b c with ⟨u, v, w⟩
  dsimp only
  have h1 : (v + t) - (u + t) = v - u := by omega
  have h2 : (w + t) - (v + t) = w - v := by omega
  rw [h1, h2]

theorem triTag952_scale (a b c s : Int) (hs : 0 < s) :
    triTag952 (s * a) (s * b) (s * c) = triTag952 a b c := by
  unfold triTag952
  rw [sort3Int_scale a b c s hs]
  rcases sort3Int a b c with ⟨u, v, w⟩
  dsimp only
  have h1 : (s * v - s * u).natAbs = s.natAbs * (v - u).natAbs := by
    rw [← Int.mul_sub, Int.natAbs_mul]
  have h2 : (s * w - s * v).natAbs = s.natAbs * (w - v).natAbs := by
    rw [← Int.mul_sub, Int.natAbs_mul]
  rw [h1, h2]
  exact triTagGaps_scale s.natAbs _ _ (by omega)

theorem triTag952_reflect (a b c t : Int) :
    triTag952 (t - a) (t - b) (t - c) = triTag952 a b c := by
  unfold triTag952
  rw [sort3Int_reflect]
  rcases sort3Int a b c with ⟨u, v, w⟩
  dsimp only
  have h1 : (t - v) - (t - w) = w - v := by omega
  have h2 : (t - u) - (t - v) = v - u := by omega
  rw [h1, h2]
  exact triTagGaps_comm _ _

/-! ### Properties of `sort4Int` and `quadW952` -/

private theorem sort4Int_spec (a b c d : Int) :
    let t := sort4Int a b c d
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
    (∀ x, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2.1 ∨ x = t.2.2.2) ↔
          (x = a ∨ x = b ∨ x = c ∨ x = d)) ∧
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
     t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2) := by
  have hord := sort3Int_ordered a b c
  have hcas := sort3Int_cases_pub a b c
  unfold sort4Int
  rcases hs : sort3Int a b c with ⟨u, v, w⟩
  rw [hs] at hord hcas
  dsimp only at hord hcas ⊢
  have hmem3 : ∀ x, (x = u ∨ x = v ∨ x = w) ↔ (x = a ∨ x = b ∨ x = c) := by
    intro x
    rcases hcas with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (constructor <;> (intro hx; rcases hx with rfl | rfl | rfl <;> simp))
  have hnd3 : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      (u < v ∧ v < w ∧ d ≠ u ∧ d ≠ v ∧ d ≠ w) := by
    intro hn
    rcases hcas with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                     ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  by_cases h1 : d ≤ u
  · simp only [h1, ↓reduceIte]
    refine ⟨trivial, hord.1, hord.2, ?_, fun hn => by have := hnd3 hn; omega⟩
    intro x; have hm := hmem3 x; constructor
    · intro hx; rcases hx with h | h; exact Or.inr (Or.inr (Or.inr h))
      rcases hm.mp h with h' | h' | h' <;> simp [h']
    · intro hx; rcases hx with h | h | h | h
      · exact Or.inr (hm.mpr (Or.inl h))
      · exact Or.inr (hm.mpr (Or.inr (Or.inl h)))
      · exact Or.inr (hm.mpr (Or.inr (Or.inr h)))
      · exact Or.inl h
  · simp only [h1, ↓reduceIte]
    by_cases h2 : d ≤ v
    · simp only [h2, ↓reduceIte]
      refine ⟨by omega, trivial, hord.2, ?_, fun hn => by have := hnd3 hn; omega⟩
      intro x; have hm := hmem3 x; constructor
      · intro hx; rcases hx with h | h | h | h
        · rcases hm.mp (Or.inl h) with h' | h' | h' <;> simp [h']
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases hm.mp (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hm.mp (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
      · intro hx; rcases hx with h | h | h | h
        · rcases hm.mpr (Or.inl h) with h' | h' | h' <;> simp [h']
        · rcases hm.mpr (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
        · rcases hm.mpr (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
        · exact Or.inr (Or.inl h)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : d ≤ w
      · simp only [h3, ↓reduceIte]
        refine ⟨hord.1, by omega, trivial, ?_, fun hn => by have := hnd3 hn; omega⟩
        intro x; have hm := hmem3 x; constructor
        · intro hx; rcases hx with h | h | h | h
          · rcases hm.mp (Or.inl h) with h' | h' | h' <;> simp [h']
          · rcases hm.mp (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
          · exact Or.inr (Or.inr (Or.inr h))
          · rcases hm.mp (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
        · intro hx; rcases hx with h | h | h | h
          · rcases hm.mpr (Or.inl h) with h' | h' | h' <;> simp [h']
          · rcases hm.mpr (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
          · rcases hm.mpr (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
          · exact Or.inr (Or.inr (Or.inl h))
      · simp only [h3, ↓reduceIte]
        refine ⟨hord.1, hord.2, by omega, ?_, fun hn => by have := hnd3 hn; omega⟩
        intro x; have hm := hmem3 x; constructor
        · intro hx; rcases hx with h | h | h | h
          · rcases hm.mp (Or.inl h) with h' | h' | h' <;> simp [h']
          · rcases hm.mp (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
          · rcases hm.mp (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
          · exact Or.inr (Or.inr (Or.inr h))
        · intro hx; rcases hx with h | h | h | h
          · rcases hm.mpr (Or.inl h) with h' | h' | h' <;> simp [h']
          · rcases hm.mpr (Or.inr (Or.inl h)) with h' | h' | h' <;> simp [h']
          · rcases hm.mpr (Or.inr (Or.inr h)) with h' | h' | h' <;> simp [h']
          · exact Or.inr (Or.inr (Or.inr h))

private theorem sort4Int_eq_of_perm {a b c d a' b' c' d' : Int}
    (h : ∀ x : Int, (x = a ∨ x = b ∨ x = c ∨ x = d) ↔ (x = a' ∨ x = b' ∨ x = c' ∨ x = d'))
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hnd' : a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d') :
    sort4Int a b c d = sort4Int a' b' c' d' := by
  have h1 := sort4Int_spec a b c d
  have h2 := sort4Int_spec a' b' c' d'
  rcases h1s : sort4Int a b c d with ⟨u0, u1, u2, u3⟩
  rcases h2s : sort4Int a' b' c' d' with ⟨v0, v1, v2, v3⟩
  rw [h1s] at h1; rw [h2s] at h2
  dsimp only at h1 h2
  have hu : u0 < u1 ∧ u1 < u2 ∧ u2 < u3 := h1.2.2.2.2 hnd
  have hv : v0 < v1 ∧ v1 < v2 ∧ v2 < v3 := h2.2.2.2.2 hnd'
  have hmem : ∀ x, (x = u0 ∨ x = u1 ∨ x = u2 ∨ x = u3) ↔ (x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3) := by
    intro x; rw [h1.2.2.2.1, h, ← h2.2.2.2.1]
  have hu0 := (hmem u0).mp (Or.inl rfl)
  have hu1 := (hmem u1).mp (Or.inr (Or.inl rfl))
  have hu2 := (hmem u2).mp (Or.inr (Or.inr (Or.inl rfl)))
  have hu3 := (hmem u3).mp (Or.inr (Or.inr (Or.inr rfl)))
  have hv0 := (hmem v0).mpr (Or.inl rfl)
  have hv1 := (hmem v1).mpr (Or.inr (Or.inl rfl))
  have hv2 := (hmem v2).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hv3 := (hmem v3).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have e0 : u0 = v0 := by omega
  have e1 : u1 = v1 := by omega
  have e2 : u2 = v2 := by omega
  have e3 : u3 = v3 := by omega
  subst e0; subst e1; subst e2; subst e3; rfl

theorem sort4Int_of_lt (a b c d : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    sort4Int a b c d = (a, b, c, d) := by
  unfold sort4Int
  rw [sort3Int_of_le a b c h1 h2]
  dsimp only
  by_cases ha : d ≤ a
  · simp only [ha, ↓reduceIte, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · by_cases hb : d ≤ b
    · simp only [ha, hb, ↓reduceIte, Prod.mk.injEq]; exact ⟨trivial, by omega, by omega, by omega⟩
    · by_cases hc : d ≤ c
      · simp only [ha, hb, hc, ↓reduceIte, Prod.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩
      · simp [ha, hb, hc]

theorem quadW952_perm {a b c d a' b' c' d' : Int}
    (h : ∀ x : Int, (x = a ∨ x = b ∨ x = c ∨ x = d) ↔ (x = a' ∨ x = b' ∨ x = c' ∨ x = d'))
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hnd' : a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d') :
    quadW952 a b c d = quadW952 a' b' c' d' := by
  unfold quadW952
  rw [sort4Int_eq_of_perm h hnd hnd']

theorem quadW952_shift (a b c d t : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    quadW952 (a + t) (b + t) (c + t) (d + t) = quadW952 a b c d := by
  have hs := sort4Int_spec a b c d
  rcases h1 : sort4Int a b c d with ⟨u0, u1, u2, u3⟩
  rw [h1] at hs; dsimp only at hs
  have hlt : u0 < u1 ∧ u1 < u2 ∧ u2 < u3 := hs.2.2.2.2 hnd
  have hs2 : sort4Int (a + t) (b + t) (c + t) (d + t) = (u0 + t, u1 + t, u2 + t, u3 + t) := by
    rw [← sort4Int_of_lt (u0 + t) (u1 + t) (u2 + t) (u3 + t) (by omega) (by omega) (by omega)]
    apply sort4Int_eq_of_perm
    · intro x
      have := hs.2.2.2.1 (x - t)
      omega
    · omega
    · omega
  unfold quadW952
  rw [h1, hs2]; dsimp only
  have e1 : (u1 + t) - (u0 + t) = u1 - u0 := by omega
  have e2 : (u2 + t) - (u1 + t) = u2 - u1 := by omega
  have e3 : (u3 + t) - (u2 + t) = u3 - u2 := by omega
  rw [e1, e2, e3]

theorem quadW952_scale (a b c d s : Int) (hs : 0 < s)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    quadW952 (s * a) (s * b) (s * c) (s * d) = quadW952 a b c d := by
  have smul_inj : ∀ x y : Int, s * x = s * y ↔ x = y := by
    intro x y; constructor
    · intro h
      have h0 : s * (x - y) = 0 := by rw [Int.mul_sub]; omega
      rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
    · intro h; rw [h]
  have smul_le : ∀ x y : Int, x ≤ y → s * x ≤ s * y := by
    intro x y h
    have hmul : 0 ≤ s * (y - x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub] at hmul; omega
  have hsp := sort4Int_spec a b c d
  rcases h1 : sort4Int a b c d with ⟨u0, u1, u2, u3⟩
  rw [h1] at hsp; dsimp only at hsp
  have hlt : u0 < u1 ∧ u1 < u2 ∧ u2 < u3 := hsp.2.2.2.2 hnd
  have hndu : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by omega
  have hs2 : sort4Int (s * a) (s * b) (s * c) (s * d) = (s * u0, s * u1, s * u2, s * u3) := by
    rw [← sort4Int_of_lt (s * u0) (s * u1) (s * u2) (s * u3)
          (smul_le _ _ hsp.1) (smul_le _ _ hsp.2.1) (smul_le _ _ hsp.2.2.1)]
    apply sort4Int_eq_of_perm
    · intro x
      have hu0 := (hsp.2.2.2.1 u0).mp (Or.inl rfl)
      have hu1 := (hsp.2.2.2.1 u1).mp (Or.inr (Or.inl rfl))
      have hu2 := (hsp.2.2.2.1 u2).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hu3 := (hsp.2.2.2.1 u3).mp (Or.inr (Or.inr (Or.inr rfl)))
      have ha := (hsp.2.2.2.1 a).mpr (Or.inl rfl)
      have hb := (hsp.2.2.2.1 b).mpr (Or.inr (Or.inl rfl))
      have hc := (hsp.2.2.2.1 c).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hd' := (hsp.2.2.2.1 d).mpr (Or.inr (Or.inr (Or.inr rfl)))
      constructor
      · intro hx; rcases hx with rfl | rfl | rfl | rfl
        · rcases ha with rfl | rfl | rfl | rfl <;> simp
        · rcases hb with rfl | rfl | rfl | rfl <;> simp
        · rcases hc with rfl | rfl | rfl | rfl <;> simp
        · rcases hd' with rfl | rfl | rfl | rfl <;> simp
      · intro hx; rcases hx with rfl | rfl | rfl | rfl
        · rcases hu0 with rfl | rfl | rfl | rfl <;> simp
        · rcases hu1 with rfl | rfl | rfl | rfl <;> simp
        · rcases hu2 with rfl | rfl | rfl | rfl <;> simp
        · rcases hu3 with rfl | rfl | rfl | rfl <;> simp
    · exact ⟨fun h => hnd.1 ((smul_inj _ _).mp h), fun h => hnd.2.1 ((smul_inj _ _).mp h),
             fun h => hnd.2.2.1 ((smul_inj _ _).mp h), fun h => hnd.2.2.2.1 ((smul_inj _ _).mp h),
             fun h => hnd.2.2.2.2.1 ((smul_inj _ _).mp h), fun h => hnd.2.2.2.2.2 ((smul_inj _ _).mp h)⟩
    · exact ⟨fun h => hndu.1 ((smul_inj _ _).mp h), fun h => hndu.2.1 ((smul_inj _ _).mp h),
             fun h => hndu.2.2.1 ((smul_inj _ _).mp h), fun h => hndu.2.2.2.1 ((smul_inj _ _).mp h),
             fun h => hndu.2.2.2.2.1 ((smul_inj _ _).mp h), fun h => hndu.2.2.2.2.2 ((smul_inj _ _).mp h)⟩
  unfold quadW952
  rw [h1, hs2]; dsimp only
  have e1 : (s * u1 - s * u0).natAbs = s.natAbs * (u1 - u0).natAbs := by rw [← Int.mul_sub, Int.natAbs_mul]
  have e2 : (s * u2 - s * u1).natAbs = s.natAbs * (u2 - u1).natAbs := by rw [← Int.mul_sub, Int.natAbs_mul]
  have e3 : (s * u3 - s * u2).natAbs = s.natAbs * (u3 - u2).natAbs := by rw [← Int.mul_sub, Int.natAbs_mul]
  rw [e1, e2, e3]
  exact quadW952Gaps_scale s.natAbs _ _ _ (by omega)

theorem quadW952_reflect (a b c d t : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    quadW952 (t - a) (t - b) (t - c) (t - d) = quadW952 a b c d := by
  have hsp := sort4Int_spec a b c d
  rcases h1 : sort4Int a b c d with ⟨u0, u1, u2, u3⟩
  rw [h1] at hsp; dsimp only at hsp
  have hlt : u0 < u1 ∧ u1 < u2 ∧ u2 < u3 := hsp.2.2.2.2 hnd
  have hs2 : sort4Int (t - a) (t - b) (t - c) (t - d) = (t - u3, t - u2, t - u1, t - u0) := by
    rw [← sort4Int_of_lt (t - u3) (t - u2) (t - u1) (t - u0) (by omega) (by omega) (by omega)]
    apply sort4Int_eq_of_perm
    · intro x; have := hsp.2.2.2.1 (t - x); omega
    · omega
    · omega
  unfold quadW952
  rw [h1, hs2]; dsimp only
  have e1 : (t - u2) - (t - u3) = u3 - u2 := by omega
  have e2 : (t - u1) - (t - u2) = u2 - u1 := by omega
  have e3 : (t - u0) - (t - u1) = u1 - u0 := by omega
  rw [e1, e2, e3]
  exact quadW952Gaps_rev _ _ _

/-! ### Full Affine, Reflection, and Permutation Invariance of `lift8_952` -/

private theorem extMom_shift (x y z e t : Int) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (b0 b1 b2 : Bool) :
    extMom (x + t) (y + t) (z + t) (e + t) b0 b1 b2 = extMom x y z e b0 b1 b2 := by
  have heq : ∀ u v : Int, (u + t == v + t) = (u == v) := by
    intro u v; by_cases h : u = v
    · subst h; simp
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  unfold extMom
  cases b0 <;> cases b1 <;> cases b2
  · rfl
  · simp [heq]
  · simp [heq]
  · simp only [heq, triTag952_shift]
  · simp [heq]
  · simp only [heq, triTag952_shift]
  · simp only [heq, triTag952_shift]
  · simp only [heq, triTag952_shift]
    by_cases hov : (x == e || y == e || z == e) = true
    · simp [hov]
    · have hf : (x == e || y == e || z == e) = false := Bool.eq_false_iff.mpr hov
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hxe : x ≠ e := by intro h; apply hov; simp [h]
      have hye : y ≠ e := by intro h; apply hov; simp [h]
      have hze : z ≠ e := by intro h; apply hov; simp [h]
      exact quadW952_shift x y z e t ⟨hxy, hxz, hxe, hyz, hye, hze⟩

private theorem extMom_scale (x y z e s : Int) (hs : 0 < s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    extMom (s * x) (s * y) (s * z) (s * e) b0 b1 b2 = extMom x y z e b0 b1 b2 := by
  have heq : ∀ u v : Int, (s * u == s * v) = (u == v) := by
    intro u v; by_cases h : u = v
    · subst h; simp
    · have hne : s * u ≠ s * v := by
        intro hm
        have h0 : s * (u - v) = 0 := by rw [Int.mul_sub]; omega
        rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
      rw [beq_false_of_ne hne, beq_false_of_ne h]
  unfold extMom
  cases b0 <;> cases b1 <;> cases b2
  · rfl
  · simp [heq]
  · simp [heq]
  · simp only [heq, triTag952_scale _ _ _ s hs]
  · simp [heq]
  · simp only [heq, triTag952_scale _ _ _ s hs]
  · simp only [heq, triTag952_scale _ _ _ s hs]
  · simp only [heq, triTag952_scale _ _ _ s hs]
    by_cases hov : (x == e || y == e || z == e) = true
    · simp [hov]
    · have hf : (x == e || y == e || z == e) = false := Bool.eq_false_iff.mpr hov
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hxe : x ≠ e := by intro h; apply hov; simp [h]
      have hye : y ≠ e := by intro h; apply hov; simp [h]
      have hze : z ≠ e := by intro h; apply hov; simp [h]
      exact quadW952_scale x y z e s hs ⟨hxy, hxz, hxe, hyz, hye, hze⟩

private theorem extMom_reflect (x y z e t : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    extMom (t - x) (t - y) (t - z) (t - e) b0 b1 b2 = extMom x y z e b0 b1 b2 := by
  have heq : ∀ u v : Int, (t - u == t - v) = (u == v) := by
    intro u v; by_cases h : u = v
    · subst h; simp
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  unfold extMom
  cases b0 <;> cases b1 <;> cases b2
  · rfl
  · simp [heq]
  · simp [heq]
  · simp only [heq, triTag952_reflect]
  · simp [heq]
  · simp only [heq, triTag952_reflect]
  · simp only [heq, triTag952_reflect]
  · simp only [heq, triTag952_reflect]
    by_cases hov : (x == e || y == e || z == e) = true
    · simp [hov]
    · have hf : (x == e || y == e || z == e) = false := Bool.eq_false_iff.mpr hov
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hxe : x ≠ e := by intro h; apply hov; simp [h]
      have hye : y ≠ e := by intro h; apply hov; simp [h]
      have hze : z ≠ e := by intro h; apply hov; simp [h]
      exact quadW952_reflect x y z e t ⟨hxy, hxz, hxe, hyz, hye, hze⟩

theorem lift8_952_shift (a d x y z t : Int) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (b0 b1 b2 : Bool) :
    lift8_952 (a + t) d (x + t) (y + t) (z + t) b0 b1 b2 = lift8_952 a d x y z b0 b1 b2 := by
  have hlm : ∀ c0 c1 c2 : Bool,
      liftMom (a + t) d (x + t) (y + t) (z + t) c0 c1 c2 = liftMom a d x y z c0 c1 c2 := by
    intro c0 c1 c2
    unfold liftMom
    have hbase : baseMom (x + t) (y + t) (z + t) c0 c1 c2 = baseMom x y z c0 c1 c2 := by
      unfold baseMom; cases c0 <;> cases c1 <;> cases c2 <;> simp [triTag952_shift]
    have ha1 : a + t + d = (a + d) + t := by omega
    have ha2 : a + t + 2 * d = (a + 2 * d) + t := by omega
    rw [hbase, ha1, ha2,
        extMom_shift x y z a t hxy hxz hyz c0 c1 c2,
        extMom_shift x y z (a + d) t hxy hxz hyz c0 c1 c2,
        extMom_shift x y z (a + 2 * d) t hxy hxz hyz c0 c1 c2]
  unfold lift8_952
  simp only [hlm]

theorem lift8_952_scale (a d x y z s : Int) (hs : 0 < s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    lift8_952 (s * a) (s * d) (s * x) (s * y) (s * z) b0 b1 b2 = lift8_952 a d x y z b0 b1 b2 := by
  have hlm : ∀ c0 c1 c2 : Bool,
      liftMom (s * a) (s * d) (s * x) (s * y) (s * z) c0 c1 c2 = liftMom a d x y z c0 c1 c2 := by
    intro c0 c1 c2
    unfold liftMom
    have hbase : baseMom (s * x) (s * y) (s * z) c0 c1 c2 = baseMom x y z c0 c1 c2 := by
      unfold baseMom; cases c0 <;> cases c1 <;> cases c2 <;> simp [triTag952_scale _ _ _ s hs]
    have ha1 : s * a + s * d = s * (a + d) := (Int.mul_add s a d).symm
    have ha2 : s * a + 2 * (s * d) = s * (a + 2 * d) := by
      rw [Int.mul_add]; have : 2 * (s * d) = s * (2 * d) := by ac_rfl
      omega
    rw [hbase, ha1, ha2,
        extMom_scale x y z a s hs hxy hxz hyz c0 c1 c2,
        extMom_scale x y z (a + d) s hs hxy hxz hyz c0 c1 c2,
        extMom_scale x y z (a + 2 * d) s hs hxy hxz hyz c0 c1 c2]
  unfold lift8_952
  simp only [hlm]

/-- Reflection `u ↦ 2*d - u` fixes the 3-AP `{0, d, 2*d}` and preserves `lift8_952 0 d`! -/
theorem lift8_952_reflect (d x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    lift8_952 0 d (2 * d - x) (2 * d - y) (2 * d - z) b0 b1 b2 = lift8_952 0 d x y z b0 b1 b2 := by
  have hlm : ∀ c0 c1 c2 : Bool,
      liftMom 0 d (2 * d - x) (2 * d - y) (2 * d - z) c0 c1 c2 = liftMom 0 d x y z c0 c1 c2 := by
    intro c0 c1 c2
    unfold liftMom
    have hbase : baseMom (2 * d - x) (2 * d - y) (2 * d - z) c0 c1 c2 = baseMom x y z c0 c1 c2 := by
      unfold baseMom; cases c0 <;> cases c1 <;> cases c2 <;> simp [triTag952_reflect]
    have e0 : (0 : Int) = 2 * d - (0 + 2 * d) := by omega
    have e1 : (0 : Int) + d = 2 * d - (0 + d) := by omega
    have e2 : (0 : Int) + 2 * d = 2 * d - 0 := by omega
    rw [hbase]
    have r0 := extMom_reflect x y z (0 + 2 * d) (2 * d) hxy hxz hyz c0 c1 c2
    have r1 := extMom_reflect x y z (0 + d) (2 * d) hxy hxz hyz c0 c1 c2
    have r2 := extMom_reflect x y z 0 (2 * d) hxy hxz hyz c0 c1 c2
    rw [← e0] at r0; rw [← e1] at r1; rw [← e2] at r2
    rw [r0, r1, r2]; omega
  unfold lift8_952
  simp only [hlm]

theorem lift8_952_swap01 (a d x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    lift8_952 a d y x z b1 b0 b2 = lift8_952 a d x y z b0 b1 b2 := by
  have hbase : ∀ c0 c1 c2, baseMom y x z c1 c0 c2 = baseMom x y z c0 c1 c2 := by
    intro c0 c1 c2; unfold baseMom
    cases c0 <;> cases c1 <;> cases c2 <;> simp [triTag952_swap01]
  have hext : ∀ e c0 c1 c2, extMom y x z e c1 c0 c2 = extMom x y z e c0 c1 c2 := by
    intro e c0 c1 c2; unfold extMom
    cases c0 <;> cases c1 <;> cases c2
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [Bool.or_comm, triTag952_swap01]
    · have hor : (y == e || x == e || z == e) = (x == e || y == e || z == e) := by
        cases (x == e) <;> cases (y == e) <;> cases (z == e) <;> rfl
      dsimp only
      rw [hor, triTag952_swap01]
      by_cases hov : (x == e || y == e || z == e) = true
      · simp [hov]
      · have hf : (x == e || y == e || z == e) = false := Bool.eq_false_iff.mpr hov
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hxe : x ≠ e := by intro h; apply hov; simp [h]
        have hye : y ≠ e := by intro h; apply hov; simp [h]
        have hze : z ≠ e := by intro h; apply hov; simp [h]
        exact quadW952_perm
          (by intro u; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
          ⟨Ne.symm hxy, hyz, hye, hxz, hxe, hze⟩
          ⟨hxy, hxz, hxe, hyz, hye, hze⟩
  have hlm : ∀ c0 c1 c2, liftMom a d y x z c1 c0 c2 = liftMom a d x y z c0 c1 c2 := by
    intro c0 c1 c2; unfold liftMom; rw [hbase, hext, hext, hext]
  unfold lift8_952
  cases b0 <;> cases b1 <;> cases b2 <;> simp only [hlm] <;> omega

theorem lift8_952_swap12 (a d x y z : Int)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b0 b1 b2 : Bool) :
    lift8_952 a d x z y b0 b2 b1 = lift8_952 a d x y z b0 b1 b2 := by
  have hbase : ∀ c0 c1 c2, baseMom x z y c0 c2 c1 = baseMom x y z c0 c1 c2 := by
    intro c0 c1 c2; unfold baseMom
    cases c0 <;> cases c1 <;> cases c2 <;> simp [triTag952_swap12]
  have hext : ∀ e c0 c1 c2, extMom x z y e c0 c2 c1 = extMom x y z e c0 c1 c2 := by
    intro e c0 c1 c2; unfold extMom
    cases c0 <;> cases c1 <;> cases c2
    · rfl
    · rfl
    · rfl
    · dsimp only; rw [Bool.or_comm, triTag952_swap01]
    · rfl
    · rfl
    · rfl
    · have hor : (x == e || z == e || y == e) = (x == e || y == e || z == e) := by
        cases (x == e) <;> cases (y == e) <;> cases (z == e) <;> rfl
      dsimp only
      rw [hor, triTag952_swap12]
      by_cases hov : (x == e || y == e || z == e) = true
      · simp [hov]
      · have hf : (x == e || y == e || z == e) = false := Bool.eq_false_iff.mpr hov
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hxe : x ≠ e := by intro h; apply hov; simp [h]
        have hye : y ≠ e := by intro h; apply hov; simp [h]
        have hze : z ≠ e := by intro h; apply hov; simp [h]
        exact quadW952_perm
          (by intro u; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
          ⟨hxz, hxy, hxe, Ne.symm hyz, hze, hye⟩
          ⟨hxy, hxz, hxe, hyz, hye, hze⟩
  have hlm : ∀ c0 c1 c2, liftMom a d x z y c0 c2 c1 = liftMom a d x y z c0 c1 c2 := by
    intro c0 c1 c2; unfold liftMom; rw [hbase, hext, hext, hext]
  unfold lift8_952
  cases b0 <;> cases b1 <;> cases b2 <;> simp only [hlm] <;> omega

/-! ## Section 6. Universal Rational Position Lists (Denominator `504` / `168` / `2`) -/

def posAP_2 : List Int := [-2, 1, 4]
def pos12_168 : List Int := [-336, -84, 56, 112, 252, 504]
def pos13_168 : List Int := [-504, -56, 42, 126, 224, 672]
def pos17_168 : List Int := [-1176, -24, 21, 147, 192, 1344]
def posHeavy_168 : List Int := pos12_168 ++ pos17_168
def pos1237_168 : List Int := pos12_168 ++ pos13_168 ++ pos17_168

def posAP_504 : List Int := [-504, 252, 1008]
def pos12_504 : List Int := [-1008, -252, 168, 336, 756, 1512]
def pos13_504 : List Int := [-1512, -168, 126, 378, 672, 2016]
def pos17_504 : List Int := [-3528, -72, 63, 441, 576, 4032]
def pos16_504 : List Int := [-3024, -84, 72, 432, 588, 3528]
def pos34_504 : List Int := [-672, -378, 216, 288, 882, 1176]
def pos27_504 : List Int := [-1764, -144, 112, 392, 648, 2268]
def pos1237AP_504 : List Int := posAP_504 ++ pos12_504 ++ pos13_504 ++ pos17_504
def posLight_504 : List Int := pos16_504 ++ pos34_504 ++ pos27_504
def posAll_504 : List Int := pos1237AP_504 ++ posLight_504

private theorem triTagGaps_eq_cases (p q : Nat) :
    (triTagGaps p q = 0 → p = q) ∧
    (triTagGaps p q = 4 → 2 * p = q ∨ p = 2 * q) ∧
    (triTagGaps p q = 5 → 3 * p = q ∨ p = 3 * q) ∧
    (triTagGaps p q = 6 → 7 * p = q ∨ p = 7 * q) ∧
    (triTagGaps p q = 7 → 6 * p = q ∨ p = 6 * q) ∧
    (triTagGaps p q = 8 → 4 * p = 3 * q ∨ 3 * p = 4 * q) ∧
    (triTagGaps p q = 9 → 7 * p = 2 * q ∨ 2 * p = 7 * q) ∧
    (triTagGaps p q = 0 ∨ triTagGaps p q = 3 ∨ triTagGaps p q = 4 ∨ triTagGaps p q = 5 ∨
     triTagGaps p q = 6 ∨ triTagGaps p q = 7 ∨ triTagGaps p q = 8 ∨ triTagGaps p q = 9) := by
  unfold triTagGaps
  split <;> try (simp_all; done)
  split <;> try (simp_all; done)
  split <;> try (simp_all; done)
  split <;> try (simp_all; done)
  split <;> try (simp_all; done)
  split <;> try (simp_all; done)
  split <;> simp_all

theorem triTag952_valid (a b c : Int) :
    triTag952 a b c = 0 ∨ triTag952 a b c = 3 ∨ triTag952 a b c = 4 ∨ triTag952 a b c = 5 ∨
    triTag952 a b c = 6 ∨ triTag952 a b c = 7 ∨ triTag952 a b c = 8 ∨ triTag952 a b c = 9 := by
  unfold triTag952
  rcases sort3Int a b c with ⟨u, v, w⟩
  exact (triTagGaps_eq_cases _ _).2.2.2.2.2.2.2

theorem triW952_bounds (c : Nat) :
    0 ≤ triW952 c ∧ triW952 c ≤ 2376 ∧
    (c ≠ 0 → c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 → 1140 ≤ triW952 c) ∧
    (c ≠ 4 → triW952 c ≤ 1936) ∧
    (c ≠ 4 → c ≠ 6 → triW952 c ≤ 1408) ∧
    (c ≠ 4 → c ≠ 5 → c ≠ 6 → triW952 c ≤ 1236) := by
  match c with
  | 0 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | 1 | 2 => simp [triW952]
  | _ + 10 => simp [triW952]

private theorem sort3Int_cases (u v w : Int) :
    let t := sort3Int u v w
    (t.1 = u ∧ t.2.1 = v ∧ t.2.2 = w) ∨ (t.1 = u ∧ t.2.1 = w ∧ t.2.2 = v) ∨
    (t.1 = v ∧ t.2.1 = u ∧ t.2.2 = w) ∨ (t.1 = v ∧ t.2.1 = w ∧ t.2.2 = u) ∨
    (t.1 = w ∧ t.2.1 = u ∧ t.2.2 = v) ∨ (t.1 = w ∧ t.2.1 = v ∧ t.2.2 = u) := by
  unfold sort3Int
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ w <;> by_cases h3 : u ≤ w <;>
    simp [h1, h2, h3]

private theorem triTag952_gap_rel (u v w : Int) :
    let t := sort3Int u v w
    (triTag952 u v w = 0 → t.2.1 - t.1 = t.2.2 - t.2.1) ∧
    (triTag952 u v w = 4 → 2 * (t.2.1 - t.1) = t.2.2 - t.2.1 ∨ t.2.1 - t.1 = 2 * (t.2.2 - t.2.1)) ∧
    (triTag952 u v w = 5 → 3 * (t.2.1 - t.1) = t.2.2 - t.2.1 ∨ t.2.1 - t.1 = 3 * (t.2.2 - t.2.1)) ∧
    (triTag952 u v w = 6 → 7 * (t.2.1 - t.1) = t.2.2 - t.2.1 ∨ t.2.1 - t.1 = 7 * (t.2.2 - t.2.1)) ∧
    (triTag952 u v w = 7 → 6 * (t.2.1 - t.1) = t.2.2 - t.2.1 ∨ t.2.1 - t.1 = 6 * (t.2.2 - t.2.1)) ∧
    (triTag952 u v w = 8 → 4 * (t.2.1 - t.1) = 3 * (t.2.2 - t.2.1) ∨ 3 * (t.2.1 - t.1) = 4 * (t.2.2 - t.2.1)) ∧
    (triTag952 u v w = 9 → 7 * (t.2.1 - t.1) = 2 * (t.2.2 - t.2.1) ∨ 2 * (t.2.1 - t.1) = 7 * (t.2.2 - t.2.1)) := by
  have hord := sort3Int_ordered u v w
  unfold triTag952
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hord
  dsimp only at hord ⊢
  have hcases := triTagGaps_eq_cases (b - a).natAbs (c - b).natAbs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := hcases.1 h; omega
  · intro h; rcases hcases.2.1 h with h1 | h1 <;> omega
  · intro h; rcases hcases.2.2.1 h with h1 | h1 <;> omega
  · intro h; rcases hcases.2.2.2.1 h with h1 | h1 <;> omega
  · intro h; rcases hcases.2.2.2.2.1 h with h1 | h1 <;> omega
  · intro h; rcases hcases.2.2.2.2.2.1 h with h1 | h1 <;> omega
  · intro h; rcases hcases.2.2.2.2.2.2.1 h with h1 | h1 <;> omega

theorem triTag952_eq0_imp_pos2 (u v w : Int) (h : triTag952 u v w = 0) :
    ∃ r ∈ posAP_2, 2 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (first | exact ⟨4, by decide, by omega⟩ | exact ⟨1, by decide, by omega⟩ | exact ⟨-2, by decide, by omega⟩)

theorem triTag952_eq4_imp_pos168 (u v w : Int) (h : triTag952 u v w = 4) :
    ∃ r ∈ pos12_168, 168 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨504, by decide, by omega⟩ | exact ⟨252, by decide, by omega⟩
           | exact ⟨56, by decide, by omega⟩ | exact ⟨112, by decide, by omega⟩
           | exact ⟨-84, by decide, by omega⟩ | exact ⟨-336, by decide, by omega⟩)

theorem triTag952_eq5_imp_pos168 (u v w : Int) (h : triTag952 u v w = 5) :
    ∃ r ∈ pos13_168, 168 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.2.1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨672, by decide, by omega⟩ | exact ⟨224, by decide, by omega⟩
           | exact ⟨42, by decide, by omega⟩ | exact ⟨126, by decide, by omega⟩
           | exact ⟨-56, by decide, by omega⟩ | exact ⟨-504, by decide, by omega⟩)

theorem triTag952_eq6_imp_pos168 (u v w : Int) (h : triTag952 u v w = 6) :
    ∃ r ∈ pos17_168, 168 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.2.2.1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨1344, by decide, by omega⟩ | exact ⟨192, by decide, by omega⟩
           | exact ⟨21, by decide, by omega⟩ | exact ⟨147, by decide, by omega⟩
           | exact ⟨-24, by decide, by omega⟩ | exact ⟨-1176, by decide, by omega⟩)

theorem triTag952_eq7_imp_pos504 (u v w : Int) (h : triTag952 u v w = 7) :
    ∃ r ∈ pos16_504, 504 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.2.2.2.1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨3528, by decide, by omega⟩ | exact ⟨588, by decide, by omega⟩
           | exact ⟨72, by decide, by omega⟩ | exact ⟨432, by decide, by omega⟩
           | exact ⟨-84, by decide, by omega⟩ | exact ⟨-3024, by decide, by omega⟩)

theorem triTag952_eq8_imp_pos504 (u v w : Int) (h : triTag952 u v w = 8) :
    ∃ r ∈ pos34_504, 504 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.2.2.2.2.1 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨1176, by decide, by omega⟩ | exact ⟨882, by decide, by omega⟩
           | exact ⟨216, by decide, by omega⟩ | exact ⟨288, by decide, by omega⟩
           | exact ⟨-378, by decide, by omega⟩ | exact ⟨-672, by decide, by omega⟩)

theorem triTag952_eq9_imp_pos504 (u v w : Int) (h : triTag952 u v w = 9) :
    ∃ r ∈ pos27_504, 504 * (w - u) = r * (v - u) := by
  have hr := (triTag952_gap_rel u v w).2.2.2.2.2.2 h
  have hc := sort3Int_cases u v w
  rcases hs : sort3Int u v w with ⟨a, b, c⟩
  rw [hs] at hr hc
  dsimp only at hr hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr with hr | hr <;>
    (first | exact ⟨2268, by decide, by omega⟩ | exact ⟨648, by decide, by omega⟩
           | exact ⟨112, by decide, by omega⟩ | exact ⟨392, by decide, by omega⟩
           | exact ⟨-144, by decide, by omega⟩ | exact ⟨-1764, by decide, by omega⟩)

theorem triTag952_in1237AP_imp_pos504 (u v w : Int)
    (h : triTag952 u v w = 0 ∨ triTag952 u v w = 4 ∨ triTag952 u v w = 5 ∨ triTag952 u v w = 6) :
    ∃ r ∈ pos1237AP_504, 504 * (w - u) = r * (v - u) := by
  rcases h with h0 | h4 | h5 | h6
  · rcases triTag952_eq0_imp_pos2 u v w h0 with ⟨r, hr, heq⟩
    have hm : 252 * r ∈ pos1237AP_504 := by
      simp only [posAP_2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    exact ⟨252 * r, hm, by rw [Int.mul_assoc, ← heq]; omega⟩
  · rcases triTag952_eq4_imp_pos168 u v w h4 with ⟨r, hr, heq⟩
    have hm : 3 * r ∈ pos1237AP_504 := by
      simp only [pos12_168, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨3 * r, hm, by rw [Int.mul_assoc, ← heq]; omega⟩
  · rcases triTag952_eq5_imp_pos168 u v w h5 with ⟨r, hr, heq⟩
    have hm : 3 * r ∈ pos1237AP_504 := by
      simp only [pos13_168, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨3 * r, hm, by rw [Int.mul_assoc, ← heq]; omega⟩
  · rcases triTag952_eq6_imp_pos168 u v w h6 with ⟨r, hr, heq⟩
    have hm : 3 * r ∈ pos1237AP_504 := by
      simp only [pos17_168, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨3 * r, hm, by rw [Int.mul_assoc, ← heq]; omega⟩

theorem triTag952_inLight_imp_pos504 (u v w : Int)
    (h : triTag952 u v w = 7 ∨ triTag952 u v w = 8 ∨ triTag952 u v w = 9) :
    ∃ r ∈ posLight_504, 504 * (w - u) = r * (v - u) := by
  rcases h with h7 | h8 | h9
  · rcases triTag952_eq7_imp_pos504 u v w h7 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hr))), heq⟩
  · rcases triTag952_eq8_imp_pos504 u v w h8 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr))), heq⟩
  · rcases triTag952_eq9_imp_pos504 u v w h9 with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩

theorem triTag952_ne3_imp_pos504 (u v w : Int) (h : triTag952 u v w ≠ 3) :
    ∃ r ∈ posAll_504, 504 * (w - u) = r * (v - u) := by
  rcases triTag952_valid u v w with h0 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rcases triTag952_in1237AP_imp_pos504 u v w (Or.inl h0) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
  · exact False.elim (h h3)
  · rcases triTag952_in1237AP_imp_pos504 u v w (Or.inr (Or.inl h4)) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
  · rcases triTag952_in1237AP_imp_pos504 u v w (Or.inr (Or.inr (Or.inl h5))) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
  · rcases triTag952_in1237AP_imp_pos504 u v w (Or.inr (Or.inr (Or.inr h6))) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inl hr), heq⟩
  · rcases triTag952_inLight_imp_pos504 u v w (Or.inl h7) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩
  · rcases triTag952_inLight_imp_pos504 u v w (Or.inr (Or.inl h8)) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩
  · rcases triTag952_inLight_imp_pos504 u v w (Or.inr (Or.inr h9)) with ⟨r, hr, heq⟩
    exact ⟨r, List.mem_append.mpr (Or.inr hr), heq⟩

/-! ## Section 7. Universal Quadruple Lower/Upper Bounds from Face Tags -/

/-- No 4-tuple of positive gaps `(p, q, r)` can have three `1:2` triple faces. -/
theorem no_three_ratio12_faces (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (if 2 * p = q ∨ p = 2 * q then (1 : Nat) else 0) +
    (if 2 * p = q + r ∨ p = 2 * (q + r) then 1 else 0) +
    (if 2 * (p + q) = r ∨ p + q = 2 * r then 1 else 0) +
    (if 2 * q = r ∨ q = 2 * r then 1 else 0) ≤ 2 := by
  split <;> split <;> split <;> split <;> omega

/-- No 4-tuple of positive gaps `(p, q, r)` can have three `1:3` triple faces. -/
theorem no_three_ratio13_faces (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (if 3 * p = q ∨ p = 3 * q then (1 : Nat) else 0) +
    (if 3 * p = q + r ∨ p = 3 * (q + r) then 1 else 0) +
    (if 3 * (p + q) = r ∨ p + q = 3 * r then 1 else 0) +
    (if 3 * q = r ∨ q = 3 * r then 1 else 0) ≤ 2 := by
  split <;> split <;> split <;> split <;> omega

/-- Linear cross-product check: every positive AP-free solution of a `1:7` face equation
    and a second `{1:2, 1:3, 1:7}` face equation has at most 2 faces in `{4, 5, 6}` total! -/
private def faceEqs7 : List (Int × Int × Int) := [
  (7, -1, 0), (1, -7, 0),
  (7, -1, -1), (1, -7, -7),
  (7, 7, -1), (1, 1, -7),
  (0, 7, -1), (0, 1, -7)
]

private def faceEqs456 : List (Int × Int × Int) :=
  faceEqs7 ++ [
    (2, -1, 0), (1, -2, 0), (2, -1, -1), (1, -2, -2),
    (2, 2, -1), (1, 1, -2), (0, 2, -1), (0, 1, -2),
    (3, -1, 0), (1, -3, 0), (3, -1, -1), (1, -3, -3),
    (3, 3, -1), (1, 1, -3), (0, 3, -1), (0, 1, -3)
  ]

private def checkCross7 (e1 e2 : Int × Int × Int) : Bool :=
  let (a1, b1, c1) := e1
  let (a2, b2, c2) := e2
  let px := b1 * c2 - c1 * b2
  let py := c1 * a2 - a1 * c2
  let pz := a1 * b2 - b1 * a2
  let (P, Q, R) := if px < 0 then (-px, -py, -pz) else (px, py, pz)
  if P ≤ 0 || Q ≤ 0 || R ≤ 0 then true
  else
    let p := P.natAbs; let q := Q.natAbs; let r := R.natAbs
    let f0 := triTagGaps p q; let f1 := triTagGaps p (q + r)
    let f2 := triTagGaps (p + q) r; let f3 := triTagGaps q r
    if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 then true
    else
      let cnt := (if f0 == 4 || f0 == 5 || f0 == 6 then 1 else 0) +
                 (if f1 == 4 || f1 == 5 || f1 == 6 then 1 else 0) +
                 (if f2 == 4 || f2 == 5 || f2 == 6 then 1 else 0) +
                 (if f3 == 4 || f3 == 5 || f3 == 6 then 1 else 0)
      cnt ≤ 2

private theorem checkCross7_all :
    faceEqs7.all (fun e1 => faceEqs456.all (fun e2 => checkCross7 e1 e2)) = true := by decide

private theorem cross_proportional (p q r : Nat) (a1 b1 c1 a2 b2 c2 : Int)
    (h1 : a1 * (p : Int) + b1 * (q : Int) + c1 * (r : Int) = 0)
    (h2 : a2 * (p : Int) + b2 * (q : Int) + c2 * (r : Int) = 0) :
    let px := b1 * c2 - c1 * b2
    let py := c1 * a2 - a1 * c2
    let pz := a1 * b2 - b1 * a2
    px * (q : Int) = py * (p : Int) ∧ px * (r : Int) = pz * (p : Int) := by
  dsimp only
  have e1 : c2 * (a1 * (p : Int) + b1 * (q : Int) + c1 * (r : Int)) -
            c1 * (a2 * (p : Int) + b2 * (q : Int) + c2 * (r : Int)) = 0 := by rw [h1, h2]; simp
  have e2 : b2 * (a1 * (p : Int) + b1 * (q : Int) + c1 * (r : Int)) -
            b1 * (a2 * (p : Int) + b2 * (q : Int) + c2 * (r : Int)) = 0 := by rw [h1, h2]; simp
  constructor
  · have hmul : (b1 * c2 - c1 * b2) * (q : Int) - (c1 * a2 - a1 * c2) * (p : Int) =
        c2 * (a1 * (p : Int) + b1 * (q : Int) + c1 * (r : Int)) -
        c1 * (a2 * (p : Int) + b2 * (q : Int) + c2 * (r : Int)) := by
      simp only [Int.mul_add, Int.sub_mul]
      have s1 : b1 * c2 * (q : Int) = c2 * (b1 * (q : Int)) := by ac_rfl
      have s2 : c1 * b2 * (q : Int) = c1 * (b2 * (q : Int)) := by ac_rfl
      have s3 : c1 * a2 * (p : Int) = c1 * (a2 * (p : Int)) := by ac_rfl
      have s4 : a1 * c2 * (p : Int) = c2 * (a1 * (p : Int)) := by ac_rfl
      have s5 : c2 * (c1 * (r : Int)) = c1 * (c2 * (r : Int)) := by ac_rfl
      omega
    omega
  · have hmul : (b1 * c2 - c1 * b2) * (r : Int) - (a1 * b2 - b1 * a2) * (p : Int) =
        b1 * (a2 * (p : Int) + b2 * (q : Int) + c2 * (r : Int)) -
        b2 * (a1 * (p : Int) + b1 * (q : Int) + c1 * (r : Int)) := by
      simp only [Int.mul_add, Int.sub_mul]
      have s1 : b1 * c2 * (r : Int) = b1 * (c2 * (r : Int)) := by ac_rfl
      have s2 : c1 * b2 * (r : Int) = b2 * (c1 * (r : Int)) := by ac_rfl
      have s3 : a1 * b2 * (p : Int) = b2 * (a1 * (p : Int)) := by ac_rfl
      have s4 : b1 * a2 * (p : Int) = b1 * (a2 * (p : Int)) := by ac_rfl
      have s5 : b1 * (b2 * (q : Int)) = b2 * (b1 * (q : Int)) := by ac_rfl
      omega
    omega

private theorem ratio17_at_most_one_other (p q r : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha0 : triTagGaps p q ≠ 0) (ha1 : triTagGaps p (q + r) ≠ 0)
    (ha2 : triTagGaps (p + q) r ≠ 0) (ha3 : triTagGaps q r ≠ 0)
    (hk1 : (if triTagGaps p q == 6 then 1 else 0) + (if triTagGaps p (q + r) == 6 then 1 else 0) +
           (if triTagGaps (p + q) r == 6 then 1 else 0) + (if triTagGaps q r == 6 then 1 else 0) ≥ 1) :
    (if triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6 then 1 else 0) +
    (if triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6 then 1 else 0) +
    (if triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6 then 1 else 0) +
    (if triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6 then 1 else 0) ≤ 2 := by
  -- Extract a `faceEqs7` equation for whichever face is 6, and a non-parallel `faceEqs456` equation from another face in {4,5,6}!
  have mk7_0 : triTagGaps p q = 6 →
      ∃ e ∈ faceEqs7, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.2 = 0 ∧ e.2.1 ≠ 0 := by
    intro h; rcases (triTagGaps_eq_cases p q).2.2.2.1 h with h' | h'
    · exact ⟨(7, -1, 0), by decide, by dsimp only; omega, rfl, by decide⟩
    · exact ⟨(1, -7, 0), by decide, by dsimp only; omega, rfl, by decide⟩
  have mk7_1 : triTagGaps p (q + r) = 6 →
      ∃ e ∈ faceEqs7, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.1 = e.2.2 ∧ e.2.2 ≠ 0 := by
    intro h; rcases (triTagGaps_eq_cases p (q + r)).2.2.2.1 h with h' | h'
    · exact ⟨(7, -1, -1), by decide, by dsimp only; omega, rfl, by decide⟩
    · exact ⟨(1, -7, -7), by decide, by dsimp only; omega, rfl, by decide⟩
  have mk7_2 : triTagGaps (p + q) r = 6 →
      ∃ e ∈ faceEqs7, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.1 > 0 ∧ e.2.2 < 0 := by
    intro h; rcases (triTagGaps_eq_cases (p + q) r).2.2.2.1 h with h' | h'
    · exact ⟨(7, 7, -1), by decide, by dsimp only; omega, by decide, by decide⟩
    · exact ⟨(1, 1, -7), by decide, by dsimp only; omega, by decide, by decide⟩
  have mk7_3 : triTagGaps q r = 6 →
      ∃ e ∈ faceEqs7, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.1 > 0 ∧ e.2.2 < 0 := by
    intro h; rcases (triTagGaps_eq_cases q r).2.2.2.1 h with h' | h'
    · exact ⟨(0, 7, -1), by decide, by dsimp only; omega, by decide, by decide⟩
    · exact ⟨(0, 1, -7), by decide, by dsimp only; omega, by decide, by decide⟩
  have mk456_0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = true →
      ∃ e ∈ faceEqs456, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.2 = 0 ∧ e.2.1 ≠ 0 := by
    intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · rcases (triTagGaps_eq_cases p q).2.1 h with h' | h'
      · exact ⟨(2, -1, 0), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -2, 0), by decide, by dsimp only; omega, rfl, by decide⟩
    · rcases (triTagGaps_eq_cases p q).2.2.1 h with h' | h'
      · exact ⟨(3, -1, 0), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -3, 0), by decide, by dsimp only; omega, rfl, by decide⟩
    · rcases (triTagGaps_eq_cases p q).2.2.2.1 h with h' | h'
      · exact ⟨(7, -1, 0), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -7, 0), by decide, by dsimp only; omega, rfl, by decide⟩
  have mk456_1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true →
      ∃ e ∈ faceEqs456, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.1 = e.2.2 ∧ e.2.2 ≠ 0 := by
    intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · rcases (triTagGaps_eq_cases p (q + r)).2.1 h with h' | h'
      · exact ⟨(2, -1, -1), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -2, -2), by decide, by dsimp only; omega, rfl, by decide⟩
    · rcases (triTagGaps_eq_cases p (q + r)).2.2.1 h with h' | h'
      · exact ⟨(3, -1, -1), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -3, -3), by decide, by dsimp only; omega, rfl, by decide⟩
    · rcases (triTagGaps_eq_cases p (q + r)).2.2.2.1 h with h' | h'
      · exact ⟨(7, -1, -1), by decide, by dsimp only; omega, rfl, by decide⟩
      · exact ⟨(1, -7, -7), by decide, by dsimp only; omega, rfl, by decide⟩
  have mk456_2 : (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6) = true →
      ∃ e ∈ faceEqs456, e.1 * (p : Int) + e.2.1 * (q : Int) + e.2.2 * (r : Int) = 0 ∧ e.2.2 ≠ e.2.1 ∧ e.2.2 ≠ 0 := by
    intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · rcases (triTagGaps_eq_cases (p + q) r).2.1 h with h' | h'
      · exact ⟨(2, 2, -1), by decide, by dsimp only; omega, by decide, by decide⟩
      · exact ⟨(1, 1, -2), by decide, by dsimp only; omega, by decide, by decide⟩
    · rcases (triTagGaps_eq_cases (p + q) r).2.2.1 h with h' | h'
      · exact ⟨(3, 3, -1), by decide, by dsimp only; omega, by decide, by decide⟩
      · exact ⟨(1, 1, -3), by decide, by dsimp only; omega, by decide, by decide⟩
    · rcases (triTagGaps_eq_cases (p + q) r).2.2.2.1 h with h' | h'
      · exact ⟨(7, 7, -1), by decide, by dsimp only; omega, by decide, by decide⟩
      · exact ⟨(1, 1, -7), by decide, by dsimp only; omega, by decide, by decide⟩
  -- Key step: given e1 ∈ faceEqs7 and e2 ∈ faceEqs456 with nonzero cross-product `px ≠ 0`, `checkCross7` gives cnt ≤ 2!
  have finish : ∀ e1 ∈ faceEqs7, ∀ e2 ∈ faceEqs456,
      e1.1 * (p : Int) + e1.2.1 * (q : Int) + e1.2.2 * (r : Int) = 0 →
      e2.1 * (p : Int) + e2.2.1 * (q : Int) + e2.2.2 * (r : Int) = 0 →
      e1.2.1 * e2.2.2 - e1.2.2 * e2.2.1 ≠ 0 →
      (if triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6 then 1 else 0) +
      (if triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6 then 1 else 0) +
      (if triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6 then 1 else 0) +
      (if triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6 then 1 else 0) ≤ 2 := by
    intro e1 he1 e2 he2 h1 h2 hpx
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp checkCross7_all e1 he1) e2 he2
    rcases e1 with ⟨a1, b1, c1⟩; rcases e2 with ⟨a2, b2, c2⟩
    have hcp := cross_proportional p q r a1 b1 c1 a2 b2 c2 h1 h2
    dsimp only at hcp hpx
    unfold checkCross7 at hchk
    dsimp only at hchk
    let px := b1 * c2 - c1 * b2
    let py := c1 * a2 - a1 * c2
    let pz := a1 * b2 - b1 * a2
    have hsign : ∀ P Q R : Int, 0 < P → P * (q : Int) = Q * (p : Int) → P * (r : Int) = R * (p : Int) →
        0 < Q ∧ 0 < R ∧
        triTagGaps p q = triTagGaps P.natAbs Q.natAbs ∧
        triTagGaps p (q + r) = triTagGaps P.natAbs (Q.natAbs + R.natAbs) ∧
        triTagGaps (p + q) r = triTagGaps (P.natAbs + Q.natAbs) R.natAbs ∧
        triTagGaps q r = triTagGaps Q.natAbs R.natAbs := by
      intro P Q R hP hPQ hPR
      have hQpos : 0 < Q := by
        have hpos : 0 < P * (q : Int) := Int.mul_pos hP (by omega)
        rw [hPQ] at hpos
        by_cases hq' : 0 < Q; · exact hq'
        · have hle : Q * (p : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      have hRpos : 0 < R := by
        have hpos : 0 < P * (r : Int) := Int.mul_pos hP (by omega)
        rw [hPR] at hpos
        by_cases hr' : 0 < R; · exact hr'
        · have hle : R * (p : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      have eq1 : P.natAbs * q = p * Q.natAbs := by
        have : ((P.natAbs * q : Nat) : Int) = ((p * Q.natAbs : Nat) : Int) := by
          simp only [Int.natCast_mul]; rw [show (P.natAbs : Int) = P by omega, show (Q.natAbs : Int) = Q by omega]
          rw [hPQ, Int.mul_comm]
        exact Int.ofNat.inj this
      have eq2 : P.natAbs * r = p * R.natAbs := by
        have : ((P.natAbs * r : Nat) : Int) = ((p * R.natAbs : Nat) : Int) := by
          simp only [Int.natCast_mul]; rw [show (P.natAbs : Int) = P by omega, show (R.natAbs : Int) = R by omega]
          rw [hPR, Int.mul_comm]
        exact Int.ofNat.inj this
      have hPn : 0 < P.natAbs := by omega
      have t0 : triTagGaps p q = triTagGaps P.natAbs Q.natAbs := by
        rw [← triTagGaps_scale P.natAbs p q hPn, eq1, Nat.mul_comm P.natAbs p, triTagGaps_scale p P.natAbs Q.natAbs hp]
      have t1 : triTagGaps p (q + r) = triTagGaps P.natAbs (Q.natAbs + R.natAbs) := by
        rw [← triTagGaps_scale P.natAbs p (q + r) hPn, Nat.mul_add, eq1, eq2, ← Nat.mul_add, Nat.mul_comm P.natAbs p,
            triTagGaps_scale p P.natAbs (Q.natAbs + R.natAbs) hp]
      have t2 : triTagGaps (p + q) r = triTagGaps (P.natAbs + Q.natAbs) R.natAbs := by
        rw [← triTagGaps_scale P.natAbs (p + q) r hPn, Nat.mul_add, eq1, eq2, Nat.mul_comm P.natAbs p, ← Nat.mul_add,
            triTagGaps_scale p (P.natAbs + Q.natAbs) R.natAbs hp]
      have t3 : triTagGaps q r = triTagGaps Q.natAbs R.natAbs := by
        rw [← triTagGaps_scale P.natAbs q r hPn, eq1, eq2, triTagGaps_scale p Q.natAbs R.natAbs hp]
      exact ⟨hQpos, hRpos, t0, t1, t2, t3⟩
    by_cases hneg : b1 * c2 - c1 * b2 < 0
    · simp only [hneg, ↓reduceIte] at hchk
      have hP : 0 < -(b1 * c2 - c1 * b2) := by omega
      have hs := hsign (-(b1 * c2 - c1 * b2)) (-(c1 * a2 - a1 * c2)) (-(a1 * b2 - b1 * a2)) hP
        (by rw [Int.neg_mul, Int.neg_mul, hcp.1]) (by rw [Int.neg_mul, Int.neg_mul, hcp.2])
      have hc1 : (decide (-(b1 * c2 - c1 * b2) ≤ 0) || decide (-(c1 * a2 - a1 * c2) ≤ 0) || decide (-(a1 * b2 - b1 * a2) ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hc1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rw [← hs.2.2.1, ← hs.2.2.2.1, ← hs.2.2.2.2.1, ← hs.2.2.2.2.2] at hchk
      have hc2 : (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 || triTagGaps (p + q) r == 0 || triTagGaps q r == 0) = false := by
        simp [beq_false_of_ne ha0, beq_false_of_ne ha1, beq_false_of_ne ha2, beq_false_of_ne ha3]
      rw [hc2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hneg, ↓reduceIte] at hchk
      have hP : 0 < b1 * c2 - c1 * b2 := by omega
      have hs := hsign (b1 * c2 - c1 * b2) (c1 * a2 - a1 * c2) (a1 * b2 - b1 * a2) hP hcp.1 hcp.2
      have hc1 : (decide (b1 * c2 - c1 * b2 ≤ 0) || decide (c1 * a2 - a1 * c2 ≤ 0) || decide (a1 * b2 - b1 * a2 ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hc1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rw [← hs.2.2.1, ← hs.2.2.2.1, ← hs.2.2.2.2.1, ← hs.2.2.2.2.2] at hchk
      have hc2 : (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 || triTagGaps (p + q) r == 0 || triTagGaps q r == 0) = false := by
        simp [beq_false_of_ne ha0, beq_false_of_ne ha1, beq_false_of_ne ha2, beq_false_of_ne ha3]
      rw [hc2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
      exact hchk
  have hle1 : ∀ b : Bool, (if b = true then (1 : Nat) else 0) ≤ 1 := by intro b; cases b <;> decide
  have b0 := hle1 (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6)
  have b1 := hle1 (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6)
  have b2 := hle1 (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6)
  have b3 := hle1 (triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6)
  by_cases hle2 :
      (if triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6 then 1 else 0) +
      (if triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6 then 1 else 0) +
      (if triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6 then 1 else 0) +
      (if triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6 then 1 else 0) ≤ 2
  · exact hle2
  · have hge3 :
        (if triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6 then 1 else 0) +
        (if triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6 then 1 else 0) +
        (if triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6 then 1 else 0) +
        (if triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6 then 1 else 0) ≥ 3 := by omega
    by_cases e0 : triTagGaps p q = 6
    · rcases mk7_0 e0 with ⟨v1, hv1, h1, hv1c0, hv1b⟩
      by_cases m1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true
      · rcases mk456_1 m1 with ⟨v2, hv2, h2, _, hc2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hv1c0]; intro h; have : v1.2.1 * v2.2.2 = 0 := by omega
          exact (Int.mul_eq_zero.mp this).elim hv1b hc2)
      · have m2 : (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6) = true := by
          have hf1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = false := Bool.eq_false_iff.mpr m1
          simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hge3
          by_cases hm2 : (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6) = true
          · exact hm2
          · simp only [Bool.eq_false_iff.mpr hm2, Bool.false_eq_true, ↓reduceIte] at hge3; omega
        rcases mk456_2 m2 with ⟨v2, hv2, h2, _, hc2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hv1c0]; intro h; have : v1.2.1 * v2.2.2 = 0 := by omega
          exact (Int.mul_eq_zero.mp this).elim hv1b hc2)
    by_cases e1 : triTagGaps p (q + r) = 6
    · rcases mk7_1 e1 with ⟨v1, hv1, h1, hv1bc, hv1c⟩
      by_cases m0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = true
      · rcases mk456_0 m0 with ⟨v2, hv2, h2, hc2, hb2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hc2]; intro h; have : v1.2.2 * v2.2.1 = 0 := by omega
          exact (Int.mul_eq_zero.mp this).elim hv1c hb2)
      · have m2 : (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6) = true := by
          have hf0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = false := Bool.eq_false_iff.mpr m0
          simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hge3
          by_cases hm2 : (triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6) = true
          · exact hm2
          · simp only [Bool.eq_false_iff.mpr hm2, Bool.false_eq_true, ↓reduceIte] at hge3; omega
        rcases mk456_2 m2 with ⟨v2, hv2, h2, hdiff, _⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hv1bc]; intro h
          have : v1.2.2 * (v2.2.2 - v2.2.1) = 0 := by rw [Int.mul_sub]; omega
          exact (Int.mul_eq_zero.mp this).elim hv1c (fun hb => hdiff (by omega)))
    by_cases e2 : triTagGaps (p + q) r = 6
    · rcases mk7_2 e2 with ⟨v1, hv1, h1, hv1b, hv1c⟩
      by_cases m0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = true
      · rcases mk456_0 m0 with ⟨v2, hv2, h2, hc2, hb2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hc2]; intro h; have : v1.2.2 * v2.2.1 = 0 := by omega
          exact (Int.mul_eq_zero.mp this).elim (by omega) hb2)
      · have m1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true := by
          have hf0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = false := Bool.eq_false_iff.mpr m0
          simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hge3
          by_cases hm1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true
          · exact hm1
          · simp only [Bool.eq_false_iff.mpr hm1, Bool.false_eq_true, ↓reduceIte] at hge3; omega
        rcases mk456_1 m1 with ⟨v2, hv2, h2, hbc2, hc2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hbc2]; intro h
          have : (v1.2.1 - v1.2.2) * v2.2.2 = 0 := by rw [Int.sub_mul]; omega
          exact (Int.mul_eq_zero.mp this).elim (by omega) hc2)
    · have e3 : triTagGaps q r = 6 := by
        by_cases h3 : triTagGaps q r = 6; · exact h3
        · simp [beq_false_of_ne e0, beq_false_of_ne e1, beq_false_of_ne e2, beq_false_of_ne h3] at hk1
      rcases mk7_3 e3 with ⟨v1, hv1, h1, hv1b, hv1c⟩
      by_cases m0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = true
      · rcases mk456_0 m0 with ⟨v2, hv2, h2, hc2, hb2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hc2]; intro h; have : v1.2.2 * v2.2.1 = 0 := by omega
          exact (Int.mul_eq_zero.mp this).elim (by omega) hb2)
      · have m1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true := by
          have hf0 : (triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6) = false := Bool.eq_false_iff.mpr m0
          simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hge3
          by_cases hm1 : (triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6) = true
          · exact hm1
          · simp only [Bool.eq_false_iff.mpr hm1, Bool.false_eq_true, ↓reduceIte] at hge3; omega
        rcases mk456_1 m1 with ⟨v2, hv2, h2, hbc2, hc2⟩
        exact finish v1 hv1 v2 hv2 h1 h2 (by
          rw [hbc2]; intro h
          have : (v1.2.1 - v1.2.2) * v2.2.2 = 0 := by rw [Int.sub_mul]; omega
          exact (Int.mul_eq_zero.mp this).elim (by omega) hc2)

/-- Universal face-only lower bound on `quadW952`. -/
def quadMinLB (f0 f1 f2 f3 : Nat) : Int :=
  if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 then 0
  else
    let i := (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0)
    let j := (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
             (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0)
    if 2 ≤ i then 568
    else if i == 1 then (if j == 0 then 212 else 88)
    else 88

/-- Universal face-only upper bound on `quadW952`. -/
def quadMaxUB (f0 f1 f2 f3 : Nat) : Int :=
  if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 then 0
  else
    let i := (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0)
    let j := (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
             (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0)
    let k := (if f0 == 6 then 1 else 0) + (if f1 == 6 then 1 else 0) +
             (if f2 == 6 then 1 else 0) + (if f3 == 6 then 1 else 0)
    if 2 ≤ i then (if 2 ≤ j then 1320 else 1024)
    else if i == 1 then (if 1 ≤ k then 672 else 364)
    else (if 2 ≤ k then 968 else 88)

private theorem hijk_arith (i j k : Nat) (hi : i ≤ 2) (hj : j ≤ 2)
    (h4 : i + j + k ≤ 4) (hk : k ≥ 1 → i + j + k ≤ 2) :
    (i = 2 ∧ j = 0 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 2 ∧ j = 2 ∧ k = 0) ∨
    (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨
    (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) ∨
    (i = 0 ∧ j = 0 ∧ k = 0) := by
  have hk2 : k ≤ 2 := by
    by_cases h : k = 0
    · omega
    · have := hk (by omega); omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
    first | (have := hk (by omega); omega) | omega | decide

theorem quad_ijk_valid_of_pos (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    let f0 := triTagGaps p q
    let f1 := triTagGaps p (q + r)
    let f2 := triTagGaps (p + q) r
    let f3 := triTagGaps q r
    f0 = 0 ∨ f1 = 0 ∨ f2 = 0 ∨ f3 = 0 ∨
    let i := (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0)
    let j := (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
             (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0)
    let k := (if f0 == 6 then 1 else 0) + (if f1 == 6 then 1 else 0) +
             (if f2 == 6 then 1 else 0) + (if f3 == 6 then 1 else 0)
    (i = 2 ∧ j = 0 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 2 ∧ j = 2 ∧ k = 0) ∨
    (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨
    (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨
    (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) ∨
    (i = 0 ∧ j = 0 ∧ k = 0) := by
  dsimp only
  by_cases ha0 : triTagGaps p q = 0; · exact Or.inl ha0
  by_cases ha1 : triTagGaps p (q + r) = 0; · exact Or.inr (Or.inl ha1)
  by_cases ha2 : triTagGaps (p + q) r = 0; · exact Or.inr (Or.inr (Or.inl ha2))
  by_cases ha3 : triTagGaps q r = 0; · exact Or.inr (Or.inr (Or.inr (Or.inl ha3)))
  right; right; right; right
  have h12 := no_three_ratio12_faces p q r hp hq hr
  have h13 := no_three_ratio13_faces p q r hp hq hr
  have imp4 : ∀ u v : Nat, (if triTagGaps u v == 4 then (1 : Nat) else 0) ≤
      (if 2 * u = v ∨ u = 2 * v then 1 else 0) := by
    intro u v; by_cases h : triTagGaps u v = 4
    · have := (triTagGaps_eq_cases u v).2.1 h; simp [h, this]
    · simp [beq_false_of_ne h]
  have imp5 : ∀ u v : Nat, (if triTagGaps u v == 5 then (1 : Nat) else 0) ≤
      (if 3 * u = v ∨ u = 3 * v then 1 else 0) := by
    intro u v; by_cases h : triTagGaps u v = 5
    · have := (triTagGaps_eq_cases u v).2.2.1 h; simp [h, this]
    · simp [beq_false_of_ne h]
  have hi_le2 : (if triTagGaps p q == 4 then 1 else 0) + (if triTagGaps p (q + r) == 4 then 1 else 0) +
                (if triTagGaps (p + q) r == 4 then 1 else 0) + (if triTagGaps q r == 4 then 1 else 0) ≤ 2 := by
    have := imp4 p q; have := imp4 p (q + r); have := imp4 (p + q) r; have := imp4 q r; omega
  have hj_le2 : (if triTagGaps p q == 5 then 1 else 0) + (if triTagGaps p (q + r) == 5 then 1 else 0) +
                (if triTagGaps (p + q) r == 5 then 1 else 0) + (if triTagGaps q r == 5 then 1 else 0) ≤ 2 := by
    have := imp5 p q; have := imp5 p (q + r); have := imp5 (p + q) r; have := imp5 q r; omega
  have hsum_eq : ∀ c : Nat,
      (if c == 4 then (1 : Nat) else 0) + (if c == 5 then 1 else 0) + (if c == 6 then 1 else 0) =
      (if c == 4 || c == 5 || c == 6 then 1 else 0) := by
    intro c; by_cases h4 : c = 4 <;> by_cases h5 : c = 5 <;> by_cases h6 : c = 6 <;> simp_all
  have hs0 := hsum_eq (triTagGaps p q); have hs1 := hsum_eq (triTagGaps p (q + r))
  have hs2 := hsum_eq (triTagGaps (p + q) r); have hs3 := hsum_eq (triTagGaps q r)
  have hk_imp := ratio17_at_most_one_other p q r hp hq hr ha0 ha1 ha2 ha3
  have hle4 :
      ((if triTagGaps p q == 4 then 1 else 0) + (if triTagGaps p (q + r) == 4 then 1 else 0) +
       (if triTagGaps (p + q) r == 4 then 1 else 0) + (if triTagGaps q r == 4 then 1 else 0)) +
      ((if triTagGaps p q == 5 then 1 else 0) + (if triTagGaps p (q + r) == 5 then 1 else 0) +
       (if triTagGaps (p + q) r == 5 then 1 else 0) + (if triTagGaps q r == 5 then 1 else 0)) +
      ((if triTagGaps p q == 6 then 1 else 0) + (if triTagGaps p (q + r) == 6 then 1 else 0) +
       (if triTagGaps (p + q) r == 6 then 1 else 0) + (if triTagGaps q r == 6 then 1 else 0)) ≤ 4 := by
    have b0 : (if triTagGaps p q == 4 || triTagGaps p q == 5 || triTagGaps p q == 6 then (1 : Nat) else 0) ≤ 1 := by split <;> omega
    have b1 : (if triTagGaps p (q + r) == 4 || triTagGaps p (q + r) == 5 || triTagGaps p (q + r) == 6 then (1 : Nat) else 0) ≤ 1 := by split <;> omega
    have b2 : (if triTagGaps (p + q) r == 4 || triTagGaps (p + q) r == 5 || triTagGaps (p + q) r == 6 then (1 : Nat) else 0) ≤ 1 := by split <;> omega
    have b3 : (if triTagGaps q r == 4 || triTagGaps q r == 5 || triTagGaps q r == 6 then (1 : Nat) else 0) ≤ 1 := by split <;> omega
    omega
  exact hijk_arith _ _ _ hi_le2 hj_le2 hle4 (fun hk => by have := hk_imp hk; omega)

private theorem triTagGaps_scale_eq (s a b u v : Nat) (hs : 0 < s) (hu : u = s * a) (hv : v = s * b) :
    triTagGaps u v = triTagGaps a b := by
  rw [hu, hv, triTagGaps_scale s a b hs]

private theorem triTagGaps_scale2_eq (s a b u v : Nat) (hs : 0 < s) (hu : 2 * u = s * a) (hv : 2 * v = s * b) :
    triTagGaps u v = triTagGaps a b := by
  rw [← triTagGaps_scale 2 u v (by omega), hu, hv, triTagGaps_scale s a b hs]

private theorem quadW952Gaps_bounds_of_le (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpr : p ≤ r) :
    quadMinLB (triTagGaps p q) (triTagGaps p (q + r)) (triTagGaps (p + q) r) (triTagGaps q r) ≤
      quadW952Gaps p q r ∧
    quadW952Gaps p q r ≤
      quadMaxUB (triTagGaps p q) (triTagGaps p (q + r)) (triTagGaps (p + q) r) (triTagGaps q r) := by
  have hval := quad_ijk_valid_of_pos p q r hp hq hr
  unfold quadW952Gaps quadMinLB quadMaxUB
  dsimp only at hval ⊢
  by_cases hap : (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 ||
                  triTagGaps (p + q) r == 0 || triTagGaps q r == 0) = true
  · simp [hap]
  · have hapf : (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 ||
                 triTagGaps (p + q) r == 0 || triTagGaps q r == 0) = false := Bool.eq_false_iff.mpr hap
    simp only [hapf, Bool.false_eq_true, ↓reduceIte, hpr]
    have hne0 : triTagGaps p q ≠ 0 := by intro h; apply hap; simp [h]
    have hne1 : triTagGaps p (q + r) ≠ 0 := by intro h; apply hap; simp [h]
    have hne2 : triTagGaps (p + q) r ≠ 0 := by intro h; apply hap; simp [h]
    have hne3 : triTagGaps q r ≠ 0 := by intro h; apply hap; simp [h]
    have hijk := (((hval.resolve_left hne0).resolve_left hne1).resolve_left hne2).resolve_left hne3
    by_cases h_only2 :
        (((if triTagGaps p q == 4 then 1 else 0) + (if triTagGaps p (q + r) == 4 then 1 else 0) +
          (if triTagGaps (p + q) r == 4 then 1 else 0) + (if triTagGaps q r == 4 then 1 else 0) == 1) &&
         ((if triTagGaps p q != 3 then 1 else 0) + (if triTagGaps p (q + r) != 3 then 1 else 0) +
          (if triTagGaps (p + q) r != 3 then 1 else 0) + (if triTagGaps q r != 3 then 1 else 0) == 1)) = true
    · simp only [h_only2, ↓reduceIte]
      have ho := (Bool.and_eq_true _ _).mp h_only2
      have hi1 := beq_iff_eq.mp ho.1
      have hng1 := beq_iff_eq.mp ho.2
      have hj0 : (if triTagGaps p q == 5 then 1 else 0) + (if triTagGaps p (q + r) == 5 then 1 else 0) +
                 (if triTagGaps (p + q) r == 5 then 1 else 0) + (if triTagGaps q r == 5 then 1 else 0) = 0 := by
        have h1 : ∀ c : Nat, (if c == 4 then 1 else 0) + (if c == 5 then 1 else 0) ≤ (if c != 3 then 1 else 0) := by
          intro c; by_cases h4 : c = 4 <;> by_cases h5 : c = 5 <;> by_cases h3 : c = 3 <;> simp_all
        have := h1 (triTagGaps p q); have := h1 (triTagGaps p (q + r))
        have := h1 (triTagGaps (p + q) r); have := h1 (triTagGaps q r)
        omega
      have hk0 : (if triTagGaps p q == 6 then 1 else 0) + (if triTagGaps p (q + r) == 6 then 1 else 0) +
                 (if triTagGaps (p + q) r == 6 then 1 else 0) + (if triTagGaps q r == 6 then 1 else 0) = 0 := by
        have h1 : ∀ c : Nat, (if c == 4 then 1 else 0) + (if c == 6 then 1 else 0) ≤ (if c != 3 then 1 else 0) := by
          intro c; by_cases h4 : c = 4 <;> by_cases h6 : c = 6 <;> by_cases h3 : c = 3 <;> simp_all
        have := h1 (triTagGaps p q); have := h1 (triTagGaps p (q + r))
        have := h1 (triTagGaps (p + q) r); have := h1 (triTagGaps q r)
        omega
      rw [hi1, hj0, hk0]; decide
    · simp only [Bool.eq_false_iff.mpr h_only2, Bool.false_eq_true, ↓reduceIte]
      by_cases he1 : (q == 3 * p && r == 2 * p) = true
      · simp only [he1, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he1
        have e0 : triTagGaps p q = 5 := by rw [triTagGaps_scale_eq p 1 3 p q hp (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 3 := by rw [triTagGaps_scale_eq p 1 5 p (q + r) hp (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 4 := by rw [triTagGaps_scale_eq p 4 2 (p + q) r hp (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 3 := by rw [triTagGaps_scale_eq p 3 2 q r hp (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he1, Bool.false_eq_true, ↓reduceIte]
      by_cases he2 : (p == 2 * q && r == 5 * q) = true
      · simp only [he2, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he2
        have e0 : triTagGaps p q = 4 := by rw [triTagGaps_scale_eq q 2 1 p q hq (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 5 := by rw [triTagGaps_scale_eq q 2 6 p (q + r) hq (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 3 := by rw [triTagGaps_scale_eq q 3 5 (p + q) r hq (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 3 := by rw [triTagGaps_scale_eq q 1 5 q r hq (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he2, Bool.false_eq_true, ↓reduceIte]
      by_cases he3 : (q == 2 * p && 2 * r == 3 * p) = true
      · simp only [he3, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he3
        have e0 : triTagGaps p q = 4 := by rw [triTagGaps_scale_eq p 1 2 p q hp (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 9 := by rw [triTagGaps_scale2_eq p 2 7 p (q + r) hp (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 4 := by rw [triTagGaps_scale2_eq p 6 3 (p + q) r hp (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 8 := by rw [triTagGaps_scale2_eq p 4 3 q r hp (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he3, Bool.false_eq_true, ↓reduceIte]
      by_cases he4 : (p == 2 * q && r == 6 * q) = true
      · simp only [he4, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he4
        have e0 : triTagGaps p q = 4 := by rw [triTagGaps_scale_eq q 2 1 p q hq (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 9 := by rw [triTagGaps_scale_eq q 2 7 p (q + r) hq (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 4 := by rw [triTagGaps_scale_eq q 3 6 (p + q) r hq (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 7 := by rw [triTagGaps_scale_eq q 1 6 q r hq (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he4, Bool.false_eq_true, ↓reduceIte]
      by_cases he5 : (q == 2 * p && r == 4 * p) = true
      · simp only [he5, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he5
        have e0 : triTagGaps p q = 4 := by rw [triTagGaps_scale_eq p 1 2 p q hp (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 7 := by rw [triTagGaps_scale_eq p 1 6 p (q + r) hp (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 8 := by rw [triTagGaps_scale_eq p 3 4 (p + q) r hp (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 4 := by rw [triTagGaps_scale_eq p 2 4 q r hp (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he5, Bool.false_eq_true, ↓reduceIte]
      by_cases he6 : (q == 2 * p && r == 6 * p) = true
      · simp only [he6, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he6
        have e0 : triTagGaps p q = 4 := by rw [triTagGaps_scale_eq p 1 2 p q hp (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 3 := by rw [triTagGaps_scale_eq p 1 8 p (q + r) hp (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 4 := by rw [triTagGaps_scale_eq p 3 6 (p + q) r hp (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 5 := by rw [triTagGaps_scale_eq p 2 6 q r hp (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he6, Bool.false_eq_true, ↓reduceIte]
      by_cases he7 : (p == 3 * q && r == 8 * q) = true
      · simp only [he7, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at he7
        have e0 : triTagGaps p q = 5 := by rw [triTagGaps_scale_eq q 3 1 p q hq (by omega) (by omega)]; decide
        have e1 : triTagGaps p (q + r) = 5 := by rw [triTagGaps_scale_eq q 3 9 p (q + r) hq (by omega) (by omega)]; decide
        have e2 : triTagGaps (p + q) r = 4 := by rw [triTagGaps_scale_eq q 4 8 (p + q) r hq (by omega) (by omega)]; decide
        have e3 : triTagGaps q r = 3 := by rw [triTagGaps_scale_eq q 1 8 q r hq (by omega) (by omega)]; decide
        rw [e0, e1, e2, e3]; decide
      simp only [Bool.eq_false_iff.mpr he7, Bool.false_eq_true, ↓reduceIte]
      rcases hijk with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
                       ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ |
                       ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ <;>
        (rw [hi, hj, hk]; decide)

theorem quadMinLB_perm (f0 f1 f2 f3 g0 g1 g2 g3 : Nat)
    (h0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = (g0 == 0 || g1 == 0 || g2 == 0 || g3 == 0))
    (h4 : (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
          (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0) =
          (if g0 == 4 then 1 else 0) + (if g1 == 4 then 1 else 0) +
          (if g2 == 4 then 1 else 0) + (if g3 == 4 then 1 else 0))
    (h5 : (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
          (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0) =
          (if g0 == 5 then 1 else 0) + (if g1 == 5 then 1 else 0) +
          (if g2 == 5 then 1 else 0) + (if g3 == 5 then 1 else 0)) :
    quadMinLB f0 f1 f2 f3 = quadMinLB g0 g1 g2 g3 := by
  unfold quadMinLB; simp only [h0, h4, h5]

theorem quadMaxUB_perm (f0 f1 f2 f3 g0 g1 g2 g3 : Nat)
    (h0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = (g0 == 0 || g1 == 0 || g2 == 0 || g3 == 0))
    (h4 : (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
          (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0) =
          (if g0 == 4 then 1 else 0) + (if g1 == 4 then 1 else 0) +
          (if g2 == 4 then 1 else 0) + (if g3 == 4 then 1 else 0))
    (h5 : (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
          (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0) =
          (if g0 == 5 then 1 else 0) + (if g1 == 5 then 1 else 0) +
          (if g2 == 5 then 1 else 0) + (if g3 == 5 then 1 else 0))
    (h6 : (if f0 == 6 then 1 else 0) + (if f1 == 6 then 1 else 0) +
          (if f2 == 6 then 1 else 0) + (if f3 == 6 then 1 else 0) =
          (if g0 == 6 then 1 else 0) + (if g1 == 6 then 1 else 0) +
          (if g2 == 6 then 1 else 0) + (if g3 == 6 then 1 else 0)) :
    quadMaxUB f0 f1 f2 f3 = quadMaxUB g0 g1 g2 g3 := by
  unfold quadMaxUB; simp only [h0, h4, h5, h6]

theorem quadW952Gaps_bounds (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    quadMinLB (triTagGaps p q) (triTagGaps p (q + r)) (triTagGaps (p + q) r) (triTagGaps q r) ≤
      quadW952Gaps p q r ∧
    quadW952Gaps p q r ≤
      quadMaxUB (triTagGaps p q) (triTagGaps p (q + r)) (triTagGaps (p + q) r) (triTagGaps q r) := by
  by_cases hpr : p ≤ r
  · exact quadW952Gaps_bounds_of_le p q r hp hq hr hpr
  · have hrev := quadW952Gaps_bounds_of_le r q p hr hq hp (by omega)
    rw [quadW952Gaps_rev] at hrev
    have rf0 : triTagGaps r q = triTagGaps q r := triTagGaps_comm r q
    have rf1 : triTagGaps r (q + p) = triTagGaps (p + q) r := by rw [Nat.add_comm q p, triTagGaps_comm]
    have rf2 : triTagGaps (r + q) p = triTagGaps p (q + r) := by rw [Nat.add_comm r q, triTagGaps_comm]
    have rf3 : triTagGaps q p = triTagGaps p q := triTagGaps_comm q p
    rw [rf0, rf1, rf2, rf3] at hrev
    have hor : (triTagGaps q r == 0 || triTagGaps (p + q) r == 0 || triTagGaps p (q + r) == 0 || triTagGaps p q == 0) =
               (triTagGaps p q == 0 || triTagGaps p (q + r) == 0 || triTagGaps (p + q) r == 0 || triTagGaps q r == 0) := by
      cases (triTagGaps p q == 0) <;> cases (triTagGaps p (q + r) == 0) <;>
      cases (triTagGaps (p + q) r == 0) <;> cases (triTagGaps q r == 0) <;> rfl
    have hlb := quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega)
    have hub := quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)
    rw [hlb, hub] at hrev
    exact hrev

/-- Universal face-only bounds on `quadW952 a b c d` for ANY four distinct integers (any order!). -/
private theorem quadW952_bounds_sorted (x0 x1 x2 x3 : Int)
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) :
    quadMinLB (triTag952 x0 x1 x2) (triTag952 x0 x1 x3) (triTag952 x0 x2 x3) (triTag952 x1 x2 x3) ≤ quadW952 x0 x1 x2 x3 ∧
    quadW952 x0 x1 x2 x3 ≤ quadMaxUB (triTag952 x0 x1 x2) (triTag952 x0 x1 x3) (triTag952 x0 x2 x3) (triTag952 x1 x2 x3) ∧
    (if triTag952 x0 x1 x2 == 4 then 1 else 0) + (if triTag952 x0 x1 x3 == 4 then 1 else 0) +
    (if triTag952 x0 x2 x3 == 4 then 1 else 0) + (if triTag952 x1 x2 x3 == 4 then 1 else 0) ≤ 2 := by
  have hp : 0 < (x1 - x0).natAbs := by omega
  have hq : 0 < (x2 - x1).natAbs := by omega
  have hr : 0 < (x3 - x2).natAbs := by omega
  have hb := quadW952Gaps_bounds (x1 - x0).natAbs (x2 - x1).natAbs (x3 - x2).natAbs hp hq hr
  have hf0 : triTagGaps (x1 - x0).natAbs (x2 - x1).natAbs = triTag952 x0 x1 x2 := by
    unfold triTag952; rw [sort3Int_of_le x0 x1 x2 (by omega) (by omega)]
  have hf1 : triTagGaps (x1 - x0).natAbs ((x2 - x1).natAbs + (x3 - x2).natAbs) = triTag952 x0 x1 x3 := by
    unfold triTag952; rw [sort3Int_of_le x0 x1 x3 (by omega) (by omega)]
    have : (x2 - x1).natAbs + (x3 - x2).natAbs = (x3 - x1).natAbs := by omega
    rw [this]
  have hf2 : triTagGaps ((x1 - x0).natAbs + (x2 - x1).natAbs) (x3 - x2).natAbs = triTag952 x0 x2 x3 := by
    unfold triTag952; rw [sort3Int_of_le x0 x2 x3 (by omega) (by omega)]
    have : (x1 - x0).natAbs + (x2 - x1).natAbs = (x2 - x0).natAbs := by omega
    rw [this]
  have hf3 : triTagGaps (x2 - x1).natAbs (x3 - x2).natAbs = triTag952 x1 x2 x3 := by
    unfold triTag952; rw [sort3Int_of_le x1 x2 x3 (by omega) (by omega)]
  have h12 := no_three_ratio12_faces (x1 - x0).natAbs (x2 - x1).natAbs (x3 - x2).natAbs hp hq hr
  have h12_tags : (if triTag952 x0 x1 x2 == 4 then 1 else 0) +
                  (if triTag952 x0 x1 x3 == 4 then 1 else 0) +
                  (if triTag952 x0 x2 x3 == 4 then 1 else 0) +
                  (if triTag952 x1 x2 x3 == 4 then 1 else 0) ≤ 2 := by
    rw [← hf0, ← hf1, ← hf2, ← hf3]
    have imp4 : ∀ u v : Nat, (if triTagGaps u v == 4 then (1 : Nat) else 0) ≤
        (if 2 * u = v ∨ u = 2 * v then 1 else 0) := by
      intro u v
      by_cases h : triTagGaps u v = 4
      · have he := (triTagGaps_eq_cases u v).2.1 h; simp [h, he]
      · simp [beq_false_of_ne h]
    have := imp4 (x1 - x0).natAbs (x2 - x1).natAbs
    have := imp4 (x1 - x0).natAbs ((x2 - x1).natAbs + (x3 - x2).natAbs)
    have := imp4 ((x1 - x0).natAbs + (x2 - x1).natAbs) (x3 - x2).natAbs
    have := imp4 (x2 - x1).natAbs (x3 - x2).natAbs
    omega
  rw [hf0, hf1, hf2, hf3] at hb
  unfold quadW952
  rw [sort4Int_of_lt x0 x1 x2 x3 (by omega) (by omega) (by omega)]
  dsimp only
  exact ⟨hb.1, hb.2, h12_tags⟩

private theorem quadW952_bounds_swap01 {a b c d : Int}
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h : quadMinLB (triTag952 b a c) (triTag952 b a d) (triTag952 b c d) (triTag952 a c d) ≤ quadW952 b a c d ∧
         quadW952 b a c d ≤ quadMaxUB (triTag952 b a c) (triTag952 b a d) (triTag952 b c d) (triTag952 a c d) ∧
         (if triTag952 b a c == 4 then 1 else 0) + (if triTag952 b a d == 4 then 1 else 0) +
         (if triTag952 b c d == 4 then 1 else 0) + (if triTag952 a c d == 4 then 1 else 0) ≤ 2) :
    quadMinLB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ≤ quadW952 a b c d ∧
    quadW952 a b c d ≤ quadMaxUB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ∧
    (if triTag952 a b c == 4 then 1 else 0) + (if triTag952 a b d == 4 then 1 else 0) +
    (if triTag952 a c d == 4 then 1 else 0) + (if triTag952 b c d == 4 then 1 else 0) ≤ 2 := by
  have hq : quadW952 b a c d = quadW952 a b c d :=
    quadW952_perm (by intro u; constructor <;> (intro hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
      ⟨Ne.symm hnd.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.2.2⟩ hnd
  rw [hq, triTag952_swap01 a b c, triTag952_swap01 a b d] at h
  have hor : (triTag952 a b c == 0 || triTag952 a b d == 0 || triTag952 b c d == 0 || triTag952 a c d == 0) =
             (triTag952 a b c == 0 || triTag952 a b d == 0 || triTag952 a c d == 0 || triTag952 b c d == 0) := by
    cases (triTag952 a b c == 0) <;> cases (triTag952 a b d == 0) <;>
    cases (triTag952 a c d == 0) <;> cases (triTag952 b c d == 0) <;> rfl
  rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega),
      quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at h
  exact ⟨h.1, h.2.1, by omega⟩

private theorem quadW952_bounds_swap12 {a b c d : Int}
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h : quadMinLB (triTag952 a c b) (triTag952 a c d) (triTag952 a b d) (triTag952 c b d) ≤ quadW952 a c b d ∧
         quadW952 a c b d ≤ quadMaxUB (triTag952 a c b) (triTag952 a c d) (triTag952 a b d) (triTag952 c b d) ∧
         (if triTag952 a c b == 4 then 1 else 0) + (if triTag952 a c d == 4 then 1 else 0) +
         (if triTag952 a b d == 4 then 1 else 0) + (if triTag952 c b d == 4 then 1 else 0) ≤ 2) :
    quadMinLB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ≤ quadW952 a b c d ∧
    quadW952 a b c d ≤ quadMaxUB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ∧
    (if triTag952 a b c == 4 then 1 else 0) + (if triTag952 a b d == 4 then 1 else 0) +
    (if triTag952 a c d == 4 then 1 else 0) + (if triTag952 b c d == 4 then 1 else 0) ≤ 2 := by
  have hq : quadW952 a c b d = quadW952 a b c d :=
    quadW952_perm (by intro u; constructor <;> (intro hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
      ⟨hnd.2.1, hnd.1, hnd.2.2.1, Ne.symm hnd.2.2.2.1, hnd.2.2.2.2.2, hnd.2.2.2.2.1⟩ hnd
  rw [hq, triTag952_swap12 a b c, triTag952_swap01 b c d] at h
  have hor : (triTag952 a b c == 0 || triTag952 a c d == 0 || triTag952 a b d == 0 || triTag952 b c d == 0) =
             (triTag952 a b c == 0 || triTag952 a b d == 0 || triTag952 a c d == 0 || triTag952 b c d == 0) := by
    cases (triTag952 a b c == 0) <;> cases (triTag952 a b d == 0) <;>
    cases (triTag952 a c d == 0) <;> cases (triTag952 b c d == 0) <;> rfl
  rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega),
      quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at h
  exact ⟨h.1, h.2.1, by omega⟩

private theorem quadW952_bounds_swap23 {a b c d : Int}
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h : quadMinLB (triTag952 a b d) (triTag952 a b c) (triTag952 a d c) (triTag952 b d c) ≤ quadW952 a b d c ∧
         quadW952 a b d c ≤ quadMaxUB (triTag952 a b d) (triTag952 a b c) (triTag952 a d c) (triTag952 b d c) ∧
         (if triTag952 a b d == 4 then 1 else 0) + (if triTag952 a b c == 4 then 1 else 0) +
         (if triTag952 a d c == 4 then 1 else 0) + (if triTag952 b d c == 4 then 1 else 0) ≤ 2) :
    quadMinLB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ≤ quadW952 a b c d ∧
    quadW952 a b c d ≤ quadMaxUB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ∧
    (if triTag952 a b c == 4 then 1 else 0) + (if triTag952 a b d == 4 then 1 else 0) +
    (if triTag952 a c d == 4 then 1 else 0) + (if triTag952 b c d == 4 then 1 else 0) ≤ 2 := by
  have hq : quadW952 a b d c = quadW952 a b c d :=
    quadW952_perm (by intro u; constructor <;> (intro hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
      ⟨hnd.1, hnd.2.2.1, hnd.2.1, hnd.2.2.2.2.1, hnd.2.2.2.1, Ne.symm hnd.2.2.2.2.2⟩ hnd
  rw [hq, triTag952_swap12 a c d, triTag952_swap12 b c d] at h
  have hor : (triTag952 a b d == 0 || triTag952 a b c == 0 || triTag952 a c d == 0 || triTag952 b c d == 0) =
             (triTag952 a b c == 0 || triTag952 a b d == 0 || triTag952 a c d == 0 || triTag952 b c d == 0) := by
    cases (triTag952 a b c == 0) <;> cases (triTag952 a b d == 0) <;>
    cases (triTag952 a c d == 0) <;> cases (triTag952 b c d == 0) <;> rfl
  rw [quadMinLB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega),
      quadMaxUB_perm _ _ _ _ _ _ _ _ hor (by omega) (by omega) (by omega)] at h
  exact ⟨h.1, h.2.1, by omega⟩

theorem quadW952_bounds (a b c d : Int)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    quadMinLB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ≤ quadW952 a b c d ∧
    quadW952 a b c d ≤ quadMaxUB (triTag952 a b c) (triTag952 a b d) (triTag952 a c d) (triTag952 b c d) ∧
    (if triTag952 a b c == 4 then 1 else 0) + (if triTag952 a b d == 4 then 1 else 0) +
    (if triTag952 a c d == 4 then 1 else 0) + (if triTag952 b c d == 4 then 1 else 0) ≤ 2 := by
  -- Bubble-sort 4 elements with adjacent swaps!
  have s01 : ∀ x y z w : Int, (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) →
      (∀ u v : Int, u < v → u = x ∧ v = y ∨ u = y ∧ v = x →
       (quadMinLB (triTag952 u v z) (triTag952 u v w) (triTag952 u z w) (triTag952 v z w) ≤ quadW952 u v z w ∧
        quadW952 u v z w ≤ quadMaxUB (triTag952 u v z) (triTag952 u v w) (triTag952 u z w) (triTag952 v z w) ∧
        (if triTag952 u v z == 4 then 1 else 0) + (if triTag952 u v w == 4 then 1 else 0) +
        (if triTag952 u z w == 4 then 1 else 0) + (if triTag952 v z w == 4 then 1 else 0) ≤ 2)) →
      quadMinLB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ≤ quadW952 x y z w ∧
      quadW952 x y z w ≤ quadMaxUB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ∧
      (if triTag952 x y z == 4 then 1 else 0) + (if triTag952 x y w == 4 then 1 else 0) +
      (if triTag952 x z w == 4 then 1 else 0) + (if triTag952 y z w == 4 then 1 else 0) ≤ 2 := by
    intro x y z w hn h
    by_cases hlt : x < y
    · exact h x y hlt (Or.inl ⟨rfl, rfl⟩)
    · exact quadW952_bounds_swap01 hn (h y x (by omega) (Or.inr ⟨rfl, rfl⟩))
  -- Even cleaner: 6-step bubble sort directly!
  have step3 : ∀ x y z w : Int, x < y → y < z →
      (x ≠ w ∧ y ≠ w ∧ z ≠ w) →
      quadMinLB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ≤ quadW952 x y z w ∧
      quadW952 x y z w ≤ quadMaxUB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ∧
      (if triTag952 x y z == 4 then 1 else 0) + (if triTag952 x y w == 4 then 1 else 0) +
      (if triTag952 x z w == 4 then 1 else 0) + (if triTag952 y z w == 4 then 1 else 0) ≤ 2 := by
    intro x y z w hxy hyz hnw
    by_cases hzw : z < w
    · exact quadW952_bounds_sorted x y z w hxy hyz hzw
    · apply quadW952_bounds_swap23 ⟨by omega, by omega, hnw.1, by omega, hnw.2.1, hnw.2.2⟩
      by_cases hyw : y < w
      · exact quadW952_bounds_sorted x y w z hxy hyw (by omega)
      · apply quadW952_bounds_swap12 ⟨by omega, hnw.1, by omega, hnw.2.1, by omega, by omega⟩
        by_cases hxw : x < w
        · exact quadW952_bounds_sorted x w y z hxw (by omega) hyz
        · apply quadW952_bounds_swap01 ⟨hnw.1, by omega, by omega, by omega, by omega, by omega⟩
          exact quadW952_bounds_sorted w x y z (by omega) hxy hyz
  have step2 : ∀ x y z w : Int, x < y →
      (x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) →
      quadMinLB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ≤ quadW952 x y z w ∧
      quadW952 x y z w ≤ quadMaxUB (triTag952 x y z) (triTag952 x y w) (triTag952 x z w) (triTag952 y z w) ∧
      (if triTag952 x y z == 4 then 1 else 0) + (if triTag952 x y w == 4 then 1 else 0) +
      (if triTag952 x z w == 4 then 1 else 0) + (if triTag952 y z w == 4 then 1 else 0) ≤ 2 := by
    intro x y z w hxy hn
    by_cases hyz : y < z
    · exact step3 x y z w hxy hyz ⟨hn.2.1, hn.2.2.2.1, hn.2.2.2.2⟩
    · apply quadW952_bounds_swap12 ⟨by omega, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩
      by_cases hxz : x < z
      · exact step3 x z y w hxz (by omega) ⟨hn.2.1, hn.2.2.2.2, hn.2.2.2.1⟩
      · apply quadW952_bounds_swap01 ⟨hn.1, by omega, hn.2.1, by omega, hn.2.2.2.2, hn.2.2.2.1⟩
        exact step3 z x y w (by omega) hxy ⟨hn.2.2.2.2, hn.2.1, hn.2.2.2.1⟩
  by_cases hab : a < b
  · exact step2 a b c d hab ⟨hnd.2.1, hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.2.2.2.2⟩
  · apply quadW952_bounds_swap01 hnd
    exact step2 b a c d (by omega) ⟨hnd.2.2.2.1, hnd.2.2.2.2.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.2.2⟩

end SA3AllN

