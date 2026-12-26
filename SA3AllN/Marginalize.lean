module

public import SA3AllN.AtomsAllN

/-!
# Exact Marginalization and Affine Reduction for All-`N` Round-3 Sherali-Adams Lifts

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Reduces the universal `ap_lift_nonneg` condition of `SARoundSymFeasible 3 3 N 49500 y952`
(for arbitrary `N : Nat`, arbitrary 3-AP `(a, a+d, a+2d)` with `d > 0`, and arbitrary
disjoint `Nodup` `I, J` with `I.length + J.length ≤ 3`) to the normalized 3-site integer
inequality:
  `∀ d x y z b0 b1 b2, 0 < d → x ≠ y → x ≠ z → y ≠ z → 0 ≤ lift8_952 0 d x y z b0 b1 b2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SA3AllN

def liftVal (a d : Nat) (I J : List Nat) : Int :=
  ((3 - 1 : Nat) : Int) * saAtom y952 I J -
  sumR 3 (fun t => saAtomMulX y952 I J (a + t * d))

/-! ## Section 1. Exact Inclusion-Exclusion Marginalization Identity -/

private theorem saAtom_split (I J : List Nat) (z : Nat) :
    saAtom y952 I J = saAtom y952 (z :: I) J + saAtom y952 I (z :: J) := by
  simp only [saAtom]; omega

private theorem saAtomMulX_split (I J : List Nat) (z e : Nat)
    (hzI : z ∉ I) (hzJ : z ∉ J) :
    saAtomMulX y952 I J e = saAtomMulX y952 (z :: I) J e + saAtomMulX y952 I (z :: J) e := by
  unfold saAtomMulX
  by_cases hez : e = z
  · subst hez
    simp [hzI, hzJ]
  · by_cases heI : e ∈ I
    · have h1 : e ∈ z :: I := List.mem_cons_of_mem z heI
      simp only [heI, h1, ↓reduceIte]
      exact saAtom_split I J z
    · have h1 : e ∉ z :: I := by
        simp only [List.mem_cons]; intro h; rcases h with rfl | h'; exact hez rfl; exact heI h'
      simp only [heI, h1, ↓reduceIte]
      by_cases heJ : e ∈ J
      · have h2 : e ∈ z :: J := List.mem_cons_of_mem z heJ
        simp [heJ, h2]
      · have h2 : e ∉ z :: J := by
          simp only [List.mem_cons]; intro h; rcases h with rfl | h'; exact hez rfl; exact heJ h'
        simp only [heJ, h2, ↓reduceIte]
        have hperm : saAtom y952 (e :: z :: I) J = saAtom y952 (z :: e :: I) J :=
          saAtom_perm_I _ _ J (fun x => by simp [or_left_comm])
        rw [hperm]
        exact saAtom_split (e :: I) J z

theorem liftVal_split (a d : Nat) (I J : List Nat) (z : Nat) (hzI : z ∉ I) (hzJ : z ∉ J) :
    liftVal a d I J = liftVal a d (z :: I) J + liftVal a d I (z :: J) := by
  unfold liftVal
  simp only [sumR]
  have hA := saAtom_split I J z
  have h0 := saAtomMulX_split I J z (a + 0 * d) hzI hzJ
  have h1 := saAtomMulX_split I J z (a + 1 * d) hzI hzJ
  have h2 := saAtomMulX_split I J z (a + 2 * d) hzI hzJ
  omega

theorem liftVal_perm (a d : Nat) (I₁ I₂ J₁ J₂ : List Nat)
    (hJ1 : J₁.Nodup) (hJ2 : J₂.Nodup)
    (heI : ∀ x, x ∈ I₁ ↔ x ∈ I₂) (heJ : ∀ x, x ∈ J₁ ↔ x ∈ J₂) :
    liftVal a d I₁ J₁ = liftVal a d I₂ J₂ := by
  unfold liftVal
  simp only [sumR]
  rw [saAtom_perm_I I₁ I₂ J₁ heI, saAtom_J_inv I₂ J₁ J₂ hJ1 hJ2 heJ,
      saAtomMulX_perm I₁ I₂ J₁ J₂ (a + 0 * d) hJ1 hJ2 heI heJ,
      saAtomMulX_perm I₁ I₂ J₁ J₂ (a + 1 * d) hJ1 hJ2 heI heJ,
      saAtomMulX_perm I₁ I₂ J₁ J₂ (a + 2 * d) hJ1 hJ2 heI heJ]

/-! ## Section 2. Fresh Element Generation & Reduction to `|I| + |J| = 3` -/

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem lt_listMax_succ (L : List Nat) : ∀ x ∈ L, x < listMax L + 1 := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    simp only [listMax]
    rcases hx with rfl | hmem
    · omega
    · have := ih x hmem; omega

private theorem fresh_not_mem (I J : List Nat) :
    let z := listMax (I ++ J) + 1
    z ∉ I ∧ z ∉ J := by
  dsimp only
  have hlt := lt_listMax_succ (I ++ J)
  constructor
  · intro h; have := hlt _ (List.mem_append_left J h); omega
  · intro h; have := hlt _ (List.mem_append_right I h); omega

theorem liftVal_nonneg_of_eq3 (a d : Nat)
    (h3 : ∀ I J : List Nat, I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      I.length + J.length = 3 → 0 ≤ liftVal a d I J)
    (I J : List Nat) (hI : I.Nodup) (hJ : J.Nodup)
    (hdisj : ∀ x ∈ I, x ∉ J) (hlen : I.length + J.length ≤ 3) :
    0 ≤ liftVal a d I J := by
  suffices ∀ (k : Nat) (I J : List Nat), I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      I.length + J.length + k = 3 → 0 ≤ liftVal a d I J by
    exact this (3 - (I.length + J.length)) I J hI hJ hdisj (by omega)
  intro k
  induction k with
  | zero =>
    intro I J hI hJ hdisj hk
    exact h3 I J hI hJ hdisj (by omega)
  | succ k' ih =>
    intro I J hI hJ hdisj hk
    let z := listMax (I ++ J) + 1
    have hz := fresh_not_mem I J
    have hzI : z ∉ I := hz.1
    have hzJ : z ∉ J := hz.2
    rw [liftVal_split a d I J z hzI hzJ]
    have hpos1 : 0 ≤ liftVal a d (z :: I) J := by
      apply ih (z :: I) J (List.nodup_cons.mpr ⟨hzI, hI⟩) hJ
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'; exact hzJ; exact hdisj x hx'
      · simp only [List.length_cons]; omega
    have hpos2 : 0 ≤ liftVal a d I (z :: J) := by
      apply ih I (z :: J) hI (List.nodup_cons.mpr ⟨hzJ, hJ⟩)
      · intro x hx hxJ
        simp only [List.mem_cons] at hxJ
        rcases hxJ with rfl | hx'; exact hzI hx; exact hdisj x hx hx'
      · simp only [List.length_cons]; omega
    omega

/-! ## Section 3. Bridge from `y952` on `Nat` to `lift8_952` on `Int` -/

private theorem y952_pair (u v : Nat) (h : u ≠ v) : y952 [u, v] = W_pair := by
  unfold y952; simp only [sortDedup, insertSorted]
  by_cases hlt : u < v
  · simp [hlt, y952Sorted]
  · simp [hlt, beq_false_of_ne h, y952Sorted]

private theorem y952_triple_eq_triW (u v w : Nat) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    y952 [u, v, w] = triW952 (triTag952 (u : Int) (v : Int) (w : Int)) := by
  have hnd : ([u, v, w] : List Nat).Nodup := by simp [List.nodup_cons, huv, huw, hvw]
  have hlen : (sortDedup [u, v, w]).length = 3 := length_sortDedup_eq_of_nodup [u, v, w] hnd
  have hss := strictlySorted_sortDedup [u, v, w]
  cases hsd : sortDedup [u, v, w] with
  | nil => simp [hsd] at hlen
  | cons x0 l1 =>
    cases l1 with
    | nil => simp [hsd] at hlen
    | cons x1 l2 =>
      cases l2 with
      | nil => simp [hsd] at hlen
      | cons x2 l3 =>
        cases l3 with
        | cons _ _ => simp [hsd] at hlen
        | nil =>
          rw [hsd] at hss
          have h01 : x0 < x1 := hss.1
          have h12 : x1 < x2 := hss.2.1
          have hmem : ∀ t : Nat, (t = x0 ∨ t = x1 ∨ t = x2) ↔ (t = u ∨ t = v ∨ t = w) := by
            intro t
            have h1 := mem_sortDedup t [u, v, w]
            rw [hsd] at h1
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1
          have hsort : sort3Int (u : Int) (v : Int) (w : Int) = ((x0 : Int), (x1 : Int), (x2 : Int)) := by
            have ho := sort3Int_ordered (u : Int) (v : Int) (w : Int)
            have hc := sort3Int_cases_pub (u : Int) (v : Int) (w : Int)
            rcases hs : sort3Int (u : Int) (v : Int) (w : Int) with ⟨p0, p1, p2⟩
            rw [hs] at ho hc; dsimp only at ho hc
            have hx0 := (hmem x0).mp (Or.inl rfl)
            have hx1 := (hmem x1).mp (Or.inr (Or.inl rfl))
            have hx2 := (hmem x2).mp (Or.inr (Or.inr rfl))
            have hu := (hmem u).mpr (Or.inl rfl)
            have hv := (hmem v).mpr (Or.inr (Or.inl rfl))
            have hw := (hmem w).mpr (Or.inr (Or.inr rfl))
            rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                           ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            (simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩)
          unfold y952 triTag952
          rw [hsd, hsort]
          dsimp only [y952Sorted]
          have e1 : ((x1 : Int) - (x0 : Int)).natAbs = x1 - x0 := by omega
          have e2 : ((x2 : Int) - (x1 : Int)).natAbs = x2 - x1 := by omega
          rw [e1, e2]

private theorem y952_quad_eq_quadW (a b c d : Nat)
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    y952 [a, b, c, d] = quadW952 (a : Int) (b : Int) (c : Int) (d : Int) := by
  have hLnd : ([a, b, c, d] : List Nat).Nodup := by simp [List.nodup_cons, hnd]
  have hlen : (sortDedup [a, b, c, d]).length = 4 := length_sortDedup_eq_of_nodup [a, b, c, d] hLnd
  have hss := strictlySorted_sortDedup [a, b, c, d]
  cases hsd : sortDedup [a, b, c, d] with
  | nil => simp [hsd] at hlen
  | cons x0 l1 =>
    cases l1 with
    | nil => simp [hsd] at hlen
    | cons x1 l2 =>
      cases l2 with
      | nil => simp [hsd] at hlen
      | cons x2 l3 =>
        cases l3 with
        | nil => simp [hsd] at hlen
        | cons x3 l4 =>
          cases l4 with
          | cons _ _ => simp [hsd] at hlen
          | nil =>
            rw [hsd] at hss
            have h01 : x0 < x1 := hss.1
            have h12 : x1 < x2 := hss.2.1
            have h23 : x2 < x3 := hss.2.2.1
            have hmem : ∀ t : Nat, (t = x0 ∨ t = x1 ∨ t = x2 ∨ t = x3) ↔
                                   (t = a ∨ t = b ∨ t = c ∨ t = d) := by
              intro t
              have h1 := mem_sortDedup t [a, b, c, d]
              rw [hsd] at h1
              simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1
            have hq : quadW952 (a : Int) (b : Int) (c : Int) (d : Int) =
                      quadW952 (x0 : Int) (x1 : Int) (x2 : Int) (x3 : Int) := by
              apply quadW952_perm
              · intro x
                constructor
                · intro hx; rcases hx with rfl | rfl | rfl | rfl
                  · rcases (hmem a).mpr (Or.inl rfl) with h | h | h | h <;> simp [h]
                  · rcases (hmem b).mpr (Or.inr (Or.inl rfl)) with h | h | h | h <;> simp [h]
                  · rcases (hmem c).mpr (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h <;> simp [h]
                  · rcases (hmem d).mpr (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h <;> simp [h]
                · intro hx; rcases hx with rfl | rfl | rfl | rfl
                  · rcases (hmem x0).mp (Or.inl rfl) with h | h | h | h <;> simp [h]
                  · rcases (hmem x1).mp (Or.inr (Or.inl rfl)) with h | h | h | h <;> simp [h]
                  · rcases (hmem x2).mp (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h <;> simp [h]
                  · rcases (hmem x3).mp (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h <;> simp [h]
              · omega
              · omega
            rw [hq]
            unfold y952 quadW952
            rw [hsd, sort4Int_of_lt (x0 : Int) (x1 : Int) (x2 : Int) (x3 : Int) (by omega) (by omega) (by omega)]
            dsimp only [y952Sorted]
            have e1 : ((x1 : Int) - (x0 : Int)).natAbs = x1 - x0 := by omega
            have e2 : ((x2 : Int) - (x1 : Int)).natAbs = x2 - x1 := by omega
            have e3 : ((x3 : Int) - (x2 : Int)).natAbs = x3 - x2 := by omega
            rw [e1, e2, e3]

private theorem y952_ext_eq_extMom (u0 u1 u2 e : Nat)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2) (c0 c1 c2 : Bool) :
    y952 (e :: ((if c0 then [u0] else []) ++ (if c1 then [u1] else []) ++ (if c2 then [u2] else []))) =
    extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) c0 c1 c2 := by
  have heq : ∀ x : Nat, ((x : Int) == (e : Int)) = (x == e) := by
    intro x; by_cases h : x = e
    · subst h; simp
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  unfold extMom
  cases c0 <;> cases c1 <;> cases c2
  · simp [y952_singleton, W_single]
  · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, heq]
    by_cases h : u2 = e
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      rw [y952_perm_any [u2, u2] [u2] (fun x => by simp), y952_singleton]; rfl
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      exact y952_pair e u2 (Ne.symm h)
  · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, heq]
    by_cases h : u1 = e
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      rw [y952_perm_any [u1, u1] [u1] (fun x => by simp), y952_singleton]; rfl
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      exact y952_pair e u1 (Ne.symm h)
  · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append, heq]
    by_cases h1 : u1 = e
    · subst h1; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [y952_perm_any [u1, u1, u2] [u1, u2] (fun x => by simp)]
      exact y952_pair u1 u2 h12
    · by_cases h2 : u2 = e
      · subst h2; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
        rw [y952_perm_any [u2, u1, u2] [u1, u2] (fun x => by simp; intro h; exact Or.inr h)]
        exact y952_pair u1 u2 h12
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [y952_perm_any [e, u1, u2] [u1, u2, e] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]
        exact y952_triple_eq_triW u1 u2 e h12 h1 h2
  · simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, heq]
    by_cases h : u0 = e
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      rw [y952_perm_any [u0, u0] [u0] (fun x => by simp), y952_singleton]; rfl
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
      exact y952_pair e u0 (Ne.symm h)
  · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, List.cons_append, heq]
    by_cases h0 : u0 = e
    · subst h0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [y952_perm_any [u0, u0, u2] [u0, u2] (fun x => by simp)]
      exact y952_pair u0 u2 h02
    · by_cases h2 : u2 = e
      · subst h2; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
        rw [y952_perm_any [u2, u0, u2] [u0, u2] (fun x => by simp; intro h; exact Or.inr h)]
        exact y952_pair u0 u2 h02
      · simp only [beq_false_of_ne h0, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [y952_perm_any [e, u0, u2] [u0, u2, e] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]
        exact y952_triple_eq_triW u0 u2 e h02 h0 h2
  · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil, List.cons_append, heq]
    by_cases h0 : u0 = e
    · subst h0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [y952_perm_any [u0, u0, u1] [u0, u1] (fun x => by simp)]
      exact y952_pair u0 u1 h01
    · by_cases h1 : u1 = e
      · subst h1; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
        rw [y952_perm_any [u1, u0, u1] [u0, u1] (fun x => by simp; intro h; exact Or.inr h)]
        exact y952_pair u0 u1 h01
      · simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [y952_perm_any [e, u0, u1] [u0, u1, e] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]
        exact y952_triple_eq_triW u0 u1 e h01 h0 h1
  · simp only [↓reduceIte, List.nil_append, List.cons_append, heq]
    by_cases h0 : u0 = e
    · subst h0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [y952_perm_any [u0, u0, u1, u2] [u0, u1, u2] (fun x => by simp)]
      exact y952_triple_eq_triW u0 u1 u2 h01 h02 h12
    · by_cases h1 : u1 = e
      · subst h1; simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
        rw [y952_perm_any [u1, u0, u1, u2] [u0, u1, u2] (fun x => by simp; intro h; exact Or.inr (Or.inl h))]
        exact y952_triple_eq_triW u0 u1 u2 h01 h02 h12
      · by_cases h2 : u2 = e
        · subst h2; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
          rw [y952_perm_any [u2, u0, u1, u2] [u0, u1, u2] (fun x => by simp; intro h; exact Or.inr (Or.inr h))]
          exact y952_triple_eq_triW u0 u1 u2 h01 h02 h12
        · simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [y952_perm_any [e, u0, u1, u2] [u0, u1, u2, e] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]
          exact y952_quad_eq_quadW u0 u1 u2 e ⟨h01, h02, h0, h12, h1, h2⟩

private theorem saAtomMulX_eq_saAtom_cons (I J : List Nat) (e : Nat)
    (_hdisj : ∀ x ∈ I, x ∉ J) :
    saAtomMulX y952 I J e = saAtom y952 (e :: I) J := by
  unfold saAtomMulX
  by_cases hI : e ∈ I
  · simp only [hI, ↓reduceIte]
    exact saAtom_perm_I I (e :: I) J (fun x => by simp only [List.mem_cons]; constructor; exact Or.inr; intro hx; rcases hx with rfl | h'; exact hI; exact h')
  · simp only [hI, ↓reduceIte]
    by_cases hJ : e ∈ J
    · simp only [hJ, ↓reduceIte]
      -- When e ∈ J, saAtom y952 (e :: I) J = 0 because the (1 - x_e) factor annihilates x_e!
      have hzero : ∀ (A B : List Nat), e ∈ A → e ∈ B → saAtom y952 A B = 0 := by
        intro A B heA heB
        induction B generalizing A with
        | nil => simp at heB
        | cons b bs ih =>
          simp only [saAtom]
          simp only [List.mem_cons] at heB
          rcases heB with rfl | hmem
          · have hperm : saAtom y952 (e :: A) bs = saAtom y952 A bs :=
              saAtom_perm_I _ _ bs (fun x => by simp only [List.mem_cons]; constructor; intro h; rcases h with rfl | h'; exact heA; exact h'; exact Or.inr)
            rw [hperm]; omega
          · rw [ih A heA hmem, ih (b :: A) (List.mem_cons_of_mem b heA) hmem]; omega
      exact (hzero (e :: I) J (List.mem_cons_self ..) hJ).symm
    · simp [hJ]

private def part3 (u0 u1 u2 : Nat) (b0 b1 b2 : Bool) : List Nat × List Nat :=
  ((if b0 then [u0] else []) ++ (if b1 then [u1] else []) ++ (if b2 then [u2] else []),
   (if !b0 then [u0] else []) ++ (if !b1 then [u1] else []) ++ (if !b2 then [u2] else []))

private theorem liftVal_part3_eq_lift8 (a d u0 u1 u2 : Nat)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h12 : u1 ≠ u2) (b0 b1 b2 : Bool) :
    liftVal a d (part3 u0 u1 u2 b0 b1 b2).1 (part3 u0 u1 u2 b0 b1 b2).2 =
    lift8_952 (a : Int) (d : Int) (u0 : Int) (u1 : Int) (u2 : Int) b0 b1 b2 := by
  have hdisj : ∀ x ∈ (part3 u0 u1 u2 b0 b1 b2).1, x ∉ (part3 u0 u1 u2 b0 b1 b2).2 := by
    intro x hx1 hx2
    dsimp only [part3] at hx1 hx2
    cases b0 <;> cases b1 <;> cases b2 <;> simp_all <;> omega
  unfold liftVal
  simp only [sumR, saAtomMulX_eq_saAtom_cons _ _ _ hdisj]
  -- Expand saAtom and match every subset with baseMom / extMom!
  have hb000 : y952 [] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) false false false := rfl
  have hb100 : y952 [u0] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true false false := rfl
  have hb010 : y952 [u1] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) false true false := rfl
  have hb001 : y952 [u2] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) false false true := rfl
  have hb110 : y952 [u0, u1] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true false := y952_pair u0 u1 h01
  have hb101 : y952 [u0, u2] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true false true := y952_pair u0 u2 h02
  have hb011 : y952 [u1, u2] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) false true true := y952_pair u1 u2 h12
  have hb111 : y952 [u0, u1, u2] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true true := y952_triple_eq_triW u0 u1 u2 h01 h02 h12
  have hext : ∀ (e : Nat) (c0 c1 c2 : Bool),
      y952 (e :: ((if c0 then [u0] else []) ++ (if c1 then [u1] else []) ++ (if c2 then [u2] else []))) =
      extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) c0 c1 c2 :=
    fun e c0 c1 c2 => y952_ext_eq_extMom u0 u1 u2 e h01 h02 h12 c0 c1 c2
  -- Helper: normalize any subset list [x, ...] into canonical order via y952_perm_any!
  have p_10 : y952 [u1, u0] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true false := by
    rw [y952_perm_any [u1, u0] [u0, u1] (fun x => by simp [or_comm]), hb110]
  have p_20 : y952 [u2, u0] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true false true := by
    rw [y952_perm_any [u2, u0] [u0, u2] (fun x => by simp [or_comm]), hb101]
  have p_21 : y952 [u2, u1] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) false true true := by
    rw [y952_perm_any [u2, u1] [u1, u2] (fun x => by simp [or_comm]), hb011]
  have t_210 : y952 [u2, u1, u0] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true true := by
    rw [y952_perm_any [u2, u1, u0] [u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)), hb111]
  have t_201 : y952 [u2, u0, u1] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true true := by
    rw [y952_perm_any [u2, u0, u1] [u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)), hb111]
  have t_102 : y952 [u1, u0, u2] = baseMom (u0 : Int) (u1 : Int) (u2 : Int) true true true := by
    rw [y952_perm_any [u1, u0, u2] [u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp)), hb111]
  have e_0 : ∀ e : Nat, y952 [e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false false false := fun e => hext e false false false
  have e_u0 : ∀ e : Nat, y952 [u0, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false false := fun e => by
    rw [y952_perm_any [u0, e] [e, u0] (fun x => by simp [or_comm])]; exact hext e true false false
  have e_u0' : ∀ e : Nat, y952 [e, u0] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false false := fun e => hext e true false false
  have e_u1 : ∀ e : Nat, y952 [u1, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true false := fun e => by
    rw [y952_perm_any [u1, e] [e, u1] (fun x => by simp [or_comm])]; exact hext e false true false
  have e_u1' : ∀ e : Nat, y952 [e, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true false := fun e => hext e false true false
  have e_u2 : ∀ e : Nat, y952 [u2, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false false true := fun e => by
    rw [y952_perm_any [u2, e] [e, u2] (fun x => by simp [or_comm])]; exact hext e false false true
  have e_u2' : ∀ e : Nat, y952 [e, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false false true := fun e => hext e false false true
  have e_01a : ∀ e : Nat, y952 [u1, u0, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true false := fun e => by
    rw [y952_perm_any [u1, u0, e] [e, u0, u1] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true true false
  have e_01b : ∀ e : Nat, y952 [u1, e, u0] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true false := fun e => by
    rw [y952_perm_any [u1, e, u0] [e, u0, u1] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true true false
  have e_01c : ∀ e : Nat, y952 [u0, e, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true false := fun e => by
    rw [y952_perm_any [u0, e, u1] [e, u0, u1] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true true false
  have e_01d : ∀ e : Nat, y952 [e, u0, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true false := fun e => hext e true true false
  have e_02a : ∀ e : Nat, y952 [u2, u0, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false true := fun e => by
    rw [y952_perm_any [u2, u0, e] [e, u0, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true false true
  have e_02b : ∀ e : Nat, y952 [u2, e, u0] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false true := fun e => by
    rw [y952_perm_any [u2, e, u0] [e, u0, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true false true
  have e_02c : ∀ e : Nat, y952 [u0, e, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false true := fun e => by
    rw [y952_perm_any [u0, e, u2] [e, u0, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e true false true
  have e_02d : ∀ e : Nat, y952 [e, u0, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true false true := fun e => hext e true false true
  have e_12a : ∀ e : Nat, y952 [u2, u1, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true true := fun e => by
    rw [y952_perm_any [u2, u1, e] [e, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e false true true
  have e_12b : ∀ e : Nat, y952 [u2, e, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true true := fun e => by
    rw [y952_perm_any [u2, e, u1] [e, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e false true true
  have e_12c : ∀ e : Nat, y952 [u1, e, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true true := fun e => by
    rw [y952_perm_any [u1, e, u2] [e, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))]; exact hext e false true true
  have e_12d : ∀ e : Nat, y952 [e, u1, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) false true true := fun e => hext e false true true
  have e_012a : ∀ e : Nat, y952 [u2, u1, u0, e] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u2, u1, u0, e] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012b : ∀ e : Nat, y952 [u2, u1, e, u0] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u2, u1, e, u0] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012c : ∀ e : Nat, y952 [u2, u0, e, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u2, u0, e, u1] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012d : ∀ e : Nat, y952 [u2, e, u0, u1] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u2, e, u0, u1] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012e : ∀ e : Nat, y952 [u1, u0, e, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u1, u0, e, u2] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012f : ∀ e : Nat, y952 [u1, e, u0, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u1, e, u0, u2] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012g : ∀ e : Nat, y952 [u0, e, u1, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => by
    rw [y952_perm_any [u0, e, u1, u2] [e, u0, u1, u2] (fun x => by simp; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))]; exact hext e true true true
  have e_012h : ∀ e : Nat, y952 [e, u0, u1, u2] = extMom (u0 : Int) (u1 : Int) (u2 : Int) (e : Int) true true true := fun e => hext e true true true
  have ha0 : ((a + 0 * d : Nat) : Int) = (a : Int) := by omega
  have ha1 : ((a + 1 * d : Nat) : Int) = (a : Int) + (d : Int) := by omega
  have ha2 : ((a + 2 * d : Nat) : Int) = (a : Int) + 2 * (d : Int) := by omega
  unfold lift8_952 liftMom part3
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
               List.nil_append, List.append_nil, List.cons_append, saAtom,
               hb000, hb100, hb010, hb001, hb110, hb101, hb011, hb111,
               p_10, p_20, p_21, t_210, t_201, t_102,
               e_0, e_u0, e_u0', e_u1, e_u1', e_u2, e_u2',
               e_01a, e_01b, e_01c, e_01d, e_02a, e_02b, e_02c, e_02d,
               e_12a, e_12b, e_12c, e_12d,
               e_012a, e_012b, e_012c, e_012d, e_012e, e_012f, e_012g, e_012h,
               ha0, ha1, ha2] <;>
    omega

/-- **Universal Marginalization & Translation Reduction Theorem**:
    If `lift8_952 0 d x y z b0 b1 b2 ≥ 0` for all `d > 0` and all distinct integers `x, y, z`,
    then `ap_lift_nonneg` holds for `y952` for EVERY `N : Nat`, EVERY 3-AP `(a, a+d, a+2d)`,
    and EVERY disjoint `Nodup` `I, J` with `I.length + J.length ≤ 3`! -/
theorem ap_lift_nonneg_of_lift8_all
    (h8 : ∀ (d x y z : Int) (b0 b1 b2 : Bool),
      0 < d → x ≠ y → x ≠ z → y ≠ z → 0 ≤ lift8_952 0 d x y z b0 b1 b2)
    (N a d : Nat) (I J : List Nat)
    (hd : 0 < d) (_ : a + (3 - 1) * d < N)
    (hI : I.Nodup) (hJ : J.Nodup)
    (_ : ∀ x ∈ I, x < N) (_ : ∀ x ∈ J, x < N)
    (hdisj : ∀ x ∈ I, x ∉ J) (hlen : I.length + J.length ≤ 3) :
    0 ≤ ((3 - 1 : Nat) : Int) * saAtom y952 I J -
        sumR 3 (fun t => saAtomMulX y952 I J (a + t * d)) := by
  change 0 ≤ liftVal a d I J
  apply liftVal_nonneg_of_eq3 a d _ I J hI hJ hdisj hlen
  intro I' J' hI' hJ' hdisj' hlen3
  have hnd : (I' ++ J').Nodup :=
    List.nodup_append.mpr ⟨hI', hJ', fun x hx y hy he => hdisj' x hx (he ▸ hy)⟩
  have hslen : (sortDedup (I' ++ J')).length = 3 := by
    rw [length_sortDedup_eq_of_nodup _ hnd, List.length_append, hlen3]
  have hss := strictlySorted_sortDedup (I' ++ J')
  cases hsd : sortDedup (I' ++ J') with
  | nil => simp [hsd] at hslen
  | cons u0 l1 =>
    cases l1 with
    | nil => simp [hsd] at hslen
    | cons u1 l2 =>
      cases l2 with
      | nil => simp [hsd] at hslen
      | cons u2 l3 =>
        cases l3 with
        | cons _ _ => simp [hsd] at hslen
        | nil =>
          rw [hsd] at hss
          simp only [StrictlySorted] at hss
          have h01 : u0 ≠ u1 := by omega
          have h02 : u0 ≠ u2 := by omega
          have h12 : u1 ≠ u2 := by omega
          have hcov : ∀ x, x ∈ I' ∨ x ∈ J' ↔ x = u0 ∨ x = u1 ∨ x = u2 := by
            intro x
            have h1 := mem_sortDedup x (I' ++ J')
            rw [hsd, List.mem_append] at h1
            simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1.symm
          let b0 : Bool := decide (u0 ∈ I')
          let b1 : Bool := decide (u1 ∈ I')
          let b2 : Bool := decide (u2 ∈ I')
          have hJ2_nd : (part3 u0 u1 u2 b0 b1 b2).2.Nodup := by
            dsimp only [part3]
            cases b0 <;> cases b1 <;> cases b2 <;> simp [List.nodup_cons, h01, h02, h12]
          have heI : ∀ v, v ∈ I' ↔ v ∈ (part3 u0 u1 u2 b0 b1 b2).1 := by
            intro v; constructor
            · intro hv
              rcases (hcov v).mp (Or.inl hv) with rfl | rfl | rfl <;> simp [part3, b0, b1, b2, hv]
            · intro hv; simp only [part3, List.mem_append] at hv
              rcases hv with (hv | hv) | hv
              · by_cases h : u0 ∈ I'; · simp [b0, h] at hv; rw [hv]; exact h
                · simp [b0, h] at hv
              · by_cases h : u1 ∈ I'; · simp [b1, h] at hv; rw [hv]; exact h
                · simp [b1, h] at hv
              · by_cases h : u2 ∈ I'; · simp [b2, h] at hv; rw [hv]; exact h
                · simp [b2, h] at hv
          have heJ : ∀ v, v ∈ J' ↔ v ∈ (part3 u0 u1 u2 b0 b1 b2).2 := by
            intro v; constructor
            · intro hv
              have hni : v ∉ I' := fun hi => hdisj' v hi hv
              rcases (hcov v).mp (Or.inr hv) with rfl | rfl | rfl <;> simp [part3, b0, b1, b2, hni]
            · intro hv; simp only [part3, List.mem_append] at hv
              rcases hv with (hv | hv) | hv
              · by_cases h : u0 ∈ I'; · simp [b0, h] at hv
                · simp [b0, h] at hv; rw [hv]; exact ((hcov u0).mpr (Or.inl rfl)).resolve_left h
              · by_cases h : u1 ∈ I'; · simp [b1, h] at hv
                · simp [b1, h] at hv; rw [hv]; exact ((hcov u1).mpr (Or.inr (Or.inl rfl))).resolve_left h
              · by_cases h : u2 ∈ I'; · simp [b2, h] at hv
                · simp [b2, h] at hv; rw [hv]; exact ((hcov u2).mpr (Or.inr (Or.inr rfl))).resolve_left h
          rw [liftVal_perm a d I' _ J' _ hJ' hJ2_nd heI heJ,
              liftVal_part3_eq_lift8 a d u0 u1 u2 h01 h02 h12 b0 b1 b2]
          have hsh := lift8_952_shift (a : Int) (d : Int) (u0 : Int) (u1 : Int) (u2 : Int) (-(a : Int))
            (by omega) (by omega) (by omega) b0 b1 b2
          have h0 : (a : Int) + -(a : Int) = 0 := by omega
          rw [h0] at hsh
          rw [← hsh]
          exact h8 (d : Int) ((u0 : Int) + -(a : Int)) ((u1 : Int) + -(a : Int)) ((u2 : Int) + -(a : Int))
            b0 b1 b2 (by omega) (by omega) (by omega) (by omega)

end SA3AllN
