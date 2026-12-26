module

public import SA3AllN.SA3Defs

/-!
# Unconditional All-`N` Permutation Invariance and Four-Site Atom Nonnegativity (`y952`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Proves inside pure-kernel zero-Mathlib Lean 4.35.0:
1. `y952_perm`: full set-membership permutation invariance.
2. `y952_empty`, `y952_singleton`, `y952_sum_all_N`: exact normalization and singleton sum `19040 * N`.
3. `y952_all_atoms_nonneg_all_N`: for EVERY `N : Nat` and EVERY disjoint `Nodup` `I, J` with
   `I.length + J.length ≤ 4`, `0 ≤ saAtom y952 I J`.
4. `saAtom_perm_I`, `saAtom_J_inv`, `saAtomMulX_perm`: set-invariance utilities for `Marginalize.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SA3AllN

/-! ## Section 1. Sorted Deduplication Invariants (`y952_perm`) -/

def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: zs => x < y ∧ StrictlySorted (y :: zs)

theorem mem_insertSorted (x a : Nat) (L : List Nat) :
    a ∈ insertSorted x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp [hlt]
    · by_cases heq : (x == y) = true
      · have hxy : x = y := Nat.eq_of_beq_eq_true heq
        simp only [hlt, ↓reduceIte, heq, List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | h; exact Or.inl hxy; exact h
      · have hf : (x == y) = false := Bool.eq_false_iff.mpr heq
        simp only [hlt, ↓reduceIte, hf, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | (rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem mem_sortDedup (a : Nat) (L : List Nat) :
    a ∈ sortDedup L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, mem_insertSorted, ih, List.mem_cons]

theorem strictlySorted_head_lt {x y : Nat} {zs : List Nat}
    (h : StrictlySorted (x :: y :: zs)) : ∀ a ∈ y :: zs, x < a := by
  induction zs generalizing x y with
  | nil =>
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [ha]; exact h.1
  | cons w ws ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 a (List.mem_cons.mpr ha'))

theorem strictlySorted_tail {x : Nat} {xs : List Nat}
    (h : StrictlySorted (x :: xs)) : StrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private theorem strictlySorted_insertSorted (x : Nat) (L : List Nat)
    (h : StrictlySorted L) : StrictlySorted (insertSorted x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]; exact ⟨hlt, h⟩
    · by_cases heq : (x == y) = true
      · simp only [hlt, ↓reduceIte, heq]; exact h
      · have hf : (x == y) = false := Bool.eq_false_iff.mpr heq
        have hyx : y < x := by
          have hne : x ≠ y := fun h1 => heq (by simp [h1])
          omega
        simp only [hlt, ↓reduceIte, hf, Bool.false_eq_true]
        have ih' := ih (strictlySorted_tail h)
        cases hys : ys with
        | nil =>
          simp only [insertSorted]
          exact ⟨hyx, trivial⟩
        | cons z zs =>
          rw [hys] at h ih'
          simp only [insertSorted] at ih' ⊢
          by_cases hxz : x < z
          · simp only [hxz, ↓reduceIte] at ih' ⊢
            exact ⟨hyx, ih'⟩
          · by_cases hxez : (x == z) = true
            · simp only [hxz, ↓reduceIte, hxez] at ih' ⊢
              exact ⟨h.1, h.2⟩
            · have hf2 : (x == z) = false := Bool.eq_false_iff.mpr hxez
              simp only [hxz, ↓reduceIte, hf2, Bool.false_eq_true] at ih' ⊢
              exact ⟨h.1, ih'⟩

theorem strictlySorted_sortDedup (L : List Nat) : StrictlySorted (sortDedup L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact strictlySorted_insertSorted x (sortDedup xs) ih

theorem strictlySorted_eq_of_mem_iff {L₁ L₂ : List Nat}
    (h1 : StrictlySorted L₁) (h2 : StrictlySorted L₂)
    (heq : ∀ a, a ∈ L₁ ↔ a ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      have := (heq y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      have := (heq x).mp (List.mem_cons_self ..)
      simp at this
    | cons y ys =>
      have hx_in : x ∈ y :: ys := (heq x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (heq y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · have hlt1 : y < x := by
              cases ys with
              | nil => simp at hx_ys
              | cons _ _ => exact strictlySorted_head_lt h2 x hx_ys
            have hlt2 : x < y := by
              cases xs with
              | nil => simp at hy_xs
              | cons _ _ => exact strictlySorted_head_lt h1 y hy_xs
            omega
      subst hxy
      congr 1
      apply ih (strictlySorted_tail h1) (strictlySorted_tail h2)
      intro a
      have hx_not_xs : x ∉ xs := by
        cases xs with
        | nil => simp
        | cons _ _ => intro hm; have := strictlySorted_head_lt h1 x hm; omega
      have hx_not_ys : x ∉ ys := by
        cases ys with
        | nil => simp
        | cons _ _ => intro hm; have := strictlySorted_head_lt h2 x hm; omega
      constructor
      · intro ha
        have hne : a ≠ x := fun h => hx_not_xs (h ▸ ha)
        have hmem := (heq a).mp (List.mem_cons_of_mem x ha)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h2'; exact False.elim (hne rfl); exact h2'
      · intro ha
        have hne : a ≠ x := fun h => hx_not_ys (h ▸ ha)
        have hmem := (heq a).mpr (List.mem_cons_of_mem x ha)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h1'; exact False.elim (hne rfl); exact h1'

theorem sortDedup_eq_of_equiv {L₁ L₂ : List Nat} (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    sortDedup L₁ = sortDedup L₂ :=
  strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup L₁) (strictlySorted_sortDedup L₂)
    (fun a => by rw [mem_sortDedup, mem_sortDedup]; exact heq a)

theorem length_sortDedup_eq_of_nodup (L : List Nat) (hnd : L.Nodup) :
    (sortDedup L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_sd : x ∉ sortDedup xs := fun hm => hx ((mem_sortDedup x xs).mp hm)
    simp only [sortDedup, List.length_cons]
    rw [← ih hxs]
    clear ih hxs hx hnd
    generalize sortDedup xs = M at hx_sd ⊢
    induction M with
    | nil => rfl
    | cons y ys ihy =>
      have hne : x ≠ y := fun h => hx_sd (h ▸ List.mem_cons_self ..)
      have hny : x ∉ ys := fun h => hx_sd (List.mem_cons_of_mem y h)
      simp only [insertSorted]
      by_cases hlt : x < y
      · simp [hlt]
      · have hbeq : (x == y) = false := beq_false_of_ne hne
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, List.length_cons, ihy hny]

theorem y952_perm_any (L₁ L₂ : List Nat) (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    y952 L₁ = y952 L₂ := by
  unfold y952; rw [sortDedup_eq_of_equiv heq]

theorem y952_perm (L₁ L₂ : List Nat) (_ : L₁.Nodup) (_ : L₂.Nodup)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : y952 L₁ = y952 L₂ :=
  y952_perm_any L₁ L₂ heq

theorem y952_empty : y952 [] = (D952 : Int) := rfl

theorem y952_singleton (i : Nat) : y952 [i] = 19040 := rfl

theorem y952_sum_all_N (N : Nat) : sumR N (fun i => y952 [i]) = 19040 * (N : Int) := by
  induction N with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    rw [ih, y952_singleton, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.mul_add, Int.mul_one]

/-! ## Section 2. Set-Invariance of `saAtom` and `saAtomMulX` for `y952` -/

theorem saAtom_perm_I (I₁ I₂ J : List Nat)
    (heq : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : saAtom y952 I₁ J = saAtom y952 I₂ J := by
  induction J generalizing I₁ I₂ with
  | nil => exact y952_perm_any I₁ I₂ heq
  | cons j js ih =>
    simp only [saAtom]
    rw [ih I₁ I₂ heq, ih (j :: I₁) (j :: I₂) (fun a => by simp [heq a])]

theorem saAtom_swap_J (I : List Nat) (a b : Nat) (js : List Nat) :
    saAtom y952 I (a :: b :: js) = saAtom y952 I (b :: a :: js) := by
  simp only [saAtom]
  have heq : saAtom y952 (b :: a :: I) js = saAtom y952 (a :: b :: I) js :=
    saAtom_perm_I _ _ js (fun x => by simp [or_left_comm])
  rw [heq]; omega

private theorem not_mem_erase_of_nodup {b : Nat} {L : List Nat} (hL : L.Nodup) :
    b ∉ L.erase b := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu : u ∉ us := (List.nodup_cons.mp hL).1
    have hus : us.Nodup := (List.nodup_cons.mp hL).2
    by_cases h : u = b
    · subst h; simpa [List.erase_cons_head] using hu
    · have hbeq : (u == b) = false := beq_false_of_ne h
      have her : (u :: us).erase b = u :: us.erase b := by simp [hbeq]
      rw [her]
      simp only [List.mem_cons]
      intro hm
      rcases hm with rfl | h2
      · exact h rfl
      · exact ih hus h2

theorem saAtom_J_inv (A B C : List Nat) (hB : B.Nodup) (hC : C.Nodup)
    (he : ∀ x, x ∈ B ↔ x ∈ C) : saAtom y952 A B = saAtom y952 A C := by
  induction B generalizing A C with
  | nil =>
    cases C with
    | nil => rfl
    | cons c _ => exact False.elim ((by simp : c ∉ []) ((he c).mpr (List.mem_cons_self ..)))
  | cons b bs ihb =>
    have hb_not : b ∉ bs := (List.nodup_cons.mp hB).1
    have hbs : bs.Nodup := (List.nodup_cons.mp hB).2
    have hb_in : b ∈ C := (he b).mp (List.mem_cons_self ..)
    have hmove : ∀ (L X : List Nat), L.Nodup → b ∈ L →
        saAtom y952 X L = saAtom y952 X (b :: L.erase b) := by
      intro L
      induction L with
      | nil => intro _ _ hm; simp at hm
      | cons u us ihu =>
        intro X hL hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hmem
        · simp [List.erase_cons_head]
        · have hne : u ≠ b := fun h => (List.nodup_cons.mp hL).1 (h ▸ hmem)
          have hbeq : (u == b) = false := beq_false_of_ne hne
          have her : (u :: us).erase b = u :: us.erase b := by simp [hbeq]
          rw [her, saAtom_swap_J]
          simp only [saAtom]
          rw [ihu X (List.nodup_cons.mp hL).2 hmem, ihu (u :: X) (List.nodup_cons.mp hL).2 hmem]
          simp only [saAtom]
    rw [hmove C A hC hb_in]
    simp only [saAtom]
    have hCer : (C.erase b).Nodup := hC.erase b
    have hnot : b ∉ C.erase b := not_mem_erase_of_nodup hC
    have he' : ∀ x, x ∈ bs ↔ x ∈ C.erase b := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ b := fun h => hb_not (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((he x).mp (List.mem_cons_of_mem b hx))
      · intro hx
        have hne : x ≠ b := fun h => hnot (h ▸ hx)
        have hmem := (he x).mpr (List.mem_of_mem_erase hx)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h2; exact False.elim (hne rfl); exact h2
    rw [ihb A (C.erase b) hbs hCer he', ihb (b :: A) (C.erase b) hbs hCer he']

theorem saAtomMulX_perm (I₁ I₂ J₁ J₂ : List Nat) (e : Nat)
    (hJ1 : J₁.Nodup) (hJ2 : J₂.Nodup)
    (heI : ∀ x, x ∈ I₁ ↔ x ∈ I₂) (heJ : ∀ x, x ∈ J₁ ↔ x ∈ J₂) :
    saAtomMulX y952 I₁ J₁ e = saAtomMulX y952 I₂ J₂ e := by
  unfold saAtomMulX
  by_cases h1 : e ∈ I₁
  · have h2 : e ∈ I₂ := (heI e).mp h1
    simp only [h1, h2, ↓reduceIte]
    rw [saAtom_perm_I I₁ I₂ J₁ heI, saAtom_J_inv I₂ J₁ J₂ hJ1 hJ2 heJ]
  · have h2 : e ∉ I₂ := fun h => h1 ((heI e).mpr h)
    simp only [h1, h2, ↓reduceIte]
    by_cases hj1 : e ∈ J₁
    · have hj2 : e ∈ J₂ := (heJ e).mp hj1
      simp [hj1, hj2]
    · have hj2 : e ∉ J₂ := fun h => hj1 ((heJ e).mpr h)
      simp only [hj1, hj2, ↓reduceIte]
      rw [saAtom_perm_I (e :: I₁) (e :: I₂) J₁ (fun x => by simp [heI x]),
          saAtom_J_inv (e :: I₂) J₁ J₂ hJ1 hJ2 heJ]

/-! ## Section 3. Unconditional All-`N` Four-Site Atom Nonnegativity -/

def all16AtomsNonnegBool (t0 t1 t2 t3 q : Int) : Bool :=
  0 ≤ q &&
  0 ≤ t0 - q && 0 ≤ t1 - q && 0 ≤ t2 - q && 0 ≤ t3 - q &&
  0 ≤ W_pair - t0 - t1 + q && 0 ≤ W_pair - t0 - t2 + q && 0 ≤ W_pair - t0 - t3 + q &&
  0 ≤ W_pair - t1 - t2 + q && 0 ≤ W_pair - t1 - t3 + q && 0 ≤ W_pair - t2 - t3 + q &&
  0 ≤ W_single - 3 * W_pair + t0 + t1 + t2 - q &&
  0 ≤ W_single - 3 * W_pair + t0 + t1 + t3 - q &&
  0 ≤ W_single - 3 * W_pair + t0 + t2 + t3 - q &&
  0 ≤ W_single - 3 * W_pair + t1 + t2 + t3 - q &&
  0 ≤ W_unit - 4 * W_single + 6 * W_pair - t0 - t1 - t2 - t3 + q

private theorem quad_all16_of_bounds (f0 f1 f2 f3 : Nat) (qv : Int)
    (hv0 : f0 = 0 ∨ f0 = 3 ∨ f0 = 4 ∨ f0 = 5 ∨ f0 = 6 ∨ f0 = 7 ∨ f0 = 8 ∨ f0 = 9)
    (hv1 : f1 = 0 ∨ f1 = 3 ∨ f1 = 4 ∨ f1 = 5 ∨ f1 = 6 ∨ f1 = 7 ∨ f1 = 8 ∨ f1 = 9)
    (hv2 : f2 = 0 ∨ f2 = 3 ∨ f2 = 4 ∨ f2 = 5 ∨ f2 = 6 ∨ f2 = 7 ∨ f2 = 8 ∨ f2 = 9)
    (hv3 : f3 = 0 ∨ f3 = 3 ∨ f3 = 4 ∨ f3 = 5 ∨ f3 = 6 ∨ f3 = 7 ∨ f3 = 8 ∨ f3 = 9)
    (h12_f : (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0) ≤ 2)
    (hlo : quadMinLB f0 f1 f2 f3 ≤ qv) (hhi : qv ≤ quadMaxUB f0 f1 f2 f3) :
    all16AtomsNonnegBool (triW952 f0) (triW952 f1) (triW952 f2) (triW952 f3) qv = true := by
  have tb0 := triW952_bounds f0; have tb1 := triW952_bounds f1
  have tb2 := triW952_bounds f2; have tb3 := triW952_bounds f3
  have hq_lb : 0 ≤ qv := by
    have h0 : 0 ≤ quadMinLB f0 f1 f2 f3 := by
      unfold quadMinLB; dsimp only
      by_cases c0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
      · simp [c0]
      · simp only [Bool.eq_false_iff.mpr c0, Bool.false_eq_true, ↓reduceIte]
        split; · omega
        · split; · split <;> omega
          · omega
    omega
  have hsum_le : triW952 f0 + triW952 f1 + triW952 f2 + triW952 f3 ≤ 8624 := by
    have s_one : ∀ c : Nat, triW952 c ≤ if c == 4 then 2376 else 1936 := by
      intro c; by_cases h : c = 4
      · simp [h, triW952]
      · simp [beq_false_of_ne h, (triW952_bounds c).2.2.2.1 h]
    have s0 := s_one f0; have s1 := s_one f1; have s2 := s_one f2; have s3 := s_one f3
    cases h0 : (f0 == 4) <;> cases h1 : (f1 == 4) <;> cases h2 : (f2 == 4) <;> cases h3 : (f3 == 4) <;>
      simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h12_f s0 s1 s2 s3 <;> omega
  have hq_le_faces : qv ≤ triW952 f0 ∧ qv ≤ triW952 f1 ∧ qv ≤ triW952 f2 ∧ qv ≤ triW952 f3 ∧
      (qv ≤ 1320) ∧ (f0 = 0 ∨ f1 = 0 ∨ f2 = 0 ∨ f3 = 0 → qv = 0) := by
    by_cases hap : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
    · have hq0 : quadMaxUB f0 f1 f2 f3 = 0 := by unfold quadMaxUB; simp [hap]
      have hqv0 : qv = 0 := by omega
      exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => hqv0⟩
    · have hne0 : f0 ≠ 0 := by intro h; apply hap; simp [h]
      have hne1 : f1 ≠ 0 := by intro h; apply hap; simp [h]
      have hne2 : f2 ≠ 0 := by intro h; apply hap; simp [h]
      have hne3 : f3 ≠ 0 := by intro h; apply hap; simp [h]
      have hl0 : 1140 ≤ triW952 f0 := tb0.2.2.1 hne0 (hv0.resolve_left hne0)
      have hl1 : 1140 ≤ triW952 f1 := tb1.2.2.1 hne1 (hv1.resolve_left hne1)
      have hl2 : 1140 ≤ triW952 f2 := tb2.2.2.1 hne2 (hv2.resolve_left hne2)
      have hl3 : 1140 ≤ triW952 f3 := tb3.2.2.1 hne3 (hv3.resolve_left hne3)
      have hub_le : quadMaxUB f0 f1 f2 f3 ≤ 1320 := by
        unfold quadMaxUB; dsimp only
        by_cases c0 : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = true
        · simp [c0]
        · simp only [Bool.eq_false_iff.mpr c0, Bool.false_eq_true, ↓reduceIte]
          split; · split <;> omega
          · split; · split <;> omega
            · split <;> omega
      have hle_all : qv ≤ triW952 f0 ∧ qv ≤ triW952 f1 ∧ qv ≤ triW952 f2 ∧ qv ≤ triW952 f3 := by
        by_cases hbig : quadMaxUB f0 f1 f2 f3 ≤ 1024
        · omega
        · have hapf : (f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0) = false := Bool.eq_false_iff.mpr hap
          unfold quadMaxUB at hbig; dsimp only at hbig
          simp only [hapf, Bool.false_eq_true, ↓reduceIte] at hbig
          have hi2 : 2 ≤ (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
                         (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0) := by
            by_cases h : 2 ≤ (if f0 == 4 then 1 else 0) + (if f1 == 4 then 1 else 0) +
                             (if f2 == 4 then 1 else 0) + (if f3 == 4 then 1 else 0)
            · exact h
            · simp only [h, ↓reduceIte] at hbig
              split at hbig
              · split at hbig <;> omega
              · split at hbig <;> omega
          have hj2 : 2 ≤ (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
                         (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0) := by
            simp only [hi2, ↓reduceIte] at hbig
            by_cases h : 2 ≤ (if f0 == 5 then 1 else 0) + (if f1 == 5 then 1 else 0) +
                             (if f2 == 5 then 1 else 0) + (if f3 == 5 then 1 else 0)
            · exact h
            · simp only [h, ↓reduceIte] at hbig; omega
          have h45 : ∀ c : Nat, (if c == 4 then (1 : Nat) else 0) + (if c == 5 then 1 else 0) ≤ 1 ∧
              ((c == 4 || c == 5) = true → 1408 ≤ triW952 c) := by
            intro c; constructor
            · by_cases h4 : c = 4 <;> by_cases h5 : c = 5 <;> simp_all
            · intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h
              rcases h with rfl | rfl <;> decide
          have a0 := h45 f0; have a1 := h45 f1; have a2 := h45 f2; have a3 := h45 f3
          have e0 : (f0 == 4 || f0 == 5) = true := by
            by_cases h : (f0 == 4 || f0 == 5) = true; · exact h
            · simp only [Bool.or_eq_true, beq_iff_eq] at h
              have : (if f0 == 4 then 1 else 0) + (if f0 == 5 then 1 else 0) = 0 := by
                simp [beq_false_of_ne (fun x => h (Or.inl x)), beq_false_of_ne (fun x => h (Or.inr x))]
              omega
          have e1 : (f1 == 4 || f1 == 5) = true := by
            by_cases h : (f1 == 4 || f1 == 5) = true; · exact h
            · simp only [Bool.or_eq_true, beq_iff_eq] at h
              have : (if f1 == 4 then 1 else 0) + (if f1 == 5 then 1 else 0) = 0 := by
                simp [beq_false_of_ne (fun x => h (Or.inl x)), beq_false_of_ne (fun x => h (Or.inr x))]
              omega
          have e2 : (f2 == 4 || f2 == 5) = true := by
            by_cases h : (f2 == 4 || f2 == 5) = true; · exact h
            · simp only [Bool.or_eq_true, beq_iff_eq] at h
              have : (if f2 == 4 then 1 else 0) + (if f2 == 5 then 1 else 0) = 0 := by
                simp [beq_false_of_ne (fun x => h (Or.inl x)), beq_false_of_ne (fun x => h (Or.inr x))]
              omega
          have e3 : (f3 == 4 || f3 == 5) = true := by
            by_cases h : (f3 == 4 || f3 == 5) = true; · exact h
            · simp only [Bool.or_eq_true, beq_iff_eq] at h
              have : (if f3 == 4 then 1 else 0) + (if f3 == 5 then 1 else 0) = 0 := by
                simp [beq_false_of_ne (fun x => h (Or.inl x)), beq_false_of_ne (fun x => h (Or.inr x))]
              omega
          have := a0.2 e0; have := a1.2 e1; have := a2.2 e2; have := a3.2 e3
          omega
      exact ⟨hle_all.1, hle_all.2.1, hle_all.2.2.1, hle_all.2.2.2, by omega,
             fun h => by rcases h with h | h | h | h <;> exact False.elim (by contradiction)⟩
  unfold all16AtomsNonnegBool W_unit W_single W_pair
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h13 : 0 ≤ 19040 - 3 * 5948 + triW952 f0 + triW952 f1 + triW952 f2 - qv ∧
             0 ≤ 19040 - 3 * 5948 + triW952 f0 + triW952 f1 + triW952 f3 - qv ∧
             0 ≤ 19040 - 3 * 5948 + triW952 f0 + triW952 f2 + triW952 f3 - qv ∧
             0 ≤ 19040 - 3 * 5948 + triW952 f1 + triW952 f2 + triW952 f3 - qv := by
    by_cases hap : f0 = 0 ∨ f1 = 0 ∨ f2 = 0 ∨ f3 = 0
    · have hqv0 := hq_le_faces.2.2.2.2.2 hap
      omega
    · have hne0 : f0 ≠ 0 := fun h => hap (Or.inl h)
      have hne1 : f1 ≠ 0 := fun h => hap (Or.inr (Or.inl h))
      have hne2 : f2 ≠ 0 := fun h => hap (Or.inr (Or.inr (Or.inl h)))
      have hne3 : f3 ≠ 0 := fun h => hap (Or.inr (Or.inr (Or.inr h)))
      have := tb0.2.2.1 hne0 (hv0.resolve_left hne0)
      have := tb1.2.2.1 hne1 (hv1.resolve_left hne1)
      have := tb2.2.2.1 hne2 (hv2.resolve_left hne2)
      have := tb3.2.2.1 hne3 (hv3.resolve_left hne3)
      omega
  omega

/-- **Core 4-site Atom Theorem**: For ANY positive gaps `(p, q, r)`, ALL 16 four-site
    Sherali-Adams atoms of `y952` are nonnegative (proved purely from `quadW952Gaps_bounds`!). -/
theorem quad_all16_atoms_nonneg (p q r : Nat) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    all16AtomsNonnegBool
      (triW952 (triTagGaps p q))
      (triW952 (triTagGaps p (q + r)))
      (triW952 (triTagGaps (p + q) r))
      (triW952 (triTagGaps q r))
      (quadW952Gaps p q r) = true := by
  have hb := quadW952Gaps_bounds p q r hp hq hr
  have hv_gaps : ∀ u v : Nat,
      triTagGaps u v = 0 ∨ triTagGaps u v = 3 ∨ triTagGaps u v = 4 ∨ triTagGaps u v = 5 ∨
      triTagGaps u v = 6 ∨ triTagGaps u v = 7 ∨ triTagGaps u v = 8 ∨ triTagGaps u v = 9 := by
    intro u v
    have := triTag952_valid 0 (u : Int) ((u + v : Nat) : Int)
    unfold triTag952 at this
    rw [sort3Int_of_le 0 (u : Int) ((u + v : Nat) : Int) (by omega) (by omega)] at this
    dsimp only at this
    have e1 : ((u : Int) - 0).natAbs = u := by omega
    have e2 : (((u + v : Nat) : Int) - (u : Int)).natAbs = v := by omega
    rw [e1, e2] at this; exact this
  have h12 := no_three_ratio12_faces p q r hp hq hr
  have imp4 : ∀ u v : Nat, (if triTagGaps u v == 4 then (1 : Nat) else 0) ≤
      (if 2 * u = v ∨ u = 2 * v then 1 else 0) := by
    intro u v
    by_cases h4 : 2 * u = v ∨ u = 2 * v
    · simp only [h4, ↓reduceIte]; split <;> omega
    · simp only [h4, ↓reduceIte]
      have hne4 : triTagGaps u v ≠ 4 := by
        unfold triTagGaps
        have hf : (2 * u == v || u == 2 * v) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => h4 (Or.inl h), fun h => h4 (Or.inr h)⟩
        by_cases h0 : (u == v) = true; · simp [h0]
        rw [Bool.eq_false_iff.mpr h0]; simp only [Bool.false_eq_true, ↓reduceIte, hf]
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> decide
      simp [beq_false_of_ne hne4]
  have h12_f : (if triTagGaps p q == 4 then 1 else 0) + (if triTagGaps p (q + r) == 4 then 1 else 0) +
               (if triTagGaps (p + q) r == 4 then 1 else 0) + (if triTagGaps q r == 4 then 1 else 0) ≤ 2 := by
    have := imp4 p q; have := imp4 p (q + r); have := imp4 (p + q) r; have := imp4 q r; omega
  exact quad_all16_of_bounds _ _ _ _ _ (hv_gaps p q) (hv_gaps p (q + r)) (hv_gaps (p + q) r) (hv_gaps q r)
    h12_f hb.1 hb.2

private theorem saAtom_nonneg_of_len_le_3 (I J : List Nat)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ 3) : 0 ≤ saAtom y952 I J := by
  have h12 : ∀ a b : Nat, a ≠ b → y952 [a, b] = W_pair := by
    intro a b hne
    unfold y952; simp only [sortDedup, insertSorted]
    by_cases hlt : a < b
    · simp [hlt, y952Sorted]
    · have hne' : (a == b) = false := beq_false_of_ne hne
      simp [hlt, hne', y952Sorted]
  have h3_bounds : ∀ a b c : Nat, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ y952 [a, b, c] ∧ y952 [a, b, c] ≤ 2376 := by
    intro a b c hab hac hbc
    have hlen3 : (sortDedup [a, b, c]).length = 3 := by
      have hnd : ([a, b, c] : List Nat).Nodup := by simp [List.nodup_cons, hab, hac, hbc]
      exact length_sortDedup_eq_of_nodup [a, b, c] hnd
    cases hsd : sortDedup [a, b, c] with
    | nil => simp [hsd] at hlen3
    | cons x0 l1 =>
      cases l1 with
      | nil => simp [hsd] at hlen3
      | cons x1 l2 =>
        cases l2 with
        | nil => simp [hsd] at hlen3
        | cons x2 l3 =>
          cases l3 with
          | cons _ _ => simp [hsd] at hlen3
          | nil =>
            unfold y952; rw [hsd]; simp only [y952Sorted]
            have hb := triW952_bounds (triTagGaps (x1 - x0) (x2 - x1))
            exact ⟨hb.1, hb.2.1⟩
  cases I with
  | nil =>
    cases J with
    | nil => simp [saAtom, y952, sortDedup, y952Sorted, W_unit]
    | cons j0 js =>
      cases js with
      | nil => simp [saAtom, y952, sortDedup, insertSorted, y952Sorted, W_unit, W_single]
      | cons j1 js2 =>
        have hj01 : j0 ≠ j1 := by
          have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_self ..)
        cases js2 with
        | nil =>
          simp only [saAtom, y952_empty, y952_singleton, h12 j1 j0 (Ne.symm hj01), D952, W_pair]; omega
        | cons j2 js3 =>
          cases js3 with
          | cons _ _ => simp at hlen
          | nil =>
            have hj02 : j0 ≠ j2 := by
              have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_of_mem j1 (List.mem_cons_self ..))
            have hj12 : j1 ≠ j2 := by
              have := (List.nodup_cons.mp (List.nodup_cons.mp hJ).2).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom, y952_empty, y952_singleton,
              h12 j1 j0 (Ne.symm hj01), h12 j2 j0 (Ne.symm hj02), h12 j2 j1 (Ne.symm hj12),
              D952, W_pair]
            have h3b := h3_bounds j2 j1 j0 (Ne.symm hj12) (Ne.symm hj02) (Ne.symm hj01)
            omega
  | cons i0 is =>
    cases is with
    | nil =>
      cases J with
      | nil => simp [saAtom, y952_singleton]
      | cons j0 js =>
        have hij0 : i0 ≠ j0 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
        cases js with
        | nil =>
          simp only [saAtom, y952_singleton, h12 j0 i0 (Ne.symm hij0), W_pair]; omega
        | cons j1 js2 =>
          cases js2 with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hij1 : i0 ≠ j1 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_of_mem j0 (List.mem_cons_self ..))
            have hj01 : j0 ≠ j1 := by
              have := (List.nodup_cons.mp hJ).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom, y952_singleton, h12 j0 i0 (Ne.symm hij0), h12 j1 i0 (Ne.symm hij1), W_pair]
            have h3b := h3_bounds j1 j0 i0 (Ne.symm hj01) (Ne.symm hij1) (Ne.symm hij0)
            omega
    | cons i1 is2 =>
      have hi01 : i0 ≠ i1 := by
        have := (List.nodup_cons.mp hI).1; intro he; exact this (he ▸ List.mem_cons_self ..)
      cases is2 with
      | nil =>
        cases J with
        | nil => simp only [saAtom, h12 i0 i1 hi01, W_pair]; omega
        | cons j0 js =>
          cases js with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hi0j : i0 ≠ j0 := fun h => hdisj i0 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
            have hi1j : i1 ≠ j0 := fun h => hdisj i1 (List.mem_cons_of_mem i0 (List.mem_cons_self ..)) (h ▸ List.mem_cons_self ..)
            simp only [saAtom, h12 i0 i1 hi01, W_pair]
            have h3b := h3_bounds j0 i0 i1 (Ne.symm hi0j) (Ne.symm hi1j) hi01
            omega
      | cons i2 is3 =>
        cases is3 with
        | cons _ _ => simp at hlen; omega
        | nil =>
          cases J with
          | cons _ _ => simp at hlen; omega
          | nil =>
            have hi02 : i0 ≠ i2 := by
              have := (List.nodup_cons.mp hI).1; intro he; exact this (he ▸ List.mem_cons_of_mem i1 (List.mem_cons_self ..))
            have hi12 : i1 ≠ i2 := by
              have := (List.nodup_cons.mp (List.nodup_cons.mp hI).2).1; intro he; exact this (he ▸ List.mem_cons_self ..)
            simp only [saAtom]
            exact (h3_bounds i0 i1 i2 hi01 hi02 hi12).1

private theorem mem_iff_pair (a b : Nat) : ∀ u, u ∈ [b, a] ↔ u ∈ [a, b] := by
  intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; exact or_comm

private theorem saAtom_nonneg_of_4_sorted (x0 x1 x2 x3 : Nat)
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3)
    (I J : List Nat) (_ : I.Nodup) (hJ : J.Nodup)
    (hdisj : ∀ x ∈ I, x ∉ J)
    (hcov : ∀ x, x ∈ I ∨ x ∈ J ↔ x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3) :
    0 ≤ saAtom y952 I J := by
  have h16 := quad_all16_atoms_nonneg (x1 - x0) (x2 - x1) (x3 - x2) (by omega) (by omega) (by omega)
  have hgap1 : (x2 - x1) + (x3 - x2) = x3 - x1 := by omega
  have hgap2 : (x1 - x0) + (x2 - x1) = x2 - x0 := by omega
  have hy4 : y952 [x0, x1, x2, x3] = quadW952Gaps (x1 - x0) (x2 - x1) (x3 - x2) := by
    have hsd : sortDedup [x0, x1, x2, x3] = [x0, x1, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y952; rw [hsd]; rfl
  have hy_t0 : y952 [x0, x1, x2] = triW952 (triTagGaps (x1 - x0) (x2 - x1)) := by
    have hsd : sortDedup [x0, x1, x2] = [x0, x1, x2] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, h12, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y952; rw [hsd]; rfl
  have hy_t1 : y952 [x0, x1, x3] = triW952 (triTagGaps (x1 - x0) ((x2 - x1) + (x3 - x2))) := by
    have hsd : sortDedup [x0, x1, x3] = [x0, x1, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h01, Nat.lt_trans h12 h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y952; rw [hsd, hgap1]; rfl
  have hy_t2 : y952 [x0, x2, x3] = triW952 (triTagGaps ((x1 - x0) + (x2 - x1)) (x3 - x2)) := by
    have hsd : sortDedup [x0, x2, x3] = [x0, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨Nat.lt_trans h01 h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y952; rw [hsd, hgap2]; rfl
  have hy_t3 : y952 [x1, x2, x3] = triW952 (triTagGaps (x2 - x1) (x3 - x2)) := by
    have hsd : sortDedup [x1, x2, x3] = [x1, x2, x3] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨h12, h23, trivial⟩
        (fun a => mem_sortDedup a _)
    unfold y952; rw [hsd]; rfl
  have hmem_pair : ∀ a b : Nat, a < b → y952 [a, b] = W_pair := by
    intro a b hab
    have hsd : sortDedup [a, b] = [a, b] :=
      strictlySorted_eq_of_mem_iff (strictlySorted_sortDedup _) ⟨hab, trivial⟩
        (fun u => mem_sortDedup u _)
    unfold y952; rw [hsd]; rfl
  let b0 : Bool := decide (x0 ∈ I)
  let b1 : Bool := decide (x1 ∈ I)
  let b2 : Bool := decide (x2 ∈ I)
  let b3 : Bool := decide (x3 ∈ I)
  let I' : List Nat := (if b0 then [x0] else []) ++ (if b1 then [x1] else []) ++
                       (if b2 then [x2] else []) ++ (if b3 then [x3] else [])
  let J' : List Nat := (if !b0 then [x0] else []) ++ (if !b1 then [x1] else []) ++
                       (if !b2 then [x2] else []) ++ (if !b3 then [x3] else [])
  have hI_eq : ∀ a, a ∈ I ↔ a ∈ I' := by
    intro a; constructor
    · intro ha
      rcases (hcov a).mp (Or.inl ha) with rfl | rfl | rfl | rfl <;> simp [I', b0, b1, b2, b3, ha]
    · intro ha; simp only [I', List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · by_cases h : x0 ∈ I <;> simp [b0, h] at ha; subst ha; exact h
      · by_cases h : x1 ∈ I <;> simp [b1, h] at ha; subst ha; exact h
      · by_cases h : x2 ∈ I <;> simp [b2, h] at ha; subst ha; exact h
      · by_cases h : x3 ∈ I <;> simp [b3, h] at ha; subst ha; exact h
  have hJ_eq : ∀ a, a ∈ J ↔ a ∈ J' := by
    intro a; constructor
    · intro ha
      have hni : a ∉ I := fun hi => hdisj a hi ha
      rcases (hcov a).mp (Or.inr ha) with rfl | rfl | rfl | rfl <;> simp [J', b0, b1, b2, b3, hni]
    · intro ha; simp only [J', List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · by_cases h : x0 ∈ I; · simp [b0, h] at ha
        · simp [b0, h] at ha; rw [ha]; exact ((hcov x0).mpr (Or.inl rfl)).resolve_left h
      · by_cases h : x1 ∈ I; · simp [b1, h] at ha
        · simp [b1, h] at ha; rw [ha]; exact ((hcov x1).mpr (Or.inr (Or.inl rfl))).resolve_left h
      · by_cases h : x2 ∈ I; · simp [b2, h] at ha
        · simp [b2, h] at ha; rw [ha]; exact ((hcov x2).mpr (Or.inr (Or.inr (Or.inl rfl)))).resolve_left h
      · by_cases h : x3 ∈ I; · simp [b3, h] at ha
        · simp [b3, h] at ha; rw [ha]; exact ((hcov x3).mpr (Or.inr (Or.inr (Or.inr rfl)))).resolve_left h
  have hJ'_nd : J'.Nodup := by
    have h01' : x0 ≠ x1 := by omega
    have h02' : x0 ≠ x2 := by omega
    have h03' : x0 ≠ x3 := by omega
    have h12' : x1 ≠ x2 := by omega
    have h13' : x1 ≠ x3 := by omega
    have h23' : x2 ≠ x3 := by omega
    dsimp only [J']
    cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;>
      simp [List.nodup_cons, h01', h02', h03', h12', h13', h23']
  rw [saAtom_perm_I I I' J hI_eq, saAtom_J_inv I' J J' hJ hJ'_nd hJ_eq]
  unfold all16AtomsNonnegBool W_unit W_single W_pair at h16
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
  rcases h16 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩, ha9⟩, ha10⟩, ha11⟩, ha12⟩, ha13⟩, ha14⟩, ha15⟩, ha16⟩
  have hp01 := hmem_pair x0 x1 h01
  have hp02 := hmem_pair x0 x2 (Nat.lt_trans h01 h12)
  have hp03 := hmem_pair x0 x3 (Nat.lt_trans (Nat.lt_trans h01 h12) h23)
  have hp12 := hmem_pair x1 x2 h12
  have hp13 := hmem_pair x1 x3 (Nat.lt_trans h12 h23)
  have hp23 := hmem_pair x2 x3 h23
  have e4 : ∀ a b c d : Nat,
      (∀ u, u ∈ [a, b, c, d] ↔ u ∈ [x0, x1, x2, x3]) → y952 [a, b, c, d] = y952 [x0, x1, x2, x3] :=
    fun a b c d h => y952_perm_any _ _ h
  have q_3210 : y952 [x3, x2, x1, x0] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3201 : y952 [x3, x2, x0, x1] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3102 : y952 [x3, x1, x0, x2] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_2103 : y952 [x2, x1, x0, x3] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_3012 : y952 [x3, x0, x1, x2] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_2013 : y952 [x2, x0, x1, x3] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have q_1023 : y952 [x1, x0, x2, x3] = y952 [x0, x1, x2, x3] := e4 _ _ _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl <;> simp))
  have t_210 : y952 [x2, x1, x0] = y952 [x0, x1, x2] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_201 : y952 [x2, x0, x1] = y952 [x0, x1, x2] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_102 : y952 [x1, x0, x2] = y952 [x0, x1, x2] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_310 : y952 [x3, x1, x0] = y952 [x0, x1, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_301 : y952 [x3, x0, x1] = y952 [x0, x1, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_103 : y952 [x1, x0, x3] = y952 [x0, x1, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_320 : y952 [x3, x2, x0] = y952 [x0, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_302 : y952 [x3, x0, x2] = y952 [x0, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_203 : y952 [x2, x0, x3] = y952 [x0, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_321 : y952 [x3, x2, x1] = y952 [x1, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_312 : y952 [x3, x1, x2] = y952 [x1, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have t_213 : y952 [x2, x1, x3] = y952 [x1, x2, x3] := y952_perm_any _ _ (by intro u; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> simp))
  have p_10 : y952 [x1, x0] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x0 x1), hp01]
  have p_20 : y952 [x2, x0] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x0 x2), hp02]
  have p_30 : y952 [x3, x0] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x0 x3), hp03]
  have p_21 : y952 [x2, x1] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x1 x2), hp12]
  have p_31 : y952 [x3, x1] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x1 x3), hp13]
  have p_32 : y952 [x3, x2] = W_pair := by rw [y952_perm_any _ _ (mem_iff_pair x2 x3), hp23]
  dsimp only [I', J']
  cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;>
    simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
               List.nil_append, List.append_nil, List.cons_append, saAtom,
               q_3210, q_3201, q_3102, q_2103, q_3012, q_2013, q_1023,
               t_210, t_201, t_102, t_310, t_301, t_103, t_320, t_302, t_203, t_321, t_312, t_213,
               p_10, p_20, p_30, p_21, p_31, p_32, hp01, hp02, hp03, hp12, hp13, hp23,
               hy4, hy_t0, hy_t1, hy_t2, hy_t3, y952_empty, y952_singleton,
               D952, W_pair]
  all_goals omega

/-- **Unconditional All-`N` Four-Site Atom Nonnegativity for `y952`**:
    For EVERY `N : Nat` and EVERY disjoint `Nodup` `I, J` with `I.length + J.length ≤ 4`,
    `0 ≤ saAtom y952 I J`. -/
theorem y952_all_atoms_nonneg_all_N (I J : List Nat)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ 4) : 0 ≤ saAtom y952 I J := by
  by_cases h3 : I.length + J.length ≤ 3
  · exact saAtom_nonneg_of_len_le_3 I J hI hJ hdisj h3
  · have h4 : (I ++ J).length = 4 := by rw [List.length_append]; omega
    have hnd : (I ++ J).Nodup := List.nodup_append.mpr ⟨hI, hJ, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    have hslen : (sortDedup (I ++ J)).length = 4 := by
      rw [length_sortDedup_eq_of_nodup _ hnd, h4]
    have hss := strictlySorted_sortDedup (I ++ J)
    cases hsd : sortDedup (I ++ J) with
    | nil => simp [hsd] at hslen
    | cons x0 l1 =>
      cases l1 with
      | nil => simp [hsd] at hslen
      | cons x1 l2 =>
        cases l2 with
        | nil => simp [hsd] at hslen
        | cons x2 l3 =>
          cases l3 with
          | nil => simp [hsd] at hslen
          | cons x3 l4 =>
            cases l4 with
            | cons _ _ => simp [hsd] at hslen
            | nil =>
              rw [hsd] at hss
              apply saAtom_nonneg_of_4_sorted x0 x1 x2 x3 hss.1 hss.2.1 hss.2.2.1 I J hI hJ hdisj
              intro a
              have h1 := mem_sortDedup a (I ++ J)
              rw [hsd, List.mem_append] at h1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              exact h1.symm

end SA3AllN
