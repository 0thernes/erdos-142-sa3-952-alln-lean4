import SA3AllN.Main

/-!
# Non-Vacuity & Adversarial Negative Controls for Point 26 (`SA3AllN`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

This file checks the sum at N = 1000 and concrete zero values.
One binding inequality does not prove optimality of the whole relaxation.
The negative controls use a nonzero 3-AP weight and a singleton weight of 33001.
-/

namespace SA3AllN.AdversarialTests

open SA3AllN

/-- Positive non-vacuity: concrete instantiation at `N = 1000` gives exact singleton sum `19040000`. -/
theorem nonvacuity_N1000 :
    SARoundSymFeasible 3 3 1000 49500 y952 ∧
    sumR 1000 (fun x => y952 [x]) = 19040000 := by
  have h := sa3_952_symFeasible_all_N 1000
  exact ⟨h.1, h.2.1⟩

/-- Triples in arithmetic progression have zero weight. -/
theorem tightness_zero_atom_3ap :
    y952 [0, 1, 2] = 0 ∧ y952 [0, 5, 10] = 0 := by decide

/-- The edge (0,4,8) and the three negative literals on (1,3,9) are disjoint.
    This particular lifted constraint is tight. -/
theorem tightness_zero_lift8 :
    lift8_952 0 4 1 3 9 false false false = 0 := by decide +kernel

/-- The former example has positive slack. Nonnegativity alone cannot test equality. -/
theorem previous_lift8_positive_slack :
    lift8_952 0 1 3 4 6 false true true = 4404 := by decide +kernel

/-- Adversarial negative control 1: any pseudo-distribution assigning positive mass `1` to the
    3-AP `[0, 1, 2]` FAILS `SARoundFeasible 3 3 3 49500`! -/
def badY_ap (S : List Nat) : Int :=
  if sortDedup S == [0, 1, 2] then 1 else y952 S

theorem adversarial_rejects_nonzero_3ap :
    ¬ SARoundFeasible 3 3 3 49500 badY_ap := by
  intro h
  have hlift := h.ap_lift_nonneg 0 1 [0, 1, 2] [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval : ((3 - 1 : Nat) : Int) * saAtom badY_ap [0, 1, 2] [] -
      sumR 3 (fun t => saAtomMulX badY_ap [0, 1, 2] [] (0 + t * 1)) = -1 := by decide
  omega

/-- Adversarial negative control 2: inflating the singleton moment above `2/3` (`33001 / 49500`)
    FAILS even Round-0 3-AP lift on `[0, 1, 2]`! -/
def badY_overdensity (S : List Nat) : Int :=
  match sortDedup S with
  | [] => 49500
  | [_] => 33001
  | _ => 0

theorem adversarial_rejects_overdensity :
    ¬ SARoundFeasible 3 3 3 49500 badY_overdensity := by
  intro h
  have hlift := h.ap_lift_nonneg 0 1 [] [] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval : ((3 - 1 : Nat) : Int) * saAtom badY_overdensity [] [] -
      sumR 3 (fun t => saAtomMulX badY_overdensity [] [] (0 + t * 1)) = -3 := by decide
  omega

end SA3AllN.AdversarialTests
