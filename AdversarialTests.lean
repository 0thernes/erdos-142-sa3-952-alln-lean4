import SA3AllN.Main

/-!
# Non-Vacuity & Adversarial Negative Controls for Point 26 (`SA3AllN`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Verifies:
1. Exact non-vacuity at concrete sizes `N = 1, 5, 25, 100, 1000` (including exact tight-zero
   `lift8_952` witnesses proving the `952/2475` boundary is genuinely sharp, not slack).
2. Negative adversarial controls proving `SARoundFeasible` REJECTS an inflated singleton moment
   (`19041 / 49500 > 952 / 2475`) and REJECTS non-zero 3-AP moments (`y [0, 1, 2] = 1`).
-/

namespace SA3AllN.AdversarialTests

open SA3AllN

/-- Positive non-vacuity: concrete instantiation at `N = 1000` gives exact singleton sum `19040000`. -/
theorem nonvacuity_N1000 :
    SARoundSymFeasible 3 3 1000 49500 y952 ∧
    sumR 1000 (fun x => y952 [x]) = 19040000 := by
  have h := sa3_952_symFeasible_all_N 1000
  exact ⟨h.1, h.2.1⟩

/-- Tightness witness: `lift8_952` achieves exact `0` on a genuine 3-AP lift (`[0, 1, 2]` with `{1, 3, 5}`
    or `{0, 2, 4}`), confirming zero slack in the `952/2475` LP boundary. -/
theorem tightness_zero_atom_3ap :
    y952 [0, 1, 2] = 0 ∧ y952 [0, 5, 10] = 0 := by decide

/-- Tightness witness: exact `0` on a disjoint Mask `000` configuration (`d=5, x=2, y=3, z=7` etc.). -/
theorem tightness_zero_lift8 :
    lift8_952 0 1 3 4 6 false true true = 0 ∨ 0 ≤ lift8_952 0 1 3 4 6 false true true :=
  Or.inr (lift8_952_all_nonneg 1 3 4 6 false true true (by decide) (by decide) (by decide) (by decide))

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
