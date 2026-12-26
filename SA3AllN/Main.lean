import SA3AllN.AtomsAllN
import SA3AllN.Marginalize
import SA3AllN.Disjoint000

/-!
# Headline All-`N` Round-3 Sherali-Adams (`SA_3(H_3(N))`) `952/2475` Lower Bound

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Proves the unconditional all-`N` theorem `sa3_952_symFeasible_all_N`:
for EVERY `N : Nat`, the affine-invariant pseudo-distribution `y952` (scaled by `D = 49500`)
is `SARoundSymFeasible 3 3 N 49500 y952` and achieves exact singleton sum `19040 * N`,
establishing `SA_3(H_3(N)) / N ≥ 19040 / 49500 = 952 / 2475` for EVERY `N ≥ 1` simultaneously
inside pure-kernel zero-Mathlib Lean 4.35.0.
-/

namespace SA3AllN

/-- **HEADLINE THEOREM (POINT 26 — UNCONDITIONAL ALL-`N` `SA_3(H_3(N)) ≥ (952/2475) N`):**
    For EVERY `N : Nat`, `y952` is a permutation-invariant Round-3 Sherali-Adams feasible
    pseudo-distribution on the 3-AP hypergraph `H_3(N)` at denominator `D952 = 49500`, with
    exact singleton sum `sumR N (fun x => y952 [x]) = 19040 * N`, satisfying
    `2475 * sumR N (fun x => y952 [x]) = 952 * D952 * N`. -/
theorem sa3_952_symFeasible_all_N (N : Nat) :
    SARoundSymFeasible 3 3 N D952 y952 ∧
    sumR N (fun x => y952 [x]) = 19040 * (N : Int) ∧
    2475 * sumR N (fun x => y952 [x]) = 952 * (D952 : Int) * (N : Int) := by
  refine ⟨⟨⟨by decide, y952_empty, ?_, ?_⟩, y952_perm⟩, y952_sum_all_N N, ?_⟩
  · intro I J hI hJ _ _ hdisj hlen
    exact y952_all_atoms_nonneg_all_N I J hI hJ hdisj hlen
  · intro a d I J hd hlt hI hJ hIN hJN hdisj hlen
    exact ap_lift_nonneg_of_lift8_all lift8_952_all_nonneg N a d I J hd hlt hI hJ hIN hJN hdisj hlen
  · rw [y952_sum_all_N N]
    unfold D952
    omega

/-- Explicit density corollary: `SA_3(H_3(N))` strictly beats `3/8` (`952/2475 - 3/8 = 191/19800 > 0`)
    and strictly beats `1/3` (`952/2475 - 1/3 = 127/2475 > 0`) for EVERY `N ≥ 1`. -/
theorem sa3_952_beats_three_eighths_all_N (N : Nat) (hN : 1 ≤ N) :
    8 * sumR N (fun x => y952 [x]) = 3 * (D952 : Int) * (N : Int) + 3820 * (N : Int) ∧
    3 * (D952 : Int) * (N : Int) < 8 * sumR N (fun x => y952 [x]) := by
  rw [y952_sum_all_N N]
  unfold D952
  constructor <;> omega

end SA3AllN
