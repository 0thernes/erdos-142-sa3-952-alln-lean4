import SA3AllN.Disjoint000Base
import SA3AllN.Disjoint000Raw
import SA3AllN.Disjoint000C0
import SA3AllN.Disjoint000C1
import SA3AllN.Disjoint000C2
import SA3AllN.Disjoint000C3
import SA3AllN.Disjoint000C4
import SA3AllN.Disjoint000C5
import SA3AllN.Disjoint000C6
import SA3AllN.Disjoint000C7
import SA3AllN.Disjoint000C8
import SA3AllN.Disjoint000C9
import SA3AllN.Disjoint000C10

/-!
# Combined Pure-Kernel Certificate Umbrella for Disjoint Mask `000`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
-/

namespace SA3AllN

theorem case2b_fast_all_ok : pairs1237Half.all checkPair000Fast = true := by
  unfold pairs1237Half
  simp only [List.all_append, case2b_fast_c0, case2b_fast_c1, case2b_fast_c2, case2b_fast_c3, case2b_fast_c4, case2b_fast_c5, case2b_fast_c6, case2b_fast_c7, case2b_fast_c8, case2b_fast_c9, case2b_fast_c10]
  rfl

theorem case2b_all_ok : pairs1237Half.all checkPair000 = true := by
  rw [List.all_eq_true]
  intro p hp
  exact checkPair000_of_fast p (List.all_eq_true.mp pairs1237Half_valid p hp)
    (List.all_eq_true.mp case2b_fast_all_ok p hp)

end SA3AllN
