import SA3AllN.Disjoint000Base

namespace SA3AllN

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private def rawEdgeCheck (e1 e2 : Int) : Bool :=
  (pos1237_168.flatMap fun r1 =>
    pos1237_168.filterMap fun r2 =>
      if r1 == r2 then none
      else
        let D := r2 - r1
        let U := r2 * e1 - r1 * e2
        let V := (r2 - 168) * e1 - (r1 - 168) * e2
        if D < 0 then some (-D, -U, -V) else some (D, U, V)).all (fun (D, U, V) =>
    if D ≤ 0 || U == 0 || U == D || U == 2 * D || V == 0 || V == D || V == 2 * D || U == V ||
       !(decide (U + V ≤ 2 * D)) then true
    else pairs1237Half.any (fun (D', U', V') =>
      0 < D' && ((D * U' == D' * U && D * V' == D' * V) || (D * U' == D' * V && D * V' == D' * U))))

private theorem raw_e01 : rawEdgeCheck 0 1 = true := by decide +kernel
private theorem raw_e02 : rawEdgeCheck 0 2 = true := by decide +kernel
private theorem raw_e12 : rawEdgeCheck 1 2 = true := by decide +kernel

theorem pairs1237_raw_sound_half :
    pairs1237Raw.all (fun (D, U, V) =>
      if D ≤ 0 || U == 0 || U == D || U == 2 * D || V == 0 || V == D || V == 2 * D || U == V ||
         !(decide (U + V ≤ 2 * D)) then true
      else pairs1237Half.any (fun (D', U', V') =>
        0 < D' && ((D * U' == D' * U && D * V' == D' * V) || (D * U' == D' * V && D * V' == D' * U)))) = true := by
  unfold pairs1237Raw pairsRawFromPos
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append]
  have h01 := raw_e01; have h02 := raw_e02; have h12 := raw_e12
  unfold rawEdgeCheck at h01 h02 h12
  rw [h01, h02, h12]; rfl

end SA3AllN
