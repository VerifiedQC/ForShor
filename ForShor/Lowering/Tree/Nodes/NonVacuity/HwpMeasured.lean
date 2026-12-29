import ForShor.Lowering.Tree.Nodes.HwpMeasured
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Concrete witnesses for the measured Hamming-weight phase leaf

The semantics is the library's standard model `Shor.Model.qs`; the words are
ground. The leaf's angle is exact, so the witnesses are equalities, not bounds.

This module imports the standard model, so it is a root of its own, outside the
closure of `ForShor.Lowering.Tree`.
-/

namespace ForShor.Lowering.Tree.NonVacuityHwp

open Shor

/-- A three-bit measured word of Hamming weight two. -/
def w3 : Record := [true, false, true]

/-- The accumulated angle of `w3` at `θ = 1/8` is `1/4`, not `3/8`. -/
theorem nv_sum_w3 : hwpAngleSum (1 / 8) w3 = 1 / 4 := by
  rw [hwp_measured_sum]
  norm_num [w3, List.count_cons]

/-- The leaf's circuit on `w3` is exactly the single rotation `Phase t (1/4)`. -/
theorem nv_chain_eq_phase (t : ℕ) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (hwpChain t (1 / 8) w3) (Model.qs.ket b)
      = LowerGateClass.evalL (qs := Model.qs) (LowGate.Phase t (1 / 4)) (Model.qs.ket b) := by
  rw [evalL_hwpChain_ket_eq_phase]
  norm_num [w3, List.count_cons]

/-- The leaf charges two rotations on `w3`, one per set bit. -/
theorem nv_rotations_w3 (t : ℕ) :
    rotationAngles (hwpChain t (1 / 8) w3) = Multiset.replicate 2 (1 / 8 : ℚ) := by
  rw [rotationAngles_hwpChain]
  norm_num [w3, List.count_cons]

/-- **The negative control**: billing the leaf by the word's width over-counts.
At `θ = 1/8` the exact angle is `1/4`, while `θ` times the width is `3/8`. -/
theorem nv_width_billing_wrong : hwpAngleSum (1 / 8) w3 ≠ (1 / 8 : ℚ) * w3.length := by
  rw [nv_sum_w3]
  norm_num [w3]

/-! ## Ground widths

The leaf's law is per-word, so it holds at every width; the three ends of the
release's range are checked here on the all-ones word, whose weight is the
width.
-/

/-- At `n = 128`. -/
theorem nv_sum_128 (θ : ℚ) : hwpAngleSum θ (List.replicate 128 true) = θ * 128 := by
  rw [hwp_measured_sum, List.count_replicate]
  norm_num

/-- At `n = 2048`. -/
theorem nv_sum_2048 (θ : ℚ) : hwpAngleSum θ (List.replicate 2048 true) = θ * 2048 := by
  rw [hwp_measured_sum, List.count_replicate]
  norm_num

/-- At `n = 16384`. -/
theorem nv_sum_16384 (θ : ℚ) : hwpAngleSum θ (List.replicate 16384 true) = θ * 16384 := by
  rw [hwp_measured_sum, List.count_replicate]
  norm_num

/-- The rotations charged at `n = 16384` are the width, since every bit is set. -/
theorem nv_card_16384 (t : ℕ) (θ : ℚ) :
    Multiset.card (rotationAngles (hwpChain t θ (List.replicate 16384 true))) = 16384 := by
  rw [hwp_card_rotations, List.count_replicate]
  norm_num

end ForShor.Lowering.Tree.NonVacuityHwp
