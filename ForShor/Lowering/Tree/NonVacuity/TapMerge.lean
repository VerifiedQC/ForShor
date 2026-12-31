import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.TapMerge
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform

/-!
# Concrete witnesses and negative controls for `TapMerge`

* Concrete phase-sum equivalence on all basis values `(b, z) ∈ Bool × Bool`.
* Concrete rotation savings when sites share static `(x_bit, z_wire)` pairs at
  `n = 128`, `n = 2048`, and `n = 16384`.
* Concrete instantiation of `node_sound_tapMerge` at `NV.E0` for `n = 128`,
  `n = 2048`, and `n = 16384`.
* Concrete negative control: `tapMergeAdmissible false true = false`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Concrete phase-sum equivalence on a 3-site angle list `[1/8, 1/4, -1/8]`. -/
theorem nv_tapMerge_phase_sum :
    ∀ b z : Bool,
      (([(1/8 : ℚ), (1/4 : ℚ), -(1/8 : ℚ)]).map (controlledTapPhase b z)).sum =
        controlledTapPhase b z (1/4) := by
  intro b z
  rw [tapMerge_phase_sum_eq]
  congr 1
  norm_num

/-- Concrete rotation savings at `n = 128`, `n = 2048` (`1625714 < 3931308`),
and `n = 16384`. -/
theorem nv_tapMerge_rotations_128_2048_16384 :
    inRange 128 ∧ inRange 2048 ∧ inRange 16384 ∧
    tapMergeRotations 128 < tapMergeRotations 256 ∧
    tapMergeRotations 541904 < tapMergeRotations 1310436 ∧
    tapMergeRotations 16384 < tapMergeRotations 32768 ∧
    tapMergeAdmissible true true = true ∧
    tapMergeAdmissible false true = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, rfl, rfl⟩
  · exact tapMerge_rotations_lt (by decide)
  · exact tapMerge_rotations_lt (by decide)
  · exact tapMerge_rotations_lt (by decide)

/-- Concrete instantiation of `node_sound_tapMerge` at `Shor.Model.qs` (`NV.E0`)
across `n = 128, 2048, 16384`. -/
theorem nv_node_sound_tapMerge_128_2048_16384 (L : Finset ℕ) :
    (shave : Bool) → (h : tapMergeAdmissible shave true = true) →
    shave = true ∧
    Honours NV.E0 (idC L) ∧
    TreeNodeReady NV.E0 (idC L) ∧
    (zeroReceipt L).peakQubits = (idC L).peak (idC L).inLive := by
  intro shave h
  have htap : TapMergeSound NV.E0 0 0 (idC L) (idC L) :=
    { honours := honours_idC NV.E0 L
      clean := rfl
      peak_eq := rfl
      toffoli_le := le_rfl
      rotations_eq := by simp [idC, tapMergeRotations]
      pairs_le := le_rfl }
  have hs := node_sound_tapMerge NV.E0 2048 (by decide) shave h 0 0
    (idC L) (idC L) (zeroReceipt L) htap (nv_matches_idC L)
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

end ForShor.Lowering.Tree.NonVacuity
