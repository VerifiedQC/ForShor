import ForShor.Lowering.Construct.LeafFormKickProofs
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.NonVacuity

/-!
# Concrete witnesses for the kick leaf-form proofs (`Shor.Model.qs`)
-/

namespace ForShor.Lowering.Construct.NonVacuityKick

open Shor Shor.AF Shor.AF.Kick Shor.AF.KickForm Shor.AF.KickLower
open ForShor.Lowering.Tree ForShor.Lowering.Construct.LeafForm

/-- Concrete `Shor.Model.qs` instantiation of `ctrl_minus_i_then_sdag`. -/
theorem nv_ctrl_minus_i_then_sdag :
    CtrlMinusIThenSdagStmt Model.qs :=
  ctrl_minus_i_then_sdag Model.qs

/-- Concrete `NV.E0` instantiation of `not_nodeSoundLeafFormUniform_empty_sites`. -/
theorem nv_not_uniform_empty_sites :
    ¬ NodeSoundLeafFormUniformStmt :=
  not_nodeSoundLeafFormUniform_empty_sites NonVacuity.NV.E0

/-- Concrete `NV.E0` instantiation of `inWindow_walk_of_kickFrame` at `lay.car = ⟨[10], _⟩`,
    `L = {0, 1}` (peak `2 + 1 = 3`). -/
theorem nv_inWindow_walk_peak :
    let lay : KLayout := ⟨⟨[2, 3, 4, 5], by decide⟩, ⟨[10], by decide⟩, 11, false, 11⟩
    LowGate.peakQubitsFor NonVacuity.NV.E0.negation (inWindow lay.car .id) {0, 1} = 3 := by
  dsimp only
  let lay : KLayout := ⟨⟨[2, 3, 4, 5], by decide⟩, ⟨[10], by decide⟩, 11, false, 11⟩
  have hframe : KickFrame lay (inWindow lay.car .id) {0, 1} := by
    refine ⟨?_, ?_, by decide⟩
    · intro q hq
      have hq10 : q = 10 := by
        revert q hq
        decide
      right
      simp [lay, hq10]
    · intro q hq
      simp [lay] at hq
      subst hq
      decide
  obtain ⟨_, _, hpk⟩ :=
    inWindow_walk_of_kickFrame NonVacuity.NV.E0.negation lay .id {0, 1} rfl hframe
  rw [hpk]
  decide

#print axioms cmaRows_not_andsStar
#print axioms ctrl_minus_i_then_sdag
#print axioms not_nodeSoundLeafFormUniform_empty_sites
#print axioms node_sound_leafForm_cma
#print axioms nv_inWindow_walk_peak

end ForShor.Lowering.Construct.NonVacuityKick
