import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickPilot
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickMenu
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreePlainPeak
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeOffLedger

/-! # Plain tree driver: initialized inputs and the two B20 plain pilots -/

namespace Hybrid.J5Aqft.KickCert.TreePilot

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickLower Shor.AF.KickBoards TreeKickWalk TreeMenu

section Preparation

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {inst : ShorOrderFindingInstance} {m : ℕ}
  (b : Board P t inst m)

private theorem read_zero (r : Reg) : RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis)) = 0 :=
  (read_zero_iff _ _).mpr (fun _ _ => rfl)

private theorem data_pos : 0 < regSize b.rl.data.active :=
  regSize_pos_of_log2 inst.N (by have := inst.range; omega) _ b.dataWidth

noncomputable def zeroKet : Model.qs.State := Model.qs.ket RegEncoding.zero

theorem measured_start : LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active) zeroKet = b.start := by
  rw [evalL_initY1Low, zeroKet, eval_initY1_start b.rl.data _ (data_pos b) (read_zero _)]
  rfl

/-- The coherent chain receives the real Hadamard-then-initialization state. -/
noncomputable def prepared : Model.qs.State :=
  LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active)
    (LowerGateClass.evalL (qs := Model.qs) (hRegLow b.rl.x.active) zeroKet)

theorem prepared_mem : prepared b ∈ b.span := by
  have hyx : Shor.Disjoint b.rl.data.active b.rl.x.active :=
    Shor.Disjoint.symm (ExtReg.activeDisjoint_of_ownedDisjoint b.space.exponent_data_disjoint)
  rw [prepared, evalL_hRegLow, evalL_initY1Low, zeroKet,
    eval_Hreg_zero_uniform_sum b.rl.x _ (read_zero _), ← gateL_apply (qs := Model.qs), map_smul, map_sum]
  apply b.span.smul_mem
  refine Submodule.sum_mem _ fun i _ => ?_
  let x : Model.qs.Basis := RegEncoding.writeNat b.rl.x.active i.val RegEncoding.zero
  have hy : RegEncoding.toNat b.rl.data.active x = 0 := by
    unfold x
    rw [toNat_left_write_right _ _ hyx, read_zero]
  have hx : b.side x := by
    intro q hq _
    exact (RegEncoding.bit_writeNat_out _ _ _ _ hq).trans (RegEncoding.bit_zero q)
  have hn : 1 < inst.N := by have := inst.range; omega
  rw [gateL_apply, eval_initY1_start b.rl.data x (data_pos b) hy]
  exact Submodule.subset_span ⟨_, ⟨(RegEncoding.toNat_writeNat_of_lt _ _ x (hn.trans_le b.capacity)).trans_lt hn,
    b.write_data x 1 hx⟩, rfl⟩

/-- No new clean bit is assumed. The all-off idle index is outside both input registers. -/
theorem idle_clean (p : KParams) (ψ : Model.State) (hψ : ψ ∈ b.span) :
    AFP12.sf_Cl Model.qs {layoutTop b.rl} ψ := by
  refine sf_Cl_mono ?_ (b.span_clean TreePlain.off p ψ hψ)
  rw [TreePlain.off_coreT]
  exact fun _ h => Or.inl (Or.inl (Or.inr h))

theorem initial_clean (p : KParams) :
    AFP12.sf_Cl Model.qs (coreT TreePlain.off p b.rl)
      (LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active) zeroKet) ∧
    AFP12.sf_Cl Model.qs (coreT TreePlain.off p b.rl) (prepared b) := by
  rw [measured_start]
  exact ⟨b.span_clean _ _ _ b.start_mem, b.span_clean _ _ _ (prepared_mem b)⟩

end Preparation

local notation "pilotP" => TreePolicySubmission.policy.policy
local notation "pilotT" => TreePolicySubmission.policy.tree
local notation "adm" => TreePolicySubmission.policy.policy_admissible
local notation "lvl" => Shor.Reference.m2048

variable (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)

include hN in
/-- The ordinary live sets have no catalyst, carries or idle index. -/
theorem plain_bases (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (TreePlain.scBase P t inst lvl).card = 8796 ∧
    (ReferenceAF.baseSet (ofTreeShaved P t) inst lvl).card = Shor.Reference.referenceXWidth inst + 8795 ∧
    (Shor.Reference.referenceXWidth inst = 4095 ∨ Shor.Reference.referenceXWidth inst = 4096) := by
  let F := ofTreeShaved P t
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  refine ⟨?_, ?_, hx⟩
  · have hc := Readout.orderFindingBaseSetSC_card (PhaseProductLowerer.Reference.referenceCircuitWorkspace F inst lvl)
      (PhaseProductLowerer.Reference.referenceStep4Workspace F inst lvl)
      (PhaseProductLowerer.Reference.referenceSemiclassicalLayout F inst lvl)
    have d : (scLayout P t inst lvl).data.width = 2048 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width F inst lvl).trans hd
    have w : (scLayout P t inst lvl).work.width = 2347 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_work_width F inst lvl).trans hw
    have s : (scLayout P t inst lvl).scratch.width = 4398 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width F inst lvl).trans hs
    refine hc.trans ?_
    rw [d, w, s]
  · let ok := ReferenceAF.layoutOK F inst lvl
    refine (base_card ok.modMul ok.step4Workspace (ReferenceAF.orderFindingSpaceLayout F inst lvl)).trans ?_
    rw [ReferenceAF.x_width, ReferenceAF.data_width, ReferenceAF.work_width, ReferenceAF.scratch_width, hd, hw, hs]

/-- T-20jm: the plain measured tree circuit, before any synthesis accounting. -/
theorem t20jm_plain :
    let B := TreePlain.scBase pilotP pilotT inst lvl
    let g := j5AqftTreeSemiclassical pilotP pilotT work45 inst lvl (sc_workspace pilotP pilotT adm inst hN)
    g.after B = B ∧ g.peakQubitsFor .oneQubit B = B.card + 3 ∧
      ∀ p, j5AqftTreeSemiclassicalK pilotP pilotT TreePlain.off p work45 inst lvl
        (sc_workspace pilotP pilotT adm inst hN) = g ∧ ledgerUnitsM g = 0 := by
  let ws := sc_workspace pilotP pilotT adm inst hN
  have fits := sc_fits pilotP pilotT adm inst hN work45 work45_ok
  obtain ⟨restore, peak⟩ := TreePlain.measured_peak adm work45 ws fits
  refine ⟨restore, peak, fun p => ⟨TreePlain.measured_off adm p work45 ws, ?_⟩⟩
  have hz := TreePlain.measured_ledger_zero adm p (size2048 inst hN) work45 ws fits
  rw [TreePlain.scOffMode_eq adm] at hz
  exact hz

/-- T-20j: direct plain coherent walk with every active exponent control and the final IQFT. -/
theorem t20j_plain :
    let B := ReferenceAF.baseSet (ofTreeShaved pilotP pilotT) inst lvl
    let g := j5AqftTreeCoherent pilotP pilotT carry45 inst lvl (iqft_workspace pilotP pilotT adm inst hN)
      (co_workspace pilotP pilotT adm inst hN)
    after g true B = B ∧ g.peakQubitsFor .oneQubit B = B.card + 3 ∧
      ∀ p, j5AqftTreeCoherentK pilotP pilotT TreePlain.off p carry45 inst lvl
        (iqft_workspace pilotP pilotT adm inst hN) (co_workspace pilotP pilotT adm inst hN) = g ∧ ledgerUnits g = 0 := by
  let ws := co_workspace pilotP pilotT adm inst hN
  let hq := iqft_workspace pilotP pilotT adm inst hN
  have fits := co_fits pilotP pilotT adm inst hN carry45 carry45_ok
  obtain ⟨restore, peak⟩ := TreePlain.coherent_peak adm carry45 hq ws fits
  refine ⟨restore, peak, fun p => ⟨TreePlain.coherent_off adm p carry45 hq ws, ?_⟩⟩
  have hz := TreePlain.coherent_ledger_zero adm p (size2048 inst hN) carry45 hq ws fits
  rw [TreePlain.coOffMode_eq adm] at hz
  exact hz

end Hybrid.J5Aqft.KickCert.TreePilot
