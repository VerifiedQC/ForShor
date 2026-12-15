import ForShor.Extensions.HRSHybrid.ShaveCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCertificate
import ForShor.ShorVerification.Implementation.AF.Proofs.Hybrid
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReferenceBoard
import ProviderCore
import CoherentHybrid

/-!
# The coherent AF hybrid peaks at 8,495 at 2048 bits: proof (package P-AF14)

Promoted 2026-12-11 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF14/run1` (`lean/Final.lean`; `thm:peak` and
`lem:nv` kernel-checked, judges faithful, $3.00). Run declarations verbatim (`sf_*`), wrapped in `namespace Hybrid.AFP14`
(they sat at the root). Proves `AFHybridCoherentPeak2048Stmt P` (`HRSHybrid/ShaveCoherentPeak.lean`) for every policy `P`:
from x ∪ data ∪ work ∪ {flag, carry, helper}, peak = live + 2 = 8,495 at xW 4,095 (Ross–Selinger; the MF 8,496 is not
modelled in Lean). The last section gives the reference names of `build_scope/packages/P-AF14/_judge/Reference.lean` in
`Shor.IR.HRSHybrid.ShaveCert`.
-/


open Shor Hybrid HybridLayout
open Shor.IR.HRSHybrid.ShaveCert Hybrid.AFP13

namespace Hybrid.AFP14


section
variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance)

theorem sf_live_eq : coherentLiveAt P inst Reference.m2048 =
    (sfRef P inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR P inst Reference.m2048)) := by
  unfold coherentLiveAt ScratchFreeConfig.coherentLive
  ext q
  simp [ScratchFreeConfig.baseNoCtrl]
  exact Iff.rfl

theorem sf_hx (m : ℕ) : (sfRef P inst m).CoherentLayout (HybridLayout.x inst.N (RR P inst m)) :=
  ⟨x_data_disjoint _ _, x_work_disjoint _ _ _, flag_not_x _ _ _⟩

theorem sf_card (hN : Is2048Bit inst.N) :
    (coherentLiveAt P inst Reference.m2048).card = Reference.referenceXWidth inst + 4398 := by
  rw [sf_live_eq, ScratchFreeConfig.coherentLive_card (sf_hx P inst _)]
  have h1 : (sfRef P inst Reference.m2048).data.width = 2048 := by
    exact (data_width _ _).trans (dataWidth_2048 hN)
  have h2 : (sfRef P inst Reference.m2048).work.width = 2347 := by
    exact (work_width _ _ _).trans (workWidth_m2048 hN)
  have h3 : (HybridLayout.x inst.N (RR P inst Reference.m2048)).width = Reference.referenceXWidth inst := by
    exact (x_width _ _).trans rfl
  rw [h1, h2, h3]

theorem sf_space (m : ℕ) (a : ℕ) (ha : Nat.Coprime a inst.N) (e q : ℕ)
    (hq : q ∈ (HybridLayout.x inst.N (RR P inst m)).active.qubits)
    (hc : Nat.Coprime (a ^ (2 ^ e) % inst.N) inst.N)
    (hctrl : ControlOutside inst.N m (RR P inst m) q) :
    HybridSpace (ArithmeticAQFT.configContext (cfgAt P inst m (a ^ (2 ^ e) % inst.N) hc q hctrl))
      ((sfRef P inst m).coherentLive (HybridLayout.x inst.N (RR P inst m))) := by
  have hx := sf_hx P inst m
  refine ⟨ScratchFreeConfig.stepCfg_base_sub (a := a) (ha := ha) (e := e) hx hq, fun r hr ho => ?_⟩
  refine ScratchFreeConfig.stepCfg_owned_live (a := a) (ha := ha) (e := e) hx hq r hr ?_
  simp only [Hybrid.coreOwned, List.mem_cons, List.mem_append] at ho
  simp only [ScratchFreeConfig.owned, List.mem_toFinset, List.mem_cons, List.mem_append]
  exact ho

theorem sf_qft2 (hN : Is2048Bit inst.N) :
    QubitCount.Rec.qftPeakOf (fun _ _ => 0)
      (HybridLayout.x inst.N (RR P inst Reference.m2048)).width = 2 := by
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  have hw : (HybridLayout.x inst.N (RR P inst Reference.m2048)).width = xWidth inst.N := x_width _ _
  have h2 : 2 ≤ (HybridLayout.x inst.N (RR P inst Reference.m2048)).width := by
    rw [hw]; unfold xWidth; omega
  refine le_antisymm (PhaseProductLowerer.ReferenceAF.qftPeakOf_zeroWalk_le _) ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h2
  rw [hk, QubitCount.Rec.qftPeakOf]
  exact le_max_of_le_left (by omega)
end

section sf_n45
open Shor Hybrid ArithmeticAQFT Shor.QubitCount

theorem sf_ownedFoot_of_primOnly : ∀ g : LowGate, g.primOnly = true →
    g.ownedFoot = g.usedQubits ∧ g.lowFootprint = g.usedQubits := by
  intro g
  induction g with
  | seq U V ihU ihV =>
      intro h
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.ownedFoot, LowGate.lowFootprint, LowGate.usedQubits,
        (ihU h.1).1, (ihV h.2).1, (ihU h.1).2, (ihV h.2).2]
      exact ⟨trivial, trivial⟩
  | adj U ih =>
      intro h
      simp only [LowGate.primOnly] at h
      simp only [LowGate.ownedFoot, LowGate.lowFootprint, LowGate.usedQubits]
      exact ih h
  | _ => intro h; first | (simp [LowGate.primOnly] at h; done) | exact ⟨rfl, rfl⟩

theorem sf_prim_signed (P : ShorLoweringPolicy) (θ : Angle) (x z : ExtReg) :
    ((PhaseProductLowerer.ofPolicyShaved P).lowerSignedPhaseProd θ x z).primOnly = true :=
  (AFP3C.lem_shapeOf P θ _ _ _ _ rfl).2.2

theorem sf_prim_csigned (P : ShorLoweringPolicy) (c : ℕ) (θ : Angle) (x z : ExtReg) :
    ((PhaseProductLowerer.ofPolicyShaved P).lowerCSignedPhaseProd c θ x z).primOnly = true :=
  (AFP3C.lem_shapeOf_ctrl P c θ _ _ _ _ rfl).2.2

theorem sf_prim_seq (l : List LowGate) (h : ∀ g ∈ l, g.primOnly = true) :
    (LowGate.sequence l).primOnly = true := by
  induction l with
  | nil => simp [LowGate.sequence, LowGate.primOnly]
  | cons g gs ih =>
    simp only [LowGate.sequence, LowGate.primOnly, Bool.and_eq_true]
    exact ⟨h g (by simp), ih fun g' hg' => h g' (by simp [hg'])⟩

theorem sf_prim_lowerOps (P : ShorLoweringPolicy) (ops : List AF.Op) :
    (AF.lowerOps (PhaseProductLowerer.ofPolicyShaved P) ops).primOnly = true := by
  unfold AF.lowerOps
  apply sf_prim_seq
  intro g hg
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 hg
  cases o <;> simp only [AF.opLow, LowGate.primOnly] <;>
    first | exact sf_prim_signed _ _ _ _ | exact sf_prim_csigned _ _ _ _ _

theorem sf_ownedFoot_lowerOps (P : ShorLoweringPolicy) (ctrl : Option ℕ) (a : Angle) (Pr Q : Reg) :
    (AF.lowerOps (PhaseProductLowerer.ofPolicyShaved P) (AF.callChild 0 ctrl a Pr Q false false)).ownedFoot
      ⊆ (AF7aH.cl ctrl ++ (Pr.qubits ++ Q.qubits)).toFinset := by
  have h := sf_ownedFoot_of_primOnly _
    (sf_prim_lowerOps P (AF.callChild 0 ctrl a Pr Q false false))
  rw [h.1]
  exact AF7aH.used_lowerOps _ ctrl a Pr Q (AF7aH.shaved_used P) (fun c _ => AF7aH.shaved_cused P c)

theorem sf_emptyPools_wires : Hybrid.AFProvider.emptyPools.wires = ∅ := by
  ext q
  simp [PolicyPools.wires, Hybrid.AFProvider.emptyPools, Reg.empty]

theorem sf_afMiddle_footIn (P : ShorLoweringPolicy) :
    Hybrid.MiddleOwnedFootIn Hybrid.AFProvider.emptyPools.wires
      (Hybrid.AFProvider.afMiddle (PhaseProductLowerer.ofPolicyShaved P)) := by
  intro x z θ
  rw [sf_emptyPools_wires, Finset.union_empty]
  have h := sf_ownedFoot_lowerOps P none θ x z
  simpa [AF7aH.cl, Hybrid.AFProvider.afMiddle, AF.lowerPhaseProdUsingAF] using h

theorem sf_afFoot {η : ℝ} (P : ShorLoweringPolicy) (cfg : ModMulConfig η) :
    (Hybrid.AFProvider.afProvider (PhaseProductLowerer.ofPolicyShaved P) (configContext cfg)).Foot
      (configContext cfg) Hybrid.AFProvider.emptyPools.wires := by
  have hmid := sf_afMiddle_footIn P
  have hw := sf_emptyPools_wires
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid _ _
  · exact hmid _ _
  · exact hmid _ _
  · exact fun _ => hmid _ _
  · have h := sf_ownedFoot_lowerOps P (some (configContext cfg).ctrl) (step1Coefficient (configContext cfg).c (configContext cfg).N) (configContext cfg).data.active (configContext cfg).work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto
  · have h := sf_ownedFoot_lowerOps P none (step2Coefficient (configContext cfg).N (configContext cfg).data (configContext cfg).work) (configContext cfg).work.active (dataCarry (configContext cfg))
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.nil_append, List.mem_toFinset, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset]
    tauto
  · have h := sf_ownedFoot_lowerOps P (some (configContext cfg).ctrl) (step5Coefficient (coreK5 (configContext cfg)) (configContext cfg).N) (dataCarry (configContext cfg)) (configContext cfg).work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto

theorem sf_afCorePools {η : ℝ} (cfg : ModMulConfig η) :
    CorePools (configContext cfg) Hybrid.AFProvider.emptyPools := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    simp [Hybrid.AFProvider.emptyPools, Reg.empty] at hq

end sf_n45

section assemble
open Shor ArithmeticAQFT

variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance)

theorem sf_step_walk (hP : P.Admissible) (m : ℕ) (a : ℕ) (ha : Nat.Coprime a inst.N) (e q : ℕ)
    (hq : q ∈ (HybridLayout.x inst.N (RR P inst m)).active.qubits) :
    WalkFact (QubitCount.scratchFor (PhaseProductLowerer.ofPolicyShaved P).policy.negation)
      ((sfRef P inst m).coherentLive (HybridLayout.x inst.N (RR P inst m)))
      (afCoreAt P inst m (a ^ (2 ^ e) % inst.N) q) 0 := by
  have hc : Nat.Coprime (a ^ (2 ^ e) % inst.N) inst.N := Shor.Readout.coprime_pow_mod a inst.N ha _
  have hctrl : ControlOutside inst.N m (RR P inst m) q :=
    controlOutside_of_mem_x (ScratchFreeConfig.mem_owned_of_active hq)
  rw [afCoreAt_eq_core P inst m _ q hc hctrl]
  have hiso : FullControlIsolated (configContext (cfgAt P inst m (a ^ (2 ^ e) % inst.N) hc q hctrl)) :=
    HybridLayout.fullControlIsolated
  have hprof : FactoringProfile (configContext (cfgAt P inst m (a ^ (2 ^ e) % inst.N) hc q hctrl)) :=
    HybridLayout.factoringProfile
  have hW := Hybrid.AFProvider.afProvider_walks (PhaseProductLowerer.ofPolicyShaved P)
    (PhaseProductLowerer.ofPolicyShaved_need P)
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk
    hP (cfgAt P inst m (a ^ (2 ^ e) % inst.N) hc q hctrl) hprof hiso
  have h := Hybrid.SiteProvider.core_walk_frame (cfgAt P inst m (a ^ (2 ^ e) % inst.N) hc q hctrl)
    hprof hW (sf_afFoot P _) (sf_afCorePools _)
    (sf_space P inst m a ha e q hq hc hctrl)
  rw [Hybrid.AFProvider.afTerms_total] at h
  exact h
end assemble

section final
open Shor ArithmeticAQFT

theorem sf_peak (P : Shor.ShorLoweringPolicy) : Shor.IR.HRSHybrid.ShaveCert.AFHybridCoherentPeak2048Stmt P := by
  intro hP inst hN hodd hq
  have hx := sf_hx P inst Reference.m2048
  have hcard := sf_card P inst hN
  have hw := sf_qft2 P inst hN
  have h := Hybrid.coherentCircuit_walk (L := PhaseProductLowerer.ofPolicyShaved P) hP
    (PhaseProductLowerer.ofPolicyShavedFacts P)
    (x := HybridLayout.x inst.N (RR P inst Reference.m2048)) (y := (HybridLayout.data inst.N (RR P inst Reference.m2048)).active)
    (fun e q => afCoreAt P inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q) (hq : _)
    (Ls := (sfRef P inst Reference.m2048).coherentLive (HybridLayout.x inst.N (RR P inst Reference.m2048))) (T := 0)
    ScratchFreeConfig.active_sub_coherentLive (fun _ h => ScratchFreeConfig.data_mem_coherentLive h)
    (ScratchFreeConfig.coherentLive_reserve hx)
    (fun i => sf_step_walk P inst hP Reference.m2048 inst.a inst.coprime i.1 _ (List.get_mem _ _)) true
  obtain ⟨h1, h2, -⟩ := h
  have hX : 0 < (HybridLayout.x inst.N (RR P inst Reference.m2048)).width := by
    have hb := QubitCount.log2_two_mul_sq_bounds hN
    have hw0 : (HybridLayout.x inst.N (RR P inst Reference.m2048)).width = xWidth inst.N := x_width _ _
    rw [hw0]; unfold xWidth; omega
  have hw' : QubitCount.Rec.qftPeakOf (PhaseProductLowerer.ofPolicyShavedFacts P).peak.need
      (HybridLayout.x inst.N (RR P inst Reference.m2048)).width = 2 := hw
  simp only [hX, ↓reduceIte, hw'] at h1 h2
  have e : afCoherentHybrid P inst Reference.m2048 hq =
      coherentCircuit (HybridLayout.x inst.N (RR P inst Reference.m2048)).active
        (HybridLayout.data inst.N (RR P inst Reference.m2048)).active
        (fun e q => afCoreAt P inst Reference.m2048 (inst.a ^ (2 ^ e) % inst.N) q)
        ((PhaseProductLowerer.ofPolicyShaved P).lowerGate
          (IQFT (HybridLayout.x inst.N (RR P inst Reference.m2048))) (hq : _)) := rfl
  have hl := sf_live_eq P inst
  refine ⟨hcard, ?_, ?_⟩
  · rw [e, hl]; exact h1
  · rw [e, hl]
    rw [hl] at hcard
    unfold LowGate.peakQubitsFor
    rw [h2]
    omega
end final

theorem sf_nv : PolicySubmission.Policies.AfPp2048.policy.policy.Admissible :=
  PolicySubmission.Policies.AfPp2048.admissible

end Hybrid.AFP14

/-! ## Reference-name aliases (P-AF14 `_judge/Reference.lean`) -/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

/-- `thm:peak`. -/
theorem afHybrid_coherent_peak2048 (P : ShorLoweringPolicy) : AFHybridCoherentPeak2048Stmt P :=
  Hybrid.AFP14.sf_peak P

/-- `lem:nv`. -/
theorem afHybrid_coherent_nonvacuous : PolicySubmission.Policies.AfPp2048.policy.policy.Admissible :=
  Hybrid.AFP14.sf_nv

end ShaveCert
end HRSHybrid
end IR
end Shor
