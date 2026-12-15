import ForShor.Extensions.HRSHybrid.ShaveMeasuredPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCertificate
import MeasuredHybrid

/-!
# The measured AF hybrid peaks at 4,399: proofs (policy and tree)

Each round's core is P-AF13's `afCoreAt_eq_core` provider core at the reference control (`firstControl`). It walks at
`+0` from the hybrid base (P-AF9's `afProvider_walks`, `afTerms_total`), and the base does not depend on the round's
multiplier. The hybrid's `measuredCircuit_fact` then gives the whole circuit, and `hybridBase_card` the size.
-/

open Shor Hybrid HybridLayout ArithmeticAQFT
open Shor.IR.HRSHybrid.ShaveCert

namespace Hybrid.AFP15

section policy
open Hybrid.AFP13
variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance)

theorem round_walk (hP : P.Admissible) (m c : ℕ) (hc : Nat.Coprime c inst.N) :
    Hybrid.WalkFact (Shor.QubitCount.scratchFor (PhaseProductLowerer.ofPolicyShaved P).policy.negation)
      (measuredBaseAt P inst m)
      (afCoreAt P inst m c (PhaseProductLowerer.Reference.referenceControl (Hybrid.AFP13.Lw P) inst m)) 0 := by
  have hctrl := firstControl_outside (ℓ := m) (R := Hybrid.AFP13.RR P inst m) (Hybrid.AFP13.hN1' inst)
  have e : PhaseProductLowerer.Reference.referenceControl (Hybrid.AFP13.Lw P) inst m = firstControl inst.N (Hybrid.AFP13.RR P inst m) (Hybrid.AFP13.hN1' inst) :=
    rfl
  rw [e, Hybrid.AFP13.afCoreAt_eq_core P inst m c _ hc hctrl]
  have hW := Hybrid.AFProvider.afProvider_walks (PhaseProductLowerer.ofPolicyShaved P)
    (PhaseProductLowerer.ofPolicyShaved_need P)
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk
    hP (Hybrid.AFP13.cfgAt P inst m c hc _ hctrl) HybridLayout.factoringProfile HybridLayout.fullControlIsolated
  have h := Hybrid.SiteProvider.core_walk (Hybrid.AFP13.cfgAt P inst m c hc _ hctrl) HybridLayout.factoringProfile hW
  rw [Hybrid.AFProvider.afTerms_total] at h
  exact h

theorem measured_fact (hP : P.Admissible) (m : ℕ) :
    Shor.Readout.MFact (PhaseProductLowerer.ofPolicyShaved P).policy (afMeasuredHybrid P inst m) (measuredBaseAt P inst m)
      (measuredBaseAt P inst m) ((measuredBaseAt P inst m).card + if Reference.referenceXWidth inst = 0 then 0 else 0) :=
  measuredCircuit_fact _ _ (fun _ hq => mem_hybridBase.mpr (Or.inr (Or.inr (Or.inl hq)))) ctrl_mem_hybridBase _
    fun _j _ => Hybrid.MFact.of_walk (round_walk P inst hP m _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _))

theorem base_card (hN : Is2048Bit inst.N) : (measuredBaseAt P inst Reference.m2048).card = 4399 := by
  have h := hybridBase_card (ctx := configContext (Hybrid.AFP13.cfgAt P inst Reference.m2048 1 (Nat.coprime_one_left _) _
    (firstControl_outside (ℓ := Reference.m2048) (R := Hybrid.AFP13.RR P inst Reference.m2048) (Hybrid.AFP13.hN1' inst))))
    HybridLayout.fullControlIsolated
  have h1 : (Hybrid.AFP13.sfRef P inst Reference.m2048).data.width = 2048 := (data_width _ _).trans (dataWidth_2048 hN)
  have h2 : (Hybrid.AFP13.sfRef P inst Reference.m2048).work.width = 2347 := (work_width _ _ _).trans (workWidth_m2048 hN)
  exact h.trans (congrArg (· + 4) (congrArg₂ (· + ·) h1 h2))

theorem peak (P : ShorLoweringPolicy) : AFHybridMeasuredPeak2048Stmt P := by
  intro hP inst hN
  have h := measured_fact P inst hP Reference.m2048
  have hc := base_card P inst hN
  simp only [ite_self, Nat.add_zero] at h
  exact ⟨hc, h.1, h.2.trans hc⟩

end policy

section tree
open Hybrid.AFP13T
variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance)

theorem tree_round_walk (hP : P.Admissible) (m c : ℕ) (hc : Nat.Coprime c inst.N) :
    Hybrid.WalkFact (Shor.QubitCount.scratchFor (PhaseProductLowerer.ofTreeShaved P t).policy.negation)
      (measuredBaseAtTree P t inst m)
      (afTreeCoreAt P t inst m c (PhaseProductLowerer.Reference.referenceControl (Hybrid.AFP13T.Lw P t) inst m)) 0 := by
  have hctrl := firstControl_outside (ℓ := m) (R := Hybrid.AFP13T.RR P t inst m) (Hybrid.AFP13T.hN1' inst)
  have e : PhaseProductLowerer.Reference.referenceControl (Hybrid.AFP13T.Lw P t) inst m =
      firstControl inst.N (Hybrid.AFP13T.RR P t inst m) (Hybrid.AFP13T.hN1' inst) := rfl
  rw [e, Hybrid.AFP13T.afCoreAt_eq_core P t inst m c _ hc hctrl]
  have hW := Hybrid.AFProvider.afProvider_walks (PhaseProductLowerer.ofTreeShaved P t) rfl
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk
    hP (Hybrid.AFP13T.cfgAt P t inst m c hc _ hctrl) HybridLayout.factoringProfile HybridLayout.fullControlIsolated
  have h := Hybrid.SiteProvider.core_walk (Hybrid.AFP13T.cfgAt P t inst m c hc _ hctrl) HybridLayout.factoringProfile hW
  rw [Hybrid.AFProvider.afTerms_total] at h
  exact h

theorem tree_measured_fact (hP : P.Admissible) (m : ℕ) :
    Shor.Readout.MFact (PhaseProductLowerer.ofTreeShaved P t).policy (afTreeMeasuredHybrid P t inst m) (measuredBaseAtTree P t inst m)
      (measuredBaseAtTree P t inst m)
      ((measuredBaseAtTree P t inst m).card + if Reference.referenceXWidth inst = 0 then 0 else 0) :=
  measuredCircuit_fact _ _ (fun _ hq => mem_hybridBase.mpr (Or.inr (Or.inr (Or.inl hq)))) ctrl_mem_hybridBase _
    fun _j _ => Hybrid.MFact.of_walk (tree_round_walk P t inst hP m _ (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _))

theorem tree_base_card (hN : Is2048Bit inst.N) : (measuredBaseAtTree P t inst Reference.m2048).card = 4399 := by
  have h := hybridBase_card (ctx := configContext (Hybrid.AFP13T.cfgAt P t inst Reference.m2048 1 (Nat.coprime_one_left _) _
    (firstControl_outside (ℓ := Reference.m2048) (R := Hybrid.AFP13T.RR P t inst Reference.m2048) (Hybrid.AFP13T.hN1' inst))))
    HybridLayout.fullControlIsolated
  have h1 : (Hybrid.AFP13T.sfRef P t inst Reference.m2048).data.width = 2048 := (data_width _ _).trans (dataWidth_2048 hN)
  have h2 : (Hybrid.AFP13T.sfRef P t inst Reference.m2048).work.width = 2347 := (work_width _ _ _).trans (workWidth_m2048 hN)
  exact h.trans (congrArg (· + 4) (congrArg₂ (· + ·) h1 h2))

theorem tree_peak (P : ShorLoweringPolicy) (t : ShorLoweringTree) : AFTreeHybridMeasuredPeak2048Stmt P t := by
  intro hP inst hN
  have h := tree_measured_fact P t inst hP Reference.m2048
  have hc := tree_base_card P t inst hN
  simp only [ite_self, Nat.add_zero] at h
  exact ⟨hc, h.1, h.2.trans hc⟩

end tree

end Hybrid.AFP15

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

theorem afHybrid_measured_peak2048 (P : ShorLoweringPolicy) : AFHybridMeasuredPeak2048Stmt P :=
  Hybrid.AFP15.peak P

theorem afTreeHybrid_measured_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AFTreeHybridMeasuredPeak2048Stmt P t :=
  Hybrid.AFP15.tree_peak P t

end ShaveCert
end HRSHybrid
end IR
end Shor
