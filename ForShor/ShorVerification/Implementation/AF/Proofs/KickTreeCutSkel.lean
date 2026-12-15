import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeHyb

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

/-- #17h cut core on one arbitrary tree, including both Step 3 choices. -/
abbrev cutCore2_StmtTq (t : ShorLoweringTree) : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofTreeShaved P t) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofTreeShaved P t) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q),
    sf_HKPL (cutRunL (ofTreeShaved P t) σ p inst m .gadget) Q
      (afCutCoreAtLK P t (ofTreeShaved P t) σ p a flag inst m c ctrl .gadget)
      (afCutCoreAtL (ofTreeShaved P t) a flag inst m c ctrl)
      (afCutCoreAtLK P t (ofTreeShaved P t) σ p a flag inst m c ctrl .ledger)

/-- #17h flag-carry core on the same tree in gadget, printed and ledger modes. -/
abbrev flagCore2_StmtTq (t : ShorLoweringTree) : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofTreeShaved P t) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofTreeShaved P t) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q),
    sf_HKPL (cutRunL (ofTreeShaved P t) σ p inst m .gadget) Q
      (afFlagCoreAtLK P t (ofTreeShaved P t) σ p inst m c ctrl .gadget)
      (afFlagCoreAtL (ofTreeShaved P t) inst m c ctrl)
      (afFlagCoreAtLK P t (ofTreeShaved P t) σ p inst m c ctrl .ledger)

theorem cutRunL_eqTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode) :
    cutRunL (ofTreeShaved P t) σ p inst m mode = treeHybridRun P t σ p inst m mode := rfl

/-- With no cuts the slot replacements preserve the printed flag provider. -/
theorem afCutCoreAtL_flag (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    afCutCoreAtL L {} true inst m c ctrl = afFlagCoreAtL L inst m c ctrl := by
  have provider (ctx : ArithmeticAQFT.ArithmeticContext) :
      AFCut.afCutProvider L ctx {} = AFProvider.afProvider L ctx := rfl
  simp only [afCutCoreAtL, afFlagCoreAtL, AFCut.afCutCoreFor, ite_true, provider]

/-- The full cut estimate suffices for the flag-only board on the same tree. -/
theorem flagCore2_of_cutTq {t : ShorLoweringTree} (h : cutCore2_StmtTq t) : flagCore2_StmtTq t := by
  intro P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB
  have core := h P hP σ p hσ {} true inst m hK hodd c ctrl hc hctrl Q hQ hQB
  rw [afCutCoreAtL_flag] at core
  exact core

end Shor.AF.SF17h
