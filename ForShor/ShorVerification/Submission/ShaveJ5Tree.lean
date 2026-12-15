import ForShor.ShorVerification.Submission.ShaveJ5
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed

/-!
# The J5 full-board circuits of a tree submission (`ofTreeShaved P t`)

The tree's `.shave` document prints the J5 full board with every phase product lowered through the tree lowerer
`ofTreeShaved P t` (`AFSym.treeFullDoc`): ForShor's reference order finding with the scratch comparator, every
`PhaseProdUsing`/`CPhaseProdUsing` site its square+strip site (`AF.fullBoardAF 1`), on the AF reference layout. It is
P-AF12's circuit with the tree lowerer in place of `ofPolicyShaved P`.

* `ready_of_zeroNeed`: P-AF7b's readiness (`AF7bC.ready`) for every lowerer with no reserve need; `ready_treeShaved`.
* **Qubits (proved here):** `j5TreeCoherentPeak2048` (`xW + 8795 + step3Peak`, 12,893 at the one-qubit negation) and
  `j5TreeSemiclassicalPeak2048` (8,799), from the tree lowerer's walks at `0` (`ofTreeShavedFacts`), as P-AF7b's.
* **Certificates:** `J5TreeAgreeStmt`, `J5TreeCoherentCorrectStmt`, `J5TreeSemiclassicalCorrectStmt`, P-AF12's with
  `ofTreeShaved P t`, proved in `Submission/Proofs/ShaveJ5Tree.lean` (`j5Tree_agree`, `j5Tree_coherent_correct`,
  `j5Tree_semiclassical_correct`): P-AF12's proof carries over unchanged with the tree lowerer (it uses only the
  lowerer's zero need, its readiness and the generic lowering lemmas).
-/

namespace Shor

open Gate QubitCount
open _root_.Shor.Reference

namespace PhaseProductLowerer
namespace ReferenceAF

/-- `AF7bC.ready` for any lowerer with no reserve need. -/
theorem ready_of_zeroNeed (L : PhaseProductLowerer) (hn : L.need = AF.zeroNeed) (ρ : ℚ) : ReadyStmt L ρ := by
  intro inst m
  have hneed : ∀ wx wz, L.need wx wz = (0, 0) := fun _ _ => by rw [hn]; rfl
  have hlayout :
      ModExpLayout (ReferenceAF.x L inst m).active (ReferenceAF.data L inst m) (ReferenceAF.work L inst m)
        (ReferenceAF.flag L inst m) :=
    modExpLayout_of_disjoint
      (ReferenceAF.x_data_disjoint _ inst m)
      (ReferenceAF.data_work_disjoint _ inst m)
      (ReferenceAF.flag_outside_data _ inst m)
      (ReferenceAF.flag_outside_work _ inst m)
      (ReferenceAF.controls_outside_work _ inst m)
      (ReferenceAF.flag_outside_controls _ inst m)
  refine ⟨ReferenceAF.layoutOK _ inst m, ?_⟩
  exact AF.fullBoardAF_wsOK _ hn ρ _
    (PhaseProductLowerer.gateWorkspaceOK_orderFindingApprox_of_static _ inst.a inst.N _ _ _ _ _ _ _ hlayout
      (ReferenceAF.shorWorkspaceLargeEnough _ inst m hneed))

theorem ready_treeShaved (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ρ : ℚ) :
    ReadyStmt (ofTreeShaved P t) ρ :=
  ready_of_zeroNeed _ rfl ρ

/-- The coherent J5 board through the tree lowerer: `xW + 8795 + step3Peak`. -/
theorem j5TreeCoherentPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible) :
    Reference2048PeakAFIs (ofTreeShaved P t) 1 (step3Peak P.negation 4398) := by
  intro inst hN h
  have key := referencePeakAF (ofTreeShaved P t) 1 (ofTreeShavedFacts P t).peak.walk
    (ofTreeShavedFacts P t).peak.cwalk hP inst Reference.m2048 h
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  have hx0 : 0 < Reference.referenceXWidth inst := by rcases hx with hx | hx <;> omega
  rw [key, hd, hw, hs, orderFindingPeakLAF_zeroWalk _ hx0]
  rfl

/-- **12,893** at the one-qubit negation. -/
theorem j5TreeCoherentPeak2048_oneQubit (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (hneg : P.negation = .oneQubit) : Reference2048PeakAFIs (ofTreeShaved P t) 1 3 := by
  have h := j5TreeCoherentPeak2048 P t hP
  rwa [hneg] at h

/-- The semiclassical J5 board through the tree lowerer: `8796 + step3Peak` (8,799 at the one-qubit negation). -/
theorem j5TreeSemiclassicalPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofTreeShaved P t)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = 2048) (hwk : work.width = 2347) (hsc : scratch.width = 4398) (hm : 0 < m) :
    ((ofTreeShaved P t).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofTreeShaved P t).policy.negation (orderFindingBaseSetSC c y work scratch flag) =
      8796 + step3Peak P.negation 4398 := by
  have key := semiclassicalPeakAF (ofTreeShaved P t) 1 (ofTreeShavedFacts P t).peak.walk
    (ofTreeShavedFacts P t).peak.cwalk hP a N c m y work scratch flag hw hs4 hws hlay
  rw [key, Readout.orderFindingBaseSetSC_card hw hs4 hlay, ite_eq_right (by omega), hy, hwk, hsc,
    modMulPeakWithLAF_zeroWalk]
  rfl

/-- The upstream semiclassical gate on the reference layout of `ofTreeShaved P t` (one recycled
control, `regSize x` rounds). -/
def j5TreeSemiclassicalGate (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : MGate :=
  let L := ofTreeShaved P t
  let RL := Reference.allocateReferenceLayout L inst m
  orderFindingSemiclassical inst.a inst.N (Reference.referenceControl L inst m) (regSize RL.x.active)
    RL.data RL.work RL.scratch RL.flag (Reference.referenceCircuitWorkspace L inst m)
    (Reference.referenceStep4Workspace L inst m)

/-- **The semiclassical J5 circuit** (what the tree document's `shave_readout_round` prints, `Tests/ShaveTreeShor.lean`). -/
def j5TreeSemiclassical (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let L := ofTreeShaved P t
  L.lowerM (mapUnitary (AF.fullBoardAF 1) (j5TreeSemiclassicalGate P t inst m))
    (mapUnitary_wsOK L _ (fun g hg => AF.fullBoardAF_wsOK L rfl 1 g hg) _
      (Reference.referenceSemiclassicalWorkspaceOK L inst m _))

/-- **Statement (P-AF12, the core step).** From the all-zero ket, the J5 gate (`fullBoardAF 1` of the
upstream order-finding gate on the AF layout) acts as the upstream gate. -/
def J5TreeAgreeStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
      (inst : ShorOrderFindingInstance) (m : ℕ),
      qs.eval ((ready_treeShaved P t 1 inst m).layout.gateAF 1) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
        qs.eval (ready_treeShaved P t 1 inst m).layout.gate (qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **Statement (P-AF12, the coherent certificate).** The coherent J5 circuit meets the reference
program's declared bound, for every level, complete continued-fraction search and instance. -/
def J5TreeCoherentCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (x (ofTreeShaved P t) inst m).active) (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (x (ofTreeShaved P t) inst m).active)
            (C := circuitOf (ready_treeShaved P t 1 inst m))
            (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **Statement (P-AF12, the semiclassical certificate).** The semiclassical J5 circuit meets the same
bound (the form of `referenceSemiclassicalProgramAt_success`). -/
def J5TreeSemiclassicalCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            (ord inst.a inst.N inst.coprime)
            (2 ^ regSize (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
            ((j5TreeSemiclassical P t inst m).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))

end ReferenceAF
end PhaseProductLowerer
end Shor
