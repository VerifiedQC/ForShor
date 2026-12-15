import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReferenceBoard
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference
import ForShor.ShorVerification.Submission.CorrectSemiclassical

/-!
# The J5 full-board circuits and their certificate statements (package P-AF12)

The ancilla-free full board prints the **J5** circuits (`AFSym.fullDoc`, entries `shave_shor` and
`shave_readout_round`): ForShor's reference order finding with the scratch comparator, every
`PhaseProdUsing`/`CPhaseProdUsing` site replaced by its unsigned square+strip site
(`AF.fullBoardAF 1`), lowered through `ofPolicyShaved P`.

* **coherent:** `ReferenceAF.circuitOf (ready_shaved P 1 inst m)`, on the AF reference layout
  (12,893 qubits at 2048, `j5CoherentPeak2048`);
* **semiclassical:** `j5Semiclassical P inst m`, `(ofPolicyShaved P).lowerM (mapUnitary (fullBoardAF 1)
  (orderFindingSemiclassical …))` on the reference layout (8,799, `j5SemiclassicalPeak2048`).

**No theorem certifies either circuit yet.** `correct_shave` (`shave_submission_correct`) covers the
upstream reference program lowered ancilla-free (the macro sites and the upstream layout), and
`shave_submission_correct_balanced` the balanced drop-in. P-AF7 certifies the J5 sites one by one
(`StripUsingStmt`, `PhaseProdUsingAFAgreesStmt`, `LowerQFTAFCorrectStmt`). The whole-circuit step is
new: the macro `PhaseProdUsing` reads its sign-extension bits (`phaseProdUsing_not_commX_xSign`), so
the AF site agrees with it only where those bits are clean (`PhaseProdUsingAFAgreesStmt`), and
carrying that through Steps 1–5 and the comparator is an invariant proof of its own.

The statements (P-AF12):
* `J5AgreeStmt P`: from the all-zero ket the J5 gate and the upstream gate on the AF layout agree;
* `J5CoherentCorrectStmt P`, `J5SemiclassicalCorrectStmt P`: the J5 circuits meet the reference
  program's declared bound `referenceSuccessProbabilityAt m N` (the form of
  `referenceProgramAt_success` / `referenceSemiclassicalProgramAt_success`).
-/

namespace Shor

open Reference

namespace PhaseProductLowerer
namespace ReferenceAF

/-- `mapUnitary` keeps the lowering workspace when the pass does. -/
theorem mapUnitary_wsOK (L : PhaseProductLowerer) (f : Gate → Gate)
    (hf : ∀ g, L.GateWorkspaceOK g → L.GateWorkspaceOK (f g)) (G : MGate)
    (h : MWorkspaceOK L G) : MWorkspaceOK L (mapUnitary f G) := by
  induction G with
  | unitary g => exact hf g h
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | _ => exact h

/-- The upstream semiclassical gate on the reference layout of `ofPolicyShaved P` (one recycled
control, `regSize x` rounds). -/
def j5SemiclassicalGate (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : MGate :=
  let L := ofPolicyShaved P
  let RL := Reference.allocateReferenceLayout L inst m
  orderFindingSemiclassical inst.a inst.N (Reference.referenceControl L inst m) (regSize RL.x.active)
    RL.data RL.work RL.scratch RL.flag (Reference.referenceCircuitWorkspace L inst m)
    (Reference.referenceStep4Workspace L inst m)

/-- **The semiclassical J5 circuit** (what `shave_readout_round` prints, `Tests/ShaveShor.lean`). -/
def j5Semiclassical (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let L := ofPolicyShaved P
  L.lowerM (mapUnitary (AF.fullBoardAF 1) (j5SemiclassicalGate P inst m))
    (mapUnitary_wsOK L _ (fun g hg => AF.fullBoardAF_wsOK L rfl 1 g hg) _
      (Reference.referenceSemiclassicalWorkspaceOK L inst m _))

/-- **Statement (P-AF12, the core step).** From the all-zero ket, the J5 gate (`fullBoardAF 1` of the
upstream order-finding gate on the AF layout) acts as the upstream gate. -/
def J5AgreeStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
      (inst : ShorOrderFindingInstance) (m : ℕ),
      qs.eval ((ready_shaved P 1 inst m).layout.gateAF 1) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
        qs.eval (ready_shaved P 1 inst m).layout.gate (qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **Statement (P-AF12, the coherent certificate).** The coherent J5 circuit meets the reference
program's declared bound, for every level, complete continued-fraction search and instance. -/
def J5CoherentCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (x (ofPolicyShaved P) inst m).active) (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (x (ofPolicyShaved P) inst m).active)
            (C := circuitOf (ready_shaved P 1 inst m))
            (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

/-- **Statement (P-AF12, the semiclassical certificate).** The semiclassical J5 circuit meets the same
bound (the form of `referenceSemiclassicalProgramAt_success`). -/
def J5SemiclassicalCorrectStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
      [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (regSize (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            (ord inst.a inst.N inst.coprime)
            (2 ^ regSize (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
            ((j5Semiclassical P inst m).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))

end ReferenceAF
end PhaseProductLowerer
end Shor
