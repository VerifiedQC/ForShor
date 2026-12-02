import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference
import ForShor.ShorVerification.Implementation.Lowerer.Balanced

/-!
# Readout: the balanced semiclassical program over an abstract phase-product lowerer

`Readout/BalancedShor.lean` with `L : PhaseProductLowerer` in place of the policy: `lowerMBalanced L R`
lowers every unitary part of a measurement-language program through `L` after the balanced split
(`PhaseProductLowerer.Balanced.balance L R`), copying `measureReset` and `ffPhase`.

* `lowerMBalanced_eval`: on a branching state where the plain lowering's run is clean
  (`MWorkspaceCleanState`, the hypothesis of `lowerM_eval`), the balanced lowering evaluates as the
  program. Per unitary part this is `Balanced.lowerGate_balance_correctness`; over `seq` the plain
  lowered state after the first part is the high-level one (`lowerM_eval`), so the second part's
  cleanness transfers, exactly as upstream.
* `referenceSemiclassicalLowBalanced_success`: the balanced semiclassical reference circuit through
  `L` meets the coherent reference's declared bound, as the plain one does
  (`referenceSemiclassicalLow_success`).
-/

namespace Shor

namespace PhaseProductLowerer

open _root_.Shor.Balanced (Rule)

/-- `lowerM` after the balanced split of every unitary part through `L`. -/
def lowerMBalanced (L : PhaseProductLowerer) (R : Rule) : (g : MGate) → MWorkspaceOK L g → MLowGate
  | .unitary g, h => .unitary (L.lowerGate (Balanced.balance L R g) (Balanced.balance_ok L R g h))
  | .seq a b, h => .seq (lowerMBalanced L R a h.1) (lowerMBalanced L R b h.2)
  | .measureReset q, _ => .measureReset q
  | .ffPhase q j, _ => .ffPhase q j

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

/-- **The balanced lowering of the measurement language through `L` is correct** on every branching
state where the plain lowering's run is clean. -/
theorem lowerMBalanced_eval {L : PhaseProductLowerer} (hP : L.policy.Admissible) (R : Rule) :
    ∀ (G : MGate) (hws : MWorkspaceOK L G) (ψ : MState qs),
      MWorkspaceCleanState qs L G hws ψ → (lowerMBalanced L R G hws).eval ψ = G.eval ψ := by
  intro G
  induction G with
  | unitary u =>
      intro h ψ hc
      funext r
      exact Balanced.lowerGate_balance_correctness qs L hP R u h (ψ r) (hc r)
  | seq a b iha ihb =>
      intro h ψ hc
      have hb : MWorkspaceCleanState qs L b h.2 (a.eval ψ) := by
        have := hc.2
        rwa [lowerM_eval hP a h.1 ψ hc.1] at this
      show (lowerMBalanced L R b h.2).eval ((lowerMBalanced L R a h.1).eval ψ) = b.eval (a.eval ψ)
      rw [iha h.1 ψ hc.1, ihb h.2 _ hb]
  | measureReset q =>
      intro _ ψ _
      funext r
      show (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast))
        = (if h : r = [] then 0 else measureResetBranch q (r.getLast h) (ψ r.dropLast))
      split
      · rfl
      · exact measureResetBranchL_eq hP _ _ _
  | ffPhase q j => intro _ _ _; rfl

end Semantics

namespace Reference

open _root_.Shor.Reference

-- `RL` abbreviates the reference layout of `L` at level `m`.
set_option hygiene false in
local notation "RL" => allocateReferenceLayout L inst m

/-- The semiclassical reference circuit at level `m` through `L`, every phase product balanced by
the rule `R`: `lowerMBalanced L R` of the circuit `referenceSemiclassicalLow` lowers. -/
def referenceSemiclassicalLowBalanced (L : PhaseProductLowerer) (R : Rule) (m : ℕ)
    (inst : ShorOrderFindingInstance) : MLowGate :=
  lowerMBalanced L R (orderFindingSemiclassical inst.a inst.N (referenceControl L inst m)
      (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
      (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m))
    (referenceSemiclassicalWorkspaceOK L inst m _)

section Success

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The balanced semiclassical reference circuit through `L` meets the coherent reference's
declared bound**, run from the all-zero ket with `log₂(2N²)` rounds. -/
theorem referenceSemiclassicalLowBalanced_success (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (R : Rule) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (regSize (RL).x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize (RL).x.active)
          ((referenceSemiclassicalLowBalanced L R m inst).eval
            (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
  intro T hT inst
  let hsetup := (referenceApproxSetup (qs := qs) L inst m).toSemiclassicalShorSetup
    (referenceX_pos L inst m)
  have heval := lowerMBalanced_eval (qs := qs) hP R _ (referenceSemiclassicalWorkspaceOK L inst m _) _
    (semiclassical_clean (qs := qs) hP inst.a inst.N (referenceControl L inst m)
      (regSize (RL).x.active) (RL).data (RL).work (RL).scratch (RL).flag
      (referenceCircuitWorkspace L inst m) (referenceStep4Workspace L inst m)
      (referenceSemiclassicalWorkspaceOK L inst m _) (referenceSemiclassicalLayout L inst m) _
      (Readout.SemiclassicalWorkspaceCleanInput.of_shor
        (allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m))
      hsetup.clean_input.2.2.2.2.2.1)
  unfold referenceSemiclassicalLowBalanced
  rw [heval, referenceSuccessProbabilityAt]
  exact max_le (probability_of_success_M_nonneg _ _ _ _ _ _)
    ((min_le_right _ _).trans (referenceSemiclassical_raw_success L m T hT inst))

end Success

end Reference

end PhaseProductLowerer

end Shor
