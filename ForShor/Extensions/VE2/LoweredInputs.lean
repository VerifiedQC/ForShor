import ForShor.Extensions.VE2.LoweredJoin
import ForShor.Extensions.VE2.LoweredSites
import ForShor.Extensions.VE2.LoweredWordCharges
import ForShor.Extensions.VE2.WordLifetime

/-! One set of parameters for the measured and native runs. D5/H_syn is the
semantic `WordAccuracy` input. The intrinsic ledger charges both boundary lists;
the aligned lifetime lemma needs only preparation, since cleanup preserves the
record law. `Run.actualBody` still uses the exact reference readout. -/
namespace Shor.VE2.Native.RunLayout
open Words

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (inst : ShorOrderFindingInstance)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] (b : qs.Basis)

structure Inputs : Prop where
  instanceFit : R.ForInstance S inst
  initial : R.Prepared S qs b
  phases : ∀ i < R.sched.length, R.PhaseInputs S qs i
  synthesis : WordAccuracy qs

/-- Inputs for comparing laws, indexed by the actual layout. No order-finding
promise or computed distance is needed to compare these two executions. -/
structure ComparisonInputs : Prop where
  route : R.PulseLink S
  initial : R.Prepared S qs b
  phases : ∀ i < R.sched.length, R.PhaseInputs S qs i
  synthesis : WordAccuracy qs

variable {R S inst qs b}

theorem Inputs.comparison (h : R.Inputs S inst qs b) : R.ComparisonInputs S qs b :=
  ⟨h.instanceFit.linked.pulseLink, h.initial, h.phases, h.synthesis⟩

theorem Inputs.budget (h : R.Inputs S inst qs b) :
    157 * W1.RunSharp.winVal_e + phaseCharge R.run + Budget.eqftReal + Budget.eomReal +
      (assignedReadout R.run : ℝ) + (assignedPair R.run : ℝ) ≤ 0.0046373 := by
  have hs := h.instanceFit.linked.shape
  rw [phase_assignment R hs.sched, R.assignedReadout_eq hs.sched, R.assignedPair_eq hs.cat,
    Rat.cast_mul, Rat.cast_ofNat]
  exact total_intrinsic

/-- The data-one input of every comparison setup is the very ket fed to the
actual program. The first slot in `runX` is this one shared preparation. -/
theorem Inputs.initial_state (h : R.Inputs S inst qs b) :
    (∀ i < R.sched.length, RegEncoding.toNat (S i).w.env.data.active b = 1 ∧ (S i).Valid qs b) ∧
    RegEncoding.toNat R.hp b = 0 ∧ RegEncoding.toNat R.cat b = 0 ∧
    (Run.runX S R.sched.length (substitutePrep R.run.prep)).eval (MState.init (qs.ket b)) =
      Catalyst.lifetime (substitutePrep R.run.prep) (Run.actualBody S R.sched.length) (qs.ket b) := by
  refine ⟨fun i hi => ⟨?_, h.initial.valid i hi⟩, h.initial.hp, h.initial.cat, Run.eval_runX ..⟩
  rw [← (h.instanceFit.linked.window i hi).data, h.initial.data]

theorem Inputs.prep_aligned (h : R.Inputs S inst qs b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) -
      z • Grad.gradState R.cat b‖ ≤ prepError :=
  native_aligned h.synthesis R h.instanceFit.linked.shape.cat b h.initial.cat

/-- Consume the aligned record-law theorem on the very same measured bodies.
The conservative pair charge covers its one-preparation bound; no assumption
that the pair lies below the old inward-rounded figure is used. -/
theorem Inputs.lifetime (h : R.Inputs S inst qs b) {ε : ℕ → ℝ}
    (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    Compose.lawDist qs
      ((Run.runX S R.sched.length (substitutePrep R.run.prep)).eval (MState.init (qs.ket b)))
      ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedPair R.run : ℝ) := by
  have hc := h.instanceFit.linked.shape.cat
  have hl := native_lifetime_selected31 h.synthesis R hc b h.initial.cat body
  rw [Run.eval_runX, Run.eval_idealRunX, R.assignedPair_eq hc]
  rw [Run.idealBody, Run.length_body] at hl
  refine hl.trans (add_le_add le_rfl ?_)
  have hp := (Rat.cast_lt (K := ℝ)).mpr intrinsic_pair_bounds.1
  exact le_trans (by norm_num) hp.le

#print axioms Inputs.budget
#print axioms Inputs.initial_state
#print axioms Inputs.prep_aligned
#print axioms Inputs.lifetime
end Shor.VE2.Native.RunLayout
