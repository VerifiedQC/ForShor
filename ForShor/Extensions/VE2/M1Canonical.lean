import ForShor.Extensions.VE2.M1Pair
import ForShor.Extensions.VE2.IdealPrefix
import ForShor.Extensions.VE2.IFLookupPrefix

/-! Canonical M1 input for the same layout and setup family as the receipts.
The actual source starts at zero. Ideal readiness is a separate output. -/
namespace Shor.VE2.Native.M1
open W1.Lookup Words TreePeak

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

noncomputable def fromZero (R : RunLayout) (qs : QSemantics.{0}) [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] : MState qs :=
  let g := substitutePrep R.run.prep
  let start := R.dataX.toX.eval ((MLowGateX.unitary g).eval (MState.init (qs.ket RegEncoding.zero)))
  let body := (List.range R.sched.length).foldl (fun ψ i => step R i ψ) start
  (MLowGateX.unitary (LowGate.adj g)).eval body

theorem aligned_dataOne (R : RunLayout) : aligned R (R.dataOne qs) = fromZero R qs := by
  unfold aligned entry RunLayout.dataOne fromZero
  rw [flipB_flipB]

variable [GateSemanticsFacts qs] {b : qs.Basis}

theorem paired_zero_of_cuts (f : R.ForInstance S inst) (init : R.Prepared S qs b)
    (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) (shared : R.SharedScratch S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs (R.dataOne qs) i)
    (guards : ∀ i < R.sched.length,
      Ready R.u4B (R.oFlag i) (flagExit R i (incoming R (R.dataOne qs) i))) :
    let b' := R.dataOne qs
    R.Prepared S qs b' ∧ (∀ i < R.sched.length, R.RoundReady S qs b' i) ∧
    R.PulseWindows S qs ∧
    (∀ y : Record, Cat.push (shortProject R) (recordProb (fromZero R qs)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b')))) y) ∧
    R.externalPorts.card = 6204 ∧ R.ports.card = 6237 ∧
    R.externalSummary = some ⟨6204, 6237, 887083⟩ ∧
    (lowRun R).summary = summary runDag runRoot ∧
    (lowRun R).summary = some ⟨6237, 6237, 887083⟩ ∧
    some (lowRun R).tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
    R.dataX.tcost + (lowRun R).tcount = 7949344108 := by
  have init' := init.canonical f.linked
  obtain ⟨_, hw, law, charges⟩ := paired f init' phases shared cuts guards
  rw [aligned_dataOne] at law
  obtain ⟨hExternal, _, _, _, hPorts⟩ := RunLayout.external_ports f.linked.shape
  exact ⟨init', fun _ hi => f.linked.round_ready init' hi, hw, law, hExternal, hPorts,
    (RunLayout.initializer_cost f.linked.shape).2.2.1, charges⟩

/-- The two live cuts come from one actual low-first execution at data one. -/
theorem paired_zero (f : R.ForInstance S inst) (init : R.Prepared S qs b)
    (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) (shared : R.SharedScratch S) :
    let b' := R.dataOne qs
    R.Prepared S qs b' ∧ (∀ i < R.sched.length, R.RoundReady S qs b' i) ∧
    R.PulseWindows S qs ∧
    (∀ y : Record, Cat.push (shortProject R) (recordProb (fromZero R qs)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (qs.ket b')))) y) ∧
    R.externalPorts.card = 6204 ∧ R.ports.card = 6237 ∧
    R.externalSummary = some ⟨6204, 6237, 887083⟩ ∧
    (lowRun R).summary = summary runDag runRoot ∧
    (lowRun R).summary = some ⟨6237, 6237, 887083⟩ ∧
    some (lowRun R).tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
    R.dataX.tcost + (lowRun R).tcount = 7949344108 := by
  have liveCuts := IFLookup.at_erase f.linked phases (init.canonical f.linked)
  exact paired_zero_of_cuts f init phases shared (fun i hi => (liveCuts i hi).1)
    (fun i hi => (liveCuts i hi).2)

end Shor.VE2.Native.M1
