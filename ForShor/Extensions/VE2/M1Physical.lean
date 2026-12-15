import ForShor.Extensions.VE2.M1Valid
import ForShor.Extensions.VE2.M1PhysicalSlots
import ForShor.Extensions.VE2.M1EntranceUse
import ForShor.Extensions.VE2.M1Logical
import ForShor.Extensions.VE2.M1Tape

/-! Conditional transfer for the canonical input. `physicalRun` executes a
short tape; the dynamic invocation machine `aligned` stores virtual keys. -/
namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

noncomputable def physicalRun (R : RunLayout) (qs : QSemantics.{0})
    [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs] : MState qs :=
  shortState R (aligned R (R.dataOne qs))

theorem physicalRun_eq (R : RunLayout) :
    physicalRun R qs = fun y => execute R y qs := funext fun y => (execute_eq R y).symm

variable [GateSemanticsFacts qs]

/-- Group the physical distribution only after proving its unit mass. -/
theorem physical_law (h : R.Inputs S inst qs (R.dataOne qs))
    (cuts : ∀ i < R.sched.length, AtErase R S qs (R.dataOne qs) i) :
    HasSum (recordProb (physicalRun R qs)) 1 ∧ ∀ y,
      Cat.push (shortDecoder R) (recordProb (physicalRun R qs)) y =
      Cat.push (proj 0 (Slots.pattern 157))
        (recordProb (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))) y := by
  have hl := h.instanceFit.linked
  have guards : ∀ i < R.sched.length,
      Ready R.u4B (R.oFlag i) (flagExit R i (incoming R (R.dataOne qs) i)) :=
    fun i hi => (live_from_prepared hl h.phases h.initial i hi).1
  have hu := aligned_supported hl h.phases h.initial cuts guards
  have he := aligned_state hl cuts guards
  have hm : HasSum (recordProb (aligned R (R.dataOne qs))) 1 := by rw [he]; exact h.native_mass.1
  obtain ⟨mass, grouped⟩ := physical_transfer hl hu hm
  refine ⟨mass, fun y => ?_⟩
  exact (grouped y).trans (congrArg (fun u => Cat.push (proj 0 (Slots.pattern 157)) (recordProb u) y) he)

/-- The readout API uses compact projection first, then logical extraction. -/
theorem physical_logical (h : R.Inputs S inst qs (R.dataOne qs))
    (cuts : ∀ i < R.sched.length, AtErase R S qs (R.dataOne qs) i) :
    lawSel (Run.logicalOutcome S 157 ∘ shortDecoder R) (physicalRun R qs) =
      lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157))
        (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs)))) := by
  obtain ⟨mass, grouped⟩ := physical_law h cuts
  exact (native_logical_eq h mass.summable grouped).1

end Shor.VE2.Native.M1
