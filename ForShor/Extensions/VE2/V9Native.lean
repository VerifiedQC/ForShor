/-
Handoff (lane ve, uncommitted): native V8 and V9 on the projected interface.
- `Inputs.native_tv`: VE-cat's `projected_lifetime` (Q1's exact projection `fiber` premise; the native catalyst
  preparation charged once) with the body bound (window steps from `winStepCertified`) and VE-V8sum's
  `sum_roundCharge_total` gives a projected native record-law TV ≤ 0.0046373.
- `Inputs.native_success`: from the exact ideal law (VE-readout `idealRunX_scLaw_e`) and a distribution-level
  success transfer `hdist` (premise, signature below, for VE-readout), the native logical success is at least the
  W1 ideal success minus 0.0046373. W1's degraded approximate bound is not used.
Intended path: ForShor/Extensions/VE2/V9Native.lean. Check: closure against wb-frozen-VE2o.
-/
import ForShor.Extensions.VE2.V8Sum
import ForShor.Extensions.VE2.NativeCompact
import ForShor.Extensions.VE2.IdealReadoutLaw
import ForShor.Extensions.VE2.ReadoutProjection
import ForShor.Extensions.VE2.WindowCertified

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- Every window step is certified (VE-window-final): each linked setup carries a signed-U4 instance. -/
theorem Inputs.steps (h : R.Inputs S inst qs b) : ∀ i < R.sched.length, (S i).WinStepClaim qs := by
  intro i hi
  obtain ⟨u⟩ := (h.instanceFit.linked.window i hi).signed
  exact (S i).winStepCertified qs u

/-- **Native V8.** The projected native output is within 0.0046373 (half ℓ¹) of the ideal compact run. -/
theorem Inputs.native_tv (h : R.Inputs S inst qs b) (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y) :
    (∑' y, |Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤ 0.0046373 := by
  have bound := h.projected_lifetime p fiber (h.body h.steps)
  simp only [sum_roundEps] at bound
  exact bound.trans h.sum_roundCharge_total

/-- **Native V9.** The success transfer `hdist` is the distribution analogue of VE-readout's
`logical_success_le`: for the projected native distribution `d` and the ideal compact output `v`, the logical
weighted successes differ by at most half their ℓ¹ distance. -/
theorem Inputs.native_success (h : R.Inputs S inst qs b) (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y)
    (w : ℕ → ℝ) (succNative : ℝ)
    (hdist : |succNative - weightedSuccess (2 ^ 4096) w
        (Run.logicalLaw S 157 ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))))| ≤
      (∑' y, |Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
        recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2)
    {target : ℝ}
    (hIdeal : target ≤ weightedSuccess (2 ^ 4096) w (W1.scLaw qs (Run.addr S) (Run.idealG S) 157 b)) :
    target - 0.0046373 ≤ succNative := by
  have hM : R.sched.length = 157 := by simp [h.instanceFit.linked.shape.sched, sched31]
  obtain ⟨-, -, hlaw⟩ := Run.idealRunX_scLaw_e h.instanceFit.linked h.initial
  have htv := h.native_tv p fiber
  rw [hM] at htv hdist
  rw [hlaw] at hdist
  have hab := abs_le.mp hdist
  linarith [hab.1]

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.native_tv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.native_tv

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.native_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.native_success
