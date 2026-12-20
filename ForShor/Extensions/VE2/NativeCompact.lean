import ForShor.Extensions.VE2.NativeCatalystInputs
import ForShor.Extensions.VE2.NativeProjection
import ForShor.Extensions.VE2.CompactExact

/-! Q1 handoff: the only simulation argument is `Sim.projected_prob` on the
two pulse bodies started at the same exact gradient. The compact estimate is
VE-words' `compact_exact_lifetime`, used once without preparation cost. -/
namespace Shor.VE2.Native.RunLayout

open Compose Words Grad

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

theorem ComparisonInputs.projected_lifetime (h : R.ComparisonInputs S qs b) (p : Record → Record)
    (projection : Cat.push p (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) =
      recordProb ((R.compactExactPulses S).eval (MState.init (qs.ket b))))
    {ε : ℕ → ℝ} (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    (∑' y, |Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) +
        (assignedPair R.run : ℝ) := by
  have hi : HasSum (recordProb ((Run.idealRunX S R.sched.length R.cat).eval
      (MState.init (qs.ket b)))) 1 := by
    rw [Run.idealRunX, h.initial.frame_records, ← Catalyst.prep_init R.cat b h.initial.cat]
    apply sf_hasSum_runSteps qs _ body.ideal_isom
    apply hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat)
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  obtain ⟨hu, hv⟩ := h.native_mass
  exact (Cat.push_triangle p hu hv h.compact_exact_mass projection hi).trans
    (add_le_add (h.compact_exact_lifetime body) h.native_transfer_pair)

theorem Inputs.projected_lifetime (h : R.Inputs S inst qs b) (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (gradState R.cat b))) y)
    {ε : ℕ → ℝ} (body : Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length)
      (Run.actualBody S R.sched.length) ε) :
    (∑' y, |Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, ε i) + (assignedReadout R.run : ℝ) +
        (assignedPair R.run : ℝ) := by
  refine h.comparison.projected_lifetime p ?_ body
  rw [exactEntry_eval R b h.initial.cat, h.compact_exact_records]
  exact funext fiber

end Shor.VE2.Native.RunLayout
