import ForShor.Extensions.VE2.LayoutJoint
import ForShor.Extensions.VE2.LoweredRunSelected
import ForShor.Extensions.VE2.NativeErase
import ForShor.Extensions.VE2.V9Native

/-! The ordered D4 receipt witness supplies the shared scratch proof and the
input constructor for the very same layout. Only Q1's per-window witnesses
and word accuracy are left as conditions on the two record-law conclusions. -/

namespace Shor.VE2.Native.LayoutNV

open Shor.Reference W1.RunENV RunLayout

theorem selected31_ordered_projection :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis),
      R.ForInstance S fixture ∧ R.Prepared S Model.qs b ∧ R.SharedScratch S ∧
      R.sched.length = 157 ∧ R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      R.run.tcount = 7949344108 ∧
      (Words.WordAccuracy Model.qs →
        (∀ i < R.sched.length, ∃ H : WinHyp (qs := Model.qs) R i (S i) 0 (Native.Slots.pattern i),
          H.I 0 = R.Boundary Model.qs S i ∧ H.I 13 = R.Boundary Model.qs S i) →
        let p := proj 0 (Native.Slots.pattern 157)
        let ψ := MState.init (Model.qs.ket b)
        Cat.push p (recordProb (R.exactEntry.eval ψ)) = recordProb ((R.compactExactPulses S).eval ψ) ∧
        (∑' y, |Cat.push p (recordProb (R.nativePulses.eval ψ)) y -
          recordProb ((Run.idealRunX S R.sched.length R.cat).eval ψ) y|) / 2 ≤ 0.0046373) := by
  obtain ⟨S, R, b, f, init, shared, len, _, _, peak, _, _, cost, mkInputs⟩ :=
    selected31_d4_ordered_receipts
  refine ⟨S, R, b, f, init, shared, len, peak, cost, ?_⟩
  intro syn q1windows
  have h := mkInputs syn
  have hw := PulseWindows.of_shared f.linked shared q1windows
  have hE := nativeEraseBlock_proof Model.qs
  exact ⟨h.exact_projection hE hw, h.native_tv (proj 0 (Native.Slots.pattern 157)) (h.pulse_fiber hE hw)⟩

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_ordered_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_ordered_projection
