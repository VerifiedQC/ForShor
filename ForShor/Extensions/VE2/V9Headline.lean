/-
Handoff (lane ve, uncommitted): V9 headline with no window implication. The success quantity is
**CF order recovery**: the probability, under the actual native run, that W1's continued-fraction post-processing
`OF_post T` returns `ord fixture.a fixture.N`. It is not a factoring probability.

`selected31_order_recovery_of` takes one explicit universal binder `family`, outside the existential, with the type of
VE-WinFinal's `RunLayout.Linked.winHyp_selected` (specialised to `Model.qs` and the reference precision). It
instantiates `family` on the receipts' own `R`, `S` and `PhaseInputs`. Once VE-WinFinal's module checks,
`selected31_order_recovery` (V9HeadlineWin.lean) supplies `family := fun S R hl ph => hl.winHyp_selected ph`, and
`WordAccuracy Model.qs` is then the only premise.
-/
import ForShor.Extensions.VE2.V9Final
import ForShor.Extensions.VE2.V9Guards
import ForShor.Extensions.VE2.LayoutProviderJoin

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

/-- The window family VE-WinFinal constructs (`Linked.winHyp_selected`): from a linked layout and its D4 phase
inputs, every window has a `WinHyp` witness whose boundary invariants are the run's `Boundary`. -/
def WindowFamily : Prop :=
  ∀ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout), R.Linked S →
    (∀ i < R.sched.length, R.PhaseInputs S Model.qs i) →
    ∀ i < R.sched.length, ∃ H : WinHyp (qs := Model.qs) R i (S i) 0 (Slots.pattern i),
      H.I 0 = R.Boundary Model.qs S i ∧ H.I 13 = R.Boundary Model.qs S i

set_option maxRecDepth 100000 in
/-- **V9 headline, assembly form: CF order recovery on the selected31 run.** The run is VE-layout's
`selected31_base51` (base51/LayoutProviderJoin; the same `S`, `R`, `b` as `selected31_d4_ordered_receipts`). It
carries:
- `ForInstance` at `fixture` (a = 51, N = ifN) and `Prepared`;
- all 156 `SharedScratch` transitions;
- all 155 ordered receipt links with the per-window `Joint` receipts;
- per window, `ProviderMatch` against IF's provider descriptors. This includes `provider_table`: for **every legal
  address** v, the multiplier `providerK 51 ifN`, its unique inverse, and the exact A1 (low word) / A5 (high word)
  table entries with IF's packing `ifPack`;
- the final provider: descriptor (7337, 26, 0), `k 0 = 51`, `K 1 = 51`, A1 at address 1 = 50;
- IF's peak 887,083 and T count 7,949,344,108;
- `R.Inputs`.

On that run, the projected native TV is ≤ 0.0046373 and a complete CF search exists. For every complete CF search
`T`, the probability that the native run's CF post-processing returns `ord 51 ifN` is ≥ 0.0086.

The premises are the labelled H_syn (`WordAccuracy`) and the single binder `family` (VE-WinFinal's constructor). -/
theorem selected31_order_recovery_of (family : WindowFamily) (H_syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        ProviderMatch R (S i) i ∧ SelectedSyntax Model.qs f.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧
        R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      (descriptor 156 = (7337, 26, 0) ∧ (S 156).w.k 0 = 51 ∧ (S 156).w.K 1 = 51 ∧
        R.T 156 1 % 2 ^ 2048 = 50) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧ R.run.tcount = 7949344108 ∧
      R.Inputs S fixture Model.qs b ∧ (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      (∑' y, |Cat.push (proj 0 (Slots.pattern 157))
          (recordProb (R.nativePulses.eval (MState.init (Model.qs.ket b)))) y -
        recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (Model.qs.ket b))) y|) / 2 ≤
          0.0046373 ∧
      ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
        0.0086 ≤ R.succNative S b (proj 0 (Slots.pattern 157)) (cfWeight fixture T) := by
  obtain ⟨S, R, b, f, _, init, shared, len, ord, win, last, peak, _, _, troot, inputsOf⟩ := selected31_base51
  have h := inputsOf H_syn
  have hE := nativeEraseBlock_proof Model.qs
  have windows := family S R f.linked (fun i hi => (win i hi).2.2.1)
  have hw := PulseWindows.of_shared h.instanceFit.linked shared windows
  exact ⟨S, R, b, f, init, shared, len, ord, win, last, peak, troot, h, W1.RunNV.exists_cf,
    h.native_tv _ (h.pulse_fiber hE hw), fun T hT => h.native_success_rate _ (h.pulse_fiber hE hw) T hT⟩

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_order_recovery_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_order_recovery_of
