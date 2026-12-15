/-
Handoff (lane ve, uncommitted): the separate Ekerå corollary, on the same actual program as the CF headline.
The success quantity is order recovery under the post-processor `post` (Ekerå 2024): the probability that the native
run's output, post-processed by `post 2047 2049 100 100`, returns `ord fixture.a fixture.N`. It is not a factoring probability.

Premises:
- `H_Thm3 : EkeraThm3 (ord fixture.a fixture.N) post`, a named, unproved premise used **only here**;
- `family`, the VE-WinFinal binder shared with the CF headline (resolved in V9HeadlineWin.lean);
- H_syn (`WordAccuracy`).

The bound `0.9927` holds only under `H_Thm3`.
-/
import ForShor.Extensions.VE2.V9Headline
import ForShor.Extensions.VE2.V9Ekera

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

set_option maxRecDepth 100000 in
/-- **Ekerå corollary, assembly form (conditional on `EkeraThm3`).** It uses the same run, receipts and exact slot
projection `proj 0 (pattern 157)` as `selected31_order_recovery_of`, with the window family `family` resolved the
same way. Under Ekerå's Theorem 3 for the post-processor `post`, the native order-recovery probability is ≥ 0.9927. -/
theorem selected31_ekera_order_recovery_of (family : WindowFamily) (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post)
    (H_syn : Words.WordAccuracy Model.qs) :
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
      R.Inputs S fixture Model.qs b ∧
      0.9927 ≤ R.succNative S b (proj 0 (Slots.pattern 157)) (ekeraWeight post) := by
  obtain ⟨S, R, b, f, _, init, shared, len, ord, win, last, peak, _, _, troot, inputsOf⟩ := selected31_base51
  have h := inputsOf H_syn
  have hE := nativeEraseBlock_proof Model.qs
  have phases := fun i hi => (win i hi).2.2.1
  have hw := PulseWindows.of_shared h.instanceFit.linked shared (family S R f.linked phases)
  exact ⟨S, R, b, f, init, shared, len, ord, win, last, peak, troot, h,
    (ekera_rate fixture_order_lt).trans (f.native_ekera post init phases H_syn H_Thm3 _ (h.pulse_fiber hE hw))⟩

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_ekera_order_recovery_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_ekera_order_recovery_of
