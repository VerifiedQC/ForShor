/-
Handoff (lane ve, uncommitted): the separate Ekerå corollary. It is a second target, so that its base-51 obligations
(`fixture_order_lt`, VE-IdealCF/C1) cannot delay the CF headline. It uses the same run, receipts, projection and
`windowFamily` as `selected31_order_recovery` (V9HeadlineWin).
Premises:
- the named, unproved premise `EkeraThm3`, used only here;
- D5 `WordAccuracy`.

The bound `0.9927` is not claimed without `H_Thm3`. The event is order recovery by `post`, not factoring.
-/
import ForShor.Extensions.VE2.V9HeadlineWin
import ForShor.Extensions.VE2.V9HeadlineEkera

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

set_option maxRecDepth 100000 in
/-- **Ekerå corollary (separate; conditional on the named premise `EkeraThm3`).** It uses the same run, receipts and
projection. `0.9927` is not claimed without `H_Thm3`. -/
theorem selected31_ekera_order_recovery (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post)
    (H_syn : Words.WordAccuracy Model.qs) :
    fixture.a = 51 ∧ fixture.N = ifN ∧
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
      0.9927 ≤ R.succNative S b (proj 0 (Slots.pattern 157)) (ekeraWeight post) :=
  ⟨fixture_base, fixture_modulus, selected31_ekera_order_recovery_of windowFamily post H_Thm3 H_syn⟩

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_ekera_order_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_ekera_order_recovery
