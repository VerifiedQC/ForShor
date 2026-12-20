/-
Handoff (lane ve, uncommitted): V9 final. The native success is the program-defined `R.succNative` (VE-readout):
the 4096-bit logical law of the actual native output under the slot projection, weighted by W1's CF hit weight.
- The ideal CF bound comes from VE-IdealCF `ForInstance.ideal_cf` (W1 `cfAnyLength_holds` on `orderFindingIdeal`).
- The record-law TV comes from VE-readout `native_success_weighted`.
- The modulus size comes from `Shape.N`, `ForInstance.modulus` and `ifN_bits`.
- `κ/log 2048 − 0.0046373 ≥ 0.0086` is proved here.
Generic premises: `R.Inputs`, `fiber`, `T` with `ContinuedFractionSearchComplete T`.
Concrete premises (selected31): H_syn (`WordAccuracy`) and the per-window `WinHyp` family (VE-WinFinal).
-/
import ForShor.Extensions.VE2.NativeSuccess
import ForShor.Extensions.VE2.IdealCF
import ForShor.Extensions.W1.Proofs.RunNV
import ForShor.Extensions.VE2.LoweredRunReceipts

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- W1's continued-fraction hit weight on the 4096-bit output (the consumer weight of VE-IdealCF). -/
noncomputable abbrev cfWeight (inst : ShorOrderFindingInstance) (T : ℕ → ℕ) : ℕ → ℝ :=
  hitWeight (fun o => OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (2 ^ 4096))
    (ord inst.a inst.N inst.coprime)

set_option exponentiation.threshold 2049 in
/-- The instance modulus has 2048 bits; this follows from the run's inputs. -/
theorem Inputs.log2_N (h : R.Inputs S inst qs b) : Nat.log2 inst.N = 2047 := by
  rw [← h.instanceFit.modulus, h.instanceFit.linked.shape.N, Nat.log2_eq_log_two,
    Nat.log_eq_iff (Or.inl (by decide))]
  exact ⟨ifN_bits.1, ifN_bits.2⟩

/-- Before debiting the error of any particular schedule. -/
theorem cf_ideal_floor {N : ℕ} (hN : Nat.log2 N = 2047) :
    κ / Real.log ((Nat.log2 N : ℝ) + 1) ≥ 0.01328 := by
  have hpi1 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log ((Nat.log2 N : ℝ) + 1) = 11 * Real.log 2 := by
    rw [hN, show (((2047 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ 11 by norm_num, Real.log_pow]
    norm_num
  rw [hL]
  have hLpos : 0 < 11 * Real.log 2 := by positivity
  have hLb : 11 * Real.log 2 < 7.6247 := by linarith
  have hp2 : Real.pi ^ 2 < 9.8697 := by nlinarith [Real.pi_pos]
  have hk : κ / (11 * Real.log 2) ≥ 0.01328 := by
    unfold κ
    rw [div_div, ge_iff_le, le_div_iff₀ (by positivity)]
    have hprod : Real.pi ^ 2 * (11 * Real.log 2) < 9.8697 * 7.6247 :=
      mul_lt_mul'' hp2 hLb (by positivity) hLpos.le
    nlinarith
  exact hk

/-- Historical 157-window specialization. -/
theorem cf_threshold {N : ℕ} (hN : Nat.log2 N = 2047) :
    κ / Real.log ((Nat.log2 N : ℝ) + 1) - 0.0046373 ≥ 0.0086 := by
  linarith only [cf_ideal_floor hN]

/-- **V9 (generic).** For any run with `R.Inputs`, any exact slot projection `p` (`fiber`) and any complete CF
search `T`, the actual native CF success is at least `κ / log 2048 − 0.0046373 ≥ 0.0086`. -/
theorem Inputs.native_success_rate (h : R.Inputs S inst qs b) (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    0.0086 ≤ R.succNative S b p (cfWeight inst T) := by
  have hs := h.native_success_weighted p fiber _ (fun o _ => hitWeight_mem _ _ o)
    (h.instanceFit.ideal_cf h.initial T hT)
  have ht := cf_threshold h.log2_N
  linarith

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.native_success_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.native_success_rate

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.log2_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.log2_N

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

set_option maxRecDepth 100000 in
/-- **Concrete V9 (selected31, ordered D4 receipts, shared scratch).** Take the run of VE-layout's
`selected31_d4_ordered_receipts`, with the same `R`, `S`, `b` throughout. It gives:
- `ForInstance` (N = `ifN`, a = `fixture.a`, per-window powers and constants) and `Prepared`;
- all 155 ordered receipt links (`ord`) with the per-window `Joint` receipts;
- all 156 `SharedScratch` transitions;
- IF's peak 887,083 and T count 7,949,344,108;
- `R.Inputs`, under H_syn (`WordAccuracy`, labelled D5).

The native erase block is discharged (`nativeEraseBlock_proof`) and a complete CF search exists (`exists_cf`).
Given the per-window `WinHyp` family (VE-WinFinal), the projected native TV is ≤ 0.0046373, and the actual native CF
success is ≥ 0.0086 for every complete CF search `T`. `SharedScratch` comes from the receipts, not from generic
`ForInstance`/`Prepared` (counterexample `scratch_next_false`). -/
theorem selected31_success_ordered (H_syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        SelectedSyntax Model.qs f.linked i hi ∧ R.PhaseInputs S Model.qs i ∧
        R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧ R.run.tcount = 7949344108 ∧
      R.Inputs S fixture Model.qs b ∧ (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      ((∀ i < R.sched.length, ∃ H : WinHyp (qs := Model.qs) R i (S i) 0 (Slots.pattern i),
          H.I 0 = R.Boundary Model.qs S i ∧ H.I 13 = R.Boundary Model.qs S i) →
        (∑' y, |Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.nativePulses.eval (MState.init (Model.qs.ket b)))) y -
          recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (Model.qs.ket b))) y|) / 2 ≤ 0.0046373) ∧
      ((∀ i < R.sched.length, ∃ H : WinHyp (qs := Model.qs) R i (S i) 0 (Slots.pattern i),
          H.I 0 = R.Boundary Model.qs S i ∧ H.I 13 = R.Boundary Model.qs S i) →
        ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
          0.0086 ≤ R.succNative S b (proj 0 (Slots.pattern 157)) (cfWeight fixture T)) := by
  obtain ⟨S, R, b, f, init, shared, len, ord, win, peak, _, _, troot, inputsOf⟩ := selected31_d4_ordered_receipts
  have h := inputsOf H_syn
  have hE := nativeEraseBlock_proof Model.qs
  refine ⟨S, R, b, f, init, shared, len, ord, win, peak, troot, h, W1.RunNV.exists_cf, fun windows => ?_, ?_⟩
  · exact h.native_tv _ (h.pulse_fiber hE (PulseWindows.of_shared h.instanceFit.linked shared windows))
  intro windows T hT
  exact h.native_success_rate _ (h.pulse_fiber hE (PulseWindows.of_shared h.instanceFit.linked shared windows)) T hT

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_success_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_success_ordered
