import ForShor.Extensions.VE2.IdealCF
import ForShor.Extensions.VE2.NativeSuccess
import ForShor.Extensions.VE2.LayoutReceipts
import ForShor.Extensions.VE2.EkeraOrder
import ForShor.Extensions.VE2.EkeraRate

/-! V9, separately labelled conditional corollary: single-run order recovery
under W1.F0.EkeraThm3 (Ekerå 2024, Theorem 3). The SPEC §5 split is 2047+2049,
B=c=100. The postprocessor and the IQFT sign convention are covered by the
named hypothesis. No factoring theorem or CF success bound is used here. -/
namespace Shor.VE2.Native
open W1 W1.F0 Compose Words LayoutNV

namespace RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → VE2.Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

set_option exponentiation.threshold 4096 in
/-- Transport the exact 4096-bit law to W1's paper distribution, on its entire finite support. -/
theorem ForInstance.ideal_paper (f : R.ForInstance S inst) (init : R.Prepared S qs b)
    (o : ℕ) (ho : o < 2 ^ 4096) :
    scLaw qs (Run.addr S) (Run.idealG S) 157 b o =
      shorPaperOutcomeProb (2 ^ 4096) (ord inst.a inst.N inst.coprime) o := by
  have h := f.linked.shape
  have setting : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N
      (regSize R.exponent.active) (regSize R.data) := by
    refine ⟨inst.range.1, inst.range.2, ⟨Nat.coprime_iff_gcd_eq_one.mpr inst.coprime, rfl⟩, ?_, ?_, ?_⟩
    · rw [h.exponent_size, ← f.modulus, h.N, show 4096 = 2048 * 2 by decide, pow_mul]
      exact Nat.pow_lt_pow_left ifN_bits.2 (by decide)
    · rw [regSize, h.data, ← f.modulus, h.N]
      exact ifN_bits.2
    · rw [regSize, h.data, ← f.modulus, h.N, pow_succ' 2 2047]
      exact Nat.mul_le_mul_left 2 ifN_bits.1
  have size : ASize R.exponent.active = 2 ^ 4096 := congrArg (2 ^ ·) h.exponent_size
  rw [f.ideal_law init, ← size]
  exact idealLawAnyLength_holds qs inst R.exponent (ExtReg.ofReg R.data) _ setting
    (init.ideal_input f.linked) ⟨o, by rwa [size]⟩

variable (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)

/-- The success event is recovery of the exact order of the public base 51. -/
noncomputable def ekeraWeight : ℕ → ℝ :=
  hitWeight (post 2047 2049 100 100) (ord 51 ifN fixture.coprime)

set_option exponentiation.threshold 4096 in
/-- The only recovery premise is W1's named Theorem 3, on the ideal paper distribution. -/
theorem ForInstance.ideal_ekera (f : R.ForInstance S fixture) (init : R.Prepared S qs b)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post) :
    ekeraThm3Bound 2047 2049 100 100 (ord fixture.a fixture.N fixture.coprime) ≤
      weightedSuccess (2 ^ 4096) (ekeraWeight post) (scLaw qs (Run.addr S) (Run.idealG S) 157 b) := by
  have hr := fixture_order_lt
  have hp : 2 ^ 2047 * 2 ^ 2047 ≤ (2 : ℕ) ^ (2047 + 2049) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  rw [weightedSuccess_congr _ _ _ _ (f.ideal_paper init)]
  refine H_Thm3 _ 2047 2049 100 100 rfl (by decide) (by decide) hr ?_ (by decide) ?_ (by norm_num)
  · rw [sq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hr hr) hp
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (by decide) hr) hp

/-- **Conditional Ekerå V9**, for any linked fixture layout. D4 phase inputs,
D5 word accuracy and the exact native-to-compact fiber identity are explicit. -/
theorem ForInstance.native_ekera (f : R.ForInstance S fixture) (init : R.Prepared S qs b)
    (D4 : ∀ i < R.sched.length, R.PhaseInputs S qs i) (H_syn : WordAccuracy qs)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post)
    (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y) :
    ekeraThm3Bound 2047 2049 100 100 (ord fixture.a fixture.N fixture.coprime) - 0.0046373 ≤
      R.succNative S b p (ekeraWeight post) := by
  have h : R.Inputs S fixture qs b := ⟨f, init, D4, H_syn⟩
  exact h.native_success_weighted p fiber (ekeraWeight post) (fun o _ => hitWeight_mem _ _ o)
    (f.ideal_ekera post init H_Thm3)

end RunLayout

namespace LayoutNV
open RunLayout Shor.Reference W1.RunENV

set_option maxRecDepth 100000 in
/-- Base-51 selected31 witness. D4 is provided by the source-receipt reference sites;
D5, Theorem 3 and the slot projection remain labelled premises. -/
theorem selected31_ekera (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post)
    (H_syn : WordAccuracy Model.qs) :
    ∃ (S : ℕ → VE2.Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture), R.Prepared S Model.qs b ∧ R.sched.length = 157 ∧
      Run.offset S 157 = 4096 ∧ (∀ i (hi : i < R.sched.length),
        SelectedSyntax Model.qs f.linked i hi ∧ R.PhaseInputs S Model.qs i) ∧
      ∀ p : Record → Record,
        (∀ y : Record,
          (∑' x : Record, if p x = y then
            recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := Model.qs) R.cat b))) x else 0) =
          recordProb (runSteps Model.qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
            R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y) →
        0.9927 ≤ R.succNative S b p (ekeraWeight post) := by
  obtain ⟨S, R, b, f, init, len, sites, _⟩ := selected31_d4_source_receipts
  have phases := fun i hi => (sites i hi).2.1
  refine ⟨S, R, b, f, init, len, ?_, fun i hi => ⟨(sites i hi).1, phases i hi⟩, ?_⟩
  · rw [← len]
    exact f.linked.length_eq
  · intro p fiber
    exact fixture_ekera_rate.trans (f.native_ekera post init phases H_syn H_Thm3 p fiber)

end LayoutNV
end Shor.VE2.Native

#print axioms Shor.VE2.Native.RunLayout.ForInstance.ideal_paper
#print axioms Shor.VE2.Native.RunLayout.ForInstance.ideal_ekera
#print axioms Shor.VE2.Native.RunLayout.ForInstance.native_ekera
#print axioms Shor.VE2.Native.LayoutNV.selected31_ekera
