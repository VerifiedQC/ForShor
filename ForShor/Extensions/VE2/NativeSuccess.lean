/- V9: weighted success on raw native pulse records. Project to compact slots
before selecting the logical bits. The fiber premise is used only for the TV
estimate in V9Native, never for normalization or the distribution transfer. -/
import ForShor.Extensions.VE2.V9Native

namespace Shor.VE2.Native.RunLayout

open Compose Words W1.F0

variable {η : ℝ} {S : ℕ → Setup η} {qs : QSemantics}

/-- Pull success back along `sel`, then group the raw summands by `p`.
This retains all preimages even when the projection is many-to-one. -/
private theorem success_push {Q : ℕ} (p : Record → Record) (sel : Record → ℕ)
    (hlt : ∀ y, sel y < Q) (w : ℕ → ℝ) {u : MState qs} (hu : Summable (recordProb u)) :
    HasSum (fun y => w (sel y) * Cat.push p (recordProb u) y)
      (weightedSuccess Q w (lawSel (sel ∘ p) u)) := by
  let f (o : Fin Q) (x : Record) := if sel (p x) = o.val then recordProb u x else 0
  have hf (o : Fin Q) : HasSum (f o) (lawSel (sel ∘ p) u o.val) := by
    have hs : Summable (f o) := hu.of_nonneg_of_le
      (fun x => by unfold f recordProb; split <;> positivity)
      (fun x => by unfold f recordProb; split <;> simp)
    exact hs.hasSum
  have h := hasSum_sum (s := Finset.univ) (f := fun (o : Fin Q) x => w o.val * f o x)
    (a := fun o : Fin Q => w o.val * lawSel (sel ∘ p) u o.val) (fun o _ => (hf o).mul_left _)
  have raw : HasSum (fun x => w (sel (p x)) * recordProb u x)
      (weightedSuccess Q w (lawSel (sel ∘ p) u)) := by
    apply h.congr_fun
    intro x
    let j : Fin Q := ⟨sel (p x), hlt _⟩
    rw [Finset.sum_eq_single j]
    · simp [j, f]
    · intro o _ ho
      have hne : sel (p x) ≠ o.val := fun he => ho (Fin.ext he.symm)
      simp [f, hne]
    · simp
  apply (Cat.push_sum p raw).congr_fun
  intro y
  rw [Cat.push, Cat.push, ← tsum_mul_left]
  apply tsum_congr
  intro x
  by_cases he : p x = y <;> simp [he]

/-- Distribution form of `Run.logical_success_le`. Only the native side is
projected. The two unit masses cancel the constant in the centered weight. -/
theorem logical_success_push_le {M Q : ℕ} (hQ : 2 ^ Run.offset S M = Q)
    (p : Record → Record) (w : ℕ → ℝ) (hw : ∀ o < Q, 0 ≤ w o ∧ w o ≤ 1)
    {u v : MState qs} (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) :
    |weightedSuccess Q w (lawSel (Run.logicalOutcome S M ∘ p) u) -
      weightedSuccess Q w (Run.logicalLaw S M v)| ≤
    (∑' y, |Cat.push p (recordProb u) y - recordProb v y|) / 2 := by
  let sel := Run.logicalOutcome S M
  have hlt (y : Record) : sel y < Q := (Run.logicalOutcome_lt S M y).trans_eq hQ
  have hi : HasSum (fun y => w (sel y) * recordProb v y)
      (weightedSuccess Q w (Run.logicalLaw S M v)) := by
    apply (success_push id sel hlt w hv.summable).congr_fun
    intro y
    simp [Cat.push, tsum_ite_eq]
  have hs := (success_push p sel hlt w hu.summable).sub hi
  have hd := (Cat.push_sum p hu).sub hv
  have hb := ((hs.mul_left 2).sub hd).norm_le_of_bounded hd.summable.abs.hasSum (by
    intro y
    have ha : |2 * w (sel y) - 1| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hw _ (hlt y)
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, ← mul_sub, ← mul_assoc, ← sub_one_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha)
  rw [sub_self, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_comm]; exact hb)

variable [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Run the synthesized native pulses on the prepared input, then apply the
compact-record projection and W1's little-endian logical selector. -/
noncomputable def succNative (R : RunLayout) (S : ℕ → Setup η) (b : qs.Basis)
    (p : Record → Record) (w : ℕ → ℝ) : ℝ :=
  weightedSuccess (2 ^ 4096) w (lawSel (Run.logicalOutcome S 157 ∘ p)
    (R.nativePulses.eval (MState.init (qs.ket b))))

variable [GateSemanticsFacts qs] {R : RunLayout} {inst : ShorOrderFindingInstance} {b : qs.Basis}

/-- Discharge precisely `hdist` in `Inputs.native_success`, including both masses. -/
theorem Inputs.native_hdist (h : R.Inputs S inst qs b) (p : Record → Record)
    (w : ℕ → ℝ) (hw : ∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) :
    |R.succNative S b p w - weightedSuccess (2 ^ 4096) w
        (Run.logicalLaw S 157 ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))))| ≤
      (∑' y, |Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
        recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 := by
  obtain ⟨hl, hv, _⟩ := Run.idealRunX_scLaw_e h.instanceFit.linked h.initial
  have hm : R.sched.length = 157 := by rw [h.instanceFit.linked.shape.sched, sched31_length]
  rw [hm]
  exact logical_success_push_le (S := S) (M := 157) (by rw [hl]) p w hw h.native_mass.1 hv

/-- V9 with concrete native success. The Q1 fiber and ideal recovery bound
remain independent inputs. No distance or normalization premise is required. -/
theorem Inputs.native_success_weighted (h : R.Inputs S inst qs b) (p : Record → Record)
    (fiber : ∀ y : Record,
      (∑' x : Record, if p x = y then
        recordProb (R.run.pulseBody.eval (MState.init (Grad.gradState (qs := qs) R.cat b))) x else 0) =
      recordProb (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
        R.sched.length (Run.pre S false)) (MState.init (Grad.gradState R.cat b))) y)
    (w : ℕ → ℝ) (hw : ∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) {target : ℝ}
    (hIdeal : target ≤ weightedSuccess (2 ^ 4096) w (W1.scLaw qs (Run.addr S) (Run.idealG S) 157 b)) :
    target - 0.0046373 ≤ R.succNative S b p w :=
  h.native_success p fiber w (R.succNative S b p w) (h.native_hdist p w hw) hIdeal

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.logical_success_push_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.logical_success_push_le

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.native_hdist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.native_hdist

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.native_success_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.native_success_weighted
