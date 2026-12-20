import ForShor.Extensions.VE2.Windowed.Action56
import ForShor.Extensions.VE2.Windowed.SpanLinear
import ForShor.Extensions.VE2.GeneralLeaf

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Borrowed Leaf NativeBody
noncomputable section

variable {R : RunLayout} {extras : List ℕ} {b : Model.qs.Basis}
    {η : ℝ} {s : Setup η} {i : ℕ}

def target56 (x z : ℕ → Bool) : ℤ :=
  Borrowed.word 33 (leafTurn Leaf.rec56.τ 77 77 117 32 x z)

def kick56 (s : Setup η) (b : Model.qs.Basis) : ℂ :=
  let v := RunLayout.read2 s b
  Grad.kick 33 (target56 (padded v.1) (padded v.2))

theorem weight56 (x z : ℕ → Bool) (k : ℕ) :
    Grad.sf_c 33 33 k * phase56 x z k =
      Grad.kick 33 (target56 x z) * Grad.sf_c 33 33 (output56 x z k) := by
  let Y := encY Leaf.rec56.τ 77 117 z
  let L := k % 2 ^ 30
  let a := shiftAmount 77 117 Y x
  let j := output56 x z k
  let out := PhaseFuse.run L (PhaseFamily.inputs 77 117 Y x)
  let P := (PhaseFamily.finalParity 77 117 Y : ℤ) * 2 ^ 32
  obtain ⟨_, _, _, shift, phase⟩ := PhaseFamily.all_rows Leaf.rec56.τ 77 77 117
    x z L (by decide) (by decide) (Nat.mod_lt _ (by positivity))
  change out.1 = (L + a) % 2 ^ 30 at shift
  change Grad.kick 33 (-(L : ℤ)) * out.2 * Grad.kick 33 P =
    Grad.kick 33 (target56 x z) * Grad.kick 33 (-(out.1 : ℤ)) at phase
  have hm : j % 2 ^ 30 = (L + a) % 2 ^ 30 := by
    change Fused60.shiftLow30 a k % 2 ^ 30 = _
    rw [Fused60.shiftLow30, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hd : j / 2 ^ 30 = k / 2 ^ 30 := by
    change Fused60.shiftLow30 a k / 2 ^ 30 = _
    rw [Fused60.shiftLow30, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]
  let D := ((1 / Real.sqrt (2 ^ 33) : ℝ) : ℂ) *
    Grad.kick 33 (-((2 ^ 30 * (k / 2 ^ 30) : ℕ) : ℤ))
  rw [Fused60.catalyst33_coeff k]
  change (D * Grad.kick 33 (-(L : ℤ))) * (out.2 * Grad.kick 33 P) = _
  rw [mul_assoc D, ← mul_assoc (Grad.kick 33 (-(L : ℤ))), phase, shift,
    Fused60.catalyst33_coeff j, hd, hm]
  exact mul_left_comm _ _ _

variable (hw : R.FixedHardware) (hm : R.MatchWindow i s)
include hw hm

theorem write56_frame (hz : Clean R extras b) (k : ℕ) :
    let t := RegEncoding.writeNat R.cat k b
    let u := RunLayout.read2 s t
    let v := RunLayout.read2 s b
    Clean R extras t ∧ padded u.1 = padded v.1 ∧ padded u.2 = padded v.2 := by
  intro t u v
  have branch := physical_branch R b b k
  refine ⟨clean_after_cat hw hz branch.base, ?_⟩
  unfold u v
  rw [← (operand_values hw hm t).1, ← (operand_values hw hm b).1,
    ← (operand_values hw hm t).2, ← (operand_values hw hm b).2]
  have frame (d : ℕ) (hd : d < 144) :
      RegEncoding.bit (src (work R) (dcR R) d) t =
      RegEncoding.bit (src (work R) (dcR R) d) b :=
    branch.base _ (controls_off_cat hw d hd)
  constructor <;> funext j <;> unfold operand <;> split
  · simpa only [src, if_pos (show j < 72 by omega)] using frame j (by omega)
  · rfl
  · simpa only [src, if_neg (show ¬ j + 72 < 72 by omega), Nat.add_sub_cancel]
      using frame (j + 72) (by omega)
  · rfl

theorem write56_action (hz : Clean R extras b) (k : ℕ) (hk : k < 2 ^ 33) :
    let v := RunLayout.read2 s b
    let x := padded v.1
    let z := padded v.2
    MeasuredAction (physical56 R extras) (shiftedKet R b k)
      (phase56 x z k • shiftedKet R b (output56 x z k)) := by
  obtain ⟨clean, hx, hz'⟩ := write56_frame hw hm hz k
  have h := physical56_actual hw hm clean
  unfold RunLayout.FixedHardware at hw
  have bound : k < 2 ^ R.cat.width := by rw [hw.cat]; exact hk
  dsimp only [shiftedKet] at h
  rw [hx, hz', RegEncoding.toNat_writeNat_of_lt _ _ _ bound, writeNat_writeNat_same] at h
  exact h

theorem physical56_grad (hz : Clean R extras b) :
    let g := Grad.gradState (qs := Model.qs) R.cat b
    MeasuredAction (physical56 R extras) g (kick56 s b • g) := by
  let v := RunLayout.read2 s b
  let x := padded v.1
  let z := padded v.2
  have h := measuredAction_linear (n := 2 ^ 33) (by positivity) (Grad.sf_c 33 33)
    (shiftedKet R b) (fun k => phase56 x z k • shiftedKet R b (output56 x z k))
    (fun k hk => write56_action hw hm hz k hk)
  unfold RunLayout.FixedHardware at hw
  simp only [smul_smul, weight56, shiftedKet] at h
  rw [← grad_sum R.cat hw.cat b] at h
  have re := grad_reindex R.cat hw.cat b (shiftAmount 77 117 (encY Leaf.rec56.τ 77 117 z) x)
    (target56 x z)
  intro g
  change MeasuredAction _ g (Grad.kick 33 (target56 x z) • Grad.gradState (qs := Model.qs) R.cat b)
  rw [← re]
  exact h

theorem physical56_grad_scalar (hz : Clean R extras b) (c : ℂ) :
    let g := Grad.gradState (qs := Model.qs) R.cat b
    MeasuredAction (physical56 R extras) (c • g) (c • (kick56 s b • g)) := by
  intro g
  simpa only [Finset.range_one, Finset.sum_singleton] using
    measuredAction_linear (n := 1) (by decide) (fun _ => c) (fun _ => g)
      (fun _ => kick56 s b • g) (fun _ _ => physical56_grad hw hm hz)

theorem physical56_grad_span {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ)
    (t : ℕ → Model.qs.Basis) (hz : ∀ j < n, Clean R extras (t j)) :
    let g := fun j => Grad.gradState (qs := Model.qs) R.cat (t j)
    MeasuredAction (physical56 R extras) (∑ j ∈ Finset.range n, a j • g j)
      (∑ j ∈ Finset.range n, a j • (kick56 s (t j) • g j)) := by
  intro g
  exact measuredAction_linear hn a g (fun j => kick56 s (t j) • g j)
    (fun j hj => physical56_grad hw hm (hz j hj))

#print axioms weight56
#print axioms write56_frame
#print axioms write56_action
#print axioms physical56_grad
#print axioms physical56_grad_scalar
#print axioms physical56_grad_span

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
