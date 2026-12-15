/- VE-2 V7', selected31 (by hand). Only the readout component of the ideal-prefix
comparison: no window arithmetic, synthesis-word or catalyst error is included here. -/
import ForShor.Extensions.VE2.ReadoutWindow
import ForShor.Extensions.VE2.ReadoutSlots
import ForShor.Extensions.VE2.ReadoutBudget

namespace Shor.VE2.Readout

open Compose Cutoff

/-- Auxiliary insertion changes slots, never distances. This works even for
indices beyond the current record length (`getD` returns false on both sides). -/
theorem angle_ins {k ℓ : ℕ} (pos : ℕ → ℕ) (c j : ℕ) {r z : Record}
    (hz : z.length = ℓ) (hr : k ≤ r.length) :
    ffAngleAt (shift k ℓ ∘ pos) c j (ins k z r) = ffAngleAt pos c j r := by
  unfold ffAngleAt
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply, getD_shift hz hr]

/-- Use `Obliv.emb` once per auxiliary block. At zero blocks `slots A bank 0 = id`,
and `full_eq_w1` identifies the exact readout with `W1.windowBits`. -/
theorem obliv_window (A bank : ℕ → Reg) (i : ℕ) (look : ℕ → ℕ) (R : Reg) (P n : ℕ) :
    Obliv (flagSlot A bank i) (1 + (bank i).width)
      (windowBitsAt (slots A bank (i + 1)) look R P n)
      (windowBitsAt (slots A bank i) look R P n) := by
  induction n with
  | zero => exact .unitary _
  | succ n ih =>
    refine .seq ih (.seq (.ffLow ?_) (.seq (.unitary _) (.measureReset _)))
    intro r z hz hr
    simp only [slots, angle_ins (slots A bank i) _ _ hz hr]

/-- The actual and ideal feed-forward programs differ only by `look`:
`fun _ => 25` for IF and `id` for full readout. `M` counts windows. -/
def readout (A bank : ℕ → Reg) (M : ℕ) (look : ℕ → ℕ) (i : ℕ) : MGateX :=
  windowBitsAt (slots A bank M) look (A i) (W1.windowOffset A i) (A i).width

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- Per-window obligation for the outer `Telescope` at an arbitrary unit-mass
ideal prefix, supported on any records. No assumption on the actual prefix. -/
theorem readout_le (A bank : ℕ → Reg) (M i : ℕ) {ψ : MState qs} (hψ : HasSum (recordProb ψ) 1) :
    mnorm qs ((readout A bank M (fun _ => 25) i).eval ψ - (readout A bank M id i).eval ψ) ≤
      ∑ t ∈ Finset.range (A i).width, Real.pi * (dropW 25 (W1.windowOffset A i + t) : ℝ) := by
  have hn : mnorm qs ψ = 1 := (congrArg Real.sqrt hψ.tsum_eq).trans Real.sqrt_one
  have h := window_cutoff_le (slots A bank M) 25 (A i) (W1.windowOffset A i) hψ.summable
  rwa [hn, mul_one] at h

/-- V7' for every 4096-bit schedule. The inputs are the states immediately before
the readout of each window; their only required property is unit total mass.
The sum is of the local ideal-prefix errors, not a claim about the full run. -/
theorem readout_cutoff_e (A bank : ℕ → Reg) (M : ℕ) (hL : W1.windowOffset A M = 4096)
    (ψ : ℕ → MState qs) (hψ : ∀ i < M, HasSum (recordProb (ψ i)) 1) :
    ∑ i ∈ Finset.range M, mnorm qs ((readout A bank M (fun _ => 25) i).eval (ψ i) -
      (readout A bank M id i).eval (ψ i)) ≤ Budget.eomReal := by
  rw [← sum_window_charge_e A M hL]
  exact Finset.sum_le_sum fun i hi => readout_le A bank M i (hψ i (Finset.mem_range.mp hi))

/-- Readout-only hybrid: an arbitrary common instrument precedes each readout.
For the slot interpretation its outputs are one flag and the bank, in that order;
the distance inequality holds even without that restriction. -/
def interleave (A bank : ℕ → Reg) (M : ℕ) (pre : ℕ → MGateX) (look : ℕ → ℕ) : List MGateX :=
  (List.range M).map fun i => .seq (pre i) (readout A bank M look i)

/-- The record-law TV cost of changing only readout. `lawDist` is twice TV.
This compares identical intervening instruments; there is no assumption about
how close any two arithmetic windows are. -/
theorem readout_tv_e (A bank : ℕ → Reg) (M : ℕ) (hL : W1.windowOffset A M = 4096)
    (pre : ℕ → MGateX) (hpre : ∀ i < M, (pre i).Isom qs)
    {ψ : MState qs} (hψ : HasSum (recordProb ψ) 1) :
    lawDist qs (runSteps qs (interleave A bank M pre (fun _ => 25)) ψ)
      (runSteps qs (interleave A bank M pre id) ψ) / 2 ≤ Budget.eomReal := by
  let gates := interleave A bank M pre
  have hiso (look : ℕ → ℕ) : ∀ g ∈ gates look, g.Isom qs := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact ⟨hpre i (List.mem_range.mp hi), isom_windowBitsAt _ _ _ _ _⟩
  have hlen (look : ℕ → ℕ) : (gates look).length = M := by simp [gates, interleave]
  have hget (look : ℕ → ℕ) (i : ℕ) (hi : i < M) :
      (gates look).getD i (.unitary Gate.id) = .seq (pre i) (readout A bank M look i) := by
    simp [gates, interleave, List.getD_eq_getElem?_getD, hi]
  let cut : ℕ → ℕ := fun _ => 25
  let ε (i : ℕ) := ∑ t ∈ Finset.range (A i).width, Real.pi * (dropW 25 (W1.windowOffset A i + t) : ℝ)
  have ht := sf_telescope qs (gates id) (gates cut) ε ψ ((hlen id).trans (hlen cut).symm)
    hψ.summable (hiso id) (hiso cut) (by
      intro i hi
      rw [hlen] at hi
      have hp : HasSum (recordProb (prefixState qs (gates id) ψ i)) 1 :=
        sf_hasSum_runSteps qs ((gates id).take i) (fun a ha => hiso id a (List.mem_of_mem_take ha)) hψ
      rw [hget cut i hi, hget id i hi, eval_seq, eval_seq]
      exact readout_le A bank M i (hasSum_recordProb_eval (pre i) (hpre i hi) hp))
  rw [hlen] at ht
  have hm := ht.trans_eq (sum_window_charge_e A M hL)
  have hrun (look : ℕ → ℕ) := sf_hasSum_runSteps qs (gates look) (hiso look) hψ
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm Budget.eomReal]
  exact (sf_lawDist qs _ _ (hrun cut) (hrun id)).trans (mul_le_mul_of_nonneg_left hm (by norm_num))

end Shor.VE2.Readout

/-- info: 'Shor.VE2.Readout.obliv_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.obliv_window

/-- info: 'Shor.VE2.Readout.readout_cutoff_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.readout_cutoff_e

/-- info: 'Shor.VE2.Readout.readout_tv_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.readout_tv_e
