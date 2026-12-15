/- VE-2 V7', by hand against VE2l. NX:52–65 (ReadoutReset), PR Readout.
W1.Statement.windowBits with global logical indices and explicit physical record slots.
The phase error is Cutoff.phase_cutoff_le, composed by VE-P12 on branching states. -/
import ForShor.Extensions.VE2.Cutoff
import ForShor.Extensions.VE2.Proofs.Compose

namespace Shor.VE2

/-- Bit `i` lives at slot `pos i`, skipping all flag and bank outcomes. The distance
is in readout bits, not record slots. IF cutoff 26 corresponds to `c = 25`. -/
def ffAngleAt (pos : ℕ → ℕ) (c j : ℕ) (r : Record) : Angle :=
  -(∑ i ∈ Finset.Ico (j - c) j, (if r.getD (pos i) false then (1 : ℚ) else 0) / 2 ^ (j - i))

namespace Readout

open Compose Cutoff

theorem ffAngleAt_view (pos : ℕ → ℕ) (c j : ℕ) (r : Record) :
    ffAngleAt pos c j r = ffAngleWin 0 c j ((List.range j).map fun i => r.getD (pos i) false) := by
  unfold ffAngleAt ffAngleWin
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hij := (Finset.mem_Ico.mp hi).2
  simp [List.getD_eq_getElem?_getD, hij]

def phaseAt (pos : ℕ → ℕ) (c q j : ℕ) : MGateX :=
  .ffLow fun r => LowGate.Phase q (ffAngleAt pos c j r)

/-- The variable look-back `look = id` retains the entire prior logical record. -/
def readBit (pos look : ℕ → ℕ) (A : Reg) (P t : ℕ) : MGateX :=
  let q := W1.Lookup.qAt A (A.width - 1 - t)
  .seq (phaseAt pos (look (P + t)) q (P + t)) (.seq (.unitary (Gate.H q)) (.measureReset q))

/-- `P` counts readout bits in previous windows, excluding all auxiliary slots. -/
def windowBitsAt (pos look : ℕ → ℕ) (A : Reg) (P : ℕ) : ℕ → MGateX
  | 0 => .unitary Gate.id
  | n + 1 => .seq (windowBitsAt pos look A P n) (readBit pos look A P n)

theorem numMeas_windowBitsAt (pos look : ℕ → ℕ) (A : Reg) (P n : ℕ) :
    (windowBitsAt pos look A P n).numMeas = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [windowBitsAt, readBit, phaseAt, MGateX.numMeas, ih]

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem isom_readBit (pos look : ℕ → ℕ) (A : Reg) (P t : ℕ) :
    (readBit pos look A P t).Isom qs :=
  ⟨isom_phase _ (ffAngleAt pos _ _), trivial, trivial⟩

theorem isom_windowBitsAt (pos look : ℕ → ℕ) (A : Reg) (P n : ℕ) :
    (windowBitsAt pos look A P n).Isom qs := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, isom_readBit _ _ _ _ _⟩

variable [GateSemanticsFacts qs] [MeasureClass qs]

/-- The uncut, unpadded endpoint is exactly W1's bit-sequential readout. -/
theorem full_eq_w1 (A : Reg) (P n : ℕ) (ψ : MState qs) :
    (windowBitsAt id id A P n).eval ψ = (W1.windowBits A P n).eval ψ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (q j : ℕ) (φ : MState qs) : (phaseAt id j q j).eval φ = (MGate.ffPhase q j).eval φ := by
      funext r
      have hθ : ffAngleAt id j j r = ffAngle j r := by
        simpa [ffAngleAt, ffAngleWin] using ffAngleWin_full (le_refl j) r
      simp only [phaseAt, eval_ffLow, hθ]
      rfl
    simp only [windowBitsAt, readBit, eval_seq, ih, id_eq, h, W1.windowBits]
    rfl

/-- Apply the contiguous-record estimate to the logical prefix, then sum the
squared bounds over the *original* physical branches, retaining their weights. -/
theorem phaseAt_le (pos : ℕ → ℕ) (c q j : ℕ) {ψ : MState qs} (hm : Mass qs ψ) :
    mnorm qs ((phaseAt pos c q j).eval ψ - (phaseAt pos j q j).eval ψ) ≤
      Real.pi * (dropW c j : ℝ) * mnorm qs ψ := by
  let δ := Real.pi * (dropW c j : ℝ)
  let Δ := (phaseAt pos c q j).eval ψ - (phaseAt pos j q j).eval ψ
  have hδ : 0 ≤ δ := mul_nonneg Real.pi_pos.le (by exact_mod_cast dropW_nonneg c j)
  have hle (r : Record) : ‖Δ r‖ ^ 2 ≤ δ ^ 2 * ‖ψ r‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [Δ, Pi.sub_apply, phaseAt, eval_ffLow, ffAngleAt_view]
    exact phase_cutoff_le q 0 c j _ (ψ r)
  have hs := (show Summable fun r => ‖ψ r‖ ^ 2 from hm).mul_left (δ ^ 2)
  have hd : Mass qs Δ := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs
  refine (Real.sqrt_le_sqrt (hd.tsum_le_tsum hle hs)).trans ?_
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]
  exact le_rfl

/-- The Hadamard and the actual measurement/reset constitute a common isometry
in the branching norm. There is no extra factor for the two outcomes. -/
theorem readBit_le (pos : ℕ → ℕ) (c : ℕ) (A : Reg) (P t : ℕ) {ψ : MState qs} (hm : Mass qs ψ) :
    mnorm qs ((readBit pos (fun _ => c) A P t).eval ψ - (readBit pos id A P t).eval ψ) ≤
      Real.pi * (dropW c (P + t) : ℝ) * mnorm qs ψ := by
  let q := W1.Lookup.qAt A (A.width - 1 - t)
  let tail := MGateX.seq (.unitary (Gate.H q)) (.measureReset q)
  have hmass (d : ℕ) : Mass qs ((phaseAt pos d q (P + t)).eval ψ) :=
    (hasSum_recordProb_eval (phaseAt pos d q (P + t)) (isom_phase _ (ffAngleAt pos d (P + t)))
      (show HasSum (recordProb ψ) _ from hm.hasSum)).summable
  have he := (sf_contract qs tail ⟨trivial, trivial⟩ _ _
    (sf_mass_sub qs (hmass c) (hmass (P + t)))).2
  exact he.le.trans (phaseAt_le pos c q (P + t) hm)

private def steps (pos look : ℕ → ℕ) (A : Reg) (P n : ℕ) : List MGateX :=
  (List.range n).map (readBit pos look A P)

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem steps_isom (pos look : ℕ → ℕ) (A : Reg) (P n : ℕ) :
    ∀ a ∈ steps pos look A P n, a.Isom qs := by
  intro a ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
  exact isom_readBit _ _ _ _ _

private theorem steps_get (pos look : ℕ → ℕ) (A : Reg) (P n k : ℕ) (hk : k < n) :
    (steps pos look A P n).getD k (.unitary Gate.id) = readBit pos look A P k := by
  simp [steps, List.getD_eq_getElem?_getD, hk]

private theorem eval_steps (pos look : ℕ → ℕ) (A : Reg) (P n : ℕ) (ψ : MState qs) :
    runSteps qs (steps pos look A P n) ψ = (windowBitsAt pos look A P n).eval ψ := by
  have happ (l : List MGateX) (b : MGateX) (φ : MState qs) :
      runSteps qs (l ++ [b]) φ = b.eval (runSteps qs l φ) := by
    induction l generalizing φ with
    | nil => rfl
    | cons a l ih => exact ih (a.eval φ)
  induction n with
  | zero =>
    funext r
    exact (GateSemanticsCore.eval_id (ψ r)).symm
  | succ n ih =>
    rw [show steps pos look A P (n + 1) = steps pos look A P n ++ [readBit pos look A P n] by
      simp [steps, List.range_succ], happ, ih]
    rfl

/-- V7': VE-P12 instantiated on a window. Applicable directly after a measured
window, with arbitrary earlier branches and no normalization or clean-state premise. -/
theorem window_cutoff_le (pos : ℕ → ℕ) (c : ℕ) (A : Reg) (P : ℕ) {ψ : MState qs} (hm : Mass qs ψ) :
    mnorm qs ((windowBitsAt pos (fun _ => c) A P A.width).eval ψ -
      (windowBitsAt pos id A P A.width).eval ψ) ≤
    (∑ t ∈ Finset.range A.width, Real.pi * (dropW c (P + t) : ℝ)) * mnorm qs ψ := by
  let ideal := steps pos id A P A.width
  let actual := steps pos (fun _ => c) A P A.width
  have hi : ∀ a ∈ ideal, a.Isom qs := steps_isom _ _ _ _ _
  have hl : ideal.length = A.width := by simp [ideal, steps]
  rw [← eval_steps, ← eval_steps, Finset.sum_mul]
  have h := sf_telescope qs ideal actual (fun t => Real.pi * (dropW c (P + t) : ℝ) * mnorm qs ψ)
    ψ (by simp [ideal, actual, steps]) hm hi (steps_isom _ _ _ _ _) (by
      intro k hk
      have hk' : k < A.width := by rwa [← hl]
      have hp : HasSum (recordProb (prefixState qs ideal ψ k)) (∑' r, ‖ψ r‖ ^ 2) :=
        sf_hasSum_runSteps qs (ideal.take k) (fun a ha => hi a (List.mem_of_mem_take ha)) hm.hasSum
      have he : mnorm qs (prefixState qs ideal ψ k) = mnorm qs ψ := congrArg Real.sqrt hp.tsum_eq
      unfold actual ideal
      rw [steps_get _ _ _ _ _ _ hk', steps_get _ _ _ _ _ _ hk']
      exact (readBit_le pos c A P k hp.summable).trans (le_of_eq (congrArg (_ * ·) he)))
  rw [hl] at h
  exact h

end Readout
end Shor.VE2

/-- info: 'Shor.VE2.Readout.window_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.window_cutoff_le

/-- info: 'Shor.VE2.Readout.full_eq_w1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Readout.full_eq_w1
