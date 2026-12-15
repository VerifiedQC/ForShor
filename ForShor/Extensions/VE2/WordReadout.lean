import ForShor.Extensions.VE2.LoweredWindow
import ForShor.Extensions.VE2.Proofs.GradQFT
import ForShor.Extensions.VE2.Proofs.Leaf

/-! D8(f), exact-angle reference for D5. `t` is the *global* readout index.
`slot` may skip arbitrary auxiliary outcomes; projecting it does not assert freshness. -/

open Shor Shor.W1

namespace Shor.VE2.Native.Words

def control (slot : ℕ → ℕ) (t d : ℕ) (r : Record) : Bool :=
  r.getD (slot (t - (d + 1))) false

def rotations (slot : ℕ → ℕ) (q t : ℕ) : NProg :=
  (List.range (min 25 t)).reverse.map fun d => NOp.ffrot (control slot t d) q (d + 2) true

theorem readout_blocks (R : RunLayout) (c P : ℕ) :
    R.readoutP c P = (List.range c).flatMap fun j =>
      let q := Lookup.qAt (R.A c) (c - 1 - j)
      rotations R.slot q (P + j) ++ [NOp.h q, NOp.meas q] := rfl

def project (slot : ℕ → ℕ) (t : ℕ) (r : Record) : Record :=
  (List.range t).map fun i => r.getD (slot i) false

theorem readout_angle (slot : ℕ → ℕ) (t : ℕ) (r : Record) :
    ((List.range (min 25 t)).reverse.map fun d =>
      if control slot t d r then rotAngle (d + 2) true else 0).sum =
    ffAngleWin 0 25 t (project slot t r) := by
  rw [List.map_reverse, List.sum_reverse, Leaf.sf_rows_list_sum, ffAngleWin, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun d _ => t - (d + 1)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_range, Finset.mem_Ico] at *
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact ⟨t - i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d hd
    rw [Finset.mem_range] at hd
    have hi : t - (d + 1) < t := by omega
    rw [Nat.zero_add, show t - (t - (d + 1)) = d + 1 by omega, project,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    unfold control rotAngle
    split <;> simp [pow_succ]
    field_simp

section Semantics
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem phase_zero (q : ℕ) (φ : qs.State) :
    LowerGateClass.evalL (LowGate.Phase q 0) φ = φ := by
  refine GradQFT.sf_ext_of_ket (qs := qs) (LowerGateClass.evalL (LowGate.Phase q 0)) id
    (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _) (fun _ _ => rfl) (fun _ _ => rfl) ?_ φ
  intro b
  simp [LowerGateClass.evalL_Phase_ket, Angle.toReal]

private theorem phase_add (q : ℕ) (a b : Angle) (φ : qs.State) :
    LowerGateClass.evalL (LowGate.Phase q b) (LowerGateClass.evalL (LowGate.Phase q a) φ) =
      LowerGateClass.evalL (LowGate.Phase q (a + b)) φ := by
  refine GradQFT.sf_ext_of_ket (qs := qs) (fun x => LowerGateClass.evalL (LowGate.Phase q b)
    (LowerGateClass.evalL (LowGate.Phase q a) x)) (LowerGateClass.evalL (LowGate.Phase q (a + b)))
    ?_ ?_ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _) ?_ φ
  · intros; simp only [LowerGateClass.evalL_add]
  · intros; simp only [LowerGateClass.evalL_smul]
  · intro x
    cases h : RegEncoding.bit q x <;>
      simp [LowerGateClass.evalL_Phase_ket, h, LowerGateClass.evalL_smul, smul_smul,
        ← Complex.exp_add, Angle.toReal, add_mul]

variable [MeasureClass qs]

private theorem eval_rotations (slot : ℕ → ℕ) (q t : ℕ) (ds : List ℕ) (ψ : MState qs) (r : Record) :
    (NProg.toX (ds.map fun d => NOp.ffrot (control slot t d) q (d + 2) true)).eval ψ r =
      LowerGateClass.evalL (LowGate.Phase q ((ds.map fun d =>
        if control slot t d r then rotAngle (d + 2) true else 0).sum)) (ψ r) := by
  induction ds generalizing ψ with
  | nil => simp [NProg.toX, MLowGateX.eval, LowerGateClass.evalL_id, phase_zero]
  | cons d ds ih =>
    rw [List.map_cons, NProg.toX, MLowGateX.eval, ih, List.map_cons, List.sum_cons,
      NOp.toX, MLowGateX.eval]
    cases h : control slot t d r <;> simp [h, LowerGateClass.evalL_id, phase_add]

/-- On every branch, all the negative IF words for this bit implement the cutoff angle
on the projected prefix. The following H/measurement is outside this equality. -/
theorem readout_phase (slot : ℕ → ℕ) (q t : ℕ) (ψ : MState qs) (r : Record) :
    (rotations slot q t).toX.eval ψ r =
      LowerGateClass.evalL (LowGate.Phase q (ffAngleWin 0 25 t (project slot t r))) (ψ r) := by
  rw [rotations, eval_rotations, readout_angle]

end Semantics
end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.readout_phase
