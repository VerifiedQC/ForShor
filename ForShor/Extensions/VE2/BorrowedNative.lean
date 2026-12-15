import ForShor.Extensions.VE2.BorrowedSim
import ForShor.Extensions.VE2.BorrowedMSB

namespace Shor.VE2.Native
open Borrowed GradFrame

/-- Actual measured witness through Q1's projection. `t` starts clean, is
computed, controls the kick, then is measured and restored in every branch. -/
theorem Sim.msb {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] {K : ℕ} {π : List Bool} {amp : Record → ℂ}
    {Ψ Φ : MState qs} {B : Reg} {j a b t : ℕ} {P : qs.Basis → Prop}
    (h : Sim K π amp Ψ Φ) (hw : B.width = j + 1) (ha : a ∉ B.qubits) (hb : b ∉ B.qubits)
    (ht : t ∉ B.qubits) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (clean : ∀ x, P x → RegEncoding.toNat (qubitReg t) x = 0) (entry : ∀ y, Prepared B P (Φ y)) :
    let out := (msbProgram B j a b t).toX.eval Ψ
    let main := (lowX (czL a b)).eval Φ
    Sim K (π ++ [true]) (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) out main ∧
      (∀ y, Prepared B P (main y)) ∧ ∀ x, Prepared B P (out x) ∧
        CleanClosure (fun v => RegEncoding.toNat (qubitReg t) v = 0) (out x) := by
  intro out main
  have pure : (msbProgram B j a b t).Pure := by
    simp [msbProgram, NProg.Pure, NOp.Pure]
  have ok := fun y => Borrowed.andOK (msbProgram B j a b t) clean
    (fun x _ => msb_ok hw ha hb ht hab hat hbt x) (entry y)
  obtain ⟨hs, hm⟩ := h.borrowed_pure _ pure (msb_agree hw ha hb ht hab hat hbt) clean entry ok
  have count : (msbProgram B j a b t).numMeas = 1 := rfl
  rw [count, pow_one] at hs
  refine ⟨hs, hm, fun x => ⟨hs.prepared hm x, ?_⟩⟩
  refine prepared_frame (hs.prepared hm x) fun v hv k _ => ?_
  have hd : (qubitReg t).qubits.Disjoint B.qubits := by
    intro q hq hB
    exact ht ((Readout.mem_qubitReg t q).mp hq ▸ hB)
  exact (W1.Lookup.toNat_writeNat_disjoint hd k v).trans (clean v hv)

end Shor.VE2.Native
