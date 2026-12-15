/-
Handoff (lane ve, uncommitted): VE-P25 obligation (d). The work reversal fixes W1's ideal window output on the
valid span, because the ideal window writes only the data register and work is 0 on valid inputs.
Intended path: ForShor/Extensions/VE2/IdealRev.lean. Check: standalone against wb-frozen-VE2m.
-/
import ForShor.Extensions.VE2.RevGate

open Shor Shor.W1

namespace Shor.VE2

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

omit [GateSemanticsFacts qs] in
/-- Writing `0` to a register already holding `0` changes nothing. -/
theorem writeNat_zero_of_toNat_zero (r : Reg) (b : qs.Basis) (h : RegEncoding.toNat r b = 0) :
    RegEncoding.writeNat r 0 b = b := by
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨i, hi, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have h0 : (0 : ℕ) < ASize r := by unfold ASize; positivity
    rw [Lookup.bit_qAt r _ hi, Lookup.bit_qAt r _ hi, RegEncoding.toNat_writeNat_of_lt _ _ _ h0, h]
  · exact RegEncoding.bit_writeNat_out _ _ _ _ hq

/-- The reversal fixes a ket whose register is zero. -/
theorem revGate_ket_zero (r : Reg) (b : qs.Basis) (h : RegEncoding.toNat r b = 0) :
    qs.eval (revGate r) (qs.ket b) = qs.ket b := by
  rw [revGate_ket qs, h]
  have h0 : (0 : ℕ) < ASize (GradQFT.revReg r) := by unfold ASize; positivity
  have h' : RegEncoding.toNat (GradQFT.revReg r) b = 0 := by
    rw [← RegEncoding.toNat_writeNat_of_lt (GradQFT.revReg r) 0 b h0]
    apply Lookup.toNat_eq_of_bits
    intro i hi
    have hw : i < r.width := by rwa [width_revReg] at hi
    have hj : r.width - 1 - i < r.width := by omega
    conv_rhs => rw [Lookup.bit_qAt _ _ hi, RegEncoding.toNat_writeNat_of_lt _ _ _ h0]
    rw [qAt_revReg r hw, Lookup.bit_qAt r b hj, h]
    simp
  rw [writeNat_zero_of_toNat_zero _ _ h']

/-- The reversal fixes every state in the span of kets whose register is zero. -/
theorem revGate_fix (r : Reg) {ψ : qs.State} (h : CleanClosure (fun b => RegEncoding.toNat r b = 0) ψ) :
    qs.eval (revGate r) ψ = ψ := by
  induction h with
  | zero => exact QSemantics.eval_zero qs _
  | ket b hb => exact revGate_ket_zero r b hb
  | add _ _ ih1 ih2 => rw [QSemantics.eval_add, ih1, ih2]
  | smul a _ ih => rw [QSemantics.eval_smul, ih]

end Shor.VE2

namespace Shor.W1.Setup

variable {η : ℝ} (s : Setup η)
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- The ideal window keeps work zero on a valid ket. -/
theorem ideal_work_zero (b : qs.Basis) (hb : s.Valid qs b) :
    CleanClosure (fun b' => RegEncoding.toNat s.env.work.active b' = 0) (qs.eval s.idealWindow (qs.ket b)) := by
  have hx : RegEncoding.toNat s.env.data.active b < s.env.N := hb.1.1.1
  have hw : RegEncoding.toNat s.env.work.active b = 0 := hb.1.1.2.2.1
  rw [s.ideal_block b hx]
  show CleanClosure _ (qs.eval (Gate.idealCtrlModMul (s.K (RegEncoding.toNat s.A b)) s.env.N s.env.data.active
    (s.ctrl (RegEncoding.toNat s.A b))) (qs.ket b))
  rw [IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_ket_exact _ _ _ _ _
    s.env.modulus_gt_one s.env.data_capacity (s.K_coprime _) (s.ctrl_not_data' _) hx]
  refine CleanClosure.ket _ ?_
  have hd : s.env.work.active.qubits.Disjoint s.env.data.active.qubits := fun q hw hd =>
    s.data_work_disj (List.mem_append_left _ hd) (List.mem_append_left _ hw)
  rw [Lookup.toNat_writeNat_disjoint hd, hw]

/-- **VE-P25 (d).** The work reversal fixes the ideal window output on W1's valid span. -/
theorem revGate_fix_ideal {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}) :
    qs.eval (Shor.VE2.revGate s.env.work.active) (qs.eval s.idealWindow ψ) = qs.eval s.idealWindow ψ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact Shor.VE2.revGate_fix _ (s.ideal_work_zero b hb)
  | zero => rw [QSemantics.eval_zero, QSemantics.eval_zero]
  | add x y _ _ ihx ihy => rw [QSemantics.eval_add, QSemantics.eval_add, ihx, ihy]
  | smul a x _ ih => rw [QSemantics.eval_smul, QSemantics.eval_smul, ih]

end Shor.W1.Setup

/-- info: 'Shor.W1.Setup.revGate_fix_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.revGate_fix_ideal
