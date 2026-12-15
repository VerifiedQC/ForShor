import ForShor.Extensions.VE2.BorrowedSite

/-! Constructive counterpart to D4.kick_gap, with an optional clean source
computed and uncomputed by a real CNOT. No selected-tree cost is attached. -/
namespace Shor.VE2.Native.Borrowed
open Grad LowerGateClass

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {cat : Reg} {q c t : ℕ}

def increment (cat : Reg) (q : ℕ) : LowGate :=
  .AddScaled (ExtReg.ofReg cat) (ExtReg.ofReg (qubitReg q)) true 0

def rotation (cat : Reg) (q : ℕ) : LowGate := .Phase q (2 / 2 ^ cat.width)

noncomputable def scalar (cat : Reg) (bit : Bool) : ℂ := kick cat.width (if bit then 1 else 0)

theorem rotation_grad (hq : q ∉ cat.qubits) (b : qs.Basis) :
    evalL (rotation cat q) (gradState cat b) = scalar cat (RegEncoding.bit q b) • gradState cat b := by
  unfold gradState rotation
  rw [sf_evalL_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalL_smul, evalL_Phase_ket', RegEncoding.bit_writeNat_out _ _ _ _ hq, smul_comm]
  cases h : RegEncoding.bit q b <;> simp [scalar, kick, Angle.toReal]
  ring_nf

variable [GateSemanticsFacts qs]

theorem increment_grad (hq : q ∉ cat.qubits) (b : qs.Basis) :
    evalL (increment cat q) (gradState cat b) = scalar cat (RegEncoding.bit q b) • gradState cat b := by
  let B := ExtReg.ofReg cat
  let src := ExtReg.ofReg (qubitReg q)
  have hd : ExtReg.ActiveDisjoint B src := by
    intro p hp hm
    exact hq ((Readout.mem_qubitReg q p).mp hm ▸ hp)
  have e : extToInt src b = if RegEncoding.bit q b then -1 else 0 := by
    change tcDecodeWidth 1 (RegEncoding.toNat (qubitReg q) b) = _
    rw [Readout.toNat_qubitReg]
    cases RegEncoding.bit q b <;> decide
  change evalL (LowGate.AddScaled B src true 0) (gradState B.active b) = _
  rw [evalL_addScaled, Reference.ve_p8_kick qs B src true 0 b hd, e]
  cases RegEncoding.bit q b <;> simp [scalar, B, ExtReg.ofReg]

theorem controlled (hq : q ∉ cat.qubits) :
    OnGrad qs cat (fun _ => True) (increment cat q) (rotation cat q) :=
  fun b _ _ => ⟨_, increment_grad hq b, rotation_grad hq b⟩

theorem controlled33 (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [GateSemanticsFacts qs] :
    let cat := Reg.interval 0 33
    OnGrad qs cat (fun _ => True) (increment cat 33) (rotation cat 33) :=
  controlled (by simp [Reg.interval])

def viaHelper (cat : Reg) (c t : ℕ) : LowGate :=
  LowGate.CNOT c t ;; increment cat t ;; LowGate.adj (.CNOT c t)

/-- The helper holds the copied control during the kick. Restoring it follows
from the actual inverse, not a clean-output hypothesis. -/
theorem copied (hc : c ∉ cat.qubits) (ht : t ∉ cat.qubits) (hne : c ≠ t) :
    OnGrad qs cat (fun b => RegEncoding.toNat (qubitReg t) b = 0) (viaHelper cat c t) (rotation cat c) := by
  intro b _ hb
  rw [Readout.toNat_qubitReg] at hb
  have hz : RegEncoding.bit t b = false := by simpa using hb
  let f (x : qs.Basis) := if RegEncoding.bit c x then flipB t x else x
  have ef : RegEncoding.bit t (f b) = RegEncoding.bit c b := by
    cases e : RegEncoding.bit c b <;> simp [f, e, hz]
  refine ⟨_, ?_, rotation_grad hc b⟩
  apply compute_kick (.CNOT c t) (increment cat t) f b
  · intro k _
    rw [evalL_CNOT_flip hne, RegEncoding.bit_writeNat_out _ _ _ _ hc]
    unfold f
    split
    · rw [show RegEncoding.writeNat cat k (flipB t b) = flipB t (RegEncoding.writeNat cat k b)
        from W1.Frame.writeNat_flipB ht k b]
    · rfl
  · rw [increment_grad ht, ef]

end Shor.VE2.Native.Borrowed
