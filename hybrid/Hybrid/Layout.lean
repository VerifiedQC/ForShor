import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf

namespace Hybrid
open Shor

/-- Physical views and scalar controls, with one global freshness witness. -/
structure Layout where
  lowWork : Reg
  highWork : Reg
  data : Reg
  top : ℕ
  helper : ℕ
  flag : ℕ
  distinct : (flag :: top :: helper :: (lowWork.qubits ++ highWork.qubits ++ data.qubits)).Nodup

namespace Layout

theorem geometry (l : Layout) :
    l.flag ≠ l.top ∧ l.flag ≠ l.helper ∧ l.flag ∉ l.lowWork.qubits ∧
    l.flag ∉ l.highWork.qubits ∧ l.flag ∉ l.data.qubits ∧
    l.top ≠ l.helper ∧ l.top ∉ l.lowWork.qubits ∧ l.top ∉ l.highWork.qubits ∧
    l.top ∉ l.data.qubits ∧ l.helper ∉ l.lowWork.qubits ∧
    l.helper ∉ l.highWork.qubits ∧ l.helper ∉ l.data.qubits ∧
    Disjoint l.lowWork l.highWork ∧ Disjoint l.lowWork l.data ∧
    Disjoint l.highWork l.data := by
  have h := l.distinct
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or, List.nodup_append] at h
  obtain ⟨⟨hft, hfh, ⟨hfl, hfhi⟩, hfd⟩, ⟨hth, ⟨htl, hthi⟩, htd⟩, ⟨⟨hhl, hhhi⟩, hhd⟩, ⟨-, -, hlh⟩, -, hd⟩ := h
  refine ⟨hft, hfh, hfl, hfhi, hfd, hth, htl, hthi, htd, hhl, hhhi, hhd, ?_, ?_, ?_⟩
  · intro q hq hq'
    exact hlh q hq q hq' rfl
  · intro q hq hq'
    exact hd q (Or.inl hq) q hq' rfl
  · intro q hq hq'
    exact hd q (Or.inr hq) q hq' rfl

theorem flag_ne_top (l : Layout) : l.flag ≠ l.top := l.geometry.1
theorem flag_ne_helper (l : Layout) : l.flag ≠ l.helper := l.geometry.2.1
theorem flag_not_low (l : Layout) : l.flag ∉ l.lowWork.qubits := l.geometry.2.2.1
theorem flag_not_high (l : Layout) : l.flag ∉ l.highWork.qubits := l.geometry.2.2.2.1
theorem flag_not_data (l : Layout) : l.flag ∉ l.data.qubits := l.geometry.2.2.2.2.1
theorem top_ne_helper (l : Layout) : l.top ≠ l.helper := l.geometry.2.2.2.2.2.1
theorem top_not_low (l : Layout) : l.top ∉ l.lowWork.qubits := l.geometry.2.2.2.2.2.2.1
theorem top_not_high (l : Layout) : l.top ∉ l.highWork.qubits := l.geometry.2.2.2.2.2.2.2.1
theorem top_not_data (l : Layout) : l.top ∉ l.data.qubits := l.geometry.2.2.2.2.2.2.2.2.1
theorem helper_not_low (l : Layout) : l.helper ∉ l.lowWork.qubits := l.geometry.2.2.2.2.2.2.2.2.2.1
theorem helper_not_high (l : Layout) : l.helper ∉ l.highWork.qubits := l.geometry.2.2.2.2.2.2.2.2.2.2.1
theorem helper_not_data (l : Layout) : l.helper ∉ l.data.qubits := l.geometry.2.2.2.2.2.2.2.2.2.2.2.1
theorem low_high (l : Layout) : Disjoint l.lowWork l.highWork := l.geometry.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem low_data (l : Layout) : Disjoint l.lowWork l.data := l.geometry.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem high_data (l : Layout) : Disjoint l.highWork l.data := l.geometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def accum (l : Layout) : Reg := Reg.append l.data (qubitReg l.helper) (by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hs
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hs
  subst q
  exact l.helper_not_data hq)
def fullData (l : Layout) : Reg := Reg.append l.data (qubitReg l.top) (by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hs
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hs
  subst q
  exact l.top_not_data hq)
def work (l : Layout) : Reg := Reg.append l.lowWork l.highWork l.low_high

theorem low_accum (l : Layout) : Disjoint l.lowWork l.accum := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hm
  simp only [accum, Reg.append, qubitReg, Reg.singleton, List.mem_append, List.mem_singleton] at hm
  rcases hm with hd | rfl
  · exact (List.disjoint_left.mp l.low_data) hq hd
  · exact l.helper_not_low hq
theorem high_accum (l : Layout) : Disjoint l.highWork l.accum := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hm
  simp only [accum, Reg.append, qubitReg, Reg.singleton, List.mem_append, List.mem_singleton] at hm
  rcases hm with hd | rfl
  · exact (List.disjoint_left.mp l.high_data) hq hd
  · exact l.helper_not_high hq

@[simp] theorem accum_qubits (l : Layout) : l.accum.qubits = l.data.qubits ++ [l.helper] := rfl
@[simp] theorem fullData_qubits (l : Layout) : l.fullData.qubits = l.data.qubits ++ [l.top] := rfl
@[simp] theorem work_qubits (l : Layout) : l.work.qubits = l.lowWork.qubits ++ l.highWork.qubits := rfl

variable {Basis : Type*} [RegEncoding Basis]

theorem read_accum (l : Layout) (b : Basis) :
    RegEncoding.toNat l.accum b = RegEncoding.toNat l.data b +
      ASize l.data * (RegEncoding.bit l.helper b).toNat := by
  rw [accum, RegEncoding.toNat_append, LowerGateClass.toNat_qubitReg_eq_bit]

theorem read_fullData (l : Layout) (b : Basis) :
    RegEncoding.toNat l.fullData b = RegEncoding.toNat l.data b +
      ASize l.data * (RegEncoding.bit l.top b).toNat := by
  rw [fullData, RegEncoding.toNat_append, LowerGateClass.toNat_qubitReg_eq_bit]

theorem read_work (l : Layout) (b : Basis) :
    RegEncoding.toNat l.work b = RegEncoding.toNat l.lowWork b +
      ASize l.lowWork * RegEncoding.toNat l.highWork b := by
  exact RegEncoding.toNat_append _ _ _ _

theorem asize_accum (l : Layout) : ASize l.accum = 2 * ASize l.data := by
  simp [ASize, regSize, Reg.width, accum, Reg.append, qubitReg, Reg.singleton, pow_succ]
  omega

theorem asize_work (l : Layout) : ASize l.work = ASize l.lowWork * ASize l.highWork := by
  simp [ASize, regSize, Reg.width, work, Reg.append, pow_add]

theorem helper_of_read_accum (l : Layout) (b : Basis) :
    RegEncoding.bit l.helper b = decide (ASize l.data ≤ RegEncoding.toNat l.accum b) := by
  rw [read_accum]
  have h := RegEncoding.toNat_lt_ASize l.data b
  cases he : RegEncoding.bit l.helper b <;> simp
  omega

theorem flag_write_low (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.bit l.flag (RegEncoding.writeNat l.lowWork n b) = RegEncoding.bit l.flag b :=
  RegEncoding.bit_writeNat_out _ _ _ _ l.flag_not_low

theorem top_write_low (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.bit l.top (RegEncoding.writeNat l.lowWork n b) = RegEncoding.bit l.top b :=
  RegEncoding.bit_writeNat_out _ _ _ _ l.top_not_low

theorem flag_write_accum (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.bit l.flag (RegEncoding.writeNat l.accum n b) = RegEncoding.bit l.flag b := by
  apply RegEncoding.bit_writeNat_out
  simp [l.flag_not_data, l.flag_ne_helper]

theorem top_write_accum (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.bit l.top (RegEncoding.writeNat l.accum n b) = RegEncoding.bit l.top b := by
  apply RegEncoding.bit_writeNat_out
  simp [l.top_not_data, l.top_ne_helper]

theorem read_high_write_low (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.toNat l.highWork (RegEncoding.writeNat l.lowWork n b) =
      RegEncoding.toNat l.highWork b :=
  RegEncoding.toNat_right_write_left l.lowWork l.highWork l.low_high b n

theorem read_high_write_accum (l : Layout) (n : ℕ) (b : Basis) :
    RegEncoding.toNat l.highWork (RegEncoding.writeNat l.accum n b) =
      RegEncoding.toNat l.highWork b :=
  RegEncoding.toNat_left_write_right l.highWork l.accum l.high_accum b n

#print axioms read_accum
#print axioms helper_of_read_accum
#print axioms read_high_write_accum

end Layout
end Hybrid
