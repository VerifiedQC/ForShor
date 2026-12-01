import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Simulates
import ForShor.ShorVerification.ElemGate.Unitary
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Recursion.Recursion

/-!
# Simulation of the gates the two languages share

`Simulates.of_perm` covers every gate that permutes the basis and leaves the pool's bits alone; `X`, `CNOT` and
`Toffoli` are instances. `Phase` and `H` are done on kets directly.
-/

namespace Shor

open RegEncoding

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs]
variable {pool : Reg}

/-- Writing one qubit outside `pool` keeps the bits of `pool`. -/
theorem bit_writeNat_qubitReg_of_mem {Basis : Type*} [RegEncoding Basis] {q : ℕ} (hq : q ∉ pool.qubits)
    (v : ℕ) (b : Basis) (p : ℕ) (hp : p ∈ pool.qubits) : bit p (writeNat (qubitReg q) v b) = bit p b :=
  bit_writeNat_out _ _ _ _ (by
    simp only [qubitReg, Reg.singleton, List.mem_singleton]
    rintro rfl
    exact hq hp)

namespace Simulates

/-- A gate that permutes the basis by `f`, with `f'` a right inverse, both keeping the bits of `pool`, is
simulated as soon as its circuit acts as `f` on the clean kets. -/
theorem of_perm {g : LowGate} (f f' : qs.Basis → qs.Basis)
    (hL : ∀ b, LowerGateClass.evalL g (qs.ket b) = qs.ket (f b))
    (hE : ∀ b, toNat pool b = 0 → ElemGateClass.evalE g.circuit (qs.ket b) = qs.ket (f b))
    (hinv : ∀ b, f (f' b) = b)
    (hf : ∀ b, ∀ p ∈ pool.qubits, bit p (f b) = bit p b)
    (hf' : ∀ b, ∀ p ∈ pool.qubits, bit p (f' b) = bit p b) : Simulates qs pool g :=
  of_ket (fun b hb => by rw [hE b hb, hL])
    (fun b hb => by rw [hL]; exact .ket _ (by rw [PTP.toNat_congr pool (hf b), hb]))
    (fun b hb => ⟨qs.ket (f' b), .ket _ (by rw [PTP.toNat_congr pool (hf' b), hb]), by rw [hL, hinv]⟩)

theorem X (q : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.X q).support) : Simulates qs pool (.X q) := by
  have hq : q ∉ pool.qubits := fun h => hdisj q h (by simp [LowGate.support])
  let f : qs.Basis → qs.Basis := fun b => writeNat (qubitReg q) (if bit q b then 0 else 1) b
  refine of_perm f f (LowerGateClass.evalL_X_ket q) (fun b _ => ElemGateClass.evalE_X_ket q b) (fun b => ?_)
    (fun b => bit_writeNat_qubitReg_of_mem hq _ b) (fun b => bit_writeNat_qubitReg_of_mem hq _ b)
  apply basis_ext
  intro p
  by_cases hp : p = q
  · subst hp
    cases h : bit p b <;> simp [f, h]
  · have hout : p ∉ (qubitReg q).qubits := by simpa [qubitReg, Reg.singleton] using hp
    simp only [f]
    rw [bit_writeNat_out _ _ _ _ hout, bit_writeNat_out _ _ _ _ hout]

theorem CNOT (c t : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.CNOT c t).support) :
    Simulates qs pool (.CNOT c t) := by
  have ht : ∀ p ∈ pool.qubits, p ≠ t := fun p hp h => hdisj p hp (by simp [LowGate.support, h])
  exact of_perm (cnotBasis c t) (cnotBasis c t) (LowerGateClass.evalL_CNOT_ket c t)
    (fun b _ => ElemGateClass.evalE_CNOT_ket c t b) (LowerGateClass.cnotBasis_involutive c t)
    (fun b p hp => LowerGateClass.bit_cnotBasis_of_ne_target c t p b (ht p hp))
    (fun b p hp => LowerGateClass.bit_cnotBasis_of_ne_target c t p b (ht p hp))

theorem Toffoli (c₁ c₂ t : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.Toffoli c₁ c₂ t).support) :
    Simulates qs pool (.Toffoli c₁ c₂ t) := by
  have ht : ∀ p ∈ pool.qubits, p ≠ t := fun p hp h => hdisj p hp (by simp [LowGate.support, h])
  exact of_perm (toffoliBasis c₁ c₂ t) (toffoliBasis c₁ c₂ t) (LowerGateClass.evalL_Toffoli_ket c₁ c₂ t)
    (fun b _ => ElemGateClass.evalE_Toffoli_ket c₁ c₂ t b) (LowerGateClass.toffoliBasis_involutive c₁ c₂ t)
    (fun b p hp => LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t p b (ht p hp))
    (fun b p hp => LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t p b (ht p hp))

theorem Phase (q : ℕ) (θ : Angle) (_hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.Phase q θ).support) :
    Simulates qs pool (.Phase q θ) := by
  refine of_ket (fun b _ => ?_) (fun b hb => ?_) (fun b hb => ?_)
  · show ElemGateClass.evalE (.Phase q θ) _ = _
    rw [ElemGateClass.evalE_Phase_ket, LowerGateClass.evalL_Phase_ket]
  · rw [LowerGateClass.evalL_Phase_ket]
    split
    · exact .smul _ (.ket b hb)
    · exact .ket b hb
  · by_cases h : bit q b
    · refine ⟨Complex.exp (-(((Angle.toReal θ : ℝ) : ℂ) * Complex.I)) • qs.ket b, .smul _ (.ket b hb), ?_⟩
      rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_Phase_ket]
      simp only [h, ↓reduceIte]
      rw [smul_smul, ← Complex.exp_add]
      simp
    · exact ⟨qs.ket b, .ket b hb, by rw [LowerGateClass.evalL_Phase_ket]; simp [h]⟩

theorem H (q : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.H q).support) : Simulates qs pool (.H q) := by
  have hq : q ∉ pool.qubits := fun h => hdisj q h (by simp [LowGate.support])
  have hclean : ∀ (v : ℕ) (b : qs.Basis), toNat pool b = 0 → toNat pool (writeNat (qubitReg q) v b) = 0 :=
    fun v b hb => by rw [PTP.toNat_congr pool (bit_writeNat_qubitReg_of_mem hq v b), hb]
  have hH : ∀ b : qs.Basis, toNat pool b = 0 → CleanOn qs pool (LowerGateClass.evalL (.H q) (qs.ket b)) := by
    intro b hb
    rw [LowerGateClass.evalL_H_ket]
    exact .smul _ (.add (.ket _ (hclean 0 b hb)) (.smul _ (.ket _ (hclean 1 b hb))))
  refine of_ket (fun b _ => ?_) hH (fun b hb => ⟨_, hH b hb, ?_⟩)
  · show ElemGateClass.evalE (.H q) _ = _
    rw [ElemGateClass.evalE_H_ket, LowerGateClass.evalL_H_ket]
  · have ha : ((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2 = 1 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; rw [h0] at h2; norm_num at h2
      field_simp
      linear_combination -h2
    have h00 := writeNat_overwrite_same_reg (qubitReg q) 0 0 b
    have h10 := writeNat_overwrite_same_reg (qubitReg q) 1 0 b
    have h01 := writeNat_overwrite_same_reg (qubitReg q) 0 1 b
    have h11 := writeNat_overwrite_same_reg (qubitReg q) 1 1 b
    have hself := writeNat_qubitReg_self q b
    rw [LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      LowerGateClass.evalL_smul, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_H_ket, h00, h10, h01, h11]
    simp only [LowerGateClass.bit_writeNat_qubitReg_zero, LowerGateClass.bit_writeNat_qubitReg_one]
    cases h : bit q b
    · rw [h] at hself
      simp only [Bool.false_eq_true, ite_false] at hself ⊢
      rw [show qs.ket b = qs.ket (writeNat (qubitReg q) 0 b) from by rw [hself]]
      simp only [↓reduceIte]
      trans (((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2) • qs.ket (writeNat (qubitReg q) 0 b)
      · module
      · rw [ha, one_smul]
    · rw [h] at hself
      simp only [ite_true] at hself ⊢
      rw [show qs.ket b = qs.ket (writeNat (qubitReg q) 1 b) from by rw [hself]]
      simp only [↓reduceIte, Bool.false_eq_true]
      trans (((1 / Real.sqrt (2 : ℝ) : ℂ) * (1 / Real.sqrt (2 : ℝ) : ℂ)) * 2) • qs.ket (writeNat (qubitReg q) 1 b)
      · module
      · rw [ha, one_smul]

end Simulates
end Shor
