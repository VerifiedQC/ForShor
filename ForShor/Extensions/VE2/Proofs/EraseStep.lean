/-
Provenance (VE-P19 promotion, lane ve2). `sf_runs/VE-P19/run1/lean/Final.lean`: route B v2 sketch-first run on
`wb-frozen-VE2f` at 8df77bd11, $2.11. check-final PASS 1/1, kernel-checked, axioms [propext, Classical.choice,
Quot.sound]. The sf-judge and both reference judges found it faithful; the transcript is clean. Claim C1:
`Setup.EraseStepClaim` (V3'), IF's measured bank erase with the phase-lookup `fixGate` = `†qroam ;; auxBank`, branch
by branch, over the clean predicate. Verbatim, except for the reference-name alias in `Shor.VE2.Reference`
(`packages/VE-P19/_judge/Reference.lean`) and the pinned `#guard_msgs` axiom check appended.
-/
import ForShor.Extensions.VE2.Setup
import ForShor.Extensions.VE2.Proofs.Erase
import ForShor.Extensions.VE2.Proofs.QROAM

open Shor Shor.W1 Shor.VE2 Shor.VE2.Leaf

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- The CleanClosure predicate of `EraseStepClaim`. -/
def sf_P (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.bank b = s.B (RegEncoding.toNat s.w.A b) ∧
    RegEncoding.toNat s.w.anc b = 0 ∧ RegEncoding.bit s.fq b = false

/-- Ancilla and helper clean. -/
def sf_Q (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.w.anc b = 0 ∧ RegEncoding.bit s.fq b = false

/-- N1a: address split. -/
theorem sf_N1_split (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (b : qs.Basis) :
    RegEncoding.toNat s.w.A b =
      RegEncoding.toNat s.Alo b + 2 ^ s.Alo.width * RegEncoding.toNat s.Ahi b := by
  have hw : s.w.A.width = s.Alo.width + s.Ahi.width := by
    unfold Reg.width; rw [s.A_split]; simp
  have hlo := RegEncoding.toNat_lt_ASize s.Alo b
  have hhi := RegEncoding.toNat_lt_ASize s.Ahi b
  have hA := RegEncoding.toNat_lt_ASize s.w.A b
  simp only [ASize, regSize] at hlo hhi hA
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm, Nat.testBit_two_pow_mul_add _ hlo]
  by_cases hi : i < s.w.A.width
  · have h1 := RegEncoding.bit_eq_testBit_toNat s.w.A b ⟨i, hi⟩
    rw [← h1]
    have hget : s.w.A.get ⟨i, hi⟩ = s.w.A.qubits[i]'hi := rfl
    erw [hget]
    split_ifs with hik
    · have h2 := RegEncoding.bit_eq_testBit_toNat s.Alo b ⟨i, hik⟩
      rw [← h2]
      have hget2 : s.Alo.get ⟨i, hik⟩ = s.Alo.qubits[i]'hik := rfl
      erw [hget2]
      congr 1
      simp only [s.A_split]
      rw [List.getElem_append_left hik]
    · have hi2 : i - s.Alo.width < s.Ahi.width := by omega
      have h2 := RegEncoding.bit_eq_testBit_toNat s.Ahi b ⟨i - s.Alo.width, hi2⟩
      rw [← h2]
      have hget2 : s.Ahi.get ⟨i - s.Alo.width, hi2⟩ = s.Ahi.qubits[i - s.Alo.width]'hi2 := rfl
      erw [hget2]
      congr 1
      simp only [s.A_split]
      rw [List.getElem_append_right (by show s.Alo.width ≤ i; omega)]
      rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    split_ifs with hik
    · exact absurd (by omega) hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- N1b: width of the address. -/
theorem sf_N1_width : s.w.A.width = s.Alo.width + s.Ahi.width := by
  unfold Reg.width; rw [s.A_split]; simp

/-- N1c: junk match. -/
theorem sf_N1_junk (b : qs.Basis) :
    s.B (RegEncoding.toNat s.w.A b) =
      QROAM.qroamJunk s.Alo.width s.Wd s.w.Tj (RegEncoding.toNat s.Ahi b)
        (RegEncoding.toNat s.Alo b) := by
  have h := sf_N1_split s qs b
  have hlo := RegEncoding.toNat_lt_ASize s.Alo b
  simp only [ASize, regSize] at hlo
  unfold Setup.B bankJunk
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hlo, Nat.mod_eq_of_lt hlo]
  simp

/-- N2: the phase-lookup correction on clean kets. -/
theorem sf_N2_fix (z : Record) (b : qs.Basis) (hQ : s.sf_Q qs b) :
    qs.eval (s.fix z) (qs.ket b) =
      dotSign z (s.B (RegEncoding.toNat s.w.A b)) • qs.ket b := by
  obtain ⟨hanc, hfq⟩ := hQ
  set q := s.fq with hq
  have hqA : q ∉ s.w.A.qubits := s.fq_A
  have hqanc : q ∉ s.w.anc.qubits := s.fq_anc
  have hb : sf_setq q 0 b = b := by
    apply RegEncoding.basis_ext; intro p
    by_cases hp : p = q
    · subst hp; rw [sf_bit_setq_self _ _ (by norm_num)]; simp [hfq]
    · exact sf_bit_setq_ne hp _ _
  set b1 := sf_setq q 1 b with hb1
  have hb1bit : RegEncoding.bit q b1 = true := by
    rw [hb1, sf_bit_setq_self _ _ (by norm_num)]; simp
  have hAb1 : RegEncoding.toNat s.w.A b1 = RegEncoding.toNat s.w.A b :=
    Lookup.toNat_writeNat_disjoint (r := s.w.A) (L := qubitReg q)
      (by intro x hx hx'; simp [qubitReg, Reg.singleton] at hx'; subst hx'; exact hqA hx) 1 b
  have hancb1 : RegEncoding.toNat s.w.anc b1 = 0 := by
    rw [← hanc]
    exact Lookup.toNat_writeNat_disjoint (r := s.w.anc) (L := qubitReg q)
      (by intro x hx hx'; simp [qubitReg, Reg.singleton] at hx'; subst hx'; exact hqanc hx) 1 b
  have hdAL : s.w.A.qubits.Disjoint (qubitReg q).qubits := by
    intro x hx hx'; simp [qubitReg, Reg.singleton] at hx'; subst hx'; exact hqA hx
  have hdAanc : s.w.A.qubits.Disjoint s.w.anc.qubits := s.w.A_anc
  have hdLanc : (qubitReg q).qubits.Disjoint s.w.anc.qubits := by
    intro x hx hx'; simp [qubitReg, Reg.singleton] at hx; subst hx; exact hqanc hx'
  have hT : ∀ a < 2 ^ s.w.A.width,
      (fun v => if dotParity z (s.B v) then 1 else 0) a < ASize (qubitReg q) := by
    intro a _
    simp only [ASize, regSize, qubitReg, Reg.singleton, Reg.width]
    split_ifs <;> norm_num
  have hLook : ∀ c : qs.Basis, RegEncoding.toNat s.w.anc c = 0 →
      qs.eval (Lookup.lookupGate s.w.A (qubitReg q) s.w.anc
        (fun v => if dotParity z (s.B v) then 1 else 0)) (qs.ket c) =
      qs.ket (Lookup.xorWrite (qubitReg q)
        ((fun v => if dotParity z (s.B v) then 1 else 0) (RegEncoding.toNat s.w.A c)) c) :=
    fun c hc => Lookup.eval_lookupGate_ket _ _ _ _ hdAL hdAanc hdLanc s.w.anc_width hT c hc
  have hHb : qs.eval (Gate.H q) (qs.ket b) = sf_c • (qs.ket b + qs.ket b1) := by
    rw [HadamardSemantics.eval_H_ket, hfq]
    have : RegEncoding.writeNat (qubitReg q) 0 b = b := hb
    rw [this]; simp [sf_c, hb1, sf_setq]
  have hw : RegEncoding.writeNat (qubitReg q) 0 b1 = b :=
    (sf_setq_setq' q 0 1 b).trans hb
  have hw1 : RegEncoding.writeNat (qubitReg q) 1 b1 = b1 := sf_setq_setq' q 1 1 b
  have hHb1 : qs.eval (Gate.H q) (qs.ket b1) = sf_c • (qs.ket b + (-1 : ℂ) • qs.ket b1) := by
    rw [HadamardSemantics.eval_H_ket, hb1bit, hw, hw1]; simp [sf_c]
  have hw1' : RegEncoding.writeNat (qubitReg q) 1 b = b1 := rfl
  have hXb : qs.eval (Gate.X q) (qs.ket b) = qs.ket b1 := by
    rw [PauliXSemantics.eval_X_ket, hfq]; simp [hb1, sf_setq]
  have hXb1 : qs.eval (Gate.X q) (qs.ket b1) = qs.ket b := by
    rw [PauliXSemantics.eval_X_ket, hb1bit]; simpa using congrArg qs.ket hw
  have hcc : sf_c * sf_c = 1 / 2 := by
    have := sf_c_pow 2
    rw [sq] at this
    rw [this]
    have h2 : Real.sqrt ((2:ℝ) ^ 2) = 2 := by
      rw [Real.sqrt_sq (by norm_num)]
    push_cast; rw [h2]; norm_num
  have hq0 : RegEncoding.toNat (qubitReg q) b = 0 := by
    rw [sf_toNat_qubitReg, hfq]; simp
  have hq1 : RegEncoding.toNat (qubitReg q) b1 = 1 := by
    rw [sf_toNat_qubitReg, hb1bit]; simp
  unfold Setup.fix fixGate
  simp only [QSemantics.eval_seq]
  rw [hXb, hHb1]
  simp only [QSemantics.eval_smul, QSemantics.eval_add]
  rw [hLook b hanc, hLook b1 hancb1, hAb1]
  simp only [dotSign]
  have hXH0 : qs.eval (Gate.X s.fq) (qs.eval (Gate.H s.fq) (qs.ket b)) =
      sf_c • (qs.ket b1 + qs.ket b) := by
    rw [hHb]; simp only [QSemantics.eval_smul, QSemantics.eval_add]; rw [hXb, hXb1]
  have hXH1 : qs.eval (Gate.X s.fq) (qs.eval (Gate.H s.fq) (qs.ket b1)) =
      sf_c • (qs.ket b1 + (-1 : ℂ) • qs.ket b) := by
    rw [hHb1]; simp only [QSemantics.eval_smul, QSemantics.eval_add]; rw [hXb, hXb1]
  by_cases ht : dotParity z (s.B (RegEncoding.toNat s.w.A b)) = true
  · simp only [ht, ite_true, Lookup.xorWrite, hq0, hq1, Nat.zero_xor, Nat.xor_self]
    rw [hw1', hw, hXH0, hXH1]
    match_scalars <;>
      first | ring1 | linear_combination hcc | linear_combination (-1:ℂ) * hcc |
        linear_combination 2 * hcc | linear_combination (-2:ℂ) * hcc
  · simp only [ht, Bool.false_eq_true, ite_false, Lookup.xorWrite, hq0, hq1, Nat.xor_zero]
    rw [show RegEncoding.writeNat (qubitReg q) 0 b = b from hb, hw1, hXH0, hXH1]
    match_scalars <;>
      first | ring1 | linear_combination hcc | linear_combination (-1:ℂ) * hcc |
        linear_combination 2 * hcc

/-- N3a: uncompute on `P` kets. -/
theorem sf_N3_adj (b : qs.Basis) (hP : s.sf_P qs b) :
    qs.eval (Gate.adj s.qroamG) (qs.ket b) =
      qs.ket (RegEncoding.writeNat s.bank 0 b) := by
  obtain ⟨h1, h2, h3⟩ := hP
  have hAhiA : ∀ x, x ∈ s.Ahi.qubits → x ∈ s.w.A.qubits := fun x hx => by
    rw [s.A_split]; exact List.mem_append_right _ hx
  have hAloA : ∀ x, x ∈ s.Alo.qubits → x ∈ s.w.A.qubits := fun x hx => by
    rw [s.A_split]; exact List.mem_append_left _ hx
  have hb0 : RegEncoding.toNat s.bank (RegEncoding.writeNat s.bank 0 b) = 0 :=
    RegEncoding.toNat_writeNat_of_lt _ _ _ (by simp [ASize])
  have hanc0 : RegEncoding.toNat s.w.anc (RegEncoding.writeNat s.bank 0 b) = 0 := by
    rw [Lookup.toNat_writeNat_disjoint s.bank_anc.symm]; exact h2
  have hAhi0 : RegEncoding.toNat s.Ahi (RegEncoding.writeNat s.bank 0 b) =
      RegEncoding.toNat s.Ahi b :=
    Lookup.toNat_writeNat_disjoint (fun x hx hxb => s.bank_A hxb (hAhiA x hx)) _ _
  have hAlo0 : RegEncoding.toNat s.Alo (RegEncoding.writeNat s.bank 0 b) =
      RegEncoding.toNat s.Alo b :=
    Lookup.toNat_writeNat_disjoint (fun x hx hxb => s.bank_A hxb (hAloA x hx)) _ _
  have hwid := sf_N1_width s
  have hT : ∀ v, s.w.Tj v < 2 ^ s.Wd := fun v => by
    have := s.w.Tj_ASize v
    simpa [ASize, regSize] using this
  have key := Shor.VE2.Reference.ve_p5_main qs s.Ahi s.Alo s.bank s.w.anc s.Wd s.w.Tj
    s.Alo_Ahi.symm (fun x hx hxb => s.bank_A hxb (hAhiA x hx))
    (fun x hx hxa => s.w.A_anc (hAhiA x hx) hxa)
    (fun x hx hxb => s.bank_A hxb (hAloA x hx))
    (fun x hx hxa => s.w.A_anc (hAloA x hx) hxa)
    s.bank_anc s.bank_width (by have := s.w.anc_width; omega) hT
    (RegEncoding.writeNat s.bank 0 b) hb0 hanc0
  rw [hAhi0, hAlo0, ← sf_N1_junk s qs b, h1.symm] at key
  have hlt : RegEncoding.toNat s.bank b < ASize s.bank := RegEncoding.toNat_lt_ASize _ _
  have hback : RegEncoding.writeNat s.bank (RegEncoding.toNat s.bank b)
      (RegEncoding.writeNat s.bank 0 b) = b := by
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ s.bank.qubits
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
      have hi : i.1 < regSize s.bank := i.2
      have e1 := RegEncoding.bit_eq_testBit_toNat s.bank b ⟨i.1, hi⟩
      have e2 := RegEncoding.bit_eq_testBit_toNat s.bank
        (RegEncoding.writeNat s.bank (RegEncoding.toNat s.bank b)
          (RegEncoding.writeNat s.bank 0 b)) ⟨i.1, hi⟩
      rw [RegEncoding.toNat_writeNat_of_lt _ _ _ hlt] at e2
      exact e2.trans e1.symm
    · exact RegEncoding.bit_writeNat_out _ _ _ _ hq |>.trans
        (RegEncoding.bit_writeNat_out _ _ _ _ hq)
  rw [hback] at key
  have key2 : qs.eval s.qroamG (qs.ket (RegEncoding.writeNat s.bank 0 b)) = qs.ket b := key
  rw [← key2]
  exact GateSemanticsCore.eval_adj_apply (qs := qs) _ _

/-- N3b: the cleared ket is clean. -/
theorem sf_N3_clean (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (b : qs.Basis) (hP : s.sf_P qs b) :
    s.sf_Q qs (RegEncoding.writeNat s.bank 0 b) ∧
      RegEncoding.toNat s.w.A (RegEncoding.writeNat s.bank 0 b) = RegEncoding.toNat s.w.A b := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Lookup.toNat_writeNat_disjoint s.bank_anc.symm]; exact h2
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ s.fq_bank]; exact h3
  · exact Lookup.toNat_writeNat_disjoint s.bank_A.symm _ _

/-- N4: ket-level erase equation. -/
theorem sf_ket_caseP (b : qs.Basis) (hP : s.sf_P qs b) (z : Record) (hz : z.length = s.bank.width) :
    qs.eval (s.fix z) (sf_Mchain s.bank.qubits z (qs.eval (H_reg s.bank) (qs.ket b))) =
        sf_c ^ s.bank.width • qs.eval (Gate.adj s.qroamG) (qs.ket b) ∧
      sf_Mchain s.bank.qubits z (qs.eval (H_reg s.bank) (qs.eval (Gate.adj s.qroamG) (qs.ket b))) =
        sf_c ^ s.bank.width • qs.eval (Gate.adj s.qroamG) (qs.ket b) := by
  obtain ⟨hQ0, hA0⟩ := sf_N3_clean s qs b hP
  have hl : s.bank.qubits.Nodup := s.bank.nodup
  have hz' : z.length = s.bank.qubits.length := hz
  have hHK : ∀ c : qs.Basis, qs.eval (H_reg s.bank) (qs.ket c) = sf_HS s.bank.qubits.reverse c := by
    intro c
    have := sf_HK (qs := qs) s.bank.qubits.reverse c
    rw [List.reverse_reverse] at this
    rw [sf_H_reg_eq]; exact this
  rw [sf_N3_adj s qs b hP]
  constructor
  · rw [hHK, sf_chain hl z hz' b]
    have hσ : sf_sigma s.bank.qubits z b = dotSign z (s.B (RegEncoding.toNat s.w.A b)) := by
      rw [← hP.1]
      exact sf_sigma_eq_dotSign s.bank.qubits z hz' b _ (fun i h => sf_bit_qubits_get s.bank b i h)
    rw [hσ, sf_clrL_eq_writeNat, QSemantics.eval_smul, sf_N2_fix s qs z _ hQ0, hA0]
    rw [smul_smul, mul_assoc, sf_dotSign_mul_self]
    simp [Reg.width]
  · set b0 := RegEncoding.writeNat s.bank 0 b with hb0
    rw [hHK, sf_chain hl z hz' b0]
    have hσ : sf_sigma s.bank.qubits z b0 = dotSign z 0 := by
      apply sf_sigma_eq_dotSign s.bank.qubits z hz' b0 0
      intro i h
      rw [sf_bit_qubits_get s.bank b0 i h, hb0,
        RegEncoding.toNat_writeNat_of_lt s.bank 0 b (by simp [ASize])]
    have h0 : dotSign z 0 = 1 := by simp [dotSign, dotParity]
    have hc : sf_clrL s.bank.qubits b0 = b0 := by
      rw [sf_clrL_eq_writeNat, hb0]
      apply RegEncoding.basis_ext
      intro q
      by_cases hq : q ∈ s.bank.qubits
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
        rw [sf_bit_qubits_get s.bank _ i hi,
          RegEncoding.toNat_writeNat_of_lt s.bank 0 _ (by simp [ASize]),
          sf_bit_qubits_get s.bank _ i hi,
          RegEncoding.toNat_writeNat_of_lt s.bank 0 b (by simp [ASize])]
      · rw [RegEncoding.bit_writeNat_out _ _ _ _ hq, RegEncoding.bit_writeNat_out _ _ _ _ hq]
    rw [hσ, h0, hc]
    simp [Reg.width]

/-- N5: linear extension. -/
theorem sf_N5_closure (z : Record) (hz : z.length = s.bank.width) (φ : qs.State)
    (hφ : CleanClosure (s.sf_P qs) φ) :
    qs.eval (s.fix z) (sf_Mchain s.bank.qubits z (qs.eval (H_reg s.bank) φ)) =
        sf_c ^ s.bank.width • qs.eval (Gate.adj s.qroamG) φ ∧
      sf_Mchain s.bank.qubits z (qs.eval (H_reg s.bank) (qs.eval (Gate.adj s.qroamG) φ)) =
        sf_c ^ s.bank.width • qs.eval (Gate.adj s.qroamG) φ := by
  induction hφ with
  | zero =>
    simp [sf_Mchain_zero]
  | ket b h => exact s.sf_ket_caseP qs b h z hz
  | add hψ hχ ihψ ihχ =>
    rw [QSemantics.eval_add, sf_Mchain_add, QSemantics.eval_add, QSemantics.eval_add,
      QSemantics.eval_add, sf_Mchain_add, ihψ.1, ihψ.2, ihχ.1, ihχ.2]
    exact ⟨(smul_add _ _ _).symm, (smul_add _ _ _).symm⟩
  | smul a hψ ih =>
    rw [QSemantics.eval_smul, sf_Mchain_smul, QSemantics.eval_smul, QSemantics.eval_smul,
      QSemantics.eval_smul, sf_Mchain_smul, ih.1, ih.2, smul_comm]
    exact ⟨rfl, rfl⟩

end Setup

/-- N6 (C1): the erase step claim. -/
theorem sf_C1 {η : ℝ} (s : Shor.VE2.Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] : s.EraseStepClaim qs := by
  intro k ψ hψ hclean
  funext r'
  by_cases hlen : r'.length = k + s.bank.width
  · have hr : (r'.take k).length = k := by simp; omega
    have hz : (r'.drop k).length = s.bank.width := by simp; omega
    have e : r' = r'.take k ++ r'.drop k := (List.take_append_drop k r').symm
    generalize r'.take k = r at hr e
    generalize r'.drop k = z at hz e
    subst e
    have hz' : z.length = s.bank.qubits.length := hz
    have h5 := Shor.VE2.Setup.sf_N5_closure s qs z hz (ψ r) (hclean r)
    have hL := Shor.VE2.sf_eval_measureList (qs := qs) s.bank.qubits
      ((MGateX.unitary (H_reg s.bank)).eval ψ) r z hz'
    have hR := Shor.VE2.sf_eval_measureList (qs := qs) s.bank.qubits
      ((MGateX.unitary (H_reg s.bank)).eval ((MGateX.unitary (Gate.adj s.qroamG)).eval ψ)) r z hz'
    try simp only [MGateX.eval] at hL
    try simp only [MGateX.eval] at hR
    simp only [Shor.VE2.eraseX, MGateX.eval]
    rw [Shor.VE2.evalL_lowC s.L_adm, Shor.VE2.sf_lastBits_append _ r z hz]
    simp only [Shor.VE2.auxBank, MGateX.eval]
    rw [hR, hL]
    exact h5.1.trans h5.2.symm
  · have h1 := Shor.VE2.eval_support (Shor.VE2.eraseX s.L s.bank s.fix (Shor.VE2.classical_fixGate _ _ _ _)) hψ r'
      (by
        have := Shor.VE2.numMeas_eraseX s.L s.bank s.fix (Shor.VE2.classical_fixGate _ _ _ _)
        rw [this]; exact hlen)
    have h2 := Shor.VE2.eval_support (MGateX.seq (.unitary (Gate.adj s.qroamG)) (Shor.VE2.auxBank s.bank)) hψ r'
      (by
        simp only [MGateX.numMeas, Shor.VE2.auxBank, Shor.VE2.numMeas_measureList, Nat.zero_add]
        simpa [Reg.width] using hlen)
    rw [h1, h2]

end Shor.VE2

namespace Shor.VE2.Reference

open Shor Shor.VE2

/-- Reference-name alias (`packages/VE-P19/_judge/Reference.lean`). -/
theorem ve_p19_main {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : s.EraseStepClaim qs :=
  Shor.VE2.sf_C1 s qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p19_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p19_main
