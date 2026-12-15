/-
Provenance (VE-2, VE-P23 C1 by hand): the in-place register reversal `revGate` reads the register and writes it
reversed. A SWAP network of CNOT triples; bit-level induction over the swaps.
-/
import ForShor.Extensions.VE2.Relabel
import ForShor.Extensions.VE2.Proofs.QROAM
import ForShor.Extensions.VE2.Proofs.GradQFT

/-! # `RevGateClaim`, proved -/

open Shor Shor.W1

namespace Shor.VE2

section Bits

variable {Basis : Type _} [RegEncoding Basis]

/-- The basis map of `swapG a c`. -/
def swapB (a c : ℕ) (b : Basis) : Basis := cnotBasis a c (cnotBasis c a (cnotBasis a c b))

theorem bit_swapB {a c : ℕ} (hac : a ≠ c) (p : ℕ) (b : Basis) :
    RegEncoding.bit p (swapB a c b) =
      if p = a then RegEncoding.bit c b else if p = c then RegEncoding.bit a b else RegEncoding.bit p b := by
  have hca : c ≠ a := fun h => hac h.symm
  unfold swapB
  by_cases hpa : p = a
  · subst hpa
    rw [ite_eq_left rfl, sf_bit_cnotBasis_ctrl, sf_bit_cnotBasis_target _ _ _ hca, sf_bit_cnotBasis_ctrl,
      sf_bit_cnotBasis_target _ _ _ hac]
    cases RegEncoding.bit p b <;> cases RegEncoding.bit c b <;> rfl
  · rw [ite_eq_right hpa]
    by_cases hpc : p = c
    · subst hpc
      rw [ite_eq_left rfl, sf_bit_cnotBasis_target _ _ _ hac, sf_bit_cnotBasis_of_ne_target _ _ _ _ hpa,
        sf_bit_cnotBasis_target _ _ _ hca, sf_bit_cnotBasis_ctrl, sf_bit_cnotBasis_target _ _ _ hac]
      cases RegEncoding.bit a b <;> cases RegEncoding.bit p b <;> rfl
    · rw [ite_eq_right hpc, sf_bit_cnotBasis_of_ne_target _ _ _ _ hpc, sf_bit_cnotBasis_of_ne_target _ _ _ _ hpa,
        sf_bit_cnotBasis_of_ne_target _ _ _ _ hpc]

/-- The basis map of `revGate r`. -/
def revB (r : Reg) (k : ℕ) (b : Basis) : Basis :=
  (List.range k).foldl (fun s i => swapB (Lookup.qAt r i) (Lookup.qAt r (r.width - 1 - i)) s) b

theorem revB_succ (r : Reg) (k : ℕ) (b : Basis) :
    revB r (k + 1) b = swapB (Lookup.qAt r k) (Lookup.qAt r (r.width - 1 - k)) (revB r k b) := by
  simp [revB, List.range_succ, List.foldl_append]

theorem bit_revB_out (r : Reg) (b : Basis) {p : ℕ} (hp : p ∉ r.qubits) :
    ∀ k, k ≤ r.width / 2 → RegEncoding.bit p (revB r k b) = RegEncoding.bit p b := by
  intro k
  induction k with
  | zero => intro _; simp [revB]
  | succ k ih =>
    intro hk
    have hk1 : k < r.width := by omega
    have hk2 : r.width - 1 - k < r.width := by omega
    have hne : Lookup.qAt r k ≠ Lookup.qAt r (r.width - 1 - k) :=
      fun h => by have := Lookup.qAt_inj r hk1 hk2 h; omega
    rw [revB_succ, bit_swapB hne, ite_eq_right (fun h : p = Lookup.qAt r k => hp (h ▸ Lookup.qAt_mem r hk1)),
      ite_eq_right (fun h : p = Lookup.qAt r (r.width - 1 - k) => hp (h ▸ Lookup.qAt_mem r hk2)), ih (by omega)]

theorem bit_revB_in (r : Reg) (b : Basis) :
    ∀ k, k ≤ r.width / 2 → ∀ j < r.width,
      RegEncoding.bit (Lookup.qAt r j) (revB r k b) =
        if j < k ∨ r.width - 1 - j < k then RegEncoding.bit (Lookup.qAt r (r.width - 1 - j)) b
        else RegEncoding.bit (Lookup.qAt r j) b := by
  intro k
  induction k with
  | zero => intro _ j _; simp [revB]
  | succ k ih =>
    intro hk j hj
    have hk1 : k < r.width := by omega
    have hk2 : r.width - 1 - k < r.width := by omega
    have hne : Lookup.qAt r k ≠ Lookup.qAt r (r.width - 1 - k) :=
      fun h => by have := Lookup.qAt_inj r hk1 hk2 h; omega
    rw [revB_succ, bit_swapB hne]
    by_cases h1 : j = k
    · subst h1
      rw [ite_eq_left rfl, ih (by omega) _ hk2, ite_eq_right (by omega), ite_eq_left (Or.inl (Nat.lt_succ_self _))]
    · by_cases h2 : j = r.width - 1 - k
      · subst h2
        rw [ite_eq_right (fun h => h1 (Lookup.qAt_inj r hj hk1 h)), ite_eq_left rfl, ih (by omega) _ hk1,
          ite_eq_right (by omega), ite_eq_left (Or.inr (by omega)), show r.width - 1 - (r.width - 1 - k) = k by omega]
      · rw [ite_eq_right (fun h => h1 (Lookup.qAt_inj r hj hk1 h)), ite_eq_right (fun h => h2 (Lookup.qAt_inj r hj hk2 h)),
          ih (by omega) _ hj]
        have : (j < k ∨ r.width - 1 - j < k) ↔ (j < k + 1 ∨ r.width - 1 - j < k + 1) := by omega
        simp only [this]

theorem qAt_revReg (r : Reg) {i : ℕ} (hi : i < r.width) :
    Lookup.qAt (GradQFT.revReg r) i = Lookup.qAt r (r.width - 1 - i) := by
  have hi' : i < r.qubits.length := hi
  have hj : r.width - 1 - i < r.qubits.length := by unfold Reg.width at *; omega
  simp only [Lookup.qAt, GradQFT.revReg, List.getD_eq_getElem?_getD, List.getElem?_reverse hi']
  rfl

theorem width_revReg (r : Reg) : (GradQFT.revReg r).width = r.width := by
  simp only [GradQFT.revReg, Reg.width, List.length_reverse]

theorem revB_eq (r : Reg) (b : Basis) :
    revB r (r.width / 2) b = RegEncoding.writeNat (GradQFT.revReg r) (RegEncoding.toNat r b) b := by
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have hj' : r.width - 1 - j < r.width := by omega
    have hL : RegEncoding.bit (Lookup.qAt r j) (revB r (r.width / 2) b) =
        RegEncoding.bit (Lookup.qAt r (r.width - 1 - j)) b := by
      rw [bit_revB_in r b _ le_rfl j hj]
      split_ifs with h
      · rfl
      · have : j = r.width - 1 - j := by omega
        rw [← this]
    rw [hL]
    have hlt : RegEncoding.toNat r b < ASize (GradQFT.revReg r) := by
      have := RegEncoding.toNat_lt_ASize r b
      have hw : regSize (GradQFT.revReg r) = regSize r := width_revReg r
      unfold ASize at this ⊢
      rwa [hw]
    have hw : r.width - 1 - j < (GradQFT.revReg r).width := by rw [width_revReg]; exact hj'
    rw [show Lookup.qAt r j = Lookup.qAt (GradQFT.revReg r) (r.width - 1 - j) by
        rw [qAt_revReg r hj', show r.width - 1 - (r.width - 1 - j) = j by omega],
      Lookup.bit_qAt _ _ hw, RegEncoding.toNat_writeNat_of_lt _ _ _ hlt, ← Lookup.bit_qAt r b hj']
  · rw [bit_revB_out r b hq _ le_rfl, RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [GradQFT.revReg] using hq)]

end Bits

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_swapG_ket (a c : ℕ) (b : qs.Basis) : qs.eval (swapG a c) (qs.ket b) = qs.ket (swapB a c b) := by
  simp only [swapG, swapB, GateSemanticsCore.eval_seq, ClassicalReversibleSemantics.eval_CNOT_ket]

/-- **VE-P23 C1, by hand.** -/
theorem revGate_ket : RevGateClaim qs := by
  intro r b
  unfold revGate
  rw [QROAM.sf_eval_seqList_map_ket qs (List.range (r.width / 2))
    (fun i => swapG (Lookup.qAt r i) (Lookup.qAt r (r.width - 1 - i)))
    (fun i s => swapB (Lookup.qAt r i) (Lookup.qAt r (r.width - 1 - i)) s)
    (fun i _ s => eval_swapG_ket qs _ _ s) b]
  exact congrArg qs.ket (revB_eq r b)

theorem revReg_revReg (R : Reg) : GradQFT.revReg (GradQFT.revReg R) = R := by
  cases R; simp [GradQFT.revReg]

theorem writeNat_revReg_over (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (R : Reg) (y y' : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat R y (RegEncoding.writeNat (GradQFT.revReg R) y' b) = RegEncoding.writeNat R y b := by
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ R.qubits
  · exact RegEncoding.bit_writeNat_in _ _ _ _ _ hq
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ hq, RegEncoding.bit_writeNat_out _ _ _ _ hq,
      RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [GradQFT.revReg] using hq)]

theorem writeNat_revReg_over' (R : Reg) (y y' : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat (GradQFT.revReg R) y (RegEncoding.writeNat R y' b) =
      RegEncoding.writeNat (GradQFT.revReg R) y b := by
  have := writeNat_revReg_over qs (GradQFT.revReg R) y y' b
  rwa [revReg_revReg] at this

theorem writeNat_same (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (X : Reg) (y y' : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat X y (RegEncoding.writeNat X y' b) = RegEncoding.writeNat X y b := by
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ X.qubits
  · exact RegEncoding.bit_writeNat_in _ _ _ _ _ hq
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ hq, RegEncoding.bit_writeNat_out _ _ _ _ hq,
      RegEncoding.bit_writeNat_out _ _ _ _ hq]

theorem regSize_revReg (R : Reg) : regSize (GradQFT.revReg R) = R.width := width_revReg R

/-- **VE-P23 C2, by hand.** -/
theorem qftRevBuild : QFTRevBuildClaim qs := by
  intro R
  have hw : regSize (GradQFT.revReg R) = R.width := regSize_revReg R
  constructor
  · refine ⟨{ op := fun ψ => qs.eval (revGate (GradQFT.revReg R))
                (qs.eval (Gate.QFT (ExtReg.ofReg (GradQFT.revReg R))) ψ)
              op_add := fun ψ χ => by simp only [QSemantics.eval_add]
              op_smul := fun a ψ => by simp only [QSemantics.eval_smul]
              op_ket := fun b => ?_ }, fun ψ => rfl⟩
    show qs.eval (revGate (GradQFT.revReg R)) (qs.eval (Gate.QFT (ExtReg.ofReg (GradQFT.revReg R))) (qs.ket b)) = _
    rw [QFTSemantics.eval_QFT_ket]
    simp only [QSemantics.eval_smul, Frame.eval_sum]
    have hW : (ExtReg.ofReg (GradQFT.revReg R)).width = R.width := hw
    rw [Fin.sum_univ_eq_sum_range (fun y => qftPhase (2 ^ (ExtReg.ofReg (GradQFT.revReg R)).width)
          (ExtReg.toNat (ExtReg.ofReg (GradQFT.revReg R)) b) y •
          qs.eval (revGate (GradQFT.revReg R))
            (qs.ket (RegEncoding.writeNat (ExtReg.ofReg (GradQFT.revReg R)).active y b))),
      Fin.sum_univ_eq_sum_range (fun y => qftPhase (2 ^ R.width) (RegEncoding.toNat (GradQFT.revReg R) b) y •
          qs.ket (RegEncoding.writeNat R y b))]
    simp only [hW]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [revGate_ket qs, revReg_revReg]
    have hy' : y < ASize (GradQFT.revReg R) := by
      rw [Finset.mem_range] at hy; unfold ASize; rw [hw]; exact hy
    show _ • qs.ket (RegEncoding.writeNat R (RegEncoding.toNat (GradQFT.revReg R)
      (RegEncoding.writeNat (GradQFT.revReg R) y b)) (RegEncoding.writeNat (GradQFT.revReg R) y b)) = _
    rw [RegEncoding.toNat_writeNat_of_lt _ _ _ hy', writeNat_revReg_over]
    rfl
  · refine ⟨{ op := fun ψ => qs.eval (IQFT (ExtReg.ofReg (GradQFT.revReg R))) (qs.eval (revGate R) ψ)
              op_add := fun ψ χ => by simp only [QSemantics.eval_add]
              op_smul := fun a ψ => by simp only [QSemantics.eval_smul]
              op_ket := fun b => ?_ }, fun ψ => rfl⟩
    show qs.eval (IQFT (ExtReg.ofReg (GradQFT.revReg R))) (qs.eval (revGate R) (qs.ket b)) = _
    rw [revGate_ket qs, IQFT, QFTSemantics.eval_adj_QFT_ket]
    have hA : ASize (ExtReg.ofReg (GradQFT.revReg R)).active = 2 ^ R.width := by
      show 2 ^ regSize (GradQFT.revReg R) = _; rw [hw]
    have htn : ExtReg.toNat (ExtReg.ofReg (GradQFT.revReg R))
        (RegEncoding.writeNat (GradQFT.revReg R) (RegEncoding.toNat R b) b) = RegEncoding.toNat R b := by
      show RegEncoding.toNat (GradQFT.revReg R) _ = _
      refine RegEncoding.toNat_writeNat_of_lt _ _ _ ?_
      have := RegEncoding.toNat_lt_ASize R b
      unfold ASize at this ⊢; rw [hw]; exact this
    rw [Fin.sum_univ_eq_sum_range (fun y => star (qftPhase (ASize (ExtReg.ofReg (GradQFT.revReg R)).active)
          (ExtReg.toNat (ExtReg.ofReg (GradQFT.revReg R))
            (RegEncoding.writeNat (GradQFT.revReg R) (RegEncoding.toNat R b) b)) y) •
          qs.ket (RegEncoding.writeNat (ExtReg.ofReg (GradQFT.revReg R)).active y
            (RegEncoding.writeNat (GradQFT.revReg R) (RegEncoding.toNat R b) b))),
      Fin.sum_univ_eq_sum_range (fun x => (starRingEnd ℂ) (qftPhase (2 ^ R.width) x (RegEncoding.toNat R b)) •
          qs.ket (RegEncoding.writeNat (GradQFT.revReg R) x b))]
    simp only [hA, htn]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    show _ • qs.ket (RegEncoding.writeNat (GradQFT.revReg R) y
      (RegEncoding.writeNat (GradQFT.revReg R) (RegEncoding.toNat R b) b)) = _
    rw [writeNat_same qs, qftPhase_comm]
    rfl

end Shor.VE2

/-- info: 'Shor.VE2.qftRevBuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.qftRevBuild

/-- info: 'Shor.VE2.revGate_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.revGate_ket
