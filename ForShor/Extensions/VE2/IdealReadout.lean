import ForShor.Extensions.VE2.IdealLive
import ForShor.Extensions.VE2.Proofs.Erase
import ForShor.Extensions.VE2.ReadoutWindow

/-! The recycled pool. Only currently active address bits can differ from
their initial zeros. Each high-to-low measurement removes one more bit. -/
namespace Shor.VE2.Native.RunLayout
open W1.Frame W1.Step W1.Low

variable {R : RunLayout} {qs : QSemantics} [RegEncoding qs.Basis]
  [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {b : qs.Basis} {A : Reg} {φ : qs.State}

private theorem reset_live (h : R.Shape) (ha : A.qubits ⊆ R.pool.qubits)
    (hz : RegEncoding.toNat R.pool b = 0) {n : ℕ} (hn : n < A.width) {x : qs.Basis}
    (hx : R.IdealLive qs b (A.qubits.take (n + 1)) x) :
    R.IdealLive qs b (A.qubits.take n) (sf_setq (W1.Lookup.qAt A n) 0 x) := by
  let q := W1.Lookup.qAt A n
  have hq : q ∈ R.pool.qubits := ha (W1.Lookup.qAt_mem A hn)
  constructor
  · have hd : R.data.qubits.Disjoint (qubitReg q).qubits := by
      intro p hp h'
      exact h.pool_data hq (List.mem_singleton.mp h' ▸ hp)
    rw [sf_setq, W1.Lookup.toNat_writeNat_disjoint hd]
    exact hx.1
  · intro p hd hc ht
    by_cases he : p = q
    · subst p
      rw [sf_bit_setq_self _ 0 (by decide), W1.Setup.bits_zero_of_toNat_zero _ hz _ hq]
      rfl
    · rw [sf_bit_setq_ne he]
      apply hx.2 _ hd hc
      rw [List.take_succ_eq_append_getElem hn, List.mem_append, List.mem_singleton]
      exact fun ha => ha.elim ht (fun e => he (e.trans (by
        unfold q W1.Lookup.qAt
        rw [List.getD_eq_getElem _ _ hn])))

private theorem reset_branch (h : R.Shape) (ha : A.qubits ⊆ R.pool.qubits)
    (hz : RegEncoding.toNat R.pool b = 0) {n : ℕ} (hn : n < A.width) (z : Bool)
    (hφ : CleanClosure (R.IdealLive qs b (A.qubits.take (n + 1))) φ) :
    CleanClosure (R.IdealLive qs b (A.qubits.take n)) (measureResetBranch (W1.Lookup.qAt A n) z φ) := by
  induction hφ with
  | zero =>
    have e := Shor.Readout.measureResetBranch_smul_loc (qs := qs) (W1.Lookup.qAt A n) z 0 0
    rw [zero_smul, zero_smul] at e
    rw [e]; exact .zero
  | ket x hx =>
    rw [sf_mrb_ket]
    split
    · exact .ket _ (reset_live h ha hz hn hx)
    · exact .zero
  | add _ _ h1 h2 => rw [Shor.Readout.measureResetBranch_add_loc]; exact .add h1 h2
  | smul a _ ih => rw [Shor.Readout.measureResetBranch_smul_loc]; exact .smul a ih

theorem Shape.readout_live (h : R.Shape) (ha : A.qubits ⊆ R.pool.qubits)
    (hz : RegEncoding.toNat R.pool b = 0) (pos look : ℕ → ℕ) (p : ℕ) {ψ : MState qs}
    (hc : ∀ r, CleanClosure (R.IdealLive qs b A.qubits) (ψ r)) :
    ∀ r, CleanClosure (R.IdealLive qs b []) ((Readout.windowBitsAt pos look A p A.width).eval ψ r) := by
  have aux (j : ℕ) (hj : j ≤ A.width) : ∀ r,
      CleanClosure (R.IdealLive qs b (A.qubits.take (A.width - j)))
        ((Readout.windowBitsAt pos look A p j).eval ψ r) := by
    induction j with
    | zero =>
      intro r
      simp only [Readout.windowBitsAt, MGateX.eval, QSemantics.eval_id, Nat.sub_zero, Reg.width, List.take_length]
      exact hc r
    | succ j ih =>
      let n := A.width - 1 - j
      have hn : n < A.width := by unfold n; omega
      have ih' := ih (by omega)
      rw [show A.width - j = n + 1 by unfold n; omega] at ih'
      have hs : A.qubits.take (n + 1) ⊆ R.pool.qubits := List.Subset.trans (List.take_subset ..) ha
      have hq : W1.Lookup.qAt A n ∈ A.qubits.take (n + 1) := by
        unfold W1.Lookup.qAt
        rw [List.getD_eq_getElem _ _ hn, List.take_succ_eq_append_getElem hn]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      intro r
      rw [show A.width - (j + 1) = n by unfold n; omega, Readout.windowBitsAt]
      simp only [Readout.readBit, Readout.phaseAt, MGateX.eval]
      split
      · exact .zero
      · apply reset_branch h ha hz hn
        refine cc_gate (fun _ _ => IdealLive.congr h hs) (Gate.H _) rfl ?_ (cc_phase _ _ (ih' _))
        intro q hq'
        simp only [Gate.writes, List.mem_singleton] at hq'
        exact hq' ▸ hq
  simpa only [Nat.sub_self, List.take_zero] using aux A.width le_rfl

theorem Shape.hadamard_live (h : R.Shape) (ha : A.qubits ⊆ R.pool.qubits)
    (hc : CleanClosure (R.IdealLive qs b []) φ) :
    CleanClosure (R.IdealLive qs b A.qubits) (qs.eval (H_reg A) φ) := by
  refine cc_gate (fun _ _ => IdealLive.congr h ha) _ (W1.Pieces.H_reg_noIdeal A)
    (fun _ hx => W1.Pieces.H_reg_writes _ hx) (cc_mono ?_ hc)
  exact fun _ hx => ⟨hx.1, fun q hd hc _ => hx.2 q hd hc (by simp)⟩

#print axioms Shape.readout_live
#print axioms Shape.hadamard_live
end Shor.VE2.Native.RunLayout
