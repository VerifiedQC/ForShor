/- Exact preparation and inverse around W1's ideal measured readout. The
ideal multiplier is used only on data < N; it does not satisfy noIdeal. -/
import ForShor.Extensions.VE2.LoweredGradFrame
import ForShor.Extensions.VE2.CatalystLifetime
import ForShor.Extensions.VE2.RunX

namespace Shor.VE2.Run

open W1.Frame W1.Pieces Grad Native.GradFrame
open LowerGateClass (evalL_add evalL_smul evalL_adj_apply)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {B D : Reg} {N : ℕ} {η : ℝ}

private theorem prep_off {q : ℕ} (h : q ∉ B.qubits) : q ∉ (prepGrad B).lowFootprint := by
  have aux (j : ℕ) (hj : j ≤ B.width) : q ∉ (sf_pre B j).lowFootprint := by
    induction j with
    | zero => simp [sf_pre, LowGate.lowFootprint]
    | succ j ih =>
      have ne : q ≠ W1.Lookup.qAt B j := fun e => h (e.symm ▸ W1.Lookup.qAt_mem B hj)
      simp [Grad.sf_pre_succ, Grad.sf_step, LowGate.lowFootprint, ih (by omega), ne]
  exact aux B.width le_rfl

private theorem bit_comm {q : ℕ} (h : q ∉ B.qubits) (θ : Angle) (z : Bool) (φ : qs.State) :
    let P := LowerGateClass.evalL (qs := qs) (prepGrad B)
    let act := fun χ : qs.State => measureResetBranch q z
      (qs.eval (.H q) (LowerGateClass.evalL (.Phase q θ) χ))
    act (P φ) = P (act φ) := by
  have hp := Shor.Readout.lowGate_commProj (qs := qs) (prepGrad B) (prep_off h)
  have phase : LowerGateClass.evalL (.Phase q θ) (LowerGateClass.evalL (prepGrad B) φ) =
      LowerGateClass.evalL (prepGrad B) (LowerGateClass.evalL (.Phase q θ) φ) := by
    rw [W1.WindowEq.evalL_Phase_split, W1.WindowEq.evalL_Phase_split q θ φ,
      evalL_add, evalL_smul, hp 0 φ, hp 1 φ]
  have hd : B.qubits.Disjoint (Gate.H q).support := by
    intro p hm hs
    simp [Gate.support, Gate.writes, Gate.reads] at hs
    exact h (hs ▸ hm)
  have xd : B.qubits.Disjoint (Gate.X q).support := by
    intro p hm hs
    simp [Gate.support, Gate.writes, Gate.reads] at hs
    exact h (hs ▸ hm)
  dsimp only
  rw [phase, gate_comm (G := Gate.H q) rfl hd]
  cases z <;> simp only [measureResetBranch, Bool.false_eq_true, ite_false, ite_true,
    ← hp _ _, gate_comm (G := Gate.X q) rfl xd]

private theorem bits_comm {A : Reg} (ha : A.qubits.Disjoint B.qubits) (p j : ℕ)
    (hj : j ≤ A.width) (ψ : MState qs) :
    (W1.windowBits A p j).eval ((Catalyst.step (prepGrad B)).eval ψ) =
      (Catalyst.step (prepGrad B)).eval ((W1.windowBits A p j).eval ψ) := by
  induction j with
  | zero => funext r; simp [W1.windowBits, Catalyst.step, MGate.eval, QSemantics.eval_id]
  | succ j ih =>
    have hq : W1.Lookup.qAt A (A.width - 1 - j) ∉ B.qubits := ha (W1.Lookup.qAt_mem A (by omega))
    funext r
    simp only [W1.windowBits, MGate.eval, ih (by omega)]
    simp only [Catalyst.step, eval_ffLow]
    split
    · exact (MGate.lowGate_evalL_zero_state _).symm
    · exact bit_comm hq _ _ _

private def good (D B : Reg) (N : ℕ) (x : qs.Basis) :=
  RegEncoding.toNat D x < N ∧ RegEncoding.toNat B x = 0

omit [MeasureClass qs] in
private theorem ideal_comm (s : Setup η) (ha : s.w.A.qubits.Disjoint B.qubits)
    (hd : s.w.env.data.active.qubits.Disjoint B.qubits) {φ : qs.State}
    (hc : CleanClosure (good s.w.env.data.active B s.w.env.N) φ) :
    CleanClosure (good s.w.env.data.active B s.w.env.N) (qs.eval s.w.idealWindow φ) ∧
    qs.eval s.w.idealWindow (LowerGateClass.evalL (prepGrad B) φ) =
      LowerGateClass.evalL (prepGrad B) (qs.eval s.w.idealWindow φ) := by
  induction hc with
  | zero =>
    simp only [QSemantics.eval_zero, MGate.lowGate_evalL_zero_state, and_true]
    exact .zero
  | add _ _ a b =>
    simp only [evalL_add, QSemantics.eval_add, a.2, b.2, and_true]
    exact .add a.1 b.1
  | smul z _ a =>
    simp only [evalL_smul, QSemantics.eval_smul, a.2, and_true]
    exact .smul z a.1
  | ket x hx =>
    let d := s.w.env.data.active
    let y := (∏ i ∈ Finset.range s.w.A.width,
      if (RegEncoding.toNat s.w.A x).testBit i then s.w.k i else 1) * RegEncoding.toNat d x % s.w.env.N
    have hz : RegEncoding.toNat B (RegEncoding.writeNat d y x) = 0 :=
      (W1.Lookup.toNat_writeNat_disjoint hd.symm y x).trans hx.2
    rw [W1.Setup.idealWindow, s.w.ideal_prefix x hx.1 _ le_rfl]
    constructor
    · refine .ket _ ⟨?_, hz⟩
      rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (s.w.data_lt_ASize (Nat.mod_lt _ s.w.N_pos))]
      exact Nat.mod_lt _ s.w.N_pos
    · rw [Reference.ve_p8_prep qs B x hx.2, Reference.ve_p8_prep qs B _ hz]
      unfold gradState
      rw [Grad.sf_eval_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hk : RegEncoding.toNat d (RegEncoding.writeNat B k x) < s.w.env.N :=
        (W1.Lookup.toNat_writeNat_disjoint hd k x).trans_lt hx.1
      rw [QSemantics.eval_smul, s.w.ideal_prefix _ hk _ le_rfl,
        W1.Lookup.toNat_writeNat_disjoint ha, W1.Lookup.toNat_writeNat_disjoint hd,
        RegEncoding.writeNat_comm_of_disjoint _ B hd]

/-- Ideal windows never access the catalyst. The terminal inverse cancels on
each individual record, including zero branches and recycled addresses. -/
theorem bare_cleanup (S : ℕ → Setup η) (M : ℕ) (b : qs.Basis)
    (hb : RegEncoding.toNat B b = 0) (hx : RegEncoding.toNat D b < N)
    (hd : D.qubits.Disjoint B.qubits)
    (h : ∀ i < M, (S i).w.env.data.active = D ∧ (S i).w.env.N = N ∧ (addr S i).qubits.Disjoint B.qubits) :
    (Catalyst.step (LowGate.adj (prepGrad B))).eval
      ((W1.windowReadout (addr S) (fun i => (S i).w.idealWindow) M).eval (MState.init (gradState B b))) =
      (W1.windowReadout (addr S) (fun i => (S i).w.idealWindow) M).eval (MState.init (qs.ket b)) := by
  let W := W1.windowReadout (addr S) (fun i => (S i).w.idealWindow)
  let input := MState.init (qs := qs) (qs.ket b)
  let P := Catalyst.step (prepGrad B)
  have aux (n : ℕ) (hn : n ≤ M) :
      (W n).eval (P.eval input) = P.eval ((W n).eval input) ∧
      ∀ r, CleanClosure (good D B N) ((W n).eval input r) := by
    induction n with
    | zero =>
      constructor
      · funext r; simp [W, W1.windowReadout, MGate.eval, P, Catalyst.step, QSemantics.eval_id]
      · intro r
        simp only [W, W1.windowReadout, MGate.eval, QSemantics.eval_id, input, MState.init]
        split
        · exact .ket b ⟨hx, hb⟩
        · exact .zero
    | succ i ih =>
      obtain ⟨e, live⟩ := ih (by omega)
      obtain ⟨ed, en, ha⟩ := h i hn
      let A := addr S i
      have ad : A.qubits.Disjoint D.qubits := by
        rw [← ed]
        intro q hq
        obtain ⟨j, hj, rfl⟩ := (W1.Lookup.mem_iff_qAt A).mp hq
        exact (S i).w.qAt_not_data hj
      have fr : ∀ x x' : qs.Basis, Agree A.qubits x x' → (good D B N x ↔ good D B N x') := by
        intro x x' a
        unfold good
        rw [toNat_congr D (b := x') (b' := x) (fun q hq => a q (ad.symm hq)),
          toNat_congr B (b := x') (b' := x) (fun q hq => a q (ha.symm hq))]
      let χ := fun r => qs.eval (H_reg A) ((W i).eval input r)
      let μ := fun r => qs.eval (S i).w.idealWindow (χ r)
      have hi (r : Record) := ideal_comm (S i) ha (by rw [ed]; exact hd) (φ := χ r)
        (by rw [ed, en]; exact W1.Low.cc_gate fr _ (H_reg_noIdeal A) (fun _ hq => H_reg_writes A hq) (live r))
      have dis : B.qubits.Disjoint (H_reg A).support := by
        intro q hq hs
        simp only [Gate.support, H_reg_reads, List.append_nil] at hs
        exact ha (H_reg_writes A hs) hq
      have he : (fun r => qs.eval (S i).w.idealWindow (qs.eval (H_reg A) ((W i).eval (P.eval input) r))) =
          P.eval μ := by
        funext r
        rw [e]
        simp only [P, Catalyst.step, eval_ffLow, gate_comm (H_reg_noIdeal A) dis]
        exact (hi r).2
      have hm (r : Record) : CleanClosure (good D B N) (μ r) := by
        rw [← ed, ← en]
        exact (hi r).1
      constructor
      · change (W1.windowBits A (offset S i) A.width).eval _ = P.eval ((W1.windowBits A (offset S i) A.width).eval μ)
        rw [← bits_comm ha _ _ le_rfl μ]
        exact congrArg (W1.windowBits A (offset S i) A.width).eval he
      · exact (W1.Low.bits_eq (S i).L_adm A (offset S i) fr A.width le_rfl μ hm).2
  rw [← Catalyst.prep_init B b hb, (aux M le_rfl).1]
  funext r
  exact evalL_adj_apply _ _

end Shor.VE2.Run
