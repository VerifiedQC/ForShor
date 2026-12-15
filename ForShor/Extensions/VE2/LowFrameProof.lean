/-
Handoff (lane ve, uncommitted): proofs of `LowFrame`'s F2/F3. Intended path: appended to
ForShor/Extensions/VE2/LowFrame.lean (or a `LowFrameProof` module).
-/
import ForShor.Extensions.VE2.LowFrame
import ForShor.Extensions.VE2.Proofs.Erase

open Shor

namespace Shor.VE2.GradQFT

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The three single-qubit operations at `q`, on kets. -/
theorem lf_measProj_ket (q o : ℕ) (b : qs.Basis) :
    MeasureClass.measProj (qubitReg q) o (qs.ket b) =
      if (if RegEncoding.bit q b then 1 else 0) = o then qs.ket b else 0 := by
  rw [MeasureClass.measProj_ket, Shor.VE2.sf_toNat_qubitReg]

omit [LowerGateClass qs] [MeasureClass qs] in
theorem lf_X_ket (q : ℕ) (b : qs.Basis) :
    qs.eval (Gate.X q) (qs.ket b) = qs.ket (Shor.VE2.sf_setq q (if RegEncoding.bit q b then 0 else 1) b) :=
  PauliXSemantics.eval_X_ket q b

omit [LowerGateClass qs] [MeasureClass qs] in
theorem lf_H_ket (q : ℕ) (b : qs.Basis) :
    qs.eval (Gate.H q) (qs.ket b) = Shor.VE2.sf_c • (qs.ket (Shor.VE2.sf_setq q 0 b) +
      (if RegEncoding.bit q b then (-1 : ℂ) else 1) • qs.ket (Shor.VE2.sf_setq q 1 b)) := by
  rw [HadamardSemantics.eval_H_ket, Shor.VE2.sf_c_eq]; rfl

/-- A primitive `P` that "moves with" every write to `q`: its ket action at `b with q := v` is its ket action at
`b`, with `q := v` applied to every output ket, and the coefficients do not depend on `q`. -/
def Moves (P : LowGate) (q : ℕ) : Prop :=
  ∃ (n : ℕ) (coef : Fin n → qs.Basis → ℂ) (out : Fin n → qs.Basis → qs.Basis),
    (∀ b, LowerGateClass.evalL P (qs.ket b) = ∑ i, coef i b • qs.ket (out i b)) ∧
    (∀ i b v, coef i (Shor.VE2.sf_setq q v b) = coef i b) ∧
    (∀ i b v, out i (Shor.VE2.sf_setq q v b) = Shor.VE2.sf_setq q v (out i b)) ∧
    (∀ i b, RegEncoding.bit q (out i b) = RegEncoding.bit q b)

theorem lf_setq_self (q : ℕ) (b : qs.Basis) :
    Shor.VE2.sf_setq q (if RegEncoding.bit q b then 1 else 0) b = b := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hr : r = q
  · subst hr
    rw [Shor.VE2.sf_bit_setq_self _ _ (by split_ifs <;> norm_num)]
    split_ifs with h <;> simp [h]
  · rw [Shor.VE2.sf_bit_setq_ne hr]

theorem lf_comm_of_moves {P : LowGate} {q : ℕ} (hP : Moves (qs := qs) P q) (φ : qs.State) :
    (∀ o, MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL P φ) =
      LowerGateClass.evalL P (MeasureClass.measProj (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (LowerGateClass.evalL P φ) = LowerGateClass.evalL P (qs.eval (Gate.X q) φ) ∧
    qs.eval (Gate.H q) (LowerGateClass.evalL P φ) = LowerGateClass.evalL P (qs.eval (Gate.H q) φ) := by
  obtain ⟨n, coef, out, hk, hc, ho, hb⟩ := hP
  have hext := fun (f g : qs.State → qs.State) fa fs ga gs h => sf_ext_of_ket f g fa fs ga gs h
  have Ladd := LowerGateClass.evalL_add (qs := qs) P
  have Lsmul := LowerGateClass.evalL_smul (qs := qs) P
  refine ⟨fun o => ?_, ?_, ?_⟩
  · refine hext (fun φ => MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL P φ))
      (fun φ => LowerGateClass.evalL P (MeasureClass.measProj (qubitReg q) o φ))
      (fun a c => by simp only [Ladd, map_add]) (fun a c => by simp only [Lsmul, map_smul])
      (fun a c => by simp only [map_add, Ladd]) (fun a c => by simp only [map_smul, Lsmul]) (fun b => ?_) φ
    have h0 : LowerGateClass.evalL P (0 : qs.State) = 0 := by simp
    show MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL P (qs.ket b)) =
      LowerGateClass.evalL P (MeasureClass.measProj (qubitReg q) o (qs.ket b))
    by_cases hcond : (if RegEncoding.bit q b then 1 else 0) = o
    · rw [lf_measProj_ket q o b, ite_eq_left hcond, hk, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, lf_measProj_ket, hb, ite_eq_left hcond]
    · rw [lf_measProj_ket q o b, ite_eq_right hcond, h0, hk, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, lf_measProj_ket, hb, ite_eq_right hcond, smul_zero]
  · refine hext (fun φ => qs.eval (Gate.X q) (LowerGateClass.evalL P φ))
      (fun φ => LowerGateClass.evalL P (qs.eval (Gate.X q) φ))
      (fun a c => by simp only [Ladd, QSemantics.eval_add]) (fun a c => by simp only [Lsmul, QSemantics.eval_smul])
      (fun a c => by simp only [QSemantics.eval_add, Ladd]) (fun a c => by simp only [QSemantics.eval_smul, Lsmul])
      (fun b => ?_) φ
    rw [hk, lf_X_ket, hk, W1.Frame.eval_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QSemantics.eval_smul, lf_X_ket, hb, hc, ho]
  · refine hext (fun φ => qs.eval (Gate.H q) (LowerGateClass.evalL P φ))
      (fun φ => LowerGateClass.evalL P (qs.eval (Gate.H q) φ))
      (fun a c => by simp only [Ladd, QSemantics.eval_add]) (fun a c => by simp only [Lsmul, QSemantics.eval_smul])
      (fun a c => by simp only [QSemantics.eval_add, Ladd]) (fun a c => by simp only [QSemantics.eval_smul, Lsmul])
      (fun b => ?_) φ
    rw [hk, lf_H_ket, Lsmul, Ladd, Lsmul, hk, hk, W1.Frame.eval_sum]
    simp only [QSemantics.eval_smul, lf_H_ket, hb, hc, ho, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
      smul_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring_nf

theorem moves_phase {q q' : ℕ} (h : q' ≠ q) (θ : Angle) : Moves (qs := qs) (LowGate.Phase q' θ) q := by
  refine ⟨1, fun _ b => if RegEncoding.bit q' b then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) else 1,
    fun _ b => b, fun b => ?_, fun _ b v => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · rw [LowerGateClass.evalL_Phase_ket, Fin.sum_univ_one]
    by_cases hb : RegEncoding.bit q' b <;> simp [hb]
  · simp only [Shor.VE2.sf_bit_setq_ne h]

theorem moves_cnot {q c t : ℕ} (hc : c ≠ q) (ht : t ≠ q) : Moves (qs := qs) (LowGate.CNOT c t) q := by
  refine ⟨1, fun _ _ => 1, fun _ b => cnotBasis c t b, fun b => ?_, fun _ _ _ => rfl, fun _ b v => ?_,
    fun _ b => ?_⟩
  · rw [LowerGateClass.evalL_CNOT_ket, Fin.sum_univ_one, one_smul]
  · show cnotBasis c t (Shor.VE2.sf_setq q v b) = Shor.VE2.sf_setq q v (cnotBasis c t b)
    unfold cnotBasis
    by_cases hct : c = t
    · simp [hct]
    · simp only [hct, ite_false, Shor.VE2.sf_bit_setq_ne hc, Shor.VE2.sf_bit_setq_ne ht]
      split_ifs
      all_goals first | exact Shor.VE2.sf_setq_comm ht _ _ b | rfl
  · exact sf_bit_cnotBasis_of_ne_target _ _ _ _ (Ne.symm ht)

theorem moves_H {q q' : ℕ} (h : q' ≠ q) : Moves (qs := qs) (LowGate.H q') q := by
  refine ⟨2, fun i b => if i = 0 then Shor.VE2.sf_c else
      Shor.VE2.sf_c * (if RegEncoding.bit q' b then (-1 : ℂ) else 1),
    fun i b => Shor.VE2.sf_setq q' (if i = 0 then 0 else 1) b, fun b => ?_, fun i b v => ?_, fun i b v => ?_,
    fun i b => ?_⟩
  · rw [LowerGateClass.evalL_H_ket, Fin.sum_univ_two, ← Shor.VE2.sf_c_eq]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, smul_add, smul_smul]
    rfl
  · simp only [Shor.VE2.sf_bit_setq_ne h]
  · exact Shor.VE2.sf_setq_comm h _ _ b
  · exact Shor.VE2.sf_bit_setq_ne (Ne.symm h) _ b

theorem wires_negGrad : ∀ (js : List ℕ) (p : ℕ), ∀ q ∈ fragWires (negGrad js p), q ∈ js
  | [], _ => by simp [negGrad, fragWires]
  | j :: js, p => by
    intro q hq
    simp only [negGrad, fragWires, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (wires_negGrad js _ q h)

theorem wires_sLayer : ∀ (ws : List ℕ), ∀ q ∈ fragWires (sLayer ws), q ∈ ws
  | [] => by simp [sLayer, fragWires]
  | w :: ws => by
    intro q hq
    simp only [sLayer, fragWires, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (wires_sLayer ws q h)

theorem wires_fanout (c : ℕ) : ∀ (ts : List ℕ), ∀ q ∈ fragWires (fanout c ts), q = c ∨ q ∈ ts
  | [] => by simp [fanout, fragWires]
  | t :: ts => by
    intro q hq
    simp only [fanout, fragWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_self)
    · rcases wires_fanout c ts q h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem wires_unfanout (c : ℕ) : ∀ (ts : List ℕ), ∀ q ∈ fragWires (unfanout c ts), q = c ∨ q ∈ ts
  | [] => by simp [unfanout, fragWires]
  | t :: ts => by
    intro q hq
    simp only [unfanout, fragWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | (rfl | rfl)
    · rcases wires_unfanout c ts q h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_self)

theorem wires_rows (b : ℕ) : ∀ (ws : List ℕ), ∀ q ∈ fragWires (rows b ws), q ∈ ws
  | [] => by simp [rows, fragWires]
  | w :: rest => by
    intro q hq
    have hjs : ∀ x ∈ rest.take (b - 2), x ∈ w :: rest := fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_take hx)
    simp only [rows, fragWires, List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | h | h | h | h
    · simp
    · rcases wires_fanout w _ q h with rfl | h
      · simp
      · exact hjs q h
    · exact hjs q (wires_negGrad _ _ q h)
    · rcases wires_unfanout w _ q h with rfl | h
      · simp
      · exact hjs q h
    · exact List.mem_cons_of_mem _ (wires_rows b rest q h)

/-- **The pgQFT wires**, proved. -/
theorem pgWires : PgWiresClaim := by
  intro ws b q hq
  simp only [pgQFT, fragWires, List.mem_append] at hq
  rcases hq with h | h | h | h | h
  · exact wires_sLayer ws q h
  · exact List.mem_of_mem_take (wires_negGrad _ _ q h)
  · exact wires_rows b ws q h
  · exact wires_sLayer ws q h
  · exact List.mem_reverse.1 (List.mem_of_mem_take (wires_negGrad _ _ q h))

/-- **F2, proved.** -/
theorem fragOff : FragOffClaim qs := by
  intro L hL
  induction hL with
  | id =>
    intro q _ φ
    simp only [LowerGateClass.evalL_id, implies_true, and_self]
  | phase q' θ =>
    intro q hq φ
    exact lf_comm_of_moves (moves_phase (fun h => hq (by simp [fragWires, h])) θ) φ
  | cnot c t =>
    intro q hq φ
    exact lf_comm_of_moves (moves_cnot (fun h => hq (by simp [fragWires, h]))
      (fun h => hq (by simp [fragWires, h]))) φ
  | h q' =>
    intro q hq φ
    exact lf_comm_of_moves (moves_H (fun h => hq (by simp [fragWires, h]))) φ
  | seq hU hV ihU ihV =>
    intro q hq φ
    have hU' : q ∉ fragWires _ := fun h => hq (List.mem_append_left _ h)
    have hV' : q ∉ fragWires _ := fun h => hq (List.mem_append_right _ h)
    obtain ⟨a1, a2, a3⟩ := ihU q hU' φ
    refine ⟨fun o => ?_, ?_, ?_⟩
    · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, (ihV q hV' _).1 o, a1 o]
    · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, (ihV q hV' _).2.1, a2]
    · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, (ihV q hV' _).2.2, a3]

/-- **F3, proved** (F2 and surjectivity of the fragment). -/
theorem fragAdjOff : FragAdjOffClaim qs := by
  intro L hL q hq φ
  obtain ⟨ξ, rfl⟩ := sf_Surj_Frag (qs := qs) hL φ
  obtain ⟨a1, a2, a3⟩ := fragOff L hL q hq ξ
  refine ⟨fun o => ?_, ?_, ?_⟩
  · rw [a1 o, LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply]
  · rw [a2, LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply]
  · rw [a3, LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply]

end Shor.VE2.GradQFT

/-- info: 'Shor.VE2.GradQFT.fragOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.GradQFT.fragOff

/-- info: 'Shor.VE2.GradQFT.fragAdjOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.GradQFT.fragAdjOff
