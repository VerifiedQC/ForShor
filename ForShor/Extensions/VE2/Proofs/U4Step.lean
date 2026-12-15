/-
Provenance (VE-P20 promotion, lane ve2). `sf_runs/VE-P20/run1/lean/Final.lean`: route B v2 sketch-first run on
`wb-frozen-VE2f` at 8df77bd11, $1.57. check-final PASS 1/1, kernel-checked, axioms [propext, Classical.choice,
Quot.sound]. The sf-judge and both reference judges found it faithful; the transcript is clean. Claim C1:
`Setup.U4StepClaim` (V4''), IF's measured U4 reset = `sU4 ;; auxFlag`, branch by branch. Verbatim, except for the
reference-name alias in `Shor.VE2.Reference` (`packages/VE-P20/_judge/Reference.lean`) and the pinned `#guard_msgs`
axiom check appended. New names carry the `sf4_` prefix.
-/
import ForShor.Extensions.VE2.Setup
import ForShor.Extensions.VE2.Proofs.Erase

/-!
# Skeleton for VE-P20: `Shor.VE2.Setup.U4StepClaim`

No new definitions: `u4X`, `auxFlag`, `lowC`, `MGateX.eval`, `measureResetBranch`, `CleanClosure`, `Setup.U4StepClaim`,
`sf_setq`, `sf_c` (VE-P6 template `Proofs/Erase.lean`) are the workbench ones. Nodes N1..N9 of `sketch/SKETCH.md`,
stated as general lemmas about a lowerer `L`, a flag qubit `q` and a gate `sU4`, with the hypotheses of `U4StepClaim`.
New names carry `sf4_`. Node order: N8, N1, N2, N3, N4, N5, N6, N7, N9 (each refers only to earlier ones).
-/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- N8: `getLastD` on the record shapes used by `u4X`. -/
theorem sf4_getLastD (r : Record) (o : Bool) :
    ([] : Record).getLastD false = false ∧ (r ++ [o]).getLastD false = o := by
  refine ⟨rfl, ?_⟩
  simp [List.getLastD_eq_getLast?]

/-- N1: flag-ket facts (`w0 b = sf_setq q 0 b`, `w1 b = sf_setq q 1 b`). -/
theorem sf4_flag_facts (q : ℕ) (b : qs.Basis) :
    sf_setq q 0 (sf_setq q 0 b) = sf_setq q 0 b ∧
    RegEncoding.bit q (sf_setq q 0 b) = false ∧
    RegEncoding.bit q (sf_setq q 1 b) = true ∧
    sf_setq q 0 (sf_setq q 1 b) = sf_setq q 0 b ∧
    sf_setq q 1 (sf_setq q 0 b) = sf_setq q 1 b ∧
    sf_setq q 1 (sf_setq q 1 b) = sf_setq q 1 b := by
  refine ⟨sf_setq_setq' q 0 0 b, ?_, ?_, sf_setq_setq' q 0 1 b, sf_setq_setq' q 1 0 b, sf_setq_setq' q 1 1 b⟩
  · rw [sf_bit_setq_self q 0 (by norm_num)]; simp
  · rw [sf_bit_setq_self q 1 (by norm_num)]; simp

/-- N2: measure-reset of `H|b⟩`. -/
theorem sf4_mrb_H_ket (q : ℕ) (o : Bool) (b : qs.Basis) :
    measureResetBranch q o (qs.eval (Gate.H q) (qs.ket b)) =
      sf_c • (if o then (if RegEncoding.bit q b then (-1 : ℂ) else 1) • qs.ket (sf_setq q 0 b)
        else qs.ket (sf_setq q 0 b)) := by
  have hw : ∀ v : ℕ, RegEncoding.writeNat (qubitReg q) v b = sf_setq q v b := fun _ => rfl
  rw [HadamardSemantics.eval_H_ket, hw, hw, Shor.Readout.measureResetBranch_smul_loc, Shor.Readout.measureResetBranch_add_loc,
    Shor.Readout.measureResetBranch_smul_loc, sf_mrb_ket, sf_mrb_ket, sf_bit_setq_self q 0 (by norm_num),
    sf_bit_setq_self q 1 (by norm_num), sf_setq_setq' q 0 0, sf_setq_setq' q 0 1, sf_c_eq]
  cases o <;> simp

/-- N3: `H` kills the minus state (`sf_c * sf_c = 1/2`), `H|w1⟩ = c(|w0⟩ - |w1⟩)`. -/
theorem sf4_H_minus (q : ℕ) (b : qs.Basis) :
    sf_c * sf_c = 1 / 2 ∧
    LowerGateClass.evalL (qs := qs) (LowGate.H q) (qs.ket (sf_setq q 1 b)) =
      sf_c • (qs.ket (sf_setq q 0 b) - qs.ket (sf_setq q 1 b)) ∧
    LowerGateClass.evalL (qs := qs) (LowGate.H q) (sf_c • (qs.ket (sf_setq q 0 b) - qs.ket (sf_setq q 1 b))) =
      qs.ket (sf_setq q 1 b) ∧
    LowerGateClass.evalL (qs := qs) (LowGate.H q) (sf_c • (qs.ket (sf_setq q 1 b) - qs.ket (sf_setq q 0 b))) =
      -qs.ket (sf_setq q 1 b) := by
  have hc : sf_c * sf_c = 1 / 2 := by
    rw [sf_c, ← Complex.ofReal_mul]
    have h2 : (0:ℝ) ≤ 2 := by norm_num
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h2]
    rw [this]; push_cast; rfl
  have hH : ∀ b : qs.Basis, LowerGateClass.evalL (qs := qs) (LowGate.H q) (qs.ket b) =
      sf_c • (qs.ket (sf_setq q 0 b) + (if RegEncoding.bit q b then (-1 : ℂ) else 1) • qs.ket (sf_setq q 1 b)) := by
    intro b; rw [LowerGateClass.evalL_H_ket, sf_c_eq]; rfl
  have e1 := hH (sf_setq q 1 b)
  have e0 := hH (sf_setq q 0 b)
  rw [sf_bit_setq_self q 1 (by norm_num), sf_setq_setq' q 0 1, sf_setq_setq' q 1 1] at e1
  rw [sf_bit_setq_self q 0 (by norm_num), sf_setq_setq' q 0 0, sf_setq_setq' q 1 0] at e0
  have hd : decide ((0:ℕ) = 1) = false := rfl
  simp only [hd, decide_true, ite_true, Bool.false_eq_true, ite_false] at e1 e0
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [e1]; simp [sub_eq_add_neg]
  · have hs : qs.ket (sf_setq q 0 b) - qs.ket (sf_setq q 1 b) =
        qs.ket (sf_setq q 0 b) + (-1 : ℂ) • qs.ket (sf_setq q 1 b) := by module
    rw [hs, LowerGateClass.evalL_smul, LowerGateClass.evalL_add, LowerGateClass.evalL_smul, e0, e1]
    refine Eq.trans (b := (sf_c * sf_c) • (2 : ℂ) • qs.ket (sf_setq q 1 b)) (by module) ?_
    rw [hc]; module
  · have hs : qs.ket (sf_setq q 1 b) - qs.ket (sf_setq q 0 b) =
        qs.ket (sf_setq q 1 b) + (-1 : ℂ) • qs.ket (sf_setq q 0 b) := by module
    rw [hs, LowerGateClass.evalL_smul, LowerGateClass.evalL_add, LowerGateClass.evalL_smul, e0, e1]
    refine Eq.trans (b := (sf_c * sf_c) • (-2 : ℂ) • qs.ket (sf_setq q 1 b)) (by module) ?_
    rw [hc]; module

/-- N4: the correction chain `X; H; sU4; H; X` acts on `|w0⟩` as `(-1)^f`. -/
theorem sf4_corr_w0 (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (b : qs.Basis) (hb : Clean b) :
    LowerGateClass.evalL (qs := qs)
      (lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;; lowC L (Gate.X q) trivial)
      (qs.ket (sf_setq q 0 b)) = (if f b then (-1 : ℂ) else 1) • qs.ket (sf_setq q 0 b) := by
  have hsub : ∀ (G : Gate) (x y : qs.State), qs.eval G (x - y) = qs.eval G x - qs.eval G y := by
    intro G x y
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y, QSemantics.eval_add, QSemantics.eval_smul,
      neg_one_smul, ← sub_eq_add_neg]
  obtain ⟨-, hb0, hb1, -, h01, -⟩ := sf4_flag_facts (qs := qs) q b
  obtain ⟨hcc, hH1, hHa, hHb⟩ := sf4_H_minus (qs := qs) q b
  have hC0 : Clean (sf_setq q 0 b) := h1 b 0 hb
  have hC1 : Clean (sf_setq q 1 b) := h1 b 1 hb
  have hf0 : f (sf_setq q 0 b) = f b := h2 b 0
  have hf1 : f (sf_setq q 1 b) = f b := h2 b 1
  have e0 := h3 _ hC0
  have e1 := h3 _ hC1
  have s0 : sf_setq q 0 (sf_setq q 0 b) = sf_setq q 0 b := (sf4_flag_facts (qs := qs) q b).1
  have s01 : sf_setq q 0 (sf_setq q 1 b) = sf_setq q 0 b := (sf4_flag_facts (qs := qs) q b).2.2.2.1
  have s11 : sf_setq q 1 (sf_setq q 1 b) = sf_setq q 1 b := (sf4_flag_facts (qs := qs) q b).2.2.2.2.2
  have s10 : sf_setq q 1 (sf_setq q 0 b) = sf_setq q 1 b := (sf4_flag_facts (qs := qs) q b).2.2.2.2.1
  have hX0 : qs.eval (Gate.X q) (qs.ket (sf_setq q 0 b)) = qs.ket (sf_setq q 1 b) := by
    rw [PauliXSemantics.eval_X_ket, hb0]
    simpa [sf_setq] using congrArg qs.ket s10
  have hX1 : qs.eval (Gate.X q) (qs.ket (sf_setq q 1 b)) = qs.ket (sf_setq q 0 b) := by
    rw [PauliXSemantics.eval_X_ket, hb1]
    simpa [sf_setq] using congrArg qs.ket s01
  have lX : ∀ ψ, LowerGateClass.evalL (qs := qs) (lowC L (Gate.X q) trivial) ψ = qs.eval (Gate.X q) ψ :=
    fun ψ => evalL_lowC hL _ _ ψ
  have lU : ∀ ψ, LowerGateClass.evalL (qs := qs) (lowC L sU4 hU) ψ = qs.eval sU4 ψ :=
    fun ψ => evalL_lowC hL _ _ ψ
  simp only [LowerGateClass.evalL_seq, lX, lU]
  rw [hX0, hH1, QSemantics.eval_smul, hsub]
  have hf0' : f (sf_setq q 0 b) = f b := hf0
  have hf1' : f (sf_setq q 1 b) = f b := hf1
  have e0' : qs.eval sU4 (qs.ket (sf_setq q 0 b)) =
      qs.ket (sf_setq q (if RegEncoding.bit q (sf_setq q 0 b) = f (sf_setq q 0 b) then 0 else 1) (sf_setq q 0 b)) := e0
  have e1' : qs.eval sU4 (qs.ket (sf_setq q 1 b)) =
      qs.ket (sf_setq q (if RegEncoding.bit q (sf_setq q 1 b) = f (sf_setq q 1 b) then 0 else 1) (sf_setq q 1 b)) := e1
  rw [hb0, hf0', sf_setq_setq'] at e0'
  rw [hb1, hf1', sf_setq_setq'] at e1'
  clear e0 e1
  cases hfb : f b
  · simp only [hfb] at e0' e1'
    simp at e0' e1'
    rw [e0', e1', hHa, hX1]
    simp
  · simp only [hfb] at e0' e1'
    simp at e0' e1'
    rw [e0', e1', hHb, ← neg_one_smul ℂ (QSemantics.ket (sf_setq q 1 b)), QSemantics.eval_smul, hX1]
    simp

/-- N5: ket case; both outcomes, correction-after-`H` equals `H`-after-`sU4`. -/
theorem sf4_ket_case (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (o : Bool) (b : qs.Basis) (hb : Clean b ∧ RegEncoding.bit q b = f b) :
    LowerGateClass.evalL (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id)
      (measureResetBranch q o (qs.eval (Gate.H q) (qs.ket b))) =
    measureResetBranch q o (qs.eval (Gate.H q) (qs.eval sU4 (qs.ket b))) := by
  obtain ⟨hc, hbf⟩ := hb
  have hs : qs.eval sU4 (qs.ket b) = qs.ket (sf_setq q 0 b) := by
    rw [h3 b hc]; simp only [hbf, ite_true]; rfl
  have hcl : Clean b := hc
  rw [hs, sf4_mrb_H_ket, sf4_mrb_H_ket]
  obtain ⟨F1, F2, -, -, -, -⟩ := sf4_flag_facts (qs := qs) q b
  rw [F2]
  cases o with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [LowerGateClass.evalL_id, F1]
  | true =>
    simp only [ite_true]
    rw [F1]
    simp only [Bool.false_eq_true, ite_false, one_smul]
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul]
    have hN4 := sf4_corr_w0 (qs := qs) L hL q sU4 hU f Clean h1 h2 h3 b hcl
    rw [hN4]
    rw [hbf]
    congr 1
    cases f b <;> simp

/-- N6: linearity reduction by `CleanClosure` induction. -/
theorem sf4_closure_case (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (o : Bool) (φ : qs.State) (hφ : CleanClosure (fun b => Clean b ∧ RegEncoding.bit q b = f b) φ) :
    LowerGateClass.evalL (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id)
      (measureResetBranch q o (qs.eval (Gate.H q) φ)) =
    measureResetBranch q o (qs.eval (Gate.H q) (qs.eval sU4 φ)) := by
  induction hφ with
  | zero =>
    have h := LowerGateClass.evalL_smul (qs := qs)
      (if o then lowC L (Gate.X q) trivial ;; LowGate.H q ;; lowC L sU4 hU ;; LowGate.H q ;;
        lowC L (Gate.X q) trivial else LowGate.id) (0 : ℂ) (0 : qs.State)
    simp only [zero_smul] at h
    simp [Shor.VE2.measureResetBranch_zero, h]
  | ket b hb => exact sf4_ket_case L hL q sU4 hU f Clean h1 h2 h3 o b hb
  | add hψ hχ ihψ ihχ =>
    rw [QSemantics.eval_add, Shor.Readout.measureResetBranch_add_loc, LowerGateClass.evalL_add,
      ihψ, ihχ, QSemantics.eval_add, QSemantics.eval_add,
      Shor.Readout.measureResetBranch_add_loc]
  | smul a hψ ih =>
    rw [QSemantics.eval_smul, Shor.Readout.measureResetBranch_smul_loc, LowerGateClass.evalL_smul,
      ih, QSemantics.eval_smul, QSemantics.eval_smul, Shor.Readout.measureResetBranch_smul_loc]

/-- N7: record assembly, `u4X` against `sU4` followed by the ideal flag slot. -/
theorem sf4_u4X_eval (L : PhaseProductLowerer) (hL : L.policy.Admissible) (q : ℕ) (sU4 : Gate)
    (hU : Shor.W1.Lowered.Classical sU4) (f : qs.Basis → Bool) (Clean : qs.Basis → Prop)
    (h1 : ∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg q) v b))
    (h2 : ∀ b v, f (RegEncoding.writeNat (qubitReg q) v b) = f b)
    (h3 : ∀ b, Clean b → qs.eval sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b = f b then 0 else 1) b))
    (ψ : MState qs) (hψ : ∀ r, CleanClosure (fun b => Clean b ∧ RegEncoding.bit q b = f b) (ψ r)) :
    (u4X L q sU4 hU).eval ψ = (MGateX.seq (.unitary sU4) (auxFlag q)).eval ψ := by
  funext r
  rcases List.eq_nil_or_concat r with rfl | ⟨r', o, rfl⟩
  · simp [MGateX.eval, u4X, auxFlag]
  · have key := sf4_closure_case (qs := qs) L hL q sU4 hU f Clean h1 h2 h3 o (ψ r') (hψ r')
    simp only [List.concat_eq_append] at *
    simp [MGateX.eval, u4X, auxFlag]
    cases o <;> simp at key ⊢ <;> exact key

/-- N9 (deliverable): the U4 step claim. -/
theorem sf4_u4StepClaim {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : s.U4StepClaim qs := by
  intro f Clean h1 h2 h3 ψ hψ
  exact sf4_u4X_eval s.L s.L_adm s.w.flag s.sU4 s.sU4_classical f Clean h1 h2 h3 ψ hψ

end Shor.VE2

/-- info: 'Shor.VE2.sf4_u4StepClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.sf4_u4StepClaim

namespace Shor.VE2.Reference

open Shor Shor.VE2

/-- Reference-name alias (`packages/VE-P20/_judge/Reference.lean`). -/
theorem ve_p20_main {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : s.U4StepClaim qs :=
  Shor.VE2.sf4_u4StepClaim s qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p20_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p20_main
