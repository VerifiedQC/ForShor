/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). The Hadamard expansion `hs`, `hl`, `HK` and the
permutation lemma are adapted from `scope/handoffs/VE-P23-review/WinRelabel.lean` (`n3_hs`, `n3_hl`, `n3_HK`,
`n3_hs_perm`). That file is not in the tree, so the lemmas are copied here in this namespace; the permutation lemma
is generalised to drop `Nodup`.
-/
import ForShor.Extensions.VE2.LoweredSimSteps

/-!
# Clifford layers: native Hadamard lists against lane ve's `H_reg`

* `evalL_coh_hs`: the native list `l.map h` sends `|b⟩` to `hs l b`, its qubits applied head first.
* `eval_Hreg_hs`: lane ve's `H_reg r` is a `foldl`, which applies the qubits reversed. It extends `hs l b` to
  `hs (l ++ r.qubits.reverse) b`.
* `hs_perm`: `hs` depends only on the multiset of qubits. `hs_append_self`: each Hadamard is an involution.
* `pre_agree`: the native window prefix `(A ++ work).map h` equals `H_reg work ∘ H_reg A`, on every state.
* `post_agree`: the native suffix `work.map h` equals `adj (H_reg work)`, on every state.
* `evalL_H_eq`, `evalL_X_eq`: the low and high `H` and `X` agree.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- Two additive, homogeneous maps that agree on every ket agree everywhere. -/
theorem agree_of_ket (F G : qs.State → qs.State)
    (hFa : ∀ φ χ, F (φ + χ) = F φ + F χ) (hFs : ∀ (a : ℂ) φ, F (a • φ) = a • F φ)
    (hGa : ∀ φ χ, G (φ + χ) = G φ + G χ) (hGs : ∀ (a : ℂ) φ, G (a • φ) = a • G φ)
    (hk : ∀ b, F (qs.ket b) = G (qs.ket b)) (φ : qs.State) : F φ = G φ := by
  refine qs.state_induction (fun φ => F φ = G φ) ?_ (fun ψ χ h1 h2 => by rw [hFa, hGa, h1, h2])
    (fun a ψ h => by rw [hFs, hGs, h]) hk φ
  have h1 := hFs 0 0; have h2 := hGs 0 0
  rw [zero_smul, zero_smul] at h1 h2; rw [h1, h2]

theorem agree_LG (g : LowGate) (U : Gate)
    (hk : ∀ b, LowerGateClass.evalL g (qs.ket b) = qs.eval U (qs.ket b)) (φ : qs.State) :
    LowerGateClass.evalL g φ = qs.eval U φ :=
  agree_of_ket _ _ (LowerGateClass.evalL_add g) (LowerGateClass.evalL_smul g) (GateSemanticsCore.eval_add U)
    (GateSemanticsCore.eval_smul U) hk φ

theorem evalL_H_eq (q : ℕ) (φ : qs.State) : LowerGateClass.evalL (LowGate.H q) φ = qs.eval (Gate.H q) φ :=
  agree_LG _ _ (fun b => by rw [LowerGateClass.evalL_H_ket, HadamardSemantics.eval_H_ket]) φ

theorem evalL_X_eq (q : ℕ) (φ : qs.State) : LowerGateClass.evalL (LowGate.X q) φ = qs.eval (Gate.X q) φ :=
  agree_LG _ _ (fun b => by rw [LowerGateClass.evalL_X_ket, PauliXSemantics.eval_X_ket]) φ

/-! ## The Hadamard expansion (after `WinRelabel.lean`) -/

def setq (q v : ℕ) (b : qs.Basis) : qs.Basis := RegEncoding.writeNat (qubitReg q) v b

noncomputable def hc : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

variable (qs) in
/-- `|b⟩` after Hadamards on the qubits of `l`, head first. -/
noncomputable def hs : List ℕ → qs.Basis → qs.State
  | [], b => qs.ket b
  | q :: l, b => hc • (hs l (setq q 0 b) + (if RegEncoding.bit q b then (-1 : ℂ) else 1) • hs l (setq q 1 b))

/-- `H q_last ;; … ;; H q_0` as a `foldl` (lane ve's `H_reg r = hl r.qubits`). -/
def hl (l : List ℕ) : Gate := l.foldl (fun acc q => (Gate.H q) ;; acc) Gate.id

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem bit_setq_ne {p q : ℕ} (h : p ≠ q) (v : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (setq q v b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using h)

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem bit_setq_self (q v : ℕ) (hv : v < 2) (b : qs.Basis) : RegEncoding.bit q (setq q v b) = decide (v = 1) := by
  have h1 : RegEncoding.bit q (setq q v b) = (RegEncoding.toNat (qubitReg q) (setq q v b)).testBit 0 :=
    RegEncoding.bit_eq_testBit_toNat (qubitReg q) (setq q v b) ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
  have h2 := RegEncoding.toNat_writeNat_of_lt (qubitReg q) v b
    (by simpa [ASize, regSize, qubitReg, Reg.singleton, Reg.width] using hv)
  unfold setq at h1 ⊢
  rw [h1, h2]
  interval_cases v <;> simp

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem setq_comm {p q : ℕ} (h : p ≠ q) (u v : ℕ) (b : qs.Basis) :
    setq p u (setq q v b) = setq q v (setq p u b) := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hp : r = p
  · subst hp
    rw [bit_setq_ne h]
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  by_cases hq : r = q
  · subst hq
    rw [bit_setq_ne h.symm]
    exact (RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])).symm
  rw [bit_setq_ne hp, bit_setq_ne hq, bit_setq_ne hq, bit_setq_ne hp]

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem setq_setq (q u v : ℕ) (b : qs.Basis) : setq q v (setq q u b) = setq q v b := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hr : r = q
  · subst hr; exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  · rw [bit_setq_ne hr, bit_setq_ne hr, bit_setq_ne hr]

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem setq_bit (q : ℕ) (b : qs.Basis) : setq q (if RegEncoding.bit q b then 1 else 0) b = b := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hr : r = q
  · subst hr; rw [bit_setq_self _ _ (by split_ifs <;> norm_num)]; cases RegEncoding.bit r b <;> rfl
  · rw [bit_setq_ne hr]

omit [LowerGateClass qs] in
theorem eval_hl_snoc (l : List ℕ) (q : ℕ) (ψ : qs.State) :
    qs.eval (hl (l ++ [q])) ψ = qs.eval (hl l) (qs.eval (Gate.H q) ψ) := by
  simp only [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [QSemantics.eval_seq]

theorem hc_eq : hc = (1 / Real.sqrt 2 : ℂ) := by simp [hc]

omit [LowerGateClass qs] in
theorem HK (l : List ℕ) (b : qs.Basis) : qs.eval (hl l.reverse) (qs.ket b) = hs qs l b := by
  induction l generalizing b with
  | nil => simp [hl, hs, QSemantics.eval_id]
  | cons q l ih =>
    rw [List.reverse_cons, eval_hl_snoc, HadamardSemantics.eval_H_ket, QSemantics.eval_smul,
      QSemantics.eval_add, QSemantics.eval_smul, ih, ih, hs, hc_eq]
    rfl

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- `hs` depends only on the multiset of qubits (no `Nodup` needed). -/
theorem hs_perm {l l' : List ℕ} (hp : l.Perm l') : ∀ b, hs qs l b = hs qs l' b := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih => intro b; simp only [hs, ih]
  | swap x y l =>
    intro b
    by_cases hxy : y = x
    · subst hxy; rfl
    simp only [hs, bit_setq_ne hxy, bit_setq_ne (Ne.symm hxy), setq_comm hxy]
    generalize (if RegEncoding.bit x b = true then (-1:ℂ) else 1) = sq
    generalize (if RegEncoding.bit y b = true then (-1:ℂ) else 1) = sp
    module
  | trans _ _ ih1 ih2 => intro b; exact (ih1 b).trans (ih2 b)

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem hc_sq : hc * hc = (1 / 2 : ℂ) := by
  rw [hc, ← Complex.ofReal_mul, show (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]]
  push_cast; ring

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- Two Hadamards on the same qubit cancel. -/
theorem hs_dup (q : ℕ) (l : List ℕ) (b : qs.Basis) : hs qs (q :: q :: l) b = hs qs l b := by
  have hcc : ∀ v : qs.State, hc • hc • v = (1 / 2 : ℂ) • v := fun v => by rw [smul_smul, hc_sq]
  have e := setq_bit q b
  simp only [hs, bit_setq_self _ _ (by norm_num : (0 : ℕ) < 2), bit_setq_self _ _ (by norm_num : (1 : ℕ) < 2),
    setq_setq, decide_eq_true_eq, Nat.zero_ne_one, ite_false, ite_true]
  cases hb : RegEncoding.bit q b
  · simp only [hb, Bool.false_eq_true, ite_false] at e ⊢
    rw [e]
    simp only [one_smul, neg_smul, smul_add, smul_neg, hcc]
    module
  · simp only [hb, ite_true] at e ⊢
    rw [e]
    simp only [one_smul, neg_smul, smul_add, smul_neg, hcc]
    module

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem hs_append_self (l : List ℕ) (b : qs.Basis) : hs qs (l ++ l) b = qs.ket b := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih =>
    rw [hs_perm (show (q :: l ++ q :: l).Perm (q :: q :: (l ++ l)) from
      List.Perm.cons q (List.perm_middle.trans (List.Perm.refl _))) b, hs_dup]
    exact ih b

omit [LowerGateClass qs] in
/-- `hs` under a further `H_reg`. -/
theorem eval_Hreg_hs (r : Reg) (l : List ℕ) (b : qs.Basis) :
    qs.eval (H_reg r) (hs qs l b) = hs qs (l ++ r.qubits.reverse) b := by
  induction l generalizing b with
  | nil =>
    have := HK (qs := qs) r.qubits.reverse b
    rw [List.reverse_reverse] at this
    exact this
  | cons q l ih =>
    simp only [hs, QSemantics.eval_smul, QSemantics.eval_add, ih, List.cons_append]

omit [GateSemanticsFacts qs] in
theorem evalL_coh_hs (l : List ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (qs.ket b) = hs qs l b := by
  induction l generalizing b with
  | nil => exact LowerGateClass.evalL_id _
  | cons q l ih =>
    show LowerGateClass.evalL (LowGate.H q ;; NProg.coh (l.map NOp.h)) (qs.ket b) = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      LowerGateClass.evalL_smul, ih, ih, hs, hc_eq]
    rfl

theorem pure_hList (l : List ℕ) : NProg.Pure (l.map NOp.h) := pure_map fun _ _ => trivial

theorem numMeas_hList (l : List ℕ) : NProg.numMeas (l.map NOp.h) = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons, numMeas_cons, ih]; rfl

omit [GateSemanticsFacts qs] in
theorem andOK_hList (l : List ℕ) (φ : qs.State) : AndOK (l.map NOp.h) φ := by
  induction l generalizing φ with
  | nil => trivial
  | cons q l ih => exact ⟨trivial, ih _⟩

/-- **The window prefix.** -/
theorem pre_agree (A Wk : Reg) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh ((A.qubits ++ Wk.qubits).map NOp.h)) φ =
      qs.eval (H_reg Wk) (qs.eval (H_reg A) φ) := by
  refine agree_of_ket _ (fun φ => qs.eval (H_reg Wk) (qs.eval (H_reg A) φ)) (LowerGateClass.evalL_add _)
    (LowerGateClass.evalL_smul _) (fun φ χ => by simp only [QSemantics.eval_add])
    (fun a φ => by simp only [QSemantics.eval_smul]) (fun b => ?_) φ
  have hA := HK (qs := qs) A.qubits.reverse b
  rw [List.reverse_reverse] at hA
  rw [evalL_coh_hs, show H_reg A = hl A.qubits from rfl, hA, eval_Hreg_hs]
  exact hs_perm (List.Perm.append (List.reverse_perm _).symm (List.reverse_perm _).symm) b

omit [LowerGateClass qs] in
theorem Hreg_invol (r : Reg) (φ : qs.State) : qs.eval (H_reg r) (qs.eval (H_reg r) φ) = φ := by
  refine agree_of_ket (fun φ => qs.eval (H_reg r) (qs.eval (H_reg r) φ)) id
    (fun φ χ => by simp only [QSemantics.eval_add]) (fun a φ => by simp only [QSemantics.eval_smul])
    (fun _ _ => rfl) (fun _ _ => rfl) (fun b => ?_) φ
  have h := HK (qs := qs) r.qubits.reverse b
  rw [List.reverse_reverse] at h
  show qs.eval (H_reg r) (qs.eval (hl r.qubits) (qs.ket b)) = qs.ket b
  rw [h, eval_Hreg_hs, hs_append_self]

/-- **The window suffix.** -/
theorem post_agree (Wk : Reg) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh (Wk.qubits.map NOp.h)) φ = qs.eval (Gate.adj (H_reg Wk)) φ := by
  have hadj : ∀ ψ, qs.eval (Gate.adj (H_reg Wk)) ψ = qs.eval (H_reg Wk) ψ := fun ψ => by
    conv_lhs => rw [← Hreg_invol Wk ψ]
    exact GateSemanticsCore.eval_adj_apply _ _
  rw [hadj]
  refine agree_LG _ _ (fun b => ?_) φ
  have h := HK (qs := qs) Wk.qubits.reverse b
  rw [List.reverse_reverse] at h
  rw [evalL_coh_hs, show H_reg Wk = hl Wk.qubits from rfl, h]
  exact hs_perm (List.reverse_perm _).symm b

end

end Shor.VE2.Native
