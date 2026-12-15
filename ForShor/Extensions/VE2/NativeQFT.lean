import ForShor.Extensions.VE2.LoweredQFT
import ForShor.Extensions.VE2.LoweredPure

set_option warningAsError true

/-!
# Native parity-gradient QFT on the shared catalyst (VE-Q1d)

Adapted from `sf_runs/VE-Q1d/run1/lean/Final.lean`. The signed Boolean trace
tracks carry computation and uncomputation. Lifting it to the gradient state
and composing rows gives the coherent equality and `AndOK` in both directions.
-/

open Shor Shor.W1

namespace Shor.VE2.Native
namespace QFTProof

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-! ## Definitions -/

/-- Basis bits as a function. -/
private def sf_bits (b : qs.Basis) : ℕ → Bool := fun q => RegEncoding.bit q b

/-- Linear closure of the catalyst gradient states with clean catalyst-register and carries. -/
private inductive sf_GC (cat hel : Reg) : qs.State → Prop
  | zero : sf_GC cat hel 0
  | grad (y : qs.Basis) (h1 : RegEncoding.toNat cat y = 0) (h2 : RegEncoding.toNat hel y = 0) :
      sf_GC cat hel (Grad.gradState cat y)
  | add {ψ φ : qs.State} (hψ : sf_GC cat hel ψ) (hφ : sf_GC cat hel φ) : sf_GC cat hel (ψ + φ)
  | smul (a : ℂ) {ψ : qs.State} (hψ : sf_GC cat hel ψ) : sf_GC cat hel (a • ψ)

/-- Well-formedness (distinct wires) of a primitive. -/
private def sf_WFOp : NOp → Prop
  | .cx c t => c ≠ t
  | .cz a b => a ≠ b
  | .and c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .andAdj c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .When _ o => sf_WFOp o
  | _ => True

private def sf_WF (p : NProg) : Prop := ∀ o ∈ p, sf_WFOp o

/-- The classical primitives (basis-permuting up to a sign). -/
private def sf_Classical : NOp → Prop
  | .cx _ _ => True
  | .cz _ _ => True
  | .and .. => True
  | .andAdj .. => True
  | .rot _ 1 _ => True
  | _ => False

private def sf_ClassP (p : NProg) : Prop := ∀ o ∈ p, sf_Classical o

/-- Plain Boolean-function step of a classical primitive. -/
private def sf_stepS : NOp → (ℕ → Bool) → (ℕ → Bool)
  | .cx c t, s => Function.update s t (xor (s t) (s c))
  | .and c₁ c₂ t v₁ v₂, s => Function.update s t (xor (s t) (decide (s c₁ = v₁) && decide (s c₂ = v₂)))
  | .andAdj c₁ c₂ t v₁ v₂, s => Function.update s t (xor (s t) (decide (s c₁ = v₁) && decide (s c₂ = v₂)))
  | _, s => s

/-- Sign bit (`true` = `-1`) of a classical primitive. -/
private def sf_signS : NOp → (ℕ → Bool) → Bool
  | .cz a b, s => s a && s b
  | .rot q 1 _, s => s q
  | _, _ => false

/-- `runS`: plain Boolean interpreter. -/
private def sf_runS : NProg → (ℕ → Bool) → (ℕ → Bool)
  | [], s => s
  | o :: p, s => sf_runS p (sf_stepS o s)

/-- Accumulated sign (xor). -/
private def sf_signP : NProg → (ℕ → Bool) → Bool
  | [], _ => false
  | o :: p, s => xor (sf_signS o s) (sf_signP p (sf_stepS o s))

/-- Every `andAdj` has its target equal to the AND of its controls just before it. -/
private def sf_okF : NProg → (ℕ → Bool) → Prop
  | [], _ => True
  | o :: p, s =>
      (match o with
        | .andAdj c₁ c₂ t v₁ v₂ => s t = (decide (s c₁ = v₁) && decide (s c₂ = v₂))
        | _ => True) ∧ sf_okF p (sf_stepS o s)

/-- Every `and` has its target equal to the AND of its controls just after it. -/
private def sf_okP : NProg → (ℕ → Bool) → Prop
  | [], _ => True
  | o :: p, s =>
      (match o with
        | .and c₁ c₂ t v₁ v₂ =>
            sf_stepS o s t = (decide (sf_stepS o s c₁ = v₁) && decide (sf_stepS o s c₂ = v₂))
        | _ => True) ∧ sf_okP p (sf_stepS o s)

/-- Basis step of a classical primitive. -/
private def sf_stepB : NOp → qs.Basis → qs.Basis
  | .cx c t, b => cnotBasis c t b
  | .and c₁ c₂ t v₁ v₂, b => andB c₁ c₂ t v₁ v₂ b
  | .andAdj c₁ c₂ t v₁ v₂, b => andB c₁ c₂ t v₁ v₂ b
  | _, b => b

private def sf_runB : NProg → qs.Basis → qs.Basis
  | [], b => b
  | o :: p, b => sf_runB p (sf_stepB o b)

/-- Value of the bits `l_0, l_1, …` (least significant first) of a Boolean function. -/
private def sf_val (s : ℕ → Bool) (l : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range l.length, if s (gq l j) then 2 ^ j else 0

/-- Value `x` of the bits of `xs` (most significant first) in a basis state. -/
private def sf_xval (xs : List ℕ) (y : qs.Basis) : ℕ :=
  ∑ j ∈ Finset.range xs.length, if RegEncoding.bit (gq xs j) y then 2 ^ (xs.length - 1 - j) else 0

/-- Segment correctness of a native program against a lane-ve gate on the gradient closure. -/
private def sf_SegOK (cat hel : Reg) (p : NProg) (g : LowGate) : Prop :=
  ∀ ψ : qs.State, sf_GC cat hel ψ →
    LowerGateClass.evalL (NProg.coh p) ψ = LowerGateClass.evalL g ψ ∧ AndOK p ψ ∧
      sf_GC cat hel (LowerGateClass.evalL g ψ)

/-- The common hypotheses of `NativeQFTGrad`. -/
private def sf_Hyp (R cat hel : Reg) (b : ℕ) : Prop :=
  1 ≤ R.width ∧ 3 ≤ b ∧ b ≤ cat.width ∧ hel.width = b - 2 ∧ (R.qubits ++ cat.qubits ++ hel.qubits).Nodup

/-! ## N1 Linear toolkit -/

private theorem sf_evalL_sum (L : LowGate) {ι : Type*} (s : Finset ι) (f : ι → qs.State) :
    LowerGateClass.evalL L (∑ k ∈ s, f k) = ∑ k ∈ s, LowerGateClass.evalL L (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LowerGateClass.evalL_add, ih]

private theorem sf_coh_append (p q : NProg) (ψ : qs.State) :
    LowerGateClass.evalL (NProg.coh (p ++ q)) ψ =
      LowerGateClass.evalL (NProg.coh q) (LowerGateClass.evalL (NProg.coh p) ψ) := by
  induction p generalizing ψ with
  | nil => simp [NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    simp only [List.cons_append, NProg.coh, LowerGateClass.evalL_seq]
    rw [ih]

private theorem sf_AndOK_append (p q : NProg) (ψ : qs.State) :
    AndOK (p ++ q) ψ ↔ AndOK p ψ ∧ AndOK q (LowerGateClass.evalL (NProg.coh p) ψ) := by
  induction p generalizing ψ with
  | nil => simp [AndOK, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    simp only [List.cons_append, AndOK, NProg.coh, LowerGateClass.evalL_seq]
    rw [ih, and_assoc]

private theorem sf_AndOK_zero (p : NProg) (hp : sf_WF p) : AndOK p (0 : qs.State) := by
  induction p with
  | nil => trivial
  | cons o p ih =>
    have hw : sf_WFOp o := hp o (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · cases o with
      | andAdj c₁ c₂ t v₁ v₂ =>
        exact ⟨hw.1, hw.2.1, hw.2.2, CleanClosure.zero⟩
      | _ => trivial
    · rw [MGate.lowGate_evalL_zero_state]
      exact ih (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho'))

private theorem sf_AndOK_add (p : NProg) {ψ φ : qs.State} (h1 : AndOK p ψ) (h2 : AndOK p φ) :
    AndOK p (ψ + φ) := by
  induction p generalizing ψ φ with
  | nil => trivial
  | cons o p ih =>
    obtain ⟨a1, b1⟩ := h1
    obtain ⟨a2, b2⟩ := h2
    refine ⟨?_, ?_⟩
    · cases o with
      | andAdj c₁ c₂ t v₁ v₂ =>
        obtain ⟨x1, x2, x3, y1⟩ := a1
        obtain ⟨_, _, _, y2⟩ := a2
        exact ⟨x1, x2, x3, CleanClosure.add y1 y2⟩
      | _ => trivial
    · rw [LowerGateClass.evalL_add]
      exact ih b1 b2

private theorem sf_AndOK_smul (p : NProg) (a : ℂ) {ψ : qs.State} (h : AndOK p ψ) : AndOK p (a • ψ) := by
  induction p generalizing ψ with
  | nil => trivial
  | cons o p ih =>
    obtain ⟨a1, b1⟩ := h
    refine ⟨?_, ?_⟩
    · cases o with
      | andAdj c₁ c₂ t v₁ v₂ =>
        obtain ⟨x1, x2, x3, y1⟩ := a1
        exact ⟨x1, x2, x3, CleanClosure.smul a y1⟩
      | _ => trivial
    · rw [LowerGateClass.evalL_smul]
      exact ih b1

private theorem sf_AndOK_of_kets (p : NProg) (hp : sf_WF p) (P : qs.Basis → Prop)
    (hk : ∀ b, P b → AndOK p (qs.ket b)) {ψ : qs.State} (hψ : CleanClosure P ψ) : AndOK p ψ := by
  induction hψ with
  | zero => exact sf_AndOK_zero p hp
  | ket b h => exact hk b h
  | add _ _ ih1 ih2 => exact sf_AndOK_add p ih1 ih2
  | smul a _ ih => exact sf_AndOK_smul p a ih

/-! ## N2 Register glue (registers disjoint from the catalyst / carries) -/

section Register
omit [LowerGateClass qs]

private theorem sf_toNat_writeNat_disj {A B : Reg} (h : List.Disjoint A.qubits B.qubits) (v : ℕ) (y : qs.Basis) :
    RegEncoding.toNat A (RegEncoding.writeNat B v y) = RegEncoding.toNat A y := by
  exact Shor.W1.Lookup.toNat_writeNat_disjoint h v y

private theorem sf_writeNat_comm {A B : Reg} (h : List.Disjoint A.qubits B.qubits) (u v : ℕ) (y : qs.Basis) :
    RegEncoding.writeNat A u (RegEncoding.writeNat B v y) =
      RegEncoding.writeNat B v (RegEncoding.writeNat A u y) := by
  exact RegEncoding.writeNat_comm_of_disjoint A B h u v y

private theorem sf_bit_writeNat_out {A : Reg} {q : ℕ} (h : q ∉ A.qubits) (v : ℕ) (y : qs.Basis) :
    RegEncoding.bit q (RegEncoding.writeNat A v y) = RegEncoding.bit q y := by
  exact RegEncoding.bit_writeNat_out _ _ _ _ h

private theorem sf_bit_writeNat_get {A : Reg} (i : Fin A.width) {k : ℕ} (hk : k < 2 ^ A.width) (y : qs.Basis) :
    RegEncoding.bit (A.get i) (RegEncoding.writeNat A k y) = k.testBit i.1 := by
  exact RegEncoding.bit_writeNat_of_lt A k y hk i

end Register

/-! ## N3 The gradient closure under register-local gates -/

private theorem sf_evalL_zero (L : LowGate) : LowerGateClass.evalL L (0 : qs.State) = 0 :=
  MGate.lowGate_evalL_zero_state L

private theorem sf_bit_cnotBasis (c t p : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (cnotBasis c t b) =
      if c = t then RegEncoding.bit p b
      else if p = t then (RegEncoding.bit t b ^^ RegEncoding.bit c b) else RegEncoding.bit p b := by
  unfold cnotBasis
  by_cases hct : c = t
  · simp [hct]
  · rw [ite_eq_right hct, ite_eq_right hct]
    by_cases hc : RegEncoding.bit c b = true
    · rw [ite_eq_left hc]
      by_cases hp : p = t
      · subst hp
        rw [ite_eq_left rfl, bit_writeNat_qubitReg_self _ _ (by split_ifs <;> norm_num)]
        cases h : RegEncoding.bit p b <;> simp [hc]
      · rw [ite_eq_right hp]; exact bit_writeNat_qubitReg_ne hp _ _
    · rw [ite_eq_right hc]
      split_ifs with hp
      · subst hp; simp at hc; simp [hc]
      · rfl

private theorem sf_disj_qubitReg {A : Reg} {q : ℕ} (h : q ∉ A.qubits) :
    List.Disjoint A.qubits (qubitReg q).qubits := by
  intro a ha hb
  simp [qubitReg, Reg.singleton] at hb
  subst hb
  exact h ha

omit [LowerGateClass qs] in
private theorem sf_toNat_cnotBasis {A : Reg} {c t : ℕ} (ht : t ∉ A.qubits) (y : qs.Basis) :
    RegEncoding.toNat A (cnotBasis c t y) = RegEncoding.toNat A y := by
  unfold cnotBasis
  split_ifs <;> first | rfl | exact sf_toNat_writeNat_disj (sf_disj_qubitReg ht) _ _

private theorem sf_cnot_writeNat {cat : Reg} {c t : ℕ} (hc : c ∉ cat.qubits) (ht : t ∉ cat.qubits) (k : ℕ)
    (y : qs.Basis) :
    cnotBasis c t (RegEncoding.writeNat cat k y) = RegEncoding.writeNat cat k (cnotBasis c t y) := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p ∈ cat.qubits
  · rw [RegEncoding.bit_writeNat_in cat k (cnotBasis c t y) y p hp, sf_bit_cnotBasis]
    have hpt : p ≠ t := fun h => ht (h ▸ hp)
    simp [hpt]
  · simp only [sf_bit_cnotBasis, sf_bit_writeNat_out hp, sf_bit_writeNat_out hc, sf_bit_writeNat_out ht]

private theorem sf_Phase_grad {cat : Reg} {q : ℕ} (hq : q ∉ cat.qubits) (θ : Angle) (y : qs.Basis) :
    LowerGateClass.evalL (LowGate.Phase q θ) (Grad.gradState cat y) =
      (if RegEncoding.bit q y then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) else 1) •
        Grad.gradState cat y := by
  unfold Grad.gradState
  rw [sf_evalL_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LowerGateClass.evalL_smul, evalL_Phase_ket', sf_bit_writeNat_out hq, smul_comm]

private theorem sf_CNOT_grad {cat : Reg} {c t : ℕ} (hc : c ∉ cat.qubits) (ht : t ∉ cat.qubits) (y : qs.Basis) :
    LowerGateClass.evalL (LowGate.CNOT c t) (Grad.gradState cat y) = Grad.gradState cat (cnotBasis c t y) := by
  unfold Grad.gradState
  rw [sf_evalL_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_CNOT_ket, sf_cnot_writeNat hc ht]

private theorem sf_H_grad {cat : Reg} {q : ℕ} (hq : q ∉ cat.qubits) (y : qs.Basis) :
    LowerGateClass.evalL (LowGate.H q) (Grad.gradState cat y) =
      (1 / (Real.sqrt 2 : ℂ)) •
        (Grad.gradState cat (RegEncoding.writeNat (qubitReg q) 0 y) +
          (if RegEncoding.bit q y = true then (-1 : ℂ) else 1) •
            Grad.gradState cat (RegEncoding.writeNat (qubitReg q) 1 y)) := by
  have hd := sf_disj_qubitReg hq
  have hd' : List.Disjoint (qubitReg q).qubits cat.qubits := fun a ha hb => hd hb ha
  unfold Grad.gradState
  rw [sf_evalL_sum]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_H_ket, sf_bit_writeNat_out hq,
    sf_writeNat_comm hd' 0 k y, sf_writeNat_comm hd' 1 k y]
  module

private theorem sf_GC_Phase {cat hel : Reg} {q : ℕ} (hq : q ∉ cat.qubits ++ hel.qubits) (θ : Angle) {ψ : qs.State}
    (h : sf_GC cat hel ψ) : sf_GC cat hel (LowerGateClass.evalL (LowGate.Phase q θ) ψ) := by
  induction h with
  | zero => rw [sf_evalL_zero]; exact sf_GC.zero
  | grad y h1 h2 =>
    rw [sf_Phase_grad (fun h => hq (List.mem_append_left _ h))]
    exact sf_GC.smul _ (sf_GC.grad y h1 h2)
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact sf_GC.add ih1 ih2
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact sf_GC.smul a ih

private theorem sf_GC_CNOT {cat hel : Reg} {c t : ℕ} (hc : c ∉ cat.qubits ++ hel.qubits)
    (ht : t ∉ cat.qubits ++ hel.qubits) {ψ : qs.State} (h : sf_GC cat hel ψ) :
    sf_GC cat hel (LowerGateClass.evalL (LowGate.CNOT c t) ψ) := by
  induction h with
  | zero => rw [sf_evalL_zero]; exact sf_GC.zero
  | grad y h1 h2 =>
    rw [sf_CNOT_grad (fun h => hc (List.mem_append_left _ h)) (fun h => ht (List.mem_append_left _ h))]
    refine sf_GC.grad _ ?_ ?_
    · rw [sf_toNat_cnotBasis (fun h => ht (List.mem_append_left _ h))]; exact h1
    · rw [sf_toNat_cnotBasis (fun h => ht (List.mem_append_right _ h))]; exact h2
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact sf_GC.add ih1 ih2
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact sf_GC.smul a ih

private theorem sf_GC_H {cat hel : Reg} {q : ℕ} (hq : q ∉ cat.qubits ++ hel.qubits) {ψ : qs.State}
    (h : sf_GC cat hel ψ) : sf_GC cat hel (LowerGateClass.evalL (LowGate.H q) ψ) := by
  induction h with
  | zero => rw [sf_evalL_zero]; exact sf_GC.zero
  | grad y h1 h2 =>
    have hq1 : q ∉ cat.qubits := fun h => hq (List.mem_append_left _ h)
    have hq2 : q ∉ hel.qubits := fun h => hq (List.mem_append_right _ h)
    rw [sf_H_grad hq1]
    refine sf_GC.smul _ (sf_GC.add ?_ (sf_GC.smul _ ?_))
    · exact sf_GC.grad _ (by rw [sf_toNat_writeNat_disj (sf_disj_qubitReg hq1)]; exact h1)
        (by rw [sf_toNat_writeNat_disj (sf_disj_qubitReg hq2)]; exact h2)
    · exact sf_GC.grad _ (by rw [sf_toNat_writeNat_disj (sf_disj_qubitReg hq1)]; exact h1)
        (by rw [sf_toNat_writeNat_disj (sf_disj_qubitReg hq2)]; exact h2)
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact sf_GC.add ih1 ih2
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact sf_GC.smul a ih

/-! ## N4 Gate inverse laws on kets spans -/

private theorem sf_writeNat_qubitReg_idem (q v v' : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat (qubitReg q) v (RegEncoding.writeNat (qubitReg q) v' b) =
      RegEncoding.writeNat (qubitReg q) v b := by
  apply RegEncoding.basis_ext; intro p
  by_cases hp : p = q
  · subst hp
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  · rw [bit_writeNat_qubitReg_ne hp, bit_writeNat_qubitReg_ne hp, bit_writeNat_qubitReg_ne hp]

private theorem sf_writeNat_self (q : ℕ) (b : qs.Basis) :
    RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 1 else 0) b = b := by
  apply RegEncoding.basis_ext; intro p
  by_cases hp : p = q
  · subst hp
    rw [bit_writeNat_qubitReg_self _ _ (by split_ifs <;> norm_num)]
    cases RegEncoding.bit p b <;> simp
  · rw [bit_writeNat_qubitReg_ne hp]

private theorem sf_half_sq : ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [div_mul_div_comm, one_mul, h]

private theorem sf_H_H_ket (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (LowGate.H q) (LowerGateClass.evalL (LowGate.H q) (qs.ket b)) = qs.ket b := by
  have h2 := sf_half_sq
  have h3 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by rw [pow_two, ← one_div, h2]
  have h0 : RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 0 b) = false := by
    rw [bit_writeNat_qubitReg_self q 0 (by norm_num)]; simp
  have h1 : RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 1 b) = true := by
    rw [bit_writeNat_qubitReg_self q 1 (by norm_num)]; simp
  rw [LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
    LowerGateClass.evalL_smul, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_H_ket]
  simp only [sf_writeNat_qubitReg_idem, h0, h1]
  cases hb : RegEncoding.bit q b
  · have e : RegEncoding.writeNat (qubitReg q) 0 b = b := by simpa [hb] using sf_writeNat_self q b
    rw [e]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    match_scalars <;> first | ring1 | linear_combination 2 * h3
  · have e : RegEncoding.writeNat (qubitReg q) 1 b = b := by simpa [hb] using sf_writeNat_self q b
    rw [e]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    match_scalars <;> first | ring1 | linear_combination 2 * h3

private theorem sf_inv_H (q : ℕ) {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL (LowGate.H q) (LowerGateClass.evalL (LowGate.H q) ψ) = ψ := by
  induction h with
  | zero => rw [sf_evalL_zero, sf_evalL_zero]
  | ket b _ => exact sf_H_H_ket q b
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add, ih1, ih2]
  | smul a _ ih => rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, ih]

private theorem sf_inv_of_ket (L1 L2 : LowGate)
    (hk : ∀ b : qs.Basis, LowerGateClass.evalL L2 (LowerGateClass.evalL L1 (qs.ket b)) = qs.ket b)
    {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL L2 (LowerGateClass.evalL L1 ψ) = ψ := by
  induction h with
  | zero => rw [sf_evalL_zero, sf_evalL_zero]
  | ket b _ => exact hk b
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add, ih1, ih2]
  | smul a _ ih => rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, ih]

private theorem sf_cnot_invol {c t : ℕ} (hct : c ≠ t) (b : qs.Basis) : cnotBasis c t (cnotBasis c t b) = b := by
  apply RegEncoding.basis_ext; intro p
  by_cases hp : p = t
  · subst hp
    simp only [sf_bit_cnotBasis, hct, ite_false, ite_true]
    cases RegEncoding.bit p b <;> cases RegEncoding.bit c b <;> simp
  · simp only [sf_bit_cnotBasis, hct, hp, ite_false]

private theorem sf_inv_CNOT {c t : ℕ} (hct : c ≠ t) {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL (LowGate.CNOT c t) (LowerGateClass.evalL (LowGate.CNOT c t) ψ) = ψ :=
  sf_inv_of_ket _ _ (fun b => by
    rw [LowerGateClass.evalL_CNOT_ket, LowerGateClass.evalL_CNOT_ket, sf_cnot_invol hct]) h

private theorem sf_inv_Phase (q : ℕ) (θ : Angle) {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL (LowGate.Phase q (-θ)) (LowerGateClass.evalL (LowGate.Phase q θ) ψ) = ψ :=
  sf_inv_of_ket _ _ (fun b => by
    rw [evalL_Phase_ket', LowerGateClass.evalL_smul, evalL_Phase_ket', smul_smul]
    cases RegEncoding.bit q b
    · simp
    · simp only [ite_true, ← Complex.exp_add, Angle.toReal_neg]
      push_cast
      simp) h

private theorem sf_coh_single (o : NOp) (ψ : qs.State) :
    LowerGateClass.evalL (NProg.coh [o]) ψ = LowerGateClass.evalL o.coh ψ := by
  show LowerGateClass.evalL (o.coh ;; LowGate.id) ψ = _
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]

private theorem sf_andB_invol {c₁ c₂ t : ℕ} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (v₁ v₂ : Bool) (b : qs.Basis) :
    andB c₁ c₂ t v₁ v₂ (andB c₁ c₂ t v₁ v₂ b) = b := by
  unfold andB
  by_cases hc : ((RegEncoding.bit c₁ b == v₁) && (RegEncoding.bit c₂ b == v₂)) = true
  · rw [ite_eq_left hc, ite_eq_left (by rw [bit_flipB_ne h₁, bit_flipB_ne h₂]; exact hc), flipB_flipB]
  · rw [ite_eq_right hc, ite_eq_right hc]

private theorem sf_rotAngle_neg (j : ℕ) (ng : Bool) : rotAngle j (!ng) = -rotAngle j ng := by
  cases ng <;> simp [rotAngle, neg_div]

/-- Every primitive sends a ket into the ket span. -/
private theorem sf_cc_ket_op {o : NOp} (ho : sf_WFOp o) (b : qs.Basis) :
    CleanClosure (fun _ : qs.Basis => True) (LowerGateClass.evalL o.coh (qs.ket b)) := by
  induction o with
  | x q => exact (show LowerGateClass.evalL (LowGate.X q) (qs.ket b) = _ from evalL_X_flip q b) ▸ CleanClosure.ket _ trivial
  | cx c t =>
    show CleanClosure _ (LowerGateClass.evalL (LowGate.CNOT c t) (qs.ket b))
    rw [LowerGateClass.evalL_CNOT_ket]; exact CleanClosure.ket _ trivial
  | cz a c =>
    show CleanClosure _ (LowerGateClass.evalL (czL a c) (qs.ket b))
    rw [evalL_czL_ket ho]; exact CleanClosure.smul _ (CleanClosure.ket _ trivial)
  | h q =>
    show CleanClosure _ (LowerGateClass.evalL (LowGate.H q) (qs.ket b))
    rw [LowerGateClass.evalL_H_ket]
    exact CleanClosure.smul _ (CleanClosure.add (CleanClosure.ket _ trivial)
      (CleanClosure.smul _ (CleanClosure.ket _ trivial)))
  | rot q j ng =>
    show CleanClosure _ (LowerGateClass.evalL (LowGate.Phase q (rotAngle j ng)) (qs.ket b))
    rw [evalL_Phase_ket']; exact CleanClosure.smul _ (CleanClosure.ket _ trivial)
  | and c₁ c₂ t v₁ v₂ =>
    show CleanClosure _ (LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b))
    rw [evalL_andL_ket ho.1 ho.2.1 ho.2.2]; exact CleanClosure.ket _ trivial
  | andAdj c₁ c₂ t v₁ v₂ =>
    show CleanClosure _ (LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b))
    rw [evalL_andL_ket ho.1 ho.2.1 ho.2.2]; exact CleanClosure.ket _ trivial
  | meas q =>
    show CleanClosure _ (LowerGateClass.evalL LowGate.id (qs.ket b))
    rw [LowerGateClass.evalL_id]; exact CleanClosure.ket _ trivial
  | ffz f a c =>
    show CleanClosure _ (LowerGateClass.evalL LowGate.id (qs.ket b))
    rw [LowerGateClass.evalL_id]; exact CleanClosure.ket _ trivial
  | ffrot f q j ng =>
    show CleanClosure _ (LowerGateClass.evalL LowGate.id (qs.ket b))
    rw [LowerGateClass.evalL_id]; exact CleanClosure.ket _ trivial
  | When f o ih => exact ih ho

private theorem sf_cc_op {o : NOp} (ho : sf_WFOp o) {ψ : qs.State}
    (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    CleanClosure (fun _ : qs.Basis => True) (LowerGateClass.evalL o.coh ψ) := by
  induction h with
  | zero => rw [sf_evalL_zero]; exact CleanClosure.zero
  | ket b _ => exact sf_cc_ket_op ho b
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact CleanClosure.smul a ih

/-- Primitive-level inverse law: `coh (adjOp o)` undoes `coh o` on a ket span. -/
private theorem sf_inv_op {o : NOp} (ho : sf_WFOp o) {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL (NProg.coh [o.adjOp]) (LowerGateClass.evalL (NProg.coh [o]) ψ) = ψ := by
  rw [sf_coh_single, sf_coh_single]
  induction o generalizing ψ with
  | x q =>
    exact sf_inv_of_ket (LowGate.X q) (LowGate.X q) (fun b => by
      rw [evalL_X_flip, evalL_X_flip, flipB_flipB]) h
  | cx c t => exact sf_inv_CNOT ho h
  | cz a c =>
    exact sf_inv_of_ket (czL a c) (czL a c) (fun b => by
      rw [evalL_czL_ket ho, LowerGateClass.evalL_smul, evalL_czL_ket ho, smul_smul]
      cases RegEncoding.bit a b <;> cases RegEncoding.bit c b <;> simp [czSign]) h
  | h q => exact sf_inv_H q h
  | rot q j ng =>
    show LowerGateClass.evalL (LowGate.Phase q (rotAngle j (!ng))) (LowerGateClass.evalL (LowGate.Phase q (rotAngle j ng)) ψ) = ψ
    rw [sf_rotAngle_neg]; exact sf_inv_Phase q _ h
  | and c₁ c₂ t v₁ v₂ =>
    exact sf_inv_of_ket (andL c₁ c₂ t v₁ v₂) (andL c₁ c₂ t v₁ v₂) (fun b => by
      rw [evalL_andL_ket ho.1 ho.2.1 ho.2.2, evalL_andL_ket ho.1 ho.2.1 ho.2.2,
        sf_andB_invol ho.2.1 ho.2.2]) h
  | andAdj c₁ c₂ t v₁ v₂ =>
    exact sf_inv_of_ket (andL c₁ c₂ t v₁ v₂) (andL c₁ c₂ t v₁ v₂) (fun b => by
      rw [evalL_andL_ket ho.1 ho.2.1 ho.2.2, evalL_andL_ket ho.1 ho.2.1 ho.2.2,
        sf_andB_invol ho.2.1 ho.2.2]) h
  | meas q => show LowerGateClass.evalL LowGate.id (LowerGateClass.evalL LowGate.id ψ) = ψ; simp [LowerGateClass.evalL_id]
  | ffz f a c => show LowerGateClass.evalL LowGate.id (LowerGateClass.evalL LowGate.id ψ) = ψ; simp [LowerGateClass.evalL_id]
  | ffrot f q j ng => show LowerGateClass.evalL LowGate.id (LowerGateClass.evalL LowGate.id ψ) = ψ; simp [LowerGateClass.evalL_id]
  | When f o ih => exact ih ho h

/-- Program-level inverse law. -/
private theorem sf_inv_prog {p : NProg} (hp : sf_WF p) {ψ : qs.State} (h : CleanClosure (fun _ : qs.Basis => True) ψ) :
    LowerGateClass.evalL (NProg.coh (NProg.adj p)) (LowerGateClass.evalL (NProg.coh p) ψ) = ψ := by
  induction p generalizing ψ with
  | nil => simp [NProg.adj, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    have ho : sf_WFOp o := hp o (by simp)
    have hp' : sf_WF p := fun o' h' => hp o' (by simp [h'])
    have e : NProg.adj (o :: p) = NProg.adj p ++ [o.adjOp] := by simp [NProg.adj]
    have e2 : LowerGateClass.evalL (NProg.coh (o :: p)) ψ =
        LowerGateClass.evalL (NProg.coh p) (LowerGateClass.evalL (NProg.coh [o]) ψ) := by
      rw [sf_coh_single]; show LowerGateClass.evalL (o.coh ;; NProg.coh p) ψ = _
      rw [LowerGateClass.evalL_seq]
    rw [e, sf_coh_append, e2, ih hp' (by rw [sf_coh_single]; exact sf_cc_op ho h)]
    exact sf_inv_op ho h

/-! ## N5 Well-formedness -/

private theorem sf_gq_inj {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : gq l i = gq l j) : i = j := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff hl).1 h

private theorem gq_cross {l1 l2 : List ℕ} (h : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) {i j : ℕ} (hi : i < l1.length) (hj : j < l2.length) :
    gq l1 i ≠ gq l2 j := by
  intro e
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at e
  exact h _ (List.getElem_mem hi) _ (List.getElem_mem hj) e

private theorem sf_WFOp_adjOp (o : NOp) : sf_WFOp o.adjOp ↔ sf_WFOp o := by
  induction o with
  | When f o ih => simpa [NOp.adjOp, sf_WFOp] using ih
  | _ => simp [NOp.adjOp, sf_WFOp]

private theorem sf_WF_append {p q : NProg} : sf_WF (p ++ q) ↔ sf_WF p ∧ sf_WF q := by
  simp only [sf_WF, List.mem_append, or_imp, forall_and]

private theorem sf_WF_adj (p : NProg) : sf_WF (NProg.adj p) ↔ sf_WF p := by
  unfold sf_WF NProg.adj
  constructor
  · intro h o ho
    have := h o.adjOp (by simp only [List.mem_map, List.mem_reverse]; exact ⟨o, ho, rfl⟩)
    exact (sf_WFOp_adjOp o).1 this
  · intro h o ho
    simp only [List.mem_map, List.mem_reverse] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    exact (sf_WFOp_adjOp o').2 (h o' ho')

private theorem sf_WF_gradAddN {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (hcs : cs.length + 2 = b.length)
    (ha : 1 ≤ a.length) (hab : a.length + 1 ≤ b.length) (hb : 4 ≤ b.length) : sf_WF (gradAddN a b cs) := by
  have hnd' := List.nodup_append.1 hnd
  obtain ⟨hnab, hnc, hdisj⟩ := hnd'
  obtain ⟨_, _, hdab⟩ := List.nodup_append.1 hnab
  have hAB : ∀ {i j}, i < a.length → j < b.length → gq a i ≠ gq b j := fun {_ _} hi hj => gq_cross hdab hi hj
  have hdac : ∀ x ∈ a, ∀ y ∈ cs, x ≠ y := fun x hx y hy => hdisj x (List.mem_append_left _ hx) y hy
  have hdbc : ∀ x ∈ b, ∀ y ∈ cs, x ≠ y := fun x hx y hy => hdisj x (List.mem_append_right _ hx) y hy
  have hAC : ∀ {i j}, i < a.length → j < cs.length → gq a i ≠ gq cs j := fun {_ _} hi hj => gq_cross hdac hi hj
  have hCA : ∀ {i j}, i < a.length → j < cs.length → gq cs j ≠ gq a i := fun {_ _} hi hj => (gq_cross hdac hi hj).symm
  have hBC : ∀ {i j}, i < b.length → j < cs.length → gq b i ≠ gq cs j := fun {_ _} hi hj => gq_cross hdbc hi hj
  have hCB : ∀ {i j}, i < b.length → j < cs.length → gq cs j ≠ gq b i := fun {_ _} hi hj => (gq_cross hdbc hi hj).symm
  have hCC : ∀ {i j}, i < cs.length → j < cs.length → i ≠ j → gq cs i ≠ gq cs j := fun {_ _} hi hj hij h =>
    hij (sf_gq_inj hnc hi hj h)
  intro o ho
  simp only [gradAddN, gradAddTop, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_ite_nil_right, List.not_mem_nil, List.mem_reverse, or_false] at ho
  rcases ho with (((ho | ⟨d, hd, ho⟩) | ho) | ⟨d, hd, ho⟩) | ho
  · subst ho; refine ⟨hAB ?_ ?_, hAC ?_ ?_, hBC ?_ ?_⟩ <;> omega
  · rcases ho with ⟨hm, ho⟩ | ho | ho | ho
    · subst ho; apply hCA <;> omega
    · subst ho; apply hCB <;> omega
    · subst ho; by_cases hm : d + 1 < a.length
      · rw [ite_eq_left hm]; refine ⟨hAB ?_ ?_, hAC ?_ ?_, hBC ?_ ?_⟩ <;> omega
      · rw [ite_eq_right hm]; refine ⟨hCB ?_ ?_, hCC ?_ ?_ ?_, hBC ?_ ?_⟩ <;> omega
    · subst ho; apply hCC <;> omega
  · rcases ho with (⟨hm, ho⟩ | ho | ho | ho) | ⟨hm, ho | ho⟩
    · subst ho; apply hCA <;> omega
    · subst ho; apply hCB <;> omega
    · subst ho; by_cases hm : b.length - 2 < a.length
      · rw [ite_eq_left hm]; apply hAB <;> omega
      · rw [ite_eq_right hm]; apply hCB <;> omega
    · subst ho; trivial
    · subst ho; apply hCA <;> omega
    · subst ho; apply hAB <;> omega
  · rcases ho with ho | ho
    · subst ho; apply hCC <;> omega
    · by_cases hm : d + 1 < a.length
      · rw [ite_eq_left hm] at ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho | ho
        · subst ho; refine ⟨hAB ?_ ?_, hAC ?_ ?_, hBC ?_ ?_⟩ <;> omega
        · subst ho; apply hCA <;> omega
        · subst ho; apply hAB <;> omega
      · rw [ite_eq_right hm] at ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; refine ⟨hCB ?_ ?_, hCC ?_ ?_ ?_, hBC ?_ ?_⟩ <;> omega
  · rcases ho with ho | ho
    · subst ho; refine ⟨hAB ?_ ?_, hAC ?_ ?_, hBC ?_ ?_⟩ <;> omega
    · subst ho; apply hAB <;> omega

private theorem sf_WF_negGradN {xs cat hel : List ℕ} {p : ℕ} (hnd : (xs ++ cat ++ hel).Nodup) (hp : 2 ≤ p)
    (hL : p + xs.length - 1 ≤ cat.length) (hh : p + xs.length - 1 - 2 ≤ hel.length) :
    sf_WF (negGradN xs p cat hel) := by
  unfold negGradN
  by_cases h0 : xs = []
  · simp [h0, sf_WF]
  by_cases h3 : p + xs.length - 1 ≤ 3
  · rw [ite_eq_right h0, ite_eq_left h3]
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨i, _, rfl⟩ := ho
    trivial
  · rw [ite_eq_right h0, ite_eq_right h3]
    rw [sf_WF_adj]
    have hxl : 1 ≤ xs.length := List.length_pos_iff.2 h0
    have hperm : (xs.reverse ++ (cat.take (p + xs.length - 1)).reverse ++ hel.take (p + xs.length - 1 - 2)).Perm
        (xs ++ cat.take (p + xs.length - 1) ++ hel.take (p + xs.length - 1 - 2)) :=
      ((List.reverse_perm xs).append (List.reverse_perm _)).append (List.Perm.refl _)
    have hsub : (xs ++ cat.take (p + xs.length - 1) ++ hel.take (p + xs.length - 1 - 2)).Sublist
        (xs ++ cat ++ hel) :=
      ((List.Sublist.refl xs).append (List.take_sublist _ _)).append (List.take_sublist _ _)
    apply sf_WF_gradAddN (hperm.nodup_iff.2 (hnd.sublist hsub))
    · simp only [List.length_take, List.length_reverse]; omega
    · simpa using hxl
    · simp only [List.length_take, List.length_reverse]; omega
    · simp only [List.length_take, List.length_reverse]; omega

private theorem sf_WF_rowsN {cat hel : List ℕ} {b : ℕ} (hb : 3 ≤ b) (hB : b ≤ cat.length)
    (hh : hel.length = b - 2) (l : List ℕ) (hnd : (l ++ cat ++ hel).Nodup) : sf_WF (rowsN b cat hel l) := by
  induction l with
  | nil => intro o ho; simp [rowsN] at ho
  | cons q rest ih =>
    have hnd' : (rest ++ cat ++ hel).Nodup := by
      refine hnd.sublist ?_
      simp only [List.cons_append]
      exact List.sublist_cons_self _ _
    have hq : q ∉ rest.take (b - 2) := by
      intro hm
      have hm' := List.mem_of_mem_take hm
      have hqr : (q :: rest).Nodup := hnd.sublist (by
        simp only [List.cons_append]
        exact (List.Sublist.cons_cons _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) )
      have := (List.nodup_cons.1 hqr).1
      exact this hm'
    unfold rowsN
    simp only [List.append_assoc]
    rw [sf_WF_append, sf_WF_append, sf_WF_append, sf_WF_append]
    refine ⟨?_, ?_, ?_, ?_, ih hnd'⟩
    · intro o ho; simp at ho; subst ho; trivial
    · intro o ho
      simp only [List.mem_map] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      intro h; exact hq (h ▸ hj)
    · apply sf_WF_negGradN (p := 3)
      · refine ((hnd'.sublist ?_))
        exact ((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
      · omega
      · simp only [List.length_take]; omega
      · simp only [List.length_take]; omega
    · intro o ho
      simp only [List.mem_map, List.mem_reverse] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      intro h; exact hq (h ▸ hj)

private theorem sf_WF_qftN {qs' cat hel : List ℕ} {b : ℕ} (hnd : (qs' ++ cat ++ hel).Nodup) (hb : 3 ≤ b)
    (hB : b ≤ cat.length) (hh : hel.length = b - 2) : sf_WF (qftN qs' b cat hel) := by
  have hS : sf_WF (sLayerN qs') := by
    intro o ho; simp only [sLayerN, List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; trivial
  have hq1 : (qs'.take (b - 1) ++ cat ++ hel).Nodup :=
    hnd.sublist (((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
  have hq2 : (qs'.reverse.take (b - 1) ++ cat ++ hel).Nodup := by
    have hp : (qs'.reverse.take (b - 1) ++ cat ++ hel).Sublist (qs'.reverse ++ cat ++ hel) :=
      ((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
    exact (hnd.perm (((List.reverse_perm qs').symm.append (List.Perm.refl _)).append (List.Perm.refl _))).sublist hp
  unfold qftN
  rw [sf_WF_append, sf_WF_append, sf_WF_append, sf_WF_append]
  refine ⟨⟨⟨⟨hS, ?_⟩, ?_⟩, hS⟩, ?_⟩
  · apply sf_WF_negGradN (p := 2) hq1 le_rfl <;> simp only [List.length_take] <;> omega
  · exact sf_WF_rowsN hb hB hh qs' hnd
  · apply sf_WF_negGradN (p := 2) hq2 le_rfl <;> simp only [List.length_take, List.length_reverse] <;> omega

/-! ## N6 Classical step semantics -/

private theorem sf_exp_rot_one (ng : Bool) :
    Complex.exp (((Angle.toReal (rotAngle 1 ng) : ℝ) : ℂ) * Complex.I) = -1 := by
  cases ng
  · have : ((Angle.toReal (rotAngle 1 false) : ℝ) : ℂ) = (Real.pi : ℂ) := by
      simp [rotAngle, Angle.toReal]
    rw [this, Complex.exp_pi_mul_I]
  · have : ((Angle.toReal (rotAngle 1 true) : ℝ) : ℂ) = -(Real.pi : ℂ) := by
      simp [rotAngle, Angle.toReal]
    rw [this, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

private theorem sf_coh_ket_op {o : NOp} (hc : sf_Classical o) (hw : sf_WFOp o) (b : qs.Basis) :
    LowerGateClass.evalL (NProg.coh [o]) (qs.ket b) =
      (if sf_signS o (sf_bits b) then (-1 : ℂ) else 1) • qs.ket (sf_stepB o b) := by
  rw [sf_coh_single]
  cases o with
  | cx c t =>
    show LowerGateClass.evalL (LowGate.CNOT c t) (qs.ket b) = _
    rw [LowerGateClass.evalL_CNOT_ket]; simp [sf_signS, sf_stepB]
  | cz a c =>
    show LowerGateClass.evalL (czL a c) (qs.ket b) = _
    rw [evalL_czL_ket hw]
    simp [sf_signS, sf_stepB, sf_bits, czSign]
  | and c₁ c₂ t v₁ v₂ =>
    show LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b) = _
    rw [evalL_andL_ket hw.1 hw.2.1 hw.2.2]; simp [sf_signS, sf_stepB]
  | andAdj c₁ c₂ t v₁ v₂ =>
    show LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket b) = _
    rw [evalL_andL_ket hw.1 hw.2.1 hw.2.2]; simp [sf_signS, sf_stepB]
  | rot q j ng =>
    rcases j with _ | _ | j
    · simp [sf_Classical] at hc
    · show LowerGateClass.evalL (LowGate.Phase q (rotAngle 1 ng)) (qs.ket b) = _
      rw [evalL_Phase_ket', sf_exp_rot_one]
      simp [sf_signS, sf_stepB, sf_bits]
    · simp [sf_Classical] at hc
  | x q => simp [sf_Classical] at hc
  | h q => simp [sf_Classical] at hc
  | meas q => simp [sf_Classical] at hc
  | ffz f a c => simp [sf_Classical] at hc
  | ffrot f q j ng => simp [sf_Classical] at hc
  | When f o => simp [sf_Classical] at hc

private theorem sf_bits_andB (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (b : qs.Basis) :
    sf_bits (andB c₁ c₂ t v₁ v₂ b) =
      Function.update (sf_bits b) t
        (xor (sf_bits b t) (decide (sf_bits b c₁ = v₁) && decide (sf_bits b c₂ = v₂))) := by
  funext p
  have hdec : (decide (sf_bits b c₁ = v₁) && decide (sf_bits b c₂ = v₂)) =
      (RegEncoding.bit c₁ b == v₁ && RegEncoding.bit c₂ b == v₂) := by
    have key : ∀ x y v₁ v₂ : Bool, (decide (x = v₁) && decide (y = v₂)) = (x == v₁ && y == v₂) := by decide
    exact key _ _ _ _
  rw [hdec]
  simp only [sf_bits, andB, Function.update_apply]
  by_cases hp : p = t
  · by_cases hcond : (RegEncoding.bit c₁ b == v₁ && RegEncoding.bit c₂ b == v₂) = true <;>
      simp [hcond, hp]
  · by_cases hcond : (RegEncoding.bit c₁ b == v₁ && RegEncoding.bit c₂ b == v₂) = true <;>
      simp [hcond, bit_flipB, hp]

private theorem sf_bits_stepB {o : NOp} (hc : sf_Classical o) (hw : sf_WFOp o) (b : qs.Basis) :
    sf_bits (sf_stepB o b) = sf_stepS o (sf_bits b) := by
  cases o with
  | cx c t =>
    have hct : c ≠ t := hw
    funext p
    simp only [sf_bits, sf_stepB, sf_stepS, sf_bit_cnotBasis, hct, ite_false, Function.update_apply]
  | cz a c => rfl
  | and c₁ c₂ t v₁ v₂ => exact sf_bits_andB c₁ c₂ t v₁ v₂ b
  | andAdj c₁ c₂ t v₁ v₂ => exact sf_bits_andB c₁ c₂ t v₁ v₂ b
  | rot q j ng =>
    rcases j with _ | _ | j
    · simp [sf_Classical] at hc
    · rfl
    · simp [sf_Classical] at hc
  | x q => simp [sf_Classical] at hc
  | h q => simp [sf_Classical] at hc
  | meas q => simp [sf_Classical] at hc
  | ffz f a c => simp [sf_Classical] at hc
  | ffrot f q j ng => simp [sf_Classical] at hc
  | When f o => simp [sf_Classical] at hc

private theorem sf_coh_cons (o : NOp) (p : NProg) (ψ : qs.State) :
    LowerGateClass.evalL (NProg.coh (o :: p)) ψ =
      LowerGateClass.evalL (NProg.coh p) (LowerGateClass.evalL (NProg.coh [o]) ψ) := by
  rw [sf_coh_single]; show LowerGateClass.evalL (o.coh ;; NProg.coh p) ψ = _
  rw [LowerGateClass.evalL_seq]

private theorem sf_coh_ket_prog {p : NProg} (hc : sf_ClassP p) (hw : sf_WF p) (b : qs.Basis) :
    LowerGateClass.evalL (NProg.coh p) (qs.ket b) =
      (if sf_signP p (sf_bits b) then (-1 : ℂ) else 1) • qs.ket (sf_runB p b) := by
  induction p generalizing b with
  | nil => simp [NProg.coh, sf_signP, sf_runB, LowerGateClass.evalL_id]
  | cons o p ih =>
    have ho : sf_Classical o := hc o (by simp)
    have hwo : sf_WFOp o := hw o (by simp)
    have hc' : sf_ClassP p := fun o' h' => hc o' (by simp [h'])
    have hw' : sf_WF p := fun o' h' => hw o' (by simp [h'])
    rw [sf_coh_cons, sf_coh_ket_op ho hwo, LowerGateClass.evalL_smul, ih hc' hw', sf_bits_stepB ho hwo,
      smul_smul]
    show _ = (if xor (sf_signS o (sf_bits b)) (sf_signP p (sf_stepS o (sf_bits b))) then (-1 : ℂ) else 1) • _
    cases sf_signS o (sf_bits b) <;> cases sf_signP p (sf_stepS o (sf_bits b)) <;> simp [sf_runB]

private theorem sf_bits_runB {p : NProg} (hc : sf_ClassP p) (hw : sf_WF p) (b : qs.Basis) :
    sf_bits (sf_runB p b) = sf_runS p (sf_bits b) := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih =>
    have ho : sf_Classical o := hc o (by simp)
    have hwo : sf_WFOp o := hw o (by simp)
    have hc' : sf_ClassP p := fun o' h' => hc o' (by simp [h'])
    have hw' : sf_WF p := fun o' h' => hw o' (by simp [h'])
    show sf_bits (sf_runB p (sf_stepB o b)) = sf_runS p (sf_stepS o (sf_bits b))
    rw [ih hc' hw', sf_bits_stepB ho hwo]

private theorem sf_AndOK_ket {p : NProg} (hc : sf_ClassP p) (hw : sf_WF p) (b : qs.Basis)
    (hok : sf_okF p (sf_bits b)) : AndOK p (qs.ket b) := by
  induction p generalizing b with
  | nil => exact trivial
  | cons o p ih =>
    have ho : sf_Classical o := hc o (by simp)
    have hwo : sf_WFOp o := hw o (by simp)
    have hc' : sf_ClassP p := fun o' h' => hc o' (by simp [h'])
    have hw' : sf_WF p := fun o' h' => hw o' (by simp [h'])
    refine ⟨?_, ?_⟩
    · cases o with
      | andAdj c₁ c₂ t v₁ v₂ => exact ⟨hwo.1, hwo.2.1, hwo.2.2, CleanClosure.ket b hok.1⟩
      | cx c t => exact trivial
      | cz a c => exact trivial
      | and c₁ c₂ t v₁ v₂ => exact trivial
      | rot q j ng => exact trivial
      | x q => simp [sf_Classical] at ho
      | h q => simp [sf_Classical] at ho
      | meas q => simp [sf_Classical] at ho
      | ffz f a c => simp [sf_Classical] at ho
      | ffrot f q j ng => simp [sf_Classical] at ho
      | When f o => simp [sf_Classical] at ho
    · show AndOK p (LowerGateClass.evalL o.coh (qs.ket b))
      rw [← sf_coh_single, sf_coh_ket_op ho hwo]
      refine sf_AndOK_smul p _ (ih hc' hw' _ ?_)
      rw [sf_bits_stepB ho hwo]; exact hok.2

/-! ## N7 helpers -/

private theorem sf_runS_append7 (p q : NProg) (s : ℕ → Bool) : sf_runS (p ++ q) s = sf_runS q (sf_runS p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih => exact ih _

private theorem sf_signP_append (p q : NProg) (s : ℕ → Bool) :
    sf_signP (p ++ q) s = xor (sf_signP p s) (sf_signP q (sf_runS p s)) := by
  induction p generalizing s with
  | nil => simp [sf_signP, sf_runS]
  | cons o p ih => simp only [List.cons_append, sf_signP, ih, sf_runS, Bool.xor_assoc]

private theorem sf_okF_append7 (p q : NProg) (s : ℕ → Bool) :
    sf_okF (p ++ q) s ↔ sf_okF p s ∧ sf_okF q (sf_runS p s) := by
  induction p generalizing s with
  | nil => simp [sf_okF, sf_runS]
  | cons o p ih => simp only [List.cons_append, sf_okF, ih, sf_runS, and_assoc]

private theorem sf_okP_append (p q : NProg) (s : ℕ → Bool) :
    sf_okP (p ++ q) s ↔ sf_okP p s ∧ sf_okP q (sf_runS p s) := by
  induction p generalizing s with
  | nil => simp [sf_okP, sf_runS]
  | cons o p ih => simp only [List.cons_append, sf_okP, ih, sf_runS, and_assoc]

/-- A program maps `s` to `t` with sign `g`, all AND checks fine. -/
private def sf_Tr (p : NProg) (s t : ℕ → Bool) (g : Bool) : Prop :=
  sf_runS p s = t ∧ sf_signP p s = g ∧ sf_okF p s ∧ sf_okP p s

private theorem sf_Tr_append {p q : NProg} {s t u : ℕ → Bool} {g h : Bool} (h1 : sf_Tr p s t g) (h2 : sf_Tr q t u h) :
    sf_Tr (p ++ q) s u (xor g h) := by
  obtain ⟨r1, g1, f1, p1⟩ := h1
  obtain ⟨r2, g2, f2, p2⟩ := h2
  subst r1
  exact ⟨by rw [sf_runS_append7, r2], by rw [sf_signP_append, g1, g2],
    (sf_okF_append7 _ _ _).2 ⟨f1, f2⟩, (sf_okP_append _ _ _).2 ⟨p1, p2⟩⟩

/-- State built from register contents. -/
private def sf_mk (a b cs : List ℕ) (s : ℕ → Bool) (fa fb fc : ℕ → Bool) : ℕ → Bool := fun q =>
  if q ∈ a then fa (a.idxOf q) else if q ∈ b then fb (b.idxOf q) else if q ∈ cs then fc (cs.idxOf q) else s q

private theorem sf_idx {l : List ℕ} (hl : l.Nodup) {j : ℕ} (hj : j < l.length) : l.idxOf (gq l j) = j := by
  simp only [gq, List.getD_eq_getElem _ _ hj]; exact hl.idxOf_getElem j hj

private theorem sf_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : gq l j ∈ l := by
  simp only [gq, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

private theorem sf_eq_gq {l : List ℕ} {q : ℕ} (hq : q ∈ l) : gq l (l.idxOf q) = q := by
  have h := List.idxOf_lt_length_iff.2 hq
  simp only [gq, List.getD_eq_getElem _ _ h]; exact List.getElem_idxOf h

section mk
variable {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (s fa fb fc : ℕ → Bool)
include hnd

private theorem sf_nd : a.Nodup ∧ b.Nodup ∧ cs.Nodup ∧ (∀ x ∈ a, x ∉ b) ∧ (∀ x ∈ a, x ∉ cs) ∧ (∀ x ∈ b, x ∉ cs) := by
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨ha, hb, hab⟩, hc, h2⟩ := hnd
  refine ⟨ha, hb, hc, fun x hx hx' => hab x hx x hx' rfl, fun x hx hx' => h2 x (by simp [hx]) x hx' rfl,
    fun x hx hx' => h2 x (by simp [hx]) x hx' rfl⟩

private theorem sf_mk_a {j : ℕ} (hj : j < a.length) : sf_mk a b cs s fa fb fc (gq a j) = fa j := by
  have := sf_nd hnd
  unfold sf_mk; rw [ite_eq_left (sf_mem hj), sf_idx this.1 hj]

private theorem sf_mk_b {j : ℕ} (hj : j < b.length) : sf_mk a b cs s fa fb fc (gq b j) = fb j := by
  have := sf_nd hnd
  have hm := sf_mem hj
  have : gq b j ∉ a := fun h => this.2.2.2.1 _ h hm
  unfold sf_mk; rw [ite_eq_right this, ite_eq_left hm, sf_idx (sf_nd hnd).2.1 hj]

private theorem sf_mk_c {j : ℕ} (hj : j < cs.length) : sf_mk a b cs s fa fb fc (gq cs j) = fc j := by
  have := sf_nd hnd
  have hm := sf_mem hj
  have h1 : gq cs j ∉ a := fun h => this.2.2.2.2.1 _ h hm
  have h2 : gq cs j ∉ b := fun h => this.2.2.2.2.2 _ h hm
  unfold sf_mk; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hm, sf_idx this.2.2.1 hj]

private theorem sf_upd_a {j : ℕ} (hj : j < a.length) (v : Bool) :
    Function.update (sf_mk a b cs s fa fb fc) (gq a j) v = sf_mk a b cs s (Function.update fa j v) fb fc := by
  have hn := sf_nd hnd
  funext q
  by_cases hq : q = gq a j
  · subst hq; unfold sf_mk; rw [ite_eq_left (sf_mem hj), sf_idx hn.1 hj]; simp
  · rw [Function.update_of_ne hq]
    unfold sf_mk
    by_cases ha : q ∈ a
    · have : a.idxOf q ≠ j := fun h => hq (by rw [← h, sf_eq_gq ha])
      simp [ha, Function.update_of_ne this]
    · simp [ha]

private theorem sf_upd_b {j : ℕ} (hj : j < b.length) (v : Bool) :
    Function.update (sf_mk a b cs s fa fb fc) (gq b j) v = sf_mk a b cs s fa (Function.update fb j v) fc := by
  have hn := sf_nd hnd
  funext q
  by_cases hq : q = gq b j
  · subst hq
    have : gq b j ∉ a := fun h => hn.2.2.2.1 _ h (sf_mem hj)
    unfold sf_mk; rw [ite_eq_right this, ite_eq_left (sf_mem hj), sf_idx hn.2.1 hj]; simp
  · rw [Function.update_of_ne hq]
    unfold sf_mk
    by_cases ha : q ∈ a
    · simp [ha]
    by_cases hb : q ∈ b
    · have : b.idxOf q ≠ j := fun h => hq (by rw [← h, sf_eq_gq hb])
      simp [ha, hb, Function.update_of_ne this]
    · simp [ha, hb]

private theorem sf_upd_c {j : ℕ} (hj : j < cs.length) (v : Bool) :
    Function.update (sf_mk a b cs s fa fb fc) (gq cs j) v = sf_mk a b cs s fa fb (Function.update fc j v) := by
  have hn := sf_nd hnd
  funext q
  by_cases hq : q = gq cs j
  · subst hq
    have h1 : gq cs j ∉ a := fun h => hn.2.2.2.2.1 _ h (sf_mem hj)
    have h2 : gq cs j ∉ b := fun h => hn.2.2.2.2.2 _ h (sf_mem hj)
    unfold sf_mk; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (sf_mem hj), sf_idx hn.2.2.1 hj]; simp
  · rw [Function.update_of_ne hq]
    unfold sf_mk
    by_cases ha : q ∈ a
    · simp [ha]
    by_cases hb : q ∈ b
    · simp [ha, hb]
    by_cases hc : q ∈ cs
    · have : cs.idxOf q ≠ j := fun h => hq (by rw [← h, sf_eq_gq hc])
      simp [ha, hb, hc, Function.update_of_ne this]
    · simp [ha, hb, hc]

end mk

/-- Bits of `a` (zero beyond its length). -/
private def sf_x (a : List ℕ) (s : ℕ → Bool) (j : ℕ) : Bool := if j < a.length then s (gq a j) else false

/-- Carries. -/
private def sf_car (x y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (xor (x j) (sf_car x y j) && xor (y j) (sf_car x y j)) (sf_car x y j)

private def sf_Ua (a b : List ℕ) (s : ℕ → Bool) (d j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ d ∧ j < a.length then xor (sf_x a s j) (sf_car (sf_x a s) (fun i => s (gq b i)) j)
  else sf_x a s j

private def sf_Ub (a b : List ℕ) (s : ℕ → Bool) (d j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ d then xor (s (gq b j)) (sf_car (sf_x a s) (fun i => s (gq b i)) j) else s (gq b j)

private def sf_Uc (a b : List ℕ) (s : ℕ → Bool) (d j : ℕ) : Bool :=
  if j ≤ d then sf_car (sf_x a s) (fun i => s (gq b i)) (j + 1) else false

private def sf_Db (a b : List ℕ) (s : ℕ → Bool) (n d j : ℕ) : Bool :=
  if 1 ≤ j ∧ j ≤ d then xor (s (gq b j)) (sf_car (sf_x a s) (fun i => s (gq b i)) j)
  else if d < j ∧ j ≤ n then xor (xor (sf_x a s j) (s (gq b j))) (sf_car (sf_x a s) (fun i => s (gq b i)) j)
  else s (gq b j)

/-- One up-ladder block. -/
private def sf_upBlk (a b cs : List ℕ) (d' : ℕ) : NProg :=
  let m := a.length
  let ctl := fun d => if d < m then gq a d else gq cs (d - 1)
  let d := d' + 1
  (if d < m then [NOp.cx (gq cs (d - 1)) (gq a d)] else []) ++
    [NOp.cx (gq cs (d - 1)) (gq b d), NOp.and (ctl d) (gq b d) (gq cs d) true true,
      NOp.cx (gq cs (d - 1)) (gq cs d)]

/-- One down-ladder block. -/
private def sf_dnBlk (a b cs : List ℕ) (d' : ℕ) : NProg :=
  let m := a.length
  let d := d' + 1
  [NOp.cx (gq cs (d - 1)) (gq cs d)] ++
    (if d < m then
      [NOp.andAdj (gq a d) (gq b d) (gq cs d) true true, NOp.cx (gq cs (d - 1)) (gq a d),
        NOp.cx (gq a d) (gq b d)]
    else [NOp.andAdj (gq cs (d - 1)) (gq b d) (gq cs d) true true])

private theorem sf_gradAddN_eq (a b cs : List ℕ) :
    gradAddN a b cs = [NOp.and (gq a 0) (gq b 0) (gq cs 0) true true] ++
      (List.range (b.length - 3)).flatMap (sf_upBlk a b cs) ++ gradAddTop a b cs ++
      (List.range (b.length - 3)).reverse.flatMap (sf_dnBlk a b cs) ++
      [NOp.andAdj (gq a 0) (gq b 0) (gq cs 0) true true, NOp.cx (gq a 0) (gq b 0)] := rfl

local macro "qft_fin" : tactic => `(tactic| first | rfl | omega |
  (subst_vars; simp only [Bool.decide_eq_true, Bool.false_xor, Bool.xor_false]; done) |
  (subst_vars; simp only [Bool.decide_eq_true, Bool.false_xor, Bool.xor_false]; rfl))

private theorem sf_car_succ (x y : ℕ → Bool) (j : ℕ) :
    sf_car x y (j + 1) = xor (xor (x j) (sf_car x y j) && xor (y j) (sf_car x y j)) (sf_car x y j) := rfl

local macro "qft_bool" : tactic => `(tactic| ((try simp only [Bool.false_xor, Bool.xor_false, Bool.decide_eq_true]) <;> (try simp [Bool.xor_comm, Bool.xor_left_comm]) <;> done))

private theorem sf_car_f {x y : ℕ → Bool} {j : ℕ} (hx : x j = false) :
    sf_car x y (j + 1) = xor (sf_car x y j && xor (y j) (sf_car x y j)) (sf_car x y j) := by
  simp [sf_car, hx]

section blocks
variable {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (s : ℕ → Bool)
include hnd

private theorem sf_up_blk {k : ℕ} (hk : k + 1 < cs.length) (hb : cs.length + 2 = b.length) :
    sf_Tr (sf_upBlk a b cs k) (sf_mk a b cs s (sf_Ua a b s k) (sf_Ub a b s k) (sf_Uc a b s k))
      (sf_mk a b cs s (sf_Ua a b s (k + 1)) (sf_Ub a b s (k + 1)) (sf_Uc a b s (k + 1))) false := by
  have hk0 : k < cs.length := by omega
  have hkb : k + 1 < b.length := by omega
  unfold sf_upBlk
  by_cases hm : k + 1 < a.length
  · simp only [ite_eq_left hm, List.cons_append, List.nil_append, Nat.add_sub_cancel]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP, sf_mk_a hnd s _ _ _ hm,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_mk_c hnd s _ _ _ hk, sf_upd_a hnd s _ _ _ hm,
      sf_upd_b hnd s _ _ _ hkb, sf_upd_c hnd s _ _ _ hk]
    refine ⟨?_, rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_, trivial, trivial⟩
    · congr 1 <;> funext j <;>
        simp only [Function.update_apply, sf_Ua, sf_Ub, sf_Uc, Bool.decide_eq_true] <;>
        split_ifs <;> qft_fin
    · simp only [Function.update_apply, sf_Ua, sf_Ub, sf_Uc, Bool.decide_eq_true]
      split_ifs <;> qft_fin
  · have hx : sf_x a s (k + 1) = false := by simp [sf_x, hm]
    simp only [ite_eq_right hm, List.nil_append, Nat.add_sub_cancel]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_mk_c hnd s _ _ _ hk,
      sf_upd_b hnd s _ _ _ hkb, sf_upd_c hnd s _ _ _ hk]
    refine ⟨?_, rfl, ⟨trivial, trivial, trivial, trivial⟩, trivial, ?_, trivial, trivial⟩
    · congr 1 <;> funext j <;>
        simp only [Function.update_apply, sf_Ua, sf_Ub, sf_Uc, Bool.decide_eq_true] <;>
        split_ifs <;> first | qft_fin | (subst_vars; rw [sf_car_f hx]; simp only [Bool.decide_eq_true, Bool.false_xor])
    · simp only [Function.update_apply, sf_Ub, sf_Uc, Bool.decide_eq_true]
      split_ifs <;> qft_fin

private theorem sf_top {k : ℕ} (hk : k + 1 = cs.length) (hb : cs.length + 2 = b.length) :
    sf_Tr (gradAddTop a b cs) (sf_mk a b cs s (sf_Ua a b s k) (sf_Ub a b s k) (sf_Uc a b s k))
      (sf_mk a b cs s (sf_Ua a b s k) (sf_Db a b s (k + 1) k) (sf_Uc a b s k))
      (sf_car (sf_x a s) (fun i => s (gq b i)) (k + 2)) := by
  have hk0 : k < cs.length := by omega
  have hkb : k + 1 < b.length := by omega
  have hL : b.length - 2 = k + 1 := by omega
  unfold gradAddTop
  simp only [hL, Nat.add_sub_cancel]
  by_cases hm : k + 1 < a.length
  · simp only [ite_eq_left hm, List.cons_append, List.nil_append]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP, sf_mk_a hnd s _ _ _ hm,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_upd_a hnd s _ _ _ hm,
      sf_upd_b hnd s _ _ _ hkb]
    refine ⟨?_, ?_, by simp, by simp⟩
    · congr 1 <;> funext j <;>
        simp only [Function.update_apply, sf_Ua, sf_Ub, sf_Uc, sf_Db] <;>
        split_ifs <;> first | qft_fin | ((try subst_vars); qft_bool)
    · rw [sf_car_succ _ _ (k + 1)]; simp only [sf_Ua, sf_Ub, sf_Uc, Function.update_self]
      split_ifs <;> qft_fin
  · have hx : sf_x a s (k + 1) = false := by simp [sf_x, hm]
    simp only [ite_eq_right hm, List.nil_append, List.append_nil]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_upd_b hnd s _ _ _ hkb]
    refine ⟨?_, ?_, by simp, by simp⟩
    · congr 1; funext j
      simp only [Function.update_apply, sf_Ub, sf_Uc, sf_Db]
      split_ifs <;> first | qft_fin | ((try subst_vars); (try simp only [hx]); qft_bool)
    · rw [sf_car_succ _ _ (k + 1)]; simp only [sf_Ub, sf_Uc, Function.update_self, hx]
      split_ifs <;> qft_fin

private theorem sf_dn_blk {k : ℕ} (hk : k + 1 < cs.length) (hb : cs.length + 2 = b.length) :
    sf_Tr (sf_dnBlk a b cs k) (sf_mk a b cs s (sf_Ua a b s (k + 1)) (sf_Db a b s cs.length (k + 1)) (sf_Uc a b s (k + 1)))
      (sf_mk a b cs s (sf_Ua a b s k) (sf_Db a b s cs.length k) (sf_Uc a b s k)) false := by
  have hk0 : k < cs.length := by omega
  have hkb : k + 1 < b.length := by omega
  unfold sf_dnBlk
  by_cases hm : k + 1 < a.length
  · simp only [ite_eq_left hm, List.cons_append, List.nil_append, Nat.add_sub_cancel]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP, sf_mk_a hnd s _ _ _ hm,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_mk_c hnd s _ _ _ hk, sf_upd_a hnd s _ _ _ hm,
      sf_upd_b hnd s _ _ _ hkb, sf_upd_c hnd s _ _ _ hk]
    refine ⟨?_, by simp, ?_, by simp⟩
    · congr 1 <;> funext j <;>
        simp only [Function.update_apply, sf_Ua, sf_Db, sf_Uc] <;>
        split_ifs <;> first | qft_fin | ((try subst_vars); (try rw [sf_car_succ _ _ (k + 1)]); qft_bool)
    · simp only [and_true, true_and, Function.update_apply, sf_Ua, sf_Db, sf_Uc]
      split_ifs <;> first | qft_fin | (rw [sf_car_succ _ _ (k + 1)]; qft_bool)
  · have hx : sf_x a s (k + 1) = false := by simp [sf_x, hm]
    simp only [ite_eq_right hm, List.cons_append, List.nil_append, Nat.add_sub_cancel]
    simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP,
      sf_mk_b hnd s _ _ _ hkb, sf_mk_c hnd s _ _ _ hk0, sf_mk_c hnd s _ _ _ hk,
      sf_upd_c hnd s _ _ _ hk]
    refine ⟨?_, by simp, ?_, by simp⟩
    · congr 1 <;> funext j <;>
        simp only [Function.update_apply, sf_Ua, sf_Db, sf_Uc, Bool.decide_eq_true] <;>
        split_ifs <;> first
        | qft_fin
        | ((try subst_vars); (try rw [sf_car_f hx]); qft_bool)
        | obtain rfl : j = k + 1 := by omega
          simp [hx]
    · simp only [and_true, true_and, Function.update_apply, sf_Db, sf_Uc, Bool.decide_eq_true]
      split_ifs <;> first | qft_fin | (rw [sf_car_f hx]; qft_bool)

end blocks

/-! ## Arithmetic -/

private def sf_V (f : ℕ → Bool) (K : ℕ) : ℕ := ∑ j ∈ Finset.range K, if f j then 2 ^ j else 0

private theorem sf_V_succ (f : ℕ → Bool) (K : ℕ) : sf_V f (K + 1) = sf_V f K + (if f K then 2 ^ K else 0) := by
  simp [sf_V, Finset.sum_range_succ]

private theorem sf_V_lt (f : ℕ → Bool) (K : ℕ) : sf_V f K < 2 ^ K := by
  induction K with
  | zero => simp [sf_V]
  | succ K ih => rw [sf_V_succ, pow_succ]; split_ifs <;> omega

private theorem sf_V_testBit (f : ℕ → Bool) (K : ℕ) : ∀ i < K, (sf_V f K).testBit i = f i := by
  induction K with
  | zero => intro i hi; omega
  | succ K ih =>
    intro i hi
    rw [sf_V_succ]
    have hlt := sf_V_lt f K
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · split_ifs
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih i h]
      · rw [Nat.add_zero, ih i h]
    · subst h
      split_ifs with hf
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt, hf]; rfl
      · rw [Nat.add_zero, Nat.testBit_eq_false_of_lt hlt]; simp [hf]

private theorem sf_V_add (x y : ℕ → Bool) (K : ℕ) :
    sf_V x K + sf_V y K =
      sf_V (fun j => xor (xor (x j) (y j)) (sf_car x y j)) K + (if sf_car x y K then 2 ^ K else 0) := by
  induction K with
  | zero => simp [sf_V, sf_car]
  | succ K ih =>
    rw [sf_V_succ, sf_V_succ, sf_V_succ, sf_car_succ, pow_succ]
    have := ih
    generalize sf_V (fun j => xor (xor (x j) (y j)) (sf_car x y j)) K = Z at *
    generalize sf_V x K = X at *
    generalize sf_V y K = Y at *
    cases hx : x K <;> cases hy : y K <;> cases hc : sf_car x y K <;>
      simp only [hc, Bool.xor_true, Bool.xor_false, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ite_true, ite_false] at this ⊢ <;> omega

private theorem sf_add_testBit (x y : ℕ → Bool) (K : ℕ) (i : ℕ) (hi : i < K) :
    (sf_V x K + sf_V y K).testBit i = xor (xor (x i) (y i)) (sf_car x y i) := by
  rw [sf_V_add]
  split_ifs
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hi, sf_V_testBit _ _ i hi]
  · rw [Nat.add_zero, sf_V_testBit _ _ i hi]

private theorem sf_add_carry (x y : ℕ → Bool) (K : ℕ) :
    decide (2 ^ K ≤ sf_V x K + sf_V y K) = sf_car x y K := by
  rw [sf_V_add]
  have := sf_V_lt (fun j => xor (xor (x j) (y j)) (sf_car x y j)) K
  generalize sf_V (fun j => xor (xor (x j) (y j)) (sf_car x y j)) K = Z at *
  cases sf_car x y K <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

private theorem sf_V_stable (x : ℕ → Bool) (m : ℕ) (hx : ∀ j, m ≤ j → x j = false) :
    ∀ K, m ≤ K → sf_V x K = sf_V x m := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [sf_V_succ, ih, hx K hK]; simp

private theorem sf_val_eq_V (s : ℕ → Bool) (l : List ℕ) (K : ℕ) (f : ℕ → Bool) (hK : l.length = K)
    (hf : ∀ j < K, f j = s (gq l j)) : sf_val s l = sf_V f K := by
  unfold sf_val sf_V
  subst hK
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hf j (Finset.mem_range.1 hj)]

private theorem sf_gq_take7 (l : List ℕ) (n j : ℕ) (hj : j < n) : gq (l.take n) j = gq l j := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj]

/-! ## Assembly of the classical run -/

section assembly
variable {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (s : ℕ → Bool)

private theorem sf_mk_init (hclean : ∀ i < cs.length, s (gq cs i) = false) :
    sf_mk a b cs s (sf_x a s) (fun j => s (gq b j)) (fun _ => false) = s := by
  funext q
  unfold sf_mk
  by_cases ha : q ∈ a
  · have h := List.idxOf_lt_length_iff.2 ha
    rw [ite_eq_left ha, sf_x, ite_eq_left h, sf_eq_gq ha]
  by_cases hb : q ∈ b
  · rw [ite_eq_right ha, ite_eq_left hb]; exact congrArg s (sf_eq_gq hb)
  by_cases hc : q ∈ cs
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
    have h := List.idxOf_lt_length_iff.2 hc
    have := hclean _ h
    rw [sf_eq_gq hc] at this
    exact this.symm
  · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc]

include hnd

private theorem sf_init (ha : 0 < a.length) (hb : 0 < b.length) (hc : 0 < cs.length) :
    sf_Tr [NOp.and (gq a 0) (gq b 0) (gq cs 0) true true]
      (sf_mk a b cs s (sf_x a s) (fun j => s (gq b j)) (fun _ => false))
      (sf_mk a b cs s (sf_Ua a b s 0) (sf_Ub a b s 0) (sf_Uc a b s 0)) false := by
  simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP, sf_mk_a hnd s _ _ _ ha,
    sf_mk_b hnd s _ _ _ hb, sf_mk_c hnd s _ _ _ hc, sf_upd_c hnd s _ _ _ hc]
  refine ⟨?_, by simp, by simp, by simp⟩
  congr 1 <;> funext j <;> simp only [Function.update_apply, sf_Ua, sf_Ub, sf_Uc, Bool.decide_eq_true] <;>
    split_ifs <;> first | qft_fin | ((obtain rfl : j = 0 := by omega); rw [sf_car_succ]; simp [sf_car])

private theorem sf_final (ha : 0 < a.length) (hb : 0 < b.length) (hc : 0 < cs.length) :
    sf_Tr [NOp.andAdj (gq a 0) (gq b 0) (gq cs 0) true true, NOp.cx (gq a 0) (gq b 0)]
      (sf_mk a b cs s (sf_Ua a b s 0) (sf_Db a b s cs.length 0) (sf_Uc a b s 0))
      (sf_mk a b cs s (sf_x a s)
        (fun j => if j ≤ cs.length then xor (xor (sf_x a s j) (s (gq b j))) (sf_car (sf_x a s) (fun i => s (gq b i)) j)
          else s (gq b j)) (fun _ => false)) false := by
  simp only [sf_Tr, sf_runS, sf_stepS, sf_signP, sf_signS, sf_okF, sf_okP, sf_mk_a hnd s _ _ _ ha,
    sf_mk_b hnd s _ _ _ hb, sf_mk_c hnd s _ _ _ hc, sf_upd_c hnd s _ _ _ hc, sf_upd_b hnd s _ _ _ hb]
  refine ⟨?_, by simp, ?_, by simp⟩
  · congr 1 <;> funext j <;> simp only [Function.update_apply, sf_Ua, sf_Db, sf_Uc] <;>
      split_ifs <;> first | qft_fin | ((obtain rfl : j = 0 := by omega); simp [sf_car, Bool.xor_comm])
  · simp only [sf_Ua, sf_Db, sf_Uc]
    split_ifs <;> first | qft_fin | simp [sf_car]

private theorem sf_up_lad (hb : cs.length + 2 = b.length) : ∀ k, k + 1 ≤ cs.length →
    sf_Tr ((List.range k).flatMap (sf_upBlk a b cs))
      (sf_mk a b cs s (sf_Ua a b s 0) (sf_Ub a b s 0) (sf_Uc a b s 0))
      (sf_mk a b cs s (sf_Ua a b s k) (sf_Ub a b s k) (sf_Uc a b s k)) false := by
  intro k
  induction k with
  | zero => intro _; simp [sf_Tr, sf_runS, sf_signP, sf_okF, sf_okP]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact sf_Tr_append (ih (by omega)) (sf_up_blk hnd s (k := k) (by omega) hb)

private theorem sf_dn_lad (hb : cs.length + 2 = b.length) : ∀ k, k + 1 ≤ cs.length →
    sf_Tr ((List.range k).reverse.flatMap (sf_dnBlk a b cs))
      (sf_mk a b cs s (sf_Ua a b s k) (sf_Db a b s cs.length k) (sf_Uc a b s k))
      (sf_mk a b cs s (sf_Ua a b s 0) (sf_Db a b s cs.length 0) (sf_Uc a b s 0)) false := by
  intro k
  induction k with
  | zero => intro _; simp [sf_Tr, sf_runS, sf_signP, sf_okF, sf_okP]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    exact sf_Tr_append (sf_dn_blk hnd s (k := k) (by omega) hb) (ih (by omega))

end assembly

/-! ## N7 Arithmetic core: classical `gradAddN` on Boolean functions -/

private theorem sf_gradAddN_classical {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (hcs : cs.length + 2 = b.length)
    (ha : 1 ≤ a.length) (hab : a.length + 1 ≤ b.length) (hb : 4 ≤ b.length) (s : ℕ → Bool)
    (hclean : ∀ i < cs.length, s (gq cs i) = false) :
    (∀ i < b.length - 1, sf_runS (gradAddN a b cs) s (gq b i) =
        (sf_val s a + sf_val s (b.take (b.length - 1))).testBit i) ∧
    (∀ q, (∀ i < b.length - 1, q ≠ gq b i) → sf_runS (gradAddN a b cs) s q = s q) ∧
    sf_signP (gradAddN a b cs) s =
        decide (2 ^ (b.length - 1) ≤ sf_val s a + sf_val s (b.take (b.length - 1))) ∧
    sf_okF (gradAddN a b cs) s ∧ sf_okP (gradAddN a b cs) s := by
  obtain ⟨k, hk⟩ : ∃ k, cs.length = k + 1 := ⟨cs.length - 1, by omega⟩
  have hL3 : b.length - 3 = k := by omega
  have hL1 : b.length - 1 = k + 2 := by omega
  have h0a : 0 < a.length := by omega
  have h0b : 0 < b.length := by omega
  have h0c : 0 < cs.length := by omega
  have hD := sf_dn_lad hnd s hcs k (by omega)
  have hF0 := sf_final hnd s h0a h0b h0c
  rw [hk] at hD hF0
  have hT := sf_Tr_append (sf_Tr_append (sf_Tr_append (sf_Tr_append (sf_init hnd s h0a h0b h0c)
    (sf_up_lad hnd s hcs k (by omega))) (sf_top hnd s hk.symm hcs)) hD) hF0
  rw [sf_mk_init (a := a) (b := b) s hclean] at hT
  rw [sf_gradAddN_eq, hL3]
  obtain ⟨hR, hS, hF, hP⟩ := hT
  simp only [Bool.false_xor, Bool.xor_false] at hS
  -- the values
  have hA : sf_val s a = sf_V (sf_x a s) (k + 2) := by
    rw [sf_V_stable (sf_x a s) a.length (fun j hj => by simp [sf_x]; omega) (k + 2) (by omega)]
    exact sf_val_eq_V s a _ _ rfl (fun j hj => by simp [sf_x, hj])
  have hB : sf_val s (b.take (b.length - 1)) = sf_V (fun j => s (gq b j)) (k + 2) := by
    refine sf_val_eq_V s _ _ _ (by simp; omega) (fun j hj => ?_)
    rw [sf_gq_take7 _ _ _ (by omega)]
  rw [hR, hA, hB, hL1]
  refine ⟨fun i hi => ?_, fun q hq => ?_, ?_, hF, hP⟩
  · rw [sf_mk_b hnd s _ _ _ (by omega), sf_add_testBit _ _ _ _ hi, ite_eq_left (by omega)]
  · unfold sf_mk
    by_cases ha' : q ∈ a
    · have h := List.idxOf_lt_length_iff.2 ha'
      rw [ite_eq_left ha', sf_x, ite_eq_left h, sf_eq_gq ha']
    by_cases hb' : q ∈ b
    · rw [ite_eq_right ha', ite_eq_left hb']
      have h := List.idxOf_lt_length_iff.2 hb'
      have hi : ¬ b.idxOf q < k + 2 := fun hi => hq _ (by omega) (sf_eq_gq hb').symm
      dsimp only
      rw [ite_eq_right (by omega), sf_eq_gq hb']
    by_cases hc' : q ∈ cs
    · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_left hc']
      have h := List.idxOf_lt_length_iff.2 hc'
      have := hclean _ h
      rw [sf_eq_gq hc'] at this
      exact this.symm
    · rw [ite_eq_right ha', ite_eq_right hb', ite_eq_right hc']
  · rw [hS, sf_add_carry]

/-! ## N8 Ket form of the adder / subtractor -/

private theorem sf_sum_lt_aux (g : ℕ → Bool) (n : ℕ) : (∑ j ∈ Finset.range n, if g j then 2 ^ j else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private theorem sf_sum_testBit_aux (g : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range n, if g j then 2 ^ j else 0).testBit i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hT := sf_sum_lt_aux g n
    by_cases hin : i = n
    · subst hin
      by_cases hg : g i
      · rw [ite_eq_left hg, add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hT]; simp [hg]
      · rw [ite_eq_right hg, add_zero, Nat.testBit_eq_false_of_lt hT]; simp [hg]
    · have hi' : i < n := by omega
      by_cases hg : g n
      · rw [ite_eq_left hg, add_comm, Nat.testBit_two_pow_add_gt hi', ih hi']
      · rw [ite_eq_right hg, add_zero, ih hi']

private theorem sf_val_lt (s : ℕ → Bool) (l : List ℕ) : sf_val s l < 2 ^ l.length :=
  sf_sum_lt_aux (fun j => s (gq l j)) l.length

private theorem sf_val_testBit (s : ℕ → Bool) (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (sf_val s l).testBit i = s (gq l i) :=
  sf_sum_testBit_aux (fun j => s (gq l j)) l.length i hi

private theorem sf_val_eq (s : ℕ → Bool) (l : List ℕ) (v : ℕ) (hv : ∀ j < l.length, s (gq l j) = v.testBit j) :
    sf_val s l = v % 2 ^ l.length := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < l.length
  · rw [sf_val_testBit s l hi, hv i hi]; simp [hi]
  · have h1 : (sf_val s l).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (sf_val_lt s l) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1]; simp [hi]

private theorem sf_val_congr (s s' : ℕ → Bool) (l : List ℕ) (h : ∀ j < l.length, s (gq l j) = s' (gq l j)) :
    sf_val s l = sf_val s' l := by
  unfold sf_val
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.1 hj)]

private theorem sf_gq_take {l : List ℕ} {n i : ℕ} (h : i < n) : gq (l.take n) i = gq l i := by
  simp [gq, List.getD_eq_getElem?_getD, h]

private theorem sf_ClassP_gradAddN (a b cs : List ℕ) : sf_ClassP (gradAddN a b cs) := by
  intro o ho
  simp only [gradAddN, gradAddTop, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_ite_nil_right, List.not_mem_nil, List.mem_reverse, or_false] at ho
  rcases ho with (((ho | ⟨d, hd, ho⟩) | ho) | ⟨d, hd, ho⟩) | ho
  · subst ho; trivial
  · rcases ho with ⟨hm, ho⟩ | ho | ho | ho
    · subst ho; trivial
    · subst ho; trivial
    · subst ho; by_cases hm : d + 1 < a.length
      · rw [ite_eq_left hm]; trivial
      · rw [ite_eq_right hm]; trivial
    · subst ho; trivial
  · rcases ho with (⟨hm, ho⟩ | ho | ho | ho) | ⟨hm, ho | ho⟩
    · subst ho; trivial
    · subst ho; trivial
    · subst ho; by_cases hm : b.length - 2 < a.length
      · rw [ite_eq_left hm]; trivial
      · rw [ite_eq_right hm]; trivial
    · subst ho; trivial
    · subst ho; trivial
    · subst ho; trivial
  · rcases ho with ho | ho
    · subst ho; trivial
    · by_cases hm : d + 1 < a.length
      · rw [ite_eq_left hm] at ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho | ho <;> (subst ho; trivial)
      · rw [ite_eq_right hm] at ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; trivial
  · rcases ho with ho | ho <;> (subst ho; trivial)

private theorem sf_Classical_adjOp {o : NOp} (h : sf_Classical o) : sf_Classical o.adjOp := by
  cases o with
  | rot q j ng => rcases j with _ | _ | j <;> simp_all [sf_Classical, NOp.adjOp]
  | _ => simp_all [sf_Classical, NOp.adjOp]

private theorem sf_ClassP_adj {p : NProg} (h : sf_ClassP p) : sf_ClassP (NProg.adj p) := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  exact sf_Classical_adjOp (h o' ho')

private theorem sf_stepS_inv {o : NOp} (hc : sf_Classical o) (hw : sf_WFOp o) (s : ℕ → Bool) :
    sf_stepS o.adjOp (sf_stepS o s) = s := by
  cases o with
  | cx c t =>
    have hct : c ≠ t := hw
    funext p
    by_cases hp : p = t
    · subst hp; simp [sf_stepS, NOp.adjOp, hct]
    · simp [sf_stepS, NOp.adjOp, Function.update_apply, hp]
  | cz a c => rfl
  | and c₁ c₂ t v₁ v₂ =>
    obtain ⟨h1, h2, h3⟩ := hw
    funext p
    by_cases hp : p = t
    · subst hp; simp [sf_stepS, NOp.adjOp, h2, h3]
    · simp [sf_stepS, NOp.adjOp, Function.update_apply, hp]
  | andAdj c₁ c₂ t v₁ v₂ =>
    obtain ⟨h1, h2, h3⟩ := hw
    funext p
    by_cases hp : p = t
    · subst hp; simp [sf_stepS, NOp.adjOp, h2, h3]
    · simp [sf_stepS, NOp.adjOp, Function.update_apply, hp]
  | rot q j ng => rfl
  | x q => simp [sf_Classical] at hc
  | h q => simp [sf_Classical] at hc
  | meas q => simp [sf_Classical] at hc
  | ffz f a c => simp [sf_Classical] at hc
  | ffrot f q j ng => simp [sf_Classical] at hc
  | When f o => simp [sf_Classical] at hc

private theorem sf_runS_append (p q : NProg) (s : ℕ → Bool) : sf_runS (p ++ q) s = sf_runS q (sf_runS p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih => exact ih _

private theorem sf_okF_append (p q : NProg) (s : ℕ → Bool) :
    sf_okF (p ++ q) s ↔ sf_okF p s ∧ sf_okF q (sf_runS p s) := by
  induction p generalizing s with
  | nil => simp [sf_okF, sf_runS]
  | cons o p ih =>
    simp only [List.cons_append, sf_okF, sf_runS]
    rw [ih, and_assoc]

private theorem sf_runS_adj {p : NProg} (hc : sf_ClassP p) (hw : sf_WF p) (s : ℕ → Bool) :
    sf_runS (NProg.adj p) (sf_runS p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    have ho : sf_Classical o := hc o (by simp)
    have hwo : sf_WFOp o := hw o (by simp)
    have hc' : sf_ClassP p := fun o' h' => hc o' (by simp [h'])
    have hw' : sf_WF p := fun o' h' => hw o' (by simp [h'])
    have e : NProg.adj (o :: p) = NProg.adj p ++ [o.adjOp] := by simp [NProg.adj]
    rw [e, sf_runS_append]
    show sf_runS [o.adjOp] (sf_runS (NProg.adj p) (sf_runS p (sf_stepS o s))) = s
    rw [ih hc' hw']
    exact sf_stepS_inv ho hwo s

private theorem sf_okF_adj {p : NProg} (hc : sf_ClassP p) (hw : sf_WF p) {s : ℕ → Bool} (h : sf_okP p s) :
    sf_okF (NProg.adj p) (sf_runS p s) := by
  induction p generalizing s with
  | nil => trivial
  | cons o p ih =>
    have ho : sf_Classical o := hc o (by simp)
    have hwo : sf_WFOp o := hw o (by simp)
    have hc' : sf_ClassP p := fun o' h' => hc o' (by simp [h'])
    have hw' : sf_WF p := fun o' h' => hw o' (by simp [h'])
    have e : NProg.adj (o :: p) = NProg.adj p ++ [o.adjOp] := by simp [NProg.adj]
    rw [e, sf_okF_append]
    show sf_okF (NProg.adj p) (sf_runS p (sf_stepS o s)) ∧
      sf_okF [o.adjOp] (sf_runS (NProg.adj p) (sf_runS p (sf_stepS o s)))
    refine ⟨ih hc' hw' h.2, ?_⟩
    rw [sf_runS_adj hc' hw']
    cases o with
    | and c₁ c₂ t v₁ v₂ => exact ⟨h.1, trivial⟩
    | andAdj c₁ c₂ t v₁ v₂ => exact ⟨trivial, trivial⟩
    | cx c t => exact ⟨trivial, trivial⟩
    | cz a c => exact ⟨trivial, trivial⟩
    | rot q j ng => exact ⟨trivial, trivial⟩
    | x q => simp [sf_Classical] at ho
    | h q => simp [sf_Classical] at ho
    | meas q => simp [sf_Classical] at ho
    | ffz f a c => simp [sf_Classical] at ho
    | ffrot f q j ng => simp [sf_Classical] at ho
    | When f o => simp [sf_Classical] at ho

private theorem sf_exists_window (b : List ℕ) (hb : b.Nodup) (g : ℕ → Bool) (z : qs.Basis) :
    ∀ n ≤ b.length, ∃ y : qs.Basis, (∀ i < n, RegEncoding.bit (gq b i) y = g i) ∧
      ∀ q, (∀ i < n, q ≠ gq b i) → RegEncoding.bit q y = RegEncoding.bit q z := by
  intro n
  induction n with
  | zero => intro _; exact ⟨z, fun i hi => by omega, fun q _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨y, h1, h2⟩ := ih (by omega)
    have hne : ∀ i < n, gq b n ≠ gq b i := fun i hi h => by
      have := sf_gq_inj hb (by omega) (by omega) h; omega
    by_cases hh : RegEncoding.bit (gq b n) y = g n
    · refine ⟨y, fun i hi => ?_, fun q hq => h2 q (fun i hi => hq i (by omega))⟩
      by_cases hin : i = n
      · subst hin; exact hh
      · exact h1 i (by omega)
    · refine ⟨flipB (gq b n) y, fun i hi => ?_, fun q hq => ?_⟩
      · by_cases hin : i = n
        · subst hin; rw [bit_flipB_self]
          cases h' : RegEncoding.bit (gq b i) y <;> cases hg : g i <;> simp_all
        · rw [bit_flipB_ne (fun h => hne i (by omega) h.symm), h1 i (by omega)]
      · rw [bit_flipB_ne (hq n (by omega)), h2 q (fun i hi => hq i (by omega))]

/-- Preimage of a clean state under the adder. -/
private theorem sf_sub_pre {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (hcs : cs.length + 2 = b.length)
    (ha : 1 ≤ a.length) (hab : a.length + 1 ≤ b.length) (hb : 4 ≤ b.length) (z : qs.Basis)
    (hclean : ∀ i < cs.length, RegEncoding.bit (gq cs i) z = false) :
    ∃ x : qs.Basis, sf_runB (gradAddN a b cs) x = z ∧
      (∀ i < cs.length, RegEncoding.bit (gq cs i) x = false) ∧
      sf_signP (gradAddN a b cs) (sf_bits x) =
        decide (sf_val (sf_bits z) (b.take (b.length - 1)) < sf_val (sf_bits z) a) ∧
      sf_okP (gradAddN a b cs) (sf_bits x) ∧
      (∀ i < b.length - 1, RegEncoding.bit (gq b i) x =
        (sf_val (sf_bits z) (b.take (b.length - 1)) + 2 ^ (b.length - 1) - sf_val (sf_bits z) a).testBit i) ∧
      (∀ q, (∀ i < b.length - 1, q ≠ gq b i) → RegEncoding.bit q x = RegEncoding.bit q z) := by
  have hw := sf_WF_gradAddN hnd hcs ha hab hb
  have hc := sf_ClassP_gradAddN a b cs
  obtain ⟨hnab, hnc, hdisj⟩ := List.nodup_append.1 hnd
  obtain ⟨hna, hnb, hdab⟩ := List.nodup_append.1 hnab
  have hdbc : ∀ x ∈ b, ∀ y ∈ cs, x ≠ y := fun x hx y hy => hdisj x (List.mem_append_right _ hx) y hy
  set K := 2 ^ (b.length - 1) with hK
  set A := sf_val (sf_bits z) a with hA
  set Bz := sf_val (sf_bits z) (b.take (b.length - 1)) with hBz
  have hBzlt : Bz < K := by
    have := sf_val_lt (sf_bits z) (b.take (b.length - 1))
    rwa [List.length_take, min_eq_left (by omega)] at this
  have hAlt : A < K := lt_of_lt_of_le (sf_val_lt (sf_bits z) a) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨x, hx1, hx2⟩ := sf_exists_window b hnb (fun i => (Bz + K - A).testBit i) z (b.length - 1) (by omega)
  have hxa : ∀ j < a.length, RegEncoding.bit (gq a j) x = RegEncoding.bit (gq a j) z := by
    intro j hj
    apply hx2
    intro i hi
    exact gq_cross hdab hj (by omega)
  have hxc : ∀ j < cs.length, RegEncoding.bit (gq cs j) x = false := by
    intro j hj
    rw [hx2 _ (fun i hi => (gq_cross hdbc (by omega) hj).symm)]
    exact hclean j hj
  have hxA : sf_val (sf_bits x) a = A := sf_val_congr _ _ _ (fun j hj => hxa j hj)
  have hxB : sf_val (sf_bits x) (b.take (b.length - 1)) = (Bz + K - A) % K := by
    rw [sf_val_eq _ _ (Bz + K - A)]
    · rw [List.length_take, min_eq_left (by omega)]
    · intro j hj
      rw [List.length_take, min_eq_left (by omega)] at hj
      rw [sf_gq_take hj]; exact hx1 j hj
  obtain ⟨n1, n2, n3, n4, n5⟩ := sf_gradAddN_classical hnd hcs ha hab hb (sf_bits x) hxc
  rw [hxA, hxB] at n1 n3
  have hzb : ∀ i < b.length - 1, Bz.testBit i = RegEncoding.bit (gq b i) z := by
    intro i hi
    have := sf_val_testBit (sf_bits z) (b.take (b.length - 1)) (i := i)
      (by rw [List.length_take, min_eq_left (by omega)]; exact hi)
    rw [sf_gq_take hi] at this
    exact this
  -- arithmetic
  have hcase : (A ≤ Bz ∧ A + (Bz + K - A) % K = Bz) ∨ (Bz < A ∧ A + (Bz + K - A) % K = Bz + K) := by
    by_cases h : A ≤ Bz
    · left; refine ⟨h, ?_⟩
      have : Bz + K - A = (Bz - A) + K := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · right; refine ⟨by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hbits : ∀ i < b.length - 1, (A + (Bz + K - A) % K).testBit i = Bz.testBit i := by
    intro i hi
    rcases hcase with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]
    · rw [h, hK, add_comm, Nat.testBit_two_pow_add_gt hi]
  refine ⟨x, ?_, hxc, ?_, n5, ?_, hx2⟩
  · apply RegEncoding.basis_ext
    intro q
    have h2 := congrFun (sf_bits_runB hc hw x) q
    simp only [sf_bits] at h2
    rw [h2]
    by_cases hq : ∃ i, i < b.length - 1 ∧ q = gq b i
    · obtain ⟨i, hi, rfl⟩ := hq
      rw [n1 i hi, hbits i hi, hzb i hi]
    · push Not at hq
      rw [n2 q hq]
      exact hx2 q hq
  · rw [n3]
    rcases hcase with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [h]; simp; omega
    · rw [h]; simp; omega
  · exact hx1

/-- Subtractor (adjoint program) on clean-carry kets: window `(Bz + 2^(L-1) - A) mod 2^(L-1)`, sign = borrow. -/
private theorem sf_gradSub_ket {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (hcs : cs.length + 2 = b.length)
    (ha : 1 ≤ a.length) (hab : a.length + 1 ≤ b.length) (hb : 4 ≤ b.length) (z : qs.Basis)
    (hclean : ∀ i < cs.length, RegEncoding.bit (gq cs i) z = false) :
    ∃ z' : qs.Basis,
      LowerGateClass.evalL (NProg.coh (NProg.adj (gradAddN a b cs))) (qs.ket z) =
        (if decide (sf_val (sf_bits z) (b.take (b.length - 1)) < sf_val (sf_bits z) a)
          then (-1 : ℂ) else 1) • qs.ket z' ∧
      (∀ i < b.length - 1, RegEncoding.bit (gq b i) z' =
        (sf_val (sf_bits z) (b.take (b.length - 1)) + 2 ^ (b.length - 1) - sf_val (sf_bits z) a).testBit i) ∧
      (∀ q, (∀ i < b.length - 1, q ≠ gq b i) → RegEncoding.bit q z' = RegEncoding.bit q z) := by
  have hw := sf_WF_gradAddN hnd hcs ha hab hb
  have hc := sf_ClassP_gradAddN a b cs
  obtain ⟨x, hrun, hxc, hsg, hok, hxb, hxo⟩ := sf_sub_pre hnd hcs ha hab hb z hclean
  refine ⟨x, ?_, hxb, hxo⟩
  have h1 := sf_coh_ket_prog hc hw x
  rw [hrun, hsg] at h1
  have h2 := sf_inv_prog hw (CleanClosure.ket x trivial : CleanClosure (fun _ : qs.Basis => True) (qs.ket x))
  rw [h1, LowerGateClass.evalL_smul] at h2
  split_ifs at h2 ⊢ with hlt
  · rw [← h2, smul_smul]; simp
  · rw [← h2, smul_smul]; simp

/-! ## N9 helpers -/

/-- mixed-radix testBit -/
private theorem sf_testBit_decomp (s w low W t i : ℕ) (hlow : low < 2 ^ s) (hW : W < 2 ^ w) :
    Nat.testBit (low + 2 ^ s * (W + 2 ^ w * t)) i =
      if i < s then Nat.testBit low i
      else if i < s + w then Nat.testBit W (i - s)
      else Nat.testBit t (i - s - w) := by
  have hmod : (low + 2 ^ s * (W + 2 ^ w * t)) % 2 ^ s = low := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  have hdiv : (low + 2 ^ s * (W + 2 ^ w * t)) / 2 ^ s = W + 2 ^ w * t := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  by_cases h1 : i < s
  · have := Nat.testBit_mod_two_pow (low + 2 ^ s * (W + 2 ^ w * t)) s i
    rw [hmod] at this
    rw [ite_eq_left h1, this]; simp [h1]
  · rw [ite_eq_right h1]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + s := ⟨i - s, by omega⟩
    rw [← Nat.testBit_div_two_pow, hdiv]
    have e : i' + s - s = i' := by omega
    by_cases h2 : i' < w
    · rw [ite_eq_left (by omega), e]
      have : (W + 2 ^ w * t) % 2 ^ w = W := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hW]
      have h3 := Nat.testBit_mod_two_pow (W + 2 ^ w * t) w i'
      rw [this] at h3
      rw [h3]; simp [h2]
    · rw [ite_eq_right (by omega)]
      obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + w := ⟨i' - w, by omega⟩
      have : (W + 2 ^ w * t) / 2 ^ w = t := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hW, zero_add]
      rw [← Nat.testBit_div_two_pow, this]
      congr 1; omega

private theorem sf_sum_testBit (n w : ℕ) :
    ∑ j ∈ Finset.range w, (if Nat.testBit n j then 2 ^ j else 0) = n % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    have : n / 2 ^ w % 2 = if Nat.testBit n w then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h]
    rw [this]; split_ifs <;> simp [mul_comm]

/-- the arithmetic of the kick -/
private def sf_tau (m M A k : ℕ) : ℕ := k % m + m * ((k / m % M + M - A) % M + M * (k / m / M))

private theorem sf_tau_val (m M A k : ℕ) (hM : 0 < M) (hA : A < M) :
    (sf_tau m M A k : ℤ) = k - A * m + (if k / m % M < A then (m * M : ℤ) else 0) := by
  unfold sf_tau
  have hk := Nat.div_add_mod k m
  have hq := Nat.div_add_mod (k / m) M
  have hr : k / m % M < M := Nat.mod_lt _ hM
  generalize k / m % M = r at *
  generalize k % m = low at *
  generalize k / m / M = t at *
  generalize k / m = q at *
  have e1 : k = low + m * (M * t + r) := by rw [hq]; omega
  by_cases h : r < A
  · have : (r + M - A) % M = r + M - A := Nat.mod_eq_of_lt (by omega)
    rw [this, ite_eq_left h]
    zify [show A ≤ r + M by omega] at e1 ⊢
    linear_combination (-1 : ℤ) * e1
  · have : (r + M - A) % M = r - A := by
      rw [show r + M - A = (r - A) + M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this, ite_eq_right h]
    zify [show A ≤ r by omega] at e1 ⊢
    linear_combination (-1 : ℤ) * e1

private theorem sf_tau_lt (m M A k : ℕ) (hm : 0 < m) (hM : 0 < M) (hk : k < m * (M * 2)) :
    sf_tau m M A k < m * (M * 2) := by
  unfold sf_tau
  have h1 : k / m / M < 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; linarith
  have h2 : (k / m % M + M - A) % M < M := Nat.mod_lt _ hM
  have h3 : k % m < m := Nat.mod_lt _ hm
  have : (k / m % M + M - A) % M + M * (k / m / M) < M * 2 := by nlinarith
  nlinarith

private theorem sf_tau_inj (m M A : ℕ) (hm : 0 < m) (hM : 0 < M) (hA : A < M) {k k' : ℕ}
    (h : sf_tau m M A k = sf_tau m M A k') : k = k' := by
  unfold sf_tau at h
  have hl : ∀ k : ℕ, k % m < m := fun k => Nat.mod_lt _ hm
  have hW : ∀ k : ℕ, (k / m % M + M - A) % M < M := fun k => Nat.mod_lt _ hM
  have uniq : ∀ (a b c a' b' c' : ℕ), a < m → a' < m → b < M → b' < M →
      a + m * (b + M * c) = a' + m * (b' + M * c') → a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' ha ha' hb hb' he
    have e1 : a = a' := by
      have := congrArg (· % m) he
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
    subst e1
    have he2 : b + M * c = b' + M * c' := by
      have := Nat.add_left_cancel he
      exact Nat.eq_of_mul_eq_mul_left hm this
    have e2 : b = b' := by
      have := congrArg (· % M) he2
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using this
    subst e2
    refine ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hM (by omega)⟩
  obtain ⟨e1, e2, e3⟩ := uniq _ _ _ _ _ _ (hl k) (hl k') (hW k) (hW k') h
  have hk1 := Nat.div_add_mod k m
  have hq1 := Nat.div_add_mod (k / m) M
  have hk2 := Nat.div_add_mod k' m
  have hq2 := Nat.div_add_mod (k' / m) M
  have hr : k / m % M < M := Nat.mod_lt _ hM
  have hr' : k' / m % M < M := Nat.mod_lt _ hM
  generalize k / m % M = r at *
  generalize k' / m % M = r' at *
  have er : r = r' := by
    by_cases h1 : r < A <;> by_cases h2 : r' < A
    · rw [Nat.mod_eq_of_lt (by omega : r + M - A < M), Nat.mod_eq_of_lt (by omega : r' + M - A < M)] at e2; omega
    · rw [Nat.mod_eq_of_lt (by omega : r + M - A < M),
        show r' + M - A = (r' - A) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r' - A < M)] at e2
      omega
    · rw [Nat.mod_eq_of_lt (by omega : r' + M - A < M),
        show r + M - A = (r - A) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - A < M)] at e2
      omega
    · rw [show r + M - A = (r - A) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - A < M),
        show r' + M - A = (r' - A) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r' - A < M)] at e2
      omega
  subst er
  have : k / m = k' / m := by rw [← hq1, ← hq2, e3]
  rw [← hk1, ← hk2, this, e1]

private theorem sf_coef (B L A k τ : ℕ) (hL : 1 ≤ L) (hLB : L ≤ B) (bor : Bool)
    (hτ : (τ : ℤ) = k - A * 2 ^ (B - L) + (if bor then (2 : ℤ) ^ (B - 1) else 0)) :
    Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ B : ℝ) * Complex.I) * (if bor then (-1 : ℂ) else 1) =
      Complex.exp (-(2 * Real.pi * (A : ℝ) / 2 ^ L : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (τ : ℝ) / 2 ^ B : ℝ) * Complex.I) := by
  have hB : (2 : ℝ) ^ B = 2 ^ (B - L) * 2 ^ L := by rw [← pow_add]; congr 1; omega
  have hB1 : (2 : ℝ) ^ B = 2 ^ (B - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hτR : (τ : ℝ) = k - A * 2 ^ (B - L) + (if bor then (2 : ℝ) ^ (B - 1) else 0) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hτ
    simpa [apply_ite (Int.cast : ℤ → ℝ)] using this
  rw [← Complex.exp_add]
  cases bor
  · simp only [Bool.false_eq_true, ite_false, mul_one, add_zero] at hτR ⊢
    congr 1
    rw [hτR]; push_cast
    have h1 : (2 : ℂ) ^ B = 2 ^ (B - L) * 2 ^ L := by
      have := congrArg (fun z : ℝ => (z : ℂ)) hB; simpa using this
    have h2 : (2 : ℂ) ^ (B - L) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h3 : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h1]; field_simp; ring
  · simp only [ite_true] at hτR ⊢
    have : Complex.exp (-(2 * Real.pi * (A : ℝ) / 2 ^ L : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (τ : ℝ) / 2 ^ B : ℝ) * Complex.I) =
        Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ B : ℝ) * Complex.I) * (-1) := by
      have e : -(2 * Real.pi * (A : ℝ) / 2 ^ L : ℝ) * Complex.I + (-(2 * Real.pi * (τ : ℝ) / 2 ^ B : ℝ) * Complex.I)
          = -(2 * Real.pi * (k : ℝ) / 2 ^ B : ℝ) * Complex.I + (-(Real.pi : ℝ) * Complex.I) := by
        rw [hτR]; push_cast
        have h1 : (2 : ℂ) ^ B = 2 ^ (B - L) * 2 ^ L := by
          have := congrArg (fun z : ℝ => (z : ℂ)) hB; simpa using this
        have h1' : (2 : ℂ) ^ B = 2 ^ (B - 1) * 2 := by
          have := congrArg (fun z : ℝ => (z : ℂ)) hB1; simpa using this
        have h2 : (2 : ℂ) ^ (B - L) ≠ 0 := pow_ne_zero _ two_ne_zero
        have h3 : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
        have h4 : (2 : ℂ) ^ (B - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
        have h5 : (2 : ℂ) ^ B ≠ 0 := pow_ne_zero _ two_ne_zero
        have h6 : (2 : ℂ) ^ L * 2 ^ (B - L) = 2 * 2 ^ (B - 1) := by rw [h1'] at h1; linear_combination -h1
        rw [h1'] at h5 ⊢
        field_simp
        linear_combination (A : ℂ) * h6
      rw [← Complex.exp_add, e, Complex.exp_add]
      have : Complex.exp (-(Real.pi : ℝ) * Complex.I) = -1 := by
        have := Complex.exp_pi_mul_I
        rw [show (-(Real.pi : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_neg, this]; norm_num
      rw [this]
    rw [← Complex.exp_add] at this; rw [← this]

private theorem sf_gq_eq (l : List ℕ) {i : ℕ} (hi : i < l.length) : gq l i = l[i] := by
  simp [gq, List.getD_eq_getElem?_getD, hi]

private theorem sf_gq_reverse (l : List ℕ) {j : ℕ} (hj : j < l.length) :
    gq l.reverse j = gq l (l.length - 1 - j) := by
  rw [sf_gq_eq _ (by simpa using hj), sf_gq_eq _ (by omega)]
  simp [List.getElem_reverse]

private theorem sf_gq_window (l : List ℕ) {L j : ℕ} (hL : L ≤ l.length) (hj : j < L) :
    gq ((l.reverse.take L).reverse) j = gq l (l.length - L + j) := by
  have h1 : ((l.reverse.take L).reverse).length = L := by simp; omega
  rw [sf_gq_eq _ (by omega), sf_gq_eq _ (by omega)]
  simp [List.getElem_reverse, List.getElem_take]
  congr 1; omega

private theorem sf_sum_lt (n : ℕ) (f : ℕ → Bool) :
    ∑ j ∈ Finset.range n, (if f j then 2 ^ j else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

omit [LowerGateClass qs] in
private theorem sf_xval_eq (xs : List ℕ) (y : qs.Basis) :
    sf_xval xs y = sf_val (sf_bits y) xs.reverse := by
  unfold sf_xval sf_val
  rw [List.length_reverse, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj := Finset.mem_range.1 hj
  rw [sf_gq_reverse _ (by omega)]
  simp only [sf_bits]
  have : xs.length - 1 - (xs.length - 1 - j) = j := by omega
  rw [this]
  congr 1

private theorem sf_kick_step {xs : List ℕ} {p : ℕ} {cat hel : Reg} (hp : 2 ≤ p) (hxs : xs ≠ [])
    (hnd : (xs ++ cat.qubits ++ hel.qubits).Nodup) (hL4 : 4 ≤ p + xs.length - 1)
    (hLB : p + xs.length - 1 ≤ cat.width) (hLh : p + xs.length - 1 - 2 ≤ hel.width)
    (y : qs.Basis) (h2 : RegEncoding.toNat hel y = 0)
    (k : ℕ) (hk : k < 2 ^ cat.width) :
    LowerGateClass.evalL (NProg.coh (negGradN xs p cat.qubits.reverse hel.qubits))
        (qs.ket (RegEncoding.writeNat cat k y)) =
      (if decide (k / 2 ^ (cat.width - (p + xs.length - 1)) % 2 ^ (p + xs.length - 1 - 1) < sf_xval xs y)
        then (-1 : ℂ) else 1) •
      qs.ket (RegEncoding.writeNat cat
        (sf_tau (2 ^ (cat.width - (p + xs.length - 1))) (2 ^ (p + xs.length - 1 - 1)) (sf_xval xs y) k) y) := by
  have hneg : negGradN xs p cat.qubits.reverse hel.qubits =
      NProg.adj (gradAddN xs.reverse ((cat.qubits.reverse.take (p + xs.length - 1)).reverse)
        (hel.qubits.take (p + xs.length - 1 - 2))) := by
    simp [negGradN, hxs, show ¬ (p + xs.length - 1 ≤ 3) by omega]
  rw [hneg]
  have hnL : xs.length + 1 ≤ p + xs.length - 1 := by omega
  have hxne : 1 ≤ xs.length := List.length_pos_iff.2 hxs
  have hBw : cat.width = cat.qubits.length := rfl
  have hHw : hel.width = hel.qubits.length := rfl
  simp only [List.nodup_append] at hnd
  obtain ⟨⟨hxn, hcn, hxc⟩, hhn, hxch⟩ := hnd
  have hxcat : ∀ q ∈ xs, q ∉ cat.qubits := fun q hq hq' => hxc q hq q hq' rfl
  have hchel : ∀ q ∈ cat.qubits, q ∉ hel.qubits := fun q hq hq' =>
    hxch q (List.mem_append_right _ hq) q hq' rfl
  have hxhel : ∀ q ∈ xs, q ∉ hel.qubits := fun q hq hq' =>
    hxch q (List.mem_append_left _ hq) q hq' rfl
  generalize hLd : p + xs.length - 1 = L at *
  have hBm : 2 ^ cat.width = 2 ^ (cat.width - L) * (2 ^ (L - 1) * 2) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  set z := RegEncoding.writeNat cat k y with hz
  have hbmem : ∀ q ∈ ((cat.qubits.reverse.take L).reverse), q ∈ cat.qubits := fun q hq =>
    List.mem_reverse.1 (List.mem_of_mem_take (List.mem_reverse.1 hq))
  have hbnd : ((cat.qubits.reverse.take L).reverse).Nodup :=
    List.nodup_reverse.2 ((List.nodup_reverse.2 cat.nodup).sublist (List.take_sublist _ _))
  have hcnd : (hel.qubits.take (L - 2)).Nodup := hhn.sublist (List.take_sublist _ _)
  have hcmem : ∀ q ∈ hel.qubits.take (L - 2), q ∈ hel.qubits := fun q hq => List.mem_of_mem_take hq
  have hndabc : (xs.reverse ++ ((cat.qubits.reverse.take L).reverse) ++ hel.qubits.take (L - 2)).Nodup := by
    simp only [List.nodup_append]
    refine ⟨⟨List.nodup_reverse.2 hxn, hbnd, ?_⟩, hcnd, ?_⟩
    · intro a ha b hb hab; subst hab
      exact hxcat a (List.mem_reverse.1 ha) (hbmem a hb)
    · intro a ha b hb hab; subst hab
      rcases List.mem_append.1 ha with ha | ha
      · exact hxhel a (List.mem_reverse.1 ha) (hcmem a hb)
      · exact hchel a (hbmem a ha) (hcmem a hb)
  have hlenb : ((cat.qubits.reverse.take L).reverse).length = L := by simp; omega
  have hlencs : (hel.qubits.take (L - 2)).length + 2 = ((cat.qubits.reverse.take L).reverse).length := by
    simp; omega
  have hclean : ∀ i < (hel.qubits.take (L - 2)).length, RegEncoding.bit (gq (hel.qubits.take (L - 2)) i) z = false := by
    intro i hi
    have hi' : i < L - 2 := by simp at hi; omega
    have hiH : i < hel.qubits.length := by omega
    rw [sf_gq_take hi', sf_gq_eq _ hiH, hz, sf_bit_writeNat_out (A := cat) (fun hc => hchel _ hc (List.getElem_mem hiH))]
    have := RegEncoding.bit_eq_testBit_toNat hel y ⟨i, hiH⟩
    rw [h2] at this
    simpa [Reg.get] using this
  obtain ⟨z', hz'1, hz'2, hz'3⟩ := sf_gradSub_ket hndabc hlencs (by simpa using hxne)
    (by rw [hlenb]; simpa using hnL) (by omega) z hclean
  have hA : sf_val (sf_bits z) xs.reverse = sf_xval xs y := by
    rw [sf_xval_eq]; unfold sf_val
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    have hmem : gq xs.reverse j ∈ xs := by
      rw [sf_gq_eq _ hj]; exact List.mem_reverse.1 (List.getElem_mem hj)
    simp only [sf_bits, hz, sf_bit_writeNat_out (A := cat) (hxcat _ hmem)]
    try rfl
  have hwin : ∀ j < L, gq ((cat.qubits.reverse.take L).reverse) j = gq cat.qubits (cat.width - L + j) := by
    intro j hj; exact sf_gq_window cat.qubits (by omega) hj
  have hbitz : ∀ j < L, RegEncoding.bit (gq ((cat.qubits.reverse.take L).reverse) j) z =
      k.testBit (cat.width - L + j) := by
    intro j hj
    rw [hwin j hj, sf_gq_eq _ (by omega), hz]
    have := sf_bit_writeNat_get (A := cat) ⟨cat.width - L + j, by omega⟩ hk y
    simpa [Reg.get] using this
  have hBz : sf_val (sf_bits z) (((cat.qubits.reverse.take L).reverse).take (L - 1)) =
      k / 2 ^ (cat.width - L) % 2 ^ (L - 1) := by
    unfold sf_val
    have hl : (((cat.qubits.reverse.take L).reverse).take (L - 1)).length = L - 1 := by simp; omega
    rw [hl]
    rw [← sf_sum_testBit]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj := Finset.mem_range.1 hj
    have e := hbitz j (by omega)
    simp only [sf_bits, sf_gq_take hj, e, Nat.testBit_div_two_pow, Nat.add_comm j]
  have hAlt : sf_xval xs y < 2 ^ (L - 1) := by
    rw [sf_xval_eq]; unfold sf_val
    refine lt_of_lt_of_le (sf_sum_lt _ _) ?_
    rw [List.length_reverse]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [hlenb] at hz'1 hz'2 hz'3
  rw [hz'1, hA, hBz]
  congr 2
  rw [hA, hBz] at hz'2
  set A := sf_xval xs y with hAdef
  set m := 2 ^ (cat.width - L) with hm
  set M := 2 ^ (L - 1) with hM
  have hmpos : 0 < m := by positivity
  have hMpos : 0 < M := by positivity
  have hτlt : sf_tau m M A k < 2 ^ cat.width := by
    rw [hBm]; exact sf_tau_lt m M A k hmpos hMpos (by rw [← hBm]; exact hk)
  have hdecK : k = k % m + m * (k / m % M + M * (k / m / M)) := by
    have e2 := Nat.div_add_mod (k / m) M
    rw [add_comm (k / m % M), e2]; exact (Nat.mod_add_div k m).symm
  have hτdef : sf_tau m M A k = k % m + m * ((k / m % M + M - A) % M + M * (k / m / M)) := rfl
  have hWlt : (k / m % M + M - A) % M < M := Nat.mod_lt _ hMpos
  have hlowlt : k % m < m := Nat.mod_lt _ hmpos
  have hrlt : k / m % M < M := Nat.mod_lt _ hMpos
  have dK : ∀ i, _ := fun i => sf_testBit_decomp (cat.width - L) (L - 1) (k % m) (k / m % M) (k / m / M) i hlowlt hrlt
  have dT : ∀ i, _ := fun i => sf_testBit_decomp (cat.width - L) (L - 1) (k % m) ((k / m % M + M - A) % M) (k / m / M) i hlowlt hWlt
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ cat.qubits
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have hR := sf_bit_writeNat_get (A := cat) ⟨i, hi⟩ hτlt y
    simp only [Reg.get, List.get_eq_getElem] at hR
    rw [hR]
    by_cases hw : cat.width - L ≤ i ∧ i < cat.width - 1
    · obtain ⟨j, rfl⟩ : ∃ j, i = cat.width - L + j := ⟨i - (cat.width - L), by omega⟩
      have hj : j < L - 1 := by omega
      have e := hz'2 j hj
      rw [sf_gq_window cat.qubits (by omega) (by omega), sf_gq_eq _ (by omega)] at e
      have e' : cat.qubits.length - L + j = cat.width - L + j := rfl
      simp only [e'] at e
      rw [e, hτdef, dT _, ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [Nat.testBit_mod_two_pow, hM]
      intro h; omega
    · have hne : ∀ j < L - 1, cat.qubits[i] ≠ gq (List.take L cat.qubits.reverse).reverse j := by
        intro j hj heq
        rw [sf_gq_window cat.qubits (by omega) (by omega), sf_gq_eq _ (by omega)] at heq
        have := (List.Nodup.getElem_inj_iff hcn).1 heq
        omega
      rw [hz'3 _ hne, hz, hτdef]
      have hR2 := sf_bit_writeNat_get (A := cat) ⟨i, hi⟩ hk y
      simp only [Reg.get, List.get_eq_getElem] at hR2
      rw [hR2, dT i]
      conv_lhs => rw [hdecK]
      rw [dK i]
      by_cases hi1 : i < cat.width - L
      · simp [hi1]
      · have : ¬ i < cat.width - L + (L - 1) := by omega
        simp [hi1, this]
  · have hmem : ∀ j < L - 1, q ≠ gq (List.take L cat.qubits.reverse).reverse j := by
      intro j hj heq
      rw [sf_gq_window cat.qubits (by omega) (by omega), sf_gq_eq _ (by omega)] at heq
      exact hq (heq ▸ List.getElem_mem _)
    rw [hz'3 q hmem, hz, sf_bit_writeNat_out (A := cat) hq, sf_bit_writeNat_out (A := cat) hq]

omit [LowerGateClass qs] in
private theorem sf_xval_lt (xs : List ℕ) (y : qs.Basis) : sf_xval xs y < 2 ^ xs.length := by
  rw [sf_xval_eq]; unfold sf_val
  have := sf_sum_lt (xs.reverse.length) (fun j => sf_bits y (gq xs.reverse j))
  simpa using this

private theorem sf_kick {xs : List ℕ} {p : ℕ} {cat hel : Reg} (hp : 2 ≤ p)
    (hnd : (xs ++ cat.qubits ++ hel.qubits).Nodup) (hL4 : 4 ≤ p + xs.length - 1)
    (hLB : p + xs.length - 1 ≤ cat.width) (hLh : p + xs.length - 1 - 2 ≤ hel.width)
    (y : qs.Basis) (h2 : RegEncoding.toNat hel y = 0) :
    LowerGateClass.evalL (NProg.coh (negGradN xs p cat.qubits.reverse hel.qubits)) (Grad.gradState cat y) =
      Complex.exp (-(2 * Real.pi * (sf_xval xs y : ℝ) / 2 ^ (p + xs.length - 1) : ℝ) * Complex.I) •
        Grad.gradState cat y := by
  classical
  by_cases hxs : xs = []
  · subst hxs
    simp [negGradN, NProg.coh, sf_xval, LowerGateClass.evalL_id]
  · have key := fun k hk => sf_kick_step hp hxs hnd hL4 hLB hLh y h2 k hk
    have hAn : sf_xval xs y < 2 ^ xs.length := sf_xval_lt xs y
    have hnL : xs.length + 1 ≤ p + xs.length - 1 := by omega
    generalize hLd : p + xs.length - 1 = L at key hL4 hLB ⊢
    have hAlt : sf_xval xs y < 2 ^ (L - 1) :=
      lt_of_lt_of_le hAn (Nat.pow_le_pow_right (by norm_num) (by omega))
    set A := sf_xval xs y with hA
    set B := cat.width with hB
    set m := 2 ^ (B - L) with hm
    set M := 2 ^ (L - 1) with hM
    have hmpos : 0 < m := by positivity
    have hMpos : 0 < M := by positivity
    have hBm : 2 ^ B = m * (M * 2) := by
      rw [hm, hM, ← pow_succ, ← pow_add]; congr 1; omega
    have hmM : m * M = 2 ^ (B - 1) := by
      rw [hm, hM, ← pow_add]; congr 1; omega
    have hτlt : ∀ k, k < 2 ^ B → sf_tau m M A k < 2 ^ B := fun k hk => by
      rw [hBm] at hk ⊢; exact sf_tau_lt m M A k hmpos hMpos hk
    unfold Grad.gradState
    rw [sf_evalL_sum]
    have step : ∀ k ∈ Finset.range (2 ^ B),
        LowerGateClass.evalL (NProg.coh (negGradN xs p cat.qubits.reverse hel.qubits))
          (((((1 / Real.sqrt (2 ^ B) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ B : ℝ) * Complex.I)) •
            qs.ket (RegEncoding.writeNat cat k y))) =
        Complex.exp (-(2 * Real.pi * (A : ℝ) / 2 ^ L : ℝ) * Complex.I) •
          (((((1 / Real.sqrt (2 ^ B) : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * ((sf_tau m M A k : ℕ) : ℝ) / 2 ^ B : ℝ) * Complex.I)) •
            qs.ket (RegEncoding.writeNat cat (sf_tau m M A k) y))) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [LowerGateClass.evalL_smul, key k hk', smul_smul, smul_smul]
      congr 1
      have hc := sf_coef B L A k (sf_tau m M A k) (by omega) hLB (decide (k / m % M < A))
        (by
          have := sf_tau_val m M A k hMpos hAlt
          rw [this]
          simp only [decide_eq_true_eq]
          rw [show ((m : ℤ) * M) = 2 ^ (B - 1) by exact_mod_cast hmM]
          rfl)
      calc _ = ((1 / Real.sqrt (2 ^ B) : ℝ) : ℂ) *
            (Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ B : ℝ) * Complex.I) *
              (if decide (k / m % M < A) = true then (-1 : ℂ) else 1)) := by ring
        _ = _ := by rw [hc]; ring
    rw [Finset.sum_congr rfl step, ← Finset.smul_sum]
    congr 1
    have hinj : Set.InjOn (sf_tau m M A) (↑(Finset.range (2 ^ B)) : Set ℕ) := by
      intro k _ k' _ h
      exact sf_tau_inj m M A hmpos hMpos hAlt h
    have himg : (Finset.range (2 ^ B)).image (sf_tau m M A) = Finset.range (2 ^ B) := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_range.2 (hτlt k (Finset.mem_range.1 hk))
      · rw [Finset.card_image_of_injOn hinj]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hinj]

/-! ## N10 AndOK for the adder and the subtractor -/

private theorem sf_AndOK_gradAddN {a b cs : List ℕ} (hnd : (a ++ b ++ cs).Nodup) (hcs : cs.length + 2 = b.length)
    (ha : 1 ≤ a.length) (hab : a.length + 1 ≤ b.length) (hb : 4 ≤ b.length) {ψ : qs.State}
    (hψ : CleanClosure (fun y : qs.Basis => ∀ i < cs.length, RegEncoding.bit (gq cs i) y = false) ψ) :
    AndOK (gradAddN a b cs) ψ ∧ AndOK (NProg.adj (gradAddN a b cs)) ψ := by
  have hw := sf_WF_gradAddN hnd hcs ha hab hb
  have hc := sf_ClassP_gradAddN a b cs
  constructor
  · refine sf_AndOK_of_kets _ hw _ (fun y hy => ?_) hψ
    exact sf_AndOK_ket hc hw y (sf_gradAddN_classical hnd hcs ha hab hb (sf_bits y) hy).2.2.2.1
  · refine sf_AndOK_of_kets _ ((sf_WF_adj _).2 hw) _ (fun z hz => ?_) hψ
    obtain ⟨x, hrun, hxc, -, hok, -⟩ := sf_sub_pre hnd hcs ha hab hb z hz
    refine sf_AndOK_ket (sf_ClassP_adj hc) ((sf_WF_adj _).2 hw) z ?_
    have e := sf_bits_runB hc hw x
    rw [hrun] at e
    rw [e]
    exact sf_okF_adj hc hw hok

/-! ## N11 negGradN reduction -/

omit [LowerGateClass qs] in
private theorem sf_xval_cons (q : ℕ) (qs' : List ℕ) (y : qs.Basis) :
    sf_xval (q :: qs') y = (if RegEncoding.bit q y then 2 ^ qs'.length else 0) + sf_xval qs' y := by
  unfold sf_xval
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [gq]
    rw [show qs'.length - (j + 1) = qs'.length - 1 - j by omega]

private theorem sf_negGrad_grad {cat : Reg} (p : ℕ) (xs : List ℕ) (hxs : ∀ q ∈ xs, q ∉ cat.qubits) (y : qs.Basis) :
    LowerGateClass.evalL (GradQFT.negGrad xs p) (Grad.gradState cat y) =
      Complex.exp (-(2 * Real.pi * (sf_xval xs y : ℝ) / 2 ^ (p + xs.length - 1) : ℝ) * Complex.I) •
        Grad.gradState cat y := by
  induction xs generalizing p with
  | nil => simp [GradQFT.negGrad, sf_xval, LowerGateClass.evalL_id]
  | cons q qs' ih =>
    have hq : q ∉ cat.qubits := hxs q (List.mem_cons_self ..)
    have hr : ∀ r ∈ qs', r ∉ cat.qubits := fun r hr => hxs r (List.mem_cons_of_mem _ hr)
    rw [GradQFT.negGrad, LowerGateClass.evalL_seq, sf_Phase_grad hq, LowerGateClass.evalL_smul, ih _ hr,
      smul_smul, sf_xval_cons]
    congr 1
    have e : p + (q :: qs').length - 1 = p + qs'.length := by simp
    have e2 : p + 1 + qs'.length - 1 = p + qs'.length := by omega
    rw [e, e2]
    cases hb : RegEncoding.bit q y
    · simp
    · simp only [ite_true, ← Complex.exp_add]
      congr 1
      simp only [Angle.toReal]
      push_cast
      rw [pow_add]
      field_simp
      ring

private theorem sf_negGrad_GC {cat hel : Reg} (p : ℕ) (xs : List ℕ) (hxs : ∀ q ∈ xs, q ∉ cat.qubits ++ hel.qubits)
    {ψ : qs.State} (h : sf_GC cat hel ψ) : sf_GC cat hel (LowerGateClass.evalL (GradQFT.negGrad xs p) ψ) := by
  induction xs generalizing p ψ with
  | nil => simpa [GradQFT.negGrad, LowerGateClass.evalL_id] using h
  | cons q qs' ih =>
    rw [GradQFT.negGrad, LowerGateClass.evalL_seq]
    exact ih _ (fun r hr => hxs r (List.mem_cons_of_mem _ hr))
      (sf_GC_Phase (hxs q (List.mem_cons_self ..)) _ h)

private theorem sf_coh_rots (p : ℕ) (xs : List ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (NProg.coh ((List.range xs.length).map fun i => NOp.rot (gq xs i) (p + i) true)) ψ =
      LowerGateClass.evalL (GradQFT.negGrad xs p) ψ := by
  induction xs generalizing p ψ with
  | nil => simp [NProg.coh, GradQFT.negGrad, LowerGateClass.evalL_id]
  | cons q qs' ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, sf_coh_cons, sf_coh_single,
      GradQFT.negGrad, LowerGateClass.evalL_seq]
    have := ih (p + 1) (LowerGateClass.evalL (NOp.rot (gq (q :: qs') 0) (p + 0) true).coh ψ)
    have e : ((fun i => NOp.rot (gq (q :: qs') i) (p + i) true) ∘ Nat.succ) =
        fun i => NOp.rot (gq qs' i) (p + 1 + i) true := by
      funext i; simp [gq, Nat.add_assoc, Nat.add_comm 1 i]
    rw [e]
    simpa [NOp.coh, rotAngle] using this

private theorem sf_AndOK_rots (p : NProg) (hp : ∀ o ∈ p, ∃ q j ng, o = NOp.rot q j ng) (ψ : qs.State) : AndOK p ψ := by
  induction p generalizing ψ with
  | nil => trivial
  | cons o p ih =>
    obtain ⟨q, j, ng, rfl⟩ := hp o (List.mem_cons_self ..)
    exact ⟨trivial, ih (fun o' ho' => hp o' (List.mem_cons_of_mem _ ho')) _⟩

omit [LowerGateClass qs] in
private theorem sf_GC_clean {cat hel : Reg} (cs : List ℕ) (hcs : ∀ q ∈ cs, q ∈ hel.qubits) (hd : ∀ q ∈ hel.qubits, q ∉ cat.qubits)
    {ψ : qs.State} (h : sf_GC cat hel ψ) :
    CleanClosure (fun y : qs.Basis => ∀ i < cs.length, RegEncoding.bit (gq cs i) y = false) ψ := by
  induction h with
  | zero => exact CleanClosure.zero
  | add _ _ ih1 ih2 => exact CleanClosure.add ih1 ih2
  | smul a _ ih => exact CleanClosure.smul a ih
  | grad y h1 h2 =>
    unfold Grad.gradState
    refine Finset.sum_induction _ (CleanClosure _) (fun a b => CleanClosure.add) CleanClosure.zero
      (fun k _ => CleanClosure.smul _ (CleanClosure.ket _ ?_))
    intro i hi
    rw [sf_gq_eq _ hi]
    have hm := hcs _ (List.getElem_mem hi)
    rw [sf_bit_writeNat_out (hd _ hm)]
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hm
    rw [← hjeq]
    have := RegEncoding.bit_eq_testBit_toNat hel y ⟨j, hj⟩
    rw [h2] at this
    simpa [Reg.get] using this

private theorem sf_negGradN_seg {xs : List ℕ} {p : ℕ} {cat hel : Reg} (hp : 2 ≤ p)
    (hnd : (xs ++ cat.qubits ++ hel.qubits).Nodup)
    (hLB : p + xs.length - 1 ≤ cat.width) (hLh : p + xs.length - 1 - 2 ≤ hel.width) :
    sf_SegOK cat hel (negGradN xs p cat.qubits.reverse hel.qubits) (GradQFT.negGrad xs p) := by
  have hall := (List.nodup_append.1 hnd).2.2
  have hdXC : ∀ a ∈ xs, ∀ b ∈ cat.qubits, a ≠ b :=
    (List.nodup_append.1 (hnd.sublist (List.sublist_append_left _ _))).2.2
  have hxsC : ∀ q ∈ xs, q ∉ cat.qubits := fun q hq hc => hdXC q hq q hc rfl
  have hxsCH : ∀ q ∈ xs, q ∉ cat.qubits ++ hel.qubits := by
    intro q hq hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hxsC q hq hc
    · exact hall q (List.mem_append_left _ hq) q hc rfl
  have hdHC : ∀ q ∈ hel.qubits, q ∉ cat.qubits := by
    intro q hq hc
    exact hall q (List.mem_append_right _ hc) q hq rfl
  intro ψ hψ
  have hGC := sf_negGrad_GC p xs hxsCH hψ
  by_cases h0 : xs = []
  · subst h0
    refine ⟨?_, ?_, hGC⟩ <;> simp [negGradN, NProg.coh, GradQFT.negGrad, LowerGateClass.evalL_id, AndOK]
  by_cases h3 : p + xs.length - 1 ≤ 3
  · have hneg : negGradN xs p cat.qubits.reverse hel.qubits =
        (List.range xs.length).map fun i => NOp.rot (gq xs i) (p + i) true := by
      unfold negGradN; rw [ite_eq_right h0, ite_eq_left h3]
    refine ⟨?_, ?_, hGC⟩
    · rw [hneg, sf_coh_rots]
    · rw [hneg]
      apply sf_AndOK_rots
      intro o ho
      simp only [List.mem_map] at ho
      obtain ⟨i, _, rfl⟩ := ho
      exact ⟨_, _, _, rfl⟩
  · have hxl : 1 ≤ xs.length := List.length_pos_iff.2 h0
    have hL4 : 4 ≤ p + xs.length - 1 := by omega
    have hneg : negGradN xs p cat.qubits.reverse hel.qubits =
        NProg.adj (gradAddN xs.reverse ((cat.qubits.reverse.take (p + xs.length - 1)).reverse)
          (hel.qubits.take (p + xs.length - 1 - 2))) := by
      unfold negGradN; rw [ite_eq_right h0, ite_eq_right h3]
    refine ⟨?_, ?_, hGC⟩
    · have eq : ∀ φ, sf_GC cat hel φ → LowerGateClass.evalL (NProg.coh (negGradN xs p cat.qubits.reverse hel.qubits)) φ =
          LowerGateClass.evalL (GradQFT.negGrad xs p) φ := by
        intro φ hφ
        induction hφ with
        | zero => rw [sf_evalL_zero, sf_evalL_zero]
        | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add, ih1, ih2]
        | smul a _ ih => rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, ih]
        | grad y _ h2 =>
          rw [sf_kick hp hnd hL4 hLB hLh y h2, sf_negGrad_grad p xs hxsC]
      exact eq ψ hψ
    · rw [hneg]
      have hnd' : (xs ++ cat.qubits.reverse ++ hel.qubits).Nodup := by
        have hperm : (xs ++ cat.qubits.reverse ++ hel.qubits).Perm (xs ++ cat.qubits ++ hel.qubits) :=
          ((List.Perm.refl xs).append (List.reverse_perm _)).append (List.Perm.refl _)
        exact hperm.nodup_iff.2 hnd
      have hperm : (xs.reverse ++ (cat.qubits.reverse.take (p + xs.length - 1)).reverse ++
          hel.qubits.take (p + xs.length - 1 - 2)).Perm
          (xs ++ cat.qubits.reverse.take (p + xs.length - 1) ++ hel.qubits.take (p + xs.length - 1 - 2)) :=
        ((List.reverse_perm xs).append (List.reverse_perm _)).append (List.Perm.refl _)
      have hsub : (xs ++ cat.qubits.reverse.take (p + xs.length - 1) ++
          hel.qubits.take (p + xs.length - 1 - 2)).Sublist (xs ++ cat.qubits.reverse ++ hel.qubits) :=
        ((List.Sublist.refl xs).append (List.take_sublist _ _)).append (List.take_sublist _ _)
      have hcw : cat.qubits.length = cat.width := rfl
      have hhw : hel.qubits.length = hel.width := rfl
      have hcl : (cat.qubits.reverse.take (p + xs.length - 1)).length = p + xs.length - 1 := by
        simp only [List.length_take, List.length_reverse]; omega
      have hhl : (hel.qubits.take (p + xs.length - 1 - 2)).length = p + xs.length - 1 - 2 := by
        simp only [List.length_take]; omega
      refine (sf_AndOK_gradAddN (hperm.nodup_iff.2 (hnd'.sublist hsub)) ?_ ?_ ?_ ?_
        (sf_GC_clean _ (fun q hq => List.mem_of_mem_take hq) hdHC hψ)).2
      · simp only [List.length_reverse, hcl, hhl]; omega
      · simpa using hxl
      · simp only [List.length_reverse, hcl]; omega
      · simp only [List.length_reverse, hcl]; omega

/-! ## N12 Forward theorem -/

private theorem sf_nd_split {l c h : List ℕ} (hnd : (l ++ c ++ h).Nodup) : ∀ x ∈ l, x ∉ c ++ h := by
  intro x hx hx'
  rw [List.append_assoc, List.nodup_append] at hnd
  exact hnd.2.2 x hx x hx' rfl

private theorem sf_nd_left {l c h : List ℕ} (hnd : (l ++ c ++ h).Nodup) : l.Nodup :=
  hnd.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem sf_nd_cat_hel {l c h : List ℕ} (hnd : (l ++ c ++ h).Nodup) : ∀ x ∈ c, x ∉ h := by
  intro x hx hx'
  rw [List.nodup_append] at hnd
  exact hnd.2.2 x (List.mem_append_right _ hx) x hx' rfl

omit [LowerGateClass qs] in
private theorem sf_cc_sum {P : qs.Basis → Prop} {ι : Type*} (s : Finset ι) (f : ι → qs.State)
    (h : ∀ k ∈ s, CleanClosure P (f k)) : CleanClosure P (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CleanClosure.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact CleanClosure.add (h a (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

omit [LowerGateClass qs] in
private theorem sf_GC_cc {cat hel : Reg} {ψ : qs.State} (h : sf_GC cat hel ψ) :
    CleanClosure (fun _ : qs.Basis => True) ψ := by
  induction h with
  | zero => exact CleanClosure.zero
  | grad y _ _ =>
    unfold Grad.gradState
    exact sf_cc_sum _ _ fun k _ => CleanClosure.smul _ (CleanClosure.ket _ trivial)
  | add _ _ a b => exact CleanClosure.add a b
  | smul a _ ih => exact CleanClosure.smul a ih

/-- Operations that are untouched by the catalyst and the carries and carry no AND-adjoint. -/
private def sf_Free (cat hel : Reg) : NOp → Prop
  | .cx c t => c ≠ t ∧ c ∉ cat.qubits ++ hel.qubits ∧ t ∉ cat.qubits ++ hel.qubits
  | .h q => q ∉ cat.qubits ++ hel.qubits
  | .rot q _ _ => q ∉ cat.qubits ++ hel.qubits
  | _ => False

private theorem sf_Free_GC {cat hel : Reg} {o : NOp} (ho : sf_Free cat hel o) {ψ : qs.State}
    (h : sf_GC cat hel ψ) : sf_GC cat hel (LowerGateClass.evalL o.coh ψ) := by
  cases o with
  | cx c t => exact sf_GC_CNOT ho.2.1 ho.2.2 h
  | h q => exact sf_GC_H ho h
  | rot q j ng => exact sf_GC_Phase ho _ h
  | _ => exact False.elim ho

private theorem sf_AndOK_noAdj : ∀ (p : NProg) (φ : qs.State),
    (∀ o ∈ p, ∀ c₁ c₂ t v₁ v₂, o ≠ NOp.andAdj c₁ c₂ t v₁ v₂) → AndOK p φ
  | [], _, _ => trivial
  | o :: p, φ, h => by
    refine ⟨?_, sf_AndOK_noAdj p _ fun o' ho' => h o' (List.mem_cons_of_mem _ ho')⟩
    have := h o (List.mem_cons_self ..)
    cases o <;> first | trivial | exact (this _ _ _ _ _ rfl).elim

/-- Adjoint-direction segment: `AndOK` and closure of `GC`. -/
private def sf_AdjOK (cat hel : Reg) (p : NProg) : Prop :=
  ∀ ψ : qs.State, sf_GC cat hel ψ → AndOK p ψ ∧ sf_GC cat hel (LowerGateClass.evalL (NProg.coh p) ψ)

private theorem sf_AdjOK_append {cat hel : Reg} {p q : NProg} (h1 : sf_AdjOK (qs := qs) cat hel p)
    (h2 : sf_AdjOK (qs := qs) cat hel q) : sf_AdjOK (qs := qs) cat hel (p ++ q) := by
  intro ψ hψ
  obtain ⟨a1, g1⟩ := h1 ψ hψ
  obtain ⟨a2, g2⟩ := h2 _ g1
  exact ⟨(sf_AndOK_append p q ψ).2 ⟨a1, a2⟩, by rw [sf_coh_append]; exact g2⟩

private theorem sf_AdjOK_free {cat hel : Reg} {p : NProg} (h : ∀ o ∈ p, sf_Free cat hel o) :
    sf_AdjOK (qs := qs) cat hel p := by
  intro ψ hψ
  refine ⟨sf_AndOK_noAdj p ψ fun o ho => ?_, ?_⟩
  · have := h o ho
    intro c1 c2 t v1 v2 e
    subst e
    exact this
  · induction p generalizing ψ with
    | nil => simpa [NProg.coh, LowerGateClass.evalL_id] using hψ
    | cons o p ih =>
      rw [sf_coh_cons, sf_coh_single]
      exact ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) _
        (sf_Free_GC (h o (List.mem_cons_self ..)) hψ)

private theorem sf_seg_single {cat hel : Reg} (o : NOp) (g : LowGate) (hg : o.coh = g)
    (hA : ∀ c₁ c₂ t v₁ v₂, o ≠ NOp.andAdj c₁ c₂ t v₁ v₂)
    (hG : ∀ ψ : qs.State, sf_GC cat hel ψ → sf_GC cat hel (LowerGateClass.evalL g ψ)) :
    sf_SegOK cat hel [o] g := by
  intro ψ hψ
  refine ⟨by rw [sf_coh_single, hg], ?_, hG ψ hψ⟩
  exact sf_AndOK_noAdj [o] ψ (by intro o' ho'; rw [List.mem_singleton.1 ho']; exact hA)

private theorem sf_segOK_append {cat hel : Reg} {p q : NProg} {g h : LowGate}
    (h1 : sf_SegOK cat hel p g) (h2 : sf_SegOK cat hel q h) : sf_SegOK cat hel (p ++ q) (g ;; h) := by
  intro ψ hψ
  obtain ⟨e1, a1, g1⟩ := h1 ψ hψ
  obtain ⟨e2, a2, g2⟩ := h2 _ g1
  refine ⟨?_, (sf_AndOK_append p q ψ).2 ⟨a1, ?_⟩, ?_⟩
  · rw [sf_coh_append, e1, LowerGateClass.evalL_seq]; exact e2
  · rw [e1]; exact a2
  · rw [LowerGateClass.evalL_seq]; exact g2

private theorem sf_adj_append (p q : NProg) : NProg.adj (p ++ q) = NProg.adj q ++ NProg.adj p := by
  simp [NProg.adj]

private theorem sf_adjOp_adjOp : ∀ o : NOp, o.adjOp.adjOp = o
  | .x _ => rfl
  | .cx _ _ => rfl
  | .cz _ _ => rfl
  | .h _ => rfl
  | .rot _ _ ng => by simp [NOp.adjOp]
  | .and .. => rfl
  | .andAdj .. => rfl
  | .meas _ => rfl
  | .ffz .. => rfl
  | .ffrot .. => rfl
  | .When f o => by simp [NOp.adjOp, sf_adjOp_adjOp o]

private theorem sf_adj_adj (p : NProg) : NProg.adj (NProg.adj p) = p := by
  simp [NProg.adj, List.map_reverse, List.map_map, Function.comp_def, sf_adjOp_adjOp]

private theorem sf_sLayer_seg {R : List ℕ} {cat hel : Reg} (hnd : (R ++ cat.qubits ++ hel.qubits).Nodup) :
    sf_SegOK cat hel (sLayerN R) (GradQFT.sLayer R) := by
  induction R with
  | nil =>
    intro ψ hψ
    refine ⟨?_, trivial, ?_⟩
    · simp [sLayerN, GradQFT.sLayer, NProg.coh]
    · simpa [GradQFT.sLayer, LowerGateClass.evalL_id] using hψ
  | cons q rest ih =>
    have hq : q ∉ cat.qubits ++ hel.qubits := sf_nd_split hnd q (List.mem_cons_self ..)
    have hnd' : (rest ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd.sublist (((List.sublist_cons_self _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
    refine sf_segOK_append (sf_seg_single _ _ ?_ (by intros; simp) (fun ψ h => sf_GC_Phase hq _ h)) (ih hnd')
    show LowGate.Phase q (rotAngle 2 false) = LowGate.Phase q (1 / 2)
    unfold rotAngle; norm_num

private theorem sf_fanout_aux {q : ℕ} {cat hel : Reg} (hq : q ∉ cat.qubits ++ hel.qubits) :
    ∀ js : List ℕ, (∀ t ∈ js, t ≠ q ∧ t ∉ cat.qubits ++ hel.qubits) →
      sf_SegOK cat hel (js.map (NOp.cx q)) (GradQFT.fanout q js) ∧
      sf_SegOK cat hel (js.reverse.map (NOp.cx q)) (GradQFT.unfanout q js)
  | [], _ => by
    refine ⟨fun ψ hψ => ⟨?_, trivial, ?_⟩, fun ψ hψ => ⟨?_, trivial, ?_⟩⟩
    · simp [GradQFT.fanout, NProg.coh]
    · simpa [GradQFT.fanout, LowerGateClass.evalL_id] using hψ
    · simp [GradQFT.unfanout, NProg.coh]
    · simpa [GradQFT.unfanout, LowerGateClass.evalL_id] using hψ
  | t :: ts, hj => by
    have ht := hj t (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := sf_fanout_aux hq ts (fun t' h' => hj t' (List.mem_cons_of_mem _ h'))
    have hs : sf_SegOK cat hel [NOp.cx q t] (LowGate.CNOT q t) :=
      sf_seg_single _ _ rfl (by intros; simp) (fun ψ h => sf_GC_CNOT hq ht.2 h)
    refine ⟨sf_segOK_append hs ih1, ?_⟩
    have e : (t :: ts).reverse.map (NOp.cx q) = ts.reverse.map (NOp.cx q) ++ [NOp.cx q t] := by simp
    rw [e]
    exact sf_segOK_append ih2 hs

private theorem sf_fanout_seg {q : ℕ} {js : List ℕ} {cat hel : Reg} (hnd : (q :: js ++ cat.qubits ++ hel.qubits).Nodup) :
    sf_SegOK cat hel (js.map (NOp.cx q)) (GradQFT.fanout q js) ∧
      sf_SegOK cat hel (js.reverse.map (NOp.cx q)) (GradQFT.unfanout q js) := by
  have h0 := sf_nd_split hnd
  have hqj : (q :: js).Nodup := sf_nd_left hnd
  refine sf_fanout_aux (h0 q (List.mem_cons_self ..)) js fun t ht => ⟨?_, h0 t (List.mem_cons_of_mem _ ht)⟩
  rintro rfl
  exact (List.nodup_cons.1 hqj).1 ht

private theorem sf_rows_seg {R : List ℕ} {b : ℕ} {cat hel : Reg} (hnd : (R ++ cat.qubits ++ hel.qubits).Nodup)
    (hb : 3 ≤ b) (hB : b ≤ cat.width) (hh : hel.width = b - 2) :
    sf_SegOK cat hel (rowsN b cat.qubits.reverse hel.qubits R) (GradQFT.rows b R) := by
  induction R with
  | nil =>
    intro ψ hψ
    refine ⟨?_, trivial, ?_⟩
    · simp [rowsN, GradQFT.rows, NProg.coh]
    · simpa [GradQFT.rows, LowerGateClass.evalL_id] using hψ
  | cons q rest ih =>
    have hq : q ∉ cat.qubits ++ hel.qubits := sf_nd_split hnd q (List.mem_cons_self ..)
    have hnd' : (rest ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd.sublist (((List.sublist_cons_self _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
    have hjsnd : (rest.take (b - 2) ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd'.sublist (((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
    have hqjs : (q :: rest.take (b - 2) ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd.sublist (((List.Sublist.cons_cons q (List.take_sublist _ _)).append (List.Sublist.refl _)).append
        (List.Sublist.refl _))
    have hl : (rest.take (b - 2)).length ≤ b - 2 := by simp [List.length_take]
    have hfan := sf_fanout_seg hqjs
    unfold rowsN GradQFT.rows
    simp only [List.append_assoc]
    refine sf_segOK_append (sf_seg_single _ _ rfl (by intros; simp) (fun ψ h => sf_GC_H hq h))
      (sf_segOK_append hfan.1 (sf_segOK_append ?_ (sf_segOK_append hfan.2 (ih hnd'))))
    exact sf_negGradN_seg (p := 3) (by norm_num) hjsnd (by omega) (by omega)

private theorem sf_negGrad_slice {R cat hel : Reg} {b : ℕ} (h : sf_Hyp R cat hel b) (rev : Bool) :
    ((if rev then R.qubits.reverse else R.qubits).take (b - 1) ++ cat.qubits ++ hel.qubits).Nodup := by
  obtain ⟨hR, hb, hB, hh, hnd⟩ := h
  cases rev
  · exact hnd.sublist (((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
  · have hp : (R.qubits.reverse.take (b - 1) ++ cat.qubits ++ hel.qubits).Sublist
        (R.qubits.reverse ++ cat.qubits ++ hel.qubits) :=
      ((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
    exact (hnd.perm (((List.reverse_perm R.qubits).symm.append (List.Perm.refl _)).append
      (List.Perm.refl _))).sublist hp

private theorem sf_qftN_seg {R cat hel : Reg} {b : ℕ} (h : sf_Hyp R cat hel b) :
    sf_SegOK cat hel (qftN R.qubits b cat.qubits.reverse hel.qubits) (GradQFT.pgQFT R.qubits b) := by
  have h' := h
  obtain ⟨hR, hb, hB, hh, hnd⟩ := h
  have n1 := sf_negGrad_slice h' false
  have n2 := sf_negGrad_slice h' true
  simp only [Bool.false_eq_true, ite_false, ite_true] at n1 n2
  have l1 : (R.qubits.take (b - 1)).length ≤ b - 1 := by simp [List.length_take]
  have l2 : (R.qubits.reverse.take (b - 1)).length ≤ b - 1 := by simp [List.length_take]
  unfold qftN GradQFT.pgQFT
  simp only [List.append_assoc]
  exact sf_segOK_append (sf_sLayer_seg hnd) (sf_segOK_append
    (sf_negGradN_seg (p := 2) le_rfl n1 (by omega) (by omega))
    (sf_segOK_append (sf_rows_seg hnd hb hB hh) (sf_segOK_append (sf_sLayer_seg hnd)
      (sf_negGradN_seg (p := 2) le_rfl n2 (by omega) (by omega)))))

private theorem sf_forward {R cat hel : Reg} {b : ℕ} (h : sf_Hyp R cat hel b) (x : qs.Basis)
    (h1 : RegEncoding.toNat cat x = 0) (h2 : RegEncoding.toNat hel x = 0) :
    LowerGateClass.evalL (NProg.coh (qftN R.qubits b cat.qubits.reverse hel.qubits)) (Grad.gradState cat x) =
        LowerGateClass.evalL (GradQFT.pgQFT R.qubits b) (Grad.gradState cat x) ∧
      AndOK (qftN R.qubits b cat.qubits.reverse hel.qubits) (Grad.gradState cat x) := by
  obtain ⟨e, a, -⟩ := sf_qftN_seg h _ (sf_GC.grad x h1 h2)
  exact ⟨e, a⟩

/-! ## N13 Adjoint theorem -/

/-- Inverse of `negGrad` by explicit reversed positive phases. -/
private def sf_posGrad : List ℕ → ℕ → LowGate
  | [], _ => .id
  | q :: qs, p => sf_posGrad qs (p + 1) ;; .Phase q ((2 : ℚ) / 2 ^ p)

private theorem sf_negGrad_posGrad {cat hel : Reg} : ∀ (xs : List ℕ) (p : ℕ),
    (∀ x ∈ xs, x ∉ cat.qubits ++ hel.qubits) → ∀ {ψ : qs.State}, sf_GC cat hel ψ →
    sf_GC cat hel (LowerGateClass.evalL (sf_posGrad xs p) ψ) ∧
      LowerGateClass.evalL (GradQFT.negGrad xs p) (LowerGateClass.evalL (sf_posGrad xs p) ψ) = ψ
  | [], p, _, ψ, h => by
    simp only [sf_posGrad, GradQFT.negGrad, LowerGateClass.evalL_id]
    exact ⟨h, trivial⟩
  | q :: xs, p, hx, ψ, h => by
    obtain ⟨g1, e1⟩ := sf_negGrad_posGrad xs (p + 1) (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) h
    have hq := hx q (List.mem_cons_self ..)
    simp only [sf_posGrad, GradQFT.negGrad, LowerGateClass.evalL_seq]
    refine ⟨sf_GC_Phase hq _ g1, ?_⟩
    have hneg : (-(2 : ℚ) / 2 ^ p) = -((2 : ℚ) / 2 ^ p) := neg_div _ _
    rw [hneg, sf_inv_Phase q _ (sf_GC_cc g1)]
    exact e1

private theorem sf_adj_negGradN_seg {xs : List ℕ} {p : ℕ} {cat hel : Reg} (hp : 2 ≤ p)
    (hnd : (xs ++ cat.qubits ++ hel.qubits).Nodup)
    (hLB : p + xs.length - 1 ≤ cat.width) (hLh : p + xs.length - 1 - 2 ≤ hel.width)
    {ψ : qs.State} (hψ : sf_GC cat hel ψ) :
    AndOK (NProg.adj (negGradN xs p cat.qubits.reverse hel.qubits)) ψ ∧
      sf_GC cat hel (LowerGateClass.evalL (NProg.coh (NProg.adj (negGradN xs p cat.qubits.reverse hel.qubits))) ψ) := by
  have hfree := sf_nd_split hnd
  have hnd' : (xs ++ cat.qubits.reverse ++ hel.qubits).Nodup :=
    hnd.perm (((List.Perm.refl _).append (List.reverse_perm _).symm).append (List.Perm.refl _))
  have hcw : cat.width = cat.qubits.length := rfl
  have hhw : hel.width = hel.qubits.length := rfl
  have hWF : sf_WF (negGradN xs p cat.qubits.reverse hel.qubits) :=
    sf_WF_negGradN hnd' hp (by rw [List.length_reverse]; exact hLB) hLh
  refine ⟨?_, ?_⟩
  · by_cases h0 : xs = []
    · subst h0
      simp [negGradN, NProg.adj, AndOK]
    by_cases hL : p + xs.length - 1 ≤ 3
    · apply sf_AndOK_noAdj
      intro o ho
      rw [negGradN, ite_eq_right h0, ite_eq_left hL] at ho
      simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := ho
      intros; simp [NOp.adjOp]
    · have e : NProg.adj (negGradN xs p cat.qubits.reverse hel.qubits) =
          gradAddN xs.reverse ((cat.qubits.reverse.take (p + xs.length - 1)).reverse)
            (hel.qubits.take (p + xs.length - 1 - 2)) := by
        rw [negGradN, ite_eq_right h0, ite_eq_right hL, sf_adj_adj]
      rw [e]
      have hxl : 1 ≤ xs.length := List.length_pos_iff.2 h0
      have hnd2 : (xs.reverse ++ (cat.qubits.reverse.take (p + xs.length - 1)).reverse ++
          hel.qubits.take (p + xs.length - 1 - 2)).Nodup := by
        have hP : (xs.reverse ++ (cat.qubits.reverse.take (p + xs.length - 1)).reverse ++
            hel.qubits.take (p + xs.length - 1 - 2)).Perm
            (xs ++ cat.qubits.reverse.take (p + xs.length - 1) ++ hel.qubits.take (p + xs.length - 1 - 2)) :=
          (((List.reverse_perm xs).append (List.reverse_perm _)).append (List.Perm.refl _))
        exact hP.nodup_iff.2 (hnd'.sublist (((List.Sublist.refl _).append (List.take_sublist _ _)).append
          (List.take_sublist _ _)))
      have hd : ∀ x ∈ hel.qubits, x ∉ cat.qubits := fun x hx hx' => sf_nd_cat_hel hnd x hx' hx
      have hcl := sf_GC_clean (hel.qubits.take (p + xs.length - 1 - 2))
        (fun _ hq => List.mem_of_mem_take hq) hd hψ
      refine (sf_AndOK_gradAddN hnd2 ?_ ?_ ?_ ?_ hcl).1
      · simp only [List.length_take, List.length_reverse]; omega
      · simpa using hxl
      · simp only [List.length_take, List.length_reverse]; omega
      · simp only [List.length_take, List.length_reverse]; omega
  · obtain ⟨g1, e1⟩ := sf_negGrad_posGrad xs p hfree hψ
    have hseg := sf_negGradN_seg hp hnd hLB hLh _ g1
    have := sf_inv_prog hWF (sf_GC_cc g1)
    rw [hseg.1, e1] at this
    rw [this]
    exact g1

private theorem sf_adj_rows {R : List ℕ} {b : ℕ} {cat hel : Reg} (hnd : (R ++ cat.qubits ++ hel.qubits).Nodup)
    (hb : 3 ≤ b) (hB : b ≤ cat.width) (hh : hel.width = b - 2) :
    sf_AdjOK (qs := qs) cat hel (NProg.adj (rowsN b cat.qubits.reverse hel.qubits R)) := by
  induction R with
  | nil =>
    intro ψ hψ
    refine ⟨trivial, ?_⟩
    simpa [rowsN, NProg.adj, NProg.coh, LowerGateClass.evalL_id] using hψ
  | cons q rest ih =>
    have hq : q ∉ cat.qubits ++ hel.qubits := sf_nd_split hnd q (List.mem_cons_self ..)
    have hnd' : (rest ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd.sublist (((List.sublist_cons_self _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
    have hjsnd : (rest.take (b - 2) ++ cat.qubits ++ hel.qubits).Nodup :=
      hnd'.sublist (((List.take_sublist _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
    have hqj : (q :: rest).Nodup := sf_nd_left hnd
    have hjs : ∀ t ∈ rest.take (b - 2), t ≠ q ∧ t ∉ cat.qubits ++ hel.qubits := by
      intro t ht
      refine ⟨?_, sf_nd_split hnd' t (List.mem_of_mem_take ht)⟩
      rintro rfl
      exact (List.nodup_cons.1 hqj).1 (List.mem_of_mem_take ht)
    have hl : (rest.take (b - 2)).length ≤ b - 2 := by simp [List.length_take]
    have hcx : ∀ l : List ℕ, (∀ t ∈ l, t ∈ rest.take (b - 2)) →
        sf_AdjOK (qs := qs) cat hel (NProg.adj (l.map (NOp.cx q))) := by
      intro l hl'
      apply sf_AdjOK_free
      intro o ho
      simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := ho
      exact ⟨(hjs j (hl' j hj)).1.symm, hq, (hjs j (hl' j hj)).2⟩
    unfold rowsN
    simp only [sf_adj_append]
    refine sf_AdjOK_append (ih hnd') (sf_AdjOK_append (hcx _ fun t ht => List.mem_reverse.1 ht)
      (sf_AdjOK_append ?_ (sf_AdjOK_append (hcx _ fun t ht => ht) ?_)))
    · intro ψ hψ
      exact sf_adj_negGradN_seg (p := 3) (by norm_num) hjsnd (by omega) (by omega) hψ
    · apply sf_AdjOK_free
      intro o ho
      simp only [NProg.adj, List.reverse_singleton, List.map_cons, List.map_nil, List.mem_singleton] at ho
      subst ho
      exact hq

private theorem sf_adj_qftN {R cat hel : Reg} {b : ℕ} (h : sf_Hyp R cat hel b) :
    sf_AdjOK (qs := qs) cat hel (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)) := by
  have h' := h
  obtain ⟨hR, hb, hB, hh, hnd⟩ := h
  have n1 := sf_negGrad_slice h' false
  have n2 := sf_negGrad_slice h' true
  simp only [Bool.false_eq_true, ite_false, ite_true] at n1 n2
  have l1 : (R.qubits.take (b - 1)).length ≤ b - 1 := by simp [List.length_take]
  have l2 : (R.qubits.reverse.take (b - 1)).length ≤ b - 1 := by simp [List.length_take]
  have hS : sf_AdjOK (qs := qs) cat hel (NProg.adj (sLayerN R.qubits)) := by
    apply sf_AdjOK_free
    intro o ho
    simp only [NProg.adj, sLayerN, List.mem_map, List.mem_reverse] at ho
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := ho
    exact sf_nd_split hnd q hq
  unfold qftN
  simp only [sf_adj_append]
  refine sf_AdjOK_append (fun ψ hψ => sf_adj_negGradN_seg (p := 2) le_rfl n2 (by omega) (by omega) hψ)
    (sf_AdjOK_append hS (sf_AdjOK_append (sf_adj_rows hnd hb hB hh)
      (sf_AdjOK_append (fun ψ hψ => sf_adj_negGradN_seg (p := 2) le_rfl n1 (by omega) (by omega) hψ) hS)))

private theorem sf_adjoint {R cat hel : Reg} {b : ℕ} (h : sf_Hyp R cat hel b) (x : qs.Basis)
    (h1 : RegEncoding.toNat cat x = 0) (h2 : RegEncoding.toNat hel x = 0) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)))
          (Grad.gradState cat x) =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT R.qubits b)) (Grad.gradState cat x) ∧
      AndOK (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)) (Grad.gradState cat x) := by
  have h' := h
  obtain ⟨hR, hb, hB, hh, hnd⟩ := h
  have hΘ : sf_GC cat hel (Grad.gradState cat x) := sf_GC.grad x h1 h2
  obtain ⟨hA, hG⟩ := sf_adj_qftN h' _ hΘ
  have hWF : sf_WF (qftN R.qubits b cat.qubits.reverse hel.qubits) :=
    sf_WF_qftN (by exact hnd.perm (((List.Perm.refl _).append (List.reverse_perm _).symm).append (List.Perm.refl _)))
      hb (by rw [List.length_reverse]; exact hB) hh
  have hinv := sf_inv_prog (p := NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits))
    ((sf_WF_adj _).2 hWF) (sf_GC_cc hΘ)
  rw [sf_adj_adj] at hinv
  obtain ⟨e, -, -⟩ := sf_qftN_seg h' _ hG
  have hGpsi : LowerGateClass.evalL (GradQFT.pgQFT R.qubits b)
      (LowerGateClass.evalL (NProg.coh (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)))
        (Grad.gradState cat x)) = Grad.gradState cat x := by rw [← e]; exact hinv
  refine ⟨?_, hA⟩
  calc _ = LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT R.qubits b)) (LowerGateClass.evalL (GradQFT.pgQFT R.qubits b)
        (LowerGateClass.evalL (NProg.coh (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)))
          (Grad.gradState cat x))) := (LowerGateClass.evalL_adj_apply _ _).symm
    _ = _ := by rw [hGpsi]

end QFTProof

/-- The native QFT and its adjoint implement the corresponding parity-gradient gates
on the catalyst, with all AND-adjoint preconditions satisfied (VE-Q1d, C1). -/
theorem nativeQFTGrad_proof (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    NativeQFTGrad qs := by
  intro R cat hel b hR hb hB hh hnd x h1 h2
  have h : QFTProof.sf_Hyp R cat hel b := ⟨hR, hb, hB, hh, hnd⟩
  exact ⟨QFTProof.sf_forward h x h1 h2, QFTProof.sf_adjoint h x h1 h2⟩

end Shor.VE2.Native

#print axioms Shor.VE2.Native.nativeQFTGrad_proof
