import ForShor.Extensions.VE2.LoweredArith

set_option warningAsError true

/-!
# Infrastructure for `AddKet`, `LtConstKet`, `NativeU3Ket`

Classical fragment (`x`, `cx`, `and`, `andAdj`) of the native language, a pure `Bool`-function model
(`sf_stepF`, `sf_runF`, `sf_AndF`), its basis-level counterpart (`sf_stepB`, `sf_runB`), the ket law, the
`AndOK` criterion, append lemmas, and register bridge lemmas.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-! ## The pure Bool model -/

/-- Target qubit of a classical op (junk `0` otherwise). -/
def sf_tgt : NOp → ℕ
  | .x q => q
  | .cx _ t => t
  | .and _ _ t _ _ => t
  | .andAdj _ _ t _ _ => t
  | _ => 0

/-- One op on a bit function. -/
def sf_stepF : NOp → (ℕ → Bool) → (ℕ → Bool)
  | .x q, s => Function.update s q (!s q)
  | .cx c t, s => Function.update s t (s t ^^ s c)
  | .and c₁ c₂ t v₁ v₂, s =>
      Function.update s t (s t ^^ (decide (s c₁ = v₁) && decide (s c₂ = v₂)))
  | .andAdj c₁ c₂ t v₁ v₂, s =>
      Function.update s t (s t ^^ (decide (s c₁ = v₁) && decide (s c₂ = v₂)))
  | _, s => s

/-- A program on a bit function. -/
def sf_runF : NProg → (ℕ → Bool) → (ℕ → Bool)
  | [], s => s
  | o :: p, s => sf_runF p (sf_stepF o s)

/-- Bool-level AND-adjoint precondition along the run. -/
def sf_AndF : NProg → (ℕ → Bool) → Prop
  | [], _ => True
  | o :: p, s =>
      (match o with
        | .andAdj c₁ c₂ t v₁ v₂ => s t = (decide (s c₁ = v₁) && decide (s c₂ = v₂))
        | _ => True) ∧ sf_AndF p (sf_stepF o s)

/-- Classical op with distinct qubits. -/
def sf_Cl : NOp → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .and c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .andAdj c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | _ => False

@[simp] theorem sf_stepF_x (q : ℕ) (s : ℕ → Bool) :
    sf_stepF (.x q) s = Function.update s q (!s q) := rfl
@[simp] theorem sf_stepF_cx (c t : ℕ) (s : ℕ → Bool) :
    sf_stepF (.cx c t) s = Function.update s t (s t ^^ s c) := rfl
@[simp] theorem sf_stepF_and (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (s : ℕ → Bool) :
    sf_stepF (.and c₁ c₂ t v₁ v₂) s =
      Function.update s t (s t ^^ (decide (s c₁ = v₁) && decide (s c₂ = v₂))) := rfl
@[simp] theorem sf_stepF_andAdj (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (s : ℕ → Bool) :
    sf_stepF (.andAdj c₁ c₂ t v₁ v₂) s =
      Function.update s t (s t ^^ (decide (s c₁ = v₁) && decide (s c₂ = v₂))) := rfl

@[simp] theorem sf_runF_nil (s : ℕ → Bool) : sf_runF [] s = s := rfl
@[simp] theorem sf_runF_cons (o : NOp) (p : NProg) (s : ℕ → Bool) :
    sf_runF (o :: p) s = sf_runF p (sf_stepF o s) := rfl

@[simp] theorem sf_runF_append (p q : NProg) (s : ℕ → Bool) :
    sf_runF (p ++ q) s = sf_runF q (sf_runF p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih => simp [ih]

@[simp] theorem sf_AndF_nil (s : ℕ → Bool) : sf_AndF [] s ↔ True := Iff.rfl
@[simp] theorem sf_AndF_cons_x (q : ℕ) (p : NProg) (s : ℕ → Bool) :
    sf_AndF (.x q :: p) s ↔ sf_AndF p (sf_stepF (.x q) s) := by simp [sf_AndF]
@[simp] theorem sf_AndF_cons_cx (c t : ℕ) (p : NProg) (s : ℕ → Bool) :
    sf_AndF (.cx c t :: p) s ↔ sf_AndF p (sf_stepF (.cx c t) s) := by simp [sf_AndF]
@[simp] theorem sf_AndF_cons_and (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (p : NProg) (s : ℕ → Bool) :
    sf_AndF (.and c₁ c₂ t v₁ v₂ :: p) s ↔ sf_AndF p (sf_stepF (.and c₁ c₂ t v₁ v₂) s) := by
  simp [sf_AndF]
@[simp] theorem sf_AndF_cons_andAdj (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (p : NProg) (s : ℕ → Bool) :
    sf_AndF (.andAdj c₁ c₂ t v₁ v₂ :: p) s ↔
      s t = (decide (s c₁ = v₁) && decide (s c₂ = v₂)) ∧
        sf_AndF p (sf_stepF (.andAdj c₁ c₂ t v₁ v₂) s) := Iff.rfl

/-- `AndF` of a program with no AND-adjoint is trivial. -/
theorem sf_AndF_of_noAdj (p : NProg) (s : ℕ → Bool)
    (h : ∀ o ∈ p, ∀ c₁ c₂ t v₁ v₂, o ≠ .andAdj c₁ c₂ t v₁ v₂) : sf_AndF p s := by
  induction p generalizing s with
  | nil => trivial
  | cons o p ih =>
    refine ⟨?_, ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))⟩
    cases o with
    | andAdj c₁ c₂ t v₁ v₂ => exact absurd rfl (h _ List.mem_cons_self c₁ c₂ t v₁ v₂)
    | _ => trivial

theorem sf_AndF_append (p q : NProg) (s : ℕ → Bool) :
    sf_AndF (p ++ q) s ↔ sf_AndF p s ∧ sf_AndF q (sf_runF p s) := by
  induction p generalizing s with
  | nil => simp [sf_AndF]
  | cons o p ih =>
    simp only [List.cons_append, sf_AndF, ih, sf_runF_cons]
    tauto

/-- Ops outside the target leave a bit unchanged. -/
theorem sf_stepF_of_ne (o : NOp) (s : ℕ → Bool) (q : ℕ) (h : q ≠ sf_tgt o) :
    sf_stepF o s q = s q := by
  cases o <;> simp_all [sf_stepF, sf_tgt, Function.update_of_ne]

theorem sf_stepF_of_not_mem (o : NOp) (s : ℕ → Bool) (q : ℕ) (h : q ∉ o.qubits) :
    sf_stepF o s q = s q := by
  cases o <;> simp_all [sf_stepF, NOp.qubits, Function.update_of_ne]

/-- A program leaves untouched qubits unchanged. -/
theorem sf_runF_of_not_mem (p : NProg) (s : ℕ → Bool) (q : ℕ) (h : q ∉ p.flatMap NOp.qubits) :
    sf_runF p s q = s q := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    rw [sf_runF_cons, ih _ h.2, sf_stepF_of_not_mem _ _ _ h.1]

theorem sf_stepF_congr (o : NOp) (s s' : ℕ → Bool) (h : ∀ q ∈ o.qubits, s q = s' q) (r : ℕ)
    (hr : s r = s' r) : sf_stepF o s r = sf_stepF o s' r := by
  cases o <;> simp only [sf_stepF, NOp.qubits, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h ⊢ <;>
    first
    | exact hr
    | (simp only [Function.update_apply]; split_ifs <;> simp_all)

/-- A program's result on the bits it touches depends only on those bits (frame lemma). -/
theorem sf_runF_congr (p : NProg) (s s' : ℕ → Bool) (h : ∀ q ∈ p.flatMap NOp.qubits, s q = s' q)
    (q : ℕ) (hq : q ∈ p.flatMap NOp.qubits) : sf_runF p s q = sf_runF p s' q := by
  induction p generalizing s s' with
  | nil => simp at hq
  | cons o p ih =>
    simp only [sf_runF_cons]
    have ho : ∀ r ∈ o.qubits, s r = s' r := fun r hr =>
      h r (by simp only [List.flatMap_cons, List.mem_append]; exact Or.inl hr)
    have hstep : ∀ r ∈ p.flatMap NOp.qubits, sf_stepF o s r = sf_stepF o s' r := fun r hr =>
      sf_stepF_congr o s s' ho r (h r (by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hr))
    by_cases hq' : q ∈ p.flatMap NOp.qubits
    · exact ih _ _ hstep hq'
    · rw [sf_runF_of_not_mem _ _ _ hq', sf_runF_of_not_mem _ _ _ hq']
      exact sf_stepF_congr o s s' ho q (h q hq)

/-! ### Range / flatMap helpers -/

theorem sf_runF_flatMap_range_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_runF ((List.range (n + 1)).flatMap f) s = sf_runF (f n) (sf_runF ((List.range n).flatMap f) s) := by
  simp [List.range_succ, List.flatMap_append]

theorem sf_runF_flatMap_range_reverse_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_runF ((List.range (n + 1)).reverse.flatMap f) s =
      sf_runF ((List.range n).reverse.flatMap f) (sf_runF (f n) s) := by
  simp [List.range_succ, List.reverse_append]

theorem sf_runF_reverse_flatMap_range_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_runF ((List.range (n + 1)).flatMap f).reverse s =
      sf_runF ((List.range n).flatMap f).reverse (sf_runF (f n).reverse s) := by
  simp [List.range_succ, List.flatMap_append, List.reverse_append]

theorem sf_AndF_flatMap_range_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_AndF ((List.range (n + 1)).flatMap f) s ↔
      sf_AndF ((List.range n).flatMap f) s ∧ sf_AndF (f n) (sf_runF ((List.range n).flatMap f) s) := by
  rw [List.range_succ, List.flatMap_append, sf_AndF_append]; simp

theorem sf_AndF_flatMap_range_reverse_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_AndF ((List.range (n + 1)).reverse.flatMap f) s ↔
      sf_AndF (f n) s ∧ sf_AndF ((List.range n).reverse.flatMap f) (sf_runF (f n) s) := by
  rw [List.range_succ, List.reverse_append, List.flatMap_append, sf_AndF_append]; simp

theorem sf_AndF_reverse_flatMap_range_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_AndF ((List.range (n + 1)).flatMap f).reverse s ↔
      sf_AndF (f n).reverse s ∧ sf_AndF ((List.range n).flatMap f).reverse (sf_runF (f n).reverse s) := by
  rw [List.range_succ, List.flatMap_append, List.reverse_append, sf_AndF_append]; simp

/-! ## Basis level -/

section Basis

variable {B : Type*} [RegEncoding B]

/-- The bit function of a basis state. -/
def sf_bits (b : B) : ℕ → Bool := fun q => RegEncoding.bit q b

@[simp] theorem sf_bits_apply (b : B) (q : ℕ) : sf_bits b q = RegEncoding.bit q b := rfl

/-- One classical op on a basis state. -/
def sf_stepB (o : NOp) (b : B) : B :=
  RegEncoding.writeNat (qubitReg (sf_tgt o)) (if sf_stepF o (sf_bits b) (sf_tgt o) then 1 else 0) b

/-- A program on a basis state. -/
def sf_runB : NProg → B → B
  | [], b => b
  | o :: p, b => sf_runB p (sf_stepB o b)

@[simp] theorem sf_runB_nil (b : B) : sf_runB [] b = b := rfl
@[simp] theorem sf_runB_cons (o : NOp) (p : NProg) (b : B) :
    sf_runB (o :: p) b = sf_runB p (sf_stepB o b) := rfl
theorem sf_runB_append (p q : NProg) (b : B) : sf_runB (p ++ q) b = sf_runB q (sf_runB p b) := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih => simp [ih]

/-- Width of `qubitReg`. -/
theorem sf_regSize_qubitReg (q : ℕ) : regSize (qubitReg q) = 1 := rfl

/-- **Single-qubit write.** -/
theorem sf_bit_wq (t q : ℕ) (c : Bool) (b : B) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg t) (if c then 1 else 0) b) =
      if q = t then c else RegEncoding.bit q b := by
  by_cases hq : q = t
  · subst hq
    have h1 := RegEncoding.bit_eq_testBit_toNat (qubitReg q)
      (RegEncoding.writeNat (qubitReg q) (if c then 1 else 0) b) ⟨0, by simp⟩
    rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (by cases c <;> simp [ASize])] at h1
    change RegEncoding.bit q _ = _ at h1
    rw [h1]; cases c <;> simp
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simp [qubitReg, Reg.singleton, hq])]
    simp [hq]

theorem sf_bit_wq' (t q : ℕ) (c : Bool) (b : B) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg t) (if c then 0 else 1) b) =
      if q = t then !c else RegEncoding.bit q b := by
  have : (if c then 0 else 1 : ℕ) = if (!c) then 1 else 0 := by cases c <;> rfl
  rw [this, sf_bit_wq]

/-- **Bit of a step** (unconditional). -/
@[simp] theorem sf_bit_stepB (o : NOp) (b : B) (q : ℕ) :
    RegEncoding.bit q (sf_stepB o b) = sf_stepF o (sf_bits b) q := by
  unfold sf_stepB
  rw [sf_bit_wq]
  split_ifs with h
  · subst h; rfl
  · rw [sf_stepF_of_ne _ _ _ h]; rfl

theorem sf_bits_stepB (o : NOp) (b : B) : sf_bits (sf_stepB o b) = sf_stepF o (sf_bits b) := by
  funext q; exact sf_bit_stepB o b q

/-- **Bit of a run** (unconditional): the Bool model computes `sf_runB`. -/
@[simp] theorem sf_bit_runB (p : NProg) (b : B) (q : ℕ) :
    RegEncoding.bit q (sf_runB p b) = sf_runF p (sf_bits b) q := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih => rw [sf_runB_cons, ih, sf_bits_stepB]; rfl

theorem sf_bits_runB (p : NProg) (b : B) : sf_bits (sf_runB p b) = sf_runF p (sf_bits b) := by
  funext q; exact sf_bit_runB p b q

/-- Basis extensionality through the Bool model. -/
theorem sf_runB_eq_of_bits (p : NProg) (b b' : B) (h : ∀ q, sf_runF p (sf_bits b) q = RegEncoding.bit q b') :
    sf_runB p b = b' :=
  RegEncoding.basis_ext _ _ (fun q => by rw [sf_bit_runB, h])

end Basis

/-! ## Ket laws -/

section Ket

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- Flip of one qubit on a basis state. -/
private def sf_flip (q : ℕ) (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

private theorem sf_bit_flip [LowerGateClass qs] (q r : ℕ) (b : qs.Basis) :
    RegEncoding.bit r (sf_flip q b) = (RegEncoding.bit r b ^^ decide (r = q)) := by
  unfold sf_flip; rw [sf_bit_wq']
  by_cases h : r = q
  · subst h; simp
  · simp [h]

private def sf_xf (v : Bool) (q : ℕ) (b : qs.Basis) : qs.Basis := if v then b else sf_flip q b

private def sf_tof (c₁ c₂ t : ℕ) (b : qs.Basis) : qs.Basis :=
  if RegEncoding.bit c₁ b && RegEncoding.bit c₂ b then sf_flip t b else b

variable [LowerGateClass qs]

private theorem sf_xIf_ket (v : Bool) (q : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (xIf v q) (qs.ket b) = qs.ket (sf_xf v q b) := by
  cases v
  · simp [xIf, sf_xf, LowerGateClass.evalL_X_ket, sf_flip]
  · simp [xIf, sf_xf, LowerGateClass.evalL_id]

private theorem sf_bit_xIfB (v : Bool) (q r : ℕ) (b : qs.Basis) :
    RegEncoding.bit r (sf_xf v q b) = (RegEncoding.bit r b ^^ (decide (r = q) && !v)) := by
  cases v <;> simp [sf_xf, sf_bit_flip]

private theorem sf_toffoli_ket (c₁ c₂ t : ℕ) (b : qs.Basis) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    LowerGateClass.evalL (LowGate.Toffoli c₁ c₂ t) (qs.ket b) =
      qs.ket (sf_tof c₁ c₂ t b) := by
  rw [LowerGateClass.evalL_Toffoli_ket]
  unfold toffoliBasis sf_tof sf_flip
  simp [h12, h1t, h2t]

private theorem sf_bit_tofB (c₁ c₂ t r : ℕ) (b : qs.Basis) :
    RegEncoding.bit r (sf_tof c₁ c₂ t b) =
      (RegEncoding.bit r b ^^ (decide (r = t) && RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)) := by
  unfold sf_tof
  split_ifs with h
  · rw [sf_bit_flip]; simp_all
  · simp only [Bool.and_eq_true, not_and] at h
    cases h1 : RegEncoding.bit c₁ b <;> cases h2 : RegEncoding.bit c₂ b <;> simp_all

/-- **Single-op ket law.** -/
theorem sf_coh_ket_op (o : NOp) (ho : sf_Cl o) (b : qs.Basis) :
    LowerGateClass.evalL o.coh (qs.ket b) = qs.ket (sf_stepB o b) := by
  cases o with
  | x q =>
    rw [NOp.coh, LowerGateClass.evalL_X_ket]
    congr 1
    refine RegEncoding.basis_ext _ _ (fun r => ?_)
    rw [sf_bit_wq', sf_bit_stepB]
    by_cases h : r = q
    · subst h; simp
    · simp [h, Function.update_of_ne]
  | cx c t =>
    have hct : c ≠ t := ho
    rw [NOp.coh, LowerGateClass.evalL_CNOT_ket]
    congr 1
    refine RegEncoding.basis_ext _ _ (fun r => ?_)
    rw [sf_bit_stepB]
    unfold cnotBasis
    rw [ite_eq_right hct]
    by_cases hc : RegEncoding.bit c b = true
    · rw [ite_eq_left hc, sf_bit_wq']
      by_cases h : r = t
      · subst h; simp [hc]
      · simp [h, Function.update_of_ne]
    · rw [ite_eq_right hc]
      by_cases h : r = t
      · subst h; simp [hc]
      · simp [h, Function.update_of_ne]
  | and c₁ c₂ t v₁ v₂ =>
    obtain ⟨h12, h1t, h2t⟩ := ho
    simp only [NOp.coh, andL, LowerGateClass.evalL_seq, sf_xIf_ket, sf_toffoli_ket _ _ _ _ h12 h1t h2t]
    congr 1
    refine RegEncoding.basis_ext _ _ (fun r => ?_)
    simp only [sf_bit_xIfB, sf_bit_tofB, sf_bit_stepB, sf_stepF_and, Function.update_apply, sf_bits_apply]
    have h21 : c₂ ≠ c₁ := Ne.symm h12
    have ht1 : t ≠ c₁ := Ne.symm h1t
    have ht2 : t ≠ c₂ := Ne.symm h2t
    by_cases hr : r = t
    · subst hr; cases v₁ <;> cases v₂ <;> simp [ht1, ht2, h12, h21] <;>
        rcases Bool.eq_false_or_eq_true (RegEncoding.bit c₁ b) with e1 | e1 <;>
        rcases Bool.eq_false_or_eq_true (RegEncoding.bit c₂ b) with e2 | e2 <;> simp [e1, e2]
    · by_cases hr1 : r = c₁
      · subst hr1; cases v₁ <;> cases v₂ <;> simp [hr, h12, h21]
      · by_cases hr2 : r = c₂
        · subst hr2; cases v₁ <;> cases v₂ <;> simp [hr, hr1]
        · simp [hr, hr1, hr2]
  | andAdj c₁ c₂ t v₁ v₂ =>
    obtain ⟨h12, h1t, h2t⟩ := ho
    simp only [NOp.coh, andL, LowerGateClass.evalL_seq, sf_xIf_ket, sf_toffoli_ket _ _ _ _ h12 h1t h2t]
    congr 1
    refine RegEncoding.basis_ext _ _ (fun r => ?_)
    simp only [sf_bit_xIfB, sf_bit_tofB, sf_bit_stepB, sf_stepF_andAdj, Function.update_apply,
      sf_bits_apply]
    have h21 : c₂ ≠ c₁ := Ne.symm h12
    have ht1 : t ≠ c₁ := Ne.symm h1t
    have ht2 : t ≠ c₂ := Ne.symm h2t
    by_cases hr : r = t
    · subst hr; cases v₁ <;> cases v₂ <;> simp [ht1, ht2, h12, h21] <;>
        rcases Bool.eq_false_or_eq_true (RegEncoding.bit c₁ b) with e1 | e1 <;>
        rcases Bool.eq_false_or_eq_true (RegEncoding.bit c₂ b) with e2 | e2 <;> simp [e1, e2]
    · by_cases hr1 : r = c₁
      · subst hr1; cases v₁ <;> cases v₂ <;> simp [hr, h12, h21]
      · by_cases hr2 : r = c₂
        · subst hr2; cases v₁ <;> cases v₂ <;> simp [hr, hr1]
        · simp [hr, hr1, hr2]
  | _ => exact absurd ho id

/-- **Program ket law.** -/
theorem sf_coh_ket (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (b : qs.Basis) :
    LowerGateClass.evalL (NProg.coh p) (qs.ket b) = qs.ket (sf_runB p b) := by
  induction p generalizing b with
  | nil => exact LowerGateClass.evalL_id _
  | cons o p ih =>
    rw [NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op o (hp o List.mem_cons_self),
      ih (fun o' h => hp o' (List.mem_cons_of_mem _ h)), sf_runB_cons]

/-- **`AndOK` from the Bool-level chain.** -/
theorem sf_andOK_ket (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (b : qs.Basis)
    (h : sf_AndF p (sf_bits b)) : AndOK p (qs.ket b) := by
  induction p generalizing b with
  | nil => trivial
  | cons o p ih =>
    have hp' : ∀ o' ∈ p, sf_Cl o' := fun o' h => hp o' (List.mem_cons_of_mem _ h)
    have ho := hp o List.mem_cons_self
    refine ⟨?_, ?_⟩
    · cases o with
      | andAdj c₁ c₂ t v₁ v₂ =>
        obtain ⟨h12, h1t, h2t⟩ := ho
        exact ⟨h12, h1t, h2t, CleanClosure.ket b h.1⟩
      | _ => trivial
    · rw [sf_coh_ket_op o ho]
      refine ih hp' _ ?_
      rw [sf_bits_stepB]; exact h.2

/-- Combined ket law + `AndOK`. -/
theorem sf_ket_and (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (b : qs.Basis) (h : sf_AndF p (sf_bits b)) :
    LowerGateClass.evalL (NProg.coh p) (qs.ket b) = qs.ket (sf_runB p b) ∧ AndOK p (qs.ket b) :=
  ⟨sf_coh_ket p hp b, sf_andOK_ket p hp b h⟩

/-! ## Append lemmas (state level, arbitrary programs) -/

theorem sf_coh_append (p q : NProg) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh (p ++ q)) φ =
      LowerGateClass.evalL (NProg.coh q) (LowerGateClass.evalL (NProg.coh p) φ) := by
  induction p generalizing φ with
  | nil => simp [NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih => simp only [List.cons_append, NProg.coh, LowerGateClass.evalL_seq, ih]

theorem sf_andOK_append (p q : NProg) (φ : qs.State) :
    AndOK (p ++ q) φ ↔ AndOK p φ ∧ AndOK q (LowerGateClass.evalL (NProg.coh p) φ) := by
  induction p generalizing φ with
  | nil => simp [AndOK, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    simp only [List.cons_append, AndOK, ih, NProg.coh, LowerGateClass.evalL_seq]
    tauto

end Ket

/-! ## Register bridge -/

section Reg

variable {B : Type*} [RegEncoding B]

theorem sf_gq_eq (l : List ℕ) (i : ℕ) (h : i < l.length) : gq l i = l[i] :=
  List.getD_eq_getElem _ _ h

theorem sf_gq_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : gq l i ∈ l := by
  rw [sf_gq_eq l i h]; exact List.getElem_mem h

/-- Distinct indices give distinct qubits in a `Nodup` list. -/
theorem sf_gq_inj (l : List ℕ) (hl : l.Nodup) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    gq l i = gq l j ↔ i = j := by
  rw [sf_gq_eq l i hi, sf_gq_eq l j hj]
  exact hl.getElem_inj_iff

theorem sf_gq_idxOf (l : List ℕ) (q : ℕ) (hq : q ∈ l) : gq l (l.idxOf q) = q := by
  rw [sf_gq_eq l _ (List.idxOf_lt_length_of_mem hq)]; exact List.getElem_idxOf _

/-- **Bit `i` of a register.** -/
theorem sf_bit_gq_toNat (r : Reg) (b : B) (i : ℕ) (hi : i < r.width) :
    RegEncoding.bit (gq r.qubits i) b = (RegEncoding.toNat r b).testBit i := by
  have h := RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩
  rw [← h, sf_gq_eq r.qubits i hi]; rfl

theorem sf_bit_mem_toNat (r : Reg) (b : B) (q : ℕ) (hq : q ∈ r.qubits) :
    RegEncoding.bit q b = (RegEncoding.toNat r b).testBit (r.qubits.idxOf q) := by
  conv_lhs => rw [← sf_gq_idxOf r.qubits q hq]
  exact sf_bit_gq_toNat r b _ (List.idxOf_lt_length_of_mem hq)

theorem sf_toNat_lt (r : Reg) (b : B) : RegEncoding.toNat r b < 2 ^ r.width :=
  RegEncoding.toNat_lt_ASize r b

/-- A register's value from its bits. -/
theorem sf_toNat_eq_of_bits (r : Reg) (b : B) (v : ℕ) (hv : v < 2 ^ r.width)
    (h : ∀ i < r.width, RegEncoding.bit (gq r.qubits i) b = v.testBit i) : RegEncoding.toNat r b = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < r.width
  · rw [← sf_bit_gq_toNat r b i hi, h i hi]
  · have hw : 2 ^ r.width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sf_toNat_lt r b) hw),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hw)]

/-- Registers with equal bits have equal values. -/
theorem sf_toNat_congr (r : Reg) (b₁ b₂ : B)
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b₁ = RegEncoding.bit q b₂) :
    RegEncoding.toNat r b₁ = RegEncoding.toNat r b₂ := by
  refine sf_toNat_eq_of_bits r b₁ _ (sf_toNat_lt r b₂) (fun i hi => ?_)
  rw [h _ (sf_gq_mem _ i hi), sf_bit_gq_toNat r b₂ i hi]

theorem sf_toNat_eq_zero_iff (r : Reg) (b : B) :
    RegEncoding.toNat r b = 0 ↔ ∀ q ∈ r.qubits, RegEncoding.bit q b = false := by
  constructor
  · intro h q hq
    rw [sf_bit_mem_toNat r b q hq, h, Nat.zero_testBit]
  · intro h
    refine sf_toNat_eq_of_bits r b 0 (Nat.two_pow_pos _) (fun i hi => ?_)
    rw [h _ (sf_gq_mem _ i hi), Nat.zero_testBit]

/-- Bit `i` of a register after writing `v`. -/
theorem sf_bit_gq_writeNat (r : Reg) (v : ℕ) (b : B) (i : ℕ) (hi : i < r.width) (hv : v < 2 ^ r.width) :
    RegEncoding.bit (gq r.qubits i) (RegEncoding.writeNat r v b) = v.testBit i := by
  rw [sf_bit_gq_toNat r _ i hi, RegEncoding.toNat_writeNat_of_lt r v b hv]

theorem sf_bit_writeNat_out (r : Reg) (v : ℕ) (b : B) (q : ℕ) (hq : q ∉ r.qubits) :
    RegEncoding.bit q (RegEncoding.writeNat r v b) = RegEncoding.bit q b :=
  RegEncoding.bit_writeNat_out r v b q hq

/-- **Bits after a register write** (closed form). -/
theorem sf_bit_writeNat (r : Reg) (v : ℕ) (b : B) (q : ℕ) (hv : v < 2 ^ r.width) :
    RegEncoding.bit q (RegEncoding.writeNat r v b) =
      if q ∈ r.qubits then v.testBit (r.qubits.idxOf q) else RegEncoding.bit q b := by
  split_ifs with hq
  · rw [sf_bit_mem_toNat r _ q hq, RegEncoding.toNat_writeNat_of_lt r v b hv]
  · exact RegEncoding.bit_writeNat_out r v b q hq

theorem sf_toNat_writeNat (r : Reg) (v : ℕ) (b : B) (hv : v < 2 ^ r.width) :
    RegEncoding.toNat r (RegEncoding.writeNat r v b) = v :=
  RegEncoding.toNat_writeNat_of_lt r v b hv

/-- Writing a disjoint register does not change a register's value. -/
theorem sf_toNat_writeNat_disj (r r' : Reg) (v : ℕ) (b : B) (h : ∀ q ∈ r.qubits, q ∉ r'.qubits) :
    RegEncoding.toNat r (RegEncoding.writeNat r' v b) = RegEncoding.toNat r b :=
  sf_toNat_congr r _ _ (fun q hq => RegEncoding.bit_writeNat_out r' v b q (h q hq))

/-- A register untouched by a program keeps its value. -/
theorem sf_toNat_runB_of_not_mem (r : Reg) (p : NProg) (b : B)
    (h : ∀ q ∈ r.qubits, q ∉ p.flatMap NOp.qubits) :
    RegEncoding.toNat r (sf_runB p b) = RegEncoding.toNat r b :=
  sf_toNat_congr r _ _ (fun q hq => by rw [sf_bit_runB, sf_runF_of_not_mem _ _ _ (h q hq)]; rfl)

/-- Register value of a run, from the Bool model. -/
theorem sf_toNat_runB (r : Reg) (p : NProg) (b : B) (v : ℕ) (hv : v < 2 ^ r.width)
    (h : ∀ i < r.width, sf_runF p (sf_bits b) (gq r.qubits i) = v.testBit i) :
    RegEncoding.toNat r (sf_runB p b) = v :=
  sf_toNat_eq_of_bits r _ v hv (fun i hi => by rw [sf_bit_runB]; exact h i hi)

/-- Single-qubit register: bit and value. -/
theorem sf_bit_qubitReg_writeNat (t q : ℕ) (c : Bool) (b : B) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg t) (if c then 1 else 0) b) =
      if q = t then c else RegEncoding.bit q b := sf_bit_wq t q c b

theorem sf_qubitReg_qubits (t : ℕ) : (qubitReg t).qubits = [t] := rfl
theorem sf_qubitReg_width (t : ℕ) : (qubitReg t).width = 1 := rfl

/-- Width of a register as list length. -/
theorem sf_width (r : Reg) : r.width = r.qubits.length := rfl

end Reg


/-! ## AddKet: abstract adder on injective qubit maps -/

def sf_add_fwd (A B C : ℕ → ℕ) (d' : ℕ) : NProg :=
  [NOp.cx (C d') (A (d' + 1)), NOp.cx (C d') (B (d' + 1)),
    NOp.and (A (d' + 1)) (B (d' + 1)) (C (d' + 1)) true true, NOp.cx (C d') (C (d' + 1))]

def sf_add_bwd (A B C : ℕ → ℕ) (d' : ℕ) : NProg :=
  [NOp.cx (C d') (C (d' + 1)), NOp.andAdj (A (d' + 1)) (B (d' + 1)) (C (d' + 1)) true true,
    NOp.cx (C d') (A (d' + 1)), NOp.cx (A (d' + 1)) (B (d' + 1))]

def sf_add_P (A B C : ℕ → ℕ) (m : ℕ) : NProg :=
  [NOp.and (A 0) (B 0) (C 0) true true] ++ (List.range m).flatMap (sf_add_fwd A B C) ++
    [NOp.cx (C m) (B (m + 1)), NOp.cx (A (m + 1)) (B (m + 1))] ++
    (List.range m).reverse.flatMap (sf_add_bwd A B C) ++
    [NOp.andAdj (A 0) (B 0) (C 0) true true, NOp.cx (A 0) (B 0)]

/-- Carry into bit `d`, computed from the bit function. -/
def sf_add_cr (s : ℕ → Bool) (A B : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => ((s (A d) ^^ sf_add_cr s A B d) && (s (B d) ^^ sf_add_cr s A B d)) ^^ sf_add_cr s A B d

theorem sf_add_cr_zero (s : ℕ → Bool) (A B : ℕ → ℕ) : sf_add_cr s A B 0 = false := rfl
theorem sf_add_cr_succ (s : ℕ → Bool) (A B : ℕ → ℕ) (d : ℕ) : sf_add_cr s A B (d + 1) =
    (((s (A d) ^^ sf_add_cr s A B d) && (s (B d) ^^ sf_add_cr s A B d)) ^^ sf_add_cr s A B d) := rfl

def sf_add_FInv (A B C : ℕ → ℕ) (s t : ℕ → Bool) (k : ℕ) : Prop :=
  (∀ d, t (A d) = if 1 ≤ d ∧ d ≤ k then (s (A d) ^^ sf_add_cr s A B d) else s (A d)) ∧
  (∀ d, t (B d) = if 1 ≤ d ∧ d ≤ k then (s (B d) ^^ sf_add_cr s A B d) else s (B d)) ∧
  (∀ d, t (C d) = if d ≤ k then sf_add_cr s A B (d + 1) else s (C d)) ∧
  (∀ q, (∀ i, q ≠ A i) → (∀ i, q ≠ B i) → (∀ i, q ≠ C i) → t q = s q)

section AddAbs

variable {A B C : ℕ → ℕ} (hA : Function.Injective A) (hB : Function.Injective B)
  (hC : Function.Injective C) (hAB : ∀ i j, A i ≠ B j) (hAC : ∀ i j, A i ≠ C j) (hBC : ∀ i j, B i ≠ C j)
include hA hB hC hAB hAC hBC

/-- Equality tests within a register and the reverse directions of the three disjointness laws. -/
private theorem sf_add_wire_eqs :
    (∀ i j, A i = A j ↔ i = j) ∧ (∀ i j, B i = B j ↔ i = j) ∧ (∀ i j, C i = C j ↔ i = j) ∧
    (∀ i j, B i ≠ A j) ∧ (∀ i j, C i ≠ A j) ∧ (∀ i j, C i ≠ B j) :=
  ⟨fun _ _ => hA.eq_iff, fun _ _ => hB.eq_iff, fun _ _ => hC.eq_iff,
   fun i j => (hAB j i).symm, fun i j => (hAC j i).symm, fun i j => (hBC j i).symm⟩

theorem sf_add_fwd_base (s : ℕ → Bool) (hs : s (C 0) = false) :
    sf_add_FInv A B C s (sf_runF [NOp.and (A 0) (B 0) (C 0) true true] s) 0 := by
  obtain ⟨-, -, eCC, -, -, -⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun q _ _ hq => ?_⟩
  · simp [hAC]; intros; omega
  · simp [hBC]; intros; omega
  · by_cases hd : d = 0
    · subst hd; simp [sf_add_cr_succ, sf_add_cr_zero, hs]
    · simp [eCC, hd]
  · simp [hq]

theorem sf_add_fwd_step (s t : ℕ → Bool) (k : ℕ) (ht : sf_add_FInv A B C s t k)
    (hs : s (C (k + 1)) = false) :
    sf_add_FInv A B C s (sf_runF (sf_add_fwd A B C k) t) (k + 1) := by
  obtain ⟨eAA, eBB, eCC, hBA, hCA, hCB⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  have hnn : ∀ n : ℕ, (n = n + 1) = False := fun n => by simp
  obtain ⟨tA, tB, tC, tO⟩ := ht
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun q hqA hqB hqC => ?_⟩
  · simp only [sf_add_fwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_and, Function.update_apply,
      eAA, hAB, hAC, hBA, hCA, hCB, eCC, ite_false, hnn]
    by_cases hd : d = k + 1
    · subst hd; simp [tA, tC]
    · simp only [hd, ite_false, tA]
      split_ifs <;> first | rfl | omega
  · simp only [sf_add_fwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_and, Function.update_apply,
      eBB, hAB, hBA, hCA, hCB, hBC, eCC, ite_false, hnn]
    by_cases hd : d = k + 1
    · subst hd; simp [tB, tC]
    · simp only [hd, ite_false, tB]
      split_ifs <;> first | rfl | omega
  · simp only [sf_add_fwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_and, Function.update_apply,
      hAB, hBA, hCA, hCB, eCC, ite_false, hnn]
    by_cases hd : d = k + 1
    · subst hd
      simp only [ite_true, tA, tB, tC]
      simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false, hs,
        show 1 ≤ k + 1 by omega]
      rw [sf_add_cr_succ s A B (k + 1)]
      cases s (A (k + 1)) <;> cases s (B (k + 1)) <;> cases sf_add_cr s A B (k + 1) <;> rfl
    · simp only [hd, ite_false, tC]
      split_ifs <;> first | rfl | omega
  · simp [sf_add_fwd, Function.update_apply, hqA, hqB, hqC, tO q hqA hqB hqC]


theorem sf_add_fwd_loop (s : ℕ → Bool) (m : ℕ) (hs : ∀ d ≤ m, s (C d) = false) :
    ∀ k ≤ m, sf_add_FInv A B C s
      (sf_runF ((List.range k).flatMap (sf_add_fwd A B C))
        (sf_runF [NOp.and (A 0) (B 0) (C 0) true true] s)) k := by
  intro k
  induction k with
  | zero => intro _; simpa using sf_add_fwd_base hA hB hC hAB hAC hBC s (hs 0 (Nat.zero_le _))
  | succ k ih =>
    intro hk
    rw [sf_runF_flatMap_range_succ]
    exact sf_add_fwd_step hA hB hC hAB hAC hBC s _ k (ih (by omega)) (hs _ hk)

end AddAbs

def sf_add_BInv (A B C : ℕ → ℕ) (s t : ℕ → Bool) (m n : ℕ) : Prop :=
  (∀ d, t (A d) = if 1 ≤ d ∧ d ≤ n then (s (A d) ^^ sf_add_cr s A B d) else s (A d)) ∧
  (∀ d, t (B d) = if 1 ≤ d ∧ d ≤ n then (s (B d) ^^ sf_add_cr s A B d)
    else if n < d ∧ d ≤ m + 1 then (s (A d) ^^ s (B d) ^^ sf_add_cr s A B d) else s (B d)) ∧
  (∀ d, t (C d) = if d ≤ n then sf_add_cr s A B (d + 1) else s (C d)) ∧
  (∀ q, (∀ i, q ≠ A i) → (∀ i, q ≠ B i) → (∀ i, q ≠ C i) → t q = s q)

section AddAbs2

variable {A B C : ℕ → ℕ} (hA : Function.Injective A) (hB : Function.Injective B)
  (hC : Function.Injective C) (hAB : ∀ i j, A i ≠ B j) (hAC : ∀ i j, A i ≠ C j) (hBC : ∀ i j, B i ≠ C j)
include hA hB hC hAB hAC hBC

theorem sf_add_mid (s t : ℕ → Bool) (m : ℕ) (ht : sf_add_FInv A B C s t m) :
    sf_add_BInv A B C s
      (sf_runF [NOp.cx (C m) (B (m + 1)), NOp.cx (A (m + 1)) (B (m + 1))] t) m m := by
  obtain ⟨-, eBB, -, -, -, hCB⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  obtain ⟨tA, tB, tC, tO⟩ := ht
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun q hqA hqB hqC => ?_⟩
  · simp [hAB, tA]
  · simp only [sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_apply, eBB, ite_false,
      hAB]
    by_cases hd : d = m + 1
    · subst hd; simp only [ite_true, tA, tB, tC]
      simp only [show ¬ (m + 1 ≤ m) by omega, and_false, ite_false, le_refl, ite_true,
        show m < m + 1 by omega, and_self]
      cases s (A (m + 1)) <;> cases s (B (m + 1)) <;> cases sf_add_cr s A B (m + 1) <;> rfl
    · simp only [hd, ite_false, tB]
      split_ifs <;> first | rfl | omega
  · simp [Function.update_apply, hCB, tC]
  · simp [Function.update_apply, hqB, tO q hqA hqB hqC]

theorem sf_add_bwd_step (s t : ℕ → Bool) (m n : ℕ) (ht : sf_add_BInv A B C s t m (n + 1))
    (hn : n + 1 ≤ m) (hs : s (C (n + 1)) = false) :
    sf_add_BInv A B C s (sf_runF (sf_add_bwd A B C n) t) m n ∧ sf_AndF (sf_add_bwd A B C n) t := by
  obtain ⟨eAA, eBB, eCC, hBA, hCA, hCB⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  have hnn : ∀ n : ℕ, (n = n + 1) = False := fun n => by simp
  obtain ⟨tA, tB, tC, tO⟩ := ht
  refine ⟨⟨fun d => ?_, fun d => ?_, fun d => ?_, fun q hqA hqB hqC => ?_⟩, ?_⟩
  · simp only [sf_add_bwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      eAA, hAB, hAC, hBA, hBC, eCC, ite_false, hnn]
    by_cases hd : d = n + 1
    · subst hd
      simp only [ite_true, tA, tC, le_refl, and_self, show 1 ≤ n + 1 by omega, show n ≤ n + 1 by omega,
        show ¬ (n + 1 ≤ n) by omega, and_false, ite_false]
      cases s (A (n + 1)) <;> cases sf_add_cr s A B (n + 1) <;> rfl
    · simp only [hd, ite_false, tA]
      split_ifs <;> first | rfl | omega
  · simp only [sf_add_bwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      eBB, hAC, hBA, hBC, eCC, ite_false, hnn]
    by_cases hd : d = n + 1
    · subst hd
      simp only [ite_true, tA, tB, tC, le_refl, and_self, show 1 ≤ n + 1 by omega, show n ≤ n + 1 by omega,
        show ¬ (n + 1 ≤ n) by omega, and_false, ite_false, show n < n + 1 by omega, and_true,
        show n + 1 ≤ m + 1 by omega, ite_true]
      cases s (A (n + 1)) <;> cases s (B (n + 1)) <;> cases sf_add_cr s A B (n + 1) <;> rfl
    · simp only [hd, ite_false, tB]
      split_ifs <;> first | rfl | omega
  · simp only [sf_add_bwd, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      hAC, hBA, hCA, hCB, hBC, eCC, ite_false, hnn]
    by_cases hd : d = n + 1
    · subst hd
      simp only [ite_true, tA, tB, tC, le_refl, and_self, show 1 ≤ n + 1 by omega, show n ≤ n + 1 by omega,
        show ¬ (n + 1 ≤ n) by omega, ite_false, hs]
      rw [sf_add_cr_succ s A B (n + 1)]
      cases s (A (n + 1)) <;> cases s (B (n + 1)) <;> cases sf_add_cr s A B (n + 1) <;> rfl
    · simp only [hd, ite_false, tC]
      split_ifs <;> first | rfl | omega
  · simp [sf_add_bwd, Function.update_apply, hqA, hqB, hqC, tO q hqA hqB hqC]
  · simp only [sf_add_bwd, sf_AndF_cons_cx, sf_AndF_cons_andAdj, sf_AndF_nil, and_true, sf_stepF_cx,
      Function.update_apply, ite_true, tA, tB, tC]
    simp only [le_refl, and_self, show 1 ≤ n + 1 by omega, show n ≤ n + 1 by omega,
        ite_true]
    rw [sf_add_cr_succ s A B (n + 1)]
    cases s (A (n + 1)) <;> cases s (B (n + 1)) <;> cases sf_add_cr s A B (n + 1) <;> simp

end AddAbs2

section AddAbs3

variable {A B C : ℕ → ℕ} (hA : Function.Injective A) (hB : Function.Injective B)
  (hC : Function.Injective C) (hAB : ∀ i j, A i ≠ B j) (hAC : ∀ i j, A i ≠ C j) (hBC : ∀ i j, B i ≠ C j)
include hA hB hC hAB hAC hBC

theorem sf_add_bwd_loop (s : ℕ → Bool) (m : ℕ) (hs : ∀ d ≤ m, s (C d) = false) :
    ∀ n ≤ m, ∀ t, sf_add_BInv A B C s t m n →
      sf_add_BInv A B C s (sf_runF ((List.range n).reverse.flatMap (sf_add_bwd A B C)) t) m 0 ∧
        sf_AndF ((List.range n).reverse.flatMap (sf_add_bwd A B C)) t := by
  intro n
  induction n with
  | zero => intro _ t ht; exact ⟨by simpa using ht, by simp⟩
  | succ n ih =>
    intro hn t ht
    rw [sf_runF_flatMap_range_reverse_succ, sf_AndF_flatMap_range_reverse_succ]
    obtain ⟨h1, h2⟩ := sf_add_bwd_step hA hB hC hAB hAC hBC s t m n ht hn (hs _ hn)
    obtain ⟨h3, h4⟩ := ih (by omega) _ h1
    exact ⟨h3, h2, h4⟩

theorem sf_add_final (s t : ℕ → Bool) (m : ℕ) (ht : sf_add_BInv A B C s t m 0) (hs : s (C 0) = false) :
    let u := sf_runF [NOp.andAdj (A 0) (B 0) (C 0) true true, NOp.cx (A 0) (B 0)] t
    ((∀ d, u (A d) = s (A d)) ∧
      (∀ d, u (B d) = if d ≤ m + 1 then (s (A d) ^^ s (B d) ^^ sf_add_cr s A B d) else s (B d)) ∧
      (∀ d, u (C d) = s (C d)) ∧
      (∀ q, (∀ i, q ≠ A i) → (∀ i, q ≠ B i) → (∀ i, q ≠ C i) → u q = s q)) ∧
    sf_AndF [NOp.andAdj (A 0) (B 0) (C 0) true true, NOp.cx (A 0) (B 0)] t := by
  obtain ⟨-, eBB, eCC, -, -, hCB⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  obtain ⟨tA, tB, tC, tO⟩ := ht
  intro u
  refine ⟨⟨fun d => ?_, fun d => ?_, fun d => ?_, fun q hqA hqB hqC => ?_⟩, ?_⟩
  · simp only [u, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      hAB, hAC, ite_false, tA]
    split_ifs <;> first | rfl | omega
  · simp only [u, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      eBB, hBC, hAC, ite_false]
    by_cases hd : d = 0
    · subst hd
      simp only [ite_true, tA, tB, show ¬ (1 ≤ 0) by omega, ite_false, zero_le,
        and_true, Nat.lt_irrefl, sf_add_cr_zero]
      cases s (A 0) <;> cases s (B 0) <;> rfl
    · simp only [hd, ite_false, tB]
      split_ifs <;> first | rfl | omega
  · simp only [u, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj, Function.update_apply,
      eCC, hBC, hAC, hCB, ite_false]
    by_cases hd : d = 0
    · subst hd
      simp only [ite_true, tA, tB, tC, show ¬ (1 ≤ 0) by omega, false_and, ite_false, zero_le, hs,
        sf_add_cr_succ, sf_add_cr_zero]
      cases s (A 0) <;> cases s (B 0) <;> rfl
    · simp only [hd, ite_false, tC]
      split_ifs <;> first | rfl | omega
  · simp [u, Function.update_apply, hqB, hqC, tO q hqA hqB hqC]
  · simp only [sf_AndF_cons_cx, sf_AndF_cons_andAdj, sf_AndF_nil, and_true, tA, tB, tC,
      show ¬ (1 ≤ 0) by omega, ite_false, zero_le, ite_true, sf_add_cr_succ, sf_add_cr_zero,
      Nat.lt_irrefl]
    cases s (A 0) <;> cases s (B 0) <;> simp

theorem sf_add_main (s : ℕ → Bool) (m : ℕ) (hs : ∀ d ≤ m, s (C d) = false) :
    let u := sf_runF (sf_add_P A B C m) s
    ((∀ d, u (A d) = s (A d)) ∧
      (∀ d, u (B d) = if d ≤ m + 1 then (s (A d) ^^ s (B d) ^^ sf_add_cr s A B d) else s (B d)) ∧
      (∀ d, u (C d) = s (C d)) ∧
      (∀ q, (∀ i, q ≠ A i) → (∀ i, q ≠ B i) → (∀ i, q ≠ C i) → u q = s q)) ∧
    sf_AndF (sf_add_P A B C m) s := by
  intro u
  have h1 := sf_add_fwd_loop hA hB hC hAB hAC hBC s m hs m le_rfl
  have h2 := sf_add_mid hA hB hC hAB hAC hBC s _ m h1
  have h3 := sf_add_bwd_loop hA hB hC hAB hAC hBC s m hs m le_rfl _ h2
  have h4 := sf_add_final hA hB hC hAB hAC hBC s _ m h3.1 (hs 0 (Nat.zero_le _))
  refine ⟨by simp only [u, sf_add_P, sf_runF_append]; exact h4.1, ?_⟩
  simp only [sf_add_P, sf_AndF_append, sf_runF_append]
  refine ⟨⟨⟨⟨by simp, ?_⟩, by simp⟩, h3.2⟩, h4.2⟩
  apply sf_AndF_of_noAdj
  intro o ho c₁ c₂ t v₁ v₂ he
  subst he
  simp [sf_add_fwd] at ho

theorem sf_add_Cl (m : ℕ) : ∀ o ∈ sf_add_P A B C m, sf_Cl o := by
  obtain ⟨-, -, eCC, -, hCA, hCB⟩ := sf_add_wire_eqs hA hB hC hAB hAC hBC
  intro o ho
  simp only [sf_add_P, sf_add_fwd, sf_add_bwd, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at ho
  rcases ho with (((h | ⟨a, -, h | h | h | h⟩) | h | h) | ⟨a, -, h | h | h | h⟩) | h | h <;>
    subst h <;> simp [sf_Cl, eCC, hAB, hAC, hBC, hCA, hCB]

end AddAbs3
end Shor.VE2.Native
namespace Shor.VE2.Native
def sf_add_cN (X Y d : ℕ) : Bool := decide (2 ^ d ≤ X % 2 ^ d + Y % 2 ^ d)

theorem sf_add_cN_zero (X Y : ℕ) : sf_add_cN X Y 0 = false := by
  simp [sf_add_cN, Nat.mod_one]

theorem sf_add_split (X Y d : ℕ) :
    X + Y = (X % 2 ^ d + Y % 2 ^ d) + 2 ^ d * (X / 2 ^ d + Y / 2 ^ d) := by
  have h1 := Nat.div_add_mod X (2 ^ d); have h2 := Nat.div_add_mod Y (2 ^ d)
  rw [Nat.mul_add]; omega

theorem sf_add_cN_succ (X Y d : ℕ) :
    sf_add_cN X Y (d + 1) =
      (((X.testBit d ^^ sf_add_cN X Y d) && (Y.testBit d ^^ sf_add_cN X Y d)) ^^ sf_add_cN X Y d) := by
  unfold sf_add_cN
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  have hP : 0 < 2 ^ d := Nat.two_pow_pos d
  have hx := Nat.mod_lt X hP; have hy := Nat.mod_lt Y hP
  generalize 2 ^ d = P at *
  rcases Nat.mod_two_eq_zero_or_one (X / P) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (Y / P) with hb | hb <;> rw [ha, hb] <;>
  by_cases h : P ≤ X % P + Y % P <;> simp [h] <;> omega

theorem sf_add_testBit (X Y d : ℕ) :
    (X + Y).testBit d = (X.testBit d ^^ Y.testBit d ^^ sf_add_cN X Y d) := by
  unfold sf_add_cN
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, sf_add_split X Y d]
  have hP : 0 < 2 ^ d := Nat.two_pow_pos d
  have hx := Nat.mod_lt X hP; have hy := Nat.mod_lt Y hP
  rw [Nat.add_mul_div_left _ _ hP]
  generalize 2 ^ d = P at *
  by_cases h : P ≤ X % P + Y % P
  · have : (X % P + Y % P) / P = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; simp only [h, decide_true]
    rcases Nat.mod_two_eq_zero_or_one (X / P) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (Y / P) with hb | hb <;> simp [ha, hb] <;> omega
  · have : (X % P + Y % P) / P = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp only [h, decide_false]
    rcases Nat.mod_two_eq_zero_or_one (X / P) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (Y / P) with hb | hb <;> simp [ha, hb] <;> omega

/-! ## AddKet: concrete instantiation -/

/-- Injective extension of a qubit list. -/
def sf_add_ext (l : List ℕ) (F k : ℕ) (i : ℕ) : ℕ := if i < l.length then gq l i else F + 3 * i + k

theorem sf_add_ext_of_lt (l : List ℕ) (F k i : ℕ) (h : i < l.length) : sf_add_ext l F k i = gq l i := by
  simp [sf_add_ext, h]

theorem sf_add_ext_inj (l : List ℕ) (hl : l.Nodup) (F k : ℕ) (hF : ∀ q ∈ l, q < F) :
    Function.Injective (sf_add_ext l F k) := by
  intro i j h
  unfold sf_add_ext at h
  split_ifs at h with hi hj hj
  · exact (sf_gq_inj l hl i j hi hj).1 h
  · have := hF _ (sf_gq_mem l i hi); omega
  · have := hF _ (sf_gq_mem l j hj); omega
  · omega

theorem sf_add_ext_ne (l l' : List ℕ) (F k k' : ℕ) (hk : k ≠ k') (hk1 : k < 3) (hk2 : k' < 3)
    (hF : ∀ q ∈ l, q < F) (hF' : ∀ q ∈ l', q < F) (hd : ∀ x ∈ l, ∀ y ∈ l', x ≠ y) :
    ∀ i j, sf_add_ext l F k i ≠ sf_add_ext l' F k' j := by
  intro i j h
  unfold sf_add_ext at h
  split_ifs at h with hi hj hj
  · exact hd _ (sf_gq_mem l i hi) _ (sf_gq_mem l' j hj) h
  · have := hF _ (sf_gq_mem l i hi); omega
  · have := hF' _ (sf_gq_mem l' j hj); omega
  · omega

theorem sf_add_cr_eq (s : ℕ → Bool) (A B : ℕ → ℕ) (X Y w : ℕ) (hA : ∀ i < w, s (A i) = X.testBit i)
    (hB : ∀ i < w, s (B i) = Y.testBit i) : ∀ d ≤ w, sf_add_cr s A B d = sf_add_cN X Y d := by
  intro d
  induction d with
  | zero => intro _; rw [sf_add_cr_zero, sf_add_cN_zero]
  | succ d ih =>
    intro hd
    rw [sf_add_cr_succ, sf_add_cN_succ, ih (by omega), hA d (by omega), hB d (by omega)]

theorem sf_add_addN_eq (a b c : List ℕ) (m F : ℕ) (ha : a.length = m + 2) (hb : b.length = m + 2)
    (hc : c.length = m + 1) :
    addN a b c = sf_add_P (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_add_ext c F 2) m := by
  have e1 : m + 2 - 2 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  simp only [addN, hb, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ite_false, e1, e2, sf_add_P]
  have hA : ∀ i < m + 2, sf_add_ext a F 0 i = gq a i := fun i hi => sf_add_ext_of_lt _ _ _ _ (by omega)
  have hB : ∀ i < m + 2, sf_add_ext b F 1 i = gq b i := fun i hi => sf_add_ext_of_lt _ _ _ _ (by omega)
  have hC : ∀ i < m + 1, sf_add_ext c F 2 i = gq c i := fun i hi => sf_add_ext_of_lt _ _ _ _ (by omega)
  rw [hA 0 (by omega), hB 0 (by omega), hC 0 (by omega), hA (m + 1) (by omega), hB (m + 1) (by omega),
    hC m (by omega)]
  have hf : ∀ f, (∀ d < m, f d = sf_add_fwd (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_add_ext c F 2) d) →
      (List.range m).flatMap f = (List.range m).flatMap
        (sf_add_fwd (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_add_ext c F 2)) :=
    fun f hf => List.flatMap_congr (fun d hd => hf d (List.mem_range.1 hd))
  have hg : ∀ f, (∀ d < m, f d = sf_add_bwd (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_add_ext c F 2) d) →
      (List.range m).reverse.flatMap f = (List.range m).reverse.flatMap
        (sf_add_bwd (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_add_ext c F 2)) :=
    fun f hf => List.flatMap_congr (fun d hd => hf d (List.mem_range.1 (List.mem_reverse.1 hd)))
  rw [hf, hg]
  · intro d hd
    simp only [sf_add_bwd, Nat.add_sub_cancel, hA (d + 1) (by omega), hB (d + 1) (by omega),
      hC d (by omega), hC (d + 1) (by omega)]
  · intro d hd
    simp only [sf_add_fwd, Nat.add_sub_cancel, hA (d + 1) (by omega), hB (d + 1) (by omega),
      hC d (by omega), hC (d + 1) (by omega)]


/-- **Qualtran's adder ket law.** -/
theorem sf_AddKet (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AddKet qs := by
  intro a b c hab hb1 hcb hnd x hc0
  have hwa : a.qubits.length = b.qubits.length := hab
  have hwc : c.qubits.length + 1 = b.qubits.length := hcb
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_append] at hnd'
  obtain ⟨⟨hna, hnb, hdab⟩, hnc, hdabc⟩ := hnd'
  have hR : (RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ b.width < 2 ^ b.width :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hcz : ∀ q ∈ c.qubits, RegEncoding.bit q x = false := (sf_toNat_eq_zero_iff c x).1 hc0
  have key : ∀ i < b.width,
      ((RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ b.width).testBit i =
        (RegEncoding.bit (gq a.qubits i) x ^^ RegEncoding.bit (gq b.qubits i) x ^^
          sf_add_cN (RegEncoding.toNat a x) (RegEncoding.toNat b x) i) := by
    intro i hi
    rw [Nat.testBit_mod_two_pow, sf_add_testBit, sf_bit_gq_toNat a x i (by rw [hab]; exact hi),
      sf_bit_gq_toNat b x i hi]
    simp [hi]
  rcases Nat.lt_or_ge b.width 2 with hw | hw
  · have hw1 : b.qubits.length = 1 := by have := sf_width b; omega
    have hadd : addN a.qubits b.qubits c.qubits = [NOp.cx (gq a.qubits 0) (gq b.qubits 0)] := by
      simp [addN, hw1]
    rw [hadd]
    have hne : gq a.qubits 0 ≠ gq b.qubits 0 :=
      hdab _ (sf_gq_mem _ 0 (by omega)) _ (sf_gq_mem _ 0 (by omega))
    obtain ⟨h1, h2⟩ := sf_ket_and (qs := qs) [NOp.cx (gq a.qubits 0) (gq b.qubits 0)]
      (fun o ho => by rw [List.mem_singleton] at ho; subst ho; exact hne) x (by simp)
    refine ⟨?_, h2⟩
    rw [h1]; congr 1
    apply sf_runB_eq_of_bits
    intro q
    rw [sf_bit_writeNat _ _ _ _ hR]
    obtain ⟨q0, hq0⟩ := List.length_eq_one_iff.1 hw1
    have hg : gq b.qubits 0 = q0 := by simp [hq0]
    have k0 := key 0 (by omega)
    rw [hg, sf_add_cN_zero] at k0
    simp only [sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_apply, sf_bits_apply, hq0,
      List.mem_singleton]
    by_cases h : q = q0
    · subst h; simp [gq, k0, Bool.xor_comm]
    · simp [gq, h]
  · obtain ⟨m, hm⟩ : ∃ m, b.width = m + 2 := ⟨b.width - 2, by omega⟩
    have hbl : b.qubits.length = m + 2 := hm
    have hal : a.qubits.length = m + 2 := by omega
    have hcl : c.qubits.length = m + 1 := by omega
    obtain ⟨F, hF⟩ : ∃ F, ∀ q ∈ a.qubits ++ b.qubits ++ c.qubits, q < F :=
      ⟨_, fun q hq => Nat.lt_succ_of_le (List.le_sum_of_mem hq)⟩
    have hFa : ∀ q ∈ a.qubits, q < F := fun q hq => hF q (by simp [hq])
    have hFb : ∀ q ∈ b.qubits, q < F := fun q hq => hF q (by simp [hq])
    have hFc : ∀ q ∈ c.qubits, q < F := fun q hq => hF q (by simp [hq])
    have hdac : ∀ u ∈ a.qubits, ∀ v ∈ c.qubits, u ≠ v :=
      fun u hu v hv => hdabc u (List.mem_append_left _ hu) v hv
    have hdbc : ∀ u ∈ b.qubits, ∀ v ∈ c.qubits, u ≠ v :=
      fun u hu v hv => hdabc u (List.mem_append_right _ hu) v hv
    have iA := sf_add_ext_inj a.qubits hna F 0 hFa
    have iB := sf_add_ext_inj b.qubits hnb F 1 hFb
    have iC := sf_add_ext_inj c.qubits hnc F 2 hFc
    have dAB := sf_add_ext_ne a.qubits b.qubits F 0 1 (by decide) (by decide) (by decide) hFa hFb hdab
    have dAC := sf_add_ext_ne a.qubits c.qubits F 0 2 (by decide) (by decide) (by decide) hFa hFc hdac
    have dBC := sf_add_ext_ne b.qubits c.qubits F 1 2 (by decide) (by decide) (by decide) hFb hFc hdbc
    rw [sf_add_addN_eq a.qubits b.qubits c.qubits m F hal hbl hcl]
    have hs : ∀ d ≤ m, sf_bits x (sf_add_ext c.qubits F 2 d) = false := fun d hd => by
      rw [sf_bits_apply, sf_add_ext_of_lt _ _ _ _ (by omega)]
      exact hcz _ (sf_gq_mem _ _ (by omega))
    obtain ⟨hmain, hand⟩ := sf_add_main iA iB iC dAB dAC dBC (sf_bits x) m hs
    obtain ⟨h1, h2⟩ := sf_ket_and (qs := qs) _ (sf_add_Cl iA iB iC dAB dAC dBC m) x hand
    refine ⟨?_, h2⟩
    rw [h1]; congr 1
    apply sf_runB_eq_of_bits
    intro q
    obtain ⟨mA, mB, mC, mO⟩ := hmain
    have hcr := sf_add_cr_eq (sf_bits x) (sf_add_ext a.qubits F 0) (sf_add_ext b.qubits F 1)
      (RegEncoding.toNat a x) (RegEncoding.toNat b x) (m + 2)
      (fun i hi => by
        rw [sf_bits_apply, sf_add_ext_of_lt _ _ _ _ (by omega), sf_bit_gq_toNat a x i (by omega)])
      (fun i hi => by
        rw [sf_bits_apply, sf_add_ext_of_lt _ _ _ _ (by omega), sf_bit_gq_toNat b x i (by omega)])
    rw [sf_bit_writeNat _ _ _ _ hR]
    split_ifs with hqb
    · have hi : b.qubits.idxOf q < m + 2 := hbl ▸ List.idxOf_lt_length_of_mem hqb
      have hq : q = sf_add_ext b.qubits F 1 (b.qubits.idxOf q) := by
        rw [sf_add_ext_of_lt _ _ _ _ (by omega), sf_gq_idxOf _ _ hqb]
      conv_lhs => rw [hq]
      rw [mB, ite_eq_left (by omega), key _ (by omega), hcr _ (by omega)]
      simp only [sf_bits_apply, sf_add_ext_of_lt _ _ _ _ (show b.qubits.idxOf q < a.qubits.length by omega),
        sf_add_ext_of_lt _ _ _ _ (show b.qubits.idxOf q < b.qubits.length by omega)]
    · by_cases hqa : ∃ i, q = sf_add_ext a.qubits F 0 i
      · obtain ⟨i, rfl⟩ := hqa; exact mA i
      by_cases hqB : ∃ i, q = sf_add_ext b.qubits F 1 i
      · obtain ⟨i, rfl⟩ := hqB
        have : ¬ i ≤ m + 1 := fun h => hqb (by
          rw [sf_add_ext_of_lt _ _ _ _ (by omega)]; exact sf_gq_mem _ _ (by omega))
        rw [mB i, ite_eq_right this]; rfl
      by_cases hqC : ∃ i, q = sf_add_ext c.qubits F 2 i
      · obtain ⟨i, rfl⟩ := hqC; exact mC i
      push Not at hqa hqB hqC
      exact mO q hqa hqB hqC


theorem sf_lt_nat (X N m : ℕ) : (X % 2 ^ (m + 1) < N % 2 ^ (m + 1)) ↔
    ((N.testBit m && !X.testBit m) || ((X.testBit m == N.testBit m) && decide (X % 2 ^ m < N % 2 ^ m))) = true := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hx : X % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hn : N % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  generalize 2 ^ m = P at *
  rcases Nat.mod_two_eq_zero_or_one (X / P) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (N / P) with h2 | h2 <;> simp [h1, h2] <;> omega

section LtCore
variable (tgt eq : ℕ) (q a : ℕ → ℕ) (nb : ℕ → Bool)

def sf_lt_P (L : List ℕ) : NProg :=
  L.flatMap (fun i => ltFwd tgt eq (q i) (a i) (nb i)) ++
    (L.flatMap (fun i => ltAdj eq (q i) (a i) (nb i))).reverse

theorem sf_lt_P_cons (i : ℕ) (L : List ℕ) :
    sf_lt_P tgt eq q a nb (i :: L) =
      ltFwd tgt eq (q i) (a i) (nb i) ++ sf_lt_P tgt eq q a nb L ++ (ltAdj eq (q i) (a i) (nb i)).reverse := by
  simp [sf_lt_P, List.reverse_append, List.append_assoc]

def sf_lt_L (s : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | i :: L => (nb i && !s (q i)) || ((s (q i) == nb i) && sf_lt_L s L)

theorem sf_lt_L_congr (L : List ℕ) (s s' : ℕ → Bool) (h : ∀ i ∈ L, s (q i) = s' (q i)) :
    sf_lt_L q nb s L = sf_lt_L q nb s' L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [sf_lt_L]
    rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem sf_lt_core (L : List ℕ) (hnd : L.Nodup)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → q i ≠ q j ∧ a i ≠ a j)
    (hqa : ∀ i ∈ L, ∀ j ∈ L, q i ≠ a j)
    (hqt : ∀ i ∈ L, q i ≠ tgt ∧ q i ≠ eq ∧ a i ≠ tgt ∧ a i ≠ eq) (hte : tgt ≠ eq)
    (s : ℕ → Bool) (ha : ∀ i ∈ L, s (a i) = false) :
    sf_runF (sf_lt_P tgt eq q a nb L) s =
        Function.update s tgt (s tgt ^^ (s eq && sf_lt_L q nb s L)) ∧
      sf_AndF (sf_lt_P tgt eq q a nb L) s := by
  induction L generalizing s with
  | nil => simp [sf_lt_P, sf_lt_L]
  | cons i L ih =>
    rw [List.nodup_cons] at hnd
    have hd' : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → q i ≠ q j ∧ a i ≠ a j := fun i' hi j hj =>
      hd i' (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    have hqa' : ∀ i ∈ L, ∀ j ∈ L, q i ≠ a j := fun i' hi j hj =>
      hqa i' (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    have hqt' : ∀ i ∈ L, q i ≠ tgt ∧ q i ≠ eq ∧ a i ≠ tgt ∧ a i ≠ eq := fun i' hi =>
      hqt i' (List.mem_cons_of_mem _ hi)
    obtain ⟨h1, h2, h3, h4⟩ := hqt i List.mem_cons_self
    have h5 := hqa i List.mem_cons_self i List.mem_cons_self
    have hj : ∀ j ∈ L, q j ≠ q i ∧ a j ≠ a i ∧ q j ≠ a i ∧ a j ≠ q i ∧ q j ≠ tgt ∧ q j ≠ eq ∧
        a j ≠ tgt ∧ a j ≠ eq := by
      intro j hjL
      have hne : j ≠ i := fun h => hnd.1 (h ▸ hjL)
      obtain ⟨e1, e2⟩ := hd j (List.mem_cons_of_mem _ hjL) i List.mem_cons_self hne
      exact ⟨e1, e2, hqa j (List.mem_cons_of_mem _ hjL) i List.mem_cons_self,
        (hqa i List.mem_cons_self j (List.mem_cons_of_mem _ hjL)).symm, hqt' j hjL⟩
    have ih' := ih hnd.2 hd' hqa' hqt'
    rw [sf_lt_P_cons, sf_runF_append, sf_runF_append, sf_AndF_append, sf_AndF_append]
    set s1 := sf_runF (ltFwd tgt eq (q i) (a i) (nb i)) s with hs1
    have hs1a : ∀ j ∈ L, s1 (a j) = false := by
      intro j hjL
      obtain ⟨-, e2, -, e4, -, -, e7, e8⟩ := hj j hjL
      rw [hs1]; cases nb i <;> simp [ltFwd, Function.update_apply, e2, e4, e7, e8, ha j (List.mem_cons_of_mem _ hjL)]
    have hL : sf_lt_L q nb s1 L = sf_lt_L q nb s L := by
      apply sf_lt_L_congr
      intro j hjL
      obtain ⟨e1, -, e3, -, e5, e6, -, -⟩ := hj j hjL
      rw [hs1]; cases nb i <;> simp [ltFwd, Function.update_apply, e1, e3, e5, e6]
    obtain ⟨ihr, iha⟩ := ih' s1 hs1a
    rw [ihr, hL]
    have hai := ha i List.mem_cons_self
    refine ⟨?_, ⟨?_, iha⟩, ?_⟩
    · clear ih ih' iha ihr hs1a hL hd hqa hqt hd' hqa' hqt' hj ha
      funext r
      rw [hs1]
      cases hb : nb i <;> simp [ltFwd, ltAdj, hb, sf_lt_L, Function.update_apply, h1, h2, h3, h4, h5, hte,
        h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, hte.symm, hai] <;>
        by_cases e1 : r = tgt <;> by_cases e2 : r = eq <;> by_cases e3 : r = a i <;> by_cases e4 : r = q i <;>
        subst_vars <;> simp_all <;> cases s eq <;> cases s (q i) <;> simp
    · cases nb i <;> simp [ltFwd]
    · rw [sf_runF_append, ihr, hL, hs1]
      cases nb i <;> simp [ltFwd, ltAdj, h1, h2, h3, h4, h5, hte,
        h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, hte.symm, hai]

end LtCore

theorem sf_lt_L_eval (q : ℕ → ℕ) (w X N : ℕ) (s : ℕ → Bool) (hs : ∀ i < w, s (q i) = X.testBit (w - 1 - i))
    (m : ℕ) (hm : m ≤ w) :
    sf_lt_L q (fun i => N.testBit (w - 1 - i)) s (List.range' (w - m) m) = decide (X % 2 ^ m < N % 2 ^ m) := by
  induction m with
  | zero => simp [sf_lt_L, Nat.mod_one]
  | succ m ih =>
    have e1 : w - (m + 1) + 1 = w - m := by omega
    have e2 : w - 1 - (w - (m + 1)) = m := by omega
    rw [List.range'_succ, sf_lt_L, e1, ih (by omega), hs _ (by omega), e2]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, sf_lt_nat]

theorem sf_lt_gq_reverse (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    gq l.reverse i = gq l (l.length - 1 - i) := by
  rw [sf_gq_eq _ _ (by simpa using hi), sf_gq_eq _ _ (by omega), List.getElem_reverse]

theorem sf_LtConstKet (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    LtConstKet qs := by
  intro xr an N tgt eq hw hnd x han heq
  have hnd' := hnd
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨hxn, hann, hxa⟩, ⟨hte, -⟩, hout⟩ := hnd'
  have hxt : ∀ a ∈ xr.qubits, a ≠ tgt := fun a ha => hout a (Or.inl ha) tgt (Or.inl rfl)
  have hxe : ∀ a ∈ xr.qubits, a ≠ eq := fun a ha => hout a (Or.inl ha) eq (Or.inr rfl)
  have hat : ∀ a ∈ an.qubits, a ≠ tgt := fun a ha => hout a (Or.inr ha) tgt (Or.inl rfl)
  have hae : ∀ a ∈ an.qubits, a ≠ eq := fun a ha => hout a (Or.inr ha) eq (Or.inr rfl)
  have hwa : an.qubits.length = xr.qubits.length := hw
  have hqm : ∀ i < xr.qubits.length, gq xr.qubits.reverse i ∈ xr.qubits := fun i hi =>
    List.mem_reverse.mp (sf_gq_mem _ _ (by simpa using hi))
  have ham : ∀ i < xr.qubits.length, gq an.qubits i ∈ an.qubits := fun i hi =>
    sf_gq_mem _ _ (by omega)
  by_cases hN : 2 ^ xr.qubits.length ≤ N
  · have hprog : ltConstN xr.qubits N tgt eq an.qubits = [NOp.x tgt] := by simp [ltConstN, hN]
    have hX : RegEncoding.toNat xr x < N := lt_of_lt_of_le (sf_toNat_lt xr x) hN
    rw [hprog]
    have hP : ∀ o ∈ [NOp.x tgt], sf_Cl o := by simp [sf_Cl]
    rw [sf_coh_ket _ hP]
    refine ⟨congrArg _ (sf_runB_eq_of_bits _ _ _ fun r => ?_), sf_andOK_ket _ hP _ (by simp)⟩
    rw [sf_bit_wq]; by_cases hr : r = tgt
    · subst hr; simp [hX]
    · simp [hr, Function.update_of_ne]
  · push Not at hN
    have hprog : ltConstN xr.qubits N tgt eq an.qubits = [NOp.x eq] ++
        sf_lt_P tgt eq (gq xr.qubits.reverse) (gq an.qubits) (fun i => N.testBit (xr.qubits.length - 1 - i))
          (List.range xr.qubits.length) ++ [NOp.x eq] := by
      simp only [ltConstN, ite_eq_right (not_le.mpr hN)]; rfl
    rw [hprog]
    have hP : ∀ o ∈ [NOp.x eq] ++
        sf_lt_P tgt eq (gq xr.qubits.reverse) (gq an.qubits) (fun i => N.testBit (xr.qubits.length - 1 - i))
          (List.range xr.qubits.length) ++ [NOp.x eq], sf_Cl o := by
      simp only [sf_lt_P, List.mem_append, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_singleton]
      rintro o ((rfl | (⟨i, hi, ho⟩ | ⟨i, hi, ho⟩)) | rfl)
      · trivial
      · have e1 := hqm i hi; have e2 := ham i hi
        have e3 := hxa _ e1 _ e2
        generalize gq xr.qubits.reverse i = qi at e1 e3 ho
        generalize gq an.qubits i = ai at e2 e3 ho
        cases hb : N.testBit (xr.qubits.length - 1 - i) <;> simp only [hb, ltFwd] at ho <;>
          simp at ho <;> rcases ho with rfl | rfl | rfl | rfl <;>
          simp [sf_Cl, e3, hxe _ e1, hae _ e2, hat _ e2, Ne.symm (hae _ e2)]
      · have e1 := hqm i hi; have e2 := ham i hi
        have e3 := hxa _ e1 _ e2
        generalize gq xr.qubits.reverse i = qi at e1 e3 ho
        generalize gq an.qubits i = ai at e2 e3 ho
        cases hb : N.testBit (xr.qubits.length - 1 - i) <;> simp only [hb, ltAdj] at ho <;>
          simp at ho <;> rcases ho with rfl | rfl | rfl <;>
          simp [sf_Cl, e3, hxe _ e1, hae _ e2, Ne.symm (hae _ e2)]
      · trivial
    rw [sf_coh_ket _ hP]
    set w := xr.qubits.length with hwdef
    set nbf : ℕ → Bool := fun i => N.testBit (w - 1 - i) with hnbf
    set s0 := sf_stepF (NOp.x eq) (sf_bits x) with hs0
    have hs0e : s0 eq = true := by simp [hs0, heq]
    have hs0o : ∀ r, r ≠ eq → s0 r = RegEncoding.bit r x := fun r hr => by
      simp [hs0, Function.update_of_ne hr]
    have hd : ∀ i ∈ List.range w, ∀ j ∈ List.range w, i ≠ j →
        gq xr.qubits.reverse i ≠ gq xr.qubits.reverse j ∧ gq an.qubits i ≠ gq an.qubits j := by
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      refine ⟨fun h => hij ((sf_gq_inj _ (List.nodup_reverse.mpr hxn) i j (by simpa using hi)
        (by simpa using hj)).mp h), fun h => hij ((sf_gq_inj _ hann i j (by omega) (by omega)).mp h)⟩
    have hqa : ∀ i ∈ List.range w, ∀ j ∈ List.range w, gq xr.qubits.reverse i ≠ gq an.qubits j :=
      fun i hi j hj => hxa _ (hqm i (List.mem_range.mp hi)) _ (ham j (List.mem_range.mp hj))
    have hqt : ∀ i ∈ List.range w, gq xr.qubits.reverse i ≠ tgt ∧ gq xr.qubits.reverse i ≠ eq ∧
        gq an.qubits i ≠ tgt ∧ gq an.qubits i ≠ eq := fun i hi =>
      ⟨hxt _ (hqm i (List.mem_range.mp hi)), hxe _ (hqm i (List.mem_range.mp hi)),
        hat _ (ham i (List.mem_range.mp hi)), hae _ (ham i (List.mem_range.mp hi))⟩
    have ha0 : ∀ i ∈ List.range w, s0 (gq an.qubits i) = false := fun i hi => by
      rw [hs0o _ (hqt i hi).2.2.2]
      exact (sf_toNat_eq_zero_iff an x).mp han _ (ham i (List.mem_range.mp hi))
    obtain ⟨core1, core2⟩ := sf_lt_core tgt eq (gq xr.qubits.reverse) (gq an.qubits) nbf (List.range w)
      List.nodup_range hd hqa hqt hte s0 ha0
    have hL : sf_lt_L (gq xr.qubits.reverse) nbf s0 (List.range w) =
        decide (RegEncoding.toNat xr x < N) := by
      have hs : ∀ i < w, s0 (gq xr.qubits.reverse i) = (RegEncoding.toNat xr x).testBit (w - 1 - i) := by
        intro i hi
        rw [hs0o _ (hqt i (List.mem_range.mpr hi)).2.1, sf_lt_gq_reverse _ _ hi]
        exact sf_bit_gq_toNat xr x _ (by show _ < xr.qubits.length; omega)
      have := sf_lt_L_eval (gq xr.qubits.reverse) w (RegEncoding.toNat xr x) N s0 hs w le_rfl
      rw [Nat.sub_self, ← List.range_eq_range', Nat.mod_eq_of_lt (show RegEncoding.toNat xr x < 2 ^ w from sf_toNat_lt xr x),
        Nat.mod_eq_of_lt hN] at this
      exact this
    have hrun0 : sf_runF [NOp.x eq] (sf_bits x) = s0 := rfl
    refine ⟨congrArg _ (sf_runB_eq_of_bits _ _ _ fun r => ?_), sf_andOK_ket _ hP _ ?_⟩
    · rw [sf_bit_wq, sf_runF_append, sf_runF_append, hrun0, core1, hL, hs0e]
      by_cases hr : r = tgt
      · subst hr; simp [Function.update_apply, hte, hs0o _ hte]
      · by_cases hr' : r = eq
        · subst hr'; simp [hr, hs0e, heq]
        · simp [Function.update_apply, hr, hr', hs0o _ hr']
    · rw [sf_AndF_append, sf_AndF_append, hrun0]
      exact ⟨⟨by simp, core2⟩, by simp⟩




theorem sf_u3_runF_mapcx (c : ℕ) (f : ℕ → ℕ) (L : List ℕ) (hn : (L.map f).Nodup) (hc : c ∉ L.map f)
    (s : ℕ → Bool) (q : ℕ) :
    sf_runF (L.map fun t => NOp.cx c (f t)) s q = (s q ^^ (s c && decide (q ∈ L.map f))) := by
  induction L generalizing s with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn hc
    rw [List.map_cons, sf_runF_cons, ih hn.2 hc.2]
    have hct : c ≠ f t := hc.1
    by_cases hq : q = f t
    · subst hq
      have : f t ∉ L.map f := hn.1
      simp [hct, this]
    · simp [hct, hq]

theorem sf_u3_mem_loadK (R : List ℕ) (k q : ℕ) (hR : R.Nodup) :
    q ∈ ((List.range R.length).filter fun t => k.testBit t).map (gq R) ↔
      q ∈ R ∧ k.testBit (R.idxOf q) = true := by
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨t, ⟨ht, hk⟩, rfl⟩
    refine ⟨sf_gq_mem R t ht, ?_⟩
    rw [sf_gq_eq R t ht, hR.idxOf_getElem]; exact hk
  · rintro ⟨hq, hk⟩
    exact ⟨R.idxOf q, ⟨List.idxOf_lt_length_of_mem hq, hk⟩, sf_gq_idxOf R q hq⟩

theorem sf_u3_nodup_loadK (R : List ℕ) (k : ℕ) (hR : R.Nodup) :
    (((List.range R.length).filter fun t => k.testBit t).map (gq R)).Nodup := by
  apply List.Nodup.map_on _ ((List.nodup_range).filter _)
  intro a ha b hb h
  simp only [List.mem_filter, List.mem_range] at ha hb
  exact (sf_gq_inj R hR a b ha.1 hb.1).1 h

theorem sf_u3_runF_loadK (c : ℕ) (R : List ℕ) (k : ℕ) (hR : R.Nodup) (hc : c ∉ R) (s : ℕ → Bool) (q : ℕ) :
    sf_runF (loadK c R k) s q = (s q ^^ (s c && (decide (q ∈ R) && k.testBit (R.idxOf q)))) := by
  unfold loadK
  have h := sf_u3_runF_mapcx c (gq R) _ (sf_u3_nodup_loadK R k hR)
    (by rw [sf_u3_mem_loadK R k c hR]; exact fun h => hc h.1) s q
  rw [h]
  congr 2
  have hm := sf_u3_mem_loadK R k q hR
  by_cases hq : q ∈ R <;> by_cases hk : k.testBit (R.idxOf q) <;> simp_all

theorem sf_u3_loadK_cl (c : ℕ) (R : List ℕ) (k : ℕ) (hc : c ∉ R) : ∀ o ∈ loadK c R k, sf_Cl o := by
  intro o ho
  simp only [loadK, List.mem_map, List.mem_filter, List.mem_range] at ho
  obtain ⟨t, ⟨ht, _⟩, rfl⟩ := ho
  show c ≠ gq R t
  intro h; exact hc (h ▸ sf_gq_mem R t ht)

theorem sf_u3_loadK_and (c : ℕ) (R : List ℕ) (k : ℕ) (s : ℕ → Bool) : sf_AndF (loadK c R k) s := by
  apply sf_AndF_of_noAdj
  intro o ho
  simp only [loadK, List.mem_map, List.mem_filter, List.mem_range] at ho
  obtain ⟨t, _, rfl⟩ := ho
  intros; simp

theorem sf_u3_arith (n N a : ℕ) (ha : a < 2 ^ (n + 1)) (hN : N < 2 ^ (n + 1)) :
    ((if N ≤ a then (2 ^ (n + 1) - N % 2 ^ (n + 1)) % 2 ^ (n + 1) else 0) + a) % 2 ^ (n + 1) =
      if N ≤ a then a - N else a := by
  rw [Nat.mod_eq_of_lt hN]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp [Nat.mod_eq_of_lt ha]
    · rw [Nat.mod_eq_of_lt (by omega : 2 ^ (n + 1) - N < 2 ^ (n + 1))]
      rw [show 2 ^ (n + 1) - N + a = (a - N) + 2 ^ (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · simp [Nat.mod_eq_of_lt ha]

theorem sf_U3_of (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (hA : AddKet qs) (hL : LtConstKet qs) : NativeU3Ket qs := by
  intro n N dc H flag hn hdc hH hN hnd x hflag hH0
  obtain ⟨Hq, hHnd⟩ := H
  obtain _ | ⟨h0, T⟩ := Hq
  · simp [Reg.width] at hH
  have hT : T.length = 2 * n := by simp [Reg.width] at hH; omega
  have hHz : ∀ q ∈ h0 :: T, RegEncoding.bit q x = false :=
    (sf_toNat_eq_zero_iff _ x).1 hH0
  set D := dc.qubits with hDdef
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, 
    List.not_mem_nil, or_false, List.nodup_nil, and_true, ne_eq] at hnd
  obtain ⟨⟨hD, ⟨h0T, hTn⟩, hDH⟩, -, hfl⟩ := hnd
  have hh0D : h0 ∉ D := fun h => hDH h0 h h0 (Or.inl rfl) rfl
  have hTD : ∀ q ∈ T, q ∉ D := fun q hq h => hDH q h q (Or.inr hq) rfl
  have hfD : flag ∉ D := fun h => hfl flag (Or.inl h) flag rfl rfl
  have hfh0 : flag ≠ h0 := fun h => hfl flag (Or.inr (Or.inl h)) flag rfl rfl
  have hfT : flag ∉ T := fun h => hfl flag (Or.inr (Or.inr h)) flag rfl rfl
  -- registers
  set anL := T.take (n + 1) with hanL
  have hanT : ∀ q ∈ anL, q ∈ T := fun q hq => List.mem_of_mem_take hq
  let anR : Reg := ⟨anL, hTn.sublist (List.take_sublist _ _)⟩
  set kreg := (h0 :: T).take (n + 1) with hkreg
  set car := ((h0 :: T).drop (n + 1)).take n with hcar
  have hkc : (kreg ++ car).Nodup := by
    have : kreg ++ car <+ h0 :: T := by
      have := List.take_append_drop (n + 1) (h0 :: T)
      conv_rhs => rw [← this]
      exact List.Sublist.append_left (List.take_sublist _ _) _
    exact this.nodup (List.nodup_cons.2 ⟨h0T, hTn⟩)
  have hkH : ∀ q ∈ kreg, q ∈ h0 :: T := fun q hq => List.mem_of_mem_take hq
  have hcH : ∀ q ∈ car, q ∈ h0 :: T := fun q hq =>
    List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hkn : kreg.Nodup := (List.nodup_append.1 hkc).1
  have hcn : car.Nodup := (List.nodup_append.1 hkc).2.1
  have hkcd : ∀ a ∈ kreg, ∀ b ∈ car, a ≠ b := (List.nodup_append.1 hkc).2.2
  let kR : Reg := ⟨kreg, hkn⟩
  let cR : Reg := ⟨car, hcn⟩
  have hkw : kR.width = n + 1 := by
    show kreg.length = n + 1; simp [hkreg, hT]; omega
  have hcw : cR.width = n := by
    show car.length = n; simp [hcar, hT]; omega
  have hHD : ∀ q ∈ h0 :: T, q ∉ D := by
    intro q hq; rcases List.mem_cons.1 hq with rfl | hq
    · exact hh0D
    · exact hTD q hq
  have hHf : ∀ q ∈ h0 :: T, q ≠ flag := by
    intro q hq; rcases List.mem_cons.1 hq with rfl | hq
    · exact fun h => hfh0 h.symm
    · exact fun h => hfT (h ▸ hq)
  set k := (2 ^ (n + 1) - N % 2 ^ (n + 1)) % 2 ^ (n + 1) with hk
  set a := RegEncoding.toNat dc x with ha
  have haw : a < 2 ^ (n + 1) := hdc ▸ sf_toNat_lt dc x
  have hP : u3N n N D flag (h0 :: T) =
      (((ltConstN D N flag h0 anL ++ [NOp.x flag]) ++ loadK flag kreg k) ++ addN kreg D car) ++
        loadK flag kreg k := rfl
  -- stage 1
  have hlt := hL dc anR N flag h0 (by show anL.length = dc.qubits.length; simp [hanL, hT, ← sf_width, hdc]; omega)
    (by
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, ne_eq]
      refine ⟨⟨hD, anR.nodup, fun q hq r hr h => hTD r (hanT r hr) (h ▸ hq)⟩, ⟨hfh0, not_false⟩, ?_⟩
      rintro q (hq | hq) r (rfl | rfl) rfl
      · exact hfD hq
      · exact hh0D hq
      · exact hfT (hanT _ hq)
      · exact h0T (hanT _ hq))
    x ((sf_toNat_eq_zero_iff _ x).2 fun q hq => hHz q (List.mem_cons_of_mem _ (hanT q hq)))
    (hHz h0 (List.mem_cons_self))
  set x1 := RegEncoding.writeNat (qubitReg flag)
    (if (RegEncoding.bit flag x != decide (RegEncoding.toNat dc x < N)) then 1 else 0) x with hx1
  have hlt1 : LowerGateClass.evalL (NProg.coh (ltConstN D N flag h0 anL)) (qs.ket x) = qs.ket x1 := hlt.1
  have hlt2 : AndOK (ltConstN D N flag h0 anL) (qs.ket x) := hlt.2
  have hb1 : ∀ q, RegEncoding.bit q x1 = if q = flag then decide (a < N) else RegEncoding.bit q x := by
    intro q; rw [hx1, sf_bit_wq, hflag]; simp [ha]
  set x2 := sf_runB [NOp.x flag] x1 with hx2
  have hb2 : ∀ q, RegEncoding.bit q x2 = if q = flag then decide (N ≤ a) else RegEncoding.bit q x := by
    intro q; rw [hx2, sf_bit_runB]
    by_cases hq : q = flag
    · subst hq; simp [hb1]; by_cases h : N ≤ a <;> simp [h]; omega
    · simp [hq, hb1]
  have hclK : ∀ o ∈ loadK flag kreg k, sf_Cl o :=
    sf_u3_loadK_cl flag kreg k (fun h => hHf flag (hkH flag h) rfl)
  have hfk : flag ∉ kreg := fun h => hHf flag (hkH flag h) rfl
  set x3 := sf_runB (loadK flag kreg k) x2 with hx3
  have hb3 : ∀ q, RegEncoding.bit q x3 =
      if q ∈ kreg then (decide (N ≤ a) && k.testBit (kreg.idxOf q)) else RegEncoding.bit q x2 := by
    intro q; rw [hx3, sf_bit_runB, sf_u3_runF_loadK flag kreg k hkn hfk]
    simp only [sf_bits_apply]
    by_cases hq : q ∈ kreg
    · rw [hb2 q, ite_eq_right (hHf q (hkH q hq)), hHz q (hkH q hq), hb2 flag, ite_eq_left rfl]; simp [hq]
    · simp [hq]
  -- stage 4
  have hc3 : RegEncoding.toNat cR x3 = 0 := by
    rw [sf_toNat_eq_zero_iff]; intro q hq
    have hq' : q ∈ car := hq
    rw [hb3, ite_eq_right (fun h => hkcd q h q hq' rfl), hb2, ite_eq_right (hHf q (hcH q hq'))]
    exact hHz q (hcH q hq')
  have hk3 : RegEncoding.toNat kR x3 = if N ≤ a then k else 0 := by
    have hkl : k < 2 ^ (n + 1) := Nat.mod_lt _ (by positivity)
    apply sf_toNat_eq_of_bits
    · rw [hkw]; split_ifs <;> simp [hkl]
    · intro i hi
      have hi' : i < kreg.length := hi
      have hm : gq kreg i ∈ kreg := sf_gq_mem _ _ hi'
      change RegEncoding.bit (gq kreg i) x3 = _
      rw [hb3, ite_eq_left hm, sf_gq_eq _ _ hi', hkn.idxOf_getElem]
      by_cases h : N ≤ a <;> simp [h]
  have hd3 : RegEncoding.toNat dc x3 = a := by
    apply sf_toNat_congr; intro q hq
    have hqk : q ∉ kreg := fun h => hHD q (hkH q h) hq
    have hqf : q ≠ flag := fun h => hfD (h ▸ hq)
    rw [hb3, ite_eq_right hqk, hb2, ite_eq_right hqf]
  have had := hA kR dc cR (by rw [hkw, hdc]) (by rw [hdc]; exact Nat.le_add_left _ _)
    (by rw [hcw, hdc])
    (by
      show (kreg ++ D ++ car).Nodup
      simp only [List.nodup_append, List.mem_append, ne_eq]
      refine ⟨⟨hkn, hD, fun q hq r hr h => hHD q (hkH q hq) (h ▸ hr)⟩, hcn, ?_⟩
      rintro q (hq | hq) r hr rfl
      · exact hkcd q hq q hr rfl
      · exact hHD q (hcH q hr) hq)
    x3 hc3
  set v := (if N ≤ a then a - N else a) with hv
  have hvv : (RegEncoding.toNat kR x3 + RegEncoding.toNat dc x3) % 2 ^ dc.width = v := by
    rw [hk3, hd3, hdc, hv]; exact sf_u3_arith n N a haw hN
  rw [hvv] at had
  set x4 := RegEncoding.writeNat dc v x3 with hx4
  have hvl : v < 2 ^ dc.width := by rw [hdc, hv]; split_ifs <;> omega
  have hb4 : ∀ q, RegEncoding.bit q x4 =
      if q ∈ D then v.testBit (D.idxOf q) else RegEncoding.bit q x3 := fun q =>
    sf_bit_writeNat dc v x3 q hvl
  set x5 := sf_runB (loadK flag kreg k) x4 with hx5
  have hfin : x5 = RegEncoding.writeNat (qubitReg flag) (if N ≤ a then 1 else 0)
      (RegEncoding.writeNat dc v x) := by
    apply RegEncoding.basis_ext; intro q
    rw [hx5, sf_bit_runB, sf_u3_runF_loadK flag kreg k hkn hfk]
    simp only [sf_bits_apply]
    have hw : (if N ≤ a then 1 else 0) = if decide (N ≤ a) then 1 else 0 := by simp
    rw [hw, sf_bit_wq, sf_bit_writeNat dc v x q hvl, hb4 flag, ite_eq_right hfD, hb3, ite_eq_right hfk, hb2, ite_eq_left rfl]
    simp only [← hDdef]
    by_cases hqf : q = flag
    · subst hqf; rw [hb4, ite_eq_right hfD, hb3, ite_eq_right hfk, hb2]; simp [hfk]
    by_cases hqD : q ∈ D
    · have hqk : q ∉ kreg := fun h => hHD q (hkH q h) hqD
      simp [hqf, hqD, hqk, hb4]
    by_cases hqk : q ∈ kreg
    · rw [hb4, ite_eq_right hqD, hb3, ite_eq_left hqk, hHz q (hkH q hqk)]; simp [hqf, hqD, hqk]
    · rw [hb4, ite_eq_right hqD, hb3, ite_eq_right hqk, hb2]; simp [hqf, hqD, hqk]
  have hev : ∀ φ : qs.State, LowerGateClass.evalL (NProg.coh (u3N n N D flag (h0 :: T))) φ =
      LowerGateClass.evalL (NProg.coh (loadK flag kreg k)) (LowerGateClass.evalL
        (NProg.coh (addN kreg D car)) (LowerGateClass.evalL (NProg.coh (loadK flag kreg k))
          (LowerGateClass.evalL (NProg.coh [NOp.x flag])
            (LowerGateClass.evalL (NProg.coh (ltConstN D N flag h0 anL)) φ)))) := by
    intro φ; rw [hP]; simp only [sf_coh_append]
  have hxcl : ∀ o ∈ [NOp.x flag], sf_Cl o := by simp [sf_Cl]
  have had1 : LowerGateClass.evalL (NProg.coh (addN kreg D car)) (qs.ket x3) = qs.ket x4 := had.1
  have had2 : AndOK (addN kreg D car) (qs.ket x3) := had.2
  constructor
  · rw [hev, hlt1, sf_coh_ket _ hxcl, sf_coh_ket _ hclK, had1, sf_coh_ket _ hclK, ← hx5, hfin]
  · rw [hP]; simp only [sf_andOK_append, sf_coh_append]
    rw [hlt1, sf_coh_ket _ hxcl, sf_coh_ket _ hclK, had1]
    refine ⟨⟨⟨⟨hlt2, ?_⟩, ?_⟩, had2⟩, ?_⟩
    · exact sf_andOK_ket _ hxcl _ (sf_AndF_of_noAdj _ _ (by simp))
    · exact sf_andOK_ket _ hclK _ (sf_u3_loadK_and _ _ _ _)
    · exact sf_andOK_ket _ hclK _ (sf_u3_loadK_and _ _ _ _)

theorem sf_NativeU3Ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    NativeU3Ket qs := sf_U3_of qs (sf_AddKet qs) (sf_LtConstKet qs)

end Shor.VE2.Native
