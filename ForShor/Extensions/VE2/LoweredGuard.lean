/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). IF's measured U4 reset (U4 `DERIVATION.md`): the XOR
body runs only on flag outcome 1; its internal AND-adjoint measurements are performed on clean qubits otherwise.
-/
import ForShor.Extensions.VE2.LoweredSim

/-!
# Guarded pure programs (the measured U4's conditional body)

`guardedAnd`: for a pure program `q` guarded by a selector `f` that reads a fixed slot `o` of the record (before
`q`'s own slots), from a branching state on records of length `k > o`:
* where `f` holds, every branch at `x ++ z` is `(1/√2)^{|z|}` times `q`'s coherent run (as `PureAndClaim`);
* where `f` fails, the branch at `x ++ z` is the input branch if `z` is all `false`, and zero otherwise, provided
  every AND-adjoint target of `q` is clean there.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- The AND-adjoint targets of a program. -/
def adjTargets : NProg → List ℕ
  | [] => []
  | .andAdj _ _ t _ _ :: p => t :: adjTargets p
  | _ :: p => adjTargets p

section

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem measProj_clean_zero [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {t : ℕ} {φ : qs.State} (h : CleanClosure (fun b => RegEncoding.bit t b = false) φ) :
    MeasureClass.measProj (qubitReg t) 0 φ = φ ∧ MeasureClass.measProj (qubitReg t) 1 φ = 0 := by
  induction h with
  | zero => exact ⟨map_zero _, map_zero _⟩
  | ket b hb =>
    have h0 : RegEncoding.toNat (qubitReg t) b = 0 := by
      have hlt := RegEncoding.toNat_lt_ASize (qubitReg t) b
      have hbit := RegEncoding.bit_eq_testBit_toNat (qubitReg t) b ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
      change RegEncoding.bit t b = _ at hbit
      change _ < 2 ^ 1 at hlt
      rw [hb] at hbit
      interval_cases h : RegEncoding.toNat (qubitReg t) b
      · rfl
      · simp at hbit
    rw [MeasureClass.measProj_ket, MeasureClass.measProj_ket, h0]
    exact ⟨ite_eq_left rfl, ite_eq_right (by norm_num)⟩
  | add _ _ ih₁ ih₂ => exact ⟨by rw [map_add, ih₁.1, ih₂.1], by rw [map_add, ih₁.2, ih₂.2, add_zero]⟩
  | smul a _ ih => exact ⟨by rw [map_smul, ih.1], by rw [map_smul, ih.2, smul_zero]⟩

/-- The selector reads slot `o` only. -/
def ReadsSlot (f : Record → Bool) (o : ℕ) : Prop := ∀ x w : Record, o < x.length → f (x ++ w) = f x

theorem eval_guard_unitary [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (f : Record → Bool) (g : LowGate) (Ψ : MState qs) (x : Record) :
    (guard f (.unitary g)).eval Ψ x = LowerGateClass.evalL (if f x then g else LowGate.id) (Ψ x) := rfl

theorem append_eq_replicate_iff {z₁ z₂ : Record} {a b : ℕ} (h₁ : z₁.length = a) (h₂ : z₂.length = b) :
    z₁ ++ z₂ = List.replicate (a + b) false ↔ z₁ = List.replicate a false ∧ z₂ = List.replicate b false := by
  rw [List.replicate_add]
  constructor
  · intro h; exact List.append_inj h (by simp [h₁])
  · rintro ⟨rfl, rfl⟩; rfl

theorem adjTargets_cons {t : ℕ} (op : NOp) (q : NProg) :
    t ∈ adjTargets (op :: q) ↔ t ∈ adjTargets [op] ∨ t ∈ adjTargets q := by
  cases op <;> simp [adjTargets]

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- One guarded pure primitive. -/
theorem guard_step (f : Record → Bool) (o : ℕ) (hf : ReadsSlot f o) (op : NOp) (hop : op.Pure) (k : ℕ)
    (Ψ : MState qs) (hok : o < k) (hsupp : ∀ x : Record, x.length ≠ k → Ψ x = 0)
    (hT : ∀ x, x.length = k → f x = true → AndOK [op] (Ψ x))
    (hF : ∀ x, x.length = k → f x = false → ∀ t ∈ adjTargets [op],
      CleanClosure (fun b => RegEncoding.bit t b = false) (Ψ x)) :
    (∀ x z : Record, x.length = k → z.length = op.numMeas →
      (NOp.When f op).toX.eval Ψ (x ++ z) =
        if f x then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ op.numMeas • LowerGateClass.evalL op.coh (Ψ x)
        else if z = List.replicate op.numMeas false then Ψ x else 0) ∧
    (∀ x : Record, x.length ≠ k + op.numMeas → (NOp.When f op).toX.eval Ψ x = 0) := by
  have unit : ∀ g : LowGate, op.toX = .unitary g → op.coh = g → op.numMeas = 0 →
      (∀ x z : Record, x.length = k → z.length = op.numMeas →
        (NOp.When f op).toX.eval Ψ (x ++ z) =
          if f x then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ op.numMeas • LowerGateClass.evalL op.coh (Ψ x)
          else if z = List.replicate op.numMeas false then Ψ x else 0) ∧
      (∀ x : Record, x.length ≠ k + op.numMeas → (NOp.When f op).toX.eval Ψ x = 0) := by
    intro g hx hc hn
    have e : (NOp.When f op).toX = guard f (.unitary g) := by rw [NOp.toX, hx]
    rw [e, hc, hn]
    refine ⟨fun x z _ hz => ?_, fun x hx' => ?_⟩
    · rw [List.length_eq_zero_iff.1 hz, List.append_nil, eval_guard_unitary, pow_zero, one_smul]
      cases f x
      · simp only [Bool.false_eq_true, ite_false, LowerGateClass.evalL_id]; exact (ite_eq_left rfl).symm
      · simp only [ite_true]
    · rw [eval_guard_unitary, hsupp x (by omega), MGate.lowGate_evalL_zero_state]
  cases op with
  | x q => exact unit _ rfl rfl rfl
  | cx c t => exact unit _ rfl rfl rfl
  | cz a b => exact unit _ rfl rfl rfl
  | h q => exact unit _ rfl rfl rfl
  | rot q j ng => exact unit _ rfl rfl rfl
  | and c₁ c₂ t v₁ v₂ => exact unit _ rfl rfl rfl
  | meas q => exact absurd hop id
  | ffz g a b => exact absurd hop id
  | ffrot g q j ng => exact absurd hop id
  | When g o' => exact absurd hop id
  | andAdj c₁ c₂ t v₁ v₂ =>
    have e : ∀ x : Record, (NOp.When f (NOp.andAdj c₁ c₂ t v₁ v₂)).toX.eval Ψ x =
        LowerGateClass.evalL (if f x then (if x.getLastD false then andFixL c₁ c₂ v₁ v₂ else LowGate.id)
          else LowGate.id)
          (if h : x = [] then 0 else measureResetBranchL t (x.getLast h)
            (LowerGateClass.evalL (if f x.dropLast then LowGate.H t else LowGate.id) (Ψ x.dropLast))) :=
      fun _ => rfl
    refine ⟨fun x z hx hz => ?_, fun x hx => ?_⟩
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hz
      have key : ∀ h : x ++ [b] ≠ [], (x ++ [b]).getLast h = b := fun h => by simp
      rw [e, dite_eq_right (by simp), key, show (x ++ [b]).dropLast = x by simp,
        show (x ++ [b]).getLastD false = b by simp, hf x [b] (by omega)]
      rw [show (NOp.andAdj c₁ c₂ t v₁ v₂).numMeas = 1 from rfl, pow_one]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ite_false, LowerGateClass.evalL_id]
        have hc := measProj_clean_zero (hF x hx hfx t (by simp [adjTargets]))
        cases b
        · simp [measureResetBranchL, hc.1]
        · simp [measureResetBranchL, hc.2]
      · simp only [ite_true]
        obtain ⟨h12, h1t, h2t, hcc⟩ := (hT x hx hfx).1
        exact andAdj_branch h12 h1t h2t v₁ v₂ b hcc
    · rw [e]
      by_cases h0 : x = []
      · rw [dite_eq_left h0]; exact MGate.lowGate_evalL_zero_state _
      · rw [dite_eq_right h0]
        have hl : x.dropLast.length ≠ k := by
          rw [List.length_dropLast]
          have : x.length ≠ 0 := fun h' => h0 (List.eq_nil_of_length_eq_zero h')
          change x.length ≠ k + 1 at hx
          omega
        rw [hsupp _ hl, MGate.lowGate_evalL_zero_state, measureResetBranchL_zero, MGate.lowGate_evalL_zero_state]

/-- **The guarded pure claim.** -/
theorem guardedAnd (f : Record → Bool) (o : ℕ) (hf : ReadsSlot f o) :
    ∀ (q : NProg), NProg.Pure q → ∀ (k : ℕ) (Ψ : MState qs), o < k → (∀ x : Record, x.length ≠ k → Ψ x = 0) →
      (∀ x, x.length = k → f x = true → AndOK q (Ψ x)) →
      (∀ x, x.length = k → f x = false → ∀ t ∈ adjTargets q,
        CleanClosure (fun b => RegEncoding.bit t b = false) (Ψ x)) →
      (∀ x z : Record, x.length = k → z.length = NProg.numMeas q →
        ((NProg.when f q).toX).eval Ψ (x ++ z) =
          if f x then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ NProg.numMeas q • LowerGateClass.evalL (NProg.coh q) (Ψ x)
          else if z = List.replicate (NProg.numMeas q) false then Ψ x else 0) ∧
      (∀ x : Record, x.length ≠ k + NProg.numMeas q → ((NProg.when f q).toX).eval Ψ x = 0) := by
  intro q
  induction q with
  | nil =>
    intro _ k Ψ _ hsupp _ _
    refine ⟨fun x z _ hz => ?_, fun x hx => ?_⟩
    · have : z = [] := List.length_eq_zero_iff.1 hz
      subst this
      show LowerGateClass.evalL LowGate.id (Ψ (x ++ [])) = _
      rw [LowerGateClass.evalL_id, List.append_nil]
      simp [NProg.coh, LowerGateClass.evalL_id, NProg.numMeas]
    · show LowerGateClass.evalL LowGate.id (Ψ x) = 0
      rw [LowerGateClass.evalL_id]; exact hsupp x (by simpa [NProg.numMeas] using hx)
  | cons op q ih =>
    intro hpure k Ψ hok hsupp hT hF
    have hop : op.Pure := hpure op (by simp)
    have hq : NProg.Pure q := fun o' h' => hpure o' (by simp [h'])
    obtain ⟨sA, sB⟩ := guard_step f o hf op hop k Ψ hok hsupp (fun x hx h => ⟨(hT x hx h).1, trivial⟩)
      (fun x hx h t ht => hF x hx h t ((adjTargets_cons op q).2 (Or.inl ht)))
    set ψ1 := (NOp.When f op).toX.eval Ψ with hψ1
    have hT1 : ∀ x', x'.length = k + op.numMeas → f x' = true → AndOK q (ψ1 x') := by
      intro x' hx' hfx
      have hs : x' = x'.take k ++ x'.drop k := (List.take_append_drop k x').symm
      have hl : (x'.take k).length = k := by simp; omega
      have hf' : f (x'.take k) = true := by rw [← hf _ (x'.drop k) (by omega), ← hs]; exact hfx
      rw [hs, sA _ _ hl (by simp; omega), ite_eq_left hf']
      exact andOK_smul q _ (hT _ hl hf').2
    have hF1 : ∀ x', x'.length = k + op.numMeas → f x' = false → ∀ t ∈ adjTargets q,
        CleanClosure (fun b => RegEncoding.bit t b = false) (ψ1 x') := by
      intro x' hx' hfx t ht
      have hs : x' = x'.take k ++ x'.drop k := (List.take_append_drop k x').symm
      have hl : (x'.take k).length = k := by simp; omega
      have hf' : f (x'.take k) = false := by rw [← hf _ (x'.drop k) (by omega), ← hs]; exact hfx
      rw [hs, sA _ _ hl (by simp; omega), ite_eq_right (by rw [hf']; simp)]
      split_ifs
      · exact hF _ hl hf' t ((adjTargets_cons op q).2 (Or.inr ht))
      · exact CleanClosure.zero
    obtain ⟨iA, iB⟩ := ih hq (k + op.numMeas) ψ1 (by omega) sB hT1 hF1
    have eval_cons : ∀ x, ((NProg.when f (op :: q)).toX).eval Ψ x = ((NProg.when f q).toX).eval ψ1 x :=
      fun _ => rfl
    have hnm : NProg.numMeas (op :: q) = op.numMeas + NProg.numMeas q := numMeas_cons op q
    refine ⟨fun x z hx hz => ?_, fun x hx => ?_⟩
    · rw [hnm] at hz ⊢
      have hsplit : z = z.take op.numMeas ++ z.drop op.numMeas := (List.take_append_drop _ z).symm
      have l1 : (z.take op.numMeas).length = op.numMeas := by simp; omega
      have l2 : (z.drop op.numMeas).length = NProg.numMeas q := by simp; omega
      rw [eval_cons, hsplit, ← List.append_assoc, iA (x ++ z.take op.numMeas) (z.drop op.numMeas) (by simp; omega) l2,
        hf x _ (by omega), sA x _ hx l1]
      cases hfx : f x
      · simp only [Bool.false_eq_true, ite_false]
        simp only [append_eq_replicate_iff l1 l2]
        by_cases h1 : z.take op.numMeas = List.replicate op.numMeas false <;>
          by_cases h2 : z.drop op.numMeas = List.replicate (NProg.numMeas q) false <;>
          simp only [h1, h2, ite_true, ite_false, and_true, and_false]
      · simp only [ite_true]
        rw [LowerGateClass.evalL_smul, smul_smul, ← pow_add, Nat.add_comm (NProg.numMeas q),
          show NProg.coh (op :: q) = (op.coh ;; NProg.coh q) from rfl, LowerGateClass.evalL_seq]
    · rw [eval_cons]
      exact iB x (by rw [hnm] at hx; omega)

end

end Shor.VE2.Native
