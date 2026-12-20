import ForShor.Extensions.VE2.Windowed.HeapSyntax

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.HeapState
open Borrowed Leaf NativeBody BasisTrace

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

omit [LowerGateClass qs] in
theorem zeroBit {t : ℕ} {s : qs.Basis} (h : Forward.ZeroAt t (qs.ket s)) :
    RegEncoding.bit t s = false := by
  by_contra hn
  have vanish : ∀ ψ : qs.State, Forward.ZeroAt t ψ → inner ℂ (qs.ket s) ψ = 0 := by
    intro ψ hp
    unfold Forward.ZeroAt at hp
    induction hp with
    | zero => simp
    | ket b hb => exact qs.ket_inner_eq_zero_of_ne (fun he => hn (he.symm ▸ hb))
    | add _ _ a b => simp [inner_add_right, a, b]
    | smul a _ ih => simp [inner_smul_right, ih]
  exact one_ne_zero ((qs.ket_inner_eq_of_eq (b₁ := s) rfl).symm.trans (vanish _ h))

theorem forwardTrace {p : NProg} {s : qs.Basis}
    (syn : ∀ o ∈ p, Emits o) (cl : ∀ o ∈ p, sf_Cl o)
    (ok : Forward.CohOK p (qs.ket s)) : Trace p s (sf_runB p s) 1 := by
  induction p generalizing s with
  | nil => exact .nil s
  | cons o p ih =>
    have hc := cl o (by simp)
    have hs := syn o (by simp)
    have ready : Ready s o := by
      cases o with
      | x _ => trivial
      | cx _ _ => exact hc
      | and a b t i j =>
        cases i with
        | false => exact False.elim hs
        | true =>
          cases j with
          | false => exact False.elim hs
          | true =>
            have head : a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ Forward.ZeroAt t (qs.ket s) := ok.1
            exact ⟨hc, zeroBit head.2.2.2⟩
      | _ => exact False.elim hs
    have rest := ok.2
    rw [sf_coh_ket_op o hc] at rest
    have tail := ih (fun g hg => syn g (List.mem_cons_of_mem _ hg))
      (fun g hg => cl g (List.mem_cons_of_mem _ hg)) rest
    simpa only [List.singleton_append, sf_runB_cons, one_mul] using
      (Trace.bit ready).append tail

variable {B : Type} [RegEncoding B] {S : ℕ → Prop}

def Agree (S : ℕ → Prop) (v u : B) : Prop :=
  ∀ q, S q → RegEncoding.bit q v = RegEncoding.bit q u

theorem reverseStep {o : NOp} {s v : B} (h : Ready s o)
    (bound : ∀ q ∈ o.qubits, S q) (eq : Agree S v (sf_stepB o s)) :
    Ready v o.adjOp ∧ Agree S (sf_stepB o.adjOp v) s := by
  cases o with
  | x t =>
    refine ⟨h, ?_⟩
    intro q hq
    by_cases e : q = t
    · subst q; simp [NOp.adjOp, eq t hq]
    · simpa [NOp.adjOp, e] using eq q hq
  | cx c t =>
    refine ⟨h, ?_⟩
    change c ≠ t at h
    have ec := eq c (bound c (by simp [NOp.qubits]))
    intro q hq
    by_cases e : q = t
    · subst q; simp [NOp.adjOp, eq t hq, ec, h]
    · simpa [NOp.adjOp, e] using eq q hq
  | and a b t i j | andAdj a b t i j =>
    cases i <;> cases j
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    simp only [Ready] at h
    obtain ⟨sep, ht⟩ := h
    have ea := eq a (bound a (by simp [NOp.qubits]))
    have eb := eq b (bound b (by simp [NOp.qubits]))
    have et := eq t (bound t (by simp [NOp.qubits]))
    simp [sep.2.1, sep.2.2, ht] at ea eb et
    refine ⟨⟨sep, ?_⟩, ?_⟩
    · simp [ea, eb, et]
      rcases Bool.eq_false_or_eq_true (RegEncoding.bit a s) with e1 | e1 <;> rcases Bool.eq_false_or_eq_true (RegEncoding.bit b s) with e2 | e2 <;> simp [e1, e2]
    intro q hq
    by_cases e : q = t
    · subst q
      simp [NOp.adjOp, ea, eb, et, ht]
      rcases Bool.eq_false_or_eq_true (RegEncoding.bit a s) with e1 | e1 <;> rcases Bool.eq_false_or_eq_true (RegEncoding.bit b s) with e2 | e2 <;> simp [e1, e2]
    · simpa [NOp.adjOp, e] using eq q hq
  | _ => exact False.elim h

theorem reverseTrace {p : NProg} {s u : B} {α : ℂ} (h : Trace p s u α)
    (cl : ∀ o ∈ p, sf_Cl o) (bound : Within S p) (v : B) (eq : Agree S v u) :
    Trace (NProg.adj p) v (sf_runB (NProg.adj p) v) 1 ∧
    Agree S (sf_runB (NProg.adj p) v) s := by
  induction h generalizing v with
  | nil => exact ⟨.nil v, eq⟩
  | bit hr =>
    obtain ⟨r, e⟩ := reverseStep hr (bound _ (by simp)) eq
    exact ⟨.bit r, e⟩
  | rot x q j ng => exact False.elim (cl (.rot q j ng) (by simp))
  | append left right ihl ihr =>
    obtain ⟨tr, er⟩ := ihr (fun o ho => cl o (List.mem_append_right _ ho))
      (fun o ho => bound o (List.mem_append_right _ ho)) v eq
    obtain ⟨tl, el⟩ := ihl (fun o ho => cl o (List.mem_append_left _ ho))
      (fun o ho => bound o (List.mem_append_left _ ho)) _ er
    rw [adj_append, sf_runB_append]
    exact ⟨by simpa only [one_mul] using tr.append tl, el⟩

#print axioms zeroBit
#print axioms forwardTrace
#print axioms reverseStep
#print axioms reverseTrace

end Shor.VE2.Native.GeneralLeaf.HeapState
