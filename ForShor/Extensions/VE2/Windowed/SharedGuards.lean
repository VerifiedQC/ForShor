import ForShor.Extensions.VE2.Windowed.SharedSteps
import ForShor.Extensions.VE2.Forward

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable {π : List Bool} {Ψ Φ : MState Model.qs} {p q : NProg}

private theorem joinPairs {a b : NProg} (x : List.Forall₂ (SharedOp π) p q)
    (y : List.Forall₂ (SharedOp π) a b) :
    List.Forall₂ (SharedOp π) (p ++ a) (q ++ b) := by
  induction x with
  | nil => exact y
  | cons h _ ih => exact .cons h ih

theorem pairedUnary (f g : ℕ → ℕ → NProg)
    (e : ∀ l c, List.Forall₂ (SharedOp π) (f l c) (g l c)) (sel anc : List ℕ) :
    List.Forall₂ (SharedOp π) (unaryIter f sel anc) (unaryIter g sel anc) := by
  have tree : ∀ (s a : List ℕ) (c l : ℕ), List.Forall₂ (SharedOp π)
      (segtree f c s a l) (segtree g c s a l) := by
    intro s
    induction s with
    | nil => exact fun _ c l => e l c
    | cons t s ih =>
      intro a c l
      cases a with
      | nil => exact .nil
      | cons u a =>
        simp only [segtree]
        exact joinPairs (joinPairs (joinPairs (joinPairs (.cons (.plain _ trivial) .nil)
          (ih _ _ _)) (.cons (.plain _ trivial) .nil)) (ih _ _ _)) (.cons (.plain _ trivial) .nil)
  cases sel with
  | nil => exact e 0 0
  | cons t s =>
    simp only [unaryIter]
    exact joinPairs (joinPairs (joinPairs (.cons (.plain _ trivial) .nil)
      (tree _ _ _ _)) (.cons (.plain _ trivial) .nil)) (tree _ _ _ _)

private theorem pairMap {α : Type} (xs : List α) (f g : α → NOp)
    (e : ∀ x ∈ xs, SharedOp π (f x) (g x)) :
    List.Forall₂ (SharedOp π) (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (e x List.mem_cons_self) (ih fun y hy => e y (List.mem_cons_of_mem _ hy))

private theorem afterPrefix (a : NProg) (w : ℕ) (hw : a.numMeas = w)
    (ha : ∀ o ∈ a, o.Pure ∨ ∃ t, o = .meas t) (h : NormalizedSim π Ψ Φ)
    (e : List.Forall₂ (SharedOp (π ++ List.replicate w false)) p q) :
    SharedRun π Ψ Φ (a ++ p) (a ++ q) := by
  have start := sameProgram ha h
  unfold SharedRun at start ⊢
  rw [hw] at start
  have tail := sharedList e [] (by rw [List.append_nil]; exact start)
    (Ψ := a.toX.eval Ψ) (Φ := a.toX.eval Φ)
  rw [Forward.eval_append, Forward.eval_append, NProg.numMeas_append, hw,
    List.replicate_add, ← List.append_assoc]
  simpa only [SharedRun, List.append_nil] using tail

variable (P : Installed) (R : RunLayout) (i : ℕ)

theorem sharedU4 (hp : π.length = (P.retime R).oFlag i) (hc : nMain π = R.oFlag i)
    (h : NormalizedSim π Ψ Φ) : SharedRun π Ψ Φ ((P.retime R).u4P i) (R.u4P i) := by
  simp only [RunLayout.u4P, u4MeasN_eq, NProg.when]
  refine afterPrefix [NOp.h R.flag, NOp.meas R.flag] 1 rfl ?_ h ?_
  · intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact .inl trivial
    · exact .inr ⟨R.flag, List.mem_singleton.mp ho⟩
  · refine pairMap _ _ _ fun o ho => .controlled ?_ o (pure_u4Block _ _ _ _ _ _ _ _ _ _ o ho)
    intro τ x _
    simpa only [hp, hc, Nat.add_zero] using shared_read π τ x (j := 0) (w := 1) (by decide)

private theorem hotPure (oh : Reg) (bits : List ℕ) : NProg.Pure (oneHotOps oh bits) := by
  cases bits with
  | nil => exact pure_nil
  | cons b bs =>
    unfold oneHotOps
    exact pure_append (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))
      (pure_flatMap fun _ _ => pure_flatMap fun _ _ =>
        pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))

private theorem pairPure (h : NProg.Pure p) : List.Forall₂ (SharedOp π) p p := by
  induction p with
  | nil => exact .nil
  | cons o p ih =>
    exact .cons (.plain o (h o List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem sharedErase (c : ℕ) (hp : π.length = (P.retime R).oErase i)
    (hc : nMain π = R.oErase i) (h : NormalizedSim π Ψ Φ) :
    SharedRun π Ψ Φ ((P.retime R).eraseP i c) (R.eraseP i c) := by
  let front := R.bank.qubits.map NOp.h ++ R.bank.qubits.map NOp.meas
  have count : NProg.numMeas front = R.bank.width := by
    simp [front, NProg.numMeas, Function.comp_def, NOp.numMeas, Reg.width, List.map_const']
  have split (a b d e : NProg) : a ++ b ++ d ++ e = a ++ (b ++ d ++ e) := by
    simp only [List.append_assoc]
  simp only [RunLayout.eraseP, eraseN]
  rw [split (_ ++ _) _ _ _, split (_ ++ _) _ _ _]
  refine afterPrefix front R.bank.width count ?_ h ?_
  · intro o ho
    rcases List.mem_append.mp ho with hh | hm
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hh
      exact .inl trivial
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
      exact .inr ⟨t, rfl⟩
  · refine joinPairs (joinPairs (pairPure (hotPure _ _)) (pairedUnary _ _ ?_ _ _))
      (pairPure ?_)
    · intro l ctl
      unfold eraseLeaf
      refine pairMap _ _ _ fun j _ => .phase ?_ _ _
      intro τ x _
      try dsimp only
      rw [← hp, ← hc, shared_block] <;> rfl
    · unfold oneHotUndo
      refine pure_map fun o ho => ?_
      have pureOp := hotPure _ _ o (List.mem_reverse.mp ho)
      cases o <;> exact pureOp

#print axioms pairedUnary
#print axioms sharedU4
#print axioms sharedErase

end Shor.VE2.Native.Installed
