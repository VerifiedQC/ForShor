import ForShor.Extensions.VE2.Forward
import ForShor.Extensions.VE2.LoweredWindow

open Shor

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Check each block on the output of the preceding measured blocks, without
flattening sites to an empty program or replacing feedback by identity. -/
def Across {α : Type} (exec : α → MLowGateX) (test : α → MState qs → Prop) :
    List α → MState qs → Prop
  | [], _ => True
  | x :: l, Ψ => test x Ψ ∧ Across exec test l ((exec x).eval Ψ)

theorem across_append {α : Type} (exec : α → MLowGateX) (test : α → MState qs → Prop)
    (xs ys : List α) (Ψ : MState qs) :
    Across exec test (xs ++ ys) Ψ ↔ Across exec test xs Ψ ∧
      Across exec test ys (((xs.map exec).foldr MLowGateX.seq (.unitary LowGate.id)).eval Ψ) := by
  induction xs generalizing Ψ with
  | nil => simp [Across, MLowGateX.eval, LowerGateClass.evalL_id]
  | cons x xs ih => rw [List.cons_append, Across, Across, ih, ← and_assoc]; rfl

def component : NComp → MState qs → Prop
  | .native p _, Ψ => OK p Ψ
  | .site .., _ => True

def body (w : NWindow) (Ψ : MState qs) : Prop :=
  OK w.pre Ψ ∧ Across NComp.toX component w.comps (w.pre.toX.eval Ψ) ∧
  OK w.post (((w.comps.map NComp.toX).foldr MLowGateX.seq (.unitary LowGate.id)).eval (w.pre.toX.eval Ψ))

def window (w : NWindow) (Ψ : MState qs) : Prop := body w Ψ ∧ OK w.readout (w.bodyX.eval Ψ)

def run (r : NRun) (Ψ : MState qs) : Prop :=
  OK r.prep Ψ ∧ Across NWindow.toX window r.windows (r.prep.toX.eval Ψ) ∧
  OK r.unprep (((r.windows.map NWindow.toX).foldr MLowGateX.seq (.unitary LowGate.id)).eval (r.prep.toX.eval Ψ))

private theorem plain (p : NProg) (hp : ∀ o ∈ p, ∀ S, need o S = true) (Ψ : MState qs) : OK p Ψ := by
  have plan : ∀ S, Plan p S = true := by
    induction p with
    | nil => exact fun _ => rfl
    | cons o p ih =>
      intro S
      rw [Plan, hp o List.mem_cons_self, ih (fun u h => hp u (List.mem_cons_of_mem _ h)), Bool.and_self]
  exact (sound p (plan ∅) (by simp [Clean] : Clean ∅ Ψ)).1

private theorem readout (R : RunLayout) (c n : ℕ) (Ψ : MState qs) : OK (R.readoutP c n) Ψ := by
  apply plain
  intro o ho S
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ho
  rcases List.mem_append.mp hj with h | h
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp h
    rfl
  · simp at h
    rcases h with rfl | rfl <;> rfl

theorem window_iff (R : RunLayout) (i : ℕ) (Ψ : MState qs) :
    window (R.window i) Ψ ↔ Across NComp.toX component (R.comps i (R.sched.getD i 0))
      ((R.window i).pre.toX.eval Ψ) := by
  have hs : ∀ (l : List ℕ) (Φ : MState qs), OK (l.map NOp.h) Φ := by
    intro l Φ
    apply plain
    intro o ho S
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ho
    rfl
  exact ⟨fun h => h.1.2.1, fun h => ⟨⟨hs _ _, h, hs _ _⟩, readout _ _ _ _⟩⟩

/-- Exact reduction for the counted program. All eight native calls per window
remain, in actual order. The three opaque D4 sites affect subsequent inputs;
this theorem makes no statement about operations internal to an opaque site. -/
theorem run_iff (R : RunLayout) (Ψ : MState qs) :
    run R.run Ψ ↔ ∀ i < R.sched.length,
      Across NComp.toX component (R.comps i (R.sched.getD i 0))
        ((R.window i).pre.toX.eval ((((List.range i).map (fun j => (R.window j).toX)).foldr
          MLowGateX.seq (.unitary LowGate.id)).eval (R.prepP.toX.eval Ψ))) := by
  have prep : ∀ Φ : MState qs, OK R.prepP Φ := by
    intro Φ
    apply plain
    intro o ho S
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ho
    simp at hj
    rcases hj with rfl | rfl <;> rfl
  have unprep : ∀ Φ : MState qs, OK (NProg.adj R.prepP) Φ := by
    intro Φ
    apply plain
    intro o ho S
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hu)
    simp at hj
    rcases hj with rfl | rfl <;> rfl
  have spec (n : ℕ) : Across NWindow.toX window ((List.range n).map R.window) (R.prepP.toX.eval Ψ) ↔
      ∀ i < n, window (R.window i) ((((List.range i).map (fun j => (R.window j).toX)).foldr
        MLowGateX.seq (.unitary LowGate.id)).eval (R.prepP.toX.eval Ψ)) := by
    induction n with
    | zero => simp [Across]
    | succ n ih =>
      rw [List.range_succ, List.map_append, across_append, ih, Nat.forall_lt_succ_right]
      simp only [List.map_singleton, Across, and_true, List.map_map, Function.comp_def]
  unfold run RunLayout.run
  simp only [prep, unprep, true_and, and_true, spec, window_iff]

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.run_iff
