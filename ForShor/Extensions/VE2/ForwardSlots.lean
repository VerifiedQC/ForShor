import ForShor.Extensions.VE2.ForwardCertified
import ForShor.Extensions.VE2.LoweredWrites

open Shor Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

omit [LowerGateClass qs] [MeasureClass qs] in
/-- Transfer a lease at an intermediate Q1 `Sim` boundary. -/
theorem clean_sim {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} {S : Finset ℕ}
    (h : Sim K π amp Ψ Φ) (hc : Clean S Φ) : Clean S Ψ := by
  intro t ht x
  by_cases hx : x.length = K + π.length
  · rw [h.rel x hx]; exact CleanClosure.smul _ (hc _ ht _)
  · rw [h.low x hx]; exact CleanClosure.zero

private def At (Ψ : MState qs) (k : ℕ) : Prop := ∀ r : Record, r.length ≠ k → Ψ r = 0

private theorem route (g : MLowGateX) {Ψ : MState qs} {k : ℕ} (h : At Ψ k) :
    At (g.eval Ψ) (k + (writes g).length) := by
  induction g generalizing Ψ k with
  | seq a b ih ik =>
    rw [writes, List.length_append, ← Nat.add_assoc]
    exact ik (ih h)
  | measureReset t =>
    intro r hr
    simp only [MLowGateX.eval]
    split
    · rfl
    · rename_i hn
      have := List.length_pos_of_ne_nil hn
      change r.length ≠ k + 1 at hr
      rw [h _ (by rw [List.length_dropLast]; omega), measureResetBranchL_zero]
  | _ =>
    intro r hr
    change r.length ≠ k at hr
    simp only [MLowGateX.eval,h r hr,MGate.lowGate_evalL_zero_state]

private theorem fold_writes (l : List MLowGateX) :
    writes (l.foldr MLowGateX.seq (.unitary LowGate.id)) = l.flatMap writes := by
  induction l <;> simp_all [writes]

private theorem start_length (R : RunLayout) (i : ℕ) (φ : qs.State) :
    At (start R i (MState.init φ)) (R.rawStart i) := by
  have noSlots (p : NProg) (h : ∀ o ∈ p, o.numMeas = 0) : (writes p.toX).length = 0 := by
    rw [progWrites, NProg.numMeas, List.sum_eq_zero]
    intro n hn
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hn
    exact h _ ho
  have pre : (writes (R.window i).pre.toX).length = 0 := by
    apply noSlots
    intro o ho
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ho
    rfl
  have prep : (writes R.prepP.toX).length = 0 := by
    apply noSlots
    intro o ho
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ho
    simp at hj; rcases hj with rfl | rfl <;> rfl
  have init : At (MState.init φ) 0 := by intro r hr; cases r <;> simp_all [MState.init]
  have h := route (R.window i).pre.toX (route (((List.range i).map (fun j => (R.window j).toX)).foldr
    MLowGateX.seq (.unitary LowGate.id)) (route R.prepP.toX init))
  rw [prep, pre, fold_writes, List.flatMap_map, Nat.zero_add, Nat.add_zero] at h
  rw [← R.prefix_length]
  exact h

private theorem fold_length (l : List NComp) {Ψ : MState qs} {k : ℕ} (hs : At Ψ k) :
    At (l.foldl (fun state comp => comp.toX.eval state) Ψ)
      (k + (l.flatMap (fun c => writes c.toX)).length) := by
  induction l generalizing k Ψ with
  | nil => exact hs
  | cons c l ih =>
    rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]
    exact ih (route c.toX hs)

/-- On the routed run only clean component entries remain to be supplied.
The arities include the AND-adjoint records as well as the flag/bank slots. -/
theorem routed [GateSemanticsFacts qs] {R : RunLayout} (h : R.Shape) (slots : R.Slots)
    (spec : NativeU4Spec qs) (φ : qs.State)
    (e : ∀ i < R.sched.length, Entries R i (R.sched.getD i 0) (start R i (MState.init φ))) :
    run R.run (MState.init φ) := by
  apply certified h spec
  intro i hi
  have a := e i hi
  have hs := start_length R i φ
  let l := R.comps i (R.sched.getD i 0)
  refine ⟨a,⟨_,fold_length (l.take 6) hs⟩,?_⟩
  have he : R.oFlag i = R.rawStart i + ((l.take 7).flatMap (fun c => writes c.toX)).length := by
    rw [slots.flag i hi,rawFlag,beforeFlag]
    simp [l,comps,NComp.toX,writes,progWrites,add_assoc]
  rw [he]
  exact fold_length (l.take 7) hs

end Shor.VE2.Native.Forward

#check @Shor.VE2.Native.Forward.routed
#print axioms Shor.VE2.Native.Forward.routed
