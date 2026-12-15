import ForShor.Extensions.VE2.ForwardSlots
import ForShor.Extensions.VE2.LoweredWinSim

/-! A forward-cleanliness companion to Q1's `window_sim`. Use its actual
`WinHyp` transitions and step lemmas, retaining the invariant at the seven
points needed for `Entries`. No erase correctness is required to get there. -/

open Shor Shor.W1

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private def Cut (P : qs.State → Prop) (k : ℕ) (Ψ : MState qs) : Prop :=
  ∃ K π amp Φ, K + π.length = k ∧ Sim K π amp Ψ Φ ∧ FiberNorm K π amp ∧ ∀ r, P (Φ r)

variable {P Q : qs.State → Prop} {k : ℕ} {Ψ : MState qs}

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem Cut.clean (h : Cut P k Ψ) {S : Finset ℕ}
    (hp : ∀ x, P x → ∀ t ∈ S, ZeroAt t x) : Clean S Ψ := by
  obtain ⟨_,_,_,_,_,s,_,a⟩ := h
  exact clean_sim s (fun t ht r => hp _ (a r) t ht)

private theorem Cut.pure (h : Cut P k Ψ) (p : NProg) (hp : p.Pure) (F : qs.State → qs.State)
    (hz : F 0 = 0) (ha : ∀ x, P x → LowerGateClass.evalL p.coh x = F x ∧ AndOK p x)
    (ht : ∀ x, P x → Q (F x)) : Cut Q (k + p.numMeas) (p.toX.eval Ψ) := by
  obtain ⟨K,π,amp,Φ,rfl,s,n,a⟩ := h
  have h' := s.pure p hp F hz (fun y => (ha _ (a y)).1) (fun y => (ha _ (a y)).2)
  exact ⟨_,_,_,_,by simp [Nat.add_assoc],h',n.pure _,fun y => ht _ (a y)⟩

private theorem Cut.site (h : Cut P k Ψ) (g : LowGate)
    (ht : ∀ x, P x → Q (LowerGateClass.evalL g x)) : Cut Q k ((MLowGateX.unitary g).eval Ψ) := by
  obtain ⟨K,π,amp,Φ,rfl,s,n,a⟩ := h
  have z := MGate.lowGate_evalL_zero_state (qs := qs) g
  have h' := s.map (LowerGateClass.evalL g) (LowerGateClass.evalL g) z z (LowerGateClass.evalL_smul _) (fun _ => rfl)
  exact ⟨_,_,_,_,rfl,h',n,fun y => ht _ (a y)⟩

variable {η : ℝ} {R : RunLayout} {i K : ℕ} {s : Setup η} {π : List Bool}

private theorem u4_cut (H : WinHyp (qs := qs) R i s K π) (h : Cut (H.I 8) (R.oFlag i) Ψ) :
    Cut (H.I 9) (R.oFlag i + 1 + R.u4B.numMeas) ((R.u4P i).toX.eval Ψ) := by
  obtain ⟨k,l,amp,Φ,he,sim,n,a⟩ := h
  have pre := Sim.map sim (LowerGateClass.evalL (LowGate.H R.flag)) (qs.eval (Gate.H s.w.flag))
    (MGate.lowGate_evalL_zero_state _) (eval_zero' _) (LowerGateClass.evalL_smul _)
    (fun _ => by rw [H.hflag]; exact evalL_H_eq _ _)
  have meas := Sim.measure' pre s.L_adm R.flag s.w.flag H.hflag
  let χ := (MGateX.measureReset s.w.flag).eval (fun r => qs.eval (Gate.H s.w.flag) (Φ r))
  have hb : ∀ r : Record, H.Ib (r.getLastD false) (χ r) :=
    branch_last _ _ _ H.p8z (fun y b => H.p8m _ b (H.p8 _ (a y)))
  obtain ⟨_,sm,nm⟩ := Sim.guard' meas R.u4B (pure_u4Block _ _ _ _ _ _ _ _ _ _) (u4G s)
    (R.oFlag i) he.symm (fun y hy => H.aU4 _ (hy ▸ hb y)) (fun y hy => H.aU4f _ (hy ▸ hb y)) n.measure
  refine ⟨_,_,_,_,by simp [← he, Nat.add_assoc]; omega,sm,nm,fun r => ?_⟩
  change H.I 9 (LowerGateClass.evalL (if r.getLastD false then u4G s else LowGate.id) (χ r))
  have h' := hb r
  cases e : r.getLastD false <;> rw [e] at h'
  · simp only [Bool.false_eq_true, ite_false, LowerGateClass.evalL_id]; exact H.p8f _ h'
  · exact H.p8t _ h'

/-- State-level projections required of a concrete Q1 invariant. They allow
arbitrary work/data, and never assert validity of an individual AND. -/
def CleanInv (H : WinHyp (qs := qs) R i s K π) : Prop :=
  (∀ j ∈ ([1,3,6,7,8,9,11] : List (Fin 14)), ∀ x, H.I j x → ∀ t ∈ R.hp.qubits, ZeroAt t x) ∧
  (∀ x, H.I 7 x → ZeroAt R.flag x)

set_option maxHeartbeats 1600000 in
theorem window_entries (H : WinHyp (qs := qs) R i s K π) (hz : CleanInv H)
    {amp : Record → ℂ} {Φ : MState qs} (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp)
    (hi : ∀ r, H.I 0 (Φ r)) :
    Entries R i (R.sched.getD i 0) ((R.window i).pre.toX.eval Ψ) := by
  let c := R.sched.getD i 0
  have a : Cut (H.I 1) (K + π.length) ((R.window i).pre.toX.eval Ψ) := by
    have p := Sim.hlist hs ((R.A c).qubits ++ R.work.qubits)
      (fun x => qs.eval s.w.GH (qs.eval (H_reg s.w.A) x)) (by rw [QSemantics.eval_zero,QSemantics.eval_zero])
      (fun y => by unfold c; rw [H.hA,H.hW]; exact pre_agree _ _ _)
    exact ⟨_,_,_,_,rfl,p,hn,fun y => H.p0 _ (hi y)⟩
  have b := a.pure (R.lookupP i c) (pure_lookupN _ _ _ _ _ _) _ (eval_zero' _) H.aLk H.p1
  have d := b.site (R.site1 i) (Q := H.I 3) (by rw [H.s1]; exact H.p2)
  have e := d.pure (R.qftP R.workQ).adj (pure_qftN _ _ _ _).2 _ (MGate.lowGate_evalL_zero_state _) H.aQ1 H.p3
  have g := e.pure (R.qftP R.dcQ) (pure_qftN _ _ _ _).1 _ (MGate.lowGate_evalL_zero_state _) H.aQ2 H.p4
  have j := g.site (R.site2 i) (Q := H.I 6) (by rw [H.s2]; exact H.p5)
  have k := j.pure (R.qftP R.dcQ).adj (pure_qftN _ _ _ _).2 _ (MGate.lowGate_evalL_zero_state _) H.aQ3 H.p6
  have l := k.pure R.u3P (pure_u3N _ _ _ _ _) _ (eval_zero' _) H.aU3 H.p7
  rw [show K + π.length + (R.lookupP i c).numMeas + (R.qftP R.workQ).adj.numMeas +
    (R.qftP R.dcQ).numMeas + (R.qftP R.dcQ).adj.numMeas + R.u3P.numMeas = R.oFlag i by
      rw [H.hoF]; simp only [c, Nat.add_assoc]] at l
  have m := u4_cut H l
  have n := m.pure (R.qftP R.workQ) (pure_qftN _ _ _ _).1 _ (MGate.lowGate_evalL_zero_state _) H.aQ4 H.p9
  have t := n.site (R.site5 i) (Q := H.I 11) (by rw [H.s5]; exact H.p10)
  have pool (idx : Fin 14) (hidx : idx ∈ ([1,3,6,7,8,9,11] : List (Fin 14))) (w : ℕ) :
      ∀ x, H.I idx x → ∀ q ∈ (R.hp.qubits.take w).toFinset, ZeroAt q x :=
    fun _ h q hq => hz.1 _ hidx _ h q (List.mem_of_mem_take (List.mem_toFinset.mp hq))
  refine ⟨a.clean (pool 1 (by decide) _), d.clean (pool 3 (by decide) _), j.clean (pool 6 (by decide) _),
    m.clean (pool 9 (by decide) _), k.clean ?_, l.clean (pool 8 (by decide) _), t.clean (pool 11 (by decide) _)⟩
  intro x hx q hq
  rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | hq
  · exact hz.2 x hx
  · exact hz.1 7 (by decide) _ hx _ (List.mem_of_mem_take hq)

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.window_entries
