import ForShor.Extensions.VE2.PulseIO
import ForShor.Extensions.VE2.PulseErase
import ForShor.Extensions.VE2.PulseU4
import ForShor.Extensions.VE2.ParticipantPulseLink

open Shor Shor.W1 Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {Ψ : MState qs}

private theorem walk_len (l : List NComp) {k : ℕ} (hl : Len k Ψ) :
    Len (k + (l.flatMap (fun c => writes c.toX)).length)
      (l.foldl (fun state c => c.toX.eval state) Ψ) := by
  induction l generalizing Ψ k with
  | nil => exact hl
  | cons c l ih =>
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc]
    exact ih (len_eval hl c.toX)

private theorem walk_eval (l : List NComp) (Φ : MState qs) :
    ((l.map NComp.toX).foldr MLowGateX.seq (.unitary LowGate.id)).eval Φ =
      l.foldl (fun state c => c.toX.eval state) Φ := by
  induction l generalizing Φ with
  | nil => simp [MLowGateX.eval,LowerGateClass.evalL_id]
  | cons c l ih => exact ih _

theorem width (h : R.Shape) (hi : i < R.sched.length) : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
  rw [h.sched] at hi ⊢; exact sched31_mem i hi

theorem prelude_on (hw : R.FixedHardware) (i : ℕ) (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Len (R.rawStart i) ((R.window i).pre.toX.eval Ψ) ∧ Z (ready R) ((R.window i).pre.toX.eval Ψ) := by
  have h : ({ R with sched := sched31 } : RunLayout).Shape := hw
  have hm : (R.window i).pre.numMeas = 0 := by
    simp [RunLayout.window,NProg.numMeas, Function.comp_def,NOp.numMeas,List.map_const']
  refine ⟨by simpa only [hm,Nat.add_zero] using len_prog hl (R.window i).pre, hList _ ?_ hz⟩
  intro q hq
  rcases List.mem_append.mp hq with a | b
  · exact pool_off h (List.mem_of_mem_take a)
  · exact work_off h b

theorem prelude (h : R.Shape) (i : ℕ) (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Len (R.rawStart i) ((R.window i).pre.toX.eval Ψ) ∧ Z (ready R) ((R.window i).pre.toX.eval Ψ) :=
  prelude_on (R := R) (by unfold FixedHardware; rw [← h.sched]; exact h) i hl hz

noncomputable def cutFrom (R : RunLayout) (i : ℕ) (Φ : MState qs) (j : ℕ) :=
  (((R.comps i (R.sched.getD i 0)).drop 1).take (j-1)).foldl (fun x c => c.toX.eval x) Φ

def afterLookup (R : RunLayout) (i : ℕ) := R.rawStart i + (R.lookupP i (R.sched.getD i 0)).numMeas

private theorem lengths (hs : R.Slots) (hi : i < R.sched.length) (hl : Len (afterLookup R i) Ψ) :
    let cut := cutFrom R i Ψ
    (∃ k, Len k (cut 6)) ∧ Len (R.oFlag i) (cut 7) ∧ Len (R.oErase i) (cut 10) := by
  let l := (R.comps i (R.sched.getD i 0)).drop 1
  have hflag : R.oFlag i = afterLookup R i + ((l.take 6).flatMap (fun c => writes c.toX)).length := by
    rw [hs.flag i hi,rawFlag,beforeFlag]
    simp [afterLookup,l,comps,NComp.toX,writes,progWrites,add_assoc]
  have herase : R.oErase i = afterLookup R i + ((l.take 9).flatMap (fun c => writes c.toX)).length := by
    rw [hs.erase i hi,rawErase,beforeErase,beforeFlag]
    simp [afterLookup,l,comps,NComp.toX,writes,progWrites,add_assoc]
  exact ⟨⟨_,walk_len (l.take 5) hl⟩,hflag.symm ▸ walk_len (l.take 6) hl,herase.symm ▸ walk_len (l.take 9) hl⟩

variable [GateSemanticsFacts qs]

structure Cuts (R : RunLayout) (i : ℕ) (Φ : MState qs) : Prop where
  q1 : Z (idle R) (cutFrom R i Φ 2)
  q3 : Z (idle R) (cutFrom R i Φ 5)
  u3 : Z (idle R) (cutFrom R i Φ 6)
  u3Len : ∃ k, Len k (cutFrom R i Φ 6)
  u4 : Z R.hp.qubits (cutFrom R i Φ 7)
  u4Len : Len (R.oFlag i) (cutFrom R i Φ 7)
  q4 : Z (idle R) (cutFrom R i Φ 8)
  erase : Z (idle R) (cutFrom R i Φ 10)
  eraseLen : Len (R.oErase i) (cutFrom R i Φ 10)

set_option maxHeartbeats 1600000 in
/-- Components 1–9 are common to both junk conventions. No constraint on bank bits. -/
theorem cuts_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (afterLookup R i) Ψ) (z1 : Z (idle R) Ψ) : Cuts R i Ψ := by
  let cut := cutFrom R i Ψ
  have sh := h.geometry
  obtain ⟨⟨k,l6⟩,l7,l10⟩ := lengths h.link.slots hi hl
  have z2 : Z (idle R) (cut 2) := site_keep d (g := R.site1 i) (by simp) z1
  have z3 : Z (idle R) (cut 3) := (qft_keep sh _ (Or.inr rfl) z2).2
  have z4 : Z (idle R) (cut 4) := (qft_keep sh _ (Or.inl rfl) z3).1
  have z5 : Z (idle R) (cut 5) := site_keep d (g := R.site2 i) (by simp) z4
  have z6 : Z (idle R) (cut 6) := (qft_keep sh _ (Or.inl rfl) z5).2
  have z7 : Z R.hp.qubits (cut 7) := u3_keep (R := { R with sched := sched31 }) sh l6 z6
  have z8 : Z (idle R) (cut 8) := u4_keep (R := { R with sched := sched31 }) sh i l7 z7
  have z9 : Z (idle R) (cut 9) := (qft_keep sh _ (Or.inr rfl) z8).1
  have z10 : Z (idle R) (cut 10) := site_keep d (g := R.site5 i) (by simp) z9
  exact ⟨z2,z5,z6,⟨k,l6⟩,z7,l7,z8,z10,l10⟩

theorem cuts (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (afterLookup R i) Ψ) (z1 : Z (idle R) Ψ) : Cuts R i Ψ :=
  cuts_on h.pulseLink hi d hl z1

set_option maxHeartbeats 1600000 in
theorem interior_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Leases R i (R.sched.getD i 0) Ψ ∧ Z (ready R) (before R i (R.sched.getD i 0) Ψ 11) := by
  let c := R.sched.getD i 0
  have sh := h.geometry
  have hc := h.width hi
  have w := h.link.window i hi
  have hT : ∀ v, R.T i v < 2 ^ R.W := by
    rw [w.table,w.word]; exact fun v => (S i).w.Tj_ASize v
  have z1 := select_keep_width sh i c hc hT hl hz
  obtain ⟨z2,z5,z6,⟨k,l6⟩,z7,l7,z8,z10,l10⟩ := cuts_on h hi d (len_prog hl _) z1
  have z11 := erase_keep_width sh i c hc l10 z10
  have z0 : Z (idle R) Ψ := hz.sub (List.subset_append_left _ _)
  refine ⟨⟨⟨(hp_of_idle z0).take _,(hp_of_idle z2).take _,(hp_of_idle z5).take _,
    (hp_of_idle z8).take _,?_,z7.take _,(hp_of_idle z10).take _⟩,⟨k,l6⟩,l7⟩,z11⟩
  apply Z.clean
  apply z6.sub
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hu
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hu)

theorem interior (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Leases R i (R.sched.getD i 0) Ψ ∧ Z (ready R) (before R i (R.sched.getD i 0) Ψ 11) :=
  interior_on h.pulseLink hi d hl hz

/-- Re-establish the lease for the following window without asking the fixed
schedule's `all_calls` checker to certify a different program. -/
theorem cycle_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Leases R i (R.sched.getD i 0) ((R.window i).pre.toX.eval Ψ) ∧
      Z (ready R) ((R.window i).bodyX.eval Ψ) := by
  obtain ⟨lp,zp⟩ := prelude_on h.fixed i hl hz
  obtain ⟨e,ze⟩ := interior_on h hi d lp zp
  refine ⟨e, ?_⟩
  unfold NWindow.bodyX
  rw [show ∀ a b : MLowGateX, (MLowGateX.seq a b).eval Ψ = b.eval (a.eval Ψ) from fun _ _ => rfl]
  change Z _ ((R.window i).post.toX.eval ((((R.window i).comps.map NComp.toX).foldr MLowGateX.seq
    (.unitary LowGate.id)).eval ((R.window i).pre.toX.eval Ψ)))
  rw [walk_eval]
  exact hList _ (work_off (R := { R with sched := sched31 }) h.geometry) ze

theorem cycle (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) Ψ) (hz : Z (ready R) Ψ) :
    Forward.body (R.window i) Ψ ∧ Z (ready R) ((R.window i).bodyX.eval Ψ) := by
  obtain ⟨e,ze⟩ := cycle_on h.pulseLink hi d hl hz
  have hall := all_calls (sf_NativeU4Spec qs) h.shape (width h.shape hi) e
  exact ⟨((window_iff R i Ψ).mpr hall).1, ze⟩

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.cycle
