import ForShor.Extensions.VE2.PulseState

open Shor Shor.W1 Shor.VE2.Native.Words Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout} {Ψ : MState qs}

theorem h_keep {t q : ℕ} (hn : q ≠ t) {φ : qs.State} (h : ZeroAt t φ) :
    ZeroAt t (LowerGateClass.evalL (.H q) φ) :=
  keep_one (Ψ := fun _ => φ) (fun _ => h) (.h q) (by simp [NOp.qubits, Ne.symm hn]) []

theorem word_keep [GateSemanticsFacts qs] {t q : ℕ} (hn : q ≠ t) (k : ℕ) {φ : qs.State} (h : ZeroAt t φ) :
    ZeroAt t (LowerGateClass.evalL (actualWord q k) φ) := by
  have phase (θ : Angle) : ZeroAt t (LowerGateClass.evalL (.Phase q θ) φ) :=
    W1.Low.cc_phase q θ h
  unfold actualWord
  split
  · exact phase _
  · clear phase
    induction (entry k).pulses.toList generalizing φ with
    | nil => rw [List.foldr_nil,LowerGateClass.evalL_id]; exact h
    | cons c cs ih =>
      rw [List.foldr_cons,LowerGateClass.evalL_seq]
      apply ih
      change ZeroAt t (LowerGateClass.evalL (match c with
        | 'h' => LowGate.H q
        | 'x' => LowGate.X q
        | 's' => LowGate.Phase q (1 / 2)
        | 't' => LowGate.Phase q (1 / 4)
        | 'z' => LowGate.Phase q 1
        | _ => LowGate.id) φ)
      split
      · exact h_keep hn h
      · exact keep_one (Ψ := fun _ => φ) (fun _ => h) (.x q) (by simp [NOp.qubits, Ne.symm hn]) []
      · exact W1.Low.cc_phase _ _ h
      · exact W1.Low.cc_phase _ _ h
      · exact W1.Low.cc_phase _ _ h
      · rw [LowerGateClass.evalL_id]; exact h

theorem cat_off (h : R.Shape) : R.cat.qubits.Disjoint (ready R) := by
  intro q hq ht
  have d := List.disjoint_of_nodup_append (List.nodup_append.mp (nodup_main h)).1
  rcases List.mem_append.mp ht with hi | hb
  · exact not_idle h (R.cat_iface hq) (fun e => (partitions h).2.2.2.2.1 (e ▸ hq)) hi
  · exact d (List.mem_append_right _ hb) hq

theorem pool_off (h : R.Shape) : R.pool.qubits.Disjoint (ready R) := by
  intro q hq ht
  rcases List.mem_append.mp ht with hi | hb
  · exact not_idle h (R.pool_iface hq) (fun e => (partitions h).2.2.2.2.2.1 (e ▸ hq)) hi
  · exact (partitions h).2.2.2.2.2.2 hq hb

theorem work_off (h : R.Shape) : R.work.qubits.Disjoint (ready R) := by
  intro q hq ht
  have d := List.disjoint_of_nodup_append (List.nodup_append.mp (List.nodup_append.mp (nodup_main h)).1).1
  rcases List.mem_append.mp ht with hi | hb
  · exact not_idle h (R.work_iface hq) (fun e => (partitions h).2.2.1 (e ▸ hq)) hi
  · exact d (by simp [hq]) hb

theorem prep_keep [GateSemanticsFacts qs] (h : R.Shape) (hz : Z (ready R) Ψ) :
    Z (ready R) ((MLowGateX.unitary (substitutePrep R.run.prep)).eval Ψ) := by
  intro t ht r
  change ZeroAt t (LowerGateClass.evalL (substitutePrep R.run.prep) (Ψ r))
  rw [native_assignment]
  have aux (n : ℕ) (hn : n ≤ R.cat.width) : ZeroAt t (LowerGateClass.evalL (actualPrefix R.cat n) (Ψ r)) := by
    induction n with
    | zero => rw [show actualPrefix R.cat 0 = LowGate.id from rfl,LowerGateClass.evalL_id]; exact hz _ ht r
    | succ n ih =>
      have off : Lookup.qAt R.cat n ≠ t := fun e => cat_off h (Lookup.qAt_mem _ hn) (e.symm ▸ ht)
      rw [prefix_succ,stepWord,LowerGateClass.evalL_seq,LowerGateClass.evalL_seq]
      exact word_keep off _ (h_keep off (ih (by omega)))
  exact aux _ le_rfl

theorem hList (l : List ℕ) (d : l.Disjoint (ready R)) (hz : Z (ready R) Ψ) :
    Z (ready R) ((NProg.toX (l.map NOp.h)).eval Ψ) := by
  intro t ht
  apply keep_prog (hz _ ht)
  intro o ho
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
  exact fun hm => d hq ((List.mem_singleton.mp hm) ▸ ht)

theorem replay_writes (p : NProg) : writes (replay p) = writes p.toX := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    change writes (replayOp o) ++ writes (replay p) = writes o.toX ++ writes (NProg.toX p)
    rw [ih]
    unfold replayOp
    split <;> rfl

theorem replay_keep [GateSemanticsFacts qs] (h : R.Shape) (c n : ℕ) (hc : c ≤ R.pool.width) (hz : Z (ready R) Ψ) :
    Z (ready R) ((replay (R.readoutP c n)).eval Ψ) := by
  have one (o : NOp) (ho : o ∈ R.readoutP c n) {Φ : MState qs} (hf : Z (ready R) Φ) :
      Z (ready R) ((replayOp o).eval Φ) := by
    obtain ⟨j,hj,ho'⟩ := List.mem_flatMap.mp ho
    have hj' := List.mem_range.mp hj
    let q := Lookup.qAt (R.A c) (c-1-j)
    have hm : q ∈ R.pool.qubits := List.mem_of_mem_take (Lookup.qAt_mem (R.A c)
      (by rw [A,width_take,min_eq_left hc]; omega))
    intro t ht
    have ne : q ≠ t := fun e => pool_off h hm (e.symm ▸ ht)
    rcases List.mem_append.mp ho' with hg | hg
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hg
      intro r
      simp only [replayOp,MLowGateX.eval]
      split
      · exact word_keep ne _ (hf _ ht _)
      · rw [LowerGateClass.evalL_id]; exact hf _ ht _
    · simp at hg
      rcases hg with rfl | rfl
      · exact keep_one (hf _ ht) (.h q) (by simp [NOp.qubits,Ne.symm ne])
      · exact keep_one (hf _ ht) (.meas q) (by simp [NOp.qubits,Ne.symm ne])
  have all (p : NProg) (hs : p ⊆ R.readoutP c n) (Φ : MState qs) (hf : Z (ready R) Φ) :
      Z (ready R) ((replay p).eval Φ) := by
    induction p generalizing Φ with
    | nil => simpa only [replay,List.foldr_nil,MLowGateX.eval,LowerGateClass.evalL_id] using hf
    | cons o p ih =>
      exact ih (by intro a ha; exact hs (List.mem_cons_of_mem _ ha)) _ (one o (hs List.mem_cons_self) hf)
  exact all _ (List.Subset.refl _) _ hz

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.prep_keep
#print axioms Shor.VE2.Native.Forward.Pulse.replay_keep
