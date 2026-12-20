import ForShor.Extensions.VE2.PulseBody

/-! Exact scratch induction along *synthesized* execution. `prefixState` starts
after the caller's chosen initializer. Its transition is the original `pulseX`,
so the oldest-first feedback list and the raw histories are not rearranged. -/

open Shor Shor.VE2.Native.Words Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {Ψ : MState qs} {i : ℕ}

noncomputable def prefixState (R : RunLayout) (Ψ : MState qs) (i : ℕ) : MState qs :=
  ((List.range i).map R.window).foldl (fun φ w => w.pulseX.eval φ) Ψ

noncomputable def init (R : RunLayout) (b : qs.Basis) : MState qs :=
  (MLowGateX.unitary (substitutePrep R.run.prep)).eval (MState.init (qs.ket b))

def tests (w : NWindow) (Ψ : MState qs) : Prop :=
  body w Ψ ∧ Across replayOp (fun o φ => ∀ r, Enabled o r (φ r)) w.readout (w.bodyX.eval Ψ)

def safe (R : RunLayout) (b : qs.Basis) : Prop :=
  Across NWindow.pulseX tests R.run.windows (init (qs := qs) R b)

theorem fold (l : List NWindow) (Ψ : MState qs) :
    ((l.map NWindow.pulseX).foldr MLowGateX.seq (.unitary LowGate.id)).eval Ψ =
      l.foldl (fun φ w => w.pulseX.eval φ) Ψ := by
  induction l generalizing Ψ with
  | nil => simp [MLowGateX.eval,LowerGateClass.evalL_id]
  | cons w l ih => exact ih _

/-- Tie both ends to the actual `nativePulses`, including the final adjoint
of the same substituted preparation. These external LowGates have no NOp slots. -/
theorem actual (R : RunLayout) (b : qs.Basis) :
    R.nativePulses.eval (MState.init (qs.ket b)) =
      (MLowGateX.unitary (LowGate.adj (substitutePrep R.run.prep))).eval
        (prefixState R (init R b) R.sched.length) :=
  congrArg (MLowGateX.unitary (LowGate.adj (substitutePrep R.run.prep))).eval (fold R.run.windows (init R b))

private theorem read_test (R : RunLayout) (c n : ℕ) (Φ : MState qs) :
    Across replayOp (fun o φ => ∀ r, Enabled o r (φ r)) (R.readoutP c n) Φ := by
  have all (p : NProg) (h : p ⊆ R.readoutP c n) (χ : MState qs) :
      Across replayOp (fun o φ => ∀ r, Enabled o r (φ r)) p χ := by
    induction p generalizing χ with
    | nil => trivial
    | cons o p ih =>
      refine ⟨fun r => ?_,ih (by intro a ha; exact h (List.mem_cons_of_mem _ ha)) _⟩
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (h List.mem_cons_self)
      rcases List.mem_append.mp hj with hg | hg
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hg; trivial
      · simp at hg; rcases hg with rfl | rfl <;> trivial
  exact all _ (List.Subset.refl _) Φ

theorem initial_on [GateSemanticsFacts qs] {b : qs.Basis} (hw : R.FixedHardware) (hp : R.Prepared S qs b) :
    Len 0 (init R (qs := qs) b) ∧ Z (ready R) (init R (qs := qs) b) := by
  have hl : Len 0 (MState.init (qs.ket b)) := by intro r hr; cases r <;> simp_all [MState.init]
  refine ⟨len_eval hl (.unitary _),prep_keep (R := { R with sched := sched31 }) hw ?_⟩
  intro t ht r
  have he : RegEncoding.bit t b = false := by
    rcases List.mem_append.mp ht with hm | hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hp.flag
      · exact (sf_toNat_eq_zero_iff _ _).mp hp.hp _ hm
    · exact (sf_toNat_eq_zero_iff _ _).mp hp.bank _ hm
  cases r
  · exact CleanClosure.ket _ he
  · exact CleanClosure.zero

theorem initial [GateSemanticsFacts qs] {b : qs.Basis} (h : R.Shape) (hp : R.Prepared S qs b) :
    Len 0 (init R (qs := qs) b) ∧ Z (ready R) (init R (qs := qs) b) :=
  initial_on (by unfold FixedHardware; rw [← h.sched]; exact h) hp

private theorem next_len (h : Len (R.rawStart i) Ψ) :
    Len (R.rawStart (i+1)) ((R.window i).pulseX.eval Ψ) := by
  have hw : writes (R.window i).pulseX = writes (R.window i).toX := by
    rw [NWindow.pulseX,NWindow.toX,writes,writes,replay_writes]
  have hl := len_eval h (R.window i).pulseX
  rw [hw,window_length,← Nat.add_assoc] at hl
  rw [rawStart_succ]; exact hl

variable [GateSemanticsFacts qs]

/-- Induction for any initializer, including M1's post-X variant. -/
theorem entrance_on (h : R.PulseLink S) (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hl : Len 0 Ψ) (hz : Z (ready R) Ψ) (i : ℕ) (hi : i ≤ R.sched.length) :
    Len (R.rawStart i) (prefixState R Ψ i) ∧ Z (ready R) (prefixState R Ψ i) := by
  induction i with
  | zero =>
    rw [show R.rawStart 0 = 0 by simp [rawStart]]
    exact ⟨hl,hz⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have e : prefixState R Ψ (i+1) = (R.window i).pulseX.eval (prefixState R Ψ i) := by
      simp only [prefixState,List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
        List.foldl_cons,List.foldl_nil]
    rw [e]
    have bound : R.sched.getD i 0 ≤ R.pool.width := (h.width hi).2.trans_eq h.fixed.pool.symm
    exact ⟨next_len a, replay_keep (R := { R with sched := sched31 }) h.geometry
      (R.sched.getD i 0) (R.offset i) bound (cycle_on h hi (d i hi) a b).2⟩

theorem entrance (h : R.Linked S) (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hl : Len 0 Ψ) (hz : Z (ready R) Ψ) (i : ℕ) (hi : i ≤ R.sched.length) :
    Len (R.rawStart i) (prefixState R Ψ i) ∧ Z (ready R) (prefixState R Ψ i) :=
  entrance_on h.pulseLink d hl hz i hi

theorem native_entrance (h : R.Linked S) (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    {b : qs.Basis} (hp : R.Prepared S qs b) (i : ℕ) (hi : i ≤ R.sched.length) :
    Len (R.rawStart i) (prefixState R (init R (qs := qs) b) i) ∧
    Z (ready R) (prefixState R (init R (qs := qs) b) i) :=
  entrance h d (initial h.shape hp).1 (initial h.shape hp).2 i hi

theorem native_safe (h : R.Linked S) (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    {b : qs.Basis} (hp : R.Prepared S qs b) : safe (qs := qs) R b := by
  have aux (n : ℕ) (hn : n ≤ R.sched.length) :
      Across NWindow.pulseX tests ((List.range n).map R.window) (init R (qs := qs) b) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.range_succ,List.map_append,across_append,fold,List.map_singleton,Across]
      obtain ⟨hl,hz⟩ := native_entrance h d hp n (by omega)
      exact ⟨ih (by omega),⟨(cycle h hn (d _ hn) hl hz).1,read_test R _ _ _⟩,trivial⟩
  exact aux _ le_rfl

end Shor.VE2.Native.Forward.Pulse

#check @Shor.VE2.Native.Forward.Pulse.native_safe
#print axioms Shor.VE2.Native.Forward.Pulse.actual
#print axioms Shor.VE2.Native.Forward.Pulse.entrance
#print axioms Shor.VE2.Native.Forward.Pulse.native_safe
