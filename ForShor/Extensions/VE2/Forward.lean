import ForShor.Extensions.VE2.LoweredPure
import ForShor.ShorVerification.Implementation.Readout.Proofs.LocalityProj

/-! Forward temporary ANDs. `OK` checks the actual measured input of every
enabled compute. It does not replace `AndOK` (coherent adjoint correctness).
`Plan` is a sufficient, conservative wire test, independent of record values. -/

open Shor Shor.VE2.Native

namespace Shor.VE2.Native.Forward

def Separate (a b t : ℕ) : Prop := a ≠ b ∧ a ≠ t ∧ b ≠ t

variable {qs : QSemantics} [RegEncoding qs.Basis]

def ZeroAt (t : ℕ) (φ : qs.State) : Prop :=
  CleanClosure (fun b => RegEncoding.bit t b = false) φ

def Clean (S : Finset ℕ) (Ψ : MState qs) : Prop := ∀ t ∈ S, ∀ r, ZeroAt t (Ψ r)

def Enabled : NOp → Record → qs.State → Prop
  | .and a b t _ _, _, φ => Separate a b t ∧ ZeroAt t φ
  | .When f o, r, φ => f r = true → Enabled o r φ
  | _, _, _ => True

variable [LowerGateClass qs] [MeasureClass qs]

def OK : NProg → MState qs → Prop
  | [], _ => True
  | o :: p, Ψ => (∀ r, Enabled o r (Ψ r)) ∧ OK p (o.toX.eval Ψ)

theorem eval_append (p q : NProg) (Ψ : MState qs) :
    (NProg.toX (p ++ q)).eval Ψ = q.toX.eval (p.toX.eval Ψ) := by
  induction p generalizing Ψ with
  | nil => simp [NProg.toX, MLowGateX.eval, LowerGateClass.evalL_id]
  | cons o p ih => exact ih (o.toX.eval Ψ)

theorem append (p q : NProg) (Ψ : MState qs) :
    OK (p ++ q) Ψ ↔ OK p Ψ ∧ OK q (p.toX.eval Ψ) := by
  induction p generalizing Ψ with
  | nil => simp [OK, NProg.toX, MLowGateX.eval, LowerGateClass.evalL_id]
  | cons o p ih =>
    rw [List.cons_append, OK, OK, ih, ← and_assoc]
    rfl

/-- Exact prefix characterization, also for non-pure programs and nested guards. -/
theorem prefixes (p : NProg) (Ψ : MState qs) : OK p Ψ ↔
    ∀ (a b : NProg) (o : NOp), p = a ++ o :: b → ∀ r, Enabled o r (a.toX.eval Ψ r) := by
  constructor
  · rintro hp a b o rfl
    exact ((append a (o :: b) Ψ).mp hp).2.1
  · induction p generalizing Ψ with
    | nil => exact fun _ => trivial
    | cons o p ih =>
      intro h
      refine ⟨?_, ih _ ?_⟩
      · simpa [NProg.toX, MLowGateX.eval, LowerGateClass.evalL_id] using h [] p o rfl
      · intro a b u he
        exact h (o :: a) b u (by rw [he]; rfl)

/- The wire checker forgets every mentioned bit, even a control. Only a
measurement reset can independently re-establish a known zero. In particular
an adjoint with a target aliasing a correction wire is not a reset witness. -/
def need : NOp → Finset ℕ → Bool
  | .and a b t _ _, S => decide (a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ t ∈ S)
  | .When _ o, S => need o S
  | _, _ => true

def resets : NOp → Finset ℕ
  | .andAdj a b t _ _ => if a ≠ t ∧ b ≠ t then {t} else ∅
  | .meas t => {t}
  | .When _ o => resets o
  | _ => ∅

def advance (S : Finset ℕ) (o : NOp) := (S \ o.qubits.toFinset) ∪ resets o

def post (p : NProg) (S : Finset ℕ) := p.foldl advance S

def Plan : NProg → Finset ℕ → Bool
  | [], _ => true
  | o :: p, S => need o S && Plan p (advance S o)

theorem plan_append (p q : NProg) (S : Finset ℕ) :
    Plan (p ++ q) S = (Plan p S && Plan q (post p S)) := by
  induction p generalizing S with
  | nil => simp [Plan, post]
  | cons o p ih => simp only [List.cons_append, Plan, ih, post, List.foldl_cons, Bool.and_assoc]

theorem plan_when (f : Record → Bool) (p : NProg) (S : Finset ℕ) :
    Plan (NProg.when f p) S = Plan p S := by
  induction p generalizing S with
  | nil => rfl
  | cons o p ih =>
    change (need o S && Plan (NProg.when f p) (advance S o)) = _
    rw [ih, Plan]

private def Free (q : ℕ) : LowGate → Prop
  | .id | .Phase .. => True
  | .H t | .X t | .CNOT _ t | .Toffoli _ _ t => q ≠ t
  | .seq g h => Free q g ∧ Free q h
  | _ => False

omit [MeasureClass qs] in
private theorem lowFree (q : ℕ) (g : LowGate) (hg : Free q g) {φ : qs.State} (h : ZeroAt q φ) :
    ZeroAt q (LowerGateClass.evalL g φ) := by
  induction g generalizing φ with
  | seq g k ih ik => rw [LowerGateClass.evalL_seq]; exact ik hg.2 (ih hg.1 h)
  | id => rwa [LowerGateClass.evalL_id]
  | _ =>
    try exact False.elim hg
    all_goals
      unfold ZeroAt at *
      induction h with
      | zero => rw [MGate.lowGate_evalL_zero_state]; exact .zero
      | add _ _ ih₁ ih₂ => rw [LowerGateClass.evalL_add]; exact .add ih₁ ih₂
      | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact .smul a ih
      | ket b hb =>
        first
        | rw [evalL_X_flip]; exact .ket _ ((bit_flipB_ne hg b).trans hb)
        | rw [LowerGateClass.evalL_CNOT_ket]; exact .ket _ ((Readout.bit_cnotBasis_of_ne hg b).trans hb)
        | rw [LowerGateClass.evalL_Toffoli_ket]; exact .ket _ ((Readout.bit_toffoliBasis_of_ne hg b).trans hb)
        | rw [evalL_Phase_ket']; exact .smul _ (.ket _ hb)
        | rw [LowerGateClass.evalL_H_ket]
          exact .smul _ (.add (.ket _ ((bit_writeNat_qubitReg_ne hg _ b).trans hb))
            (.smul _ (.ket _ ((bit_writeNat_qubitReg_ne hg _ b).trans hb))))

private theorem reset_zero (q : ℕ) (o : Bool) (φ : qs.State) : ZeroAt q (measureResetBranchL q o φ) := by
  refine qs.state_induction (fun ψ => ZeroAt q (measureResetBranchL q o ψ)) ?_ ?_ ?_ ?_ φ
  · rw [measureResetBranchL_zero]; exact .zero
  · intro ψ χ h k; rw [measureResetBranchL_add]; exact .add h k
  · intro a ψ h; rw [measureResetBranchL_smul]; exact .smul _ h
  · intro b
    unfold measureResetBranchL
    rw [Readout.measProj_qubitReg_ket, Readout.measProj_qubitReg_ket]
    cases o <;> cases hb : RegEncoding.bit q b <;>
      simp [evalL_X_flip]
    all_goals first | exact CleanClosure.zero | exact CleanClosure.ket _ (by simp [hb])

private theorem project_zero (q t : ℕ) (o : Bool) {φ : qs.State} (h : ZeroAt q φ) :
    ZeroAt q (measureResetBranchL t o φ) := by
  by_cases he : q = t
  · subst t; exact reset_zero _ _ _
  have hp : ∀ j, ZeroAt q (MeasureClass.measProj (qubitReg t) j φ) := by
    intro j
    unfold ZeroAt at *
    induction h with
    | zero => rw [map_zero]; exact .zero
    | add _ _ ih₁ ih₂ => rw [map_add]; exact .add ih₁ ih₂
    | smul a _ ih => rw [map_smul]; exact .smul a ih
    | ket b hb => rw [MeasureClass.measProj_ket]; split <;> first | exact .ket _ hb | exact .zero
  cases o
  · exact hp 0
  · exact lowFree q (.X t) he (hp 1)

private def Keeps (q : ℕ) : MLowGateX → Prop
  | .unitary g => Free q g
  | .ffLow f => ∀ r, Free q (f r)
  | .seq g h => Keeps q g ∧ Keeps q h
  | _ => True

private def Clears (q : ℕ) : MLowGateX → Prop
  | .measureReset t => q = t
  | .seq g h => Clears q h ∨ (Clears q g ∧ Keeps q h)
  | _ => False

private theorem guard_keeps (f : Record → Bool) (q : ℕ) (g : MLowGateX) (h : Keeps q g) :
    Keeps q (guard f g) := by
  induction g with
  | seq _ _ ih ik => exact ⟨ih h.1, ik h.2⟩
  | measureReset => trivial
  | unitary => intro r; dsimp only; split <;> first | exact h | trivial
  | ffLow => intro r; dsimp only; split <;> first | exact h r | trivial
  | ffPhase => intro r; dsimp only; split <;> trivial

private theorem guard_clears (f : Record → Bool) (q : ℕ) (g : MLowGateX) (h : Clears q g) :
    Clears q (guard f g) := by
  induction g with
  | seq _ _ ih ik =>
    rcases h with h | ⟨hg, hh⟩
    · exact Or.inl (ik h)
    · exact Or.inr ⟨ih hg, guard_keeps _ _ _ hh⟩
  | measureReset => exact h
  | _ => exact False.elim h

private theorem kept (q : ℕ) (g : MLowGateX) (hg : Keeps q g) {Ψ : MState qs}
    (h : ∀ r, ZeroAt q (Ψ r)) : ∀ r, ZeroAt q (g.eval Ψ r) := by
  induction g generalizing Ψ with
  | seq _ _ ih ik => exact ik hg.2 (ih hg.1 h)
  | unitary g => exact fun r => lowFree _ g hg (h r)
  | ffLow f => exact fun r => lowFree _ (f r) (hg r) (h r)
  | ffPhase t j => exact fun r => lowFree _ (.Phase t (ffAngle j r)) trivial (h r)
  | measureReset t =>
    intro r
    simp only [MLowGateX.eval]
    split
    · exact CleanClosure.zero
    · exact project_zero _ _ _ (h _)

private theorem cleared (q : ℕ) (g : MLowGateX) (hg : Clears q g) (Ψ : MState qs) :
    ∀ r, ZeroAt q (g.eval Ψ r) := by
  induction g generalizing Ψ with
  | seq _ _ ih ik =>
    rcases hg with h | ⟨h, h'⟩
    · exact ik h _
    · exact kept _ _ h' (ih h Ψ)
  | measureReset t =>
    change q = t at hg
    subst t
    intro r
    simp only [MLowGateX.eval]
    split
    · exact CleanClosure.zero
    · exact reset_zero _ _ _
  | _ => exact False.elim hg

private theorem off (q : ℕ) (o : NOp) (h : q ∉ o.qubits) : Keeps q o.toX := by
  have xx : ∀ v t, q ≠ t → Free q (xIf v t) := by
    intro v t ht; cases v <;> first | exact ht | trivial
  induction o with
  | When f o ih => exact guard_keeps _ _ _ (ih h)
  | and a b t v w =>
    simp [NOp.qubits] at h
    exact ⟨xx _ _ h.1, xx _ _ h.2.1, h.2.2, xx _ _ h.2.1, xx _ _ h.1⟩
  | andAdj a b t v w =>
    simp [NOp.qubits] at h
    refine ⟨h.2.2, trivial, fun r => ?_⟩
    dsimp only
    split
    · exact ⟨xx _ _ h.1, xx _ _ h.2.1, ⟨trivial, trivial, h.2.1, trivial, h.2.1⟩,
        xx _ _ h.2.1, xx _ _ h.1⟩
    · trivial
  | ffz f a b =>
    simp [NOp.qubits] at h
    intro r; dsimp only; split
    · exact ⟨trivial, trivial, h.2, trivial, h.2⟩
    · trivial
  | ffrot => intro r; dsimp only; split <;> trivial
  | _ =>
    simp [NOp.qubits, NOp.toX, Keeps, Free, czL] at *
    all_goals tauto

private theorem reset (q : ℕ) (o : NOp) (h : q ∈ resets o) : Clears q o.toX := by
  induction o with
  | When f o ih => exact guard_clears _ _ _ (ih h)
  | meas t => exact Finset.mem_singleton.mp h
  | andAdj a b t v w =>
    simp only [resets] at h
    split at h
    · rename_i hd
      have e := Finset.mem_singleton.mp h
      subst q
      refine Or.inl (Or.inr ⟨rfl, fun r => ?_⟩)
      have xx : ∀ u x, x ≠ t → Free t (xIf u x) := by
        intro u x hx; cases u <;> first | exact hx.symm | trivial
      dsimp only
      split
      · exact ⟨xx _ _ hd.1, xx _ _ hd.2, ⟨trivial, trivial, hd.2.symm, trivial, hd.2.symm⟩,
          xx _ _ hd.2, xx _ _ hd.1⟩
      · trivial
    · simp at h
  | _ => simp [resets] at h

theorem advance_clean {S : Finset ℕ} {Ψ : MState qs} (h : Clean S Ψ) (o : NOp) :
    Clean (advance S o) (o.toX.eval Ψ) := by
  intro q hq
  simp only [advance, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hq
  rcases hq with ⟨hs, ho⟩ | hr
  · exact kept _ _ (off _ _ ho) (h _ hs)
  · exact cleared _ _ (reset _ _ hr) Ψ

omit [LowerGateClass qs] [MeasureClass qs] in
theorem need_enabled {S : Finset ℕ} {Ψ : MState qs} (h : Clean S Ψ) (o : NOp) (hn : need o S = true) :
    ∀ r, Enabled o r (Ψ r) := by
  induction o with
  | When f o ih => exact fun r _ => ih hn r
  | and a b t v w =>
    simp only [need, decide_eq_true_eq] at hn
    exact fun r => ⟨⟨hn.1, hn.2.1, hn.2.2.1⟩, h _ hn.2.2.2 r⟩
  | _ => exact fun _ => trivial

/-- A static certificate checks every measured prefix; no purity, length,
guard stability, or AND-adjoint hypothesis is used here. -/
theorem sound (p : NProg) {S : Finset ℕ} {Ψ : MState qs} (hp : Plan p S = true) (h : Clean S Ψ) :
    OK p Ψ ∧ Clean (post p S) (p.toX.eval Ψ) := by
  induction p generalizing S Ψ with
  | nil => simpa [OK, NProg.toX, post, MLowGateX.eval, LowerGateClass.evalL_id] using h
  | cons o p ih =>
    obtain ⟨ho, ht⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨hok, hc⟩ := ih ht (advance_clean h o)
    exact ⟨⟨need_enabled h o ho, hok⟩, hc⟩

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.sound
