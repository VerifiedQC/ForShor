import ForShor.Extensions.VE2.LoweredWinLinked
import ForShor.Extensions.VE2.NativeCatalyst
import ForShor.Extensions.VE2.NativeReadout
import ForShor.Extensions.VE2.LoweredScratch
import ForShor.Extensions.VE2.RunX

/-! Q1 run induction. Both pulse bodies start on the *exact* gradient. The
readout uses the full schedule's feedback slots, even in a short prefix. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Slots (pattern)

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)

def compactRead (i : ℕ) : MGateX :=
  pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (Run.offset S i) (Run.addr S i).width

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

private noncomputable def rawPrefix (ψ : MState qs) (i : ℕ) : MState qs :=
  ((List.range i).map R.window).foldl (fun χ w => w.pulseX.eval χ) ψ

private theorem raw_succ (ψ : MState qs) (i : ℕ) :
    R.rawPrefix ψ (i+1) = (R.window i).pulseX.eval (R.rawPrefix ψ i) := by
  rw [rawPrefix, List.range_succ, List.map_append, List.foldl_append]
  rfl

private theorem raw_full (ψ : MState qs) : R.rawPrefix ψ R.sched.length = R.run.pulseBody.eval ψ := by
  have fold (ws : List NWindow) (χ : MState qs) :
      ws.foldl (fun v w => w.pulseX.eval v) χ =
        ((ws.map NWindow.pulseX).foldr MLowGateX.seq (.unitary LowGate.id)).eval χ := by
    induction ws generalizing χ with
    | nil => exact funext fun x => (LowerGateClass.evalL_id (χ x)).symm
    | cons w ws ih => exact ih (w.pulseX.eval χ)
  exact fold R.run.windows ψ

variable [GateSemanticsFacts qs]

private noncomputable def compactPrefix (ψ : MState qs) (i : ℕ) : MState qs :=
  runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S) i (Run.pre S false)) ψ

private theorem compact_succ (ψ : MState qs) (i : ℕ) :
    R.compactPrefix S ψ (i+1) = (R.compactRead S i).eval ((Run.pre S false i).eval (R.compactPrefix S ψ i)) := by
  have snoc (l : List MGateX) (g : MGateX) (χ : MState qs) :
      runSteps qs (l ++ [g]) χ = g.eval (runSteps qs l χ) := by
    induction l generalizing χ with
    | nil => rfl
    | cons a l ih => exact ih (a.eval χ)
  unfold compactPrefix pulseRounds
  rw [List.range_succ, List.map_append, List.map_singleton, snoc]
  rfl

/-- Local premises for the actual compact boundary. The last readout has no
successor window and needs no cleanliness statement about `S 157`. -/
structure PulseWindows (qs : QSemantics.{0}) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : Prop where
  window : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (pattern i),
    H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i
  next : ∀ i, i+1 < R.sched.length → ∀ Φ : MState qs,
    (∀ y, R.Boundary qs S i (Φ y)) → ∀ y, R.Boundary qs S (i+1) ((R.compactRead S i).eval Φ y)

variable {R S}

omit [GateSemanticsFacts qs] [MeasureClass qs] in
/-- Q1's scratch predicate on the preimage of the prepared initial state. This
includes the zero branches of `MState.init`; it asks for no work condition later. -/
theorem Prepared.pulse_entry {b : qs.Basis} (h : R.Prepared S qs b) {i : ℕ} (hi : i < R.sched.length)
    (y : Record) :
    R.Boundary qs S i (MState.init (gradState (qs := qs) R.cat b) y) := by
  by_cases hy : y = []
  · refine ⟨qs.ket b, CleanClosure.ket _ ⟨h.cat, h.scratch hi⟩, ?_⟩
    simp [MState.init, hy, Reference.ve_p8_prep qs R.cat b h.cat]
  · rw [MState.init, ite_eq_right hy]
    exact Boundary.zero R S i

/-- The prefix invariant includes the entrance state for each in-range round.
Raw and compact histories grow at different rates. -/
private theorem pulse_prefix (hE : NativeEraseBlock qs) (hw : R.PulseWindows S qs)
    (hl : R.Linked S) (ψ : MState qs) (hs : ∀ x : Record, x.length ≠ 0 → ψ x = 0)
    (hb : 0 < R.sched.length → ∀ y, R.Boundary qs S 0 (ψ y)) (i : ℕ) (hi : i ≤ R.sched.length) :
    ∃ a, Sim 0 (pattern i) a (R.rawPrefix ψ i) (R.compactPrefix S ψ i) ∧ FiberNorm 0 (pattern i) a ∧
      (i < R.sched.length → ∀ y, R.Boundary qs S i (R.compactPrefix S ψ i y)) := by
  induction i with
  | zero => exact ⟨_, Sim.init hs, FiberNorm.init 0, hb⟩
  | succ i ih =>
    obtain ⟨a, sim, norm, ready⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨H, enter, exit⟩ := hw.window i hi
    obtain ⟨a', sim', norm', h13⟩ := window_sim_boundary hE H enter exit sim norm (ready hi)
    obtain ⟨a'', sim'', norm''⟩ := readout_sim hl hi sim' norm'
    rw [raw_succ, compact_succ]
    exact ⟨a'', sim'', norm'', fun hj => hw.next i hj _ h13⟩

/-- Exact-gradient simulation of the counted raw pulse body, with the actual
assigned pulse words on both sides. -/
theorem pulse_run_sim (hE : NativeEraseBlock qs) (hw : R.PulseWindows S qs)
    (hl : R.Linked S) {b : qs.Basis} (hp : R.Prepared S qs b) :
    ∃ a, Sim 0 (pattern R.sched.length) a (R.run.pulseBody.eval (MState.init (gradState R.cat b)))
        (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S) R.sched.length (Run.pre S false))
          (MState.init (gradState R.cat b))) ∧ FiberNorm 0 (pattern R.sched.length) a := by
  have hs : ∀ x : Record, x.length ≠ 0 → MState.init (gradState (qs := qs) R.cat b) x = 0 := by
    intro x hx
    have hne : x ≠ [] := fun e => hx (by rw [e]; rfl)
    simp [MState.init, hne]
  obtain ⟨a, sim, norm, _⟩ := pulse_prefix hE hw hl _ hs (fun hi => hp.pulse_entry hi) _ le_rfl
  rw [raw_full] at sim
  exact ⟨a, sim, norm⟩

end Shor.VE2.Native.RunLayout
