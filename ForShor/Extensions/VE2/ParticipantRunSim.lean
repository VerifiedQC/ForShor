import ForShor.Extensions.VE2.ParticipantReadout
import ForShor.Extensions.VE2.LoweredRunSim

/-! # W04 · full-run pulse simulation on the executed schedule

Port of `LoweredRunSim` from fixed `R.Linked S` / `Slots.pattern` to
`R.LinkedOn S ws` / the schedule's own `Participant.Tape.mask`.  The raw
window pulse body and the compact pulse rounds agree for the whole run,
including the actual ordered widths. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Participant.Tape
open Shor.VE2.Native.Participant.Pulse

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)

private noncomputable def rawPrefixOn {qs : QSemantics} [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (ψ : MState qs) (i : ℕ) : MState qs :=
  ((List.range i).map R.window).foldl (fun χ w => w.pulseX.eval χ) ψ

private theorem raw_succ_on {qs : QSemantics} [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (ψ : MState qs) (i : ℕ) :
    R.rawPrefixOn ψ (i + 1) = (R.window i).pulseX.eval (R.rawPrefixOn ψ i) := by
  rw [rawPrefixOn, List.range_succ, List.map_append, List.foldl_append]
  rfl

private theorem raw_full_on {qs : QSemantics} [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (ψ : MState qs) :
    R.rawPrefixOn ψ R.sched.length = R.run.pulseBody.eval ψ := by
  have fold (ws : List NWindow) (χ : MState qs) :
      ws.foldl (fun v w => w.pulseX.eval v) χ =
        ((ws.map NWindow.pulseX).foldr MLowGateX.seq (.unitary LowGate.id)).eval χ := by
    induction ws generalizing χ with
    | nil => exact funext fun x => (LowerGateClass.evalL_id (χ x)).symm
    | cons w ws ih => exact ih (w.pulseX.eval χ)
  exact fold R.run.windows ψ

private noncomputable def compactPrefixOn {qs : QSemantics} [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (ψ : MState qs) (i : ℕ) : MState qs :=
  runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S) i (Run.pre S false)) ψ

private theorem compact_succ_on {qs : QSemantics} [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (ψ : MState qs) (i : ℕ) :
    R.compactPrefixOn S ψ (i + 1) =
      (R.compactRead S i).eval ((Run.pre S false i).eval (R.compactPrefixOn S ψ i)) := by
  have snoc (l : List MGateX) (g : MGateX) (χ : MState qs) :
      runSteps qs (l ++ [g]) χ = g.eval (runSteps qs l χ) := by
    induction l generalizing χ with
    | nil => rfl
    | cons a l ih => exact ih (a.eval χ)
  unfold compactPrefixOn pulseRounds
  rw [List.range_succ, List.map_append, List.map_singleton, snoc]
  rfl

/-- Local premises for the compact boundary on the executed schedule. -/
structure PulseWindowsOn (qs : QSemantics.{0}) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : Prop where
  window : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (mask R i),
    H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i
  next : ∀ i, i + 1 < R.sched.length → ∀ Φ : MState qs,
    (∀ y, R.Boundary qs S i (Φ y)) → ∀ y, R.Boundary qs S (i + 1) ((R.compactRead S i).eval Φ y)

variable {R S}

/-- The prefix invariant on the executed schedule's own mask. -/
private theorem pulse_prefix_on {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (hE : NativeEraseBlock qs) (hw : R.PulseWindowsOn S qs) (hF : EraseFits R)
    {ws : List ℕ} (hl : R.LinkedOn S ws) (ψ : MState qs)
    (hs : ∀ x : Record, x.length ≠ 0 → ψ x = 0)
    (hb : 0 < R.sched.length → ∀ y, R.Boundary qs S 0 (ψ y)) (i : ℕ)
    (hi : i ≤ R.sched.length) :
    ∃ a, Sim 0 (mask R i) a (R.rawPrefixOn ψ i) (R.compactPrefixOn S ψ i) ∧
      FiberNorm 0 (mask R i) a ∧
      (i < R.sched.length → ∀ y, R.Boundary qs S i (R.compactPrefixOn S ψ i y)) := by
  induction i with
  | zero => exact ⟨_, Sim.init hs, FiberNorm.init 0, hb⟩
  | succ i ih =>
    obtain ⟨a, sim, norm, ready⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨H, enter, exit⟩ := hw.window i hi
    obtain ⟨a', sim', norm', h13⟩ := window_sim_boundary hE H enter exit sim norm (ready hi)
    obtain ⟨a'', sim'', norm''⟩ := readout_sim_on hl hF hi sim' norm'
    rw [raw_succ_on, compact_succ_on]
    exact ⟨a'', sim'', norm'', fun hj => hw.next i hj _ h13⟩

/-- Exact-gradient full-run simulation on the executed schedule. -/
theorem pulse_run_sim_on {qs : QSemantics.{0}} [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (hE : NativeEraseBlock qs) (hw : R.PulseWindowsOn S qs) (hF : EraseFits R)
    {ws : List ℕ} (hl : R.LinkedOn S ws) {b : qs.Basis} (hp : R.Prepared S qs b) :
    ∃ a, Sim 0 (mask R R.sched.length) a
        (R.run.pulseBody.eval (MState.init (gradState R.cat b)))
        (runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S)
          R.sched.length (Run.pre S false)) (MState.init (gradState R.cat b))) ∧
      FiberNorm 0 (mask R R.sched.length) a := by
  have hs : ∀ x : Record, x.length ≠ 0 → MState.init (gradState (qs := qs) R.cat b) x = 0 := by
    intro x hx
    have hne : x ≠ [] := fun e => hx (by rw [e]; rfl)
    simp [MState.init, hne]
  obtain ⟨a, sim, norm, _⟩ := pulse_prefix_on hE hw hF hl _ hs
    (fun hi => hp.pulse_entry hi) _ le_rfl
  rw [raw_full_on] at sim
  exact ⟨a, sim, norm⟩

end Shor.VE2.Native.RunLayout