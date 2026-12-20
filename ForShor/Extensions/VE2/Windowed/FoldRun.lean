import ForShor.Extensions.VE2.Windowed.RunDefs
import ForShor.Extensions.VE2.Windowed.FoldDefs

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1

variable (P : Installed) (R : RunLayout)

theorem pulseFold_zero (pulse : ℕ → MLowGateX) (Ψ : MState Model.qs) :
    (pulseFold pulse 0).eval Ψ = Ψ := by
  exact funext fun x => LowerGateClass.evalL_id (Ψ x)

theorem pulseFold_succ (pulse : ℕ → MLowGateX) (i : ℕ) (Ψ : MState Model.qs) :
    (pulseFold pulse (i + 1)).eval Ψ = (pulse i).eval ((pulseFold pulse i).eval Ψ) := by
  have walk (xs : List ℕ) (Φ : MState Model.qs) :
      ((xs.map pulse).foldr MLowGateX.seq (.unitary LowGate.id)).eval Φ =
        xs.foldl (fun state j => (pulse j).eval state) Φ := by
    induction xs generalizing Φ with
    | nil => exact funext fun x => LowerGateClass.evalL_id (Φ x)
    | cons j xs ih => exact ih ((pulse j).eval Φ)
  unfold pulseFold
  rw [walk, walk, List.range_succ, List.foldl_append] <;> rfl

theorem prefixMask_succ (i : ℕ) :
    P.prefixMask R (i + 1) = P.prefixMask R i ++ P.windowMask R i := by
  simp [prefixMask, List.range_succ]

theorem prefixMask_full : P.prefixMask R R.sched.length = P.privateMask R := by
  rfl

theorem synthesizedEntry_support (x : Record) (hx : x.length ≠ 0) :
    synthesizedEntry R x = 0 := by
  have hne : x ≠ [] := by
    intro h
    exact hx (by simp [h])
  have hz : foldInput R x = 0 := by simp [foldInput, MState.init, hne]
  change LowerGateClass.evalL (Words.substitutePrep R.run.prep) (foldInput R x) = 0
  rw [hz, MGate.lowGate_evalL_zero_state]

theorem prefixSim_init : P.PrefixSim R 0 := by
  unfold PrefixSim lowPrefix originalPrefix
  rw [pulseFold_zero, pulseFold_zero]
  exact ⟨fun _ => 1, Sim.init (synthesizedEntry_support R), FiberNorm.init 0⟩

theorem prefixSim_step (i : ℕ) (h : P.PrefixSim R i) (step : P.WindowTransform R i) :
    P.PrefixSim R (i + 1) := by
  obtain ⟨amp, hs, hn⟩ := h
  unfold PrefixSim lowPrefix originalPrefix
  rw [prefixMask_succ, pulseFold_succ, pulseFold_succ]
  exact step amp hs hn

theorem prefixSim_fold (steps : ∀ i < R.sched.length, P.WindowTransform R i)
    (n : ℕ) (hn : n ≤ R.sched.length) : P.PrefixSim R n := by
  induction n with
  | zero => exact prefixSim_init P R
  | succ i ih =>
    have hi : i < R.sched.length := hn
    exact prefixSim_step P R i (ih (Nat.le_of_lt hi)) (steps i hi)

theorem lowPulse_full : pulseFold (P.lowPulse R) R.sched.length =
    (P.run (P.retime R)).pulseBody := by
  change pulseFold (P.lowPulse R) R.sched.length =
    (((List.range R.sched.length).map (P.window (P.retime R))).map NWindow.pulseX).foldr
      MLowGateX.seq (.unitary LowGate.id)
  rw [List.map_map] <;> rfl

theorem originalPulse_full : pulseFold (originalPulse R) R.sched.length =
    R.run.pulseBody := by
  change pulseFold (originalPulse R) R.sched.length =
    (((List.range R.sched.length).map R.window).map NWindow.pulseX).foldr
      MLowGateX.seq (.unitary LowGate.id)
  rw [List.map_map] <;> rfl

theorem runState_fold : P.runState R =
    (foldCleanup R).eval (P.lowPrefix R R.sched.length) := by
  unfold lowPrefix
  rw [lowPulse_full] <;> rfl

theorem nativePulses_fold : R.nativePulses.eval (foldInput R) =
    (foldCleanup R).eval (originalPrefix R R.sched.length) := by
  unfold originalPrefix
  rw [originalPulse_full] <;> rfl

theorem sim_foldCleanup {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState Model.qs}
    (h : Sim 0 π amp Ψ Φ) :
    Sim 0 π amp ((foldCleanup R).eval Ψ) ((foldCleanup R).eval Φ) := by
  let g := LowGate.adj (Words.substitutePrep R.run.prep)
  exact h.map (LowerGateClass.evalL g) (LowerGateClass.evalL g)
    (MGate.lowGate_evalL_zero_state g) (MGate.lowGate_evalL_zero_state g)
    (LowerGateClass.evalL_smul g) (fun _ => rfl)

theorem runSim_of_windowTransform (steps : ∀ i < R.sched.length, P.WindowTransform R i) :
    P.RunSim R := by
  obtain ⟨amp, hs, hn⟩ := prefixSim_fold P R steps R.sched.length le_rfl
  refine ⟨amp, ?_, hn⟩
  change Sim 0 (P.privateMask R) amp (P.runState R) (R.nativePulses.eval (foldInput R))
  rw [runState_fold, nativePulses_fold]
  exact sim_foldCleanup R hs

#print axioms prefixSim_fold
#print axioms runSim_of_windowTransform

end Shor.VE2.Native.Installed
