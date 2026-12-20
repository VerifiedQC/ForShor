import ForShor.Extensions.VE2.Windowed.ExactPrefixDefs
import ForShor.Extensions.VE2.Windowed.History
import ForShor.Extensions.VE2.Windowed.MaskRead
import ForShor.Extensions.VE2.Windowed.MaskJoin
import ForShor.Extensions.VE2.LoweredPureOps

namespace Shor.VE2.Native.Installed
open Shor W1

def ReadsTogether (π : List Bool) (f g : Record → Bool) : Prop :=
  ∀ (τ : List Bool) (x : Record), x.length = (π ++ τ).length →
    f x = g (proj 0 (π ++ τ) x)

inductive SharedOp (π : List Bool) : NOp → NOp → Prop where
  | plain (o : NOp) (h : o.Pure) : SharedOp π o o
  | reset (q : ℕ) : SharedOp π (.meas q) (.meas q)
  | controlled {f g} (r : ReadsTogether π f g) (o : NOp) (h : o.Pure) :
      SharedOp π (.When f o) (.When g o)
  | phase {f g} (r : ReadsTogether π f g) (a b : ℕ) :
      SharedOp π (.ffz f a b) (.ffz g a b)

def SharedRun (π : List Bool) (Ψ Φ : MState Model.qs) (p q : NProg) : Prop :=
  NormalizedSim (π ++ List.replicate p.numMeas false) (p.toX.eval Ψ) (q.toX.eval Φ)

variable {π : List Bool} {Ψ Φ : MState Model.qs}

theorem NormalizedSim.sharedUnitary (h : NormalizedSim π Ψ Φ) (g : LowGate) :
    NormalizedSim π ((MLowGateX.unitary g).eval Ψ) ((MLowGateX.unitary g).eval Φ) := by
  obtain ⟨amp, s, n⟩ := h
  exact ⟨amp, Sim.map s (LowerGateClass.evalL g) (LowerGateClass.evalL g)
    (MGate.lowGate_evalL_zero_state g) (MGate.lowGate_evalL_zero_state g)
    (LowerGateClass.evalL_smul g) (fun _ => rfl), n⟩

theorem NormalizedSim.sharedReset (h : NormalizedSim π Ψ Φ) (q : ℕ) :
    NormalizedSim (π ++ [false]) ((MLowGateX.measureReset q).eval Ψ)
      ((MLowGateX.measureReset q).eval Φ) := by
  obtain ⟨_, s, n⟩ := h
  exact ⟨_, s.measureLowLow n q⟩

end Shor.VE2.Native.Installed
