import ForShor.Extensions.VE2.Windowed.RunDefs

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1

variable (P : Installed) (R : RunLayout)

def windowMask (i : ℕ) : List Bool :=
  let w := P.window (P.retime R) i
  (w.comps.zipIdx.flatMap fun (component, j) =>
    match component with
    | .native p _ => List.replicate p.numMeas (j == 1 || j == 4 || j == 9)
    | .site _ _ _ _ => []) ++ List.replicate w.readout.numMeas false

def prefixMask (i : ℕ) : List Bool :=
  (List.range i).flatMap (P.windowMask R)

def lowPulse (i : ℕ) : MLowGateX := (P.window (P.retime R) i).pulseX

def originalPulse (i : ℕ) : MLowGateX := (R.window i).pulseX

def pulseFold (pulse : ℕ → MLowGateX) (i : ℕ) : MLowGateX :=
  ((List.range i).map pulse).foldr MLowGateX.seq (.unitary LowGate.id)

noncomputable def foldInput : MState Model.qs :=
  MState.init (Model.qs.ket (R.dataOne Model.qs))

noncomputable def synthesizedEntry : MState Model.qs :=
  (MLowGateX.unitary (Words.substitutePrep R.run.prep)).eval (foldInput R)

def foldCleanup : MLowGateX :=
  .unitary (LowGate.adj (Words.substitutePrep R.run.prep))

noncomputable def lowPrefix (i : ℕ) : MState Model.qs :=
  (pulseFold (P.lowPulse R) i).eval (synthesizedEntry R)

noncomputable def originalPrefix (i : ℕ) : MState Model.qs :=
  (pulseFold (originalPulse R) i).eval (synthesizedEntry R)

def PrefixSim (i : ℕ) : Prop :=
  ∃ amp, Sim 0 (P.prefixMask R i) amp (P.lowPrefix R i) (originalPrefix R i) ∧
    FiberNorm 0 (P.prefixMask R i) amp

/-- Both inputs are reached by executing exactly the first `i` synthesized windows. -/
def WindowTransform (i : ℕ) : Prop :=
  ∀ amp, Sim 0 (P.prefixMask R i) amp (P.lowPrefix R i) (originalPrefix R i) →
    FiberNorm 0 (P.prefixMask R i) amp →
    ∃ nextAmp, Sim 0 (P.prefixMask R i ++ P.windowMask R i) nextAmp
      ((P.lowPulse R i).eval (P.lowPrefix R i))
      ((originalPulse R i).eval (originalPrefix R i)) ∧
      FiberNorm 0 (P.prefixMask R i ++ P.windowMask R i) nextAmp

end Shor.VE2.Native.Installed
