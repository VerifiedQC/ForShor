import ForShor.Extensions.VE2.Windowed.FoldDefs

namespace Shor.VE2.Native.Installed

open Shor W1
noncomputable section

def NormalizedSim (π : List Bool) (Ψ Φ : MState Model.qs) : Prop :=
  ∃ amp, Sim 0 π amp Ψ Φ ∧ FiberNorm 0 π amp

/-- Stop before component j, after executing the window's opening Hadamards. -/
def componentEntry (w : NWindow) (j : ℕ) (Ψ : MState Model.qs) : MState Model.qs :=
  (((w.comps.take j).map NComp.toX).foldr MLowGateX.seq (.unitary LowGate.id)).eval
    (w.pre.toX.eval Ψ)

variable (P : Installed) (R : RunLayout) (i : ℕ)

def rawEntry (j : ℕ) :=
  componentEntry (P.window (P.retime R) i) j (P.lowPrefix R i)

def referenceEntry (j : ℕ) :=
  componentEntry (R.window i) j (originalPrefix R i)

def componentMask (j : ℕ) : List Bool :=
  let w := P.window (P.retime R) i
  P.prefixMask R i ++ ((w.comps.take j).zipIdx.flatMap fun (component, k) =>
    match component with
    | .native p _ => List.replicate p.numMeas (k == 1 || k == 4 || k == 9)
    | .site _ _ _ _ => [])

def ComponentSim (j : ℕ) : Prop :=
  NormalizedSim (P.componentMask R i j) (P.rawEntry R i j) (referenceEntry R i j)

def ComponentCuts : Prop :=
  ∀ {j p g}, CutAt P R i j p g → CutTerms p g (referenceEntry R i j)

/-- Both components must be native. Their controls may use different clocks. -/
def SharedComponents : Prop :=
  ∀ (j : ℕ) (p q : NProg) (a b : Finset ℕ),
    (P.window (P.retime R) i).comps[j]? = some (.native p a) →
    (R.window i).comps[j]? = some (.native q b) →
    P.ComponentSim R i j →
    NormalizedSim (P.componentMask R i j ++ List.replicate p.numMeas false)
      (p.toX.eval (P.rawEntry R i j)) (q.toX.eval (referenceEntry R i j))

/-- Replay starts after the closing work Hadamards on each actual body. -/
def ReplayStep : Prop :=
  let w := P.window (P.retime R) i
  let v := R.window i
  let π := P.componentMask R i w.comps.length
  let Ψ := w.bodyX.eval (P.lowPrefix R i)
  let Φ := v.bodyX.eval (originalPrefix R i)
  NormalizedSim π Ψ Φ →
    NormalizedSim (π ++ List.replicate w.readout.numMeas false)
      ((Words.replay w.readout).eval Ψ) ((Words.replay v.readout).eval Φ)

end
end Shor.VE2.Native.Installed
