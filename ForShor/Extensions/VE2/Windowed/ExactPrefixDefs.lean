import ForShor.Extensions.VE2.Windowed.TVDefs
import ForShor.Extensions.VE2.Windowed.ComponentRun
import ForShor.Extensions.VE2.Windowed.FoldRun

namespace Shor.VE2.Native.Installed
open Shor W1
noncomputable section

variable (P : Installed) (R : RunLayout) (i : ℕ)

def exactSeed := R.run.prep.toX.eval (tvInput R)

def exactLowPrefix := (pulseFold (P.lowPulse R) i).eval (exactSeed R)

def exactRefPrefix := (pulseFold (originalPulse R) i).eval (exactSeed R)

def ExactPrefixSim : Prop :=
  NormalizedSim (P.prefixMask R i) (P.exactLowPrefix R i) (exactRefPrefix R i)

def exactRawAt (j : ℕ) :=
  componentEntry (P.window (P.retime R) i) j (P.exactLowPrefix R i)

def exactRefAt (j : ℕ) := componentEntry (R.window i) j (exactRefPrefix R i)

def ExactComponentSim (j : ℕ) : Prop :=
  NormalizedSim (P.componentMask R i j) (P.exactRawAt R i j) (exactRefAt R i j)

def ExactCuts : Prop :=
  ∀ {j p g}, CutAt P R i j p g → CutTerms p g (exactRefAt R i j)

def ExactShared : Prop :=
  ∀ {j : ℕ} {p q : NProg} {a b : Finset ℕ},
    (P.window (P.retime R) i).comps[j]? = some (.native p a) →
    (R.window i).comps[j]? = some (.native q b) →
    P.ExactComponentSim R i j →
    NormalizedSim (P.componentMask R i j ++ List.replicate p.numMeas false)
      (p.toX.eval (P.exactRawAt R i j)) (q.toX.eval (exactRefAt R i j))

def ExactReplay : Prop :=
  let w := P.window (P.retime R) i
  let v := R.window i
  let mask := P.componentMask R i w.comps.length
  let low := w.bodyX.eval (P.exactLowPrefix R i)
  let ref := v.bodyX.eval (exactRefPrefix R i)
  NormalizedSim mask low ref →
    NormalizedSim (mask ++ List.replicate w.readout.numMeas false)
      ((Words.replay w.readout).eval low) ((Words.replay v.readout).eval ref)

end
end Shor.VE2.Native.Installed
