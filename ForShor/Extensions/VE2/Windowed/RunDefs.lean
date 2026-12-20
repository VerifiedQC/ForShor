import ForShor.Extensions.VE2.Windowed.MeterRun
import ForShor.Extensions.VE2.Windowed.SiteCut
import ForShor.Extensions.VE2.NativeCatalyst
import ForShor.Extensions.VE2.LoweredFibers
import ForShor.Extensions.VE2.M1Recovery

namespace Shor.VE2.Native.Installed

open Shor W1 W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1

variable (P : Installed) (R : RunLayout)

/-- `pulseBody` replays feedback on the retimed readout programs. -/
def runPulses : MLowGateX :=
  let r := P.run (P.retime R)
  let g := Words.substitutePrep r.prep
  .seq (.unitary g) (.seq r.pulseBody (.unitary (LowGate.adj g)))

/-- Delete only the three inserted programs' outcomes. Old ANDs, including
guard padding, remain in the original raw clock until the second projection.
The pre/post Hadamards and the two preparation words write no bits. -/
def privateMask : List Bool :=
  (List.range R.sched.length).flatMap fun i =>
    let w := P.window (P.retime R) i
    (w.comps.zipIdx.flatMap fun (component, j) =>
      match component with
      | .native p _ => List.replicate p.numMeas (j == 1 || j == 4 || j == 9)
      | .site _ _ _ _ => []) ++ List.replicate w.readout.numMeas false

def compactDecoder : Record → Record :=
  proj 0 (Participant.Tape.mask R R.sched.length) ∘ proj 0 (P.privateMask R)

noncomputable def runState : MState Model.qs :=
  (P.runPulses R).eval (MState.init (Model.qs.ket (R.dataOne Model.qs)))

noncomputable def runLaw (S : ℕ → Setup (referencePrecision ℓe)) : ℕ → ℝ :=
  lawSel (Run.logicalOutcome S R.sched.length ∘ P.compactDecoder R) (P.runState R)

/-- Production simulation premise for one installation: construct the
actual programs, prove reachable CutTerms and AND legality at all three cuts
on synthesized input, propagate through shared steps (including retimed
guards, erase and feedback), and carry the same normalized fibers to cleanup.
Exact-gradient-only simulation does not establish this relation. -/
def RunSim : Prop :=
  ∃ amp, Sim 0 (P.privateMask R) amp (P.runState R)
      (R.nativePulses.eval (MState.init (Model.qs.ket (R.dataOne Model.qs)))) ∧
    FiberNorm 0 (P.privateMask R) amp

/-- Structural fields supplied together by LayoutNV.installed_shared_on. -/
structure RunInputs (ws : List ℕ) (S : ℕ → Setup (referencePrecision ℓe))
    (R : RunLayout) : Prop where
  hw : R.FixedHardware
  inst : R.ForInstanceOn S ws fixture
  sched : R.sched = ws
  table : ∀ i < ws.length, R.T i = Participant.table ws i
  sites : ∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id
  prep : R.Prepared S Model.qs (R.dataOne Model.qs)
  shared : R.SharedScratch S
  capacity : 27 ≤ (S 0).w.anc.width

end Shor.VE2.Native.Installed
