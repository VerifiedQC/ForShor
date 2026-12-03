import ApproxQFT.Submission.Fixtures
import ApproxQFT.Proofs.CoreSummary
import ApproxQFT.Emit.GateTree
import ApproxQFT.Tests.EmissionReference

namespace ArithmeticAQFT.Emit
open Shor Lean Submission Submission.Fixtures

private def choiceJson : FourierChoice → Json
  | .exact => Json.mkObj [("strategy", "exact")]
  | .classic m => Json.mkObj [("strategy", "classic"), ("cutoff", toJson m)]
  | .directCT t => Json.mkObj [("strategy", "directCT"), ("retained", toJson t)]
  | .arithmeticCT t => Json.mkObj [("strategy", "arithmeticCT"), ("retained", toJson t)]

private def privateBits (p : PhaseProductLowerer) (r : ExtReg) : FourierChoice → List ℕ
  | .exact => exactReserve p r
  | .arithmeticCT t => tableReserve p t r
  | _ => []

private def roleEntry (t : Template) (r : Role) (s : Site) : Json :=
  let view := siteRegister t.ctx s
  let choice := t.policy.choice r
  Json.mkObj [("choice", choiceJson choice), ("width", toJson (roleWidth t.ctx r)),
    ("relativeStateNormBoundPerCall", ratJson (t.policy.roleBound t.ctx r)),
    ("callsPerCore", toJson (coreSites.filter (fun i => siteRole i == r)).length),
    ("privateWires", toJson (privateBits t.policy.compiler view choice))]

private def resourceFields (s : SignedPhaseSummary) : List (String × Json) :=
  let bins := s.frequency.toList.filter (fun p => p.2 != 0)
  [("primitiveCounts", gateResourcesJson s.resources), ("totalGates", toJson s.resources.totalGates),
   ("phaseOccurrences", toJson (bins.map Prod.snd).sum), ("distinctAngles", toJson bins.length),
   ("signedAngleHistogram", toJson (bins.map fun (θ,n) =>
     Json.mkObj [("angle", angleJson θ), ("multiplicity", toJson n)]))]

private def spaceJson (a : ArithmeticPolicy) (c : ArithmeticContext) (transient : ℕ) : Json :=
  let reserve := c.data.reserve.width + c.work.reserve.width + c.scratch.reserve.width
  let priv := (coreSites.map fun s =>
    (privateBits a.compiler (siteRegister c s) (a.choice (siteRole s))).length).foldl max 0
  let allocated := coreAllocated c
  Json.mkObj [("activeIncludingControlFlag", toJson (allocated - reserve)),
    ("allocatedReserve", toJson reserve), ("privateReservePeak", toJson priv),
    ("allocated", toJson allocated), ("transient", toJson transient), ("peak", toJson (allocated + transient))]

/-- A small Fourier view drawn from the same policy, register and site as the emitted core. -/
private def fixtureFourierCircuit (s : Site) (choice : FourierChoice) : LowGate :=
  let r := siteRegister ValidCoreChecks.ctx s
  choice.circuit ValidCoreChecks.lowerer r (by cases s <;> exact ⟨by decide +kernel⟩)

inductive Fixture | mixed | exact

def Fixture.name : Fixture → String
  | .mixed => "mixed-n3"
  | .exact => "exact-n3"

def Fixture.registered : Fixture → Registered
  | .mixed => mixedFixture
  | .exact => exactFixture

/-- Executable full-core report for any admitted registration and physical layout. -/
def registeredReport (f : Registered) (withIR : Bool := false) : Json := Id.run do
  let t := f.template
  let c := t.ctx
  let a := t.policy
  let exactPolicy := ArithmeticPolicy.baseline a.compiler
  let overhead := CoreSummary.overhead a.compiler.policy c
  let qftResources := CoreSummary.qft a c
  let selected := qftResources.seq overhead
  let exactQft := CoreSummary.qft exactPolicy c
  let baseline := exactQft.seq overhead
  let qft := coreQFTBudget a c
  let arithSquared := 3200 * t.eta
  let fields := [("schema", Json.str "forshor.aqft/v1"),
    ("certificateRevision", Json.str "task9-admission-v1"),
    ("upstreamCommit", toJson upstreamRevision),
    ("compilerPolicy", toJson t.compilerId),
    ("costModel", toJson resourceModelName),
    ("permutationConvention", toJson permutationConvention),
    ("negation", negationMethodJson a.compiler.policy.negation),
    ("N", toJson c.N), ("d", toJson c.data.width), ("c", toJson c.c),
    ("eta", ratJson t.eta), ("workExtraBits", toJson (c.work.width - c.data.width)),
    ("layout", Json.mkObj [("data", extRegJson c.data), ("work", extRegJson c.work),
      ("scratch", extRegJson c.scratch), ("control", toJson c.ctrl), ("flag", toJson c.flag)]),
    ("roles", Json.mkObj [("work", roleEntry t .work .step1),
      ("dataCarry", roleEntry t .dataCarry .step2Enter), ("scratch", roleEntry t .scratch .step4ComputeEnter)]),
    ("errors", Json.mkObj [("qftRelativeStateNormBoundPerCore", ratJson qft),
      ("qftRelativeStateNormAllowancePerCore", ratJson t.qftAllowance),
      ("arithmeticRelativeStateNormBoundSquared", ratJson arithSquared),
      ("arithmeticRelativeStateNormAllowancePerCore", ratJson t.arithmeticAllowance),
      ("totalRelativeStateNormAllowancePerCore", ratJson t.coreAllowance)]),
    ("qftSubtotal", Json.mkObj (resourceFields qftResources)),
    ("nonQftOverhead", Json.mkObj (resourceFields overhead)),
    ("samePolicyExactBaseline", Json.mkObj (resourceFields baseline ++
      [("qftSubtotal", Json.mkObj (resourceFields exactQft)),
       ("space", spaceJson exactPolicy c baseline.resources.cleanAnc)])),
    ("space", spaceJson a c selected.resources.cleanAnc)] ++ resourceFields selected
  if withIR then
    return Json.mkObj (fields ++ [("coreIR", circuitJson f.circuit)])
  return Json.mkObj fields

/-- Named IR fixtures attach each role's forward view for an independent subtotal census. -/
def report (fixture : Fixture) (withIR : Bool) : Json :=
  let f := fixture.registered
  let base := (registeredReport f withIR).setObjVal! "fixture" (toJson fixture.name)
  if withIR then
    let checked := base.setObjVal! "coreReferenceInstructions" (toJson f.circuit.referenceInstructions)
    let view (s : Site) := circuitJson (fixtureFourierCircuit s (f.template.policy.choice (siteRole s)))
    let work := checked.setObjVal! "workForwardIR" (view .step1)
    let carry := work.setObjVal! "dataCarryForwardIR" (view .step2Enter)
    carry.setObjVal! "scratchForwardIR" (view .step4ComputeEnter)
  else base

end ArithmeticAQFT.Emit
