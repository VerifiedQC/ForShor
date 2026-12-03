import ApproxQFT.Comparison.Check
import ApproxQFT.Emit.Report

namespace ArithmeticAQFT.Comparison
open Shor Lean Submission

def checkMany (f : Frame) (ks : List Candidate) :
    List ((k : Candidate) × Except Rejection (Accepted f k)) :=
  ks.map fun k => ⟨k, check f k⟩

private def choiceJson : FourierChoice → Json
  | .exact => Json.mkObj [("strategy", "exact")]
  | .classic n => Json.mkObj [("strategy", "classic"), ("cutoff", toJson n)]
  | .directCT n => Json.mkObj [("strategy", "directCT"), ("retained", toJson n)]
  | .arithmeticCT n => Json.mkObj [("strategy", "arithmeticCT"), ("retained", toJson n)]

private def choicesJson (k : Candidate) := Json.mkObj
  [("work", choiceJson k.work), ("dataCarry", choiceJson k.dataCarry), ("scratch", choiceJson k.scratch)]

private def roleName : Role → String
  | .work => "work"
  | .dataCarry => "dataCarry"
  | .scratch => "scratch"

private def siteName : Site → String
  | .step1 => "step1"
  | .step2Enter => "step2Enter"
  | .step2Exit => "step2Exit"
  | .step4ComputeEnter => "step4ComputeEnter"
  | .step4ComputeExit => "step4ComputeExit"
  | .step4UncomputeEnter => "step4UncomputeEnter"
  | .step4UncomputeExit => "step4UncomputeExit"
  | .step5 => "step5"

def Rejection.json : Rejection → Json
  | .zeroParameter s => Json.mkObj [("kind", "zeroParameter"), ("site", toJson (siteName s)),
      ("role", toJson (roleName (siteRole s)))]
  | .shortReserve s need avail => Json.mkObj [("kind", "shortReserve"), ("site", toJson (siteName s)),
      ("role", toJson (roleName (siteRole s))), ("required", toJson need), ("available", toJson avail)]
  | .qftBudget e q => Json.mkObj [("kind", "qftBudget"), ("achieved", ratJson e), ("allowance", ratJson q)]
  | .negativeArithmetic a => Json.mkObj [("kind", "negativeArithmetic"), ("allowance", ratJson a)]
  | .arithmeticBudget e a => Json.mkObj [("kind", "arithmeticBudget"),
      ("requiredSquared", ratJson e), ("allowanceSquared", ratJson a)]
  | .totalBudget e t => Json.mkObj [("kind", "totalBudget"), ("allocated", ratJson e), ("allowance", ratJson t)]

private def commonJson (f : Frame) : Json :=
  let t := f.base.template
  let c := t.ctx
  Json.mkObj [("N", toJson c.N), ("c", toJson c.c), ("d", toJson c.data.width),
    ("eta", ratJson t.eta), ("compilerPolicy", toJson t.compilerId),
    ("upstreamCommit", toJson upstreamRevision), ("costModel", toJson resourceModelName),
    ("negation", negationMethodJson t.policy.compiler.policy.negation),
    ("permutationConvention", toJson permutationConvention),
    ("qftAllowance", ratJson f.qft), ("arithmeticAllowance", ratJson f.arithmetic),
    ("totalAllowance", ratJson f.total),
    ("layout", Json.mkObj [("data", extRegJson c.data), ("work", extRegJson c.work),
      ("scratch", extRegJson c.scratch), ("control", toJson c.ctrl), ("flag", toJson c.flag)])]

/-- Each array preserves input order. The zero-based index recovers the original sequence,
including repeated candidates or labels. Only admitted candidates have a registered report. -/
def report (f : Frame) (ks : List Candidate) : Json := Id.run do
  let mut accepted : Array Json := #[]
  let mut rejected : Array Json := #[]
  for (⟨k, verdict⟩, i) in (checkMany f ks).zipIdx do
    let fields := [("index", toJson i), ("label", toJson k.label), ("choices", choicesJson k)]
    match verdict with
    | .ok row =>
      accepted := accepted.push (Json.mkObj (fields ++ [("report", Emit.registeredReport row.registered)]))
    | .error why => rejected := rejected.push (Json.mkObj (fields ++ [("reason", why.json)]))
  return Json.mkObj [("schema", "forshor.aqft-comparison/v1"), ("common", commonJson f),
    ("accepted", Json.arr accepted), ("rejected", Json.arr rejected)]

end ArithmeticAQFT.Comparison
