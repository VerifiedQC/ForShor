import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDocTests
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKickTests
import ForShor.Emit.Tests.Common

/-!
# Cells: the tree's J5 + driver (lane B, build 20), on P-AF21 run 1's toy context

* `treeDriverDoc`'s `shave_readout_round` = `j5AqftTreeCoreR` token for token. Drivers: `Tests.drivers` (every role,
  every choice, `arithmeticCT` included). Trees: a leafy tree and a mixed one.
* All exact: the tree's J5 core `j5TreeCore`. With bands: the banded core equals the driver core where the toy's
  2-wide registers make every cut exact.
* The printed round returns to the live set.
* Negative control: the tree is really routed. On the leafy tree the tree's driver round differs from the policy's
  `j5AqftCoreR`, and the policy's driver document differs from the tree core.
-/

namespace Hybrid.J5Aqft.TreeTests

open Shor Hybrid.J5Aqft Shor.QubitCount Shor.AFSym.Driver Shor.AFSym.Driver.Tests

def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]
def tMixed : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]

theorem hwT (t : ShorLoweringTree) : (PhaseProductLowerer.ofTreeShaved sf_P0 t).GateWorkspaceOK sf_ctx.coreGate :=
  sf_hw0

/-- The toy environment at a policy `P` (its products' dispatch). -/
def envP (P : ShorLoweringPolicy) : IR.Env :=
  { toyEnv with opaqueW := Reflect.policyOpaqueDispatch P, coeff := AFIR.coeffDispatch P }

def printedP (P : ShorLoweringPolicy) (d : IR.Doc) : Option LowGate :=
  match IR.instantiate d "shave_readout_round" (envP P) 4000 with
  | .ok g => some g
  | .error _ => none

abbrev Psm : ShorLoweringPolicy := Shor.Emit.Tests.smallPolicy

theorem hwP (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK sf_ctx.coreGate := sf_hw0

theorem hwPol (P : ShorLoweringPolicy) : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK sf_ctx.coreGate := sf_hw0

def agreesT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : AqftDriver) : Bool :=
  (printedP P (treeDriverDoc P t a [])).any fun g =>
    Reflect.lowGateAgrees g (j5AqftTreeCoreR P t (roleChoice a) sf_ctx (hwP P t))

#guard [sf_P0, Psm].all fun P => [tLeafy, tMixed].all fun t => drivers.all (agreesT P t)
#guard [sf_P0, Psm].all fun P => [tLeafy, tMixed].all fun t => (printedP P (treeDriverDoc P t {} [])).any fun g =>
  Reflect.lowGateAgrees g (j5TreeCore P t sf_ctx (hwP P t))
#guard [tLeafy, tMixed].all fun t => drivers.all fun a =>
  (printedP Psm (treeDriverDoc Psm t a [])).any fun g => after g true sf_L0 == sf_L0
-- bands beside the tree driver (`cut_<family>` bound): the printed round is the banded tree core; on the toy's 6-wide
-- scratch the band at cut 1 is not exact, so it differs from the unbanded core
def printedPB (P : ShorLoweringPolicy) (d : IR.Doc) (cuts : List (String × ℕ)) : Option LowGate :=
  match IR.instantiate d "shave_readout_round"
      (cuts.foldl (fun e (f, c) => e.bindW (AFSym.cutParam f) c) (envP P)) 4000 with
  | .ok g => some g
  | .error _ => none
def bandPairs : List (AqftDriver × List (String × ℕ)) :=
  [({ work := .directCT 1 }, [("scratch", 1)]), ({ scratch := .classic 1 }, [("work", 1)]),
   ({ dataCarry := .arithmeticCT 1 }, [("scratch", 2)]), ({}, [("scratch", 1), ("data", 1)])]
#guard [tLeafy, tMixed].all fun t => bandPairs.all fun (a, cuts) =>
  (printedPB Psm (treeDriverDoc Psm t a (cuts.map (·.1))) cuts).any fun g =>
    Reflect.lowGateAgrees g (j5AqftTreeCoreRB Psm t (roleChoice a) cuts sf_ctx (hwP Psm t))
#guard (printedPB Psm (treeDriverDoc Psm tLeafy { work := .directCT 1 } ["scratch"]) [("scratch", 1)]).any fun g =>
  !Reflect.lowGateAgrees g (j5AqftTreeCoreR Psm tLeafy (roleChoice { work := .directCT 1 }) sf_ctx (hwP Psm tLeafy))
-- negative controls (a policy with bands): the tree is routed
#guard (printedP Psm (treeDriverDoc Psm tLeafy { work := .directCT 1 } [])).any fun g =>
  !Reflect.lowGateAgrees g (j5AqftCoreR Psm (roleChoice { work := .directCT 1 }) sf_ctx (hwPol Psm))
#guard (printedP Psm (driverFullDoc Psm { work := .directCT 1 })).any fun g =>
  !Reflect.lowGateAgrees g (j5AqftTreeCoreR Psm tLeafy (roleChoice { work := .directCT 1 }) sf_ctx (hwP Psm tLeafy))

-- kick form, every scope off: the tree's driver core
#guard [tLeafy, tMixed].all fun t => drivers.all fun a =>
  Reflect.lowGateAgrees (j5AqftTreeCoreRK Psm t (KickTests.toyRun KickTests.off KickTests.p6) KickTests.toyCls
    (roleChoice a) sf_ctx (hwP Psm t)) (j5AqftTreeCoreR Psm t (roleChoice a) sf_ctx (hwP Psm t))
-- kick form, every scope kicked: the driver's sites are not (the walk returns to the live set with the catalyst)
#guard [KickTests.allOf .b2u, KickTests.mixed].all fun σ => drivers.all fun a =>
  let k := KickTests.toyRun σ KickTests.p6
  after (j5AqftTreeCoreRK Psm tLeafy k KickTests.toyCls (roleChoice a) sf_ctx (hwP Psm tLeafy)) true (KickTests.L0 k)
    == KickTests.L0 k

-- the serialized kick IR read back (`KSym.instantiateKL`, gadget realisation): the printed tree kick round is the
-- construction token for token, every scope set (mixed included), every driver, both trees, a policy with bands
def printedTK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : AqftDriver) (σ : AF.KickLower.KScopes)
    (cuts : List (String × ℕ) := []) : Option LowGate :=
  let k := KickTests.toyRun σ KickTests.p6
  match KSym.instantiateKL (treeDriverDocK P t a (cuts.map (·.1)) σ KickTests.p6) (.gadget k.p k.lay)
      "kick_readout_round" (cuts.foldl (fun e (f, c) => e.bindW (AFSym.cutParam f) c) (envP P)) with
  | .ok g => some g
  | .error _ => none
#guard [KickTests.allOf .b2u, KickTests.allOf (.b2r 2), KickTests.mixed].all fun σ => [tLeafy, tMixed].all fun t =>
  drivers.all fun a => (printedTK Psm t a σ).any fun g =>
    Reflect.lowGateAgrees g (j5AqftTreeCoreRK Psm t (KickTests.toyRun σ KickTests.p6) KickTests.toyCls (roleChoice a)
      sf_ctx (hwP Psm t))
-- with bands beside the tree driver in kick form
#guard [KickTests.allOf .b2u, KickTests.mixed].all fun σ => bandPairs.all fun (a, cuts) =>
  (printedTK Psm tLeafy a σ cuts).any fun g =>
    Reflect.lowGateAgrees g (j5AqftTreeCoreRKB Psm tLeafy (KickTests.toyRun σ KickTests.p6) KickTests.toyCls
      (roleChoice a) cuts sf_ctx (hwP Psm tLeafy))
-- negative controls: the kicked products go through the tree (the policy's kick document differs), and every scope
-- kicked differs from the unkicked tree core
#guard (printedTK Psm tLeafy { work := .directCT 1 } (KickTests.allOf .b2u)).any fun g =>
  !Reflect.lowGateAgrees g (j5AqftCoreRK Psm (KickTests.toyRun (KickTests.allOf .b2u) KickTests.p6) KickTests.toyCls
    (roleChoice { work := .directCT 1 }) sf_ctx (hwPol Psm))
#guard (printedTK Psm tLeafy { work := .directCT 1 } (KickTests.allOf .b2u)).any fun g =>
  !Reflect.lowGateAgrees g (j5AqftTreeCoreR Psm tLeafy (roleChoice { work := .directCT 1 }) sf_ctx (hwP Psm tLeafy))
-- the printed kick_ir is that document serialized (`IR.docJson` via `KSym.kickIrSymbolicOf`): symbolic, with the
-- driver's templates and the tree's kick product
def tkir : Lean.Json :=
  treeDriverKickIr Psm tLeafy "tree-j5-semiclassical" { work := .directCT 1 } [] (KickTests.allOf .b2u)
#guard (tkir.getObjValD "representation").compress == "\"symbolic\""
#guard (tkir.compress.splitOn "kick_tree").length > 1 && (tkir.compress.splitOn "leading_qft").length > 1
#guard ((treeDriverKickIr Psm tLeafy "tree-j5-semiclassical" {} [] KickTests.mixed).getObjValD "representation").compress ==
  "\"omitted\""

end Hybrid.J5Aqft.TreeTests
