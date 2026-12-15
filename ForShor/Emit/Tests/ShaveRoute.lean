import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Tests.Common
import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.ShorVerification.Submission.PolicyMainShared

/-!
# Cells: the `a = −M` routes beside `.shave` (COMPAT #24)

* **The rule.** `shaveHybridOption` passes every route at `.shave`, either Step 3, any cuts (`shaveHybridOption_shave`);
  `.grow`'s `OptIn.scaledRouteOn` still decides where a route may be declared (beside the hybrid: everywhere).
* **The document.** A B route on the hybrid's kick block is named on `shave_kick_full_board.scaled_route` (member
  `cmpLowM`, declaration-only, as at `.grow`); the top-level `submitted_scaled_catalytic_route` is printed as at `.grow`.
  Route A adds nothing, and a J5 kick block (no comparator) is unchanged by a route.
-/

namespace Shor.Emit.Tests.ShaveRoute

open Lean Shor PolicySubmission

#guard [ScaledCatalyticRoute.inPlaceMultiply, .leafY, .extendedHalf, .partialProductKicks].all fun r =>
  [HybridStep3.borrowedHelper, .flagCarry].all fun s3 => ShaveRule.shaveHybridOption .shave none r s3

def ppCell (r : ScaledCatalyticRoute) : PolicyCell :=
  { comparator := .hrsPPHybrid, route := r, primitive := .catalyticB2, overflow := .shave, readout := .semiclassical }

def treeCell (r : ScaledCatalyticRoute) : TreeCell :=
  { comparator := .hrsPPHybrid, route := r, primitive := .catalyticB2, overflow := .shave, readout := .semiclassical }

def routeOf (doc : Json) : Option String :=
  (((doc.getObjValD "shave_kick_full_board").getObjValD "scaled_route").getObjValD "route").getStr?.toOption

def memberOf (doc : Json) : Option String :=
  (((doc.getObjValD "shave_kick_full_board").getObjValD "scaled_route").getObjValD "member").getStr?.toOption

-- the policy's hybrid: each B route named on the kick block, beside the top-level key
#guard [ScaledCatalyticRoute.leafY, .extendedHalf, .partialProductKicks].all fun r =>
  let d := (ppCell r).attestShave (Json.mkObj [])
  routeOf d == some r.label && memberOf d == some "cmpLowM" &&
    (d.getObjValD "submitted_scaled_catalytic_route").getStr?.toOption == some r.label
-- route A: nothing
#guard routeOf ((ppCell .inPlaceMultiply).attestShave (Json.mkObj [])) == none
-- the tree's hybrid
#guard routeOf ((treeCell .partialProductKicks).attestKick (Json.mkObj [])) == some "B-pp"
-- J5 (the scratch comparator): unchanged by a route
#guard let c : PolicyCell := { route := .leafY, primitive := .catalyticB2, overflow := .shave }
  routeOf (c.attestShave (Json.mkObj [])) == none

end Shor.Emit.Tests.ShaveRoute
