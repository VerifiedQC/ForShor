import ForShor.Extensions.HRSHybrid.ShaveCutTemplates
import ForShor.Extensions.HRSHybrid.Templates
import ForShor.Emit.Reflect.AFQftBand

/-!
# The J5 full board with the approximate-QFT driver, printed (`.shave`, COMPAT #18; lane B)

The certified circuit is the repaired J5 driver core `Hybrid.J5Aqft.j5AqftCoreR` (`Submission/ShaveJ5Aqft.lean`), once
per multiplication. It is J5's core (`AF.fullBoardAF 1`, through `ofPolicyShaved P`) with each Fourier site of an
approximated role realised by the role's choice. When the scratch role is not exact, the Step-3 scratch unit
`allocBits scratch 1` is released (`zeroDealloc scratch 1`) in front of the first Step-4 site.
* Correctness: `j5AqftR_core_error`, `j5AqftR_measured`, `j5AqftR_coherent`.
* Peak: `j5AqftR_peakA` (P-AF21p, and by hand for `arithmeticCT` on the scratch). The core returns to `L` and peaks
  no higher than J5's core.

`driverFullDoc P a` is that circuit in ForShor's IR: `fullDoc P` with the entry templates rewritten (`driverNode`).
* Each `shave_qft_ext` call of an approximated role's family becomes the choice's template, on the same register,
  under the same adjoints. The family map is `AFSym.familyOfRoot`: work → `work`, data → `dataCarry`,
  scratch → `scratch`.
  - `classic m` becomes `classic_qft [w, m]` (ApproxQFT's `truncPlan`);
  - `directCT t` becomes `leading_qft [w, t]` (`leadingPlan`). Both are `.grow`'s templates verbatim
    (`HRSHybrid/Templates.lean`).
  - `arithmeticCT t` becomes `shave_qft_band_ext [w, t]` (`AFSym.qftBandExtTemplate`, the banded AF QFT): forshor_aqft's
    `tableCT` through `ofPolicyShaved P` is that circuit (cells: the register-level transform against
    `FourierChoice.circuit`, and the printed round against `j5AqftCoreR`).
* The first scratch site outside every adjoint (`step4ComputeEnter`) gets the release in front of it.
* Cells: `ShaveJ5AqftDocTests.lean`. The peak for every role choice is `j5AqftR_peakA : J5AqftPeakRAStmt P`.

The ledger (`driverLedger`) is the consumer's, `aqft_overlay`'s at `.grow`:
`Σ_role calls × bound(w)` with `bound = FourierChoice.bound` (`truncBound` / `ctBound`), carved from the pool
`1/2 · δ`, δ = 1e-2. It is refused (`R:aqft-budget`) when nothing is left.
-/

namespace Shor
namespace AFSym
namespace Driver

open IR

/-- The driver's choice for a QFT family of the J5 run (`exact` for the exponent and every other family). -/
def choiceOf (a : AqftDriver) : String → AqftChoice
  | "work" => a.work
  | "data" => a.dataCarry
  | "scratch" => a.scratch
  | _ => .exact

/-- A choice as forshor_aqft's `FourierChoice`. -/
def toFourier : AqftChoice → ArithmeticAQFT.FourierChoice
  | .exact => .exact
  | .classic m => .classic m
  | .directCT t => .directCT t
  | .arithmeticCT t => .arithmeticCT t

/-- The driver as role choices (`j5AqftCoreR P (roleChoice a)`). -/
def roleChoice (a : AqftDriver) : ArithmeticAQFT.Role → ArithmeticAQFT.FourierChoice
  | .work => toFourier a.work
  | .dataCarry => toFourier a.dataCarry
  | .scratch => toFourier a.scratch

/-- The site call of a choice on `r` at width `w` (`none`: keep `shave_qft_ext`). -/
def siteCall (c : AqftChoice) (w : WExpr) (r : RegExpr) : Option Node :=
  match c with
  | .classic m => some (.call HRSHybrid.classicName [w, .lit m] [] [r])
  | .directCT t => some (.call HRSHybrid.leadingName [w, .lit t] [] [r])
  | .arithmeticCT t => some (.call "shave_qft_band_ext" [w, .lit t] [] [r])
  | .exact => none

/-- The release of the Step-3 scratch unit. -/
def release : Node := .op "zeroDealloc" [.var "scratch"] [.lit 1] none []

/-- The rewrite. `top`: outside every adjoint; `done`: the release was placed. -/
partial def driverNode (a : AqftDriver) (top : Bool) : Bool → Node → Node × Bool
  | done, .call "shave_qft_ext" [w] [] [r] =>
      let f := (familyOfRoot (regRoot r)).getD ""
      let c := choiceOf a f
      let site := (siteCall c w r).getD (.call "shave_qft_ext" [w] [] [r])
      if top && !done && f == "scratch" && !c.isExact then (.seq [release, site], true) else (site, done || (top && f == "scratch"))
  | done, .seq b =>
      let (b', d) := b.foldl (fun (acc, d) n => let (n', d') := driverNode a top d n; (acc ++ [n'], d')) ([], done)
      (.seq b', d)
  | done, .adj b => let (b', d) := driverNode a false done b; (.adj b', d)
  | done, .cond g x y =>
      let (x', d1) := driverNode a top done x
      let (y', d2) := driverNode a top done y
      (.cond g x' y', d1 && d2)
  | done, .loop v lo hi b => let (b', d) := driverNode a top done b; (.loop v lo hi b', d)
  | done, n => (n, done)

/-- A template with its driver sites rewritten. -/
def driverTemplate (a : AqftDriver) (t : Template) : Template :=
  { t with body := (driverNode a true false t.body).1 }

/-- **The full-board `shave_ir` with the approximate-QFT driver**: `fullDoc P` with `shave_shor` and
`shave_readout_round` rewritten and the two direct-phase templates. With no approximated role it is `fullDoc P`. -/
def driverFullDoc (P : ShorLoweringPolicy) (a : AqftDriver) : Doc :=
  if a.roles.all (·.2.isExact) then fullDoc P
  else { fullDoc P with
    templates := (fullDoc P).templates.map (fun t =>
        if t.name == "shave_shor" || t.name == "shave_readout_round" then driverTemplate a t else t) ++
      [HRSHybrid.leadingQftTemplate, HRSHybrid.classicQftTemplate, qftBandTemplate, qftBandExtTemplate] }

/-! ## The ledger and the record -/

/-- The role's family name. -/
def familyOfRole : String → String
  | "dataCarry" => "data"
  | r => r

/-- One approximated role at the board: `(role, choice, width, calls, bound per call)`. -/
def driverRows (semiclassical : Bool) (a : AqftDriver) : Except String (List (String × AqftChoice × ℕ × ℕ × ℚ)) :=
  (a.roles.filter (!·.2.isExact)).mapM fun (role, c) => do
    let sites ← boardSites semiclassical (familyOfRole role)
    let some (w, _) := sites.head? | throw s!"R:shave-aqft: the J5 run has no {role} transform"
    let calls := (sites.map (·.2)).sum
    return (role, c, w, calls, ArithmeticAQFT.FourierChoice.bound w (toFourier c))

/-- The driver's allowance over the run: `Σ calls × bound(w)`. -/
def driverLedger (rows : List (String × AqftChoice × ℕ × ℕ × ℚ)) : ℚ :=
  (rows.map fun (_, _, _, n, b) => (n : ℚ) * b).sum

/-- An upper decimal of a rational, `k` digits (`Hybrid.QftBand.decUp`'s rule). -/
def decUp (q : ℚ) (k : ℕ := 9) : String := s!"{(⌈q * 10 ^ k⌉).toNat}e-{k}"

open Lean (Json toJson) in
/-- The `aqft_driver` record of the printed document (bounds as upper decimals; the check against the pool is exact). -/
def recordJson (semiclassical : Bool) (a : AqftDriver) : Except String Json := do
  let rows ← driverRows semiclassical a
  let ledger := driverLedger rows
  unless ledger < HRSHybrid.Shave.ledgerPool do
    throw s!"submittedOverflow := .shave with submittedAqftDriver: the driver's allowance {ledger.floor}+ (sum of calls x FourierChoice.bound over the approximated roles) leaves no synthesis budget out of the pool 1/200 at delta 1e-2 (R:aqft-budget, Shor.AFSym.Driver.recordJson). Use larger cutoffs or retentions."
  return Json.mkObj [
    ("schema", Json.str "forshor.shave-aqft-driver/v1"),
    ("circuit", Json.str "Hybrid.J5Aqft.j5AqftCoreR (per multiplication; J5's core with each approximated role's sites by its choice)"),
    ("release", Json.str (if a.scratch.isExact then "none (exact scratch: the exact QFT releases the Step-3 unit)"
      else "zeroDealloc scratch 1 in front of the first Step-4 site (Hybrid.J5Aqft.scratchRelease)")),
    ("roles", Json.arr (rows.map fun (role, c, w, n, b) => Json.mkObj [("role", Json.str role),
      ("family", Json.str (familyOfRole role)), ("choice", (c.json?).getD Json.null), ("width", toJson w),
      ("calls", toJson n), ("template", Json.str (match c with | .classic _ => HRSHybrid.classicName | .arithmeticCT _ => "shave_qft_band_ext" | _ => HRSHybrid.leadingName)),
      ("bound_per_call_upper", Json.str (decUp b)),
      ("bound_rule", Json.str (if c matches .classic _ then "truncBound" else "ctBound"))]).toArray),
    ("allowance_upper", Json.str (decUp ledger)), ("pool", Json.str "1/200"),
    ("ledger_rule", Json.str "sum over approximated roles of calls x FourierChoice.bound(width); carved from the pool 1/2 delta, delta = 1e-2 (the consumer's aqft_overlay)"),
    ("certificate", Json.str (if semiclassical then "Hybrid.J5Aqft.j5AqftR_measured" else "Hybrid.J5Aqft.j5AqftR_coherent")),
    ("certificate_status", Json.str s!"proved (P-AF21, carried to the repaired core by hand): {if semiclassical then "Hybrid.J5Aqft.j5AqftR_measured" else "Hybrid.J5Aqft.j5AqftR_coherent"}, per core Hybrid.J5Aqft.j5AqftR_core_error (2 eps_work + 2 eps_dataCarry + 4 eps_scratch + stepErr 1600 eta, Model.qs)"),
    ("peak_certificate", Json.str "Hybrid.J5Aqft.j5AqftR_peakA : J5AqftPeakRAStmt P (P-AF21p, and by hand for arithmeticCT on the scratch): the core returns to its live set and peaks no higher than J5's core; the run's bound at n = 2048: Hybrid.J5Aqft.j5AqftR_runPeak2048_oneQubit (an upper bound; no equality claimed for the driver run)")]

end Driver
end AFSym
end Shor
