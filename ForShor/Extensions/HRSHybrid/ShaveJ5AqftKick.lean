import ForShor.ShorVerification.Submission.ShaveJ5Aqft
import ForShor.ShorVerification.Submission.ShaveKickBoards
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDoc
import ForShor.Emit.Reflect.AFKickFullDoc
import ForShor.Emit.Reflect.AFKickDoc

/-!
# J5 with the approximate-QFT driver and kick forms (COMPAT #18 × #8 / #10 / #11; lane B, build 17)

`.grow` offers the driver beside the kick-capable declarations:
* `leafAqft` holds for every leaf, `uniform` and `cma` included;
* `aqftExclusive` admits every primitive, `catalyticB2` included;
* `aqftCatalyticStep` admits every catalytic step, and `aqftSynthesis` every synthesis method.

So the `.shave` J5 board must take them together.

The construction is `j5AqftCoreRK P k cls ch ctx hw`: the repaired driver core `j5AqftCoreR` with lane K's kick lowering
(`KickLower.lowerGateK`, the run `k`, the classifier `cls`) in place of `ofPolicyShaved P`'s:
* every atom is lowered by `lowerGateK`: macro sites by scope, kick form or square+strip;
* every exact QFT site is lowered by `lowerGateK` too, with its family scope;
* an approximated role's sites are its choice's circuit, as in `j5AqftCoreR`, with the Step-3 release in front of the
  first Step-4 site.

`j5CoreK` is J5's core in kick form, the same `lowerGateK` on `ctx.coreGate`. With every scope off both are the
non-kick cores (cells, `ShaveJ5AqftKickTests.lean`).

The printed form is `AFSym.Driver.driverDocK P a σ p`. It applies the driver rewrite `driverNode` (approximated
roles' sites, the release) and then lane K's `KSym.retarget` (every remaining site of a kicked scope in kick form), and
adds K's kick templates. So the driver's transforms are never kicked: they are the driver's, as in `j5LowerRK`.
`KSym.instantiateKL` reads the document back; the cells compare it with `j5AqftCoreRK` token for token.
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount Shor.AF.KickLower

/-- `j5LowerR` with lane K's kick lowering of the atoms and of the exact QFT sites. -/
def j5LowerRK (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) : (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (p.erase ctx) → LowGate
  | .atom g _, h => lowerGateK P .bands A.compiler k 1 cls g h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s
      (match A.choice (siteRole s) with
       | .exact => lowerGateK P .bands A.compiler k 1 cls (.QFT (siteRegister ctx s)) h
       | c => c.circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerRK P k cls A ctx a h.1) (j5LowerRK P k cls A ctx b h.2)
  | .adj a, h => .adj (j5LowerRK P k cls A ctx a h)

/-- **The repaired J5 driver core in kick form.** -/
def j5AqftCoreRK (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRK P k cls ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx (corePlan ctx) hw

/-- J5's core in kick form. -/
def j5CoreK (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  lowerGateK P .bands (PhaseProductLowerer.ofPolicyShaved P) k 1 cls ctx.coreGate hw

end J5Aqft
end Hybrid

namespace Shor
namespace AFSym
namespace Driver

open IR AF.KickForm AF.KickLower

/-- **The J5 + driver kick document**: `KSym.j5DocK` with the driver rewrite applied before the retargeting. -/
def driverDocK (P : ShorLoweringPolicy) (a : AqftDriver) (σ : KScopes) (p : KParams) : Doc :=
  let scopes : List KScope := [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent]
  let ms := (scopes.filterMap fun s => (σ s).map (·.mstar p)).eraseDups
  let base := driverFullDoc P a
  let rt (t : Template) (nm : String) : Template :=
    { name := nm, wParams := t.wParams, aParams := t.aParams, rParams := t.rParams,
      body := KSym.retarget σ p (driverNode a true false t.body).1, provenance := t.provenance ++ " (driver, kick form)" }
  let sh := rt shaveShorTemplate "kick_shor"
  let rr := rt shaveReadoutRoundTemplate "kick_readout_round"
  { base with templates := base.templates ++ [sh, rr] ++ ms.flatMap (KSym.kickTemplatesAt P), entry := "kick_shor" }

end Driver
end AFSym
end Shor

namespace Shor
namespace AFSym
namespace Driver

open Lean (Json)
open AF.KickForm AF.KickLower

/-- The J5 + driver board's symbolic `kick_ir`: `driverDocK` at the scopes' fixed thresholds (AF-B2u, or `maxLeafBits`),
omitted with the reason at an automatic threshold, as `KickDoc.j5KickIr`. -/
def driverKickIr (P : ShorLoweringPolicy) (board : String) (a : AqftDriver) (σ : KScopes) : Json :=
  let kicked := (AF.KickDoc.fullBoardScopes board).filterMap σ
  if kicked.any (fun f => match f with | .b2r 0 => true | _ => false) then
    Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
      ("why", Json.str "an automatic threshold mstar_for(W, g) depends on the full board's W, which K4 chooses")]
  else
    (KSym.kickIrSymbolicOf (driverDocK P a σ { W := 4, g := 0 }) 0).mergeObj (Json.mkObj [("mstar",
      Json.str "per scope (shave_kick_full_board.mstar); the kick templates of threshold m are suffixed _m<m>"),
      ("entry", Json.str "kick_shor (coherent) / kick_readout_round (semiclassical round)"),
      ("driver", Json.str "Shor.AFSym.Driver.driverDocK: the approximated roles' sites are the driver's (never kicked), the Step-3 unit released in front of the first Step-4 site; the construction Hybrid.J5Aqft.j5AqftCoreRK")])

/-- The certificate of the J5 + driver board in kick form. -/
def kickCertificate (measured : Bool) : String × String :=
  ("derived", s!"derived (not Lean-certified): J5 with the approximate-QFT driver in kick form (Hybrid.J5Aqft.j5AqftCoreRK per multiplication). Its parts are certified: the driver core without kicks (Hybrid.J5Aqft.{if measured then "j5AqftR_measured" else "j5AqftR_coherent"}) and J5 in kick form (Shor.AF.{if measured then "j5_semiclassical_kick" else "j5_coherent_kick"}); no theorem composes them yet")

/-- The peak status of the J5 + driver board in kick form. -/
def kickLabelStatus : String :=
  "derived (not Lean-certified): the kick-form board's Q is shave_kick_full_board.qubits (Shor.AF.KickBoardQ excludes the driver's roles from the kick census); no peak theorem covers the J5 + driver kick run on the printed board"

end Driver
end AFSym
end Shor
