import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKick
import ForShor.Extensions.HRSHybrid.ShaveQftBand

/-!
# J5 with the approximate-QFT driver and banded QFT families (COMPAT #18 × A4; lane B, build 19)

`.grow` admits an approximate Ross–Selinger family (A4) beside the driver on every family the driver leaves exact.
`aqftNotStacked` refuses one family built twice. Beside `.shave` such a family is the banded AF QFT
(`Hybrid.QftBand.bandedQFT`, printed `shave_qft_band_ext [w, cut_<family>]`).

* `j5AqftCoreRB P ch cuts ctx hw` is the repaired driver core, `j5LowerR`, with every exact site of a banded family
  (`cuts`, family ↦ cut) as `bandedQFT` at its cut. The driver's sites and the release are as in `j5AqftCoreR`.
* `driverBandDoc P a banded` is its printed form: the driver rewrite (`driverNode`), then A4's band rewrite
  (`AFSym.bandTemplate`), with the banded templates. `driverBandDocK` is the same with the kick forms (`KSym.retarget`).

Like every banded run it is **derived**: `bandedQFT_error` bounds each banded QFT, and no theorem composes them with the
run. Cells: `ShaveJ5AqftBandTests.lean`.
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount

/-- The QFT family of a role. -/
def roleFamily : Role → String
  | .work => "work"
  | .dataCarry => "data"
  | .scratch => "scratch"

/-- `j5LowerR` with the banded families' exact sites as `bandedQFT`. -/
def j5LowerRB (A : ArithmeticPolicy) (cuts : List (String × ℕ)) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (j5Erase ctx p) → LowGate
  | .atom g _, h => A.compiler.lowerGate (AF.fullBoardAF 1 g) h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s
      (match A.choice (siteRole s), cuts.lookup (roleFamily (siteRole s)) with
       | .exact, some c => Hybrid.QftBand.bandedQFT A.compiler c (siteRegister ctx s) h
       | ch, _ => ch.circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerRB A cuts ctx a h.1) (j5LowerRB A cuts ctx b h.2)
  | .adj a, h => .adj (j5LowerRB A cuts ctx a h)

/-- **The repaired J5 driver core with banded families.** -/
def j5AqftCoreRB (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (cuts : List (String × ℕ))
    (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRB ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ cuts ctx (corePlan ctx)
    (j5Erase_wsOK _ rfl ctx (corePlan ctx) hw)

/-- `j5LowerRK` with the banded families' exact sites as `bandedQFT` (unkicked: the band's products are the policy's,
as the printed `shave_qft_band_ext`). -/
def j5LowerRKB (P : ShorLoweringPolicy) (k : Shor.AF.KickLower.KRun) (cls : Shor.AF.KickLower.Classifier)
    (A : ArithmeticPolicy) (cuts : List (String × ℕ)) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (p.erase ctx) → LowGate
  | .atom g _, h => Shor.AF.KickLower.lowerGateK P .bands A.compiler k 1 cls g h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s
      (match A.choice (siteRole s), cuts.lookup (roleFamily (siteRole s)) with
       | .exact, some c => Hybrid.QftBand.bandedQFT A.compiler c (siteRegister ctx s) h
       | .exact, none => Shor.AF.KickLower.lowerGateK P .bands A.compiler k 1 cls (.QFT (siteRegister ctx s)) h
       | ch, _ => ch.circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerRKB P k cls A cuts ctx a h.1) (j5LowerRKB P k cls A cuts ctx b h.2)
  | .adj a, h => .adj (j5LowerRKB P k cls A cuts ctx a h)

/-- **The repaired J5 driver core with banded families, in kick form.** -/
def j5AqftCoreRKB (P : ShorLoweringPolicy) (k : Shor.AF.KickLower.KRun) (cls : Shor.AF.KickLower.Classifier)
    (ch : Role → FourierChoice) (cuts : List (String × ℕ)) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRKB P k cls ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ cuts ctx (corePlan ctx) hw

end J5Aqft
end Hybrid

namespace Shor
namespace AFSym
namespace Driver

open IR AF.KickForm AF.KickLower

/-- Templates appended once by name. -/
def addTemplates (ts extra : List Template) : List Template :=
  ts ++ extra.filter fun t => !ts.any (·.name == t.name)

/-- **The J5 + driver document with banded families**: `driverFullDoc` with A4's band rewrite of the entry templates. -/
def driverBandDoc (P : ShorLoweringPolicy) (a : AqftDriver) (banded : List String) : Doc :=
  if banded.isEmpty then driverFullDoc P a
  else
    let base := driverFullDoc P a
    let ts := base.templates.map fun t =>
      if t.name == "shave_shor" || t.name == "shave_readout_round" then bandTemplate banded t else t
    { base with templates := addTemplates ts [qftBandTemplate, qftBandExtTemplate] }

/-- The same with the kick forms: driver rewrite, band rewrite, then `KSym.retarget`. -/
def driverBandDocK (P : ShorLoweringPolicy) (a : AqftDriver) (banded : List String) (σ : KScopes) (p : KParams) : Doc :=
  let scopes : List KScope := [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent]
  let ms := (scopes.filterMap fun s => (σ s).map (·.mstar p)).eraseDups
  let base := driverBandDoc P a banded
  let rt (t : Template) (nm : String) : Template :=
    let t1 : Template := { t with body := (driverNode a true false t.body).1 }
    let t2 := if banded.isEmpty then t1 else bandTemplate banded t1
    { name := nm, wParams := t2.wParams, aParams := t2.aParams, rParams := t2.rParams,
      body := KSym.retarget σ p t2.body, provenance := t.provenance ++ " (driver, bands, kick form)" }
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

/-- The symbolic `kick_ir` of the J5 + driver board with banded families (`driverBandDocK`), as `driverKickIr`. -/
def driverBandKickIr (P : ShorLoweringPolicy) (board : String) (a : AqftDriver) (banded : List String) (σ : KScopes) :
    Json :=
  let kicked := (AF.KickDoc.fullBoardScopes board).filterMap σ
  if kicked.any (fun f => match f with | .b2r 0 => true | _ => false) then
    Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
      ("why", Json.str "an automatic threshold mstar_for(W, g) depends on the full board's W, which K4 chooses")]
  else
    (KSym.kickIrSymbolicOf (driverBandDocK P a banded σ { W := 4, g := 0 }) 0).mergeObj (Json.mkObj [("mstar",
      Json.str "per scope (shave_kick_full_board.mstar); the kick templates of threshold m are suffixed _m<m>"),
      ("entry", Json.str "kick_shor (coherent) / kick_readout_round (semiclassical round)"),
      ("driver", Json.str "Shor.AFSym.Driver.driverBandDocK: the driver's sites, then the banded families' (shave_qft_band_ext at cut_<family>), never kicked; the construction Hybrid.J5Aqft.j5AqftCoreRKB")])

/-- The certificate of the J5 + driver board with banded families: derived, as every banded run. -/
def bandCertificate : String × String :=
  ("derived", "derived (not Lean-certified): J5 with the approximate-QFT driver and banded AF QFT families (Hybrid.J5Aqft.j5AqftCoreRB per multiplication); the driver core is certified without bands (j5AqftR_*) and each banded QFT is bounded (Hybrid.QftBand.bandedQFT_error : ShaveQftBandStmt, qft_band); no theorem composes them yet")

end Driver
end AFSym
end Shor
