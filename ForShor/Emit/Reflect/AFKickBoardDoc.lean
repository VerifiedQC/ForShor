import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFKickBoardQ
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDoc
import ForShor.Extensions.HRSHybrid.ShaveCutTemplates
import ForShor.ShorVerification.Submission.OptIn

/-!
# The kick-form full board's printed figure and the banded label's status (lane G; PREAUDIT_DL18 B2, M3)

The print paths call `KickBoardDoc.attestKick` and `KickBoardDoc.attestBand` in place of `KickDoc`'s (a separate
module, so that the kick proofs importing `AFKickDoc` are not rebuilt).

* **B2.** `KickDoc.attestKick` prints the full board's kick forms; this module adds the gradient, census and Q of the
  circuit (`KickBoardQ.choose`, the consumer's `shave_kick_scoped.price_scoped`) to `shave_kick_full_board`, and the
  document's `qubit_label` then states that Q (`qubits`, `lean_qubits`, `qubits_strict`), with the unkicked circuit's
  figure as `qubits_plain` / `lean_qubits_plain` beside `theorem_plain`. Its `qubits_status` is `Lean-certified` only
  when `KickBoardQ.covered` names a proved peak theorem whose statement covers the printed choice; otherwise
  `derived`. The quotient board's figures are lane Q's (`AF.Quotient.Kick.attest`).
* **M3.** A banded label's `qubits_status` says `derived`, as its `lean_qubits_status` does.
-/

namespace Shor
namespace AF
namespace KickBoardDoc

open Lean (Json)
open KickBoardQ KickDoc

/-- The full-board object of a document: `full_board` on a tree, else the top level. -/
def onFullBoard (f : Json → Json) (doc : Json) : Json :=
  match doc.getObjVal? "full_board" with
  | .ok fb => doc.mergeObj (Json.mkObj [("full_board", f fb)])
  | .error _ => f doc

/-- A label's `qubits_status` as its `lean_qubits_status`, unless it already says `derived` (a measured-synthesis
figure keeps its own text). G19's; kept for its callers (`relabel` applies the same rule). -/
def deriveQubitsStatus (doc : Json) : Json :=
  onFullBoard (fun o => match o.getObjVal? "qubit_label" with
    | .ok lab =>
        let qs := (lab.getObjValAs? String "qubits_status").toOption.getD ""
        let why := (lab.getObjValAs? String "lean_qubits_status").toOption.getD "derived (not Lean-certified)"
        if qs.startsWith "derived" then o
        else o.mergeObj (Json.mkObj [("qubit_label", lab.mergeObj (Json.mkObj [("qubits_status", Json.str why)]))])
    | .error _ => o) doc

/-- **The common relabel helper** (lane G; `KickDoc.setFullBoardCert` with repeated relabels made safe, cross19 #4).
The certificate becomes `cert`; with a status `label`, the full-board label's `theorem` reads `none (derived)` and
`theorem_plain` names the plain theorem: a label that already reads `none (derived)` keeps its `theorem_plain`, one that
names a theorem moves it there (two relabels in a row, a band then a kick form, lost the driver's theorem: PP-19bk).
`lean_qubits_status` becomes `label`; `qubits_status` follows it, except a measured-synthesis `derived` text (which
differs from the label's `lean_qubits_status`), and keeps the direct-synthesis note. Use this, not
`KickDoc.setFullBoardCert`, for every relabel after the first. -/
def relabel (cert : String × String) (label : Option String) (doc : Json) : Json :=
  onFullBoard (fun o =>
    let o := o.mergeObj (Json.mkObj [("certificate", Json.str cert.1), ("certificate_status", Json.str cert.2)])
    match label, o.getObjVal? "qubit_label" with
    | some why, .ok lab =>
        let cur := (lab.getObjValAs? String "theorem").toOption.getD ""
        let plain := if cur == "none (derived)" then (lab.getObjValAs? String "theorem_plain").toOption.getD cur else cur
        let qs := (lab.getObjValAs? String "qubits_status").toOption.getD ""
        let ls := (lab.getObjValAs? String "lean_qubits_status").toOption.getD ""
        let qs' := if qs.startsWith "derived" && qs != ls then qs
          else if qs.endsWith " (direct synthesis adds no qubit)" then why ++ " (direct synthesis adds no qubit)" else why
        o.mergeObj (Json.mkObj [("qubit_label", lab.mergeObj (Json.mkObj [("lean_qubits_status", Json.str why),
          ("qubits_status", Json.str qs'), ("theorem", Json.str "none (derived)"), ("theorem_plain", Json.str plain)]))])
    | _, _ => o) doc

/-- **The kick-form label survives a later relabel** (the driver's document, `PolicyMainHybrid.shaveDriverDoc`, relabels
after the kick figures are printed): `theorem`, `lean_qubits_status` and `qubits_status` as `lab` (the label `attestKick`
printed) states them; `theorem_plain` stays the relabel's. -/
def keepKickLabel (lab : Json) (doc : Json) : Json :=
  onFullBoard (fun o => match o.getObjVal? "qubit_label" with
    | .ok cur => o.mergeObj (Json.mkObj [("qubit_label", cur.mergeObj (Json.mkObj
        (["theorem", "lean_qubits_status", "qubits_status"].filterMap fun key =>
          (lab.getObjVal? key).toOption.map fun v => (key, v))))])
    | .error _ => o) doc

/-- **A banded document's certificate and label**: derived (`KickDoc.bandCertificate`, `bandLabelStatus`), through
`relabel`, so `qubits_status` is derived too (M3) and an earlier relabel's plain theorem stays. -/
def attestBand (doc : Json) : Json := relabel bandCertificate (some bandLabelStatus) doc

/-- The circuit a covered statement takes, as the label names it. -/
def stmtCircuit : BoardPeak → String
  | .j5Semi => "Shor.AF.KickBoards.j5SemiclassicalK" | .j5Coh => "Shor.AF.KickBoards.j5CoherentK"
  | .treeJ5Semi => "Shor.AF.KickBoards.j5TreeSemiclassicalK" | .treeJ5Coh => "Shor.AF.KickBoards.j5TreeCoherentK"
  | .hybMeas => "IR.HRSHybrid.ShaveKick.afMeasuredHybridK" | .hybCoh => "IR.HRSHybrid.ShaveKick.afCoherentHybridK"
  | .treeHybMeas => "IR.HRSHybrid.ShaveKick.afTreeMeasuredHybridK"
  | .treeHybCoh => "IR.HRSHybrid.ShaveKick.afTreeCoherentHybridK"
  | .cutMeas | .treeCutMeas => "IR.HRSHybrid.ShaveKick.afCutMeasuredHybridLK"
  | .cutCoh | .treeCutCoh => "IR.HRSHybrid.ShaveKick.afCutCoherentHybridLK"
  | .flagMeas | .treeFlagMeas => "IR.HRSHybrid.ShaveKick.afFlagMeasuredHybridLK"
  | .flagCoh | .treeFlagCoh => "IR.HRSHybrid.ShaveKick.afFlagCoherentHybridLK"

/-- The label's `(theorem, status)`: the proved peak theorem covering the choice, else `none (derived)`. `routeA`: the
hybrid's declared `a = −M` route is route A (a B route is declaration-only: never covered). -/
def qStatus (P : ShorLoweringPolicy) (board : String) (σ : KickLower.KScopes) (plainHybrid : Bool)
    (k : FullKick) (routeA : Bool := true) : String × String :=
  let b := BoardPeak.ofKick k (treeOf board)
  let tree := treeOf board
  match covered P board σ plainHybrid k routeA with
  | some (thm, stmt) =>
    let bridge := (peakBridge b).getD ""
    let cutArg := if k.cut.any (·.cuts) then
        " at the effective cut record a (shave_kick_full_board.effective_cuts) and the printed Step 3"
      else if k.cut.isSome then " (the flag-carry Step 3)" else ""
    let scope := if k.circuit == .j5 then
        s!"Lean-certified: {thm} : {stmt}{if tree then " P t" else " P"} with {bridge} " ++
          s!"(every admissible policy{if tree then " and tree" else ""}, the one-qubit negation, one form on " ++
          s!"every scope, 4 <= W <= 64): the printed circuit at Lean's W = {k.p.W}, g = {k.p.g} peaks at Q = {k.Q}"
      else
        s!"Lean-certified: {thm} : {stmt} {b.args} with {bridge} " ++
          s!"(every admissible policy{if tree then " and tree" else ""}, one form on every scope (LeafForm), " ++
          s!"4 <= W <= 64, declared route A; the circuit {stmtCircuit b}{cutArg}): the printed circuit at Lean's " ++
          s!"W = {k.p.W}, g = {k.p.g} peaks at Q = {k.Q}"
    (thm, if k.coherent then
      scope ++ (if k.circuit == .hybrid then
          " (the coherent hybrid's statement takes odd N and the lowerer's QFTReserveOK)" else "") ++
        s!" at the benchmark instance (N = 2^2047 + 1: referenceXWidth = exponent_bits = {rounds}, " ++
        "and every 2048-bit N with 2N^2 < 2^4096, KickBoardQ.k2_xW_rounds_iff); this is not a claim for every " ++
        s!"2048-bit modulus: where 2N^2 >= 2^4096 the exponent register has 4,096 qubits and the proved peak is " ++
        s!"Q + 1 = {k.Q + 1} ({(peakAbove b).getD ""})"
     else scope ++ " at every 2048-bit N (the semiclassical readout's one recycled control)")
  | none =>
    let bench := if k.coherent then
        s!" at the benchmark instance (N = 2^2047 + 1: referenceXWidth = exponent_bits = {rounds}); where 2N^2 >= " ++
          s!"2^4096 the theorem's figure is {k.Q + 1} (Shor.AF.KickBoardQ.k2_xW_rounds_iff); not a claim for " ++
          "every 2048-bit modulus"
      else " at every 2048-bit N"
    let scope := s!"the {if tree then "tree's" else "policy"} J5 kick board, every scope map with no J5 scope " ++
      s!"AF-B3, every admissible policy{if tree then " and tree" else ""}, the one-qubit negation, " ++
      s!"4 <= W <= 64, at the run's layout (catalyst {k.cat}, carries {k.car})"
    let hscope := s!"the {if tree then "tree's" else "policy"} plain measured hybrid " ++
      s!"({if tree then "IR.HRSHybrid.ShaveKick.afTreeMeasuredHybridK P t" else "IR.HRSHybrid.ShaveKick.afMeasuredHybridK P"}), " ++
      s!"every scope map with a kicked scope and none AF-B3, every admissible policy{if tree then " and tree" else ""}, " ++
      s!"4 <= W <= 64, at the run's layout (catalyst {k.cat}, carries {k.car}), with " ++
      s!"Shor.AF.KickBoardQ.{if tree then "treeHybPartial_printed" else "hybPartial_printed"}"
    let cellNote (thm : String) : String :=
      if (thm.splitOn "hyb_").length > 1 then s!" (the printed cell's own theorem at its scope map and W = {k.p.W}, g = {k.p.g})"
      else ""
    match partialCovered P board σ k, hybPartialCovered board σ plainHybrid routeA k with
    | some (.exact thm), _ => (thm,
        s!"Lean-certified: Q = {k.Q}: {thm} ({scope}): its lower and upper bounds are equal at Lean's W = {k.p.W}" ++ bench)
    | some (.upper thm lo), _ => (thm,
        s!"Lean-certified upper bound: Q ≤ {fmtNat k.Q} ({thm}): {scope}; it bounds the peak by {fmtNat k.Q} at " ++
          s!"Lean's W = {k.p.W}" ++ bench ++ s!"; its proved lower bound is {fmtNat lo}, the exact peak is not proved")
    | none, some (.exact thm) => (thm,
        s!"Lean-certified: Q = {k.Q}: {thm}{cellNote thm} ({hscope}): its lower and upper bounds are equal at " ++
          s!"Lean's W = {k.p.W}, g = {k.p.g}" ++ bench)
    | none, some (.upper thm lo) => (thm,
        s!"Lean-certified upper bound: Q ≤ {fmtNat k.Q} ({thm}){cellNote thm}: {hscope}; it bounds the peak by " ++
          s!"{fmtNat k.Q} at Lean's W = {k.p.W}, g = {k.p.g}" ++ bench ++ s!"; its proved lower bound is {fmtNat lo}, " ++
          "the exact peak is not proved")
    | none, none =>
    match cutCmpCovered board σ routeA k with
    | some thm => (thm,
        s!"Lean-certified upper bound: Q ≤ {fmtNat k.Q} ({thm} with Shor.AF.KickBoardQ." ++
          s!"{if tree then "treeCutCmp_printed" else "cutCmp_printed"}): the {if tree then "tree's" else "policy"} " ++
          "measured cut run (IR.HRSHybrid.ShaveKick.afCutMeasuredHybridLK at the effective cut record a, either Step 3), " ++
          "the comparator family alone kicked (AF-B2r automatic, SF17p.k2σK3), every admissible policy" ++
          s!"{if tree then " and tree" else ""}, 4 <= W <= 64, declared route A: it bounds the peak by 4399 + W + (W - 2) = " ++
          s!"{fmtNat k.Q} at Lean's W = {k.p.W}, g = {k.p.g}" ++ bench ++ "; no lower bound is proved here, the exact peak " ++
          "is not claimed")
    | none =>
    let why := if k.circuit == .hybrid && !routeA then
        "; the declared B route is declaration-only (the kick lowering builds route A's scaled CT), so no theorem covers it"
      else ""
    match stmtForm P k.circuit (plainHybrid || k.cut.isSome) σ with
    | some f =>
      if stmtQ b f k.p.W == k.Q then ("none (derived)",
        s!"derived (not Lean-certified): the kick-form board's peak at Lean's W = {k.p.W} by the window rule " ++
          s!"(KickBoardQ.boardQ, here {b.stmt}'s right-hand side); no proved theorem and bridge name it here{why}")
      else ("none (derived)",
        s!"derived (not Lean-certified): the kick-form board's peak at Lean's W = {k.p.W} by the window rule " ++
          s!"(KickBoardQ.boardQ); {b.stmt}'s right-hand side here is {stmtQ b f k.p.W}, not the printed {k.Q}, so " ++
          s!"it does not cover this choice{why}")
    | none => ("none (derived)",
        s!"derived (not Lean-certified): the kick-form board's peak at Lean's W = {k.p.W} by the window rule " ++
          "(KickBoardQ.boardQ); no peak statement covers this scope set (the statements take one form on every scope" ++
          s!"{if k.cut.isSome then "; no partial-map theorem states a cut or flag-carry run" else ""}){why}")

/-- `AFSym.labelJson`'s suffix under direct synthesis. -/
def directNote : String := " (direct synthesis adds no qubit)"

def windowsJson (l : List (String × ℕ)) : Json := Json.mkObj (l.map fun e => (e.1, (e.2 : Json)))

/-- The label in kick form. `KickDoc.attestKick` has set `theorem` to `none (derived)` and kept the plain one as
`theorem_plain`; the figures are still the plain circuit's. With no fitting gradient the figure stays plain, derived. -/
def kickLabel (status : Option (String × String)) (k : Option FullKick) (lab : Json) : Json :=
  let oldQ := (lab.getObjValAs? Nat "qubits").toOption.getD 0
  let oldLean := (lab.getObjValAs? Nat "lean_qubits").toOption.getD oldQ
  let plain := Json.mkObj [("qubits_plain", (oldQ : Json)), ("lean_qubits_plain", (oldLean : Json))]
  match k, status with
  | some k, some (thm, why) =>
    let q := k.Q + (oldQ - oldLean)
    let qs := (lab.getObjValAs? String "qubits_status").toOption.getD ""
    (lab.mergeObj plain).mergeObj (Json.mkObj [
      ("lean_qubits", (k.Q : Json)), ("qubits", (q : Json)), ("qubits_strict", ((q + 1 : ℕ) : Json)),
      ("lean_qubits_status", Json.str why),
      ("lean_qubits_rule", Json.str ("the kick-form board's peak, Ross-Selinger rotations: base registers + the " ++
        "resident catalyst + the largest window (KickBoardQ.boardQ) at Lean's W (KickBoardQ.choose)")),
      ("qubits_status", Json.str (if oldQ != oldLean && qs.startsWith "derived" then qs
        else if qs.endsWith directNote then why ++ directNote else why)),
      ("theorem", Json.str thm),
      ("scope", Json.str (s!"the kick-form circuit's peak at n = 2048: base {base k.circuit k.coherent} + catalyst " ++
        s!"{k.cat} + the largest window {maxWindow k.windows} (shave_kick_full_board.qubits.windows)")),
      ("kick", Json.mkObj [("W", (k.p.W : Json)), ("g", (k.p.g : Json)), ("catalyst", (k.cat : Json)),
        ("carries", (k.car : Json)), ("windows", windowsJson k.windows)])])
  | _, _ =>
    (lab.mergeObj plain).mergeObj (Json.mkObj [
      ("lean_qubits_status", Json.str ("derived (not Lean-certified): the unkicked circuit's figure (theorem_plain); " ++
        "no gradient width W <= 64 fits the kick-form board (shave_kick_full_board: refused)")),
      ("qubits_status", Json.str ("derived (not Lean-certified): the unkicked circuit's figure; the kick-form board is " ++
        "refused (R:shave-kick-budget)"))])

/-- The full board's gradient, census and qubits, merged into `shave_kick_full_board`, or its refusal. -/
def blockJson (board : String) (σ : KickLower.KScopes) (status : String) (blk : Json) : Option FullKick → Json
  | none => blk.mergeObj (Json.mkObj [("status", Json.str "refused"),
      ("why", Json.str "R:shave-kick-budget: no gradient width W <= 64 fits the full board's B2 share"),
      ("params_status", Json.str "Lean: KickBoardQ.choose (no width fits)")])
  | some k =>
    let kicked := (fullBoardScopes board).filterMap fun s => (σ s).map fun f => (s, f)
    let cert := (blk.getObjValD "certificate").mergeObj (Json.mkObj [("peak", Json.str status)])
    let ir := blk.getObjValD "kick_ir"
    let ir := if (ir.getObjValAs? String "why").toOption.any (·.startsWith "an automatic threshold") then
        ir.mergeObj (Json.mkObj [("why", Json.str ("the kick templates are printed at declared thresholds only; the " ++
          "automatic one is shave_kick_full_board.mstar_auto, at Lean's W"))])
      else ir
    blk.mergeObj (Json.mkObj [("W", (k.p.W : Json)), ("g", (k.p.g : Json)),
      ("mstar_auto", if k.uniformOnly then Json.null else (k.auto : Json)),
      ("thresholds", Json.mkObj (kicked.map fun (s, f) => (s.label, match f with
        | .b2r _ => (threshold k.auto f : Json) | _ => Json.null))),
      ("census", censusJson k.census),
      ("census_status", Json.str ("printed: KickBoardQ.scopedCensus, Shor.AF.KRec.census with KRec.compC summed " ++
        "over the run's AF sites (KickBoardQ.roots); equality with the lowered circuit is checked by cells, not proved")),
      ("rounding", Json.mkObj [("bound", ratJson k.rounding), ("claim", ratJson k.share),
        ("rule", Json.str (if k.uniformOnly then "pi_up * sites / 2^W (KRec.chooseB2u)"
          else "2 * pi_up * (sites/2 + sum unitsStar) / 2^W (KRec.chooseB2r)")),
        ("claimed", ratJson k.claimed),
        ("share_rule", Json.str ("the pool 1/200 less the claims (the AQFT driver's allowance) and the gradient's " ++
          "preparation min(pool/10, (pool - claimed)/2), halved when Ross-Selinger rotations remain " ++
          "(full_board_primitive.divide)"))]),
      ("params_status", Json.str ("Lean: KickBoardQ.choose (W, g, mstar and the census over every round and " ++
        "transform at n = 2048); the consumer prices the same (shave_kick_scoped.price_scoped)")),
      ("qubits", Json.mkObj [("Q", (k.Q : Json)), ("strict", ((k.Q + 1 : ℕ) : Json)),
        ("convention", Json.str "board"), ("synthesis", Json.str "RS"), ("status", Json.str status),
        ("rule", Json.str "base registers + the resident catalyst + the largest window (KickBoardQ.boardQ)"),
        ("base", (base k.circuit k.coherent : Json)), ("catalyst", (k.cat : Json)), ("carries", (k.car : Json)),
        ("windows", windowsJson k.windows),
        ("label", Json.str (if k.windows.any (·.1 == "controlled site (t + carries)") &&
            maxWindow k.windows == k.car + 1 then "A†, plus one clean qubit (owner ruling)"
          else "A†, catalyst register"))]),
      ("certificate", cert), ("kick_ir", ir)])

/-- The QFT scopes an AQFT driver replaces (its approximated roles: `work` the work transforms, `dataCarry` the
data + 1 transforms, `scratch` the scratch's): `Hybrid.J5Aqft.j5LowerRK` lowers them as the driver's choice, never
kicked. -/
def driverScopes (a : Option AqftDriver) : List KickLower.KScope :=
  match AqftDriver.canon a with
  | none => []
  | some a => (if a.work.isExact then [] else [.qftWork]) ++ (if a.dataCarry.isExact then [] else [.qftData]) ++
      (if a.scratch.isExact then [] else [.qftScratch])

/-- The QFT scope of a banded family (`ShaveRule.approxFamilies`' names). -/
def bandScope : String → Option KickLower.KScope
  | "data" => some .qftData | "work" => some .qftWork | "scratch" => some .qftScratch
  | "exponent" => some .qftExponent | _ => none

/-- The construction a mixed circuit lowers per multiplication: the driver's core, banded beside it
(`j5AqftCoreRKB`) when a family is banded. -/
def mixedCore (banded : Bool) : String :=
  if banded then "Hybrid.J5Aqft.j5AqftCoreRKB" else "Hybrid.J5Aqft.j5AqftCoreRK"

/-- **D4's peaks on the mixed policy J5 board** (`D4_mixed21`, `ShaveJ5AqftKickPeakLabel`): `(theorem, bridge)` when
one of them covers the printed choice exactly. Every case: the policy board (not the tree), the canonical driver with
the menu's parameter rule (`OptIn.aqftParameter`), one form on every scope at the one-qubit negation (`stmtForm`),
`4 ≤ W ≤ 64`, `stmtQ = Q`, `choose`'s drop list the bridge's. Coherent: no band, the benchmark exponent width
(`j5DriverCoh_printed`). Semiclassical: the data-carry role exact; no band (`j5DriverSemi_printed`), or the work family
banded alone with the work role exact (`j5DriverWorkBand_printed`, the band's positive cut). Anything else: none. -/
def mixedCovered (P : ShorLoweringPolicy) (board : String) (σ : KickLower.KScopes) (aqft : Option AqftDriver)
    (bands : List String) (k : FullKick) : Option (String × String) :=
  match AqftDriver.canon aqft, stmtForm P .j5 false σ with
  | some a, some f =>
    let ch := AFSym.Driver.roleChoice a
    if treeOf board || k.circuit != .j5 || !OptIn.aqftParameter (some a) || !(4 ≤ k.p.W && k.p.W ≤ 64) then none
    else if k.coherent then
      if bands.isEmpty && stmtQ .j5Coh f k.p.W == k.Q then
        some ("Hybrid.J5Aqft.j5AqftK_coherent_peak2048", "Shor.AF.KickBoardQ.j5DriverCoh_printed")
      else none
    else if ch .dataCarry != .exact || stmtQ .j5Semi f k.p.W != k.Q then none
    else if bands.isEmpty then
      some ("Hybrid.J5Aqft.j5AqftK_semiclassical_peak2048", "Shor.AF.KickBoardQ.j5DriverSemi_printed")
    else if bands == ["work"] && ch .work == .exact then
      some ("Hybrid.J5Aqft.j5AqftK_workBand_peak2048", "Shor.AF.KickBoardQ.j5DriverWorkBand_printed")
    else none
  | _, _ => none

/-- The label's status on a mixed circuit (the driver's transforms beside kick forms): D4's peak where `mixedCovered`
names one, else derived. The peak only: the run's correctness is the certificate's (`certificate_status`; on the
coherent readout the multiplier chain's, separate from the final exponent transform). -/
def mixedStatus (P : ShorLoweringPolicy) (board : String) (σ : KickLower.KScopes) (aqft : Option AqftDriver)
    (bands : List String) (drop : List KickLower.KScope) (k : FullKick) : String × String :=
  let core := mixedCore !bands.isEmpty
  match mixedCovered P board σ aqft bands k with
  | some (thm, bridge) =>
    (thm, s!"Lean-certified: Q = {k.Q}: {thm} with {bridge} (lane D4; the policy board, every admissible policy, " ++
      "the one-qubit negation, one form on every scope, 4 <= W <= 64, the canonical driver under the menu's " ++
      s!"parameter rule; the circuit J5 with the approximate-QFT driver in kick form, {core} per multiplication, " ++
      s!"the driver's{if bands.isEmpty then "" else " and the banded work family's"} transforms " ++
      s!"({", ".intercalate (drop.map (·.label))}) never kicked and out of the census): the printed circuit at " ++
      s!"Lean's W = {k.p.W}, g = {k.p.g} peaks at Q = {k.Q}" ++
      (if k.coherent then s!" at the benchmark instance (N = 2^2047 + 1: referenceXWidth = exponent_bits = {rounds}); " ++
          "not a claim for every 2048-bit modulus (no theorem states the 4,096-qubit exponent register here)"
        else " at every 2048-bit N") ++
      "; the peak only: the run's correctness is certificate_status's" ++
      (if k.coherent then " (the coherent multiplier chain, not the final exponent transform)" else ""))
  | none => ("none (derived)",
    s!"derived (not Lean-certified): J5 with the approximate-QFT driver in kick form ({core}): " ++
      s!"the driver's and the banded families' transforms ({", ".intercalate (drop.map (·.label))}) are not kicked and " ++
      "leave the census, their allowances claimed once from the pool; the " ++
      s!"kick-form peak at Lean's W = {k.p.W} by the window rule (KickBoardQ.boardQ); no peak theorem covers this " ++
      "mixed choice (D4's peaks, Hybrid.J5Aqft.j5AqftK_*_peak2048, take the policy board, one form on every scope, " ++
      "the parameter rule, an exact data-carry role on the semiclassical readout and no band but the work family's)")

/-- A composition whose kick census this printer does not compute: no figure is stated (fail closed). -/
def refusedLabel (why : String) (lab : Json) : Json :=
  let oldQ := (lab.getObjValAs? Nat "qubits").toOption.getD 0
  let oldLean := (lab.getObjValAs? Nat "lean_qubits").toOption.getD oldQ
  lab.mergeObj (Json.mkObj [("qubits_plain", (oldQ : Json)), ("lean_qubits_plain", (oldLean : Json)),
    ("qubits", Json.null), ("lean_qubits", Json.null), ("qubits_strict", Json.null), ("theorem", Json.str "none (derived)"),
    ("lean_qubits_status", Json.str s!"not stated: {why}"), ("qubits_status", Json.str s!"not stated: {why}")])

/-- **The full board's kick figures** over `KickDoc.attestKick`'s document: unchanged without a full-board kick
form, and on the quotient board. `drop`: the scopes the AQFT driver replaces (`driverScopes`; a mixed circuit,
derived). `refuse`: a composition whose census is not computed here (no figure is printed). -/
def attestFullBoard (P : ShorLoweringPolicy) (t : ShorLoweringTree) (fullBoard : String) (prim : PrimitiveSynthesis)
    (l : PhaseLeaf) (d : FullRunDesign) (plainHybrid : Bool) (doc : Json) (drop : List KickLower.KScope := [])
    (refuse : Option String := none) (aqft : Option AqftDriver := none) (cut : Option CutSpec := none)
    (routeA : Bool := true) : Json :=
  let σ := KickLower.KScopes.ofDecl false prim l d
  if (fullBoard.splitOn "quotient").length > 1 || !(fullBoardScopes fullBoard).any (fun s => (σ s).isSome) then doc
  else if let some why := refuse then
    let doc := onFullBoard (fun o => match o.getObjVal? "qubit_label" with
      | .ok lab => o.mergeObj (Json.mkObj [("qubit_label", refusedLabel why lab)])
      | .error _ => o) doc
    match doc.getObjVal? "shave_kick_full_board" with
    | .ok blk => doc.mergeObj (Json.mkObj [("shave_kick_full_board", blk.mergeObj (Json.mkObj [
        ("params_status", Json.str s!"not computed: {why}"),
        ("qubits", Json.mkObj [("Q", Json.null), ("status", Json.str s!"not stated: {why}")])]))])
    | .error _ => doc
  else
    -- the AQFT driver's allowance and, beside it, the banded families' (each claimed once, from the pool first, as the
    -- driver's record `AFSym.Driver.recordJson` and the band's `qft_band` state them)
    let bands := ShaveRule.approxFamilies d
    let claimed : Option ℚ := if drop.isEmpty then some 0 else
      match aqft.bind (fun a => (AFSym.Driver.driverRows (!coherentOf fullBoard) a).toOption) with
      | some rows => some (AFSym.Driver.driverLedger rows + (bands.map fun e => ceilingQ e.2).sum)
      | none => none
    let k := claimed.bind fun cl => choose P t fullBoard σ drop cl cut
    let st := k.map fun k => if drop.isEmpty then qStatus P fullBoard σ plainHybrid k routeA
      else mixedStatus P fullBoard σ aqft (bands.map (·.1)) drop k
    let doc := onFullBoard (fun o => match o.getObjVal? "qubit_label" with
      | .ok lab => o.mergeObj (Json.mkObj [("qubit_label", kickLabel st k lab)])
      | .error _ => o) doc
    match doc.getObjVal? "shave_kick_full_board" with
    | .ok blk =>
      let blk := if drop.isEmpty then blk else blk.mergeObj (Json.mkObj [("driver_scopes", Json.mkObj
        [("scopes", Json.arr (drop.map (fun s => Json.str s.label)).toArray),
         ("status", Json.str ("the AQFT driver's transforms and the banded families' (beside the driver): not kicked, " ++
           "not in the census, their rotations Ross-Selinger")),
         ("claimed", Json.mkObj ([("driver", match aqft.bind (fun a =>
              (AFSym.Driver.driverRows (!coherentOf fullBoard) a).toOption) with
            | some rows => ratJson (AFSym.Driver.driverLedger rows) | none => Json.null)] ++
           bands.map fun e => (e.1, ratJson (ceilingQ e.2)))),
         ("band_bound_convention", Json.str ("a banded family is charged its allowance (max_error), once; the " ++
           "qft_band record's bound_upper is Hybrid.QftBand.ctBound (44/7 times the dropped turns, rounded up to 9 " ++
           "decimals), the consumer's 2 pi_up times the same turns: they differ by the bound on pi (44/7 against " ++
           "2 pi_up, a ratio of 1.0004), both below the allowance"))])])
      doc.mergeObj (Json.mkObj [("shave_kick_full_board",
        blockJson fullBoard (fun s => if drop.contains s then none else σ s)
          ((st.map (·.2)).getD "derived (not Lean-certified): no gradient width fits") blk k)])
    | .error _ => doc

/-- How the cut record lowers each slot (`afCutSlotK`: truncated CT, or a Ross–Selinger leading-bit / classic plan;
`afMemberSlotK`: a comparator member's truncated CT). -/
def hybridCut : Option HybridCut → SlotCut
  | none => .exact
  | some (.truncated t) => .trunc t
  | some (.leadingBit _) | some (.classic _) => .rs

def memberCut : Option ℕ → SlotCut
  | none => .exact
  | some t => .trunc t

/-- **The hybrid's cut / flag-carry run** at the effective cut record (`AqftDriver.mergeInto` of the declared cuts and
the driver's roles) and the Step-3 choice: the slots' lowering, the cuts' ledger (`Shave.cutLedger`, claimed from the
pool), `none` for the plain run (no record, borrowed helper). -/
def cutSpecOf (eff : Option HybridApproxCT) (flag : Bool) (ledger : Option ℚ := none) : Option CutSpec :=
  match eff with
  | some a =>
    let cut : CutSlot → SlotCut
      | .t1 => hybridCut a.t1 | .t2 => hybridCut a.t2 | .t5 => hybridCut a.t5
      | .wide => memberCut a.wide | .carry => memberCut a.carry | .accum => memberCut a.accum
      | .low => memberCut a.low | _ => .exact
    some { cut := cut, flag := flag, ledger := ledger.getD (IR.HRSHybrid.Shave.cutLedger a flag), cuts := true }
  | none => if flag then some { flag := true, cuts := false } else none

/-! ## The hybrid's work band (D1tree `WorkBand.md`, CutsPrice `workband/`)

An approximate Ross–Selinger `work` family on the HRS-PP-hybrid is the AF band on the hybrid's two work CT slots: with
both slots free (no declared `t1` / `t5`, no `work` driver role; `R:approx-ct-not-stacked`, `R:aqft-not-stacked`), the
banded run is the cut run at the effective record `t1 = t5 = truncated c` (`Shor.AF.SF17h.work_merge`,
`work_printed_eq`, `work_provider_eq`), `c` the least cut whose family bound (2 · 4095 transforms on 2347 qubits)
fits the family's `max_error` (`Hybrid.QftBand.cutFor`, Lean's `44/7` `ctBound`). One charge (`work_ledger`,
`work_charge`): the declared cuts' ledger plus the family's `max_error`, i.e. the effective ledger plus the unused slack;
never the effective ledger plus the ceiling again. -/

/-- The hybrid work family's transforms: `qft1` and `qft5` on the 2347-qubit work register, once per round. -/
def hybridWorkSites : List (ℕ × ℕ) := [(workW, 2 * rounds)]

def ceilingQ (e : ErrorCeiling) : ℚ := (e.units : ℚ) / 10 ^ e.scale

/-- `Hybrid.QftBand.familyBound` / `cutFor` (equal by `rfl` in the test file; `ShaveQftBand` is not linked here). -/
def bandBound (sites : List (ℕ × ℕ)) (c : ℕ) : ℚ := (sites.map fun s => (s.2 : ℚ) * ArithmeticAQFT.ctBound s.1 c).sum

def bandCut (maxErr : ℚ) (sites : List (ℕ × ℕ)) : Option ℕ :=
  (List.range' 1 4096).find? fun c => decide (bandBound sites c ≤ maxErr)

/-- The declared design's hybrid work band: its ceiling and resolved cut, when the work family is the design's only
approximate family. -/
def hybridWorkBand? (d : FullRunDesign) : Option (ErrorCeiling × ℕ) :=
  match ShaveRule.approxFamilies d with
  | [("work", e)] => (bandCut (ceilingQ e) hybridWorkSites).map fun c => (e, c)
  | _ => none

/-- The declared cut record (the driver's roles merged in) has both work slots free. -/
def workSlotsFree (a : Option HybridApproxCT) : Bool :=
  match a with
  | some a => a.t1.isNone && a.t5.isNone
  | none => true

/-- **The hybrid's effective cut record** (`SF17h.workCuts`): the declared record with the driver merged in, and the
work band's cut on the two work slots. -/
def hybridEffective (aqft : Option AqftDriver) (approxCT : Option HybridApproxCT) (d : FullRunDesign) :
    Option HybridApproxCT :=
  let base := AqftDriver.mergeInto aqft (HybridApproxCT.canon approxCT)
  match hybridWorkBand? d with
  | some (_, c) => some { base.getD {} with t1 := some (.truncated c), t5 := some (.truncated c) }
  | none => base

/-- The run's one cut charge: the effective record's ledger, or with the work band the declared record's ledger plus
the family's `max_error` (`SF17h.work_charge`). -/
def hybridLedger (aqft : Option AqftDriver) (approxCT : Option HybridApproxCT) (d : FullRunDesign) (flag : Bool) : ℚ :=
  let base := AqftDriver.mergeInto aqft (HybridApproxCT.canon approxCT)
  match hybridWorkBand? d, hybridEffective aqft approxCT d with
  | some (e, _), _ => IR.HRSHybrid.Shave.cutLedger (base.getD {}) flag + ceilingQ e
  | none, some a => IR.HRSHybrid.Shave.cutLedger a flag
  | none, none => 0

open Lean (toJson) in
/-- The hybrid work band's `qft_band` record: the family, its transforms, the cut on the two work slots, the bound,
the effective record and the one charge. -/
def hybridBandJson (aqft : Option AqftDriver) (approxCT : Option HybridApproxCT) (d : FullRunDesign) (flag : Bool) :
    Json :=
  match hybridWorkBand? d, hybridEffective aqft approxCT d with
  | some (e, c), some a =>
    let base := AqftDriver.mergeInto aqft (HybridApproxCT.canon approxCT)
    let ratStr (q : ℚ) : String := s!"{q.num}/{q.den}"
    Json.mkObj [("families", Json.arr #[Json.mkObj [("family", Json.str "work"),
        ("max_error", Json.str s!"{e.units}e-{e.scale}"),
        ("sites", Json.arr (hybridWorkSites.map fun (w, n) => Json.mkObj [("w", toJson w), ("calls", toJson n)]).toArray),
        ("cut", toJson c), ("cut_param", Json.str "t1 = t5 = truncated cut (the hybrid's work CT slots)"),
        ("bound", Json.str (ratStr (bandBound hybridWorkSites c)))]]),
      ("rule", Json.str ("c is the least cut >= 1 with calls * ctBound(2347, c) <= the family's max_error " ++
        "(Hybrid.QftBand.cutFor, ApproxQFT.ctBound with 44/7)")),
      ("transform", Json.str ("Hybrid.AFCut.afCutProvider at the effective record: qft1 and qft5 are " ++
        "approxCTWith (afMiddle L) cut, qft2, the comparator members and the roots unchanged " ++
        "(Shor.AF.SF17h.work_printed_eq, work_provider_eq; D1tree WorkBand)")),
      ("effective_cuts", a.json), ("declared_cuts", match base with | some b => b.json | none => Json.null),
      ("charge", Json.mkObj [("rule", Json.str ("one charge: the declared cuts' ledger plus the family's max_error " ++
          "(Shor.AF.SF17h.work_ledger, work_charge): the effective ledger already holds the work bound, only the " ++
          "unused slack is added")),
        ("declared_ledger", Json.str (ratStr (IR.HRSHybrid.Shave.cutLedger (base.getD {}) flag))),
        ("effective_ledger", Json.str (ratStr (IR.HRSHybrid.Shave.cutLedger a flag))),
        ("claimed", Json.str (ratStr (hybridLedger aqft approxCT d flag)))]),
      ("status", Json.str "derived: the band's bound is proved per family; the price composes it (one charge)")]
  | _, _ => Json.null

/-- The cut / flag run's lowerer, its board arguments and its correctness certificate (K20b on the policy board,
D1tree `Tree17h` on the tree: every effective record and both Step 3s). -/
def cutCircuit (tree coh cuts : Bool) : String × String :=
  let lw := if tree then "P t (ofTreeShaved P t)" else "P .bands (ofPolicyShaved P)"
  (s!"Shor.IR.HRSHybrid.ShaveKick.af{if cuts then "Cut" else "Flag"}{if coh then "Coherent" else "Measured"}HybridLK",
    s!"{lw} sigma p{if cuts then " a flag" else ""}")

def cutCertificate (tree coh cuts merged : Bool) : String × String :=
  let thm := s!"Shor.AF.{if tree then "tree_" else ""}{if cuts then "cut" else "flag"}_{if coh then "coherent" else "measured"}_kick"
  let stmt := s!"KickCert.{if cuts then "Cut" else "Flag"}Hybrid{if coh then "Coherent" else "Measured"}KickCorrectStmtL"
  let (lw, args) := cutCircuit tree coh cuts
  let bound := if cuts then "the cut reference's bound (cutBoundRef Lw a flag)" else "the reference's"
  (thm, s!"certified: {thm} : {stmt} {if tree then "P t (ofTreeShaved P t)" else "P .bands (ofPolicyShaved P)"}" ++
    s!"{if cuts then " a flag" else ""} ({if tree then "D1tree Tree17h" else "K20b"}; the circuit {lw} {args}" ++
    s!"{if cuts then " at the effective cut record a (shave_kick_full_board.effective_cuts)" else ""}" ++
    s!"{if merged then ", the AQFT driver's roles merged into it (Shor.AF.SF17h.merged_cut_kick_eq: the circuit of the explicit record)" else ""}" ++
    s!", every admissible policy{if tree then " and tree" else ""}, odd N{if coh then ", QFTReserveOK" else ""}, " ++
    "the hybrid's model semantics), for every scope set and parameters with ScopesOK sigma p and every instance with " ++
    s!"KickSizeOK: success >= {bound} - 2 epsOf(the circuit's ledger)")

/-- **The cut / flag hybrid's kick block names its own circuit** (`D1tree/DriverMerge.md`, `G/FROM_K_17h.md`): the
lowerer at the effective cut record (`afCut…HybridLK`) or the flag-only run (`afFlag…HybridLK`), the record as
`cut_ledger.declaration` prints it, `kick_ir` as a reference to that circuit at the printed arguments, and the
correctness certificate of exactly that circuit (`cutCertificate`). -/
def cutBoard (fullBoard : String) (eff : Option HybridApproxCT) (flag merged : Bool) (doc : Json) : Json :=
  match doc.getObjVal? "shave_kick_full_board" with
  | .error _ => doc
  | .ok blk =>
    let coh := coherentOf fullBoard
    let tree := treeOf fullBoard
    let cuts := eff.isSome
    let (lw, args) := cutCircuit tree coh cuts
    let cert := cutCertificate tree coh cuts merged
    let ir := Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "lowerer-reference"),
      ("lowerer", Json.str lw), ("arguments", Json.str args),
      ("sigma", blk.getObjValD "forms"), ("W", blk.getObjValD "W"), ("g", blk.getObjValD "g"),
      ("mstar", blk.getObjValD "thresholds"), ("a", match eff with | some a => a.json | none => Json.null),
      ("flag", Json.bool flag), ("mode", Json.str ".gadget"),
      ("why", Json.str ("the hybrid's symbolic kick templates are not built (KSym covers J5); the circuit is the " ++
        "named Lean definition at these arguments, whose census is shave_kick_full_board.census"))]
    let blkCert := (blk.getObjValD "certificate").mergeObj (Json.mkObj [("status", Json.str cert.2)])
    let doc := relabel cert none doc
    doc.mergeObj (Json.mkObj [("shave_kick_full_board", blk.mergeObj (Json.mkObj [
      ("lowerer", Json.str s!"{lw} ({args})"),
      ("effective_cuts", match eff with | some a => a.json | none => Json.null),
      ("effective_cuts_source", Json.str ("AqftDriver.mergeInto (the declared cuts with the driver's roles merged), as " ++
        "cut_ledger.declaration prints it")),
      ("hybrid_step3", Json.str (if flag then "flag_carry" else "borrowed_helper")),
      ("certificate", blkCert), ("kick_ir", ir)]))])

/-- **The kick blocks of a `.shave` document** (`KickDoc.attestKick`) with the full board's figures. `aqft`: the
declared AQFT driver (on J5 its roles' transforms leave the census, `driverScopes`; on the hybrid it merges into the
cuts). On the hybrid, the cuts (`approxCT`, merged with the driver) and the flag-carry Step 3 (`flag`) select the cut
run (`cutSpecOf`, `cutBoard`); `routeA`: the declared `a = −M` route is route A. A kick form beside banded families
without the driver, or on the hybrid, states no figure (fail closed). -/
def attestKick (P : ShorLoweringPolicy) (t : ShorLoweringTree) (board fullBoard : String)
    (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) (doc : Json) (plainHybrid : Bool := true)
    (aqft : Option AqftDriver := none) (cuts : Bool := false) (approxCT : Option HybridApproxCT := none)
    (flag : Bool := false) (routeA : Bool := true) : Json :=
  let _ := cuts
  let hybrid := (fullBoard.splitOn "hybrid").length > 1
  let driver := (AqftDriver.canon aqft).isSome
  let bands := ShaveRule.approxFamilies d
  -- the work band on the two free work slots, the work transforms not kicked (`SF17h.work_provider_eq`)
  let workBand := hybrid && (hybridWorkBand? d).isSome &&
    workSlotsFree (AqftDriver.mergeInto aqft (HybridApproxCT.canon approxCT)) &&
    (KickLower.KScopes.ofDecl false prim l d .qftWork).isNone
  let eff := if hybrid then hybridEffective aqft approxCT d else none
  let cut := if hybrid then cutSpecOf eff flag (some (hybridLedger aqft approxCT d flag)) else none
  let refuse :=
    if hybrid && !bands.isEmpty && !workBand then
      some ("a kick form beside banded (approximate Ross-Selinger) families on the HRS-PP-hybrid other than the work " ++
        "family on its two free work slots: the kick census of those banded transforms is not computed by this printer")
    else if !hybrid && !bands.isEmpty && !driver then
      some ("a kick form beside banded (approximate Ross-Selinger) families without the AQFT driver: the kick " ++
        "census of the banded twiddles is not computed by this printer")
    else if !hybrid && bands.any (fun e => (bandScope e.1).isNone) then
      some "a banded family outside the J5 board's transforms"
    else none
  -- beside the driver (`Hybrid.J5Aqft.j5AqftCoreRKB`) a banded family is the banded AF QFT, never kicked, as a role;
  -- on the hybrid the driver's roles are cuts (`cutSpecOf`), in the census
  let drop := if hybrid then [] else driverScopes aqft ++ bands.filterMap (bandScope ·.1)
  let doc := attestFullBoard P t fullBoard prim l d plainHybrid
    (KickDoc.attestKick P t board fullBoard prim l d doc plainHybrid) drop refuse aqft cut routeA
  if hybrid && cut.isSome && refuse.isNone then cutBoard fullBoard eff flag driver doc else doc

end KickBoardDoc
end AF
end Shor
