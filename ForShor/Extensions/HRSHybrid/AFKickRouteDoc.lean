import ForShor.Emit.Reflect.AFKickBoardDoc
import ForShor.Extensions.HRSHybrid.ShaveCutTemplates

/-! # Derived pricing inputs for the hybrid's declared `cmpLowM` alternatives (#24)

The full executables supply the hybrid provider. Keep this out of the core executables.
There is no B circuit: the run's ordinary IR and `theorem_plain` describe the unkicked baseline only.
-/

namespace Shor.AF.KickRouteDoc
open Lean (Json)
open KickBoardQ KickBoardDoc KickLower KRec

/-- The provider's other slots, before grouping. `cmpLow` can be cut; `cmpLowM` is replaced separately. -/
private def rootsFor (a : HybridApproxCT) (slot : Hybrid.Slot) : List Root :=
  let (x, z) := Hybrid.slotWidths dataW workW 0 slot
  let product (s : KScope) (ctrl : Bool) := [Root.mk s false (x - 1) (z - 1) false false ctrl rounds]
  let transform (s : KScope) (cut : Option HybridCut) :=
    match cut with
    | none => ctRoots s x rounds
    | some (.truncated n) => (ctRoots s x rounds).map fun r => { r with a := min r.a n, b := min r.b n }
    | some (.leadingBit _) | some (.classic _) => []
  let member (n : Option ℕ) := transform .qftComparator (n.map HybridCut.truncated)
  match slot with
  | .load => product .step1 true
  | .subtract => product .step2 false
  | .unload => product .step5 true
  | .site3 => product .hybridSite false
  | .site4Low | .site4High => product .step4 false
  | .qft1 => transform .qftWork a.t1
  | .qft2 => transform .qftData a.t2
  | .qft5 => transform .qftWork a.t5
  | .cmpWide => member a.wide
  | .cmpCarry => member a.carry
  | .cmpAccum => member a.accum
  | .cmpLow => member a.low
  | .cmpLowM => []

/-- `shave_route.scaled_member_census` on the shared gradient. The grids use the leaf directly,
without a policy recursion or compensation taps. B-ext's exact multiplier is outside the kick ledger. -/
private def scaled (route : ScaledCatalyticRoute) (ms : ℕ) : KCensus :=
  sumC ((splitNodes workW).map fun ((l, r), n) => scaleC n <| match route with
    | .leafY => leafC false ms l r false
    | .extendedHalf => leafC false ms l (l + r) false
    | .partialProductKicks => { site := l * r, ands := l * r }
    | .inPlaceMultiply => {})

private def extraWindows (route : ScaledCatalyticRoute) (car : ℕ) : List (String × ℕ) :=
  match route with
  | .extendedHalf => [("B-ext rows (extension + carries)", workW / 2 + car),
      ("B-ext multiplier (grow's workspace)", workW / 2 + 2 * workW - 1)]
  | .partialProductKicks => [("B-pp partial product (t + carries)", 1 + car)]
  | _ => []

private def chooseB (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes)
    (route : ScaledCatalyticRoute) (coh flag : Bool) (eff : Option HybridApproxCT) : Option FullKick := do
  let slots := if flag then Hybrid.callSlotsFlag false else Hybrid.callSlots false
  let rs := collect (slots.flatMap (rootsFor (eff.getD {})) ++ if coh then qftRoots .qftExponent rounds 1 else [])
  let calls := rounds * slots.count .cmpLowM
  let cen := fun ms => scopedCensus P t σ rs ms + scaleC calls (scaled route ms)
  let claimed := IR.HRSHybrid.Shave.cutLedger (eff.getD {}) flag
  let budget := share true claimed
  let (p, ms) ← chooseB2r cen none budget
  let c := cen ms
  let cat := layoutCat σ p.W
  let car := layoutCar σ p.W
  let w := windowsOf P t σ rs
  let win := windowList .hybrid coh car { w with any := true, ctrl := w.ctrl || route == .partialProductKicks }
    ++ extraWindows route car
  return {
    circuit := .hybrid
    coherent := coh
    uniformOnly := false
    p := p
    auto := ms
    census := c
    share := budget
    rounding := rounding p c
    cat := cat
    car := car
    windows := win
    Q := base .hybrid coh + cat + maxWindow win
    claimed := claimed }

/-- Replace the full-board kick attribution only. The PP record, selections and plain IR are independent. -/
def attest (P : ShorLoweringPolicy) (t : ShorLoweringTree) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (d : FullRunDesign) (route : ScaledCatalyticRoute) (flag : Bool) (eff : Option HybridApproxCT) (doc : Json) : Json :=
  if route == .inPlaceMultiply || !(doc.getObjVal? "shave_kick_full_board").isOk then doc else
  let blk := doc.getObjValD "shave_kick_full_board"
  let board := (blk.getObjValAs? String "board").toOption.getD ""
  let σ := KScopes.ofDecl false prim l d
  let valid := d.comparator.any (fun q => q.backend == .catalytic) && (ShaveRule.approxFamilies d).isEmpty
  let k := if valid then chooseB P t σ route (coherentOf board) flag eff else none
  let why := s!"derived: {route.label} cmpLowM declaration only; no Lean circuit, correctness or peak theorem. " ++
    "Q and T: shave_kick_scoped.price_scoped with shave_route.scaled_member_census" ++
    if route == .extendedHalf then "; multiplier charged separately at 4 T per exact AND" else ""
  let refusal := "no route price: requires a catalytic comparator, no bands and a fitting gradient"
  let rule := "base + resident catalyst + maximum of declared route windows (board, RS; strict +1)"
  let doc := onFullBoard (fun o =>
    let lab := o.getObjValD "qubit_label"
    let plain := lab.mergeObj (Json.mkObj [("qubits", lab.getObjValD "qubits_plain"),
      ("lean_qubits", lab.getObjValD "lean_qubits_plain")])
    let label := match k with
      | none => (refusedLabel refusal plain).setObjVal! "kick" .null
      | some value => kickLabel (some ("none (derived)", why)) (some value) plain
    let label := label.mergeObj (Json.mkObj [("lean_qubits_rule", .str rule), ("scope", .str why)])
    o.mergeObj (Json.mkObj [("certificate", .str "derived"), ("certificate_status", .str why), ("qubit_label", label)])) doc
  let fresh := (KickDoc.fullBoardKickJson board σ).mergeObj (Json.mkObj [
    ("lowerer", .str s!"declaration-only: {route.label} (no kick lowerer)"),
    ("certificate", Json.mkObj [("status", .str why), ("peak", .str why)]),
    ("kick_ir", Json.mkObj [("schema", .str "forshor.kick-ir/v1"), ("representation", .str "omitted"), ("why", .str why)]),
    ("hybrid_step3", .str (if flag then "flag_carry" else "borrowed_helper")),
    ("effective_cuts", (eff.map HybridApproxCT.json).getD .null)])
  let out := blockJson board σ why fresh k
  let out := match k with
    | none => out.mergeObj (Json.mkObj [("why", .str refusal),
        ("params_status", .str why), ("qubits", Json.mkObj [("Q", .null), ("status", .str "not stated")])])
    | some _ => out.mergeObj (Json.mkObj [("params_status", .str why),
        ("census_status", .str "derived: provider slots with cmpLowM replaced; excludes exact multiplier ANDs"),
        ("rounding", (out.getObjValD "rounding").setObjVal! "share_rule" (.str "cutLedger once before preparation and the RS/B2 split")),
        ("qubits", (out.getObjValD "qubits").setObjVal! "rule" (.str rule))])
  KickDoc.attestRoute route (doc.setObjVal! "shave_kick_full_board" out)

end Shor.AF.KickRouteDoc
