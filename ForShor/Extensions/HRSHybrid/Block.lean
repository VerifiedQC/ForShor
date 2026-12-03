import ForShor.Extensions.HRSHybrid.Verify
import ForShor.Emit.IR.Json
import ForShor.ShorVerification.Framework.ComparatorChoice
import ForShor.ShorVerification.Implementation.Lowerer.Balanced
import ForShor.ShorVerification.Submission.Correct

/-!
# The `hybrid` block of a policy document

`forshor.hybrid/v1`, printed beside the unchanged reference `ir` only when the submission declares
`submittedComparator := .hrsPPHybrid` (`Submission/PolicyMain.lean`). It carries

* the convention: an odd modulus (valuation 0), the 2048-bit widths of ForShor's reference layout, the
  number of rounds; never the even representative `2^2047`;
* the provider (`balanced`, or `stacked` with a cut `work`/`data` slot) and the family templates,
  the comparator's four `a = 1` members (`cmpWide`, `cmpCarry`, `cmpAccum`, `cmpLow`: `qft` or
  `approx_qft(t)`) and its `a = −M` member (`cmpLowM`: `scaled_qft`, exact only) included;
* the pools the core runs on (`1 + max reserveNeed` over its `PoolFit` sites, as `canonicalPools`);
* `ir`: the hybrid templates (`forshor.ir/v1`); they call the reference `ir`'s templates by name and
  ship no copy of them;
* `census`: the core's sites per round, in execution order (slot, family, step, template, cutoff,
  widths, direction) and grouped, equal to `Hybrid.hybridRows` and to the `siteList` of a 2048-bit
  odd-modulus reference context; the skeleton ops;
* `checks`: what was compared, at which instances, against which definitions of the hybrid's modules
  (`hybrid/`, built and axiom-checked with this repository), and where those modules are.

Not emitted here (the consumer computes them): the qubit timeline and static layout (from the
hybrid's proved `CoreTerms`), the error ledger of the approximate CT.
-/

open Lean (Json)

namespace Shor
namespace IR
namespace HRSHybrid

open Hybrid

/-- The template of one `work`/`data` slot under a submitted cutoff: `truncated` is `approx_qft`,
`leadingBit` is `leading_qft`, none is ForShor's `qft`. -/
def slotOf : Option _root_.Shor.HybridCut → QftChoice
  | none => .exact
  | some (.truncated t) => .approx t
  | some (.leadingBit t) => .leading t
  | some (.classic m) => .classic m

/-- The shape a submission's declarations select: the balanced provider (the hybrid route is
`--balanced`), with each `work`/`data` slot's cutoff and each comparator
member's cutoff (`withCmp`) where declared. -/
def shapeOf (approxCT : Option HybridApproxCT) (step3 : HybridStep3 := .borrowedHelper) : Shape :=
  let flag := step3 == .flagCarry
  match approxCT with
  | none => ⟨true, .exact, .exact, .exact, {}, flag⟩
  | some a => ⟨true, slotOf a.t1, slotOf a.t2, slotOf a.t5, ⟨a.wide, a.carry, a.accum, a.low⟩, flag⟩

/-- The template and cutoff each transform slot must carry under the declarations, read from them
directly (not through `shapeOf`), with the slot's number of calls per round: `qft1`, `qft5` (work,
once), `qft2` (data, forward and adjoint), the comparator members `cmpWide` (×4: `A`, `A†` of the
compute–copy–uncompute, each `F ;; G ;; F†`), `cmpCarry` (×2), `cmpAccum` (×4: two stream bodies,
each `Fz ;; … ;; Fz†`), `cmpLow` (×2), and `cmpLowM` (`a = −M`, ×2, always `scaled_qft`). -/
def selectedSlots (approxCT : Option HybridApproxCT) (step3 : HybridStep3 := .borrowedHelper) :
    List (Hybrid.Slot × (String × Option ℕ) × ℕ) :=
  let cut : Option HybridCut → String × Option ℕ
    | none => ("qft", none)
    | some (.truncated t) => (approxName, some t)
    | some (.leadingBit t) => (leadingName, some t)
    | some (.classic m) => (classicName, some m)
  let member : Option ℕ → String × Option ℕ
    | none => ("qft", none)
    | some t => (approxName, some t)
  let a := approxCT.getD {}
  [(.qft1, cut a.t1, 1), (.qft2, cut a.t2, 2), (.qft5, cut a.t5, 1),
   (.cmpWide, member a.wide, if step3 == .flagCarry then 2 else 4), (.cmpCarry, member a.carry, 2),
   (.cmpAccum, member a.accum, 4),
   (.cmpLow, member a.low, 2), (.cmpLowM, (scaledName, none), 2)]

/-- **The declarations reach the census.** Every transform slot of the emitted rows carries exactly the
template and cutoff the declarations select (`selectedSlots`), as many times per round as the core
calls it. A cutoff the emitter dropped (emitted as `qft`) or applied to the wrong slot is refused here
by name, even though the templates and the hybrid's provider would still agree with each other. -/
def selectionCheck (approxCT : Option HybridApproxCT) (rows : List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ))
    (step3 : HybridStep3 := .borrowedHelper) : Except String Unit := do
  for (slot, want, k) in selectedSlots approxCT step3 do
    let got := (rows.filter (·.1 == slot)).map fun r => templateKey r.2.1
    if got.length != k || got.any (· != want) then
      throw s!"the emitted census does not carry the declared construction at {slotName slot}: \
        {repr got}, expected {k} × {repr want}"

def QftChoice.json : QftChoice → Json
  | .exact => Json.mkObj [("template", Json.str "qft")]
  | .approx t => Json.mkObj [("template", Json.str approxName), ("t", (t : Json))]
  | .leading t => Json.mkObj [("template", Json.str leadingName), ("t", (t : Json))]
  | .classic m => Json.mkObj [("template", Json.str classicName), ("t", (m : Json))]

/-- A representative odd 2048-bit modulus: every odd `N` in `[2^2047, 2^2047.5)` has the same widths,
rounds and census (the census depends on `(d, w, valuation)` only). -/
def oddModulus2048 : ℕ := 2 ^ 2047 + 1

def mkInstance (a N : ℕ) : Except String ShorOrderFindingInstance :=
  if h : (0 < a ∧ a < N) ∧ Nat.gcd a N = 1 then .ok ⟨a, N, h.1, h.2⟩
  else .error s!"no order-finding instance for a = {a}"

/-- The 2048-bit census: walked at the reference layout's widths, checked against `hybridRows` and
against the hybrid's `siteList` of the reference context (structure only, no lowering). -/
structure Census2048 where
  d : ℕ
  w : ℕ
  xW : ℕ
  pX : ℕ
  pZ : ℕ
  rows : List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ)
  walk : Walk
  /-- Per distinct balanced site `(template, xw, zw)`: does the lowerer's `siteGate L defaultRule` split at
  the pool capacities `(pX − 1, pZ − 1)` (else the balanced template takes its fallback, the unbalanced call)? -/
  balancedSplits : List (String × ℕ × ℕ × Bool)

/-- Whether a lowerer's balanced site splits a `(xw, zw)` product whose operands carry the capacities
`(xCap, zCap)` (`Balanced/Verify.lean`'s `splitTakenAt`, at given capacities): the site the lowerer's
own balanced circuit takes, `PhaseProductLowerer.Balanced.siteGate`. -/
def splitTakenWithL (L : PhaseProductLowerer) (controlled : Bool) (xw zw xCap zCap : ℕ) : Bool :=
  let xA := Reg.interval 1 xw
  let xR := Reg.interval (1 + xw) xCap
  let zA := Reg.interval (1 + xw + xCap) zw
  let zR := Reg.interval (1 + xw + xCap + zw) zCap
  if hx : Shor.Disjoint xA xR then
    if hz : Shor.Disjoint zA zR then
      let x := ExtReg.withReserve xA xR hx
      let z := ExtReg.withReserve zA zR hz
      let c : Shor.Balanced.Ctl := if controlled then .ctrl 0 else .none
      !Reflect.gateAgrees
        (PhaseProductLowerer.Balanced.siteGate L Shor.Balanced.defaultRule c ((1 : ℚ) / 4) x z)
        (c.gate ((1 : ℚ) / 4) x z)
    else false
  else false

/-- `splitTakenWithL` at a band policy. -/
def splitTakenWith (P : ShorLoweringPolicy) (controlled : Bool) (xw zw xCap zCap : ℕ) : Bool :=
  splitTakenWithL (PhaseProductLowerer.ofPolicy P) controlled xw zw xCap zCap

/-- The 2048-bit census and pools on the reference layout of a lowerer: the pools are `1 + max need`
over the core's sites for the lowerer's own reserve function (`poolNeedL`), the layout is the
lowerer's (`refContextL`). The balanced splits are decided by the lowerer's balanced site at those
pools (`splitTakenWithL`), as for a band policy. -/
def census2048L (Lw : PhaseProductLowerer) (shape : Shape) : Except String Census2048 := do
  let inst ← mkInstance 2 oddModulus2048
  let m := submissionPrecision
  let L := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let ctx := refContextL Lw inst m (inst.a % inst.N) (L.x.active.qubits.headD 0)
  if valuation ctx != 0 then throw "the representative modulus must be odd"
  let d := ctx.data.width
  let w := ctx.work.width
  let (pX, pZ) := poolNeedL Lw shape d w
  let (rows, wk) ← hybridRowsCheckL Lw shape inst.N d w pX pZ
  let entries := siteListOf shape shapeOnly shape.labels ctx
  if entries.map SiteEntry.row != rows then throw "2048: siteList rows differ from hybridRows"
  if (entries.map (·.adj)) != wk.sites.map (·.adjoint) then
    throw "2048: walked directions differ from siteList"
  let balanced := (rows.map fun r => ((templateKey r.2.1).1, r.2.2.1, r.2.2.2)).eraseDups.filter fun k =>
    k.1 == IR.Balanced.balancedName false || k.1 == IR.Balanced.balancedName true
  let splits := balanced.map fun k =>
    (k.1, k.2.1, k.2.2,
      splitTakenWithL Lw (k.1 == IR.Balanced.balancedName true) k.2.1 k.2.2 (pX - 1) (pZ - 1))
  return ⟨d, w, L.x.width, pX, pZ, rows, wk, splits⟩

/-- `census2048L` at a band policy. -/
def census2048 (P : ShorLoweringPolicy) (shape : Shape) : Except String Census2048 :=
  census2048L (PhaseProductLowerer.ofPolicy P) shape

/-- The tier's record: per probe, the checks run and their wall time. -/
def itemsJson (items : List Item) : Json :=
  Json.arr (items.map fun it => Json.mkObj [("probe", Json.str it.probe), ("check", Json.str it.check),
    ("passed", Json.bool true)]).toArray

/-- The `hybrid` block. -/
def blockJson (approxCT : Option HybridApproxCT) (measured : Bool)
    (items : List Item) (c : Census2048) (step3 : HybridStep3 := .borrowedHelper) : Json :=
  let shape := shapeOf approxCT step3
  let flag := shape.step3Flag
  let siteJson (p : (Hybrid.Slot × Hybrid.Template × ℕ × ℕ) × Bool) : Json :=
    let (r, adj) := p
    let (t, cut) := templateKey r.2.1
    Json.mkObj ([("slot", Json.str (slotName r.1)), ("family", Json.str (slotFamily r.1)),
      ("step", (slotStep r.1 : Json)), ("template", Json.str t), ("xw", (r.2.2.1 : Json)),
      ("zw", (r.2.2.2 : Json)), ("adjoint", Json.bool adj)] ++
      (cut.map (fun k => [("t", (k : Json))])).getD [])
  let groupJson (g : (Hybrid.Slot × Hybrid.Template × ℕ × ℕ) × ℕ) : Json :=
    let (r, k) := g
    let (t, cut) := templateKey r.2.1
    Json.mkObj ([("slot", Json.str (slotName r.1)), ("family", Json.str (slotFamily r.1)),
      ("step", (slotStep r.1 : Json)), ("template", Json.str t), ("xw", (r.2.2.1 : Json)),
      ("zw", (r.2.2.2 : Json)), ("perRound", (k : Json))] ++
      (cut.map (fun k => [("t", (k : Json))])).getD [])
  let rounds := c.xW
  Json.mkObj [
    ("schema", Json.str "forshor.hybrid/v1"),
    ("submitted_comparator", Json.str "HRS-PP-hybrid"),
    ("convention", Json.mkObj [("N", Json.str "odd"), ("valuation", (0 : Json)), ("d", (c.d : Json)),
      ("w", (c.w : Json)), ("xW", (c.xW : Json)), ("rounds", (rounds : Json)),
      ("note", Json.str "every odd modulus in [2^2047, 2^2047.5) has these widths, rounds and census; \
        the census of an even modulus differs (valuation > 0 adds P4c) and is never emitted")]),
    ("readout", Json.str (if measured then "semiclassical" else "coherent")),
    ("provider", Json.str (if shape.q1 == .exact && shape.q2 == .exact && shape.q5 == .exact then "balanced"
      else "stacked")),
    ("families", Json.mkObj ([("qft1", shape.q1.json), ("qft2", shape.q2.json), ("qft5", shape.q5.json),
      ("comparator", Json.str (if shape.cmp.any then "a = 1 members as in cmpWide, cmpCarry, cmpAccum, \
          cmpLow (approx_qft: SiteProvider.withCmp with approxCTWith (policyMiddle P pl) t; qft: exact); \
          scaled_qft (a = -M) on lowWork, exact only"
        else "exact: qft on wide, dataCarry, accum, lowWork; scaled_qft (a = -M) on lowWork")),
      ("cmpWide", (memberChoice shape.cmp.wide).json), ("cmpCarry", (memberChoice shape.cmp.carry).json),
      ("cmpAccum", (memberChoice shape.cmp.accum).json), ("cmpLow", (memberChoice shape.cmp.low).json),
      ("cmpLowM", Json.mkObj [("template", Json.str scaledName)])] ++
      (if flag then [("step3", Json.mkObj [("form", Json.str "flag_carry"),
        ("construction", Json.str "Hybrid.Step3.step3FlagG (SiteProvider.coreForFlag): constant \
          translation by -N on dataCarry ++ [flag] (cmpWide at flagWordOf, d+2, twice), the +N translation \
          on dataCarry controlled by the flag (cmpCarry twice, P3 at +2N/2^(d+1)), X flag; no helper, no \
          CNOT, one phase gradient")])] else []))),
    ("approx_ct", match approxCT with
      | none => Json.null
      | some a => a.json),
    ("pools", Json.mkObj [("X", (c.pX : Json)), ("Z", (c.pZ : Json)),
      ("rule", Json.str "1 + max over the core's PoolFit sites (roots, every transform split, P3, P4) of \
        Policy.reserveNeed at the grown widths; X = data.reserve[1, 1 + X), Z = work.reserve[1, 1 + Z) \
        (canonicalPools); balanced calls carry capacities X - 1, Z - 1")]),
    ("balanced_sites_2048", Json.arr (c.balancedSplits.map fun b => Json.mkObj [("template", Json.str b.1),
      ("xw", (b.2.1 : Json)), ("zw", (b.2.2.1 : Json)), ("xCap", ((c.pX - 1 : ℕ) : Json)),
      ("zCap", ((c.pZ - 1 : ℕ) : Json)), ("split_taken", Json.bool b.2.2.2)]).toArray),
    ("ir", docJson (HRSHybrid.doc shape measured)),
    ("entry", if measured then
        Json.mkObj [("template", Json.str roundName),
          ("schedule", Json.str "forshor.readout-loop/v1 (the reference document's readout, unchanged): \
            the multiply step of round j is hybrid_round(a, N, rounds, j, yW, workW, pX, pZ) on \
            (referenceControl, y, work, flag)")]
      else
        Json.mkObj [("template", Json.str shorName),
          ("outside_core", Json.mkObj [("H", (c.xW : Json)), ("X", (1 : Json)),
            ("exponent_iqft", Json.mkObj [("template", Json.str "qft"), ("xw", (c.xW : Json)), ("adjoint", Json.bool true)])])]),
    ("census", Json.mkObj [
      ("per", Json.str "one controlled multiplication (one round)"),
      ("sites", Json.arr ((c.rows.zip (c.walk.sites.map (·.adjoint))).map siteJson).toArray),
      ("grouped", Json.arr ((groupedRows c.rows).map groupJson).toArray),
      ("ops", Json.mkObj [("H", (c.walk.opCount "H" : Json)), ("X", (c.walk.opCount "X" : Json)),
        ("CNOT", (c.walk.opCount "CNOT" : Json)), ("Toffoli", (c.walk.opCount "Toffoli" : Json)),
        ("phase_gradient", Json.arr #[Json.mkObj [("n", ((c.d + 2 : ℕ) : Json)),
          ("calls", ((if flag then 1 else 2 : ℕ) : Json))]])]),
      ("site_ops", Json.str "every product site includes its zeroExtend/zeroDealloc pair per operand \
        (ForShor's Policy.lowerGate of Gate.(C)PhaseProdUsing)")]),
    ("checks", Json.mkObj [
      ("definitions_from", Json.mkObj [("repo", Json.str "ForShor"),
        ("modules", Json.str "hybrid/ (lean_libs ApproxQFT, Shared, Hybrid, Integration, IntegrationAll, PeakLemma, \
          PolicyIntegration)"),
        ("note", Json.str "the compared definitions are the modules this executable imports; their theorems are \
          built and axiom-checked from the same source tree")]),
      ("census", Json.str ("the walked sites equal Hybrid.hybridRows (labels of the shape, d, w, valuation 0) \
        position by position, and the siteList of the 2048-bit reference context (slot, template, \
        widths, direction); skeleton = census_coreSkeleton {h := 2w, x := 5, phase := 2(d+2), cnot := 2, \
        toffoli := 2}. Theorems (hybrid/): Hybrid.siteList_rows, Hybrid.census_coreFor, \
        Hybrid.siteList_forShor, Hybrid.census_scaledQFTLowering; for the fully stacked labels \
        Hybrid.cmpStackedCensus_2347 / _2153, for classic 60 on the work and data slots Hybrid.classicCensus_2347 / \
        _2153 (kernel-checked in this build)" ++
        (if flag then "; flag-carry Step 3: the rows are Hybrid.hybridRowsFlag and \
          siteListFlag (Hybrid.siteListFlag_rows, Hybrid.census_coreForFlag: skeleton {h := 2w, x := 5, \
          phase := d+2, toffoli := 2}), Hybrid.siteListFlag_forShor; core equivalence \
          Hybrid.SiteProvider.coreFlag_eq_core" else ""))),
      ("selection", Json.str (if flag then "every transform slot of the census carries the template and \
        cutoff the declarations select (submitted_hybrid_approx_ct and submitted_hybrid_step3 read \
        directly), per round qft1 1, qft2 2, qft5 1, cmpWide 2 (flag-carry Step 3), cmpCarry 2, cmpAccum 4, \
        cmpLow 2, cmpLowM 2 (scaled_qft)"
        else "every transform slot of the census carries the template and cutoff the \
        declarations select (submitted_hybrid_approx_ct read directly), per round qft1 1, qft2 2, qft5 1, \
        cmpWide 4, cmpCarry 2, cmpAccum 4, cmpLow 2, cmpLowM 2 (scaled_qft)")),
      ("ir_agreement", itemsJson items),
      ("ir_agreement_scope", Json.str "Shor.IR.HRSHybrid.hybridTier: instantiate = the hybrid's term by \
        lowGateAgrees at the transform width ladder and cutoffs, phase gradients, and the cores, measured \
        and coherent circuits at the reference instances N = 15 (m = 0) and N = 143 (m = 1) on ForShor's \
        reference layout, for the submitted shape and the sampled shapes (policy and balanced providers, \
        exact and approximate CT, ApproxQFT's leading-bit and order-truncated plans, comparator members cut: withCmp, \
        approxCmpCoreWithMid, cmpStackedProvider, with the cut required to change a checked core), on \
        both probe submissions"),
      ("ir_not_proved", Json.str "the templates are NOT proved equal to the hybrid circuit at every width: \
        sampled evaluation, as for the reference IR; the census is checked at n = 2048 exactly")]),
    ("not_emitted", Json.str "timeline and static layout (from the proved CoreTerms), approximate-CT \
      error ledger") ]

/-- What `PolicyMain` merges into the document: `("hybrid", block)`, or why the hybrid tier refused.
Per-check wall times go to stderr (they are not part of the document, so it stays reproducible). -/
def extension (approxCT : Option HybridApproxCT) (step3 : HybridStep3) (s : ShorPolicySubmission)
    (ref : Doc) (measured : Bool) : IO (Except String Json) := ExceptT.run do
  let shape := shapeOf approxCT step3
  let items ← hybridTier s ref shape
  let t0 ← IO.monoMsNow
  let c ← match census2048 s.policy shape with
    | .ok c => pure c
    | .error e => throw s!"2048 census: {e}"
  match selectionCheck approxCT c.rows step3 with
  | .ok () => pure ()
  | .error e => throw s!"2048 census: {e}"
  IO.eprintln s!"  hybrid 2048 census and pools: {(← IO.monoMsNow) - t0} ms"
  return Json.mkObj [("hybrid", blockJson approxCT measured items c step3)]

/-! ## What the block of a tree cites

The hybrid's theorems quantify over a `PhaseProductLowerer` (and, where they read a peak or a footprint, over
`PhaseProductLowerer.Facts` of it); a band policy `P` is the lowerer `ofPolicy P` with `ofPolicyFacts P`, a tree
`t` of a band policy `P` is `ofTree P t` with `treeFacts P t` (`ofTreeFacts P t (treeObligations P t)`) and the
angle-erasure fact `ofTree_angleFree P t`. The names below are checked to exist by `Tests.lean`, which also
instantiates them at `ofTree P t` for every `P` and `t`. -/

namespace TreeProofs

/-- The lowerer instance and its facts. -/
def instanceNames : List String :=
  ["Shor.PhaseProductLowerer.ofTree", "Shor.PhaseProductLowerer.ofTreeFacts",
   "Shor.PhaseProductLowerer.treeObligations", "Shor.PhaseProductLowerer.treeFacts",
   "Shor.PhaseProductLowerer.ofTree_angleFree", "Shor.ShorTreeSubmission.policy_admissible"]

/-- The census theorems the emitted sites are compared with. -/
def censusNames (flag : Bool) : List String :=
  ["Hybrid.siteList_rows", "Hybrid.census_coreFor", "Hybrid.census_coreSkeleton", "Hybrid.siteList_forShor",
   "Hybrid.census_scaledQFTLowering", "Hybrid.scaledCT_policy_eq_scaledQFTLowering"] ++
  (if flag then ["Hybrid.siteListFlag_rows", "Hybrid.census_coreForFlag", "Hybrid.census_coreSkeletonFlag",
    "Hybrid.siteListFlag_forShor", "Hybrid.Step3.step3FlagG_error"] else [])

/-- The error of the core. -/
def errorNames : List String := ["Hybrid.hybridCore_error"]

/-- The whole circuit of the shape: the balanced provider's, or the stacked one's when a slot or a comparator
member is cut. The flag-carry Step 3 has the core-level theorems only. -/
def circuitNames (shape : Shape) (measured : Bool) : List String :=
  if shape.step3Flag then []
  else if shape.q1 == .exact && shape.q2 == .exact && shape.q5 == .exact && !shape.cmp.any then
    [if measured then "Hybrid.balancedMeasured2048_of" else "Hybrid.balancedCoherent2048_of"]
  else
    [if measured then "Hybrid.cmpStackedMeasured2048_of" else "Hybrid.cmpStackedCoherent2048_of"]

/-- The approximate-QFT driver's theorems, on the reference core and on the hybrid. -/
def driverNames (measured : Bool) : List String :=
  ["Hybrid.aqftLowSpec", "Hybrid.AqftPeak.aqftCore_factAll", "Hybrid.aqftHybridLowCore",
   "Hybrid.aqftHybridCore_peak"] ++
  (if measured then ["Hybrid.aqftMeasured_dist", "Hybrid.AqftPeak.aqftMeasured_factAll",
      "Hybrid.aqftHybridMeasured_dist"]
   else ["Hybrid.aqftCoherent_dist", "Hybrid.AqftPeak.aqftCoherent_factAll", "Hybrid.aqftHybridCoherent_dist"])

/-- Every name a tree's block can cite, for the test that they exist. -/
def allNames : List String :=
  instanceNames ++ censusNames true ++ errorNames ++ driverNames true ++ driverNames false ++
  ["Hybrid.balancedMeasured2048_of", "Hybrid.balancedCoherent2048_of", "Hybrid.cmpStackedMeasured2048_of",
   "Hybrid.cmpStackedCoherent2048_of"]

def names (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- The `lowerer` record of a tree's `hybrid` block. -/
def record (shape : Shape) (measured driver : Bool) : Json :=
  Json.mkObj ([
    ("kind", Json.str "tree"),
    ("reading", Json.str "the hybrid's theorems are stated for any PhaseProductLowerer L (those that read a peak or \
      a footprint also for Facts L); a tree t of the band policy P is read at L := ofTree P t, with \
      Facts := ofTreeFacts P t (treeObligations P t) and the angle-erasure fact ofTree_angleFree P t; the \
      admissibility premise is the submission's policy_admissible"),
    ("instance", Json.str "Shor.PhaseProductLowerer.ofTree"),
    ("facts", Json.str "Shor.PhaseProductLowerer.ofTreeFacts"),
    ("obligations", Json.str "Shor.PhaseProductLowerer.treeObligations"),
    ("angle_free", Json.str "Shor.PhaseProductLowerer.ofTree_angleFree"),
    ("theorems", Json.mkObj ([("census", names (censusNames shape.step3Flag)),
      ("core_error", names errorNames), ("circuit", names (circuitNames shape measured))] ++
      (if driver then [("driver", names (driverNames measured))] else []))),
    ("premises", Json.str "the pools printed in `pools` fit the hybrid's sites (Hybrid.PoolFit, CoreSitesFit, \
      WidthFit at the tree's own reserve function), which is what the census walk and the pool rule compute; \
      nothing about a numeral of a band policy is used")])

end TreeProofs

/-- The `hybrid` block of a submission whose phase products a lowerer `Lw` makes and which has no
extracted IR (a tree submission): the same census, pools, selection check and block as
`extension`, on `Lw`'s reserves and layout, with the `lowerer` record naming the generalised theorems
at `Lw`'s kind (`TreeProofs.record`). The IR agreement tier (`hybridTier`) instantiates a submission's
extracted document against the hybrid's terms; it runs only where such a document exists and is not run
here, and the block says so. `driver` says the submission declares an approximate-QFT driver (its theorems
are then named too). -/
def lowererExtension (approxCT : Option HybridApproxCT) (step3 : HybridStep3) (Lw : PhaseProductLowerer)
    (measured : Bool) (driver : Bool := false) : Except String Json := do
  let shape := shapeOf approxCT step3
  let c ← match census2048L Lw shape with
    | .ok c => pure c
    | .error e => throw s!"2048 census: {e}"
  match selectionCheck approxCT c.rows step3 with
  | .ok () => pure ()
  | .error e => throw s!"2048 census: {e}"
  let b := blockJson approxCT measured [] c step3
  let flag := shape.step3Flag
  let checks := (((b.getObjValD "checks").setObjVal! "ir_agreement_scope" (Json.str "not run: the \
    IR agreement tier compares an extracted IR document with the hybrid's terms, and a tree submission has \
    no extracted IR document; the census, the pools (the submission's own reserve function) and the \
    selection are checked")).setObjVal! "census" (Json.str ("the walked sites equal Hybrid.hybridRows (labels \
    of the shape, d, w, valuation 0) position by position, and the siteList of the 2048-bit reference \
    context of the lowerer (slot, template, widths, direction); skeleton = census_coreSkeleton {h := 2w, \
    x := 5, phase := 2(d+2), cnot := 2, toffoli := 2}" ++
    (if flag then "; flag-carry Step 3: the rows are Hybrid.hybridRowsFlag, skeleton census_coreSkeletonFlag \
      {h := 2w, x := 5, phase := d+2, toffoli := 2}" else "") ++
    ". The census theorems (`lowerer.theorems.census`) are stated for any lowerer and are read at the tree's"
    ++ " own, the one that makes the printed pools")))
  let pools := ((b.getObjValD "pools").setObjVal! "rule" (Json.str "1 + max over the core's PoolFit sites \
    (roots, every transform split, P3, P4) of the lowerer's reserve function (PhaseProductLowerer.need) at \
    the grown widths; X = data.reserve[1, 1 + X), Z = work.reserve[1, 1 + Z) (canonicalPools); balanced \
    calls carry capacities X - 1, Z - 1"))
  let census := ((b.getObjValD "census").setObjVal! "site_ops" (Json.str "every product site includes its \
    zeroExtend/zeroDealloc pair per operand (the lowerer's lowerGate of Gate.(C)PhaseProdUsing)"))
  let b := ((b.setObjVal! "checks" checks).setObjVal! "pools" pools).setObjVal! "census" census
  return Json.mkObj [("hybrid", b.setObjVal! "lowerer" (TreeProofs.record shape measured driver))]

end HRSHybrid
end IR
end Shor
