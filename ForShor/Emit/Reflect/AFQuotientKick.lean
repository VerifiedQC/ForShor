import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFRecords
import ForShor.ShorVerification.Implementation.AF.Quotient.KickQ
import ForShor.ShorVerification.Implementation.AF.Quotient.Circuit
import ForShor.ShorVerification.Submission.ShaveQuotientKickStepsCert

/-!
# The kick-form quotient-stream labels' qubit figure (lane Q; `OTHER_LABELS.md` Q-K)

A quotient-stream profile with catalytic QFT families (`quotient-catalytic`, `quotient-banded-data-catalytic-work`,
`quotient-fallback-data-catalytic-work`, `quotient-step2-fallback`) is the quotient board with those families'
twiddles in kick form (`AF.Quotient.quotientSemiclassicalK`, AF-B2r at the automatic threshold). The figure is
printed from the circuit's own layout, not taken from the plain board:
* **the gradient** `(W, g, m*)`: lane K's rule `KRec.chooseB2r` over the kicked twiddles' census (`KRec.census` of each
  split node of each kicked transform, two transforms per family and round, 4,095 rounds), against the B2 share of
  the δ = 1e-2 pool: the pool less the banded families' ceilings (claimed first) and the gradient's preparation
  (`min(pool/10, rest/2)`), halved, the other half for the rotations (K4 `full_board_primitive.divide`);
* **Q** `= AF.Quotient.kickQ2048 W` (`QuotientSemiclassicalKickPeak2048Stmt`, P-Q5): base 4,398, catalyst `W`, and the
  larger of Step 4's window (14) and a kicked twiddle's (2 + the `W − 2` carries).
**A kick leaf or primitive** kicks Steps 1 and 5, Step 2 unless overridden, and every non-catalytic
family in its own form (`KScopes.ofDecl`). The exact-QFT reference is `quotientSemiclassicalK` with those scopes:
* **the gradient:** over the census of every kicked product of the run. That is the twiddles as above, plus J5's
  kicked sites from `keptSites`, each the square+strip program's leaves (`siteCensus`, a `callChildC` per
  leaf), at each scope's threshold. AF-B2r takes `KRec.chooseB2r`; a run that is AF-B2u everywhere takes
  `KRec.chooseB2u` over the site kicks.
* **Q** `= AF.Quotient.kickStepsQ2048 σ W`: the base 4,398, **plus the transient** (the scratch's first qubit,
  `KickBoards.scratchHost`), the catalyst, and the larger of Step 4's window (14) and a kicked twiddle's (2 + the
  carries). The controlled kicked sites of Steps 1 and 5 run the transient, and nothing releases it.
* **Certificates:**
  - correctness: `quotient[Tree]SemiclassicalKickCorrectAny` (P-Q5s; C1 for every scope set);
  - peak: `quotient[Tree]SemiclassicalKickStepsPeak2048`. This is an upper bound from the printed base set, and
    exact from an entry set reserving the transient.
* **A banded family** (approximate Ross–Selinger) leaves every quotient kick label derived (`KickDoc.attestBand`'s
  rule), whatever the scopes. The theorems cover the exact-QFT circuit only, so they stay as `theorem_plain`.
-/

namespace Shor
namespace AF
namespace Quotient
namespace Kick

open Lean (Json toJson)
open KickLower

/-- The board's widths at n = 2048: dataCarry, work, rounds. -/
def dataW : ℕ := 2049
def workW : ℕ := 2347
def rounds : ℕ := 4095

def bump {α : Type} [BEq α] (l : List (α × ℕ)) (k : α) (n : ℕ) : List (α × ℕ) :=
  if l.any (·.1 == k) then l.map fun e => if e.1 == k then (e.1, e.2 + n) else e else l ++ [(k, n)]

/-- The two qualified RS data bands share the same 25e-5 ceiling on 8,190 transforms of width 2,049.
`ShaveQftBandTests` checks this core value against the hybrid printer's `cutFor`. -/
def dataCut (d : FullRunDesign) : ℕ :=
  if (ShaveRule.approxFamilies d).any (fun e => e.1 == "data") then 34 else dataW

/-- Split the full transform recursively. Only the twiddle operands are clipped, each **before**
its one-bit extension (`AFSym.qftBandTemplate`). Equal signed shapes share a multiplicity. -/
def qftNodes (w : ℕ) (cut : ℕ := w) : List ((ℕ × ℕ) × ℕ) := go 64 [(w, 1)] []
where
  go : ℕ → List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ)
    | 0, _, acc => acc
    | fuel + 1, level, acc =>
      let level := level.filter (2 ≤ ·.1)
      if level.isEmpty then acc
      else
        let acc := level.foldl (fun a e =>
          let lo := e.1 / 2
          bump a (min lo cut + 1, min (e.1 - lo) cut + 1) e.2) acc
        let next := level.foldl (fun l e => bump (bump l (e.1 / 2) e.2) (e.1 - e.1 / 2) e.2) []
        go fuel next acc

def scaleC (n : ℕ) (c : KRec.KCensus) : KRec.KCensus :=
  { site := n * c.site, ands := n * c.ands, cnot := n * c.cnot, tof := n * c.tof, reg := c.reg.map fun e => (e.1, n * e.2) }

/-- The kicked families' transform widths (each appears twice per round). -/
def kickedWidths (σ : KScopes) : List ℕ :=
  (if (σ .qftData).isSome then [dataW] else []) ++ (if (σ .qftWork).isSome then [workW] else [])

/-- The census of the kicked twiddles at threshold `ms` over the run. -/
def twiddleCensus (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ws : List ℕ) (ms : ℕ) : KRec.KCensus :=
  KRec.sumC (ws.flatMap fun w => (qftNodes w).map fun e => scaleC (2 * rounds * e.2) (KRec.census P t ms false e.1.1 e.1.2))

/-- J5's three kept sites per round on the quotient board (Steps 1 and 5 controlled), as
`(scope, controlled, x width, z width)`; Step 4's pair and the scratch transforms are W1's. -/
def keptSites : List (KScope × Bool × ℕ × ℕ) :=
  [(.step1, true, dataW - 1, workW), (.step2, false, workW, dataW), (.step5, true, dataW, workW)]

/-- The census of a kicked macro site on `wx × wz`: the square+strip program's leaves (`AF.stripShape 1`), each a
child call (compensation, then the signed child) at the threshold `ms`. Checked against the lowered stream
(`KRec.streamCensus` of `siteOps`) in `Emit/Tests/ShaveQuotientKickSteps`. -/
def siteCensus (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ms : ℕ) (ctrl : Bool) (wx wz : ℕ) : KRec.KCensus :=
  KRec.sumC ((AF.stripShape 1 wx wz false false).map fun (cx, cz, sx, sz) =>
    KRec.callChildC ctrl ms (KRec.census P t ms ctrl) (cx + cz + 1) cx cz sx sz)

/-- A scope's threshold, given the automatic one `ms`. -/
def thr (ms : ℕ) : KickForm.Form → ℕ
  | .b2r 0 => ms
  | .b2r (k + 1) => k + 1
  | _ => bigMstar

/-- The census of every kicked product of the run: each kicked family's twiddles, and each kicked kept site
(4,095 rounds), each at its scope's threshold. -/
def stepsCensus (P : ShorLoweringPolicy) (t : ShorLoweringTree) (d : FullRunDesign) (σ : KScopes) (ms : ℕ) : KRec.KCensus :=
  KRec.sumC ((([(.qftData, dataW), (.qftWork, workW)] : List (KScope × ℕ)).filterMap fun (s, w) => (σ s).map fun f =>
      let cut := if s == .qftData then dataCut d else w
      KRec.sumC ((qftNodes w cut).map fun e => scaleC (2 * rounds * e.2) (KRec.census P t (thr ms f) false e.1.1 e.1.2))) ++
    (keptSites.filterMap fun (s, c, wx, wz) => (σ s).map fun f => scaleC rounds (siteCensus P t (thr ms f) c wx wz)))

/-- Every kicked scope is AF-B2u (the run's layout is then AF-B2u's: catalyst and carries `W − 3`). -/
def allB2u (σ : KScopes) : Bool :=
  KScope.all.all fun s => match σ s with | some .b2u | none => true | _ => false

/-- The B2 share of the pool after the claims `claimed` (K4 `full_board_primitive.divide`, rotations remaining). -/
def fullShare (claimed : ℚ) : ℚ :=
  let prep := min (KRec.pool / 10) ((KRec.pool - claimed) / 2)
  (KRec.pool - claimed - prep) / 2

/-- The banded families' ceilings, claimed from the pool first (A4). -/
def claimedOf (d : FullRunDesign) : ℚ :=
  ((ShaveRule.approxFamilies d).map fun e => KickDoc.ceilingQ e.2).sum

/-- The declarations' scopes on the full board. -/
def scopes (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : KScopes := KScopes.ofDecl false prim l d

/-- Steps 1, 2 or 5 in kick form: not the quotient board's law. -/
def stepsKicked (σ : KScopes) : Bool := [KScope.step1, .step2, .step5].any fun s => (σ s).isSome

structure QKick where
  widths : List ℕ
  claimed : ℚ
  share : ℚ
  p : KParams
  mstar : ℕ
  census : KRec.KCensus
  Q : ℕ
  /-- Controlled sites 1 and 5 use the transient (`kickStepsQ2048`). -/
  steps : Bool := false
  step2Kicked : Bool := false
  /-- The run's catalyst and carry widths (`runLayout`). -/
  cat : ℕ := p.W
  car : ℕ := p.W - 2

/-- The kick choice of a quotient-stream design: `none` when no family is kicked (or no gradient fits).
With controlled sites the census is the whole run's (`stepsCensus`) and Q is `kickStepsQ2048`. -/
def choose (P : ShorLoweringPolicy) (t : ShorLoweringTree) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (d : FullRunDesign) : Option QKick :=
  let σ := scopes prim l d
  let ws := kickedWidths σ
  if stepsKicked σ then
    if !(quotientDesigns.any (· == d)) then none
    else
      let claimed := claimedOf d
      let share := fullShare claimed
      if allB2u σ then
        let c := stepsCensus P t d σ bigMstar
        (KRec.chooseB2u c.site share).map fun b =>
          { widths := ws, claimed := claimed, share := share, p := { W := b, g := 0 }, mstar := bigMstar, census := c,
            Q := kickStepsQ2048 σ b, steps := true, step2Kicked := (σ .step2).isSome, cat := stepsCat σ b, car := stepsCar σ b }
      else
        (KRec.chooseB2r (stepsCensus P t d σ) none share).map fun (p, ms) =>
          { widths := ws, claimed := claimed, share := share, p := p, mstar := ms, census := stepsCensus P t d σ ms,
            Q := kickStepsQ2048 σ p.W, steps := true, step2Kicked := (σ .step2).isSome,
            cat := stepsCat σ p.W, car := stepsCar σ p.W }
  else if ws.isEmpty then none
  else
    let claimed := claimedOf d
    let share := fullShare claimed
    (KRec.chooseB2r (twiddleCensus P t ws) none share).map fun (p, ms) =>
      { widths := ws, claimed := claimed, share := share, p := p, mstar := ms, census := twiddleCensus P t ws ms,
        Q := kickQ2048 p.W }

/-- Why a quotient-stream design's kick form is not printed, if it is not. -/
def refusal? (P : ShorLoweringPolicy) (t : ShorLoweringTree) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (d : FullRunDesign) : Option String :=
  if d.multiplier != .quotientStream then none
  else
    let σ := scopes prim l d
    if (kickedWidths σ).isEmpty && !stepsKicked σ then none
    else if stepsKicked σ && !(quotientDesigns.any (· == d)) then
      some "R:shave-quotient-kick: a kick-form leaf or primitive is printed beside the five qualified quotient-stream designs only"
    else if (choose P t prim l d).isNone then
      some "R:shave-kick-budget: no gradient width W <= 64 fits the quotient board's kicked products"
    else none

def ratJson (q : ℚ) : Json := Json.str s!"{q.num}/{q.den}"

/-- How the printed kick figure is covered: by the families-only peak (P-Q5 C2, exact), by the kicked-steps peak
(P-Q5s, an upper bound from the printed base set), or by neither (derived). A banded run is derived. -/
inductive PeakCover where
  | exact
  | bound
  | none
  deriving BEq

/-- The theorem of a covered peak. -/
def peakTheorem (tree : Bool) (steps : Bool) : String :=
  if steps then (if tree then "Shor.AF.Quotient.quotientTreeSemiclassicalKickStepsPeak2048"
    else "Shor.AF.Quotient.quotientSemiclassicalKickStepsPeak2048")
  else (if tree then "Shor.AF.Quotient.quotientTreeSemiclassicalKickPeak2048"
    else "Shor.AF.Quotient.quotientSemiclassicalKickPeak2048")

/-- The statement of `peakTheorem`. -/
def peakStmt (tree : Bool) (steps : Bool) : String :=
  if steps then (if tree then "QuotientTreeSemiclassicalKickStepsPeak2048Stmt P t" else "QuotientSemiclassicalKickStepsPeak2048Stmt P")
  else (if tree then "QuotientTreeSemiclassicalKickPeak2048Stmt P t" else "QuotientSemiclassicalKickPeak2048Stmt P")

/-- The peak's status line (the label's `lean_qubits_status` and the kick block's `qubits.status`). -/
def peakStatus (k : QKick) (tree : Bool) (cov : PeakCover) (banded : Bool) : String :=
  if banded then KickDoc.bandLabelStatus
  else match cov with
  | .exact => (if tree then "Lean-certified: Shor.AF.Quotient.quotientTreeSemiclassicalKickPeak2048 : QuotientTreeSemiclassicalKickPeak2048Stmt P t (P-Q5, the tree twin)"
      else "Lean-certified: Shor.AF.Quotient.quotientSemiclassicalKickPeak2048 : QuotientSemiclassicalKickPeak2048Stmt P (P-Q5 C2)") ++ ": Q = kickQ2048 W at this W; W from KRec.chooseB2r"
  | .bound => s!"Lean-certified upper bound: Q <= {k.Q}, {peakTheorem tree true} : {peakStmt tree true} (P-Q5s): the peak from the base set and catalyst is at most kickStepsQ2048 sigma W; equality is certified with the transient reserved at entry; W from {if k.p.g == 0 && k.mstar == bigMstar then "KRec.chooseB2u" else "KRec.chooseB2r"}"
  | .none => if k.steps then s!"derived (not Lean-certified): {peakTheorem tree true} covers the five quotient designs with a kick leaf or primitive at 4 <= W <= 64 only"
      else "derived (not Lean-certified): " ++ peakTheorem tree false ++ " covers the one-qubit negation's kick profiles (their own scopes) at 4 <= W <= 64 only; W from KRec.chooseB2r"

/-- Step 2's fallback overrides the leaf only at the site, not in either QFT. -/
def kickDescription (k : QKick) : String :=
  if !k.steps then "catalytic QFT families in kick form (AF-B2r)"
  else if k.step2Kicked then "Steps 1, 2, 5 and both QFT families in kick form"
  else "Steps 1 and 5 and both QFT families in kick form; Step 2 site uses fallback"

/-- The kick-form quotient board's `qubit_label`. -/
def labelOf (k : QKick) (tree : Bool) (rm : RotationBackend) (scopedM : Bool) (cov : PeakCover) (banded : Bool) : Json :=
  let conv := "board: a Toffoli takes no extra qubit; live-qubit peak (allocated but idle reserve qubits are not counted)"
  let certified := !banded && cov != .none
  let thm := if certified then peakTheorem tree k.steps else "none (derived)"
  let form := if k.steps then (if k.p.g == 0 && k.mstar == bigMstar then "AF-B2u" else "AF-B2r catalyst (scopes in their own forms)") else "AF-B2r"
  let lab := AFSym.labelJson
    ("quotient-stream multiplier (W1), " ++ kickDescription k ++ (if k.steps then " (" ++ form ++ ")" else "") ++
      (if banded then ", banded data QFT" else "") ++ ", square+strip sites, " ++
      (if tree then "tree lowerer (ofTreeShaved), " else "") ++ "semiclassical readout")
    ("ancilla-free PhaseProduct arithmetic (A†, catalyst register)" ++
      (if k.steps then ", plus one clean qubit (controlled transient on scratch[0])" else "")) conv k.Q 0 rm
    (peakStatus k tree cov banded)
    (if k.steps then "the semiclassical circuit's peak at n = 2048, exponent_bits 4,095, register_width 1: base 1 + 2049 + 2347 + 1 = 4,398, the transient 1 (scratch[0], live from the first controlled kicked site), the catalyst, and max(Step 4's window 14, a kicked twiddle's 2 extension bits + the carries)"
     else "the semiclassical circuit's peak at n = 2048, exponent_bits 4,095, register_width 1: base 1 + 2049 + 2347 + 1 = 4,398, the catalyst W, and max(Step 4's window 14, a kicked twiddle's 2 extension bits + W - 2 carries)")
    thm
    "the measured synthesis ancilla is live only during rotations; the peak window (a kicked twiddle's, or Step 4's) has no rotation, and rotating windows reach at most +3, so it adds none"
    [("exponent", Json.mkObj [("exponent_bits", toJson rounds), ("register_width", toJson (1 : ℕ))]),
     ("kick", Json.mkObj [("form", Json.str form), ("W", toJson k.p.W), ("g", toJson k.p.g), ("mstar", toJson k.mstar),
        ("catalyst", toJson k.cat), ("carries", toJson k.car),
        ("transient", Json.str (if k.steps then "KickBoards.scratchHost (scratch[0], not in the quotient board's base set): live from the first controlled kicked site (Step 1) to the end of the run, + 1"
          else "KickBoards.scratchHost (scratch[0], idle on the quotient board); never live: no kicked site is controlled")),
        ("windows", Json.mkObj ([("step4", toJson (2 + indexWidth 2347)), ("kicked_twiddle", toJson (2 + k.car)),
          ("unkicked_twiddle", toJson (2 : ℕ))] ++ (if k.steps then [("kicked_site", toJson k.car), ("transient", toJson (1 : ℕ))] else [])))])]
    scopedM
  if !certified then lab.mergeObj (Json.mkObj [("theorem_plain", Json.str (peakTheorem tree k.steps)),
    ("lean_qubits_rule", Json.str "derived from the exact-QFT reference layout; no peak certificate for this run")])
  else if k.steps then lab.mergeObj (Json.mkObj [("lean_qubits_rule", Json.str
    "Ross-Selinger rotations (no synthesis ancilla); certified upper bound from the printed entry set")])
  else lab

/-- The full-board kick block's parameters (Lean's choice; `shave_kick_full_board.params`). -/
def paramsJson (k : QKick) : Json :=
  Json.mkObj [("W", toJson k.p.W), ("g", toJson k.p.g), ("mstar", toJson k.mstar), ("claimed", ratJson k.claimed),
    ("b2_share", ratJson k.share), ("rounding", ratJson (KRec.rounding k.p k.census)),
    ("kicked_transforms", toJson k.widths), ("kicked_steps", toJson k.steps), ("census", KickDoc.censusJson k.census)]

/-- The correctness certificate of the printed kick circuit: `(certificate, certificate_status)`. Families only: P-Q5
C1. Any other scope set: P-Q5s (C1 for every scope set). A banded run: derived. -/
def certOf (tree : Bool) (c1 : Bool) (banded : Bool) : String × String :=
  let cond := "with ScopesOK sigma p and every instance with KickSizeOK: success >= the reference's - 2 epsOf(the circuit's ledger)"
  if banded then KickDoc.bandCertificate
  else if c1 then
    (if tree then ("Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrect",
      s!"certified: Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrect : QuotientTreeSemiclassicalKickCorrectStmt P t (P-Q5, the tree twin; the circuit Shor.AF.Quotient.quotientTreeSemiclassicalK, every policy and tree, every QSemantics), for every scope set kicking only the data and work families (familiesOnly) {cond}")
     else ("Shor.AF.Quotient.quotientSemiclassicalKickCorrect",
      s!"certified: Shor.AF.Quotient.quotientSemiclassicalKickCorrect : QuotientSemiclassicalKickCorrectStmt P (P-Q5 C1; the circuit Shor.AF.Quotient.quotientSemiclassicalK, every policy, every QSemantics), for every scope set kicking only the data and work families (familiesOnly) {cond}"))
  else
    (if tree then ("Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrectAny",
      s!"certified: Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrectAny : QuotientTreeSemiclassicalKickCorrectAnyStmt P t (P-Q5s, the tree; the circuit Shor.AF.Quotient.quotientTreeSemiclassicalK, every policy and tree, every QSemantics), for every scope set {cond}")
     else ("Shor.AF.Quotient.quotientSemiclassicalKickCorrectAny",
      s!"certified: Shor.AF.Quotient.quotientSemiclassicalKickCorrectAny : QuotientSemiclassicalKickCorrectAnyStmt P (P-Q5s; the circuit Shor.AF.Quotient.quotientSemiclassicalK, every policy, every QSemantics), for every scope set {cond}"))

/-- The kick-form circuit, its lowerer and its certificate (`full_board` on a tree, the document's top level otherwise). -/
def circuitJson (tree : Bool) (k : QKick) (banded : Bool) (cert : String × String) : List (String × Json) :=
  [("lowerer", Json.str (if tree then "Shor.AF.Quotient.quotientTreeSemiclassicalK (ofTreeShaved P t; KickBoards.j5TreeSemiclassicalK with Steps 3-4 = W1)"
      else "Shor.AF.Quotient.quotientSemiclassicalK (ofPolicyShaved P; KickBoards.j5SemiclassicalK with Steps 3-4 = W1)")),
    ("circuit", Json.str ("the quotient-stream multiplier (W1) with " ++ kickDescription k ++
      (if k.steps then ", controlled transient on scratch[0]" else "") ++
      (if banded then ", data twiddles clipped as in qft_band (exact-QFT reference lowerer)" else "") ++
      (if tree then " through the tree lowerer" else "") ++
      "; Steps 3-4 = AF.Quotient.w1Low (Step 4 windowed), semiclassical readout")),
   ("certificate", Json.str cert.1),
   ("certificate_status", Json.str cert.2)]

/-- The declaration kicks only the data and work families (`AF.Quotient.familiesOnly`, P-Q5 C1's premise). -/
def familiesOnlyB (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : Bool :=
  KickLower.KScope.all.all fun s => s == .qftData || s == .qftWork || (scopes prim l d s).isNone

/-- Whether `AF.Quotient.quotientSemiclassicalKickPeak2048` (P-Q5 C2; the tree: `quotientTreeSemiclassicalKickPeak2048`)
covers the printed kick choice: the one-qubit negation, a kick profile whose scopes are the declaration's, and
`4 ≤ W ≤ 64`. -/
def kickPeakCovered (P : ShorLoweringPolicy) (_tree : Bool) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (d : FullRunDesign) (k : QKick) : Bool :=
  P.negation == .oneQubit && kickProfiles.any (· == d) && 4 ≤ k.p.W && k.p.W ≤ 64 &&
    KickLower.KScope.all.all fun s => scopes prim l d s == profileScopes d s

/-- Whether `quotient[Tree]SemiclassicalKickStepsPeak2048` (P-Q5s) covers it: a quotient design, a kick leaf or
primitive (`stepsForm`), the declaration's own scopes, and `4 ≤ W ≤ 64`. -/
def stepsPeakCovered (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) (k : QKick) : Bool :=
  k.steps && quotientDesigns.any (· == d) && (stepsForm prim l).isSome && 4 ≤ k.p.W && k.p.W ≤ 64

/-- **The kick-form quotient board's figures in a `.shave` document**: `qubit_label` (top level, or `full_board`'s on
a tree), the circuit's certificate (`quotient_kick` and the top level; `full_board` on a tree), and
`shave_kick_full_board`'s parameters, qubits and certificate (status and peak), all from one decision. Unchanged
for any other design. -/
def attest (P : ShorLoweringPolicy) (t : ShorLoweringTree) (tree : Bool) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (d : FullRunDesign) (rm : RotationBackend) (scopedM : Bool) (doc : Json) : Json :=
  if d.multiplier != .quotientStream then doc
  else match choose P t prim l d with
    | none => doc
    | some k =>
      let banded := !(ShaveRule.approxFamilies d).isEmpty
      let cov : PeakCover :=
        if k.steps then (if stepsPeakCovered prim l d k then .bound else .none)
        else if kickPeakCovered P tree prim l d k then .exact else .none
      let cert := certOf tree (familiesOnlyB prim l d) banded
      let lab := labelOf k tree rm scopedM cov banded
      let cj := circuitJson tree k banded cert
      let doc :=
        if tree then
          match doc.getObjVal? "full_board" with
          | .ok fb => doc.mergeObj (Json.mkObj [("full_board", fb.mergeObj (Json.mkObj ([("qubit_label", lab)] ++ cj)))])
          | .error _ => doc
        else doc.mergeObj (Json.mkObj ([("qubit_label", lab), ("quotient_kick", Json.mkObj cj)] ++
          cj.filter (·.1.startsWith "certificate")))
      let pstat := peakStatus k tree cov banded
      match doc.getObjVal? "shave_kick_full_board" with
      | .ok b => doc.mergeObj (Json.mkObj [("shave_kick_full_board", b.mergeObj (Json.mkObj [
          ("params", paramsJson k),
          ("params_status", Json.str ("Lean: KRec.chooseB2r / chooseB2u over the kicked products' census at the full board's B2 share (AF.Quotient.Kick.choose)" ++
            (if banded && k.steps then s!"; data halves clipped at {dataCut d} before extension" else ""))),
          ("qubits", Json.mkObj [("status", Json.str pstat), ("Q", toJson k.Q),
            ("rule", Json.str (if k.steps then "AF.Quotient.kickStepsQ2048 sigma W: 4,398 + 1 (the transient) + catalyst + max(14, 2 + carries)"
              else "AF.Quotient.kickQ2048 W: 4,398 + W + max(14, 2 + (W - 2))")),
            ("label", Json.str (if k.steps then "A†, catalyst register; the transient (scratch[0]) is live from the first controlled kicked site"
              else "A†, catalyst register; the transient (scratch[0]) is never live: no kicked site is controlled"))]),
          ("certificate", Json.mkObj [("status", Json.str cert.2), ("peak", Json.str pstat)])]))])
      | .error _ => doc

end Kick
end Quotient
end AF
end Shor
