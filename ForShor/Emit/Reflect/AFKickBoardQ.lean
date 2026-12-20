import ForShor.ShorVerification.Implementation.AF.KickCensus

/-!
# The kick-form full board's gradient and qubit figure at n = 2048 (lane G; PREAUDIT_DL18 B2)

The full board's `shave_kick_full_board` and `qubit_label` print the circuit the consumer prices
(`shave_kick_scoped.price_scoped`, K4). Everything is computed here on widths, from the same layout the board-peak
statements use (`KickCert.J5…KickPeak2048Stmt`, `Hybrid…KickPeak2048Stmt`: base registers, catalyst `catW`, carries
`carW`, the windows):

* **the AF sites of the run** (`j5Roots`, `hybridRoots`): J5's Steps 1, 2, 4, 5 as the square+strip leaves of their
  unextended registers (`AF.stripShape 1`, unsigned; Steps 1 and 5 controlled), its QFTs' twiddles (signed, on the
  extended halves); the hybrid's products on `(a − 1, b − 1)` per `Hybrid.hybridRows` (load and unload controlled) and
  its Cooley–Tukey transforms' twiddles (unsigned, unextended); the coherent readout's exponent transform;
* **the census** (`scopedCensus`): `KRec.census` of each kicked site with its compensation taps (`KRec.compC`), at the
  scope's threshold (AF-B2u above every width, a declared `maxLeafBits`, or the automatic threshold under test);
* **the gradient** (`choose`): the pool `1/200` less the gradient's preparation (`pool / 10`), halved when Ross–Selinger
  rotations remain (`full_board_primitive.divide`); AF-B2u alone `KRec.chooseB2u` over the sites, any AF-B2r scope
  `KRec.chooseB2r` over the scoped census;
* **Q** (`boardQ`): the base registers, the resident catalyst and the largest window, with the catalyst and carries the
  circuit's layout (`layoutCat`, `layoutCar`: `W` / `W − 2` with any AF-B2r scope, register kick or not): the carries
  in any kicking window, the transient and the carries at a controlled kick (the transient is `scratch[0]` on J5, fresh on the hybrid), a QFT
  twiddle's 2 extension bits (and the carries when a twiddle is kicked), J5's Step-3 window 3.

The census is printed, not proved equal to the lowered circuit; the J5 peaks are proved (K2, lane Q), the hybrid
boards' are open. `peakTheorem` names a theorem only once one is proved (`Emit/Tests/ShaveKickBoardQ.lean`
checks the name), and `covered` cites it only on the choices its statement and bridge (`peakBridge`) cover exactly.
-/

namespace Shor
namespace AF
namespace KickBoardQ

open KickForm KickLower KRec

/-- A count with thousands separators (`12,980`), as the consumer's bound labels print it. -/
def fmtNat (n : ℕ) : String :=
  String.ofList ((toString n).toList.reverse.foldl (fun (acc : List Char × ℕ) ch =>
    (if acc.2 > 0 && acc.2 % 3 == 0 then ch :: ',' :: acc.1 else ch :: acc.1, acc.2 + 1)) ([], 0)).1

/-- The full-board circuit. -/
inductive Circuit where
  | j5 | hybrid
  deriving DecidableEq, Repr

/-- The circuit, readout and lowerer a full-board label names (`KickDoc.fullBoardScopes`' strings). -/
def Circuit.ofBoard (board : String) : Circuit :=
  if (board.splitOn "hybrid").length > 1 then .hybrid else .j5

def coherentOf (board : String) : Bool := (board.splitOn "coherent").length > 1
def treeOf (board : String) : Bool := (board.splitOn "tree").length > 1

/-- The reference layout's widths at n = 2048 (`Reference.referenceDataWidth`, `referenceWorkWidth`,
`referenceScratchWidth`, `referenceXWidth` at `m2048`; held in the test file). -/
def dataW : ℕ := 2048
def workW : ℕ := 2347
def scratchW : ℕ := 4398
def rounds : ℕ := 4095

/-- One AF site of the run: its scope, whether it is a QFT twiddle (its window holds the 2 extension bits), its
operand widths and signs, whether it is controlled, and its calls over the run. -/
structure Root where
  scope : KScope
  twiddle : Bool
  a : ℕ
  b : ℕ
  sx : Bool
  sz : Bool
  ctrl : Bool
  count : ℕ
  deriving Repr, BEq

/-- Add `r`'s calls to the entry with the same site. -/
def addRoot (l : List Root) (r : Root) : List Root :=
  let same (e : Root) : Bool :=
    e.scope == r.scope && e.twiddle == r.twiddle && e.a == r.a && e.b == r.b && e.sx == r.sx && e.sz == r.sz &&
      e.ctrl == r.ctrl
  if l.any same then l.map fun e => if same e then { e with count := e.count + r.count } else e else l ++ [r]

def collect (l : List Root) : List Root := l.foldl addRoot []

/-- The split nodes of a transform on `w` qubits as `((lo, hi), count)`: a node of width `v ≥ 2` splits into
`lo = v / 2`, `hi = v − lo` (`shave_law.ct_twiddles`; `AFSym.qftTemplate`). -/
def splitNodes (w : ℕ) : List ((ℕ × ℕ) × ℕ) := go 64 [(w, 1)] []
where
  bump (l : List ((ℕ × ℕ) × ℕ)) (k : ℕ × ℕ) (n : ℕ) : List ((ℕ × ℕ) × ℕ) :=
    if l.any (·.1 == k) then l.map fun e => if e.1 == k then (e.1, e.2 + n) else e else l ++ [(k, n)]
  go : ℕ → List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ)
    | 0, _, acc => acc
    | fuel + 1, level, acc =>
      let level := level.filter (2 ≤ ·.1)
      if level.isEmpty then acc
      else
        let acc := level.foldl (fun a e => bump a (e.1 / 2, e.1 - e.1 / 2) e.2) acc
        let next := level.foldl (fun l e =>
          let l := if l.any (·.1 == e.1 / 2) then l.map fun x => if x.1 == e.1 / 2 then (x.1, x.2 + e.2) else x
            else l ++ [(e.1 / 2, e.2)]
          if l.any (·.1 == e.1 - e.1 / 2) then l.map fun x => if x.1 == e.1 - e.1 / 2 then (x.1, x.2 + e.2) else x
            else l ++ [(e.1 - e.1 / 2, e.2)]) []
        go fuel next acc

/-- The QFT's twiddles (`KickLower.lowerQFTK`): the signed product on the halves, each extended by one qubit. -/
def qftRoots (scope : KScope) (w n : ℕ) : List Root :=
  (splitNodes w).map fun e =>
    { scope := scope, twiddle := true, a := e.1.1 + 1, b := e.1.2 + 1, sx := true, sz := true, ctrl := false,
      count := n * e.2 }

/-- The Cooley–Tukey transform's twiddles (`Hybrid.scaledCT (afMiddle L)`): unsigned, on the unextended halves. -/
def ctRoots (scope : KScope) (w n : ℕ) : List Root :=
  (splitNodes w).map fun e =>
    { scope := scope, twiddle := false, a := e.1.1, b := e.1.2, sx := false, sz := false, ctrl := false,
      count := n * e.2 }

/-- A J5 macro site as its square+strip leaves (`AF.stripUsingGate 1`, unsigned, on the unextended registers). -/
def stripRoots (scope : KScope) (ctrl : Bool) (a b n : ℕ) : List Root :=
  (AF.stripShape 1 a b false false).map fun e =>
    { scope := scope, twiddle := false, a := e.1, b := e.2.1, sx := e.2.2.1, sz := e.2.2.2, ctrl := ctrl, count := n }

/-- **J5's AF sites over the run** (`ShaveKickBoards`' table): per round Step 1 (controlled, data × work), Step 2
(work × data + 1), Step 4 twice (work × scratch), Step 5 (controlled, data + 1 × work), the transforms of work and
data + 1 twice and of the scratch four times; the exponent transform once on the coherent readout. -/
def j5Roots (coherent : Bool) : List Root :=
  collect <|
    stripRoots .step1 true dataW workW rounds ++ stripRoots .step2 false workW (dataW + 1) rounds ++
    stripRoots .step4 false workW scratchW (2 * rounds) ++ stripRoots .step5 true (dataW + 1) workW rounds ++
    qftRoots .qftData (dataW + 1) (2 * rounds) ++ qftRoots .qftWork workW (2 * rounds) ++
    qftRoots .qftScratch scratchW (4 * rounds) ++ (if coherent then qftRoots .qftExponent rounds 1 else [])

/-- The hybrid's per-round calls (`Hybrid.hybridRows` at `d = 2048`, `w = 2347`, odd `N`: no `site4High`), as
`(scope, product?, controlled, xw, zw, calls per round)`; the widths are the grown ones. -/
def hybridRows : List (KScope × Bool × Bool × ℕ × ℕ × ℕ) :=
  [(.step1, true, true, dataW + 1, workW + 1, 1), (.qftWork, false, false, workW, 0, 1),
   (.qftData, false, false, dataW + 1, 0, 2), (.step2, true, false, workW + 1, dataW + 2, 1),
   (.qftComparator, false, false, dataW + 2, 0, 4), (.qftComparator, false, false, dataW + 1, 0, 2),
   (.hybridSite, true, false, 2, dataW + 2, 1), (.qftComparator, false, false, dataW + 1, 0, 4),
   (.step4, true, false, workW + 1, dataW + 2, 4), (.qftComparator, false, false, workW, 0, 2),
   (.qftComparator, false, false, workW, 0, 2), (.qftWork, false, false, workW, 0, 1),
   (.step5, true, true, dataW + 2, workW + 1, 1)]

/-- **The hybrid's AF sites over the run** (`afProviderK`'s core): the products on `(xw − 1, zw − 1)`, unsigned, the
transforms' twiddles; the coherent readout's exponent transform (the lowerer's own QFT, signed twiddles). -/
def hybridRoots (coherent : Bool) : List Root :=
  collect <|
    (hybridRows.flatMap fun r =>
      if r.2.1 then [Root.mk r.1 false (r.2.2.2.1 - 1) (r.2.2.2.2.1 - 1) false false r.2.2.1 (rounds * r.2.2.2.2.2)]
      else ctRoots r.1 r.2.2.2.1 (rounds * r.2.2.2.2.2)) ++
    (if coherent then qftRoots .qftExponent rounds 1 else [])

def roots (c : Circuit) (coherent : Bool) : List Root :=
  match c with
  | .j5 => j5Roots coherent
  | .hybrid => hybridRoots coherent

/-! ## The hybrid's cut and flag-carry runs (#17h; `ShaveKickCutCert.afCutProviderK`)

A cut run lowers each of the hybrid's transforms as the effective cut record says (`afCutSlotK`, `afMemberSlotK`): the
exact Cooley–Tukey transform, the truncated one (`approxCTWith`: every split's product on the halves' top
`min(half, t)` bits), or a Ross–Selinger plan (leading-bit, classic: no phase product, never kicked, even on a kicked
scope). `cmpLowM` is never cut. The flag-carry Step 3 calls the wide member twice per round, not four times
(`Hybrid.callSlotsFlag`). The cuts' ledger is claimed from the pool before the gradient's share. -/

/-- A hybrid call slot (`Hybrid.Slot` at odd `N`, no `site4High`; `Hybrid.callSlots` / `callSlotsFlag` tabulated). -/
inductive CutSlot where
  | load | t1 | t2 | subtract | wide | carry | site3 | accum | site4 | lowM | low | t5 | unload
  deriving DecidableEq, Repr

/-- A slot's transform under the cut record: exact, truncated at `t`, or a Ross–Selinger plan. -/
inductive SlotCut where
  | exact | trunc (t : ℕ) | rs
  deriving DecidableEq, Repr

/-- The cut run as `choose` reads it: each slot's lowering, the Step-3 choice, the cuts' ledger over the run. -/
structure CutSpec where
  cut : CutSlot → SlotCut := fun _ => .exact
  flag : Bool := false
  ledger : ℚ := 0
  /-- A nonempty effective cut record (`afCut…HybridLK`); else the flag-only run (`afFlag…HybridLK`). -/
  cuts : Bool := false

/-- The hybrid's per-round calls by slot, `(slot, scope, product?, controlled, xw, zw, calls per round)`, grown widths
(`Hybrid.slotWidths 2048 2347 0`); `hybridRows` grouped, with the flag's two wide calls. -/
def cutRows (flag : Bool) : List (CutSlot × KScope × Bool × Bool × ℕ × ℕ × ℕ) :=
  [(.load, .step1, true, true, dataW + 1, workW + 1, 1), (.t1, .qftWork, false, false, workW, 0, 1),
   (.t2, .qftData, false, false, dataW + 1, 0, 2), (.subtract, .step2, true, false, workW + 1, dataW + 2, 1),
   (.wide, .qftComparator, false, false, dataW + 2, 0, if flag then 2 else 4),
   (.carry, .qftComparator, false, false, dataW + 1, 0, 2), (.site3, .hybridSite, true, false, 2, dataW + 2, 1),
   (.accum, .qftComparator, false, false, dataW + 1, 0, 4),
   (.site4, .step4, true, false, workW + 1, dataW + 2, 4), (.lowM, .qftComparator, false, false, workW, 0, 2),
   (.low, .qftComparator, false, false, workW, 0, 2), (.t5, .qftWork, false, false, workW, 0, 1),
   (.unload, .step5, true, true, dataW + 2, workW + 1, 1)]

/-- The truncated transform's twiddles (`approxCTWith`): unsigned, on the halves' top `min(half, t)` bits. -/
def truncRoots (scope : KScope) (w n t : ℕ) : List Root :=
  (splitNodes w).map fun e =>
    { scope := scope, twiddle := false, a := min e.1.1 t, b := min e.1.2 t, sx := false, sz := false, ctrl := false,
      count := n * e.2 }

/-- **The cut run's AF sites over the run** (`afCutProviderK`'s core, or its flag core). -/
def cutRoots (coherent : Bool) (c : CutSpec) : List Root :=
  collect <|
    ((cutRows c.flag).flatMap fun r =>
      if r.2.2.1 then [Root.mk r.2.1 false (r.2.2.2.2.1 - 1) (r.2.2.2.2.2.1 - 1) false false r.2.2.2.1
        (rounds * r.2.2.2.2.2.2)]
      else match c.cut r.1 with
        | .exact => ctRoots r.2.1 r.2.2.2.2.1 (rounds * r.2.2.2.2.2.2)
        | .trunc t => truncRoots r.2.1 r.2.2.2.2.1 (rounds * r.2.2.2.2.2.2) t
        | .rs => []) ++
    (if coherent then qftRoots .qftExponent rounds 1 else [])

/-- The board's scopes (`KickDoc.fullBoardScopes` without the quotient board). -/
def boardScopes (c : Circuit) (coherent : Bool) : List KScope :=
  (match c with
   | .hybrid => [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftComparator, .hybridSite]
   | .j5 => [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch]) ++
  (if coherent then [.qftExponent] else [])

def scaleC (n : ℕ) (c : KCensus) : KCensus :=
  { site := n * c.site, ands := n * c.ands, cnot := n * c.cnot, tof := n * c.tof, reg := c.reg.map fun e => (e.1, n * e.2) }

/-- One call's kick census: its compensation taps and the signed product (`shave_kick.census`, `_call_child`). -/
def rootC (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ms : ℕ) (r : Root) : KCensus :=
  if r.a = 0 ∨ r.b = 0 then {} else compC r.ctrl ms r.a r.b r.sx r.sz + census P t ms r.ctrl r.a r.b

/-- A kicked scope's threshold: AF-B2u above every width, a declared one, or `auto` for the automatic one. -/
def threshold (auto : ℕ) : Form → ℕ
  | .b2r 0 => auto
  | .b2r (k + 1) => k + 1
  | _ => bigMstar

/-- The kicked roots and their thresholds' census at the automatic threshold `auto`. -/
def scopedCensus (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (rs : List Root) (auto : ℕ) :
    KCensus :=
  sumC (rs.filterMap fun r => (σ r.scope).map fun f => scaleC r.count (rootC P t (threshold auto f) r))

/-- The windows a kicked root reaches: any kick, a controlled kick, a kicked twiddle. -/
structure Windows where
  any : Bool
  ctrl : Bool
  twiddle : Bool
  deriving Repr, BEq

def windowsOf (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (rs : List Root) : Windows :=
  let hit := rs.filter fun r => (σ r.scope).isSome &&
    (let c := rootC P t bigMstar r; 0 < c.site || !c.reg.isEmpty)
  { any := !hit.isEmpty, ctrl := hit.any (·.ctrl), twiddle := hit.any (·.twiddle) }

/-- The board's base registers (the statements' constants): J5 `x + 8795` / `8796`, the hybrid `x + 4398` / `4399`. -/
def base (c : Circuit) (coherent : Bool) : ℕ :=
  match c, coherent with
  | .j5, true => rounds + 8795
  | .j5, false => 8796
  | .hybrid, true => rounds + 4398
  | .hybrid, false => 4399

/-- The window rule (`shave_kick_scoped._windows`): `(name, extra qubits)` per window. -/
def windowList (c : Circuit) (coherent : Bool) (car : ℕ) (w : Windows) : List (String × ℕ) :=
  let t := match c with | .j5 => 0 | .hybrid => 1
  (if w.any then [("kick (carries)", car)] else []) ++
  (if w.ctrl then [(if t = 0 then "controlled site (scratch[0]-hosted t; carries)" else "controlled site (t + carries)",
    t + car)] else []) ++
  (if c == .j5 || coherent then [(if w.twiddle then "QFT twiddle (2 extension bits + carries)"
    else "QFT twiddle (2 extension bits)", 2 + if w.twiddle then car else 0)] else []) ++
  (if c == .j5 then [("Step 3", 3)] else [])

def maxWindow (l : List (String × ℕ)) : ℕ := l.foldl (fun m e => max m e.2) 0

/-- The window rule with the AQFT driver (`Hybrid.J5Aqft.KickWalk`, lane D4): the multiplication's windows
(`core_walk_le`: at most `max (step3Peak) (2 + carries)`, attained when the data-carry role is exact,
`core_peak_exact_data`; without any kicked multiplication twiddle the QFT carry window drops,
`coreExtra_all_approx`) and, on the coherent readout, the exponent transform's twiddle window, separately. -/
def windowListMixed (coherent : Bool) (car : ℕ) (wMul wExp : Windows) : List (String × ℕ) :=
  (if wMul.any then [("multiplication kick (carries)", car)] else []) ++
  (if wMul.ctrl then [("multiplication controlled site (scratch[0]-hosted t; carries)", car)] else []) ++
  [(if wMul.twiddle then "multiplication QFT twiddle (2 extension bits + carries)"
    else "multiplication QFT twiddle (2 extension bits; no kicked twiddle)", 2 + if wMul.twiddle then car else 0),
   ("Step 3", 3)] ++
  (if coherent then [(if wExp.twiddle then "exponent QFT twiddle (2 extension bits + carries)"
    else "exponent QFT twiddle (2 extension bits)", 2 + if wExp.twiddle then car else 0)] else [])

/-- **Q** (board convention, Ross–Selinger): base, catalyst, the largest window. -/
def boardQ (c : Circuit) (coherent : Bool) (cat car : ℕ) (w : Windows) : ℕ :=
  base c coherent + cat + maxWindow (windowList c coherent car w)

/-- The pool's share for the gradient's rounding (`full_board_primitive.divide`): the pool less the claims (`claimed`:
the AQFT driver's allowance, else 0) and the preparation `min (pool / 10) ((pool − claimed) / 2)`, halved when
Ross–Selinger rotations remain. -/
def share (rotationsRemain : Bool) (claimed : ℚ := 0) : ℚ :=
  let avail := pool - claimed - min (pool / 10) ((pool - claimed) / 2)
  if rotationsRemain then avail / 2 else avail

/-- Ross–Selinger rotations remain unless J5 coherent kicks every scope (the semiclassical readout's feed-forward
rotations, the hybrid's gradient rotations, an unkicked scope's sites). -/
def rotationsRemain (c : Circuit) (coherent : Bool) (σ : KScopes) : Bool :=
  !(c == .j5 && coherent && (boardScopes c coherent).all fun s => (σ s).isSome)

/-- The full board's kick choice. -/
structure FullKick where
  circuit : Circuit
  coherent : Bool
  /-- AF-B2u alone (`b`), or with an AF-B2r scope. -/
  uniformOnly : Bool
  p : KParams
  /-- The automatic threshold at `(W, g)` (`mstarFor`); used by the automatic AF-B2r scopes only. -/
  auto : ℕ
  census : KCensus
  share : ℚ
  rounding : ℚ
  cat : ℕ
  car : ℕ
  windows : List (String × ℕ)
  Q : ℕ
  /-- The pool's claims before the gradient's share (the AQFT driver's allowance, or the hybrid cuts' ledger). -/
  claimed : ℚ := 0
  /-- The hybrid's cut / flag-carry run, when the board is one (`cutRoots`). -/
  cut : Option CutSpec := none

/-- The circuit's catalyst and carries at `W` (`KickBoards.runLayout`, over every scope of the declaration): catalyst
`W` and carries `W − 2` when any scope is AF-B2r, `W − 3` and `W − 3` when the kicks are AF-B2u only. The carries
are laid out (and opened around every kicked site, `KickLower.opsLow`) whether or not a register kick occurs, so an
AF-B2r run with no register kick still holds `W − 2` (PREAUDIT b2r-carries, `audit/b2r-carries/FINDINGS.md`). -/
def layoutCat (σ : KScopes) (W : ℕ) : ℕ :=
  let b2 := KScope.all.any fun s => match σ s with | some .b2u | some (.b2r _) => true | _ => false
  if !b2 then 0 else if σ.anyB2r then W else W - 3

def layoutCar (σ : KScopes) (W : ℕ) : ℕ :=
  let b2 := KScope.all.any fun s => match σ s with | some .b2u | some (.b2r _) => true | _ => false
  if !b2 then 0 else if σ.anyB2r then W - 2 else W - 3

/-- **The full board's choice**, `none` when no scope of the board is kicked or no gradient within 64 bits fits.
The gradient is chosen on the board's scopes; the catalyst and carries are the circuit's own layout (`layoutCat`,
`layoutCar`, the declaration's every scope). `drop` lists the scopes whose transforms another construction replaces
and never kicks (the AQFT driver's approximated roles, `Hybrid.J5Aqft.j5AqftCoreRK`): their sites leave the census
and their rotations stay Ross–Selinger (so the share is halved, `rotationsRemain`); the layout is unchanged.
`claimed`: the driver's allowance, claimed from the pool first (`AFSym.Driver.driverLedger`). `cut`: the hybrid's cut or
flag-carry run (`cutRoots`; its ledger is claimed with `claimed`). -/
def choose (P : ShorLoweringPolicy) (t : ShorLoweringTree) (board : String) (σ0 : KScopes)
    (drop : List KScope := []) (claimed : ℚ := 0) (cut : Option CutSpec := none) : Option FullKick :=
  let c := Circuit.ofBoard board
  let coh := coherentOf board
  let claimed := claimed + (cut.map (·.ledger)).getD 0
  let σ : KScopes := fun s => if (boardScopes c coh).contains s && !drop.contains s then σ0 s else none
  if !((boardScopes c coh).any fun s => (σ s).isSome) then none else
  let rs := match c, cut with
    | .hybrid, some cs => cutRoots coh cs
    | _, _ => roots c coh
  let sh := share (rotationsRemain c coh σ) claimed
  let w := windowsOf P t σ rs
  let uniformOnly := (boardScopes c coh).all fun s => match σ s with | some (.b2r _) => false | _ => true
  let mixed := !drop.isEmpty && c == .j5
  let wMul := windowsOf P t (fun s => if s == .qftExponent then none else σ s) rs
  let wExp := windowsOf P t (fun s => if s == .qftExponent then σ s else none) rs
  let mk (uni : Bool) (p : KParams) (auto : ℕ) (cen : KCensus) (rnd : ℚ) : FullKick :=
    let cat := layoutCat σ0 p.W
    let car := layoutCar σ0 p.W
    let win := if mixed then windowListMixed coh car wMul wExp else windowList c coh car w
    { circuit := c, coherent := coh, uniformOnly := uni, p := p, auto := auto, census := cen, share := sh,
      rounding := rnd, cat := cat, car := car, windows := win, Q := base c coh + cat + maxWindow win,
      claimed := claimed, cut := if c == .hybrid then cut else none }
  if uniformOnly then
    let cen := scopedCensus P t σ rs bigMstar
    (chooseB2u cen.site sh).map fun b => mk true { W := b, g := 0 } bigMstar cen (piUp * cen.site / 2 ^ b)
  else
    (chooseB2r (scopedCensus P t σ rs) none sh).map fun (p, ms) =>
      let cen := scopedCensus P t σ rs ms
      mk false p ms cen (rounding p cen)

/-! ## The peak statements and their theorems -/

/-- A kick-form board-peak statement (`KickCert`, P-AF17; the tree's twins, `ShaveKickTreeCert`). -/
inductive BoardPeak where
  | j5Semi | j5Coh | hybMeas | hybCoh | treeJ5Semi | treeJ5Coh | treeHybMeas | treeHybCoh
  | cutMeas | cutCoh | flagMeas | flagCoh | treeCutMeas | treeCutCoh | treeFlagMeas | treeFlagCoh
  deriving DecidableEq, Repr

def BoardPeak.of (c : Circuit) (coherent tree : Bool) : BoardPeak :=
  match tree, c, coherent with
  | false, .j5, false => .j5Semi | false, .j5, true => .j5Coh
  | false, .hybrid, false => .hybMeas | false, .hybrid, true => .hybCoh
  | true, .j5, false => .treeJ5Semi | true, .j5, true => .treeJ5Coh
  | true, .hybrid, false => .treeHybMeas | true, .hybrid, true => .treeHybCoh

/-- The printed choice's statement: the cut or flag-carry hybrid's (`ShaveKickCutCert`) on a cut run. -/
def BoardPeak.ofKick (k : FullKick) (tree : Bool) : BoardPeak :=
  match k.circuit, k.cut with
  | .hybrid, some cs =>
    if cs.cuts then
      (match tree, k.coherent with
       | false, false => .cutMeas | false, true => .cutCoh | true, false => .treeCutMeas | true, true => .treeCutCoh)
    else if cs.flag then
      (match tree, k.coherent with
       | false, false => .flagMeas | false, true => .flagCoh | true, false => .treeFlagMeas | true, true => .treeFlagCoh)
    else BoardPeak.of k.circuit k.coherent tree
  | _, _ => BoardPeak.of k.circuit k.coherent tree

/-- The statement's name. -/
def BoardPeak.stmt : BoardPeak → String
  | .j5Semi => "Shor.AF.KickCert.J5SemiclassicalKickPeak2048Stmt"
  | .j5Coh => "Shor.AF.KickCert.J5CoherentKickPeak2048Stmt"
  | .hybMeas => "Shor.AF.KickCert.HybridMeasuredKickPeak2048Stmt"
  | .hybCoh => "Shor.AF.KickCert.HybridCoherentKickPeak2048Stmt"
  | .treeJ5Semi => "Shor.AF.KickCert.J5TreeSemiclassicalKickPeak2048Stmt"
  | .treeJ5Coh => "Shor.AF.KickCert.J5TreeCoherentKickPeak2048Stmt"
  | .treeHybMeas => "Shor.AF.KickCert.TreeHybridMeasuredKickPeak2048Stmt"
  | .treeHybCoh => "Shor.AF.KickCert.TreeHybridCoherentKickPeak2048Stmt"
  | .cutMeas | .treeCutMeas => "Shor.AF.KickCert.CutHybridMeasuredKickPeak2048StmtL"
  | .cutCoh | .treeCutCoh => "Shor.AF.KickCert.CutHybridCoherentKickPeak2048StmtL"
  | .flagMeas | .treeFlagMeas => "Shor.AF.KickCert.FlagHybridMeasuredKickPeak2048StmtL"
  | .flagCoh | .treeFlagCoh => "Shor.AF.KickCert.FlagHybridCoherentKickPeak2048StmtL"

/-- The statement's board arguments as the label prints them. -/
def BoardPeak.args : BoardPeak → String
  | .j5Semi | .j5Coh | .hybMeas | .hybCoh => "P"
  | .treeJ5Semi | .treeJ5Coh | .treeHybMeas | .treeHybCoh => "P t"
  | .cutMeas | .cutCoh => "P .bands (ofPolicyShaved P) a flag"
  | .flagMeas | .flagCoh => "P .bands (ofPolicyShaved P)"
  | .treeCutMeas | .treeCutCoh => "P t (ofTreeShaved P t) a flag"
  | .treeFlagMeas | .treeFlagCoh => "P t (ofTreeShaved P t)"

/-- **The theorem proving each statement, once proved** (the test file checks that it is a theorem of exactly
`∀ P, stmt P`, `∀ P t, stmt P t` on the tree, and the cut statements' `∀ P (t) a flag, stmt P …`): the J5 boards (K2's
`KickBoardK2Final`, lane Q's `KickBoardTree`), the hybrid boards (K20a policy, Q20b v2 tree) and the #17h cut and
flag-carry boards (K20c policy, D1tree `KickTreeCutPeakFinal` tree). -/
def peakTheorem : BoardPeak → Option String
  | .j5Semi => some "Shor.AF.j5_semiclassical_kick_peak"
  | .j5Coh => some "Shor.AF.j5_coherent_kick_peak"
  | .hybMeas => some "Shor.AF.hybrid_measured_kick_peak"
  | .hybCoh => some "Shor.AF.hybrid_coherent_kick_peak"
  | .treeJ5Semi => some "Shor.AF.j5_tree_semiclassical_kick_peak"
  | .treeJ5Coh => some "Shor.AF.j5_tree_coherent_kick_peak"
  | .treeHybMeas => some "Shor.AF.tree_hybrid_measured_kick_peak"
  | .treeHybCoh => some "Shor.AF.tree_hybrid_coherent_kick_peak"
  | .cutMeas => some "Shor.AF.cut_measured_kick_peak"
  | .cutCoh => some "Shor.AF.cut_coherent_kick_peak"
  | .flagMeas => some "Shor.AF.flag_measured_kick_peak"
  | .flagCoh => some "Shor.AF.flag_coherent_kick_peak"
  | .treeCutMeas => some "Shor.AF.tree_cut_measured_kick_peak"
  | .treeCutCoh => some "Shor.AF.tree_cut_coherent_kick_peak"
  | .treeFlagMeas => some "Shor.AF.tree_flag_measured_kick_peak"
  | .treeFlagCoh => some "Shor.AF.tree_flag_coherent_kick_peak"

/-- **The bridge from the printed choice to the statement** (`covered`'s conditions ⇒ the printed circuit peaks at
the printed `Q`): K2's `KickBoardK2Label` on the policy board, `KickBoardTreeLabel` on the tree; the coherent ones at
the benchmark's exponent width (`referenceXWidth = rounds = 4095`). A statement is cited only beside its bridge. -/
def peakBridge : BoardPeak → Option String
  | .j5Semi => some "Shor.AF.KickBoardQ.j5Semi_printed"
  | .j5Coh => some "Shor.AF.KickBoardQ.j5Coh_printed"
  | .treeJ5Semi => some "Shor.AF.KickBoardQ.j5TreeSemi_printed"
  | .treeJ5Coh => some "Shor.AF.KickBoardQ.j5TreeCoh_printed"
  | .treeHybMeas => some "Shor.AF.KickBoardQ.treeHybMeas_printed"
  | .treeHybCoh => some "Shor.AF.KickBoardQ.treeHybCoh_printed"
  | .hybMeas => some "Shor.AF.KickBoardQ.hybMeas_printed"
  | .hybCoh => some "Shor.AF.KickBoardQ.hybCoh_printed"
  | .cutMeas => some "Shor.AF.KickBoardQ.cutMeas_printed"
  | .cutCoh => some "Shor.AF.KickBoardQ.cutCoh_printed"
  | .flagMeas => some "Shor.AF.KickBoardQ.flagMeas_printed"
  | .flagCoh => some "Shor.AF.KickBoardQ.flagCoh_printed"
  | .treeCutMeas => some "Shor.AF.KickBoardQ.treeCutMeas_printed"
  | .treeCutCoh => some "Shor.AF.KickBoardQ.treeCutCoh_printed"
  | .treeFlagMeas => some "Shor.AF.KickBoardQ.treeFlagMeas_printed"
  | .treeFlagCoh => some "Shor.AF.KickBoardQ.treeFlagCoh_printed"

/-- Above the benchmark's exponent width (a 2048-bit `N` with `2N² ≥ 2^4096`) the coherent boards' proved peak is the
printed `Q + 1`: the theorem saying so. -/
def peakAbove : BoardPeak → Option String
  | .j5Coh => some "Shor.AF.KickBoardQ.j5Coh_label_4096"
  | .treeJ5Coh => some "Shor.AF.KickBoardQ.j5TreeCoh_label_4096"
  | .treeHybCoh => some "Shor.AF.KickBoardQ.treeHybCoh_label_4096"
  | .hybCoh => some "Shor.AF.KickBoardQ.hybCoh_label_4096"
  | .cutCoh => some "Shor.AF.KickBoardQ.cutCoh_label_4096"
  | .flagCoh => some "Shor.AF.KickBoardQ.flagCoh_label_4096"
  | .treeCutCoh => some "Shor.AF.KickBoardQ.treeCutCoh_label_4096"
  | .treeFlagCoh => some "Shor.AF.KickBoardQ.treeFlagCoh_label_4096"
  | _ => none

/-- The statements' catalyst and carries (`KickCert.catW`, `carW`; equal by `rfl` in the test file). -/
def stmtCatW (f : Form) (W : ℕ) : ℕ := match f with | .b2r _ => W | .b2u => W - 3 | .b3 => 0
def stmtCarW (f : Form) (W : ℕ) : ℕ := match f with | .b2r _ => W - 2 | .b2u => W - 3 | .b3 => 0

/-- The statement's right-hand side at 2048 (`referenceXWidth = 4095`). -/
def stmtQ (b : BoardPeak) (f : Form) (W : ℕ) : ℕ :=
  match b with
  | .j5Semi | .treeJ5Semi => 8796 + stmtCatW f W + max 3 (2 + stmtCarW f W)
  | .j5Coh | .treeJ5Coh => rounds + 8795 + stmtCatW f W + max 3 (2 + stmtCarW f W)
  | .hybMeas | .treeHybMeas | .cutMeas | .flagMeas | .treeCutMeas | .treeFlagMeas =>
    4399 + stmtCatW f W + stmtCarW f W + 1
  | .hybCoh | .treeHybCoh | .cutCoh | .flagCoh | .treeCutCoh | .treeFlagCoh =>
    rounds + 4398 + stmtCatW f W + stmtCarW f W + 2

/-- The statement's scope: every scope in one form `f`, AF-B2u or AF-B2r (`LeafForm l f` with `leafScopes l`, which
is constant in `f`: `leafScopes_form`), the one-qubit negation on J5, the plain hybrid. `some f` when it covers. -/
def stmtForm (P : ShorLoweringPolicy) (c : Circuit) (plainHybrid : Bool) (σ : KScopes) : Option Form :=
  match σ .step1 with
  | some f =>
    if (match f with | .b3 => false | _ => true) && KScope.all.all (fun s => σ s == some f) &&
        (c == .hybrid || P.negation == .oneQubit) && (c == .j5 || plainHybrid) then some f else none
  | none => none

/-- `(theorem, statement)` when a proved peak theorem and its bridge cover the printed choice exactly: one form on
every scope (`stmtForm`), `4 ≤ W ≤ 64`, the statement's right-hand side equal to the printed `Q` (the guard; with
the carries from the circuit's layout it holds on every constant AF-B2u / AF-B2r map). A cut or flag-carry run
(`k.cut`) is its own statement's (`BoardPeak.ofKick`), at the effective cut record its lowerer prints. A hybrid with a
declared B route (`routeA = false`: the kick lowering builds route A's scaled CT, the consumer prices the declared
route) is never covered. -/
def covered (P : ShorLoweringPolicy) (board : String) (σ : KScopes) (plainHybrid : Bool) (k : FullKick)
    (routeA : Bool := true) : Option (String × String) :=
  let b := BoardPeak.ofKick k (treeOf board)
  match stmtForm P k.circuit (plainHybrid || k.cut.isSome) σ, peakTheorem b, peakBridge b with
  | some f, some thm, some _ =>
    if 4 ≤ k.p.W && k.p.W ≤ 64 && stmtQ b f k.p.W == k.Q && (k.circuit == .j5 || routeA) then some (thm, b.stmt)
    else none
  | _, _, _ => none

/-! ## Partial and mixed scope maps on the J5 boards (K2_20c policy, K2_20d tree)

`SF17p.j5_semiclassical_partial` / `j5_tree_semiclassical_partial` bound the J5 kick board's peak for **every** scope map
(no J5 scope AF-B3), at the run's own layout (`regSize k.lay.cat`, `k.lay.car.width`: `layoutCat`, `layoutCar`):
`base + cat + low ≤ peak ≤ base + cat + max 3 (max qT sT)`, with `low = max 3 (2 + car)` when a work, data or scratch
QFT is kicked (the coherent board also counts the exponent's) and `3` otherwise, `qT = 2 + car` or `2`, `sT = car` when
a step site is kicked, else `0`. The printer states `exact` where both bounds are the printed `Q`, `upper bound` where
only the upper bound is (owner ruling m1), and derived otherwise. -/

def partialQK (coh : Bool) (σ : KScopes) : Bool :=
  (σ .qftWork).isSome || (σ .qftData).isSome || (σ .qftScratch).isSome || (coh && (σ .qftExponent).isSome)

def partialSK (σ : KScopes) : Bool :=
  (σ .step1).isSome || (σ .step2).isSome || (σ .step4).isSome || (σ .step5).isSome

/-- The partial theorems' lower and upper extras over `base + cat`. -/
def partialLow (coh : Bool) (σ : KScopes) (car : ℕ) : ℕ := if partialQK coh σ then max 3 (2 + car) else 3

def partialHigh (coh : Bool) (σ : KScopes) (car : ℕ) : ℕ :=
  max 3 (max (if partialQK coh σ then 2 + car else 2) (if partialSK σ then car else 0))

/-- The J5 scopes (`SF17p.k2J5Scope`: not `product`, `hybridSite`, `qftComparator`) carry no AF-B3. -/
def noJ5B3 (σ : KScopes) : Bool :=
  [KScope.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent].all fun s => σ s != some .b3

/-- What the partial theorems state about a printed choice. -/
inductive PartialCover where
  | exact (thm : String)
  | upper (thm : String) (low : ℕ)
  deriving Repr, BEq

/-- The partial theorem of a board: `SF17p.j5_semiclassical_partial` (policy) or `j5_tree_semiclassical_partial` (tree,
K2_20d). The coherent twins exist (`j5_coherent_partial`, `j5_tree_coherent_partial`) but every reachable non-constant
scope map is semiclassical (a full-run design requires the semiclassical readout, `fullRun_semiclassical`), so the
printer cites only the semiclassical ones; a constant coherent map is `covered`'s. -/
def partialTheorem (tree : Bool) : String :=
  if tree then "Shor.AF.SF17p.j5_tree_semiclassical_partial" else "Shor.AF.SF17p.j5_semiclassical_partial"

/-- **The partial theorems' coverage of a printed choice**: the J5 board (policy or tree), the semiclassical readout,
not a mixed driver circuit, the one-qubit negation, `4 ≤ W ≤ 64`, no J5 scope AF-B3, the layout's catalyst and carries;
`exact` when `Q` is both bounds, `upper` when it is the upper bound only. -/
def partialCovered (P : ShorLoweringPolicy) (board : String) (σ : KScopes) (k : FullKick) : Option PartialCover :=
  if k.coherent || k.circuit != .j5 || P.negation != .oneQubit || !(4 ≤ k.p.W && k.p.W ≤ 64) || !noJ5B3 σ then none
  else
    let b := base .j5 false + layoutCat σ k.p.W
    let car := layoutCar σ k.p.W
    let lo := b + partialLow false σ car
    let hi := b + partialHigh false σ car
    if k.Q != hi then none
    else if lo == hi then some (.exact (partialTheorem (treeOf board)))
    else some (.upper (partialTheorem (treeOf board)) lo)

/-! ## Partial and mixed scope maps on the plain measured hybrid (K2_20e/f policy, D1tree `KickBoardTreeHybPartial`)

`SF17p.hybrid_measured_mixed` / `tree_hybrid_measured_mixed` bound the plain measured hybrid's peak for **every** scope
map with a kicked scope and no AF-B3 scope, at the run's layout: `4399 + cat + low ≤ peak ≤ 4399 + cat + high`, with
`low = car + 1` when the load (Step 1) is kicked and `0` otherwise, `high = k2hE σ car = max (car if a slot is kicked)
(car + 1 if the load or the unload is)`. The cells at their printed `(σ, W, g)` have their own theorems
(`SF17p.hyb_K3_peak` …), which the label names there. The cut, flag-carry and driver runs, the coherent readout and a
declared B route are not covered (no theorem states them). -/

/-- A hybrid slot scope (`SF17p.k2hsK`: work, data, comparator transforms, the sites, Steps 2 and 4)
is kicked. -/
def hybSlotK (σ : KScopes) : Bool :=
  (σ .qftWork).isSome || (σ .qftData).isSome || (σ .qftComparator).isSome || (σ .hybridSite).isSome ||
    (σ .step4).isSome || (σ .step2).isSome

/-- The load or the unload (`SF17p.k2hrK`) is kicked. -/
def hybRootK (σ : KScopes) : Bool := (σ .step1).isSome || (σ .step5).isSome

def hybPartialLow (σ : KScopes) (car : ℕ) : ℕ := if (σ .step1).isSome then car + 1 else 0

def hybPartialHigh (σ : KScopes) (car : ℕ) : ℕ :=
  max (if hybSlotK σ then car else 0) (if hybRootK σ then car + 1 else 0)

/-- A printed cell with its own theorem at its `(σ, W, g)`: K2_20e/f on the policy board, D1tree on the tree. -/
structure HybCell where
  thm : String
  tree : Bool
  σ : KScopes
  W : ℕ
  g : ℕ

/-- The cells' scope maps (`SF17p.k2σK3`, `k2σK2`, `k2σF8`, `k2σHMx`; equal by `funext` in `KickBoardHybLabel`). -/
def σK3 : KScopes := fun s => if s = .qftComparator then some (.b2r 0) else none
def σK2 : KScopes := fun s => if s = .step1 then some (.b2r 13) else none
def σF8 : KScopes := fun s => if s = .qftData then some (.b2r 0) else none
def σHMx : KScopes := fun s => if s = .qftComparator then some (.b2r 0) else some .b2u

def hybCells : List HybCell :=
  [⟨"Shor.AF.SF17p.hyb_K3_peak", false, σK3, 48, 4⟩, ⟨"Shor.AF.SF17p.hyb_HS1_peak", false, σK2, 44, 3⟩,
   ⟨"Shor.AF.SF17p.hyb_HD_peak", false, σF8, 45, 4⟩, ⟨"Shor.AF.SF17p.hyb_HMx_peak", false, σHMx, 49, 4⟩,
   ⟨"Shor.AF.SF17p.hyb_T17f_peak", true, σK3, 48, 4⟩, ⟨"Shor.AF.SF17p.hyb_T17s_peak", true, σK2, 44, 3⟩]

def sameScopes (σ τ : KScopes) : Bool := KScope.all.all fun s => σ s == τ s

/-- The theorem the label names for a printed hybrid partial choice: the cell's at its own `(σ, W, g)`, else the
general one. -/
def hybPartialTheorem (tree : Bool) (σ : KScopes) (p : KParams) : String :=
  match hybCells.find? fun c => c.tree == tree && c.W == p.W && c.g == p.g && sameScopes σ c.σ with
  | some c => c.thm
  | none => if tree then "Shor.AF.SF17p.tree_hybrid_measured_mixed" else "Shor.AF.SF17p.hybrid_measured_mixed"

/-- **The hybrid partial theorems' coverage of a printed choice**: the plain measured hybrid (no cut, flag-carry or
driver: `plainHybrid`, `k.cut = none`), the declared route A (`routeA`), a kicked scope, no scope AF-B3, `4 ≤ W ≤ 64`,
the layout's catalyst and carries; `exact` when `Q` is both bounds, `upper` when it is the upper bound only. -/
def hybPartialCovered (board : String) (σ : KScopes) (plainHybrid routeA : Bool) (k : FullKick) :
    Option PartialCover :=
  if k.circuit != .hybrid || k.coherent || k.cut.isSome || !plainHybrid || !routeA ||
      !(4 ≤ k.p.W && k.p.W ≤ 64) || !(KScope.all.all fun s => σ s != some .b3) ||
      !(KScope.all.any fun s => (σ s).isSome) then none
  else
    let b := 4399 + layoutCat σ k.p.W
    let car := layoutCar σ k.p.W
    let lo := b + hybPartialLow σ car
    let hi := b + hybPartialHigh σ car
    let thm := hybPartialTheorem (treeOf board) σ k.p
    if k.Q != hi then none
    else if lo == hi then some (.exact thm)
    else some (.upper thm lo)

/-! ## The comparator-only cut run (D1tree `KickHybridComparatorCutPeak`)

`SF17h.cut_comparator_peak_le` / `tree_cut_comparator_peak_le`: the measured cut run (`afCutMeasuredHybridLK`, every
record `a` and Step 3) with the comparator family alone kicked, AF-B2r automatic (`k2σK3`), peaks at most at
`4399 + W + (W − 2)` for `4 ≤ W ≤ 64`. An upper bound only: never an equality. -/

/-- The theorem bounding a printed comparator-only cut run, when its bound is the printed `Q`. -/
def cutCmpCovered (board : String) (σ : KScopes) (routeA : Bool) (k : FullKick) : Option String :=
  if k.circuit == .hybrid && !k.coherent && k.cut.any (·.cuts) && routeA && sameScopes σ σK3 &&
      4 ≤ k.p.W && k.p.W ≤ 64 && k.Q == 4399 + k.p.W + (k.p.W - 2) then
    some (if treeOf board then "Shor.AF.SF17h.tree_cut_comparator_peak_le" else "Shor.AF.SF17h.cut_comparator_peak_le")
  else none

end KickBoardQ
end AF
end Shor
