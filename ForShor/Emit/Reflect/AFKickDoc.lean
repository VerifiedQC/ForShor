import ForShor.ShorVerification.Implementation.AF.KickCensus
import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.Emit.Reflect.AFKickSymbolic
import ForShor.Emit.Reflect.AFKickFullDoc

/-!
# The `shave_kick` block of the `.shave` documents (K3; schema `build_scope/lanes/K/KICK_IR_SCHEMA.md`)

`ppKick P t p l n` is the PP / tree board's kick choice at `n × n` (the board's one signed product): the form
(`KScopes.ofDecl`), the gradient (`KRec.chooseB2u` / `chooseB2r` at δ = 1e-2), the catalyst-class layout above the
operands, the census (`KRec.census`, printed, not certified) and the board-convention qubit figure. `kickJson` prints
it as `forshor.shave-kick/v1`, with the symbolic `kick_ir` (`Reflect/AFKickSymbolic.lean`: one body per band, the
tree's nodes; representation `symbolic`). `kickIrFlat` prints the lowered stream itself (representation
`extracted-flat`), used at small widths by the agreement cells.
-/

namespace Shor
namespace AF
namespace KickDoc

open Lean (Json)
open KickForm KickLower KRec

/-- A declared ceiling as an exact rational. -/
def ceilingQ (e : ErrorCeiling) : ℚ := (e.units : ℚ) / 10 ^ e.scale

/-- The cma leaf's ceiling and threshold, if the leaf is `cma`. -/
def cmaOf : PhaseLeaf → Option (ℚ × Option ℕ)
  | .cma e k _ => some (ceilingQ e, k)
  | _ => none

/-- The PP / tree board's kick choice. -/
structure PPKick where
  form : Form
  p : Option KParams
  mstar : Option ℕ
  lay : KLayout
  census : KCensus
  claim : ℚ
  rounding : ℚ
  Q : ℕ

/-- The board's choice at `n × n`: `none` when the declarations select no kick form, or when no gradient within
64 bits fits the claim (the submission is then refused: `R:shave-kick-budget`, K4). -/
def ppKick (P : ShorLoweringPolicy) (t : ShorLoweringTree) (prim : PrimitiveSynthesis) (l : PhaseLeaf) (n : ℕ) :
    Option PPKick :=
  match KScopes.ofDecl true prim l {} .product with
  | none => none
  | some .b3 =>
      let c := census P t bigMstar false n n
      some { form := .b3, p := none, mstar := none, lay := KLayout.above (2 * n) 0 0 none, census := c,
             claim := pool / 2, rounding := 0, Q := 2 * n + 1 }
  | some .b2u =>
      let c := census P t bigMstar false n n
      (chooseB2u c.site (pool / 2)).map fun b =>
        let p : KParams := { W := b, g := 0 }
        { form := .b2u, p := some p, mstar := none, lay := KLayout.above (2 * n) (b - 3) (b - 3) none, census := c,
          claim := pool / 2, rounding := piUp * c.site / 2 ^ b, Q := 2 * n + 2 * (b - 3) }
  | some (.b2r k) =>
      let (claim, declared) := match cmaOf l with
        | some (e, kk) => (e, kk)
        | none => (pool / 2, if k = 0 then none else some k)
      (chooseB2r (fun ms => census P t ms false n n) declared claim).map fun (p, ms) =>
        let c := census P t ms false n n
        let carW := if c.reg.isEmpty then p.W - 3 else p.W - 2
        { form := .b2r ms, p := some p, mstar := some ms, lay := KLayout.above (2 * n) p.W carW none, census := c,
          claim := claim, rounding := rounding p c, Q := 2 * n + p.W + carW }

def ratJson (q : ℚ) : Json := Json.str s!"{q.num}/{q.den}"

def formLabel : Form → String
  | .b2u => "b2u" | .b2r _ => "b2r" | .b3 => "b3"

def censusJson (c : KCensus) : Json :=
  Json.mkObj [("sites", (c.site : Json)),
    ("kregs", Json.arr (c.reg.map fun e => Json.mkObj [("m", (e.1.1 : Json)), ("signed", Json.bool e.1.2),
      ("count", (e.2 : Json))]).toArray),
    ("and", (c.ands : Json)), ("cnot", (c.cnot : Json)), ("toffoli", (c.tof : Json))]

/-- The kicked product (the PP or tree board's `shave_kick`): its error is `AF.prod_approx` (every policy, tree and
form). Its peak is bounded by `AF.pp_kick_peak` (AF-B2u, AF-B2r); the printed `Q` is derived. -/
def ppKickCertificate : Json :=
  Json.mkObj [("status", Json.str "certified: Shor.AF.prod_approx : KickLower.ProdApproxStmt qs"),
    ("covers", Json.str "the kicked product prodOps through the form's realisation, every policy, tree, form and parameters (LayoutFits): within pi * boundG of the exact phase product (AF-B3: equal)"),
    ("peak", Json.str "Shor.AF.pp_kick_peak : KickLower.PPKickPeakStmt bounds the product's peak by x + z + |cat| + |car| (AF-B2u, AF-B2r); the printed Q is derived")]

/-- **The `shave_kick` block** of a PP / tree board (`board` is `"pp"` or `"tree"`). -/
def kickJson (board : String) (l : PhaseLeaf) (k : PPKick) (kickIr : Json) : Json :=
  let regW := k.lay.cat.width
  Json.mkObj ([("schema", Json.str "forshor.shave-kick/v1"),
    ("lowerer", Json.str "Shor.AF.KickLower.lowerPhaseProductK"), ("board", Json.str board),
    ("delta", Json.str "1e-2"),
    ("forms", Json.mkObj [("product", Json.str (formLabel k.form))]),
    ("mstar", Json.mkObj [("product", match k.mstar with | some m => (m : Json) | none => Json.null)]),
    ("W", match k.p with | some p => (p.W : Json) | none => Json.null),
    ("g", match k.p with | some p => (p.g : Json) | none => Json.null),
    ("G_rule", Json.str "G(m, signed) = max(0, m - (signed ? 2 : 1) - g)"),
    ("catalyst", Json.mkObj [("first", (k.lay.cat.qubits.headD 0 : Json)), ("width", (regW : Json))]),
    ("carries", Json.mkObj [("first", (k.lay.car.qubits.headD 0 : Json)), ("width", (k.lay.car.width : Json))]),
    ("transient", Json.mkObj [("host", Json.str "unused"), ("qubit", Json.null)])] ++
    (match l with
      | .cma .. => [("cma_rest", Json.str (if ShaveRule.cmaRestAccepted then
          "unused (every AF phase site is kicked)" else "refused"))]
      | _ => []) ++
    [("census", censusJson k.census),
    ("census_status", Json.str "printed: Shor.AF.KRec.census (equality with the lowered circuit is checked by cells, not proved)"),
    ("rounding", Json.mkObj [("units", match k.p with | some p => ratJson (units p k.census) | none => Json.null),
      ("bound", ratJson k.rounding), ("claim", ratJson k.claim),
      ("rule", Json.str "2 * pi_up * (sites/2 + sum unitsStar) / 2^W")]),
    ("qubits", Json.mkObj [("Q", (k.Q : Json)), ("convention", Json.str "board"), ("synthesis", Json.str "RS"),
      ("strict", ((k.Q + 1 : ℕ) : Json)), ("status", Json.str "derived"),
      ("label", Json.str "A†, plus one clean qubit (owner ruling)")]),
    ("certificate", ppKickCertificate),
    ("kick_ir", kickIr)])

/-! ## `kick_ir`, the extracted-flat representation -/

def kopJson : KOp → Json
  | .cnot c t => Json.mkObj [("op", Json.str "CNOT"), ("regs", Json.arr #[(c : Json), (t : Json)])]
  | .tof a b t => Json.mkObj [("op", Json.str "Toffoli"), ("regs", Json.arr #[(a : Json), (b : Json), (t : Json)])]
  | .kick q θ => Json.mkObj [("op", Json.str "KICK"), ("regs", Json.arr #[(q : Json)]), ("angle", ratJson θ)]
  | .kreg Q s c => Json.mkObj [("op", Json.str "KREG"), ("regs", Json.arr (Q.map (fun q => (q : Json))).toArray),
      ("signed", Json.bool s), ("angle", ratJson c)]
  | .child .. | .cchild .. => Json.mkObj [("op", Json.str "unexpanded")]

/-- The lowered stream of the board's product at `wx × wz` (operands `[0, wx)`, `[wx, wx + wz)`), angle `phi`. -/
def kickIrFlat (ops : List KOp) : Json :=
  Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "extracted-flat"),
    ("ops", Json.arr (ops.map kopJson).toArray)]

def kickIrOmitted : Json :=
  Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
    ("why", Json.str "the symbolic kick_ir is not built yet; the extracted stream grows with the widths (printed on --kick-ir and at small widths); price from census")]

/-- Read an extracted-flat `kick_ir` back (the agreement cells' reader). -/
def readRat (j : Json) : Option ℚ := do
  let s ← j.getStr?.toOption
  match s.splitOn "/" with
  | [a, b] => do
      let n ← a.toInt?
      let d ← b.toNat?
      if d = 0 then none else some ((n : ℚ) / d)
  | _ => none

def readNat (j : Json) : Option ℕ := j.getNat?.toOption

def readKop (j : Json) : Option KOp := do
  let op ← (j.getObjValAs? String "op").toOption
  let regs ← (j.getObjVal? "regs").toOption.bind (fun r => r.getArr?.toOption)
  let qs ← regs.toList.mapM readNat
  match op, qs with
  | "CNOT", [c, t] => some (.cnot c t)
  | "Toffoli", [a, b, t] => some (.tof a b t)
  | "KICK", [q] => do let θ ← readRat (← (j.getObjVal? "angle").toOption); some (.kick q θ)
  | "KREG", Q => do
      let θ ← readRat (← (j.getObjVal? "angle").toOption)
      let s ← (j.getObjValAs? Bool "signed").toOption
      some (.kreg Q s θ)
  | _, _ => none

def readKickIr (j : Json) : Option (List KOp) := do
  let ops ← (j.getObjVal? "ops").toOption.bind (fun r => r.getArr?.toOption)
  ops.toList.mapM readKop

/-! ## The documents' kick blocks (the print paths) -/

/-- The full board's kick block: the forms per scope and the lowering's names. The gradient of the full board (its
census over every round and QFT, and `full_board_primitive.divide`'s share) is priced by K4; Lean does not choose it
here (`params_status`). -/
def fullBoardScopes (board : String) : List KickLower.KScope :=
  let hybrid := (board.splitOn "hybrid").length > 1
  let coherent := (board.splitOn "coherent").length > 1
  -- the quotient-stream board (lane Q): J5's Steps 1, 2, 5 and their data / work QFTs; Steps 3-4 are W1 (no phase
  -- product, no QFT, no scratch register)
  if (board.splitOn "quotient").length > 1 then [.step1, .step2, .step5, .qftData, .qftWork] else
  (if hybrid then [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftComparator, .hybridSite]
   else [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch]) ++
  (if coherent then [.qftExponent] else [])

/-- The J5 board's symbolic `kick_ir` (`KSym.j5DocK`), when every kicked scope's threshold is fixed by the declaration
(AF-B2u, or `maxLeafBits`); an automatic threshold depends on `W`, which is K4's on the full board. -/
def j5KickIr (P : ShorLoweringPolicy) (board : String) (σ : KickLower.KScopes) : Json :=
  let kicked := (fullBoardScopes board).filterMap σ
  if (board.splitOn "hybrid").length > 1 then
    Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
      ("why", Json.str "the hybrid's kick-form templates are not printed yet; the lowering is IR.HRSHybrid.ShaveKick")]
  else if kicked.any (fun f => match f with | .b2r 0 => true | _ => false) then
    Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
      ("why", Json.str "an automatic threshold mstar_for(W, g) depends on the full board's W, which K4 chooses")]
  else
    (KSym.kickIrSymbolicOf (KSym.j5DocK P σ { W := 4, g := 0 }) 0).mergeObj (Json.mkObj [("mstar",
      Json.str "per scope (shave_kick_full_board.mstar); the kick templates of threshold m are suffixed _m<m>"),
      ("entry", Json.str "kick_shor (coherent) / kick_readout_round (semiclassical round)")])

/-! ## What each printed kick circuit's certificate is

Every kick block, and the full board's top-level `certificate` when a kick form is declared, names its status as
`certified: <theorem>`, a theorem whose statement covers exactly the printed configuration, or `derived`. It never
borrows the unkicked circuit's theorem (CERT_COVERAGE.md). -/

/-- The full board's kick circuit's certificate: `(certificate, certificate_status)`. J5 and the plain hybrid (no
cuts, no flag-carry Step 3, no driver: `plainHybrid`) are closed by K5 on the policy (P-AF16, P-AF16h; `KickCertFinal`)
and by K2's twins on the tree (`AF.Proofs.KickTreeJ5`, `KickTreeHyb`); the hybrid's other variants have no kick
statement yet. The quotient board's is lane Q's (`AF.Quotient.Kick.circuitJson`). -/
def fullBoardCertificate (board : String) (plainHybrid : Bool := true) : String × String :=
  let has (s : String) := (board.splitOn s).length > 1
  let coherent := has "coherent"
  let cond := "for every scope set and parameters with ScopesOK sigma p and every instance with KickSizeOK: success >= the reference's - 2 epsOf(the circuit's ledger)"
  if has "quotient" then ("derived",
    "derived (not Lean-certified): the quotient board in kick form, Shor.AF.Quotient.QuotientSemiclassicalKickCorrectStmt (tree: QuotientTreeSemiclassicalKickCorrectStmt) is stated, not proved (P-Q5)")
  else if has "tree" then
    if has "hybrid" then
      if !plainHybrid then ("derived",
        "derived (not Lean-certified): the tree's kick-form hybrid certificate (Shor.AF.tree_hybrid_coherent_kick / tree_hybrid_measured_kick) covers the tree's plain hybrid core (IR.HRSHybrid.ShaveKick.afTreeCoherentHybridK / afTreeMeasuredHybridK); with cuts, the flag-carry Step 3 or the approximate-QFT driver the kick-form circuit has no statement yet")
      else if coherent then ("Shor.AF.tree_hybrid_coherent_kick",
        s!"certified: Shor.AF.tree_hybrid_coherent_kick : KickCert.TreeHybridCoherentKickCorrectStmt P t (K2, the tree twin of P-AF16h; the circuit IR.HRSHybrid.ShaveKick.afTreeCoherentHybridK, every policy and tree, odd N, the hybrid's model semantics), {cond}")
      else ("Shor.AF.tree_hybrid_measured_kick",
        s!"certified: Shor.AF.tree_hybrid_measured_kick : KickCert.TreeHybridMeasuredKickCorrectStmt P t (K2, the tree twin of P-AF16h; the circuit IR.HRSHybrid.ShaveKick.afTreeMeasuredHybridK, every policy and tree, odd N, the hybrid's model semantics), {cond}")
    else if coherent then ("Shor.AF.j5_tree_coherent_kick",
      s!"certified: Shor.AF.j5_tree_coherent_kick : KickCert.J5TreeCoherentKickCorrectStmt P t (K2, the tree twin of P-AF16; the circuit Shor.AF.KickBoards.j5TreeCoherentK, every policy and tree, every QSemantics), {cond}")
    else ("Shor.AF.j5_tree_semiclassical_kick",
      s!"certified: Shor.AF.j5_tree_semiclassical_kick : KickCert.J5TreeSemiclassicalKickCorrectStmt P t (K2, the tree twin of P-AF16; the circuit Shor.AF.KickBoards.j5TreeSemiclassicalK, every policy and tree, every QSemantics), {cond}")
  else if has "hybrid" then
    if !plainHybrid then ("derived",
      "derived (not Lean-certified): the kick-form hybrid's certificate (Shor.AF.hybrid_coherent_kick / hybrid_measured_kick) covers the plain hybrid's core (IR.HRSHybrid.ShaveKick.afCoherentHybridK / afMeasuredHybridK); with cuts, the flag-carry Step 3 or the driver no kick statement exists yet")
    else if coherent then ("Shor.AF.hybrid_coherent_kick",
      s!"certified: Shor.AF.hybrid_coherent_kick : KickCert.HybridCoherentKickCorrectStmt P (K5, P-AF16h; the circuit IR.HRSHybrid.ShaveKick.afCoherentHybridK, every policy, odd N, the hybrid's model semantics), {cond}")
    else ("Shor.AF.hybrid_measured_kick",
      s!"certified: Shor.AF.hybrid_measured_kick : KickCert.HybridMeasuredKickCorrectStmt P (K5, P-AF16h; the circuit IR.HRSHybrid.ShaveKick.afMeasuredHybridK, every policy, odd N, the hybrid's model semantics), {cond}")
  else if coherent then ("Shor.AF.j5_coherent_kick",
    s!"certified: Shor.AF.j5_coherent_kick : KickCert.J5CoherentKickCorrectStmt P (K5, P-AF16; the circuit Shor.AF.KickBoards.j5CoherentK, every policy, every QSemantics), {cond}")
  else ("Shor.AF.j5_semiclassical_kick",
    s!"certified: Shor.AF.j5_semiclassical_kick : KickCert.J5SemiclassicalKickCorrectStmt P (K5, P-AF16; the circuit Shor.AF.KickBoards.j5SemiclassicalK, every policy, every QSemantics), {cond}")

/-- A document's full-board certificate and label replaced: on a tree under `full_board`, else at the top level.
`label` is the new `lean_qubits_status`; the label's `theorem` then reads `none (derived)` with the old one as
`theorem_plain` (the theorem of the circuit without the kick forms or the bands). -/
def setFullBoardCert (cert : String × String) (label : Option String) (doc : Json) : Json :=
  let upd (o : Json) : Json :=
    let o := o.mergeObj (Json.mkObj [("certificate", Json.str cert.1), ("certificate_status", Json.str cert.2)])
    match label, o.getObjVal? "qubit_label" with
    | some why, .ok lab =>
        let old := (lab.getObjValAs? String "theorem").toOption.getD ""
        o.mergeObj (Json.mkObj [("qubit_label", lab.mergeObj (Json.mkObj [("lean_qubits_status", Json.str why),
          ("theorem", Json.str "none (derived)"), ("theorem_plain", Json.str old)]))])
    | _, _ => o
  match doc.getObjVal? "full_board" with
  | .ok fb => doc.mergeObj (Json.mkObj [("full_board", upd fb)])
  | .error _ => upd doc

/-- The banded J5 documents (approximate Ross–Selinger families, the banded AF QFT): derived. -/
def bandCertificate : String × String :=
  ("derived", "derived (not Lean-certified): the run with banded AF QFTs (approximate Ross-Selinger families); the run's theorem (J5's, the kick form's or the quotient board's) covers the exact-QFT circuit only, and Hybrid.QftBand.bandedQFT_error : ShaveQftBandStmt bounds each banded QFT (qft_band); no theorem composes them yet")

def bandLabelStatus : String :=
  "derived (not Lean-certified): the figure is the exact-QFT circuit's (theorem_plain); no peak theorem covers the banded QFTs yet"

/-- A banded document's certificate and label, honestly: `derived`. -/
def attestBand (doc : Json) : Json := setFullBoardCert bandCertificate (some bandLabelStatus) doc

def fullBoardKickJson (board : String) (σ : KickLower.KScopes) (plainHybrid : Bool := true) : Json :=
  let kicked := (fullBoardScopes board).filterMap fun s => (σ s).map fun f => (s, f)
  Json.mkObj [("schema", Json.str "forshor.shave-kick/v1"), ("board", Json.str board), ("delta", Json.str "1e-2"),
    ("forms", Json.mkObj (kicked.map fun (s, f) => (s.label, Json.str (formLabel f)))),
    ("mstar", Json.mkObj (kicked.map fun (s, f) => (s.label, match f with
      | .b2r 0 => Json.str "auto (mstar_for(W, g))" | .b2r k => (k : Json) | _ => Json.null))),
    ("transient", Json.mkObj [("host", Json.str (if (board.splitOn "hybrid").length > 1 then "fresh" else "scratch")),
      ("qubit", if (board.splitOn "hybrid").length > 1 then Json.null else Json.str "scratch[0]")]),
    ("lowerer", Json.str (if (board.splitOn "tree-hybrid").length > 1 then "Shor.IR.HRSHybrid.ShaveKick.afTreeMeasuredHybridK / afTreeCoherentHybridK"
      else if (board.splitOn "hybrid").length > 1 then "Shor.IR.HRSHybrid.ShaveKick.afMeasuredHybridK / afCoherentHybridK"
      else if (board.splitOn "tree-j5").length > 1 then "Shor.AF.KickBoards.j5TreeSemiclassicalK / j5TreeCoherentK"
      else if (board.splitOn "tree-quotient").length > 1 then "Shor.AF.Quotient.quotientTreeSemiclassicalK (Shor.AF.KickBoards.j5TreeSemiclassicalK with Steps 3-4 = W1)"
      else if (board.splitOn "quotient").length > 1 then "Shor.AF.Quotient.quotientSemiclassicalK (Shor.AF.KickBoards.j5SemiclassicalK with Steps 3-4 = W1)"
      else "Shor.AF.KickBoards.j5SemiclassicalK / j5CoherentK")),
    ("params_status", Json.str "pending: W, g and the full-board census are K4's (shave_kick.price_full); Lean prints the forms"),
    ("qubits", Json.mkObj [("status", Json.str "derived"), ("label", Json.str "A†, plus one clean qubit (owner ruling)")]),
    ("certificate", Json.mkObj [("status", Json.str (fullBoardCertificate board plainHybrid).2),
      ("peak", Json.str "derived: the kick-form board's peak statements (KickCert.J5CoherentKickPeak2048Stmt, J5SemiclassicalKickPeak2048Stmt, HybridCoherentKickPeak2048Stmt, HybridMeasuredKickPeak2048Stmt) are stated, not proved")])]

/-- **The kick blocks of a `.shave` document**: `shave_kick` (the PP or tree board's product, `ppKick` at 2048) and
`shave_kick_full_board` (`fullBoardKickJson`), each only when the declarations select a kick form there. A
declaration whose PP gradient fits no width within 64 bits prints `shave_kick` with status `refused`
(`R:shave-kick-budget`). With no kick form the document is unchanged. -/
def attestKick (P : ShorLoweringPolicy) (t : ShorLoweringTree) (board fullBoard : String)
    (prim : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) (doc : Json) (plainHybrid : Bool := true) : Json :=
  let ppσ := KickLower.KScopes.ofDecl true prim l {}
  let fullσ := KickLower.KScopes.ofDecl false prim l d
  let doc := match ppσ .product with
    | none => doc
    | some _ =>
        match ppKick P t prim l 2048 with
        | some k =>
          let doc := doc.mergeObj (Json.mkObj [("shave_kick",
            kickJson board l k (KSym.kickIrSymbolic P t (k.mstar.getD KickLower.bigMstar)))])
          -- the record's product is the kicked one: its certificate is the kick's, not the unkicked plan's
          if (doc.getObjVal? "pp_certificate").isOk then
            doc.mergeObj (Json.mkObj [("pp_certificate", Json.str "certified: Shor.AF.prod_approx : KickLower.ProdApproxStmt qs (the kicked product; shave_kick.certificate)")])
          else doc
        | none => doc.mergeObj (Json.mkObj [("shave_kick", Json.mkObj [("schema", Json.str "forshor.shave-kick/v1"),
            ("status", Json.str "refused"), ("why", Json.str "R:shave-kick-budget: no gradient width W <= 64 fits the claim")])])
  if (fullBoardScopes fullBoard).any (fun s => (fullσ s).isSome) then
    -- the full board's top-level certificate and label name the kick circuit's status, not the unkicked theorem's
    -- (the quotient board's are lane Q's, AF.Quotient.Kick.attest)
    let doc := if (fullBoard.splitOn "quotient").length > 1 then doc else
      setFullBoardCert (fullBoardCertificate fullBoard plainHybrid)
        (some "derived (not Lean-certified): the figure is the unkicked circuit's (theorem_plain); the kick-form board's Q is shave_kick_full_board.qubits, whose peak statements are not proved yet") doc
    doc.mergeObj (Json.mkObj [("shave_kick_full_board", (fullBoardKickJson fullBoard fullσ plainHybrid).mergeObj
      (Json.mkObj [("kick_ir", if (fullBoard.splitOn "tree").length > 1 then
          Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
            ("why", Json.str "the tree's full-board kick templates are not printed yet")]
        else j5KickIr P fullBoard fullσ)]))])
  else doc

/-- **COMPAT #24: the declared `a = −M` route on the kick block** (`ScaledCatalyticRoute`). Route A is the default and adds
nothing. A B route (B-Y, B-ext, B-pp) is a declaration, as at `.grow` (no Lean circuit): the kick lowering builds route
A's scaled CT, so the hybrid's `shave_kick_full_board` names the route and marks the `a = −M` member declaration-only;
the consumer prices the declared route. A document without a hybrid kick block is unchanged (the route stays attested
at the top level by `ScaledCatalyticRoute.attest`). -/
def attestRoute (route : ScaledCatalyticRoute) (doc : Json) : Json :=
  if route == .inPlaceMultiply then doc else
  match doc.getObjVal? "shave_kick_full_board" with
  | .ok blk =>
      if (((blk.getObjValD "board").getStr?.toOption.getD "").splitOn "hybrid").length > 1 then
        doc.setObjVal! "shave_kick_full_board" (blk.mergeObj (Json.mkObj [("scaled_route", Json.mkObj [
          ("member", Json.str "cmpLowM"), ("route", Json.str route.label),
          ("status", Json.str "declaration-only, as at .grow (ScaledCatalyticRoute): the kick lowering builds route A's scaled CT; the consumer prices the declared route")])]))
      else doc
  | .error _ => doc

end KickDoc
end AF
end Shor
