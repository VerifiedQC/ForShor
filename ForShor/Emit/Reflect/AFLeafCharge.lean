import ForShor.Emit.Reflect.AFQftBand
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.ShorVerification.Implementation.QubitCount.Statement
import ForShor.ShorVerification.Framework.PhaseLeafQubits

/-!
# Upstream #101 beside `.shave`: the signed-product leaf's charge on the ancilla-free documents

`PhaseLeaf.signedProduct` builds every leaf product by the signed-product arithmetic. That holds
`PhaseLeaf.shellQubitCharge lx lz` more clean qubits than the board's leaf on an `lx × lz` leaf, which is `2w + 1` on a
`w × w` leaf (`Framework/PhaseLeafQubits.lean`). Upstream prices it as a label, with no lowered circuit (`.grow`), and
`.shave` does the same: the printed `shave_ir` stays the board's circuit, and the label adds the charge. Status:
derived.

**Which leaves.** The ancilla-free circuit's leaf products are the `naive_leaf` / `naive_cleaf` calls of its printed
document. `leafCharge d entry env` walks the document from its entry template at the board instance's widths, with
the call targets memoised on (template, widths), and returns the largest `shellQubitCharge` over those calls and its
shape. The leaves of one run take turns, so the run pays its largest leaf's charge (`phaseCharge`), and
`orderFindingPeakLeafD_le_add` (upstream) bounds the peak by the board figure plus that charge. The label counts it in
Q (owner ruling): `qubits` and `qubits_strict` add it.

Cells: `Emit/Tests/ShaveSignedProduct.lean` (the walk against the plan's leaves; the labels).
-/

namespace Shor
namespace AFSym
namespace LeafCharge

open IR

def isLeaf (t : String) : Bool := t == "naive_leaf" || t == "naive_cleaf"

/-- The templates a node calls. -/
partial def callees : Node → List String
  | .call t .. => [t]
  | .seq b => b.flatMap callees
  | .adj b => callees b
  | .cond _ a b => callees a ++ callees b
  | .loop _ _ _ b => callees b
  | .op .. => []

/-- The templates of `d` that reach a leaf call (a fixpoint over the call graph). A call or loop outside them (the
QFTs, adders, the banded QFT's cut parameters) holds no leaf and is not evaluated. -/
def reaching (d : Doc) : List String :=
  let step (acc : List String) : List String :=
    d.templates.filterMap fun tm =>
      if acc.contains tm.name || (callees tm.body).any (fun t => isLeaf t || acc.contains t) then some tm.name
      else none
  (List.range (d.templates.length + 1)).foldl (fun acc _ => step acc) []

/-- Whether a node holds a leaf call, given the reaching templates `R`. -/
partial def holdsLeaf (R : List String) : Node → Bool
  | .call t .. => isLeaf t || R.contains t
  | .seq b => b.any (holdsLeaf R)
  | .adj b => holdsLeaf R b
  | .cond _ a b => holdsLeaf R a || holdsLeaf R b
  | .loop _ _ _ b => holdsLeaf R b
  | .op .. => false

/-- The width variables of an expression. -/
partial def wVars : WExpr → List String
  | .var n => [n]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .max a b | .min a b => wVars a ++ wVars b
  | .opaque _ as => as.flatMap wVars

def pVars : Prop' → List String
  | .lt a b | .le a b | .eq a b | .testBit a b => wVars a ++ wVars b

/-- The width variables a node's leaves depend on: the leaves' widths, and the bounds, guards and relevant call
arguments on the way to them (`rel` gives each template's relevant parameters). -/
partial def needs (d : Doc) (R : List String) (rel : List (String × List String)) (n : Node) : List String :=
  if !holdsLeaf R n then [] else
  match n with
  | .call t ws .. =>
      if isLeaf t then ws.flatMap wVars
      else match d.templates.find? (·.name == t) with
        | some tm => ((tm.wParams.zip ws).filter fun (p, _) => ((rel.lookup t).getD []).contains p).flatMap (wVars ·.2)
        | none => ws.flatMap wVars
  | .seq b => b.flatMap (needs d R rel)
  | .adj b => needs d R rel b
  | .cond g a b => pVars g ++ needs d R rel a ++ needs d R rel b
  | .loop v lo hi b => wVars lo ++ wVars hi ++ (needs d R rel b).filter (· != v)
  | .op .. => []

/-- **The relevant parameters** of each template: those its leaves' widths depend on (a fixpoint). The others, e.g. the
hybrid core's multiplier constant `c` (in its angles only), are not evaluated, and the walk is memoised on the relevant
ones. -/
def relevance (d : Doc) (R : List String) : List (String × List String) :=
  let step (rel : List (String × List String)) : List (String × List String) :=
    d.templates.map fun tm => (tm.name, tm.wParams.filter (needs d R rel tm.body).contains)
  (List.range (d.templates.length + 1)).foldl (fun rel _ => step rel) []

/-- The largest charge with its leaf shape (`(0, 0, 0)` for none). -/
abbrev Best := ℕ × ℕ × ℕ

def better (a b : Best) : Best := if b.1 > a.1 then b else a

abbrev M := StateT (Std.HashMap (String × List ℕ) Best) (Except String)

def liftE {α : Type} (e : Except String α) : M α := StateT.lift e

/-- The walk: `naive_leaf` / `naive_cleaf` calls are leaves (charge `shellQubitCharge xw zw`); every other call that
reaches a leaf (`R`) is followed into its template at its relevant arguments (`rel`), memoised on them. -/
partial def walk (d : Doc) (R : List String) (rel : List (String × List String)) (env : Env) (fuel : ℕ) (n : Node) :
    M Best :=
  if !holdsLeaf R n then return (0, 0, 0) else
  match n with
  | .op .. => return (0, 0, 0)
  | .seq b => b.foldlM (fun acc n => return better acc (← walk d R rel env fuel n)) (0, 0, 0)
  | .adj b => walk d R rel env fuel b
  | .cond g a b => do
      if ← liftE (evalProp env g) then walk d R rel env fuel a else walk d R rel env fuel b
  | .loop v lo hi b => do
      let l ← liftE (evalW env lo)
      let h ← liftE (evalW env hi)
      (List.range (h - l)).foldlM (fun acc i => return better acc (← walk d R rel (env.bindW v (l + i)) fuel b)) (0, 0, 0)
  | .call t ws _ _ => do
      if isLeaf t then
        let vs ← liftE (evalWList env ws)
        let lx := vs.getD 0 0
        let lz := vs.getD 1 0
        return (PhaseLeaf.shellQubitCharge lx lz, lx, lz)
      let some tm := d.templates.find? (·.name == t) | throw s!"leafCharge: no template {t}"
      let ps := (rel.lookup t).getD []
      let args := (tm.wParams.zip ws).filter fun (p, _) => ps.contains p
      let vs ← liftE (evalWList env (args.map (·.2)))
      if let some b := (← get)[(t, vs)]? then return b
      match fuel with
      | 0 => throw s!"leafCharge: fuel exhausted at {t}"
      | fuel + 1 =>
        let r ← walk d R rel { env with w := fun n => ((args.map (·.1)).zip vs).lookup n } fuel tm.body
        modify (·.insert (t, vs) r)
        return r

/-- The largest leaf charge of a document's run from `entry` at the widths `ws`. -/
def leafCharge (d : Doc) (entry : String) (ws : List (String × ℕ)) (opq : String → List ℕ → Option ℕ)
    (coeff : ℕ → ℕ → Option ℚ) : Except String Best := do
  let some tm := d.templates.find? (·.name == entry) | throw s!"leafCharge: no entry {entry}"
  let env : Env := { w := fun n => ws.lookup n, a := fun _ => none, r := fun _ => none, opaqueW := opq,
                     coeff := coeff }
  let R := reaching d
  let (r, _) ← (walk d R (relevance d R) env 4096 tm.body).run {}
  return r

/-! ## Where the leaves sit: the live-qubit walk

A leaf's clean qubits raise the peak only above the board's own peak window. `lwalk` follows the document as `walk`
does and keeps the live offset: `zeroExtend` / `signExtend` add their width, the deallocations remove it (a QFT's
twiddle product runs on its two halves grown by one, `+2`; an AF site runs at `+0`). A leaf at offset `o` with charge
`c` reaches `o + c`; the run's largest such is `W`. The board's peak window `K` (`peakWindow`) is the certified figure's
offset over the same base: J5 and the tree's J5 peak in Step 3's comparator, `step3Peak` (3); the hybrids' coherent
run peaks in the exponent QFT's twiddle window (2) and the measured core at its base (0); a standalone product at its
registers (0). The signed-product leaf adds `max 0 (W − K)`. Checked against `QubitCount.peak` of the instantiated
documents with every leaf charged (`build_scope/build15/oracle`, small instance: J5 and the tree's J5 in both
readouts, the hybrid plain and flag-carry, the tree's hybrid, the products). A leaf-free subtree is taken as returning
to its offset. -/

def isMove (o : String) : Bool := o == "zeroExtend" || o == "signExtend" || o == "zeroDealloc" || o == "signDealloc"

def moveSign (o : String) : Int := if o == "zeroExtend" || o == "signExtend" then 1 else -1

/-- `needs`, with the widths of the moves on the way to a leaf. -/
partial def needsL (d : Doc) (R : List String) (rel : List (String × List String)) (n : Node) : List String :=
  if !holdsLeaf R n then [] else
  match n with
  | .call t ws .. =>
      if isLeaf t then ws.flatMap wVars
      else match d.templates.find? (·.name == t) with
        | some tm => ((tm.wParams.zip ws).filter fun (p, _) => ((rel.lookup t).getD []).contains p).flatMap (wVars ·.2)
        | none => ws.flatMap wVars
  | .seq b => b.flatMap fun c => match c with
      | .op o _ nats _ _ => if isMove o then nats.flatMap wVars else []
      | c => needsL d R rel c
  | .adj b => needsL d R rel b
  | .cond g a b => pVars g ++ needsL d R rel a ++ needsL d R rel b
  | .loop v lo hi b => wVars lo ++ wVars hi ++ (needsL d R rel b).filter (· != v)
  | .op .. => []

def relevanceL (d : Doc) (R : List String) : List (String × List String) :=
  let step (rel : List (String × List String)) : List (String × List String) :=
    d.templates.map fun tm => (tm.name, tm.wParams.filter (needsL d R rel tm.body).contains)
  (List.range (d.templates.length + 1)).foldl (fun rel _ => step rel) []

/-- The largest `offset + charge` with its leaf `(offset, lx, lz)`, if any leaf. -/
abbrev Top := Option (Int × Int × ℕ × ℕ)

def topMax : Top → Top → Top
  | some a, some b => some (if b.1 > a.1 then b else a)
  | some a, none => some a
  | none, b => b

def topShift (o : Int) : Top → Top
  | some (v, off, lx, lz) => some (v + o, off + o, lx, lz)
  | none => none

/-- The walk's value: the top leaf relative to the start, and the net offset. -/
abbrev LRes := Top × Int

abbrev ML := StateT (Std.HashMap (String × List ℕ) LRes) (Except String)

def liftL {α : Type} (e : Except String α) : ML α := StateT.lift e

partial def lwalk (d : Doc) (R : List String) (rel : List (String × List String)) (env : Env) (fuel : ℕ) (n : Node) :
    ML LRes := do
  if !holdsLeaf R n then return (none, 0) else
  match n with
  | .op .. => return (none, 0)
  | .seq b => b.foldlM (fun (acc : LRes) c => do
      match c with
      | .op o _ nats _ _ =>
          if isMove o then
            let v ← liftL (evalW env (nats.headD (.lit 0)))
            return (acc.1, acc.2 + moveSign o * v)
          else return acc
      | c =>
          let r ← lwalk d R rel env fuel c
          return (topMax acc.1 (topShift acc.2 r.1), acc.2 + r.2)) (none, 0)
  | .adj b => do
      let r ← lwalk d R rel env fuel b
      return (topShift (-r.2) r.1, -r.2)
  | .cond g a b => do
      if ← liftL (evalProp env g) then lwalk d R rel env fuel a else lwalk d R rel env fuel b
  | .loop v lo hi b => do
      let l ← liftL (evalW env lo)
      let h ← liftL (evalW env hi)
      (List.range (h - l)).foldlM (fun (acc : LRes) i => do
        let r ← lwalk d R rel (env.bindW v (l + i)) fuel b
        return (topMax acc.1 (topShift acc.2 r.1), acc.2 + r.2)) (none, 0)
  | .call t ws _ _ => do
      if isLeaf t then
        let vs ← liftL (evalWList env ws)
        let lx := vs.getD 0 0
        let lz := vs.getD 1 0
        return (some ((PhaseLeaf.shellQubitCharge lx lz : Int), 0, lx, lz), 0)
      let some tm := d.templates.find? (·.name == t) | throw s!"leafCharge: no template {t}"
      let ps := (rel.lookup t).getD []
      let args := (tm.wParams.zip ws).filter fun (p, _) => ps.contains p
      let vs ← liftL (evalWList env (args.map (·.2)))
      if let some r := (← get)[(t, vs)]? then return r
      match fuel with
      | 0 => throw s!"leafCharge: fuel exhausted at {t}"
      | fuel + 1 =>
        let r ← lwalk d R rel { env with w := fun n => ((args.map (·.1)).zip vs).lookup n } fuel tm.body
        modify (·.insert (t, vs) r)
        return r

/-- **The charge a document prints**: the top leaf's `2w + 1` (`c`), where it sits (`live`, its offset), the board's
peak window `K`, and what Q gains, `k = max 0 (live + c − K)`. -/
structure Charge where
  k : ℕ
  c : ℕ
  lx : ℕ
  lz : ℕ
  live : ℕ
  K : ℕ
  deriving Repr, BEq

/-- The charge of a run of `d` from `entry` at the widths `ws`, over a board whose peak window is `K`. -/
def liveCharge (d : Doc) (entry : String) (ws : List (String × ℕ)) (opq : String → List ℕ → Option ℕ)
    (coeff : ℕ → ℕ → Option ℚ) (K : ℕ) : Except String Charge := do
  let some tm := d.templates.find? (·.name == entry) | throw s!"leafCharge: no entry {entry}"
  let env : Env := { w := fun n => ws.lookup n, a := fun _ => none, r := fun _ => none, opaqueW := opq,
                     coeff := coeff }
  let R := reaching d
  let (r, _) ← (lwalk d R (relevanceL d R) env 4096 tm.body).run {}
  match r.1 with
  | none => return { k := 0, c := 0, lx := 0, lz := 0, live := 0, K }
  | some (v, off, lx, lz) =>
    return { k := (v - K).toNat, c := (v - off).toNat, lx, lz, live := off.toNat, K }

/-- The board's peak window over its base: J5 (and the tree's J5) peak in Step 3's comparator (`step3Peak`, 3); the
hybrid's coherent run in the exponent QFT's twiddle window (2), its measured core at the base (0). -/
def peakWindow (P : ShorLoweringPolicy) (hybrid semiclassical : Bool) : ℕ :=
  if hybrid then (if semiclassical then 0 else 2) else step3Peak P.negation 4398

def runEntry (d : Doc) (semiclassical : Bool) : String :=
  if semiclassical && d.entry == "shave_shor" && d.templates.any (·.name == "shave_readout_round") then
    "shave_readout_round" else d.entry

/-- The run's charge on a full-board document at the board instance (`AFSym.boardWidths`), from the printed `entry`
(the semiclassical readout of a `shave_shor` document runs its round). -/
def boardCharge (P : ShorLoweringPolicy) (d : Doc) (hybrid semiclassical : Bool) : Except String Charge :=
  liveCharge d (runEntry d semiclassical) (boardWidths semiclassical) (Reflect.policyOpaqueDispatch P)
    (AFIR.coeffDispatch P) (peakWindow P hybrid semiclassical)

/-- The PhaseProduct board's product (`shave_product`, or the tree's `shave_tree`) at `2048 × 2048`: its registers are
the board's base and its peak (`K = 0`). -/
def productCharge (P : ShorLoweringPolicy) (d : Doc) (entry : String := "shave_product") : Except String Charge :=
  liveCharge d entry [("xw", 2048), ("zw", 2048)] (Reflect.policyOpaqueDispatch P) (AFIR.coeffDispatch P) 0

/-- The chip's text: what Q gains, and the leaf it comes from. -/
def chargeText (b : Charge) : String :=
  let leaf := if b.lx == b.lz then s!"w = {b.lx}" else s!"{b.lx} x {b.lz}"
  if b.k == b.c then
    (if b.lx == b.lz then s!"plus 2w + 1 = {b.k} clean qubits (signedProduct leaf, {leaf})"
     else s!"plus {b.k} clean qubits (signedProduct leaf, {leaf})")
  else s!"plus {b.k} clean qubits (signedProduct leaf, {leaf}: 2w + 1 = {b.c}, run {b.K - b.live} below the board's peak)"

open Lean (Json toJson) in
/-- **The label with the signed-product leaf's charge** counted in Q: `qubits` and `qubits_strict` add `k`, the
chip says so (`chargeText`), and `signed_product_leaf` gives the leaf, where it sits and the rule. -/
def withCharge (b : Charge) (label : Json) : Json :=
  let q := (label.getObjValAs? ℕ "qubits").toOption.getD 0
  let qs := (label.getObjValAs? ℕ "qubits_strict").toOption.getD (q + 1)
  let chip := (label.getObjValAs? String "label").toOption.getD ""
  label.mergeObj (Json.mkObj [
    ("qubits", toJson (q + b.k)), ("qubits_strict", toJson (qs + b.k)),
    ("label", Json.str (chip ++ ", " ++ chargeText b)),
    ("qubits_status", Json.str "derived (not Lean-certified): the board figure plus what the signed-product leaf's clean qubits add over its peak (upstream #101; no lowered circuit, as at .grow)"),
    ("signed_product_leaf", Json.mkObj [
      ("qubits", toJson b.k), ("charge", toJson b.c), ("leaf", Json.mkObj [("lx", toJson b.lx), ("lz", toJson b.lz)]),
      ("live_offset", toJson b.live), ("peak_window", toJson b.K),
      ("rule", Json.str "Q gains max(0, max over the run's leaves of (live offset + shellQubitCharge lx lz) - peak window). shellQubitCharge = 2w + 1 on a w x w leaf; a leaf's live offset is what is grown around it (a QFT twiddle product +2, an AF site +0); the peak window is the board's own (J5: Step 3's comparator, step3Peak = 3; hybrid coherent: the exponent QFT, 2; hybrid measured core and a standalone product: 0)"),
      ("status", Json.str "derived (not Lean-certified): upstream prices the form as a label (Implementation/QubitCount/LeafPeak.lean, PPPath.peak: max(table peak, parent extra + leaf hold + charge)); the AF circuit is printed with the board's leaves; the rule is checked against QubitCount.peak of the instantiated documents with every leaf charged at the small instance")])])

open Lean (Json toJson) in
/-- A label key of `j` with the charge, or an error record. -/
def chargeKey (j : Json) (key : String) (b : Except String Charge) : Json :=
  match b, j.getObjVal? key with
  | .ok b, .ok l => j.mergeObj (Json.mkObj [(key, withCharge b l)])
  | .error e, _ => j.mergeObj (Json.mkObj [("signed_product_leaf_error", Json.str e)])
  | _, .error _ => j

/-- **The `.shave` full-board document with the signed-product leaf**: `qubit_label` (the run, on the printed
`shave_ir` `d`) and `pp_qubit_label` (the board's product) with their charges. -/
def chargeDoc (P : ShorLoweringPolicy) (d : Doc) (hybrid semiclassical : Bool) (j : Lean.Json) : Lean.Json :=
  chargeKey (chargeKey j "qubit_label" (boardCharge P d hybrid semiclassical)) "pp_qubit_label"
    (productCharge P (doc P))

/-- **The tree's `.shave` document with the signed-product leaf**: `full_board.qubit_label` (the run, on the printed
full-board `shave_ir` `d`) and the record's `pp_qubit_label` (the tree's product, `shave_tree`). -/
def chargeTreeDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (d : Doc) (hybrid semiclassical : Bool)
    (j : Lean.Json) : Lean.Json :=
  let fb := (j.getObjVal? "full_board").toOption.getD (Lean.Json.mkObj [])
  let j := j.mergeObj (Lean.Json.mkObj [("full_board", chargeKey fb "qubit_label" (boardCharge P d hybrid semiclassical))])
  chargeKey j "pp_qubit_label" (productCharge P (treeDoc P t) "shave_tree")

end LeafCharge
end AFSym
end Shor
