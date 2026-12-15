import ForShor.Emit.Reflect.Targets
import ForShor.Emit.IR.Json
import ForShor.Emit.IR.Instantiate
import ForShor.ShorVerification.Implementation.AF.Census

/-!
# The ancilla-free IR (`shave_ir`): templates of `AF.signedPlan` / `ofPolicyShaved`

A `forshor.ir/v1` document of the ancilla-free lowering of a policy's phase products. It is the
`shave_ir` key of BUILD_SCOPE C §3.2(a). Its gate ops are `CNOT`, `Toffoli`, `CPhase` and `CCPhase`
only, the four the engine's `ir_v1` already parses, plus `call`s.

**How it is extracted.** By evaluation, not by reflection. The shaved node is a list program over
qubit lists (`AF.nodeOps`, `departWith`, `sidePlan`'s folds). The `MetaM` translator of `Extract.lean`
cannot reduce such a program on symbolic slots: its symbolic-length folds are hand-stated by name
there. So `bodyOf` runs the verified definitions themselves (`AF.evalPP`, `AF.planRow`, `AF.sidePlan`,
`AF.callChild`) on canonical registers at every width pair the dispatcher visits. It translates each
op as `AF.opPlan` and `lowerGateRec` lower it:

| `AF.Op` | IR node | as in |
|---|---|---|
| `cnot c t` | `CNOT` | `PhaseLoweringPlan.CNOT` |
| `tof a b t` | `Toffoli` | `PhaseLoweringPlan.Toffoli` |
| `tap θ a b` | `CPhase` | `signedBase θ (bitReg a) (bitReg b)`, one `CPhase` |
| `ctap θ c a b` | `CCPhase` | `cSignedBase`, one `CCPhase` |
| `child`/`cchild` | `call shave_(c)product_w<wx>_<wz>` | `AF.opPlan`'s `rec`/`crec` |
| the same, not narrower than the node | `call naive_leaf` / `naive_cleaf` | `opPlan`'s fallback |

**Templates.** There is one per visited signature (controlled or not, `wx`, `wz`):
`shave_product_w<wx>_<wz>` (registers `x, z`) and `shave_cproduct_w<wx>_<wz>` (registers `ctrl, x, z`),
each with angle `phi`. Qubits are `RegExpr.qubit` of the template's registers. A child's operands are
`activeSlice`s, checked to be contiguous, else extraction fails. A node with no table, or one that does
not shave, is a call to `naive_leaf` / `naive_cleaf`, the existing hand-stated leaves
(`Reflect/Targets.lean`).

Every tap angle is linear in the node's point angle `φ · c_l`. Running point `l` at angle `1` gives an
integer multiplier `t`, and the IR angle is `coeff(phi, off + l, W) · t` (`AExpr.coeff`, `mul`,
`neg`). Here `W` is the node's limb width and `off` is the band's offset in the concatenated point
lists, the policy document's `Registry.coeffOffset` convention, so the engine's policy oracle serves
it unchanged. `coeffDispatch P` is that oracle on the Lean side.

**Dispatchers.** `shave_product` and `shave_cproduct` (widths `xw, zw`) route to the template of
`(xw, zw)` with one guard per visited pair (`xw · 2^24 + zw`). An unvisited pair calls the nonexistent
`shave_width_not_extracted`, so `instantiate` refuses it rather than guessing.

**What is checked** (`ForShor/Emit/Tests/Shave.lean`, small widths): the instantiated dispatcher agrees
gate by gate with `lowerGateRec (AF.signedPlan P φ x z)` and its controlled twin (`lowGateAgrees`).
The document's structural count (`docCount`) and the instantiated circuit's resources both equal
`AF.Rec.census` / `cCensus`. This is evidence at the sampled widths, not a theorem.
-/

namespace Shor
namespace AFIR

open IR AF Operations

/-! ## Signatures and names -/

/-- A visited call: controlled or not, operand widths. -/
structure Sig where
  ctrl : Bool
  wx : ℕ
  wz : ℕ
  deriving BEq, Repr, DecidableEq

/-- The template name of a signature. -/
def Sig.name (s : Sig) : String :=
  (if s.ctrl then "shave_cproduct_w" else "shave_product_w") ++ toString s.wx ++ "_" ++ toString s.wz

/-- The canonical registers a signature is extracted on. -/
def canonX (wx : ℕ) : ExtReg := ExtReg.ofReg (Reg.interval 0 wx)
def canonZ (wx wz : ℕ) : ExtReg := ExtReg.ofReg (Reg.interval wx wz)
def canonCtrl (wx wz : ℕ) : ℕ := wx + wz

/-! ## The coefficient convention -/

/-- The offset of the band chosen at width `n` in the concatenated point lists. -/
def bandOffset (P : ShorLoweringPolicy) (n : ℕ) : ℕ :=
  ((P.bands.take (P.bands.findIdx fun b => decide (b.threshold ≤ n))).map fun b => q b.table.k).sum

/-- The `coeff` oracle: a concatenated point index against the bands in order. -/
def coeffFrom : List PolicyBand → ℕ → ℕ → Option ℚ
  | [], _, _ => none
  | b :: bs, l, mv =>
      if h : l < q b.table.k then
        some (cramerCoeffFromPtsWidth b.table.k mv b.table.pts b.table.hpts ⟨l, h⟩)
      else coeffFrom bs (l - q b.table.k) mv

/-- The `coeff` oracle of a policy's `shave_ir`. -/
def coeffDispatch (P : ShorLoweringPolicy) : ℕ → ℕ → Option ℚ := coeffFrom P.bands

/-! ## Translating one op -/

/-- A qubit of the node, as an operand of the template. -/
def qref (x z : ExtReg) (ctrl : Option ℕ) (q : ℕ) : Except String RegExpr :=
  if ctrl == some q then .ok (.var "ctrl")
  else match x.active.qubits.findIdx? (· == q) with
    | some i => .ok (.qubit (.var "x") (.lit i))
    | none => match z.active.qubits.findIdx? (· == q) with
      | some i => .ok (.qubit (.var "z") (.lit i))
      | none => .error s!"shave_ir: qubit {q} is outside the node's registers"

/-- A child operand, as a contiguous slice of one of the node's registers. -/
def sliceRef (x z : ExtReg) (X : Reg) : Except String RegExpr :=
  let tryIn (nm : String) (r : ExtReg) : Option RegExpr :=
    match X.qubits.head? with
    | none => none
    | some q0 =>
        match r.active.qubits.findIdx? (· == q0) with
        | none => none
        | some lo =>
            if (r.active.qubits.drop lo).take X.qubits.length == X.qubits then
              some (.activeSlice (.var nm) (.lit lo) (.lit (lo + X.qubits.length)))
            else none
  match tryIn "x" x with
  | some e => .ok e
  | none => match tryIn "z" z with
    | some e => .ok e
    | none => .error "shave_ir: a child operand is not a contiguous slice of the node's registers"

/-- `cE · t` for an integer multiplier `t`. -/
def scaleA (cE : AExpr) (t : ℚ) : Except String AExpr :=
  if t.den != 1 then .error s!"shave_ir: a non-integer angle multiplier {t}"
  else
    let n := t.num.natAbs
    let e := if n == 1 then cE else AExpr.mul cE (.lit n)
    .ok (if t.num < 0 then .neg e else e)

/-- One op of a node body (`controlled` says which dispatcher the body belongs to), with the
signatures it calls. -/
def opNode (x z : ExtReg) (ctrl : Option ℕ) (controlled : Bool) (bound : ℕ) (cE : AExpr) :
    Op → Except String (Node × List Sig)
  | .cnot c t => do
      pure (.op "CNOT" [← qref x z ctrl c, ← qref x z ctrl t] [] none [], [])
  | .tof a b t => do
      pure (.op "Toffoli" [← qref x z ctrl a, ← qref x z ctrl b, ← qref x z ctrl t] [] none [], [])
  | .tap θ a b => do
      pure (.op "CPhase" [← qref x z ctrl a, ← qref x z ctrl b] [] (some (← scaleA cE θ)) [], [])
  | .ctap θ c a b => do
      pure (.op "CCPhase" [← qref x z ctrl c, ← qref x z ctrl a, ← qref x z ctrl b] []
        (some (← scaleA cE θ)) [], [])
  | .child _ θ X Z => do
      let xr ← sliceRef x z X
      let zr ← sliceRef x z Z
      let a ← scaleA cE θ
      if !controlled && phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound then
        let s : Sig := ⟨false, X.qubits.length, Z.qubits.length⟩
        pure (.call s.name [] [a] [xr, zr], [s])
      else
        pure (.call "naive_leaf" [.lit X.qubits.length, .lit Z.qubits.length] [a] [xr, zr], [])
  | .cchild _ c θ X Z => do
      let cr ← qref x z ctrl c
      let xr ← sliceRef x z X
      let zr ← sliceRef x z Z
      let a ← scaleA cE θ
      if controlled && phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound then
        let s : Sig := ⟨true, X.qubits.length, Z.qubits.length⟩
        pure (.call s.name [] [a] [cr, xr, zr], [s])
      else
        pure (.call "naive_cleaf" [.lit X.qubits.length, .lit Z.qubits.length] [a] [cr, xr, zr], [])

/-! ## One template -/

/-- The leaf call of a signature (no table, or the node does not shave). -/
def leafCall (s : Sig) : Node :=
  if s.ctrl then
    .call "naive_cleaf" [.lit s.wx, .lit s.wz] [.var "phi"] [.var "ctrl", .var "x", .var "z"]
  else .call "naive_leaf" [.lit s.wx, .lit s.wz] [.var "phi"] [.var "x", .var "z"]

/-- The body of a signature's template and the signatures it calls: `AF.signedPlanOf`'s (or
`cSignedPlanOf`'s) node, point by point as `AF.nodeOps` lays it out. -/
def bodyOf (P : ShorLoweringPolicy) (s : Sig) : Except String (Node × List Sig) := do
  let x := canonX s.wx
  let z := canonZ s.wx s.wz
  let ctrl := if s.ctrl then some (canonCtrl s.wx s.wz) else none
  match P.choose (phaseInputSize x z) with
  | none => pure (leafCall s, [])
  | some T =>
      if !shaveable T s.wx s.wz then pure (leafCall s, [])
      else
        let W := phaseLimbWidth x z T.k
        let off := bandOffset P (phaseInputSize x z)
        let xl := limbs x.active T.k W
        let zl := limbs z.active T.k W
        let fl := limbFlags T.k true
        let mut nodes : Array Node := #[]
        let mut sigs : Array Sig := #[]
        for l in List.range T.pts.length do
          let r := row T.k (T.pts.getD l (.int 0))
          let cE := AExpr.coeff (.var "phi") (off + l) (.lit W)
          for o in evalPP l ctrl 1 (.row r xl fl) (.row r zl fl) do
            let (n, ss) ← opNode x z ctrl s.ctrl (phaseInputSize x z) cE o
            nodes := nodes.push n
            sigs := sigs ++ ss.toArray
        pure (.seq nodes.toList, sigs.toList)

/-- The template of a signature. -/
def templateOf (s : Sig) (body : Node) : Template :=
  { name := s.name
    wParams := []
    aParams := ["phi"]
    rParams := if s.ctrl then ["ctrl", "x", "z"] else ["x", "z"]
    body := body
    provenance := if s.ctrl then "Shor.AF.cSignedPlan" else "Shor.AF.signedPlan" }

/-- Every signature reachable from `todo` with its template, parents before children
(fuel-bounded worklist). -/
def collect (P : ShorLoweringPolicy) :
    ℕ → List Sig → List Sig → List (Sig × Template) → Except String (List (Sig × Template))
  | _, [], _, acc => .ok acc.reverse
  | 0, _ :: _, _, _ => .error "shave_ir: extraction fuel exhausted"
  | fuel + 1, s :: rest, seen, acc =>
      if seen.contains s then collect P fuel rest seen acc
      else do
        let (body, kids) ← bodyOf P s
        collect P fuel (rest ++ kids) (s :: seen) ((s, templateOf s body) :: acc)

/-! ## The document -/

/-- The guard key of a width pair. -/
def pairKey (wx wz : ℕ) : ℕ := wx * 2 ^ 24 + wz

/-- A dispatcher over the visited signatures of one flavour. -/
def dispatcher (controlled : Bool) (sigs : List Sig) : Template :=
  let key : WExpr := .add (.mul (.var "xw") (.lit (2 ^ 24))) (.var "zw")
  let regs : List RegExpr := if controlled then [.var "ctrl", .var "x", .var "z"] else [.var "x", .var "z"]
  let miss : Node := .call "shave_width_not_extracted" [] [] []
  { name := if controlled then "shave_cproduct" else "shave_product"
    wParams := ["xw", "zw"]
    aParams := ["phi"]
    rParams := if controlled then ["ctrl", "x", "z"] else ["x", "z"]
    body := (sigs.filter (·.ctrl == controlled)).foldr
      (fun s rest => .cond (.eq key (.lit (pairKey s.wx s.wz))) (.call s.name [] [.var "phi"] regs) rest)
      miss
    provenance := if controlled then "Shor.AF.cSignedPlan" else "Shor.AF.signedPlan" }

/-- **The `shave_ir` document** of `P` for the root calls `roots` (uncontrolled) and `croots`
(controlled): the two dispatchers, the two leaves, and the template of every visited signature. -/
def doc (P : ShorLoweringPolicy) (roots croots : List (ℕ × ℕ)) (fuel : ℕ := 100000) :
    Except String Doc := do
  let todo := roots.map (fun p => (⟨false, p.1, p.2⟩ : Sig)) ++ croots.map (fun p => ⟨true, p.1, p.2⟩)
  let ts ← collect P fuel todo [] []
  let sigs := ts.map (·.1)
  pure { templates := [dispatcher false sigs, dispatcher true sigs, Reflect.naiveLeafTemplate,
           Reflect.naiveCLeafTemplate] ++ ts.map (·.2)
         opaqueFns := []
         entry := "shave_product" }

/-! ## The structural count -/

/-- The gate count of one node, the called templates' counts looked up in `tbl`. -/
def nodeCount (tbl : List (String × GateResources)) : Node → Except String GateResources
  | .op "CNOT" _ _ _ _ => .ok { cnot := 1 }
  | .op "Toffoli" _ _ _ _ => .ok { toffoli := 1 }
  | .op "CPhase" _ _ _ _ => .ok (Rec.tapCost false)
  | .op "CCPhase" _ _ _ _ => .ok (Rec.tapCost true)
  | .op name _ _ _ _ => .error s!"shave_ir count: unexpected op {name}"
  | .seq body => body.foldlM (fun acc n => return GateResources.seq acc (← nodeCount tbl n)) {}
  | .call "naive_leaf" [.lit a, .lit b] _ _ => .ok (Rec.leaf false a b)
  | .call "naive_cleaf" [.lit a, .lit b] _ _ => .ok (Rec.leaf true a b)
  | .call name _ _ _ => match tbl.lookup name with
    | some r => .ok r
    | none => .error s!"shave_ir count: {name} not counted yet"
  | _ => .error "shave_ir count: unexpected node"

/-- The count of every extracted template, children first. -/
def templateCounts (d : Doc) : Except String (List (String × GateResources)) :=
  (d.templates.filter (fun t => t.name.startsWith "shave_product_w" ||
      t.name.startsWith "shave_cproduct_w")).reverse.foldlM
    (fun tbl t => return (t.name, ← nodeCount tbl t.body) :: tbl) []

/-- The document's count of the call `(controlled, wx, wz)`. -/
def docCount (d : Doc) (s : Sig) : Except String GateResources := do
  match (← templateCounts d).lookup s.name with
  | some r => pure r
  | none => .error s!"shave_ir count: {s.name} not in the document"

/-! ## Instantiation -/

/-- The environment of the dispatcher at the canonical registers of `s`, at angle `phi`. -/
def env (P : ShorLoweringPolicy) (s : Sig) (phi : Angle) : IR.Env where
  w := fun n => if n == "xw" then some s.wx else if n == "zw" then some s.wz else none
  a := fun n => if n == "phi" then some phi else none
  r := fun n =>
    if n == "x" then some (canonX s.wx) else if n == "z" then some (canonZ s.wx s.wz)
    else if n == "ctrl" then some (ExtReg.ofReg (Reg.singleton (canonCtrl s.wx s.wz))) else none
  opaqueW := fun _ _ => none
  coeff := coeffDispatch P

/-- The dispatcher of `d`, instantiated at the canonical registers of `s`. -/
def instantiateAt (P : ShorLoweringPolicy) (d : Doc) (s : Sig) (phi : Angle) (fuel : ℕ := 4096) :
    Except String LowGate :=
  IR.instantiate d (if s.ctrl then "shave_cproduct" else "shave_product") (env P s phi) fuel

/-- The real lowered circuit at the canonical registers of `s`. -/
def realAt (P : ShorLoweringPolicy) (s : Sig) (phi : Angle) : LowGate :=
  if s.ctrl then lowerGateRec (AF.cSignedPlan P (canonCtrl s.wx s.wz) phi (canonX s.wx) (canonZ s.wx s.wz))
  else lowerGateRec (AF.signedPlan P phi (canonX s.wx) (canonZ s.wx s.wz))

/-- The census of a signature. -/
def censusOf (P : ShorLoweringPolicy) (s : Sig) : GateResources :=
  if s.ctrl then Rec.cCensus P s.wx s.wz else Rec.census P s.wx s.wz

/-! ## The `.shave` document -/

open Lean (Json toJson) in
/-- The resource document a `submittedOverflow := .shave` policy prints (`forshor.shave/v1`): the
certificate it rests on, the per-root structural count with its agreement with `AF.Rec.census`, and
`shave_ir` itself. -/
def shaveDocumentJson (P : ShorLoweringPolicy) (certificate : String) (roots croots : List (ℕ × ℕ)) :
    Except String Json := do
  let d ← doc P roots croots
  let calls : List Sig :=
    roots.map (fun p => ⟨false, p.1, p.2⟩) ++ croots.map (fun p => ⟨true, p.1, p.2⟩)
  let census ← calls.mapM fun s => do
    let r ← docCount d s
    pure (Json.mkObj [("controlled", toJson s.ctrl), ("wx", toJson s.wx), ("wz", toJson s.wz),
      ("h", toJson r.h), ("x", toJson r.x), ("cnot", toJson r.cnot), ("toffoli", toJson r.toffoli),
      ("rz", toJson r.rz), ("census_agrees", toJson (r == censusOf P s))])
  pure (Json.mkObj [
    ("schema", Json.str "forshor.shave/v1"),
    ("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str certificate),
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved"),
    ("coeff_convention", Json.str "coeff(phi, l, W): l indexes the bands' concatenated points (policy-document offsets), W the node's limb width"),
    ("shave_census", Json.arr census.toArray),
    ("shave_ir", IR.docJson d)])

end AFIR
end Shor
