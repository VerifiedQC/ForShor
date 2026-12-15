import ForShor.Emit.Reflect.AFPTPCensus

/-!
# Symbolic `shave_ptp_ir`: one parametric body per PTP band and sign flags

`Reflect/AFPTPTargets.lean` extracts `PTP.AF.lower` once per visited call. That document grows with the
width: 3.0 MB at `n = 48`, 16 MB at 192 and 83 MB at 384 (interpreted, 71 s), several hundred MB at 2048
(round 13). This file states the same lowering **once per band and sign-flag triple**, parametric in the
operand widths, as `AFSymbolic.lean` does for the PhaseProduct. The document's size does not depend on `n`.

**Mirrored** (`PhaseTripleProduct/AF/Statement.lean`):

| Real definition | Symbolic emitter |
|---|---|
| `lowerFuel`'s choice (`Pt.choose`, `limbWidth3 < 1`) | the dispatchers `shave_ptp_<fx fy fz>` |
| `leaf` | `shave_ptp_leaf_<fs>`: the CNOT-conjugated grid, the signs of two's-complement top bits as `Node.cond` |
| `nodeSteps` / `pointSteps` | `shave_ptp_band_<i>_<fs>`: per point, the `child3` call, or the three departures, `child3`, the returns |
| the x-departure's blocks `evalPP 0 (some b) (ax γ) (.row r Yl gy) (.row r Zl gz)` | the sub-template `…_xb`, called per static bit with its control and angle |
| the y-departure's blocks `evalPP 0 (some b) (ay γ) (.reg Rx false) (.row r Zl gz)` | the sub-template `…_yb` |
| the z-departure's blocks `callChild 0 (some b) (az γ) Rx Ry false false` | `AFSym.callChildSym` into the PP dispatcher |
| `departWith`, `retOps`, the adders | `AFSym.departSym`, `retSym` and the PP document's adder templates |

The PhaseProduct children are calls into the symbolic PP document (`AFSym.doc P`) that the document
includes. The point coefficients follow `AFPTPIR.coeffWith`: PP points first, then the PTP bands' points.

**Count.** `countAt` is a structural evaluator of any IR document at given widths. It counts `CNOT`,
`Toffoli`, `CPhase` and `CCPhase`, memoises every call on its template and width arguments, and never
builds a gate. `shaveJsonSym` prints the census row `census3` (the generator count) with
`census_agrees = (countAt of the printed IR = census3)`.

**Checked** (`Tests/ShavePTPSym.lean`), at small widths and an arbitrary weight oracle:
- the instantiated entry agrees gate by gate with `PTP.AF.lowerW`;
- `countAt` = `census3` = the resources of the real circuit;
- the document's size is the same at every `n`.
-/

namespace Shor
namespace AFPTPSym

open IR AF AFSym Operations PTP PTP.AF

def fs (fx fy fz : Bool) : String := AFPTPIR.flagStr fx ++ AFPTPIR.flagStr fy ++ AFPTPIR.flagStr fz

def dispName (fx fy fz : Bool) : String := "shave_ptp_" ++ fs fx fy fz
def leafNm (fx fy fz : Bool) : String := "shave_ptp_leaf_" ++ fs fx fy fz
def bandNm (i : ℕ) (fx fy fz : Bool) : String := s!"shave_ptp_band_{i}_" ++ fs fx fy fz

/-- A band template's width parameters: the three widths, the limb width and every limb's width. -/
def ptpParams (k : ℕ) : List String :=
  ["xw", "yw", "zw", "W"] ++ (List.range k).map (fun j => s!"xL{j}") ++
    (List.range k).map (fun j => s!"yL{j}") ++ (List.range k).map (fun j => s!"zL{j}")

/-- The arguments of `ptpParams k` at widths `xw, yw, zw` (`limbWidth3`, `limbs`). -/
def ptpArgs (k : ℕ) (xw yw zw : WExpr) : List WExpr :=
  let W := WExpr.min (.div xw (wl k)) (.min (.div yw (wl k)) (.div zw (wl k)))
  let len (w : WExpr) (j : ℕ) : WExpr :=
    if j + 1 = k then .sub w (.mul (wl j) W) else .min W (.sub w (.mul (wl j) W))
  [xw, yw, zw, W] ++ (List.range k).map (len xw) ++ (List.range k).map (len yw) ++
    (List.range k).map (len zw)

def ptpVars (k : ℕ) : List WExpr := (ptpParams k).map WExpr.var

def xyz : List RegExpr := [.var "x", .var "y", .var "z"]

/-- `±(cE · Π mags)`. -/
def angleOf (cE : AExpr) (ng : Bool) (mags : List WExpr) : AExpr :=
  let a := mags.foldl (fun a m => AExpr.mul a m) cE
  if ng then .neg a else a

/-! ## Tap blocks over the three registers -/

def tapsCall3 (k : ℕ) (nm : String) (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (mags : List WExpr)
    (b : RegExpr) : Node :=
  .call nm (ptpVars k) [angleOf cE ng mags] ((match ctrl with | none => [] | some c => [c]) ++ xyz ++ [b])

def tapBlockTemplate3 (k : ℕ) (nm : String) (controlled : Bool) (P : List Partner) : B Unit := do
  let ctrl : Option RegExpr := if controlled then some (.var "ctrl") else none
  let body ← tapsSym ctrl (.var "t") false [] P (.var "b")
  let t : Template :=
    { name := nm, wParams := ptpParams k, aParams := ["t"],
      rParams := (if controlled then ["ctrl"] else []) ++ ["x", "y", "z", "b"], body := body,
      provenance := "Shor.AF.tapsAgainst" }
  addTemplate t

def ppTarget (ctrl : Option RegExpr) : String := if ctrl.isSome then "shave_cproduct" else "shave_product"

/-! ## The evaluated products inside the departures -/

/-- `evalPPz l ctrl a (.reg X sx) (.row r L f)`, `a = ±cE`. -/
def evalPPzSym (k : ℕ) (pfx : String) (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (X : SR) (sx : Bool)
    (r : List ℤ) (L : List SR) (f : List Bool) : B Node :=
  match planRow r f with
  | none => pure (.seq [])
  | some rp => do
      let ng' := ng != decide (rp.sigma < 0)
      let s := sideSym L f rp
      tapBlockTemplate3 k (pfx ++ "_t") ctrl.isSome [⟨X, sx, 1⟩]
      let d ← departSym s fun b n2 ms => pure (tapsCall3 k (pfx ++ "_t") ctrl cE (ng' != n2) ms b)
      let ch ← callChildSym (ppTarget ctrl) ctrl cE ng' X s.R sx false none
      pure (.seq [d, ch, ← retSym s])

/-- `evalPP l ctrl a (.row r xl fx) (.row r zl fz)`, `a = ±cE` (`norm`: a single `±1` support makes both
registers). -/
def evalPPSym (k : ℕ) (pfx : String) (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (r : List ℤ)
    (xl : List SR) (fx : List Bool) (zl : List SR) (fz : List Bool) : B Node :=
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then
        callChildSym (ppTarget ctrl) ctrl cE ng (xl.getD j ⟨"x", wl 0, wl 0⟩) (zl.getD j ⟨"z", wl 0, wl 0⟩)
          (fx.getD j false) (fz.getD j false) none
      else multi
  | _ => multi
where
  multi : B Node :=
    match planRow r fx with
    | none => pure (.seq [])
    | some rp => do
        let ngx := ng != decide (rp.sigma < 0)
        let s := sideSym xl fx rp
        tapBlockTemplate3 k (pfx ++ "_tx") ctrl.isSome (linRow r zl fz)
        let d ← departSym s fun b n2 ms => pure (tapsCall3 k (pfx ++ "_tx") ctrl cE (ngx != n2) ms b)
        let ez ← evalPPzSym k (pfx ++ "_z") ctrl cE ngx s.R false r zl fz
        pure (.seq [d, ez, ← retSym s])

/-- A sub-template of a departure's blocks: `ctrl` (the static bit), angle `t`, the three registers. -/
def subTemplate (k : ℕ) (nm : String) (body : B Node) : B Unit := do
  let st ← get
  let (bd, st') := body.run (0, st.2)
  set (st.1, st'.2)
  let t : Template :=
    { name := nm, wParams := ptpParams k, aParams := ["t"], rParams := ["ctrl", "x", "y", "z"],
      body := bd, provenance := "Shor.PTP.AF.pointSteps" }
  addTemplate t

/-! ## The band body -/

/-- One point (`pointSteps`), at angle `±cE`. -/
def pointSym3 (k : ℕ) (pfx : String) (cE : AExpr) (r : List ℤ) (xl yl zl : List SR)
    (gx gy gz : List Bool) : B Node :=
  match support r with
  | [j] => do
      let c3 : ℤ := (r.getD j 0) ^ 3
      let tgt := dispName (gx.getD j false) (gy.getD j false) (gz.getD j false)
      let X := xl.getD j ⟨"x", wl 0, wl 0⟩
      let Y := yl.getD j ⟨"y", wl 0, wl 0⟩
      let Z := zl.getD j ⟨"z", wl 0, wl 0⟩
      pure (.call tgt [X.len, Y.len, Z.len] [angleOf cE (decide (c3 < 0)) [wl c3.natAbs]] [X.reg, Y.reg, Z.reg])
  | _ =>
      match planRow r gx, planRow r gy, planRow r gz with
      | some px, some py, some pz => do
          let nx := decide (px.sigma < 0)
          let ny := nx != decide (py.sigma < 0)
          let nz := ny != decide (pz.sigma < 0)
          let spx := sideSym xl gx px
          let spy := sideSym yl gy py
          let spz := sideSym zl gz pz
          let xb := pfx ++ "_xb"
          let yb := pfx ++ "_yb"
          subTemplate k xb (evalPPSym k xb (some (.var "ctrl")) (.var "t") false r yl gy zl gz)
          subTemplate k yb (evalPPzSym k yb (some (.var "ctrl")) (.var "t") false spx.R false r zl gz)
          let dx ← departSym spx fun b n2 ms =>
            pure (.call xb (ptpVars k) [angleOf cE (nx != n2) ms] (b :: xyz))
          let dy ← departSym spy fun b n2 ms =>
            pure (.call yb (ptpVars k) [angleOf cE (ny != n2) ms] (b :: xyz))
          let dz ← departSym spz fun b n2 ms =>
            callChildSym "shave_cproduct" (some b) (angleOf cE false ms) (nz != n2) spx.R spy.R false false none
          let c3 : Node := .call (dispName false false false) [spx.R.len, spy.R.len, spz.R.len]
            [angleOf cE nz []] [spx.R.reg, spy.R.reg, spz.R.reg]
          pure (.seq [dx, dy, dz, c3, ← retSym spz, ← retSym spy, ← retSym spx])
      | _, _, _ => pure (.seq [])

/-- The band template of PTP band `i` (table `T`, PTP coefficient offset `off`) at sign flags `fx fy fz`, with
its sub-templates. -/
def bandTemplatesFor (T : PTPTable) (i off : ℕ) (fx fy fz : Bool) : List Template :=
  let nm := bandNm i fx fy fz
  let W := WExpr.var "W"
  let xl := limbsSymV "x" T.k
  let yl := limbsSymV "y" T.k
  let zl := limbsSymV "z" T.k
  let prog : B Node := do
    let mut out : Array Node := #[]
    for l in List.range T.pts.length do
      let cE := AExpr.coeff (.var "phi") (off + l) W
      out := out.push (← pointSym3 T.k (nm ++ "_p" ++ toString l) cE (row T.k (T.pts.getD l (.int 0)))
        xl yl zl (limbFlags T.k fx) (limbFlags T.k fy) (limbFlags T.k fz))
    pure (.seq out.toList)
  let r := prog.run (0, #[])
  { name := nm, wParams := ptpParams T.k, aParams := ["phi"], rParams := ["x", "y", "z"], body := r.1,
    provenance := "Shor.PTP.AF.nodeSteps" } :: r.2.2.toList

/-! ## The leaf and the dispatchers -/

/-- `kont neg` under the two's-complement sign of each `(signed, index, width)` (a top bit is negative). -/
def signs : List (Bool × WExpr × WExpr) → Bool → (Bool → Node) → Node
  | [], n, kont => kont n
  | (sg, i, w) :: rest, n, kont =>
      if sg then .cond (.eq (.add i (wl 1)) w) (signs rest (!n) kont) (signs rest n kont)
      else signs rest n kont

/-- `Σ wts w s` as a sign and a magnitude: `2^w − 1`, or `−1`. -/
def sumW (w : WExpr) (signed : Bool) : Bool × WExpr :=
  if signed then (true, wl 1) else (false, .sub (pow2 w) (wl 1))

/-- `PTP.AF.leaf phi x y z fx fy fz`. -/
def leafTemplate (fx fy fz : Bool) : Template :=
  let xw := WExpr.var "xw"
  let yw := WExpr.var "yw"
  let zw := WExpr.var "zw"
  let i := WExpr.var "i"
  let j := WExpr.var "j"
  let d := WExpr.var "d"
  let xq := RegExpr.qubit (.var "x") i
  let yq := RegExpr.qubit (.var "y") j
  let zq := RegExpr.qubit (.var "z") d
  let phi := AExpr.var "phi"
  let cph (a b : RegExpr) (n : Bool) (mags : List WExpr) : Node :=
    .op "CPhase" [a, b] [] (some (.div2 (angleOf phi n mags))) []
  let cnot : Node := .op "CNOT" [xq, yq] [] none []
  let part1 := Node.loop "i" (wl 0) xw (.loop "j" (wl 0) yw (.seq [cnot,
    .loop "d" (wl 0) zw (signs [(fx, i, xw), (fy, j, yw), (fz, d, zw)] true fun n =>
      cph yq zq n [pow2 i, pow2 j, pow2 d]), cnot]))
  let (ny, my) := sumW yw fy
  let (nx, mx) := sumW xw fx
  let part2 := Node.loop "i" (wl 0) xw (.loop "d" (wl 0) zw (signs [(fx, i, xw), (fz, d, zw)] ny fun n =>
    cph xq zq n [pow2 i, pow2 d, my]))
  let part3 := Node.loop "j" (wl 0) yw (.loop "d" (wl 0) zw (signs [(fy, j, yw), (fz, d, zw)] nx fun n =>
    cph yq zq n [pow2 j, pow2 d, mx]))
  { name := leafNm fx fy fz, wParams := ["xw", "yw", "zw"], aParams := ["phi"], rParams := ["x", "y", "z"],
    body := .seq [part1, part2, part3], provenance := "Shor.PTP.AF.leaf" }

/-- The dispatcher: `lowerFuel`'s choice on widths. -/
def dispatcher (Pt : PTPPolicy) (fx fy fz : Bool) : Template :=
  let xw := WExpr.var "xw"
  let yw := WExpr.var "yw"
  let zw := WExpr.var "zw"
  let leaf : Node := .call (leafNm fx fy fz) [xw, yw, zw] [.var "phi"] xyz
  let body := (Pt.bands.zipIdx).foldr (fun bi rest =>
      let (b, i) := bi
      let k := b.table.k
      .cond (.le (wl b.threshold) (.max xw (.max yw zw)))
        (.cond (.le (wl 1) (.min (.div xw (wl k)) (.min (.div yw (wl k)) (.div zw (wl k)))))
          (.call (bandNm i fx fy fz) (ptpArgs k xw yw zw) [.var "phi"] xyz) leaf)
        rest) leaf
  { name := dispName fx fy fz, wParams := ["xw", "yw", "zw"], aParams := ["phi"], rParams := ["x", "y", "z"],
    body := body, provenance := "Shor.PTP.AF.lowerFuel" }

def flagTriples : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- **The symbolic `shave_ptp_ir` document** of `Pt`, its PP children through `ofPolicyShaved P`: the
entry `shave_ptp` (signed operands), eight dispatchers and leaves, the band templates, and the symbolic PP
document. Its size does not depend on the operand widths. -/
def doc (P : ShorLoweringPolicy) (Pt : PTPPolicy) : Doc :=
  let base := AFPTPIR.ppBase P
  let bands := (Pt.bands.zipIdx).flatMap fun bi =>
    let (b, i) := bi
    let off := base + ((Pt.bands.take i).map fun b => pointCount b.table.k).sum
    flagTriples.flatMap fun f => bandTemplatesFor b.table i off f.1 f.2.1 f.2.2
  let entry : Template :=
    { name := "shave_ptp", wParams := ["xw", "yw", "zw"], aParams := ["phi"], rParams := ["x", "y", "z"],
      body := .call (dispName true true true) [.var "xw", .var "yw", .var "zw"] [.var "phi"] xyz,
      provenance := "Shor.PTP.AF.lower" }
  let ppDoc := AFSym.doc P
  { templates := entry :: flagTriples.map (fun f => dispatcher Pt f.1 f.2.1 f.2.2) ++
      flagTriples.map (fun f => leafTemplate f.1 f.2.1 f.2.2) ++ bands ++ ppDoc.templates
    opaqueFns := ppDoc.opaqueFns
    entry := "shave_ptp" }

/-- The entry instantiated at the canonical registers of `(wx, wy, wz)`. -/
def instantiateAt (P : ShorLoweringPolicy) (Pt : PTPPolicy) (ptpW : PTPTable → ℕ → ℕ → ℚ) (d : Doc)
    (wx wy wz : ℕ) (phi : Angle) (fuel : ℕ := 100000) : Except String LowGate :=
  let s : AFPTPIR.Sig3 := ⟨wx, wy, wz, true, true, true⟩
  IR.instantiate d "shave_ptp"
    { w := fun n => if n == "xw" then some wx else if n == "yw" then some wy
        else if n == "zw" then some wz else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n => if n == "x" then some (ExtReg.ofReg (AFPTPIR.canonX s))
        else if n == "y" then some (ExtReg.ofReg (AFPTPIR.canonY s))
        else if n == "z" then some (ExtReg.ofReg (AFPTPIR.canonZ s)) else none
      opaqueW := AFSym.opaqueFn
      coeff := AFPTPIR.coeffWith P Pt ptpW } fuel

/-! ## A structural count of an IR document -/

/-- Memoised template counts, keyed by name and width arguments. -/
abbrev CMemo := List ((String × List ℕ) × GateResources)

private def opResources : String → Option GateResources
  | "CNOT" => some { cnot := 1 }
  | "Toffoli" => some { toffoli := 1 }
  | "CPhase" => some (Rec.tapCost false)
  | "CCPhase" => some (Rec.tapCost true)
  | _ => none

/-- Count a rectangular grid once when its loop indices only select equally priced sign
branches. Check the actual body, not the template name. Unknown bounds, calls or differing
branches go through the general interpreter, including its errors. -/
private partial def gridCost? (env : Env) (indices : List String) : Node → Option GateResources
  | .op name _ _ _ _ => opResources name
  | .seq bs => bs.foldlM (fun acc n => return GateResources.seq acc (← gridCost? env indices n)) {}
  | .loop v (.lit 0) (.var w) inner => do
      guard (!indices.contains w)
      let n ← env.w w
      return Rec.scale n (← gridCost? env (v :: indices) inner)
  | .cond (.eq (.add (.var i) (.lit 1)) (.var w)) t e => do
      guard (indices.contains i || (env.w i).isSome)
      guard (indices.contains w || (env.w w).isSome)
      let cost ← gridCost? env indices t
      guard (cost == (← gridCost? env indices e))
      return cost
  | _ => none

/-- The count of a node (no gate is built; calls memoised on their width arguments). -/
partial def countNode (d : Doc) (env : Env) : Node → StateT CMemo (Except String) GateResources
  | .op nm _ _ _ _ => do
      let some cost := opResources nm | throw s!"countAt: op {nm} is not counted"
      return cost
  | .seq bs => bs.foldlM (fun acc n => return GateResources.seq acc (← countNode d env n)) {}
  | .adj b => countNode d env b
  | .cond g t e => do
      if ← liftExcept (evalProp env g) then countNode d env t else countNode d env e
  | .loop v lo hi b => do
      let l ← liftExcept (evalW env lo)
      let h ← liftExcept (evalW env hi)
      if h ≤ l then return {}
      if let some cost := gridCost? env [v] b then return Rec.scale (h - l) cost
      (List.range (h - l)).foldlM (fun acc i => return GateResources.seq acc (← countNode d (env.bindW v (l + i)) b)) {}
  | .call nm ws _ _ => do
      let vs ← liftExcept (ws.mapM (evalW env))
      match (← get).lookup (nm, vs) with
      | some r => pure r
      | none =>
          match d.templates.find? (·.name == nm) with
          | none => throw s!"countAt: unknown template {nm}"
          | some t => do
              let r ← countNode d (env.call t.wParams vs [] [] [] []) t.body
              modify (((nm, vs), r) :: ·)
              pure r
where
  liftExcept {α : Type} (e : Except String α) : StateT CMemo (Except String) α := fun m => e.map (·, m)

/-- **The structural count** of the call `t` at widths `ws`. -/
def countAt (d : Doc) (t : String) (ws : List ℕ) : Except String GateResources :=
  match d.templates.find? (·.name == t) with
  | none => .error s!"countAt: unknown template {t}"
  | some tm =>
      let env : Env :=
        { w := fun _ => none, a := fun _ => none, r := fun _ => none,
          opaqueW := AFSym.opaqueFn, coeff := fun _ _ => none }
      ((countNode d (env.call tm.wParams ws [] [] [] []) tm.body).run []).map (·.1)

/-! ## The document's keys -/

open Lean (Json toJson) in
/-- The `.shave` keys of the PTP document at the top call `(n, n, n)`, with the symbolic IR. -/
def shaveJsonSym (P : ShorLoweringPolicy) (Pt : PTPPolicy) (certificate : String) (n : ℕ) :
    Except String (List (String × Json)) := do
  let d := doc P Pt
  let s : AFPTPIR.Sig3 := ⟨n, n, n, true, true, true⟩
  let c := AFPTPIR.census3 P Pt s
  let r ← countAt d "shave_ptp" [n, n, n]
  let row := Json.mkObj [("wx", toJson n), ("wy", toJson n), ("wz", toJson n),
    ("h", toJson c.h), ("x", toJson c.x), ("cnot", toJson c.cnot), ("toffoli", toJson c.toffoli),
    ("rz", toJson c.rz), ("census_agrees", toJson (r == c))]
  pure [("schema", Json.str "forshor.shave/v2"),
    ("policy_schema", Json.str "forshor.ptp-policy-submission/v1"),
    ("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str certificate),
    ("lowerer", Json.str "Shor.PTP.AF.lower"),
    ("pp_lowerer", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy"),
    ("coeff_convention", Json.str "coeff(phi, g, W): g < pp_points indexes the PP policy's concatenated points (Cramer weights); g ≥ pp_points indexes the PTP bands' concatenated points (PTP.AF.weight); W the node's limb width; pow(b, e) = b^e"),
    ("census_convention", Json.str "one row per top call (signed operands): h, x, cnot, toffoli, rz are AFPTPIR.census3 (the count of PTP.AF.lowerW's steps; CPhase = 2 CNOT + 3 Rz, CCPhase = 2 CNOT + 2 Toffoli + 5 Rz, PP children at AF.Rec.census); census_agrees: it equals the structural count of shave_ptp_ir at that call (AFPTPSym.countAt)"),
    ("pp_points", toJson (AFPTPIR.ppBase P)),
    ("shave_census", Json.arr #[row]),
    ("shave_ptp_ir", IR.docJson d)]

end AFPTPSym
end Shor
