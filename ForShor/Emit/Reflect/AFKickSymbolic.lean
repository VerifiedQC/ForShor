import ForShor.Emit.Reflect.AFSymbolic
import ForShor.ShorVerification.Implementation.AF.KickLower

/-!
# The symbolic `kick_ir`: the kick-form product, one body per band (K3; `lanes/K/KICK_IR_SCHEMA.md` §3)

`AFSymbolic`'s band bodies with the tap emission replaced by `KickForm.realise`'s, parametric in the operand
widths. The node's arithmetic (limbs, side plans, departures with their adders, returns, children) is
`AFSymbolic`'s own code (`sideSym`, `departSym`, `retSym`, `adderTemplates`, `limbsSymV`, `linRow`), called with a
kick-form `onBit`. The kick-form pieces:

* **block** (`blockSym`, one template per point and side, as `tapBlockTemplate`): `realise`'s `block`. Plain:
  `ublock` on the bit `b`. Controlled (the `and` form): `Toffoli c b t`, `ublock` on the transient `t`, `Toffoli c b t`.
  `ublock` is, per partner, a fan-out `CNOT`, the register kick of `−(θ/2) · r · val(R ⊕ b)` (`kregSym`: a `KREG` at
  `mstar` bits or more, else one `KICK` per bit), the fan-out again, then one `KICK` of `(θ/2) · Σ r · sumw(R)` on the
  bit. An empty partner is dropped, and a block with every partner empty emits nothing.
* **flush** (after each side's departure, after a compensation, at the end of a leaf): the deferred terms, one
  register kick per partner. Their coefficient is a closed form, not an accumulator: over a departure the bits'
  weights sum to `Σγ = εd + Σ_t s_t 2^{h_t} sumw(w_{j_t}, f_{j_t})` (`gammaSym`; `sumw` is `2^m − 1` unsigned and
  `−1` signed). So the deferred coefficient of partner `R` is `(a/2) · r_R · Σγ`. This is a derivation, checked by
  instantiation against `realise` (`Tests/ShaveKickSym.lean`), not proved.
* `KICK [q] [pos, neg] θ` is a site kick of `θ · (pos − neg)`. `KREG [R] [pos, neg] θ [signed]` is a register kick
  of `θ · (pos − neg) · val_signed(R)`.

The threshold `mstar` is a literal of the document (one document per kick form). Instantiation (`instantiateK`)
reads the document back to `KickForm.KOp`s.
-/

namespace Shor
namespace KSym

open IR AF AFSym AF.KickForm

def kickNode (q : RegExpr) (θ : AExpr) (pp nn : WExpr) : Node := .op "KICK" [q] [pp, nn] (some θ) []
def kregNode (R : RegExpr) (θ : AExpr) (pp nn : WExpr) (signed : Bool) : Node :=
  .op "KREG" [R] [pp, nn] (some θ) [signed]

def sumW (l : List WExpr) : WExpr := l.foldl (fun a b => WExpr.add a b) (wl 0)

/-- `kreg'`: the register kick of `θ · (pp − nn) · val(R)` at `mstar` bits or more, else bit by bit (bit `i`'s weight
`2^i`, a signed register's top bit `−2^(m−1)`); nothing for an empty register. -/
def kregSym (mstar : ℕ) (R : SR) (signed : Bool) (θ : AExpr) (pp nn : WExpr) : B Node := do
  let v ← fresh "k"
  let i := WExpr.var v
  let norm := kickNode (R.q i) θ (.mul pp (pow2 i)) (.mul nn (pow2 i))
  let bit := if signed then
      Node.cond (.eq (.add i (wl 1)) R.len) (kickNode (R.q i) θ (.mul nn (pow2 i)) (.mul pp (pow2 i))) norm
    else norm
  pure (.cond (.eq R.len (wl 0)) (.seq [])
    (.cond (.le (wl mstar) R.len) (kregNode R.reg θ pp nn signed) (.loop v (wl 0) R.len bit)))

/-- `Σ r · sumw(R)` over the partners, split into its positive and negative parts. -/
def sumwPN (P : List Partner) : WExpr × WExpr :=
  let parts := P.map fun pt =>
    let f := pt.factor.natAbs
    if pt.signed then (if pt.factor < 0 then (wl f, wl 0) else (wl 0, wl f))
    else
      let m := WExpr.mul (wl f) (.sub (pow2 pt.r.len) (wl 1))
      if pt.factor < 0 then (wl 0, m) else (m, wl 0)
  (sumW (parts.map (·.1)), sumW (parts.map (·.2)))

/-- `ublock` on the bit `bb` at the block angle `t` against the partners `P`. -/
def ublockSym (mstar : ℕ) (bb : RegExpr) (t : AExpr) (P : List Partner) : B Node := do
  let mut out : Array Node := #[]
  for pt in P do
    let v ← fresh "f"
    let fan := Node.loop v (wl 0) pt.r.len (.op "CNOT" [bb, pt.r.q (.var v)] [] none [])
    let f := wl pt.factor.natAbs
    let (pp, nn) := if pt.factor < 0 then (f, wl 0) else (wl 0, f)
    let kr ← kregSym mstar pt.r pt.signed (.div2 t) pp nn
    out := out.push (.cond (.eq pt.r.len (wl 0)) (.seq []) (.seq [fan, kr, fan]))
  let (sp, sn) := sumwPN P
  out := out.push (kickNode bb (.div2 t) sp sn)
  pure (.cond (.eq (sumW (P.map (·.r.len))) (wl 0)) (.seq []) (.seq out.toList))

/-- `block`: plain, or the controlled `and` form on the transient `tq`. -/
def blockSym (mstar : ℕ) (ctrl : Option (RegExpr × RegExpr)) (b : RegExpr) (t : AExpr) (P : List Partner) :
    B Node := do
  match ctrl with
  | none => ublockSym mstar b t P
  | some (c, tq) =>
      let u ← ublockSym mstar tq t P
      pure (.cond (.eq (sumW (P.map (·.r.len))) (wl 0)) (.seq [])
        (.seq [.op "Toffoli" [c, b, tq] [] none [], u, .op "Toffoli" [c, b, tq] [] none []]))

def ctrlRegs : Bool → Option (RegExpr × RegExpr)
  | true => some (.var "ctrl", .var "tq")
  | false => none

/-- The block template of a point and side (`tapBlockTemplate`'s kick form). -/
def blockTemplate (mstar k : ℕ) (nm : String) (controlled : Bool) (P : List Partner) : B Unit := do
  let body ← blockSym mstar (ctrlRegs controlled) (.var "b") (.var "t") P
  let t : Template :=
    { name := nm, wParams := bandParams k, aParams := ["t"],
      rParams := if controlled then ["ctrl", "tq", "x", "z", "b"] else ["x", "z", "b"],
      body := body, provenance := "Shor.AF.KickForm.block" }
  addTemplate t

def blockCall (k : ℕ) (nm : String) (controlled : Bool) (cE : AExpr) (ng : Bool) (mags : List WExpr)
    (b : RegExpr) : B Node := do
  let a := mags.foldl (fun a m => AExpr.mul a m) cE
  let a := if ng then AExpr.neg a else a
  let regs := if controlled then [RegExpr.var "ctrl", .var "tq", .var "x", .var "z", b] else [.var "x", .var "z", b]
  pure (.call nm ((bandParams k).map WExpr.var) [a] regs)

/-- **`Σγ` of a departure**, split into its positive and negative parts: `εd + Σ_t s_t 2^{h_t} sumw(src_{j_t})`. -/
def gammaSym (s : SideSym) : WExpr × WExpr :=
  let ed : WExpr × WExpr := if s.f.getD s.rp.d false then (wl 0, pow2 s.md) else (pow2 s.md, wl 0)
  let parts := s.rp.terms.map fun t =>
    let S := s.src t.j
    if s.f.getD t.j false then
      let m := wl (2 ^ t.h)
      if t.s < 0 then (m, wl 0) else (wl 0, m)
    else
      let m := WExpr.mul (wl (2 ^ t.h)) (.sub (pow2 S.len) (wl 1))
      if t.s < 0 then (wl 0, m) else (m, wl 0)
  (sumW (ed.1 :: parts.map (·.1)), sumW (ed.2 :: parts.map (·.2)))

/-- The flush of a departure against `P` at the point angle `±cE`: per partner `(a/2) · r · Σγ`. -/
def flushDepart (mstar : ℕ) (cE : AExpr) (ng : Bool) (P : List Partner) (g : WExpr × WExpr) : B Node := do
  let mut out : Array Node := #[]
  for pt in P do
    let f := wl pt.factor.natAbs
    let plus := (ng == decide (pt.factor < 0))
    let (pp, nn) := if plus then (WExpr.mul f g.1, WExpr.mul f g.2) else (WExpr.mul f g.2, WExpr.mul f g.1)
    out := out.push (← kregSym mstar pt.r pt.signed (.div2 cE) pp nn)
  pure (.seq out.toList)

/-- The compensation of a child call and its flush (`callChildK`'s first window). -/
def compSymK (mstar : ℕ) (ctrl : Option (RegExpr × RegExpr)) (cE : AExpr) (ng : Bool) (X Z : SR) (sx sz : Bool) :
    B Node := do
  let a := if ng then AExpr.neg cE else cE
  let one (b : RegExpr) (P : SR) (signedP : Bool) (scale : WExpr) : B (Node × Node) := do
    let t := AExpr.mul a (pow2 scale)
    let blk ← blockSym mstar ctrl b t [⟨P, signedP, 1⟩]
    let fl ← kregSym mstar P signedP (.div2 t) (wl 1) (wl 0)
    pure (blk, fl)
  if !sx && !sz then
    let (b1, f1) ← one X.last (Z.take (.sub Z.len (wl 1))) false X.len
    let (b2, f2) ← one Z.last (X.take (.sub X.len (wl 1))) false Z.len
    pure (.seq [b1, b2, f1, f2])
  else if !sx then
    let (b1, f1) ← one X.last Z true X.len
    pure (.seq [b1, f1])
  else if !sz then
    let (b1, f1) ← one Z.last X true Z.len
    pure (.seq [b1, f1])
  else pure (.seq [])

def leafNameK (controlled : Bool) : String := if controlled then "kick_cleaf" else "kick_leaf"
def productNameK (controlled : Bool) : String := if controlled then "kick_cproduct" else "kick_product"

def regsK (controlled : Bool) (X Z : RegExpr) : List RegExpr :=
  if controlled then [.var "ctrl", .var "tq", X, Z] else [X, Z]

/-- `callChildK` and the child: compensation and its flush, then the child (narrower: a dispatcher call; else the
leaf); nothing for an empty operand. -/
def callChildSymK (mstar : ℕ) (tgt : String) (controlled : Bool) (cE : AExpr) (ng : Bool) (X Z : SR) (sx sz : Bool)
    (bound : Option WExpr) : B Node := do
  let comp ← compSymK mstar (ctrlRegs controlled) cE ng X Z sx sz
  let a := if ng then AExpr.neg cE else cE
  let regs := regsK controlled X.reg Z.reg
  let child := match bound with
    | some bd => Node.cond (.lt (.max X.len Z.len) bd) (.call tgt [X.len, Z.len] [a] regs)
        (.call (leafNameK controlled) [X.len, Z.len] [a] regs)
    | none => .call tgt [X.len, Z.len] [a] regs
  pure (.cond (.eq X.len (wl 0)) (.seq []) (.cond (.eq Z.len (wl 0)) (.seq []) (.seq [comp, child])))

/-- One point of the node in kick form. -/
def pointSymK (mstar k : ℕ) (pfx tgt : String) (controlled : Bool) (cE : AExpr) (r : List ℤ) (xl zl : List SR)
    (fl : List Bool) (bound : WExpr) : B Node :=
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then
        callChildSymK mstar tgt controlled cE false (xl.getD j ⟨"x", wl 0, wl 0⟩) (zl.getD j ⟨"z", wl 0, wl 0⟩)
          (fl.getD j false) (fl.getD j false) (some bound)
      else multi
  | _ => multi
where
  multi : B Node :=
    match planRow r fl with
    | none => pure (.seq [])
    | some rp => do
        let neg1 := decide (rp.sigma < 0)
        let sx := sideSym xl fl rp
        let sz := sideSym zl fl rp
        let Px := linRow r zl fl
        let Pz : List Partner := [⟨sx.R, false, 1⟩]
        blockTemplate mstar k (pfx ++ "_kx") controlled Px
        blockTemplate mstar k (pfx ++ "_kz") controlled Pz
        let dx ← departSym sx fun b ng ms => blockCall k (pfx ++ "_kx") controlled cE (neg1 != ng) ms b
        let fx ← flushDepart mstar cE neg1 Px (gammaSym sx)
        let dz ← departSym sz fun b ng ms => blockCall k (pfx ++ "_kz") controlled cE ng ms b
        let fz ← flushDepart mstar cE false Pz (gammaSym sz)
        let ch ← callChildSymK mstar tgt controlled cE false sx.R sz.R false false (some bound)
        pure (.seq [dx, fx, dz, fz, ch, ← retSym sz, ← retSym sx])

def bandNameK (controlled : Bool) (i : ℕ) : String :=
  (if controlled then "kick_cband_" else "kick_band_") ++ toString i

/-- A band's body in kick form, the child of point `l` (when narrower) a call to `tgt l`. -/
def bandBodyK (mstar : ℕ) (pfx : String) (T : ToomCookTable) (off : ℕ) (controlled : Bool) (tgt : ℕ → String) :
    Node × List Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let W := WExpr.var "W"
  let xl := limbsSymV "x" T.k
  let zl := limbsSymV "z" T.k
  let fl := limbFlags T.k true
  let prog : B Node := do
    let mut out : Array Node := #[]
    for l in List.range T.pts.length do
      let cE := AExpr.coeff (.var "phi") (off + l) W
      out := out.push (← pointSymK mstar T.k (pfx ++ "_p" ++ toString l) (tgt l) controlled cE
        (row T.k (T.pts.getD l (.int 0))) xl zl fl (.max xw zw))
    pure (.seq out.toList)
  let r := prog.run (0, #[])
  (r.1, r.2.2.toList)

/-- The kick-form leaf (`leafK φ X Z true true`): one block per bit of `X` against `Z` at `φ · w_i`, then the flush
of `Z` at `(φ/2) · sumw(X, signed) = −φ/2`. -/
def leafTemplateK (mstar : ℕ) (controlled : Bool) : Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let X : SR := ⟨"x", wl 0, xw⟩
  let Z : SR := ⟨"z", wl 0, zw⟩
  let prog : B Node := do
    let v ← fresh "l"
    let i := WExpr.var v
    let tPos := AExpr.mul (.var "phi") (pow2 i)
    let bPos ← blockSym mstar (ctrlRegs controlled) (X.q i) tPos [⟨Z, true, 1⟩]
    let bNeg ← blockSym mstar (ctrlRegs controlled) (X.q i) (.neg tPos) [⟨Z, true, 1⟩]
    let fl ← kregSym mstar Z true (.div2 (.var "phi")) (wl 0) (wl 1)
    pure (.cond (.eq xw (wl 0)) (.seq [])
      (.seq [.loop v (wl 0) xw (.cond (.eq (.add i (wl 1)) xw) bNeg bPos), fl]))
  { name := leafNameK controlled, wParams := ["xw", "zw"], aParams := ["phi"],
    rParams := if controlled then ["ctrl", "tq", "x", "z"] else ["x", "z"],
    body := (prog.run (0, #[])).1, provenance := "Shor.AF.KickForm.leafK" }

/-- The dispatcher (`AF.KickLower.pick` on `.bands`). -/
def dispatcherK (P : ShorLoweringPolicy) (controlled : Bool) : Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let regs := regsK controlled (.var "x") (.var "z")
  let leaf : Node := .call (leafNameK controlled) [xw, zw] [.var "phi"] regs
  let body := (P.bands.zipIdx).foldr (fun bi rest =>
      let (b, i) := bi
      let T := b.table
      let rowsPlan := T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome
      let shave : Node := if rowsPlan then
          .cond (.le (wl 1) (.min (.div xw (wl T.k)) (.div zw (wl T.k))))
            (.call (bandNameK controlled i) (bandArgs T.k xw zw) [.var "phi"] regs) leaf
        else leaf
      .cond (.le (wl b.threshold) (.max xw zw)) shave rest) leaf
  { name := productNameK controlled, wParams := ["xw", "zw"], aParams := ["phi"]
    rParams := if controlled then ["ctrl", "tq", "x", "z"] else ["x", "z"]
    body := body, provenance := "Shor.AF.KickLower.lowKOps" }

def bandTemplatesK (mstar : ℕ) (P : ShorLoweringPolicy) : List Template :=
  (P.bands.zipIdx).flatMap fun bi =>
    let (b, i) := bi
    let off := ((P.bands.take i).map fun b => q b.table.k).sum
    [false, true].flatMap fun c =>
      let (bd, blocks) := bandBodyK mstar (bandNameK c i) b.table off c fun _ => productNameK c
      { name := bandNameK c i, wParams := bandParams b.table.k, aParams := ["phi"]
        rParams := if c then ["ctrl", "tq", "x", "z"] else ["x", "z"]
        body := bd, provenance := "Shor.AF.KickLower.lowKOps (node)" } :: blocks

/-! ## The square+strip unsigned site in kick form (`kick_using`, `kick_cusing`; `KickLower.siteOps` at `ρ = num/den`) -/

def usingNameK (controlled : Bool) : String := if controlled then "kick_cusing" else "kick_using"

def usingTemplateK (mstar num den : ℕ) (controlled : Bool) : Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let nm := usingNameK controlled
  let X : SR := ⟨"x", wl 0, xw⟩
  let Z : SR := ⟨"z", wl 0, zw⟩
  let leaf := ((callChildSymK mstar (productNameK controlled) controlled (.var "phi") false X Z false false none).run
    (0, #[])).1
  let B := WExpr.div (.sub (.add xw zw) (wl 1)) zw
  let blk (lo hi : WExpr) : RegExpr := .activeSlice (.var "x") lo hi
  let ang (b : WExpr) : AExpr := .mul (.var "phi") (pow2 (.mul b zw))
  let blocks : Node := .seq [
    .loop "b" (wl 0) (.sub B (wl 1))
      (.call nm [zw, zw] [ang (.var "b")] (regsK controlled (blk (.mul (.var "b") zw) (.add (.mul (.var "b") zw) zw)) (.var "z"))),
    .call nm [.sub xw (.mul (.sub B (wl 1)) zw), zw] [ang (.sub B (wl 1))]
      (regsK controlled (blk (.mul (.sub B (wl 1)) zw) xw) (.var "z"))]
  { name := nm, wParams := ["xw", "zw"], aParams := ["phi"],
    rParams := if controlled then ["ctrl", "tq", "x", "z"] else ["x", "z"],
    body := .cond (.lt xw zw) (.call nm [zw, xw] [.var "phi"] (regsK controlled (.var "z") (.var "x")))
      (.cond (.eq zw (wl 0)) (.seq [])
        (.cond (.le (.mul xw (wl den)) (.mul (wl num) zw)) leaf blocks)),
    provenance := "Shor.AF.KickLower.siteOps" }

/-- **The symbolic `kick_ir`** of `P` at the threshold `mstar`: two dispatchers, two band bodies per band with their
block templates, the adders, two leaves. Its size does not depend on the operand width. -/
def docK (P : ShorLoweringPolicy) (mstar : ℕ) : Doc :=
  { templates := [dispatcherK P false, dispatcherK P true] ++ bandTemplatesK mstar P ++ adderTemplates ++
      [leafTemplateK mstar false, leafTemplateK mstar true, usingTemplateK mstar 1 1 false, usingTemplateK mstar 1 1 true]
    opaqueFns := [("pow", 2)]
    entry := "kick_product" }

/-! ## Trees (`AF.KickLower.pick` on a tree node) -/

def treeNameK (controlled : Bool) (path : String) : String :=
  (if controlled then "kick_ctree_" else "kick_tree_") ++ path

/-- `AFSym.treeTemplates` in kick form: one template per tree node and flavour. -/
partial def treeTemplatesK (P : ShorLoweringPolicy) (mstar : ℕ) (controlled : Bool) :
    ShorLoweringTree → String → String × List Template
  | .leaf, _ => (leafNameK controlled, [])
  | .bands, _ => (productNameK controlled, [])
  | .node band arity children, path =>
      let kids := (List.finRange arity).map fun i =>
        treeTemplatesK P mstar controlled (children i) (path ++ "_" ++ toString i.val)
      match P.tableAt band with
      | none => (leafNameK controlled, [])
      | some T =>
          if arity = q T.k then
            let xw := WExpr.var "xw"
            let zw := WExpr.var "zw"
            let regs := regsK controlled (.var "x") (.var "z")
            let leaf : Node := .call (leafNameK controlled) [xw, zw] [.var "phi"] regs
            let off := ((P.bands.take band).map fun b => q b.table.k).sum
            let rowsPlan := T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome
            let tgt (l : ℕ) : String := (kids.getD l (leafNameK controlled, [])).1
            let bodyName := treeNameK controlled path ++ "_body"
            let body : Node := if rowsPlan then
                .cond (.le (wl 1) (.min (.div xw (wl T.k)) (.div zw (wl T.k))))
                  (.call bodyName (bandArgs T.k xw zw) [.var "phi"] regs) leaf
              else leaf
            let rps : List String := if controlled then ["ctrl", "tq", "x", "z"] else ["x", "z"]
            let (bd, blocks) := bandBodyK mstar (treeNameK controlled path) T off controlled tgt
            let nodeT : Template :=
              { name := treeNameK controlled path, wParams := ["xw", "zw"], aParams := ["phi"],
                rParams := rps, body := body, provenance := "Shor.AF.KickLower.pick (tree)" }
            let bodyT : Template :=
              { name := bodyName, wParams := bandParams T.k, aParams := ["phi"], rParams := rps, body := bd,
                provenance := "Shor.AF.KickLower.lowKOps (tree node)" }
            (treeNameK controlled path, nodeT :: bodyT :: blocks ++ kids.flatMap (·.2))
          else (leafNameK controlled, [])

/-- The symbolic `kick_ir` of a tree submission: the policy's document plus the tree's nodes and the entries
`kick_tree` / `kick_ctree`. -/
def treeDocK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar : ℕ) : Doc :=
  let u := treeTemplatesK P mstar false t "r"
  let c := treeTemplatesK P mstar true t "r"
  let entry (controlled : Bool) (tgt : String) : Template :=
    { name := if controlled then "kick_ctree" else "kick_tree", wParams := ["xw", "zw"], aParams := ["phi"]
      rParams := if controlled then ["ctrl", "tq", "x", "z"] else ["x", "z"]
      body := .call tgt [.var "xw", .var "zw"] [.var "phi"] (regsK controlled (.var "x") (.var "z"))
      provenance := "Shor.AF.KickLower.prodOps (tree)" }
  let base := docK P mstar
  { base with templates := [entry false u.1, entry true c.1] ++ u.2 ++ c.2 ++ base.templates, entry := "kick_tree" }

open Lean (Json) in
def kickIrSymbolicOf (d : Doc) (mstar : ℕ) : Json :=
  (IR.docJson d).mergeObj (Json.mkObj [("representation", Json.str "symbolic"),
    ("kick_schema", Json.str "forshor.kick-ir/v1"), ("mstar", (mstar : Json))])

open Lean (Json) in
/-- The symbolic `kick_ir` of the PP board (`t = .bands`) or of a tree. -/
def kickIrSymbolic (P : ShorLoweringPolicy) (t : ShorLoweringTree) (mstar : ℕ) : Json :=
  match t with
  | .bands => kickIrSymbolicOf (docK P mstar) mstar
  | t => kickIrSymbolicOf (treeDocK P t mstar) mstar

/-! ## Reading the document back (the cells' instantiator) -/

def opK (name : String) (regs : List ExtReg) (nats : List ℕ) (angle : Option Angle) (flags : List Bool) :
    Except String (List KOp) :=
  match name, regs, nats, angle, flags with
  | "CNOT", [c, t], [], none, [] => do
      let c ← (ExtReg.singleQubit? c).elim (.error "CNOT ctrl") pure
      let t ← (ExtReg.singleQubit? t).elim (.error "CNOT target") pure
      pure [.cnot c t]
  | "Toffoli", [a, b, t], [], none, [] => do
      let a ← (ExtReg.singleQubit? a).elim (.error "Toffoli") pure
      let b ← (ExtReg.singleQubit? b).elim (.error "Toffoli") pure
      let t ← (ExtReg.singleQubit? t).elim (.error "Toffoli") pure
      pure [.tof a b t]
  | "KICK", [q], [p, n], some θ, [] => do
      let q ← (ExtReg.singleQubit? q).elim (.error "KICK") pure
      pure [.kick q (θ * ((p : ℚ) - n))]
  | "KREG", [R], [p, n], some θ, [s] => pure [.kreg R.active.qubits s (θ * ((p : ℚ) - n))]
  | _, _, _, _, _ => .error s!"kick_ir: op {name} not in the kick vocabulary"

/-- `IR.evalNode` with the kick vocabulary, to a `KOp` stream. Test tooling (`partial`). -/
partial def evalNodeK (d : Doc) (fuel : ℕ) (env : Env) : Node → Except String (List KOp)
  | .op name regs nats angle flags => do
      opK name (← regs.mapM (evalReg env)) (← nats.mapM (evalW env)) (← angle.mapM (evalA env)) flags
  | .seq body => do return (← body.mapM (evalNodeK d fuel env)).flatten
  | .adj _ => .error "kick_ir: adj"
  | .cond g a b => do if (← evalProp env g) then evalNodeK d fuel env a else evalNodeK d fuel env b
  | .call template wArgs aArgs rArgs => do
      if fuel = 0 then .error "kick_ir: fuel" else
      match d.templates.find? (·.name == template) with
      | none => .error s!"kick_ir: unknown template {template}"
      | some t =>
          evalNodeK d (fuel - 1)
            (env.call t.wParams (← wArgs.mapM (evalW env)) t.aParams (← aArgs.mapM (evalA env)) t.rParams
              (← rArgs.mapM (evalReg env))) t.body
  | .loop v lo hi body => do
      let l ← evalW env lo
      let h ← evalW env hi
      return (← (List.range (h - l)).mapM fun i => evalNodeK d fuel (env.bindW v (l + i)) body).flatten

/-- `kick_using` / `kick_cusing` at the canonical registers (the J5 site, `ρ = 1`). -/
def instantiateUsingK (P : ShorLoweringPolicy) (mstar : ℕ) (controlled : Bool) (wx wz : ℕ) (phi : Angle) :
    Except String (List KOp) :=
  let env : Env :=
    { w := fun n => if n == "xw" then some wx else if n == "zw" then some wz else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n =>
        if n == "x" then some (ExtReg.ofReg (Reg.interval 0 wx))
        else if n == "z" then some (ExtReg.ofReg (Reg.interval wx wz))
        else if n == "ctrl" then some (ExtReg.ofReg (Reg.singleton (wx + wz)))
        else if n == "tq" then some (ExtReg.ofReg (Reg.singleton (wx + wz + 1))) else none
      opaqueW := opaqueFn
      coeff := AFIR.coeffDispatch P }
  let d := docK P mstar
  match d.templates.find? (·.name == usingNameK controlled) with
  | none => .error "kick_ir: no using template"
  | some t => evalNodeK d 4096 env t.body

/-- The dispatcher at the canonical registers (`x = [0, wx)`, `z = [wx, wx + wz)`, control `wx + wz`, transient
`wx + wz + 1`). -/
def instantiateK (P : ShorLoweringPolicy) (mstar : ℕ) (controlled : Bool) (wx wz : ℕ) (phi : Angle)
    (t : ShorLoweringTree := .bands) : Except String (List KOp) :=
  let env : Env :=
    { w := fun n => if n == "xw" then some wx else if n == "zw" then some wz else none
      a := fun n => if n == "phi" then some phi else none
      r := fun n =>
        if n == "x" then some (ExtReg.ofReg (Reg.interval 0 wx))
        else if n == "z" then some (ExtReg.ofReg (Reg.interval wx wz))
        else if n == "ctrl" then some (ExtReg.ofReg (Reg.singleton (wx + wz)))
        else if n == "tq" then some (ExtReg.ofReg (Reg.singleton (wx + wz + 1))) else none
      opaqueW := opaqueFn
      coeff := AFIR.coeffDispatch P }
  let d := match t with | .bands => docK P mstar | t => treeDocK P t mstar
  let entry := match t with
    | .bands => productNameK controlled
    | _ => if controlled then "kick_ctree" else "kick_tree"
  match d.templates.find? (·.name == entry) with
  | none => .error "kick_ir: no dispatcher"
  | some t => evalNodeK d 4096 env t.body

end KSym
end Shor
