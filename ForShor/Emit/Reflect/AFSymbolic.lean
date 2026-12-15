import ForShor.Emit.Reflect.AFTargets

/-!
# Symbolic `shave_ir`: one parametric body per band

`Reflect/AFTargets.lean` extracts the ancilla-free lowering per visited width pair, and its 2048
document is about 80–100 MB (round 7, F3). This file states the same lowering **once per band and
flavour**, parametric in the operand widths `xw, zw`, the way the grow route's templates are. Every loop
of the node program is a `Node.loop` over a width expression, every width-dependent branch a `Node.cond`,
and the recursion a call into the dispatcher. The document is a few kilobytes at every `n`.

**What is mirrored, function by function** (`AF/Node.lean`, `AF/Adder.lean`, `AF/Plan.lean`):

| Real definition | Symbolic emitter |
|---|---|
| `limbs`, `phaseLimbWidth` | `limbsSym`: slices `[jW, jW + W)`, the top limb `[jW, xw)` |
| `planRow`, `norm` | static, per point (the table is data) |
| `sidePlan`'s static map (`sideStep`, `accum`) | `staticSym`. The carry-in first, then per source limb its entries in insertion order. Within a limb, terms come in ascending `h`, so adder widths `a_t = min(md − h_t, w_j)` are non-increasing, and the entries are blocks `[a_m, a_{m−1})` with coefficient `Σ_{t ≥ m} s_t 2^{h_t} · ω_i`. A signed source limb whose first `p` terms are full-width gets its sign bit first, coefficient `−2^{w−1}(Σ_{t>p} + 2Σ_{t≤p}) s_t 2^{h_t}`. `p` and the carry-in's `ε − D` are `Node.cond` chains on widths |
| `departWith`, `retOps`, `majHalf`, `umaHalf`, `addNoCarry` | `departSym`, `retSym`, `majSym`, `umaSym`, `addNoCarrySym` (with the reversals) |
| `tapsAgainst`, `tapBlock`, `lin` | `tapsSym`: one loop per partner limb; the sign of a two's-complement top bit is a `Node.cond` |
| `compOps`, `callChild` | `compSym`, `callChildSym` (empty operands: `Node.cond` on the widths) |
| `AF.opPlan` (`rec`, `crec`, narrowness) | a call to `shave_product` / `shave_cproduct`, or the naive leaf |
| `AF.signedPlanOf`'s choice | the dispatchers `shave_product` / `shave_cproduct`: the first band with `threshold ≤ max(xw, zw)`, then `1 ≤ min(xw/k, zw/k)` and the table's static "every row plans", else the leaf |

Angles are `coeff(phi, off + l, W)` (the policy-document convention of `AFTargets`) times width
expressions: powers through the opaque `pow`, which the engine's oracle and `policyOpaqueDispatch`
already provide. Signs come from `neg`.

**Checked** (`Tests/ShaveSym.lean`), by instantiation at many widths and four policies:
- gate by gate against `lowerGateRec (AF.signedPlan P …)` and the controlled twin;
- resources against `AF.Rec.census`.
-/

namespace Shor
namespace AFSym

open IR AF Operations

/-! ## Builders -/

/-- The emitter's state: a fresh-name counter and the tap-block templates emitted so far. -/
abbrev B := StateM (ℕ × Array Template)

def fresh (pfx : String) : B String := do
  let st ← get
  set (st.1 + 1, st.2)
  pure s!"{pfx}{st.1}"

def addTemplate (t : Template) : B Unit := modify fun st => (st.1, st.2.push t)

def wl (n : ℕ) : WExpr := .lit n
def pow2 (e : WExpr) : WExpr := .opaque "pow" [.lit 2, e]

/-- A symbolic slice of a template register: `len` qubits from `lo`. -/
structure SR where
  nm : String
  lo : WExpr
  len : WExpr

def SR.q (r : SR) (i : WExpr) : RegExpr := .qubit (.var r.nm) (.add r.lo i)
def SR.reg (r : SR) : RegExpr := .activeSlice (.var r.nm) r.lo (.add r.lo r.len)
def SR.take (r : SR) (n : WExpr) : SR := { r with len := .min n r.len }
def SR.drop (r : SR) (n : WExpr) : SR := { r with lo := .add r.lo n, len := .sub r.len n }
/-- `lastQ`: the top qubit. -/
def SR.last (r : SR) : RegExpr := r.q (.sub r.len (wl 1))

/-- `limbs x k W` on a template register of width `w`. -/
def limbsSym (nm : String) (w : WExpr) (k : ℕ) (W : WExpr) : List SR :=
  (List.range k).map fun j =>
    let lo := WExpr.mul (wl j) W
    if j + 1 = k then ⟨nm, lo, .sub w lo⟩ else ⟨nm, lo, .min W (.sub w lo)⟩

/-- A band template's width parameters: the operand widths, the limb width `W` and every limb's
width (computed once, by the caller, so that no qubit reference repeats the width arithmetic). -/
def bandParams (k : ℕ) : List String :=
  ["xw", "zw", "W"] ++ (List.range k).map (fun j => s!"xL{j}") ++ (List.range k).map (fun j => s!"zL{j}")

/-- The arguments of `bandParams k` at operand widths `xw`, `zw` (`phaseLimbWidth`, `limbs`). -/
def bandArgs (k : ℕ) (xw zw : WExpr) : List WExpr :=
  let W := WExpr.min (.div xw (wl k)) (.div zw (wl k))
  let len (w : WExpr) (j : ℕ) : WExpr :=
    if j + 1 = k then .sub w (.mul (wl j) W) else .min W (.sub w (.mul (wl j) W))
  [xw, zw, W] ++ (List.range k).map (len xw) ++ (List.range k).map (len zw)

/-- The limbs of a template register, from the band parameters. -/
def limbsSymV (nm : String) (k : ℕ) : List SR :=
  (List.range k).map fun j => ⟨nm, .mul (wl j) (.var "W"), .var s!"{nm}L{j}"⟩

/-- A tap `θ · [c] · b · p` with `θ = ±(cE · Π mags)`. -/
def tapNode (ctrl : Option RegExpr) (b p : RegExpr) (cE : AExpr) (ng : Bool) (mags : List WExpr) : Node :=
  let a := mags.foldl (fun a m => AExpr.mul a m) cE
  let a := if ng then AExpr.neg a else a
  match ctrl with
  | none => .op "CPhase" [b, p] [] (some a) []
  | some c => .op "CCPhase" [c, b, p] [] (some a) []

/-- One partner limb of a linear form: slice, two's-complement or not, integer factor. -/
structure Partner where
  r : SR
  signed : Bool
  factor : ℤ

/-- `lin (.row r L f)` as partners. -/
def linRow (r : List ℤ) (L : List SR) (f : List Bool) : List Partner :=
  (List.range r.length).filterMap fun j =>
    if r.getD j 0 = 0 then none
    else some ⟨L.getD j ⟨"x", wl 0, wl 0⟩, f.getD j false, r.getD j 0⟩

/-- `tapsAgainst ctrl a P b γ`, with `a · γ = ±(cE · Π mags)`. -/
def tapsSym (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (mags : List WExpr) (P : List Partner)
    (b : RegExpr) : B Node := do
  let mut out : Array Node := #[]
  for pt in P do
    let i ← fresh "i"
    let iv := WExpr.var i
    let n0 := ng != decide (pt.factor < 0)
    let ms := mags ++ [wl pt.factor.natAbs, pow2 iv]
    let pos := tapNode ctrl b (pt.r.q iv) cE n0 ms
    let body := if pt.signed then
        Node.cond (.eq (.add iv (wl 1)) pt.r.len) (tapNode ctrl b (pt.r.q iv) cE (!n0) ms) pos
      else pos
    out := out.push (.loop i (wl 0) pt.r.len body)
  pure (.seq out.toList)

/-- `tapsAgainst` as a call: the partner loops are the body of the template `nm`, emitted once per
point and side (`tapBlockTemplate`), and each static bit or carry calls it with its angle
`θ = ±(cE · Π mags)` and its bit `b`. -/
def tapsCall (k : ℕ) (nm : String) (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (mags : List WExpr)
    (b : RegExpr) : B Node := do
  let a := mags.foldl (fun a m => AExpr.mul a m) cE
  let a := if ng then AExpr.neg a else a
  let regs := match ctrl with
    | none => [RegExpr.var "x", .var "z", b]
    | some c => [c, .var "x", .var "z", b]
  pure (.call nm ((bandParams k).map WExpr.var) [a] regs)

/-- The template of a tap block against the partners `P` (angle `t`, bit `b`). -/
def tapBlockTemplate (k : ℕ) (nm : String) (controlled : Bool) (P : List Partner) : B Unit := do
  let ctrl : Option RegExpr := if controlled then some (.var "ctrl") else none
  let body ← tapsSym ctrl (.var "t") false [] P (.var "b")
  let t : Template :=
    { name := nm, wParams := bandParams k, aParams := ["t"],
      rParams := if controlled then ["ctrl", "x", "z", "b"] else ["x", "z", "b"],
      body := body, provenance := "Shor.AF.tapsAgainst" }
  addTemplate t

/-! ## Adders -/

/-- The carry wire into position `i` (`carryWire`). -/
def carry (A : SR) (cin : RegExpr) (i : WExpr) (k : RegExpr → Node) : Node :=
  .cond (.eq i (wl 0)) (k cin) (k (A.q (.sub i (wl 1))))

/-- `majHalf A B cin` (`rev`: its reverse). Positions `0 … m-1`. -/
def majSym (A Bs : SR) (cin : RegExpr) (m : WExpr) (rev : Bool) : B Node := do
  let v ← fresh "m"
  -- forward: position i = v; reverse: position i = m - 1 - v, each block reversed
  let i : WExpr := if rev then .sub (.sub m (wl 1)) (.var v) else .var v
  let blk := carry A cin i fun c =>
    let ops := [Node.op "CNOT" [A.q i, Bs.q i] [] none [], .op "CNOT" [A.q i, c] [] none [],
      .op "Toffoli" [c, Bs.q i, A.q i] [] none []]
    .seq (if rev then ops.reverse else ops)
  pure (.loop v (wl 0) m blk)

/-- `umaHalf A B cin` (positions `m-1 … 0`; `rev`: its reverse). -/
def umaSym (A Bs : SR) (cin : RegExpr) (m : WExpr) (rev : Bool) : B Node := do
  let v ← fresh "u"
  let i : WExpr := if rev then .var v else .sub (.sub m (wl 1)) (.var v)
  let blk := carry A cin i fun c =>
    let ops := [Node.op "Toffoli" [c, Bs.q i, A.q i] [] none [], .op "CNOT" [A.q i, c] [] none [],
      .op "CNOT" [c, Bs.q i] [] none []]
    .seq (if rev then ops.reverse else ops)
  pure (.loop v (wl 0) m blk)

/-- `addNoCarry A B cin` with `m = |A| ≥ 1` (`rev`: its reverse). -/
def addNoCarrySym (A Bs : SR) (cin : RegExpr) (m : WExpr) (rev : Bool) : B Node := do
  let m1 := WExpr.sub m (wl 1)
  let top := carry A cin m1 fun c =>
    let ops := [Node.op "CNOT" [A.q m1, Bs.q m1] [] none [], .op "CNOT" [c, Bs.q m1] [] none []]
    .seq (if rev then ops.reverse else ops)
  let mj ← majSym A Bs cin m1 rev
  let um ← umaSym A Bs cin m1 rev
  pure (.seq (if rev then [um, top, mj] else [mj, top, um]))

/-- The adders as shared templates (`shave_maj`, `shave_uma`, `shave_addnc`, each with a `_rev`
reverse): registers `A`, `B` (the slices) and `c` (the carry-in), width `m`. A departure calls them. -/
def adderTemplates : List Template :=
  let A : SR := ⟨"A", wl 0, .var "m"⟩
  let Bs : SR := ⟨"B", wl 0, .var "m"⟩
  let mk (nm : String) (b : B Node) : Template :=
    { name := nm, wParams := ["m"], aParams := [], rParams := ["A", "B", "c"],
      body := (b.run (0, #[])).1, provenance := "Shor.AF.majHalf/umaHalf/addNoCarry" }
  [mk "shave_maj" (majSym A Bs (.var "c") (.var "m") false),
   mk "shave_maj_rev" (majSym A Bs (.var "c") (.var "m") true),
   mk "shave_uma" (umaSym A Bs (.var "c") (.var "m") false),
   mk "shave_uma_rev" (umaSym A Bs (.var "c") (.var "m") true),
   mk "shave_addnc" (addNoCarrySym A Bs (.var "c") (.var "m") false),
   mk "shave_addnc_rev" (addNoCarrySym A Bs (.var "c") (.var "m") true)]

/-- A call of an adder template on `A = S[0, m)`, `B = R[h, h + m)`. -/
def adderCall (nm : String) (A Bs : SR) (cin : RegExpr) (m : WExpr) : Node :=
  .call nm [m] [] [(A.take m).reg, (Bs.take m).reg, cin]

/-! ## One side's departure -/

/-- The symbolic side plan of a planned row. -/
structure SideSym where
  L : List SR
  f : List Bool
  rp : RowPlan
  D : SR
  md : WExpr
  R : SR
  cin : RegExpr

def sideSym (L : List SR) (f : List Bool) (rp : RowPlan) : SideSym :=
  let D := L.getD rp.d ⟨"x", wl 0, wl 0⟩
  let md := WExpr.sub D.len (wl 1)
  ⟨L, f, rp, D, md, D.take md, D.last⟩

def SideSym.src (s : SideSym) (j : ℕ) : SR := s.L.getD j ⟨"x", wl 0, wl 0⟩

/-- The adder width of a term. -/
def SideSym.aOf (s : SideSym) (t : Term) : WExpr := .min (.sub s.md (wl t.h)) (s.src t.j).len

/-- `onBit b γ` with `γ = ±Π mags`. -/
abbrev OnBit := RegExpr → Bool → List WExpr → B Node

/-- The carry-in's coefficient `ε − D` as a `Node.cond` tree, `D` the injected total of the terms whose
adder exists (`a_t ≥ 1 ⇔ h_t + 1 ≤ md`). -/
def cinSym (s : SideSym) (onBit : OnBit) : B Node := do
  let hs := ((s.rp.terms.map (·.h)).eraseDups).mergeSort (fun a b => decide (a ≤ b))
  let fd := s.f.getD s.rp.d false
  let E := pow2 s.md
  let leafFor (D : ℤ) : B Node := do
    if !fd then
      if D ≤ 0 then onBit s.cin false [.add E (wl D.natAbs)]
      else
        let a ← onBit s.cin false [.sub E (wl D.natAbs)]
        let b ← onBit s.cin true [.sub (wl D.natAbs) E]
        pure (.cond (.le (wl D.natAbs) E) a b)
    else
      if 0 ≤ D then onBit s.cin true [.add E (wl D.natAbs)]
      else
        let a ← onBit s.cin true [.sub E (wl D.natAbs)]
        let b ← onBit s.cin false [.sub (wl D.natAbs) E]
        pure (.cond (.le (wl D.natAbs) E) a b)
  -- chain over the sorted distinct shifts: the first `q` are below `md`
  let rec go : List ℕ → List ℕ → B Node
    | [], below => leafFor ((s.rp.terms.filter (fun t => below.contains t.h)).foldl (fun acc t => acc + t.s * 2 ^ t.h) 0)
    | h :: rest, below => do
        let yes ← go rest (below ++ [h])
        let no ← leafFor ((s.rp.terms.filter (fun t => below.contains t.h)).foldl (fun acc t => acc + t.s * 2 ^ t.h) 0)
        pure (.cond (.le (wl (h + 1)) s.md) yes no)
  go hs []

/-- The static entries of one source limb (`sideStep`'s ranges and the sign entry), in `accum` order. -/
def limbStaticSym (s : SideSym) (j : ℕ) (onBit : OnBit) : B Node := do
  let ts := s.rp.terms.filter (·.j = j)
  let Sj := s.src j
  let wj := Sj.len
  let fj := s.f.getD j false
  let m := ts.length
  let sumFrom (q : ℕ) : ℤ := (ts.drop q).foldl (fun acc t => acc + t.s * 2 ^ t.h) 0
  let sumTo (q : ℕ) : ℤ := (ts.take q).foldl (fun acc t => acc + t.s * 2 ^ t.h) 0
  let aAt (q : ℕ) : WExpr := s.aOf (ts.getD q ⟨0, 0, 0⟩)
  -- block `[lo, hi)` with coefficient `C · ω_i`
  let block (lo hi : WExpr) (C : ℤ) : B Node := do
    let v ← fresh "b"
    let i := WExpr.var v
    let neg0 := decide (C < 0)
    let pos ← onBit (Sj.q i) neg0 [wl C.natAbs, pow2 i]
    let body ← if fj then do
        let ng ← onBit (Sj.q i) (!neg0) [wl C.natAbs, pow2 i]
        pure (Node.cond (.eq (.add i (wl 1)) wj) ng pos)
      else pure pos
    pure (.loop v lo hi body)
  -- the emission for `p` leading full-width terms
  let emit (p : ℕ) : B Node := do
    let mut out : Array Node := #[]
    if fj && p ≥ 1 then
      let K := sumFrom p + 2 * sumTo p
      out := out.push (← onBit (Sj.q (.sub wj (wl 1))) (decide (0 < K)) [wl K.natAbs, pow2 (.sub wj (wl 1))])
    for q in List.range m do
      if q ≥ p then
        let hi := if q = p then (if fj && p ≥ 1 then WExpr.sub wj (wl 1) else wj) else aAt (q - 1)
        out := out.push (← block (aAt q) hi (sumFrom q))
    pure (.seq out.toList)
  -- `p ≥ q` iff `h_q + w_j ≤ md` (the prefix of full-width terms)
  let rec chain : ℕ → List Term → B Node
    | p, [] => emit p
    | p, t :: rest => do
        let yes ← chain (p + 1) rest
        let no ← emit p
        pure (.cond (.le (.add (wl t.h) wj) s.md) yes no)
  chain 0 ts

/-- `departWith id sp onBit`: the static entries, then the adders with their carry taps. -/
def departSym (s : SideSym) (onBit : OnBit) : B Node := do
  let mut out : Array Node := #[← cinSym s onBit]
  let js := (s.rp.terms.map (·.j)).eraseDups
  for j in js do
    out := out.push (← limbStaticSym s j onBit)
  for t in s.rp.terms do
    let a := s.aOf t
    let A := s.src t.j
    let Bs := s.R.drop (wl t.h)
    let tapB ← onBit (A.q (.sub a (wl 1))) (decide (t.s < 0)) [pow2 (.add (wl t.h) a)]
    let body := if 0 < t.s then
        Node.seq [adderCall "shave_maj" A Bs s.cin a, tapB, adderCall "shave_uma" A Bs s.cin a]
      else
        Node.seq [adderCall "shave_uma_rev" A Bs s.cin a, tapB, adderCall "shave_maj_rev" A Bs s.cin a]
    out := out.push (.cond (.le (wl 1) a) body (.seq []))
  pure (.seq out.toList)

/-- `retOps sp`. -/
def retSym (s : SideSym) : B Node := do
  let mut out : Array Node := #[]
  for t in s.rp.terms.reverse do
    let a := s.aOf t
    let g := adderCall (if 0 < t.s then "shave_addnc_rev" else "shave_addnc") (s.src t.j)
      (s.R.drop (wl t.h)) s.cin a
    out := out.push (.cond (.le (wl 1) a) g (.seq []))
  pure (.seq out.toList)

/-! ## Children -/

/-- `compOps ctrl a X Z sx sz`, `a = ±cE`. -/
def compSym (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (X Z : SR) (sx sz : Bool) : B Node := do
  let mx := X.len
  let mz := Z.len
  let blk (b : RegExpr) (P : SR) (n : WExpr) (signedP : Bool) (scale : WExpr) : B Node := do
    let v ← fresh "c"
    let i := WExpr.var v
    let ms := [pow2 scale, pow2 i]
    let pos := tapNode ctrl b (P.q i) cE ng ms
    let body := if signedP then
        Node.cond (.eq (.add i (wl 1)) P.len) (tapNode ctrl b (P.q i) cE (!ng) ms) pos
      else pos
    pure (.loop v (wl 0) n body)
  if !sx && !sz then
    pure (.seq [← blk X.last Z (.sub mz (wl 1)) false mx, ← blk Z.last X (.sub mx (wl 1)) false mz])
  else if !sx then blk X.last Z mz true mx
  else if !sz then blk Z.last X mx true mz
  else pure (.seq [])

/-- `callChild` and the child's plan (`AF.opPlan`): compensation, then the child (a dispatcher call when
narrower than the node, else the leaf); nothing for an empty operand. -/
def callChildSym (tgt : String) (ctrl : Option RegExpr) (cE : AExpr) (ng : Bool) (X Z : SR)
    (sx sz : Bool) (bound : Option WExpr) : B Node := do
  let comp ← compSym ctrl cE ng X Z sx sz
  let a := if ng then AExpr.neg cE else cE
  let nm := tgt
  let leaf := match ctrl with
    | none => "naive_leaf"
    | some _ => "naive_cleaf"
  let regs := match ctrl with
    | none => [X.reg, Z.reg]
    | some c => [c, X.reg, Z.reg]
  let child := match bound with
    | some bd => Node.cond (.lt (.max X.len Z.len) bd) (.call nm [X.len, Z.len] [a] regs)
        (.call leaf [X.len, Z.len] [a] regs)
    | none => .call nm [X.len, Z.len] [a] regs
  pure (.cond (.eq X.len (wl 0)) (.seq []) (.cond (.eq Z.len (wl 0)) (.seq []) (.seq [comp, child])))

/-! ## The band body -/

/-- One point of the node (`AF.evalPP` on the point's two rows). -/
def pointSym (k : ℕ) (pfx tgt : String) (ctrl : Option RegExpr) (cE : AExpr) (r : List ℤ) (xl zl : List SR)
    (fl : List Bool) (bound : WExpr) : B Node :=
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then
        callChildSym tgt ctrl cE false (xl.getD j ⟨"x", wl 0, wl 0⟩) (zl.getD j ⟨"z", wl 0, wl 0⟩)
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
        tapBlockTemplate k (pfx ++ "_tx") ctrl.isSome (linRow r zl fl)
        tapBlockTemplate k (pfx ++ "_tz") ctrl.isSome [⟨sx.R, false, 1⟩]
        let dx ← departSym sx fun b ng ms => tapsCall k (pfx ++ "_tx") ctrl cE (neg1 != ng) ms b
        let dz ← departSym sz fun b ng ms => tapsCall k (pfx ++ "_tz") ctrl cE ng ms b
        let ch ← callChildSym tgt ctrl cE false sx.R sz.R false false (some bound)
        pure (.seq [dx, dz, ch, ← retSym sz, ← retSym sx])

/-- The body of a band's table, parametric in `xw, zw` (point `l` at `coeff(phi, off + l, W)`), the
child of point `l` (when narrower than the node) a call to `tgt l`. -/
def bandBodyWith (pfx : String) (T : ToomCookTable) (off : ℕ) (controlled : Bool) (tgt : ℕ → String) :
    Node × List Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let W := WExpr.var "W"
  let xl := limbsSymV "x" T.k
  let zl := limbsSymV "z" T.k
  let fl := limbFlags T.k true
  let ctrl : Option RegExpr := if controlled then some (.var "ctrl") else none
  let prog : B Node := do
    let mut out : Array Node := #[]
    for l in List.range T.pts.length do
      let cE := AExpr.coeff (.var "phi") (off + l) W
      out := out.push (← pointSym T.k (pfx ++ "_p" ++ toString l) (tgt l) ctrl cE (row T.k (T.pts.getD l (.int 0)))
        xl zl fl (.max xw zw))
    pure (.seq out.toList)
  let r := prog.run (0, #[])
  (r.1, r.2.2.toList)

/-- The band body of a policy: every child through the policy's dispatcher. -/
def bandBody (pfx : String) (T : ToomCookTable) (off : ℕ) (controlled : Bool) : Node × List Template :=
  bandBodyWith pfx T off controlled fun _ => if controlled then "shave_cproduct" else "shave_product"

/-! ## The document -/

def bandName (controlled : Bool) (i : ℕ) : String :=
  (if controlled then "shave_cband_" else "shave_band_") ++ toString i

/-- The dispatcher: `AF.signedPlanOf`'s choice on widths. -/
def dispatcherSym (P : ShorLoweringPolicy) (controlled : Bool) : Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let regs : List RegExpr := if controlled then [.var "ctrl", .var "x", .var "z"] else [.var "x", .var "z"]
  let leaf : Node := .call (if controlled then "naive_cleaf" else "naive_leaf") [xw, zw] [.var "phi"] regs
  let body := (P.bands.zipIdx).foldr (fun bi rest =>
      let (b, i) := bi
      let T := b.table
      let rowsPlan := T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome
      let shave : Node := if rowsPlan then
          .cond (.le (wl 1) (.min (.div xw (wl T.k)) (.div zw (wl T.k))))
            (.call (bandName controlled i) (bandArgs T.k xw zw) [.var "phi"] regs) leaf
        else leaf
      .cond (.le (wl b.threshold) (.max xw zw)) shave rest) leaf
  { name := if controlled then "shave_cproduct" else "shave_product"
    wParams := ["xw", "zw"], aParams := ["phi"]
    rParams := if controlled then ["ctrl", "x", "z"] else ["x", "z"]
    body := body
    provenance := if controlled then "Shor.AF.cSignedPlanOf" else "Shor.AF.signedPlanOf" }

/-- The band templates of `P`, both flavours, each followed by its tap-block templates (a tree's nodes
reuse them by name). -/
def bandTemplates (P : ShorLoweringPolicy) : List Template :=
  (P.bands.zipIdx).flatMap fun bi =>
    let (b, i) := bi
    let off := ((P.bands.take i).map fun b => q b.table.k).sum
    [false, true].flatMap fun c =>
      let (bd, taps) := bandBody (bandName c i) b.table off c
      { name := bandName c i, wParams := bandParams b.table.k, aParams := ["phi"]
        rParams := if c then ["ctrl", "x", "z"] else ["x", "z"]
        body := bd
        provenance := if c then "Shor.AF.cBodyOps" else "Shor.AF.bodyOps" } :: taps

/-! ## The square+strip unsigned site (`shave_using`, `shave_cusing`)

`AF.stripUsingGate ρ φ x z` (`AF.fullBoardAF ρ`'s replacement of a `PhaseProdUsing` site) lowered
through the ancilla-free lowerer, `ρ = num/den`. The longer operand comes first. If `w_x ≤ ρ·w_z`,
there is one unsigned AF child call (compensation taps and the child through the dispatcher, as
`lowerGate` lowers it: no narrowness test). Otherwise there are `B = ⌈w_x/w_z⌉` blocks of `w_z`
bits (the last takes the rest), block `b` at angle `φ · 2^{b·w_z}`. Every flag stays unsigned. -/

def usingTemplate (num den : ℕ) (controlled : Bool) : Template :=
  let xw := WExpr.var "xw"
  let zw := WExpr.var "zw"
  let nm := if controlled then "shave_cusing" else "shave_using"
  let ctrl : Option RegExpr := if controlled then some (.var "ctrl") else none
  let regsOf (x z : RegExpr) : List RegExpr := match ctrl with
    | none => [x, z]
    | some c => [c, x, z]
  let X : SR := ⟨"x", wl 0, xw⟩
  let Z : SR := ⟨"z", wl 0, zw⟩
  let leaf := ((callChildSym (if controlled then "shave_cproduct" else "shave_product") ctrl
    (.var "phi") false X Z false false none).run (0, #[])).1
  let B := WExpr.div (.sub (.add xw zw) (wl 1)) zw
  let blk (lo hi : WExpr) : RegExpr := .activeSlice (.var "x") lo hi
  let ang (b : WExpr) : AExpr := .mul (.var "phi") (pow2 (.mul b zw))
  let blocks : Node := .seq [
    .loop "b" (wl 0) (.sub B (wl 1))
      (.call nm [zw, zw] [ang (.var "b")]
        (regsOf (blk (.mul (.var "b") zw) (.add (.mul (.var "b") zw) zw)) (.var "z"))),
    .call nm [.sub xw (.mul (.sub B (wl 1)) zw), zw] [ang (.sub B (wl 1))]
      (regsOf (blk (.mul (.sub B (wl 1)) zw) xw) (.var "z"))]
  { name := nm, wParams := ["xw", "zw"], aParams := ["phi"],
    rParams := if controlled then ["ctrl", "x", "z"] else ["x", "z"],
    body := .cond (.lt xw zw) (.call nm [zw, xw] [.var "phi"] (regsOf (.var "z") (.var "x")))
      (.cond (.eq zw (wl 0)) (.seq [])
        (.cond (.le (.mul xw (wl den)) (.mul (wl num) zw)) leaf blocks)),
    provenance := if controlled then "Shor.AF.cStripUsingGate" else "Shor.AF.stripUsingGate" }

/-! ## The QFT through the ancilla-free lowerer (`shave_qft`)

`PhaseProductLowerer.qftPlan L r xWork zWork` lowered by `lowerQFTPlan`: empty, `H`, or the right
half's QFT; the unsigned twiddle product (`phaseProdUsingPlan`: zero-extend both halves by one
pool qubit, `L.plan` on the grown registers, deallocate); the left half's QFT; `RadixReverse`. Under
an ancilla-free lowerer the pools are one qubit each (`qftWorkspaceNeedOf AF.zeroNeed`),
`shave_qft_ext` takes them from the register's reserve as `qftXWork`/`qftZWork` do. -/

def qftTemplate : Template :=
  let w := WExpr.var "w"
  let r := RegExpr.var "r"
  let half := WExpr.div w (wl 2)
  let left := RegExpr.activeSlice r (wl 0) half
  let right := RegExpr.activeSlice r half w
  let xE := RegExpr.ext left (.var "xw")
  let zE := RegExpr.ext right (.var "zw")
  { name := "shave_qft", wParams := ["w"], aParams := [], rParams := ["r", "xw", "zw"]
    body := .cond (.eq w (wl 0)) (.seq []) (.cond (.eq w (wl 1)) (.op "H" [.qubit r (wl 0)] [] none [])
      (.seq [.call "shave_qft" [.sub w half] [] [right, .var "xw", .var "zw"],
        .op "zeroExtend" [xE] [wl 1] none [],
        .op "zeroExtend" [zE] [wl 1] none [],
        .call "shave_product" [.add half (wl 1), .add (.sub w half) (wl 1)] [.qftPhi w]
          [.grow xE (wl 1), .grow zE (wl 1)],
        .op "zeroDealloc" [zE] [wl 1] none [],
        .op "zeroDealloc" [xE] [wl 1] none [],
        .call "shave_qft" [half] [] [left, .var "xw", .var "zw"],
        .op "RadixReverse" [r] [half] none []]))
    provenance := "Shor.PhaseProductLowerer.qftPlan" }

/-- The QFT of a register with reserve: the two one-qubit pools from the reserve. -/
def qftExtTemplate : Template :=
  let w := WExpr.var "w"
  let n1 := WExpr.min (wl 1) (.div w (wl 2))
  { name := "shave_qft_ext", wParams := ["w"], aParams := [], rParams := ["r"]
    body := .call "shave_qft" [w] []
      [.var "r", .reserveSlice (.var "r") (wl 0) n1, .reserveSlice (.var "r") n1 (.add n1 n1)]
    provenance := "Shor.PhaseProductLowerer.lowerQFT" }

/-- **The symbolic `shave_ir` document** of `P`: two dispatchers, two band bodies per band, the QFT,
two leaves. Its size does not depend on the operand width. -/
def doc (P : ShorLoweringPolicy) : Doc :=
  { templates := [dispatcherSym P false, dispatcherSym P true] ++ bandTemplates P ++ adderTemplates ++
      [qftTemplate, qftExtTemplate, usingTemplate 1 1 false, usingTemplate 1 1 true,
        Reflect.naiveLeafTemplate, Reflect.naiveCLeafTemplate]
    opaqueFns := [("pow", 2)]
    entry := "shave_product" }

/-- The `pow` oracle (and nothing else) the document needs. -/
def opaqueFn : String → List ℕ → Option ℕ
  | "pow", [b, e] => some (b ^ e)
  | _, _ => none

/-- The dispatcher instantiated at the canonical registers of `s`. -/
def instantiateAt (P : ShorLoweringPolicy) (d : Doc) (s : AFIR.Sig) (phi : Angle) (fuel : ℕ := 4096) :
    Except String LowGate :=
  IR.instantiate d (if s.ctrl then "shave_cproduct" else "shave_product")
    { AFIR.env P s phi with opaqueW := opaqueFn } fuel

/-! ## Trees (`AF.treeSignedPlanOf`)

One template per tree node and flavour (`shave_tree_<path>`, `shave_ctree_<path>`). A node whose band
fits (`arity = q k`, static; `1 ≤ min(xw/k, zw/k)`, a width guard) runs its band's body with the child
of point `l` routed to the template of child subtree `l`. A `bands` subtree is the policy's
dispatcher, and a `leaf` (or a node that does not fit) is the naive leaf. The entries `shave_tree` /
`shave_ctree` call the root. -/

def leafName (controlled : Bool) : String := if controlled then "naive_cleaf" else "naive_leaf"
def treeName (controlled : Bool) (path : String) : String :=
  (if controlled then "shave_ctree_" else "shave_tree_") ++ path

/-- The call target of subtree `t` at `path`, and the templates of its nodes. -/
partial def treeTemplates (P : ShorLoweringPolicy) (controlled : Bool) :
    ShorLoweringTree → String → String × List Template
  | .leaf, _ => (leafName controlled, [])
  | .bands, _ => (if controlled then "shave_cproduct" else "shave_product", [])
  | .node band arity children, path =>
      let kids := (List.finRange arity).map fun i =>
        treeTemplates P controlled (children i) (path ++ "_" ++ toString i.val)
      match P.tableAt band with
      | none => (leafName controlled, [])
      | some T =>
          if arity = q T.k then
            let xw := WExpr.var "xw"
            let zw := WExpr.var "zw"
            let regs : List RegExpr :=
              if controlled then [.var "ctrl", .var "x", .var "z"] else [.var "x", .var "z"]
            let leaf : Node := .call (leafName controlled) [xw, zw] [.var "phi"] regs
            let off := ((P.bands.take band).map fun b => q b.table.k).sum
            let rowsPlan := T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome
            let tgt (l : ℕ) : String := (kids.getD l (leafName controlled, [])).1
            let bodyName := treeName controlled path ++ "_body"
            let body : Node := if rowsPlan then
                .cond (.le (wl 1) (.min (.div xw (wl T.k)) (.div zw (wl T.k))))
                  (.call bodyName (bandArgs T.k xw zw) [.var "phi"] regs) leaf
              else leaf
            let rps : List String := if controlled then ["ctrl", "x", "z"] else ["x", "z"]
            let prov := if controlled then "Shor.AF.treeCSignedPlanOf" else "Shor.AF.treeSignedPlanOf"
            let nodeT : Template :=
              { name := treeName controlled path, wParams := ["xw", "zw"], aParams := ["phi"],
                rParams := rps, body := body, provenance := prov }
            let bodyT : Template :=
              { name := bodyName, wParams := bandParams T.k, aParams := ["phi"], rParams := rps,
                body := (bandBodyWith (bandName controlled band) T off controlled tgt).1,
                provenance := prov }
            (treeName controlled path, nodeT :: bodyT :: kids.flatMap (·.2))
          else (leafName controlled, [])

/-- The symbolic `shave_ir` of a tree submission: the policy's document plus the tree's node templates
and the entries `shave_tree` / `shave_ctree`. -/
def treeDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Doc :=
  let u := treeTemplates P false t "r"
  let c := treeTemplates P true t "r"
  let entry (controlled : Bool) (tgt : String) : Template :=
    { name := if controlled then "shave_ctree" else "shave_tree", wParams := ["xw", "zw"], aParams := ["phi"]
      rParams := if controlled then ["ctrl", "x", "z"] else ["x", "z"]
      body := .call tgt [.var "xw", .var "zw"] [.var "phi"]
        (if controlled then [.var "ctrl", .var "x", .var "z"] else [.var "x", .var "z"])
      provenance := if controlled then "Shor.AF.treeCSignedPlan" else "Shor.AF.treeSignedPlan" }
  let base := doc P
  { base with templates := [entry false u.1, entry true c.1] ++ u.2 ++ c.2 ++ base.templates
              entry := "shave_tree" }

open Lean (Json toJson) in
/-- The `.shave` document of a tree submission (`forshor.shave-tree/v1`). -/
def treeDocumentJson (P : ShorLoweringPolicy) (t : ShorLoweringTree) (certificate : String) : Json :=
  Json.mkObj [
    ("schema", Json.str "forshor.shave-tree/v1"),
    ("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str certificate),
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofTreeShaved"),
    ("coeff_convention", Json.str "coeff(phi, l, W): l indexes the bands' concatenated points (policy-document offsets), W the node's limb width; pow(b, e) = b^e"),
    ("shave_ir", IR.docJson (treeDoc P t))]

end AFSym
end Shor
