import ForShor.ShorVerification.Implementation.AF.KickForm
import ForShor.ShorVerification.Implementation.AF.Sites
import ForShor.ShorVerification.Implementation.AF.Tree
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Lowering

/-!
# The ancilla-free phase products in kick form: the lowering (K1; lane K, `build_scope/lanes/K/CONSTRUCTION.md`)

`KickForm` (P-AF11) gives the kick form of **one** AF node (`realise cfg ctrl (nodeOpsK …)`) and of the
CPhase-grid leaf (`leafK`), with children as exact products. This module lowers a whole product, a whole
macro site and a whole gate through it:

* `lowKOps P cfg fuel t ctrl φ x z`: the dispatcher of `AF.signedPlanOf` / `AF.treeSignedPlanOf` (the tree `t`;
  `.bands` is the policy), with a shaved node lowered as `realise cfg ctrl (nodeOpsK …)` and the leaf as
  `realise cfg ctrl (leafK φ x.active z.active true true)`. Every `child`/`cchild` op of point `l` recurses into the
  tree's child `l` (narrower operands only, as `AF.opPlan`; fuel `phaseInputSize + 1` is never exhausted on a
  shaveable plan, since every child is strictly narrower). The result is one expanded `KOp` stream (no child ops),
  so `KickForm.run` / `runRounded` read it directly; `opsLow r` turns it into gates.
* `r : Realisation`: how the kick ops become gates. `gadget p lay` uses the P-AF11 gadgets on the run's catalyst
  (`Kick.siteKickOps`, `Kick.regKickOps`), the guard of a register kick `G(m, s) = m − (s ? 2 : 1) − g`; `exact` uses
  one `Phase` per kicked qubit (the exact phase oracle; it is also AF-B3's circuit, every site one rotation).
* `siteK`: a `PhaseProdUsing` / `CPhaseProdUsing` macro site as its square+strip site in kick form
  (`AF.stripOps` with `callChildK`), children through `lowKOps`.
* `lowerGateK`, `lowerQFTK`, `lowerMK`: `PhaseProductLowerer.lowerGate` / `lowerQFTPlan` / `lowerM` with every macro
  site, every phase-product node and every QFT twiddle product sent to the kick form of its scope (`KScope`).

Nothing here is a proof. The certification (K5) is staged as P-AF15 … (`build_scope/packages/`).
-/

namespace Shor
namespace AF
namespace KickLower

open KickForm Operations

/-! ## Parameters, layout, realisation -/

/-- The run's gradient: `W` bits, guard offset `g`. -/
structure KParams where
  W : ℕ
  g : ℕ
  deriving Repr, BEq, Inhabited

/-- The guard of a register kick on an `m`-bit register (`price_b2.G_of`). -/
def KParams.G (p : KParams) (m : ℕ) (s : Bool) : ℕ := m - (if s then 2 else 1) - p.g

/-- The catalyst-class qubits: the catalyst (`W`, or the low `W − 3` when only site kicks), the clean carries
(`W − 2`, or `W − 3`), and the controlled-tap transient. -/
structure KLayout where
  cat : Reg
  car : Reg
  t : ℕ
  /-- The transient is a fresh qubit (not hosted on an idle register qubit). -/
  tFresh : Bool := false
  /-- The configuration index of the uncontrolled products: their streams never name the transient, so any index
  outside the operands does; one past the carries (never touched, so `0` on the support). -/
  tIdle : ℕ := t

/-- Fresh intervals from `base`: catalyst, carries, then the transient (when not hosted). -/
def KLayout.above (base catW carW : ℕ) (tHost : Option ℕ) : KLayout where
  cat := Reg.interval base catW
  car := Reg.interval (base + catW) carW
  t := tHost.getD (base + catW + carW)
  tFresh := tHost.isNone
  tIdle := base + catW + carW

/-- A register's qubits as the reserve of an empty extendable register: `zeroExtend` / `zeroDealloc` of it are the
identity (`evalL_zeroExtend_id`, `evalL_zeroDealloc_id`) and mark the qubits live, then released, for the peak walk
(`QubitCount.peak`). This is how the carries live only inside a kick and a fresh transient only inside a controlled
product (BUILD_SCOPE §1b's window rule). -/
def windowReg (r : Reg) : ExtReg := ExtReg.withReserve Reg.empty r (by simp [Disjoint, Reg.empty])

def inWindow (r : Reg) (g : LowGate) : LowGate :=
  if r.width = 0 then g
  else LowGate.zeroExtend (windowReg r) r.width ;; g ;; LowGate.zeroDealloc (windowReg r) r.width

/-- How kick ops become gates. `ledger p` and `silent` are not circuits to run: `ledger p` writes each kick's
worst-case rounding units as a `Phase` on the sentinel qubit (every other op is `id`), so `ledgerUnits` of a board
circuit built in that mode is the run's rounding ledger (the ε of the certificates, K5); `silent` writes nothing (the
ledger of AF-B3, whose sites are exact rotations in Lean). -/
inductive Realisation where
  | gadget (p : KParams) (lay : KLayout)
  | exact
  | ledger (p : KParams)
  | silent

/-- The sentinel qubit of the ledger mode (no circuit names it). -/
def sentinel : ℕ := 2 ^ 62

/-- A site kick of `θ` (units of `π`) on `q`. -/
def lowKick : Realisation → ℕ → ℚ → LowGate
  | .exact, q, θ => LowGate.Phase q θ
  | .ledger _, _, _ => LowGate.Phase sentinel (1 / 2)
  | .silent, _, _ => LowGate.id
  | .gadget p lay, q, θ =>
      inWindow lay.car <| Kick.lower p.W (Kick.siteKickOps q (Kick.kConst (θ / 2) p.W 0) p.W (qAt lay.cat.qubits)
        (fun i => qAt lay.car.qubits (i - 1)))

/-- A register kick of `coef · val_s(Q)` (units of `π`). -/
def lowKreg : Realisation → List ℕ → Bool → ℚ → LowGate
  | .exact, Q, s, coef => LowGate.sequence ((Q.zip (wts Q.length s)).map fun qw => LowGate.Phase qw.1 (coef * qw.2))
  | .ledger p, Q, s, _ => LowGate.Phase sentinel (unitsStar Q.length s (p.G Q.length s))
  | .silent, _, _, _ => LowGate.id
  | .gadget p lay, Q, s, coef =>
      let G := p.G Q.length s
      inWindow lay.car <| Kick.lower p.W (Kick.regKickOps Q s (Kick.rowsOfK (Kick.kConst (coef / 2) p.W G) p.W G)
        p.W G (qAt lay.cat.qubits) (fun i => qAt lay.car.qubits (i - 1)))

/-- A kick op that is not a child. -/
def lowPrim (r : Realisation) : KOp → LowGate
  | .cnot c t => match r with | .ledger _ | .silent => LowGate.id | _ => LowGate.CNOT c t
  | .tof a b t => match r with | .ledger _ | .silent => LowGate.id | _ => LowGate.Toffoli a b t
  | .kick q θ => lowKick r q θ
  | .kreg Q s coef => lowKreg r Q s coef
  | .child _ _ _ => LowGate.id
  | .cchild _ _ _ _ => LowGate.id

/-- A kick op stream with the `i`-th child op replaced by `lowChild i ctrl θ X Z` (its own expanded stream). -/
def expandAux (lowChild : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) : ℕ → List KOp → List KOp
  | _, [] => []
  | i, .child θ X Z :: os => lowChild i none θ X Z ++ expandAux lowChild (i + 1) os
  | i, .cchild c θ X Z :: os => lowChild i (some c) θ X Z ++ expandAux lowChild (i + 1) os
  | i, o :: os => o :: expandAux lowChild i os

/-- An expanded stream (no child ops) as gates. -/
def opsLow (r : Realisation) (ops : List KOp) : LowGate := LowGate.sequence (ops.map (lowPrim r))

/-! ## The node and the dispatcher -/

/-- The events of point `l` of a shaved node (`nodeOpsK`'s body: `nodeOpsK = flatMap pointEv`, by definition). -/
def pointEv (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (W l : ℕ) :
    List Ev :=
  let r := row k (pts.getD l (.int 0))
  evalPPK l ctrl (phi * c l) (.row r (limbs x k W) (limbFlags k true)) (.row r (limbs z k W) (limbFlags k true))

theorem nodeOpsK_eq_flatMap (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (W : ℕ) : nodeOpsK k pts c ctrl phi x z W = (List.range pts.length).flatMap (pointEv k pts c ctrl phi x z W) :=
  rfl

def isChildEv : Ev → Bool
  | .op (.child ..) => true
  | .op (.cchild ..) => true
  | _ => false

/-- The point of each child op of the node, in stream order. -/
def childPoints (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (W : ℕ) :
    List ℕ :=
  (List.range pts.length).flatMap fun l =>
    ((pointEv k pts c ctrl phi x z W l).filter isChildEv).map fun _ => l

/-- The shaved node (or leaf) a tree context picks at operands `x`, `z`: the table and the child contexts.
`.bands` is the policy's own dispatcher (`AF.signedPlanOf`), `.node` a tree node (`AF.treeSignedPlanOf`). -/
def pick (P : ShorLoweringPolicy) : ShorLoweringTree → ExtReg → ExtReg →
    Option (ToomCookTable × (ℕ → ShorLoweringTree))
  | .leaf, _, _ => none
  | .bands, x, z =>
      match P.choose (phaseInputSize x z) with
      | none => none
      | some T => if shaveable T x.width z.width then some (T, fun _ => .bands) else none
  | .node band arity children, x, z =>
      match P.tableAt band with
      | none => none
      | some T =>
          if arity = q T.k ∧ shaveable T x.width z.width = true then
            some (T, fun l => if hl : l < arity then children ⟨l, hl⟩ else .leaf)
          else none

/-- The kick-form leaf (the CPhase grid of the signed operands). -/
def leafOps (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) : List KOp :=
  realise cfg ctrl (leafK phi x.active z.active true true)

/-- **The kick-form op stream of a (controlled) signed phase product**, every child expanded in place: the node's
`realise cfg ctrl (nodeOpsK …)` with the child op of point `l` replaced by the stream of the tree's child `l`. -/
def lowKOps (P : ShorLoweringPolicy) (cfg : Cfg) :
    ℕ → ShorLoweringTree → Option ℕ → Angle → ExtReg → ExtReg → List KOp
  | 0, _, ctrl, phi, x, z => leafOps cfg ctrl phi x z
  | fuel + 1, t, ctrl, phi, x, z =>
      match pick P t x z with
      | none => leafOps cfg ctrl phi x z
      | some (T, ch) =>
          let W := phaseLimbWidth x z T.k
          let pts := childPoints T.k T.pts (weight T x z) ctrl phi x.active z.active W
          expandAux
            (fun i c θ X Z =>
              let X' := ExtReg.ofReg X
              let Z' := ExtReg.ofReg Z
              if phaseInputSize X' Z' < phaseInputSize x z then lowKOps P cfg fuel (ch (pts.getD i 0)) c θ X' Z'
              else leafOps cfg c θ X' Z')
            0 (realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active W))

/-- The expanded stream of the product on `x`, `z` under the tree `t` (`.bands`: the policy). -/
def prodOps (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : ExtReg) : List KOp :=
  lowKOps P cfg (phaseInputSize x z + 1) t ctrl phi x z

/-- **The kick-form lowering of a signed phase product.** -/
def lowerPhaseProductK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (r : Realisation) (cfg : Cfg)
    (phi : Angle) (x z : ExtReg) : LowGate :=
  opsLow r (prodOps P t cfg none phi x z)

/-- The controlled product. -/
def lowerCPhaseProductK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (r : Realisation) (cfg : Cfg)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : LowGate :=
  opsLow r (prodOps P t cfg (some ctrl) phi x z)

/-! ## Forms, configurations, the batching threshold -/

/-- Above every register width: no register kick (AF-B2u, AF-B3). -/
def bigMstar : ℕ := 2 ^ 30

def siteT (W : ℕ) : ℕ := 4 * (W - 3) + 1

def regT (p : KParams) (m : ℕ) (s : Bool) : ℕ := 4 * Kick.andsStar p.W (p.G m s)

/-- The smallest width whose register kick is cheaper than its `m` site kicks, both signednesses
(`price_b2.mstar_for`); `bigMstar` if none below 4096. -/
def mstarFor (p : KParams) : ℕ :=
  ((List.range 4095).map (· + 1) |>.find? fun m =>
    decide (regT p m false < m * siteT p.W) && decide (regT p m true < m * siteT p.W)).getD bigMstar

/-- The threshold of a form: `b2r 0` is the automatic one (`maxLeafBits` absent; `.grow` refuses `0` itself). -/
def _root_.Shor.AF.KickForm.Form.mstar (p : KParams) : Form → ℕ
  | .b2u | .b3 => bigMstar
  | .b2r 0 => mstarFor p
  | .b2r (k + 1) => k + 1

def _root_.Shor.AF.KickForm.Form.config (p : KParams) (t : ℕ) (f : Form) : Cfg := { mstar := f.mstar p, t := t }

/-- The realisation of a form: the gadgets, or for AF-B3 one rotation per site. -/
def _root_.Shor.AF.KickForm.Form.realisation (p : KParams) (lay : KLayout) : Form → Realisation
  | .b3 => .exact
  | _ => .gadget p lay

/-! ## Scopes -/

/-- Where a phase product sits in the run. -/
inductive KScope where
  | product
  | step1 | step2 | step4 | step5
  | qftData | qftWork | qftScratch | qftExponent | qftComparator
  | hybridSite
  deriving DecidableEq, Repr, BEq, Inhabited

def KScope.label : KScope → String
  | .product => "product" | .step1 => "step1" | .step2 => "step2" | .step4 => "step4" | .step5 => "step5"
  | .qftData => "qftData" | .qftWork => "qftWork" | .qftScratch => "qftScratch" | .qftExponent => "qftExponent"
  | .qftComparator => "qftComparator" | .hybridSite => "hybridSite"

def KScope.all : List KScope :=
  [.product, .step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent, .qftComparator,
    .hybridSite]

/-- The form of every scope (`none`: not kicked, the plain AF lowering). -/
abbrev KScopes := KScope → Option Form

/-- The form a step field sets: a catalytic step is AF-B2r at its `maxLeafBits` (absent: automatic); any other set
step (Ross–Selinger or a method) overrides the leaf with the plain AF lowering. -/
def stepForm (dflt : Option Form) : Option PhaseBackend → Option Form
  | none => dflt
  | some (.catalytic _ k) => some (.b2r (k.getD 0))
  | some _ => none

/-- The form a QFT family sets: a catalytic family is AF-B2r (automatic threshold), whatever its target; a
Ross–Selinger family keeps the default. -/
def familyForm (dflt : Option Form) : Option QftChoice → Option Form
  | some ⟨.catalytic, _⟩ => some (.b2r 0)
  | _ => dflt

/-- **The scopes of the declarations** (`CONSTRUCTION.md` §1.2). The default is the leaf's / primitive's form
(`KickForm.formOf`); steps and families override it. An `adaptiveB3` primitive kicks the full run like any other
primitive: AF-B3 is the default of every scope the design leaves unowned, on the full board as on the PP / tree
board (`KickLowerB3`). `_standalone` (the PP / tree board) no longer changes the scopes; it stays so that the
call sites keep their spelling (`KScopes.ofDecl_standalone_irrelevant`). -/
def KScopes.ofDecl (_standalone : Bool) (p : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : KScopes :=
  let dflt : Option Form :=
    match formOf (PhaseLeaf.effectivePrimitive p l) l with
    | some .b3 => some .b3
    | f => f
  fun s => match s with
    | .product => dflt
    | .step1 => stepForm dflt d.step1
    | .step2 => stepForm dflt d.step2
    | .step4 => stepForm dflt d.step4
    | .step5 => stepForm dflt d.step5
    | .qftData => familyForm dflt d.data
    | .qftWork => familyForm dflt d.work
    | .qftScratch => familyForm dflt d.scratch
    | .qftExponent => familyForm dflt d.exponent
    | .qftComparator => familyForm dflt d.comparator
    | .hybridSite => dflt

def KScopes.any (σ : KScopes) : Bool := KScope.all.any fun s => (σ s).isSome

def KScopes.anyB2r (σ : KScopes) : Bool := KScope.all.any fun s => match σ s with | some (.b2r _) => true | _ => false

/-- Which circuit a board function builds: the run itself, the exact-phase circuit, or the rounding ledger. -/
inductive KMode where
  | gadget | exact | ledger
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The run's kick machinery: parameters, layout, the scopes, and the mode. -/
structure KRun where
  p : KParams
  lay : KLayout
  σ : KScopes
  mode : KMode := .gadget

/-- The realisation of a form in a run. AF-B3's sites are exact rotations in every mode but the ledger, where
they carry no Lean rounding. -/
def KRun.real (k : KRun) : Form → Realisation
  | .b3 => match k.mode with | .ledger => .silent | _ => .exact
  | _ => match k.mode with
    | .gadget => .gadget k.p k.lay
    | .exact => .exact
    | .ledger => .ledger k.p

def KRun.withMode (k : KRun) (m : KMode) : KRun := { k with mode := m }

/-- The sum of the angles on the sentinel qubit: the rounding units of a ledger-mode circuit. -/
def ledgerUnits : LowGate → ℚ
  | .seq a b => ledgerUnits a + ledgerUnits b
  | .adj a => ledgerUnits a
  | .Phase q θ => if q = sentinel then θ else 0
  | _ => 0

/-! ## Macro sites (J5) -/

/-- `AF.stripOpsFuel` with `callChildK`: the square+strip site as an event stream. -/
def stripEvFuel (rho : ℚ) (ctrl : Option ℕ) : ℕ → Angle → Reg → Reg → Bool → Bool → List Ev
  | 0, a, X, Z, sx, sz => callChildK 0 ctrl a X Z sx sz
  | fuel + 1, a, X₀, Z₀, sx₀, sz₀ =>
      let sw := decide (X₀.width < Z₀.width)
      let X := if sw then Z₀ else X₀
      let Z := if sw then X₀ else Z₀
      let sx := if sw then sz₀ else sx₀
      let sz := if sw then sx₀ else sz₀
      if Z.width = 0 then []
      else if (X.width : ℚ) ≤ rho * (Z.width : ℚ) then callChildK 0 ctrl a X Z sx sz
      else
        let w := Z.width
        let B := (X.width + w - 1) / w
        (List.range B).flatMap fun b =>
          let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
          stripEvFuel rho ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz

def stripEv (rho : ℚ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Ev :=
  stripEvFuel rho ctrl (X.width + Z.width + 1) a X Z sx sz

/-- An unsigned macro site in kick form: its strip blocks realised, every child expanded through `lowKOps` under
`t`. -/
def siteOps (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) : List KOp :=
  expandAux (fun _ c θ X Z => prodOps P t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0
    (realise cfg ctrl (stripEv rho ctrl phi x z false false))

def siteK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (r : Realisation) (cfg : Cfg) (rho : ℚ)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) : LowGate :=
  opsLow r (siteOps P t cfg rho ctrl phi x z)

/-- The unsigned product on unextended registers (`Gate.PhaseProdUsingAF`: compensation, then the signed child) in
kick form: the hybrid's middle and roots. -/
def usingOps (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) : List KOp :=
  expandAux (fun _ c θ X Z => prodOps P t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0
    (realise cfg ctrl (callChildK 0 ctrl phi x z false false))

/-- A `PhaseProdUsing` / `CPhaseProdUsing` macro occurrence (`AF.macroSite?`'s pattern): control, angle, operands. -/
def macroArgs? : Gate → Option (Option ℕ × Angle × Reg × Reg)
  | .seq (.zeroExtend xe n₁) (.seq (.zeroExtend ze n₂)
      (.seq core (.seq (.zeroDealloc ze' n₃) (.zeroDealloc xe' n₄)))) =>
      if n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 ∧ n₄ = 1 ∧ ze' = ze ∧ xe' = xe then
        match core with
        | .SignedPhaseProd φ xg zg =>
            if xg = xe.grow 1 ∧ zg = ze.grow 1 then some (none, φ, xe.active, ze.active) else none
        | .CSignedPhaseProd c φ xg zg =>
            if xg = xe.grow 1 ∧ zg = ze.grow 1 then some (some c, φ, xe.active, ze.active) else none
        | _ => none
      else none
  | _ => none

/-! ## Plans and gates with the phase products sent elsewhere -/

/-- `lowerGateRec` with every phase-product node (`signedBase/Step/Via/By` and their controlled twins) sent to
`hS φ x z` / `hC c φ x z`. The QFT's middle product is such a node (`phaseProdUsingPlan`). -/
def lowerGateRecK {P : ShorLoweringPolicy} (hS : Angle → ExtReg → ExtReg → LowGate)
    (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) {n : ℕ} {U : Gate} :
    PhaseLoweringPlan P n U → LowGate
  | .seq left right => LowGate.seq (lowerGateRecK hS hC left) (lowerGateRecK hS hC right)
  | .signedBase phi x z => hS phi x z
  | .signedStep phi x z _ _ _ => hS phi x z
  | .signedVia phi x z _ _ _ => hS phi x z
  | .signedBy phi x z _ _ => hS phi x z
  | .cSignedBase c phi x z => hC c phi x z
  | .cSignedStep c phi x z _ _ _ => hC c phi x z
  | .cSignedVia c phi x z _ _ _ => hC c phi x z
  | .cSignedBy c phi x z _ _ => hC c phi x z
  | p => lowerGateRec p

/-- `lowerQFTPlan` with the middle products through `lowerGateRecK`. -/
def lowerQFTPlanK {P : ShorLoweringPolicy} (hS : Angle → ExtReg → ExtReg → LowGate)
    (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) {r : Reg} : QFTLoweringPlan P r → LowGate
  | .empty _ _ => LowGate.id
  | .singleton r hsize => LowGate.H (r.lowQubit (by omega))
  | .split r _ _ _ phasePlan rightPlan leftPlan =>
      lowerQFTPlanK hS hC rightPlan ;;
      lowerGateRecK hS hC phasePlan ;;
      lowerQFTPlanK hS hC leftPlan ;;
      LowGate.RadixReverse r (regSize r / 2)

/-- The kick form of the products of one scope, or the plain lowering of `L` when the scope is not kicked. -/
def prodS (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope) :
    Angle → ExtReg → ExtReg → LowGate :=
  match k.σ s with
  | none => fun phi x z => L.lowerSignedPhaseProd phi x z
  | some f => fun phi x z =>
      lowerPhaseProductK P t (k.real f) (f.config k.p k.lay.tIdle) phi x z

/-- The window of a fresh transient around a controlled kicked product (none when hosted, or not a circuit). -/
def KRun.tWindow (k : KRun) (g : LowGate) : LowGate :=
  if k.lay.tFresh && k.mode == .gadget then inWindow (Reg.interval k.lay.t 1) g else g

def prodC (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope) :
    ℕ → Angle → ExtReg → ExtReg → LowGate :=
  match k.σ s with
  | none => fun c phi x z => L.lowerCSignedPhaseProd c phi x z
  | some f => fun c phi x z =>
      k.tWindow (lowerCPhaseProductK P t (k.real f) (f.config k.p k.lay.t) c phi x z)

/-- A QFT in the scope `s`: the reserve QFT plan of `L` with its twiddle products in kick form. -/
def lowerQFTK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (s : KScope)
    (r : ExtReg) (h : L.QFTReserveOK r) : LowGate :=
  match k.σ s with
  | none => L.lowerQFT r h
  | some _ => lowerQFTPlanK (prodS P t L k s) (prodC P t L k s) (L.reserveQftPlan r h)

/-- A macro site in the scope `s`: kick form, or `L`'s square+strip site (`fullBoardAF ρ`, lowered by `L`). -/
def siteS (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (rho : ℚ)
    (s : KScope) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) : LowGate :=
  match k.σ s with
  | none => lowerOps L (stripOps rho ctrl phi x z false false)
  | some f =>
      let g := siteK P t (k.real f) (f.config k.p (if ctrl.isSome then k.lay.t else k.lay.tIdle)) rho ctrl phi x z
      if ctrl.isSome then k.tWindow g else g

/-- How a gate's sites are scoped: a macro site by its control and operands, a QFT by its register, a bare product
by its operands. `none`: not a site of any scope (plain `L`). -/
structure Classifier where
  site : Option ℕ → Reg → Reg → Option KScope
  qft : ExtReg → Option KScope
  prod : Option ℕ → ExtReg → ExtReg → Option KScope

/-- **`lowerGate` in kick form.** Every `PhaseProdUsing` / `CPhaseProdUsing` macro occurrence becomes its
square+strip site at `ρ` (as `fullBoardAF ρ`), kicked by the form of its scope; every QFT and every bare product
likewise; everything else is `L.lowerGate`. -/
def lowerGateK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (rho : ℚ)
    (cls : Classifier) : (G : Gate) → L.GateWorkspaceOK G → LowGate
  | Gate.seq U V, h =>
      match macroArgs? (Gate.seq U V) with
      | some (ctrl, phi, x, z) =>
          match cls.site ctrl x z with
          | some s => siteS P t L k rho s ctrl phi x z
          | none => lowerOps L (stripOps rho ctrl phi x z false false)
      | none => LowGate.seq (lowerGateK P t L k rho cls U h.1) (lowerGateK P t L k rho cls V h.2)
  | Gate.adj U, h => LowGate.adj (lowerGateK P t L k rho cls U h)
  | Gate.QFT r, h =>
      match cls.qft r with
      | some s => lowerQFTK P t L k s r h
      | none => L.lowerQFT r h
  | Gate.SignedPhaseProd phi x z, h =>
      match cls.prod none x z with
      | some s => prodS P t L k s phi x z
      | none => L.lowerGate (Gate.SignedPhaseProd phi x z) h
  | Gate.CSignedPhaseProd c phi x z, h =>
      match cls.prod (some c) x z with
      | some s => prodC P t L k s c phi x z
      | none => L.lowerGate (Gate.CSignedPhaseProd c phi x z) h
  | G, h => L.lowerGate G h

/-- `lowerM` over `lowerGateK`. -/
def lowerMK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer) (k : KRun) (rho : ℚ)
    (cls : Classifier) : (g : MGate) → PhaseProductLowerer.MWorkspaceOK L g → MLowGate
  | .unitary g, h => .unitary (lowerGateK P t L k rho cls g h)
  | .seq a b, h => .seq (lowerMK P t L k rho cls a h.1) (lowerMK P t L k rho cls b h.2)
  | .measureReset q, _ => .measureReset q
  | .ffPhase q j, _ => .ffPhase q j

/-! ## A basis-state simulator (for the cells) -/

/-- Run a `LowGate` of `CNOT`, `Toffoli`, `X`, `Phase`, `seq`, `id` (and the identities `zeroExtend`, `zeroDealloc`:
`evalL_zeroExtend_id`) on a bit mask, accumulating the phase (units of
`π`, mod 2). Other gates are reported (`ok := false`). -/
def simL : LowGate → (ℕ × ℚ × Bool) → (ℕ × ℚ × Bool)
  | .id, st => st
  | .seq a b, st => simL b (simL a st)
  | .X q, (s, ph, ok) => (s ^^^ (1 <<< q), ph, ok)
  | .CNOT c t, (s, ph, ok) => (if c ≠ t ∧ s.testBit c then s ^^^ (1 <<< t) else s, ph, ok && c != t)
  | .Toffoli a b t, (s, ph, ok) =>
      (if a ≠ t ∧ b ≠ t ∧ s.testBit a ∧ s.testBit b then s ^^^ (1 <<< t) else s, ph, ok && a != t && b != t)
  | .Phase q θ, (s, ph, ok) =>
      let ph' := if s.testBit q then ph + θ else ph
      (s, ph' - 2 * ((⌊ph' / 2⌋ : ℤ) : ℚ), ok)
  | .zeroExtend _ _, st => st
  | .zeroDealloc _ _, st => st
  | _, (s, ph, _) => (s, ph, false)

/-- The flat gate list of a `LowGate` (`seq` and `id` removed). -/
def flat : LowGate → List LowGate
  | .id => []
  | .seq a b => flat a ++ flat b
  | g => [g]

end KickLower
end AF
end Shor
