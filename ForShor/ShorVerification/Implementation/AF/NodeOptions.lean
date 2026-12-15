import ForShor.ShorVerification.Implementation.AF.Body

/-!
# Ancilla-free phase products: node options — U-4 tap merging and the CNOT controlled-tap mode

Two options of the shaved node (BUILD_SCOPE A §1.7, §9.4; oracle `build_scope/oracle/pp_af.py`,
`Cfg(merge, cmode)`), as a configuration `AF.NodeCfg` of a second node program `AF.nodeOpsWith`.
`AF.nodeOps` (`AF/Node.lean`) is the program at the default configuration (`merge := false`,
`cmode := .ccp`); it is unchanged, and `AF.NodeCfgDefaultStmt` states that the two agree there.

* **CNOT mode** (`cmode := .cnot`, CLM-10). A controlled tap `θ·c·b·p` is realised by
  `θ/2·b·p + θ/2·c·p − θ/2·(c ⊕ b)·p`: per block (one overflow bit `b`, its partners `p`):
  `CPhase(b,p,θ/2)` for every partner, `CNOT(c → b)`, `CPhase(b,p,−θ/2)` for every partner,
  `CNOT(c → b)`; the `c·p` halves are summed per partner and emitted once per section as
  `CPhase(c, p, Σθ/2)` (the **flush**), while the partners still hold their tap-time values. No
  Toffoli. A section is one side's departure, or one compensation; with U-4 the node's x-side taps
  are one section, flushed at node exit. Leaves and children keep their own lowering (the naive
  controlled leaf is the `ccp` grid).
* **U-4 tap merging** (`merge := true`, A §9.4). Every x-side **static** tap of every point is
  bilinear in original bits, and node entry is a moment at which every wire is original; so they
  merge into one block per distinct static x bit, emitted once at node entry, with partner
  coefficients summed over the points (U-4a). The x-side carry taps stay in place (they are
  transient) and, in CNOT mode, share the node-level flush (U-4b). z-side taps are unchanged. No
  merged coefficient is dropped for its value (`AngleFree`).

The correctness of the options is a claim, stated here as `AF.BodyWithStmt` / `AF.CBodyWithStmt`
(same bit-level action as the default body on every input) for the sketch-first lane.
-/

namespace Shor
namespace AF

open Operations

/-- How a controlled tap is realised. -/
inductive CMode where
  /-- One `CCPhase` per tap (two data-target Toffolis). -/
  | ccp
  /-- CNOT-conjugated `CPhase`s and a per-section flush; no Toffoli. -/
  | cnot
  deriving DecidableEq, Repr

/-- Options of the shaved node. The default is the program of `AF.nodeOps`. -/
structure NodeCfg where
  /-- U-4: merge the x-side static taps of all points into one block per static bit. -/
  merge : Bool := false
  /-- How controlled taps are realised. -/
  cmode : CMode := .ccp
  deriving DecidableEq, Repr

/-! ## Tap blocks under a mode -/

/-- A block of taps `Σ_p θ_p · [c] · b · p` without its flush (`oracle/pp_af.Taps.block`). -/
def tapBlockWith (cfg : NodeCfg) (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) : List Op :=
  match ctrl, cfg.cmode with
  | none, _ => lst.map fun pθ => .tap pθ.2 b pθ.1
  | some c, .ccp => lst.map fun pθ => .ctap pθ.2 c b pθ.1
  | some c, .cnot =>
      if lst.isEmpty then []
      else
        lst.map (fun pθ => .tap (pθ.2 / 2) b pθ.1) ++ [.cnot c b] ++
          lst.map (fun pθ => .tap (-pθ.2 / 2) b pθ.1) ++ [.cnot c b]

/-- Add `v` to the entry of `p` in an insertion-ordered map of angles, appending it if new. -/
def accumQ (m : List (ℕ × Angle)) (p : ℕ) (v : Angle) : List (ℕ × Angle) :=
  if m.any (fun e => e.1 = p) then m.map fun e => if e.1 = p then (e.1, e.2 + v) else e
  else m ++ [(p, v)]

/-- The flush of a section's blocks (`oracle/pp_af.Taps.flush`): in CNOT mode with a control,
one `CPhase(c, p, Σ θ/2)` per partner, in first-use order; otherwise nothing. -/
def flushOps (cfg : NodeCfg) (ctrl : Option ℕ) (blocks : List (List (ℕ × Angle))) : List Op :=
  match ctrl, cfg.cmode with
  | some c, .cnot =>
      let m := blocks.foldl (fun m lst => lst.foldl (fun m pθ => accumQ m pθ.1 (pθ.2 / 2)) m) []
      m.map fun pθ => .tap pθ.2 c pθ.1
  | _, _ => []

/-! ## Sections -/

/-- The overflow-bit calls of a departure, in emission order: static bits, then each carry. -/
def onBitCalls (sp : SidePlan) : List (ℕ × ℤ) :=
  sp.static ++ sp.adders.map fun ad => (qAt ad.A (ad.A.length - 1), ad.kappa)

/-- The tap list of overflow bit weight `γ` against the linear form `P` at angle `a`. -/
def tapList (a : Angle) (P : List (ℕ × ℤ)) (γ : ℤ) : List (ℕ × Angle) :=
  P.map fun pw => (pw.1, a * (γ : ℚ) * (pw.2 : ℚ))

/-- One side's departure as a section: the departure with its taps, then the section's flush. -/
def departSection (cfg : NodeCfg) (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (sp : SidePlan) :
    List Op :=
  departWith id sp (fun b γ => tapBlockWith cfg ctrl b (tapList a P γ)) ++
    flushOps cfg ctrl ((onBitCalls sp).map fun e => tapList a P e.2)

/-- The blocks of the compensation taps (`compOps`'s blocks, `oracle/pp_af.comp_taps`). -/
def compBlocks (a : Angle) (X Z : Reg) (sx sz : Bool) : List (ℕ × List (ℕ × Angle)) :=
  let mx := X.width
  let mz := Z.width
  if !sx && !sz then
    [(lastQ X, (List.range (mz - 1)).map fun j => (qAt Z.qubits j, a * (2 : ℚ) ^ mx * (2 : ℚ) ^ j)),
      (lastQ Z, (List.range (mx - 1)).map fun i => (qAt X.qubits i, a * (2 : ℚ) ^ mz * (2 : ℚ) ^ i))]
  else if !sx then
    [(lastQ X, (List.range mz).map fun j =>
      (qAt Z.qubits j, a * (2 : ℚ) ^ mx * ((wts mz true).getD j 0 : ℚ)))]
  else if !sz then
    [(lastQ Z, (List.range mx).map fun i =>
      (qAt X.qubits i, a * (2 : ℚ) ^ mz * ((wts mx true).getD i 0 : ℚ)))]
  else []

/-- The compensation as a section. -/
def compOpsWith (cfg : NodeCfg) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Op :=
  let bl := compBlocks a X Z sx sz
  bl.flatMap (fun e => tapBlockWith cfg ctrl e.1 e.2) ++ flushOps cfg ctrl (bl.map Prod.snd)

/-- A child call in the S convention under the options. -/
def callChildWith (cfg : NodeCfg) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    List Op :=
  if X.width = 0 ∨ Z.width = 0 then []
  else
    compOpsWith cfg ctrl a X Z sx sz ++
      [match ctrl with
        | none => .child l a X Z
        | some c => .cchild l c a X Z]

/-! ## The evaluated product and the node under the options -/

/-- `evalPPz` under the options. -/
def evalPPzWith (cfg : NodeCfg) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) : List Op :=
  match xs, zs with
  | .reg X sx, .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := a * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          departSection cfg ctrl a (lin (.reg X sx)) sp ++ callChildWith cfg l ctrl a X sp.R sx false ++
            retOps sp
  | .reg X sx, .reg Z sz => callChildWith cfg l ctrl a X Z sx sz
  | .row _ _ _, _ => []

/-- `evalPP` under the options. With `useCtx` (U-4) the x-side static taps are left to the node and
the x-side carry taps are not flushed here (the node flushes them). -/
def evalPPWith (cfg : NodeCfg) (useCtx : Bool) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) :
    List Op :=
  let nx := norm xs a
  let nz := norm zs nx.2
  match nx.1 with
  | .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := nz.2 * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          let P := lin nz.1
          let xOps :=
            if useCtx then departWith id { sp with static := [] } (fun b γ =>
              tapBlockWith cfg ctrl b (tapList a P γ))
            else departSection cfg ctrl a P sp
          xOps ++ evalPPzWith cfg l ctrl a (.reg sp.R false) nz.1 ++ retOps sp
  | .reg X sx => evalPPzWith cfg l ctrl nz.2 (.reg X sx) nz.1

/-- A row is departed on the x side (it does not normalise to a single limb). -/
def departsX (r : List ℤ) : Bool :=
  match support r with
  | [j] => (r.getD j 0).natAbs ≠ 1
  | _ => true

/-- Add a block of partner angles to the block of bit `b` in an insertion-ordered map of blocks. -/
def accumBlock (bl : List (ℕ × List (ℕ × Angle))) (b : ℕ) (lst : List (ℕ × Angle)) :
    List (ℕ × List (ℕ × Angle)) :=
  if bl.any (fun e => e.1 = b) then
    bl.map fun e => if e.1 = b then (e.1, lst.foldl (fun m pθ => accumQ m pθ.1 pθ.2) e.2) else e
  else bl ++ [(b, lst.foldl (fun m pθ => accumQ m pθ.1 pθ.2) [])]

/-- U-4a: the x-side static taps of every point, merged into one block per static x bit, with
partner angles summed over the points (`oracle/pp_af.pp`, `cfg.merge`). -/
def mergedStatic (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (phi : Angle) (xl zl : List Reg)
    (fl : List Bool) : List (ℕ × List (ℕ × Angle)) :=
  (List.range pts.length).foldl (fun bl l =>
    let r := row k (pts.getD l (.int 0))
    if !departsX r then bl
    else
      match planRow r fl with
      | none => bl
      | some rp =>
          let sp := sidePlan xl fl rp
          let P := lin (.row r zl fl)
          let a := phi * c l * (rp.sigma : ℚ)
          sp.static.foldl (fun bl e => accumBlock bl e.1 (tapList a P e.2)) bl) []

/-- U-4b: the x-side carry blocks of every point, in emission order (they share the node flush). -/
def xCarryBlocks (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (phi : Angle) (xl zl : List Reg)
    (fl : List Bool) : List (List (ℕ × Angle)) :=
  (List.range pts.length).flatMap fun l =>
    let r := row k (pts.getD l (.int 0))
    if !departsX r then []
    else
      match planRow r fl with
      | none => []
      | some rp =>
          let sp := sidePlan xl fl rp
          let P := lin (.row r zl fl)
          let a := phi * c l * (rp.sigma : ℚ)
          sp.adders.map fun ad => tapList a P ad.kappa

/-- The shaved node under the options. Without U-4 it is the point programs in order; with U-4 the
merged static blocks at entry, the point programs without their x-side statics, and the node flush
at exit. -/
def nodeOpsWith (cfg : NodeCfg) (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (W : ℕ) : List Op :=
  let xl := limbs x k W
  let zl := limbs z k W
  let fl := limbFlags k true
  let pointsOps := (List.range pts.length).flatMap fun l =>
    let r := row k (pts.getD l (.int 0))
    evalPPWith cfg cfg.merge l ctrl (phi * c l) (.row r xl fl) (.row r zl fl)
  if cfg.merge then
    let st := mergedStatic k pts c phi xl zl fl
    st.flatMap (fun e => tapBlockWith cfg ctrl e.1 e.2) ++ pointsOps ++
      flushOps cfg ctrl (st.map Prod.snd ++ xCarryBlocks k pts c phi xl zl fl)
  else pointsOps

/-- The shaved body's ops under the options. -/
def bodyOpsWith (cfg : NodeCfg) (T : ToomCookTable) (phi : Angle) (x z : ExtReg) : List Op :=
  nodeOpsWith cfg T.k T.pts (weight T x z) none phi x.active z.active (phaseLimbWidth x z T.k)

/-- The controlled shaved body's ops under the options. -/
def cBodyOpsWith (cfg : NodeCfg) (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    List Op :=
  nodeOpsWith cfg T.k T.pts (weight T x z) (some ctrl) phi x.active z.active (phaseLimbWidth x z T.k)

/-- The shaved body under the options. -/
def bodyWith (cfg : NodeCfg) (T : ToomCookTable) (phi : Angle) (x z : ExtReg) : Gate :=
  opsGate (bodyOpsWith cfg T phi x z)

/-- The controlled shaved body under the options. -/
def cBodyWith (cfg : NodeCfg) (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : Gate :=
  opsGate (cBodyOpsWith cfg T ctrl phi x z)

/-! ## Statements -/

/-- **Statement.** At the default configuration the option program is `AF.nodeOps`. -/
def NodeCfgDefaultStmt : Prop :=
  ∀ (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (W : ℕ),
    nodeOpsWith {} k pts c ctrl phi x z W = nodeOps k pts c ctrl phi x z W

/-- **Statement (U-4 / CNOT mode soundness).** On disjoint operands where the node shaves, the body
under any configuration has the same bit-level action as the default body, on every input. -/
def BodyWithStmt (cfg : NodeCfg) : Prop :=
  ∀ (T : ToomCookTable) (phi : Angle) (x z : ExtReg),
    T.Admissible → ExtReg.OwnedDisjoint x z → Shaveable T x.width z.width →
    ∀ s : ℕ → Bool, run (bodyWith cfg T phi x z) s = run (body T phi x z) s

/-- **Statement.** The controlled twin (control outside both operands). -/
def CBodyWithStmt (cfg : NodeCfg) : Prop :=
  ∀ (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg),
    T.Admissible → ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z →
    Shaveable T x.width z.width →
    ∀ s : ℕ → Bool, run (cBodyWith cfg T ctrl phi x z) s = run (cBody T ctrl phi x z) s

end AF
end Shor
