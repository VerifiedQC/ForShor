import ForShor.Extensions.HRSHybrid.Census
import ForShor.Emit.Reflect.PolicyReadout
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Layout

/-!
# Agreement of the hybrid templates with the hybrid's constructions, at sampled widths

The same evaluation tier as ForShor's own (`Reflect/PolicyVerify.lean`, `Balanced/Verify.lean`,
`Reflect/PolicyReadout.lean`): `instantiate` the document at concrete registers and compare it with the
real term by `lowGateAgrees` (leaf-token streams, up to `;;` associativity and `id`). The real terms are
the hybrid's own definitions (the modules under `hybrid/`, imported directly; their theorems are built
and axiom-checked from the same tree):

* transforms, at a width ladder and on pools sized for the policy: ForShor's `qft` = `Hybrid.scaledCT
  (policyMiddle L pl) 1` (lemma 10) = `lowerQFTPlan (Policy.qftPlan …)`; `scaled_qft` = `scaledCT pm (−M)`
  = `scaledQFTLowering L (−M)` (lemma 10s); `approx_qft` = `approxCTWith pm t`; `leading_qft` =
  `lowerPlan (leadingPlan r t)`; `phase_gradient` = `phaseGradient r (−N)`; the width-level split
  family = `Hybrid.ctSplits` / `Hybrid.approxSplits`;
* the core, at ForShor's reference instances (`N = 15`, `m = 0`; `N = 143`, `m = 1`; odd moduli only)
  on ForShor's reference layout: `hybrid_core` = `SiteProvider.coreFor` of the shape's provider
  (`policyProvider` / `balancedProvider P defaultRule`, `withQFT`, and `withCmp` with
  `approxCTWith (policyMiddle L pl) t` at each cut comparator member), and also
  `= hybridCoreWithFor` / `approxHybridCoreWithFor` / `approxCmpCoreWithMid` (policy provider) and
  `= stackedProvider` / `cmpStackedProvider` (balanced, ApproxQFT `work`, approximate `data`) where the
  shape is one of those; with cut members the pools satisfy the premise `CmpApproxSitesFit`, and the
  cut must change the core somewhere (non-vacuity); the walked census = the hybrid's `siteList` of the
  same context (slot, template, widths, executed direction);
* the entries: the measured schedule with `hybrid_round` = `Hybrid.measuredCircuit` of the cores, and
  `shor_hybrid` = `Hybrid.coherentCircuit` of the cores with ForShor's lowered exponent IQFT.

Evaluation at sampled widths and instances, not a theorem.
-/

namespace Shor
namespace IR
namespace HRSHybrid

open Reflect Hybrid ArithmeticAQFT

/-- `QFTWorkspaceOKOf` is its five fields conjoined (disjointness of concrete registers and two `≤`). -/
local instance decidableQFTWorkspaceOKOf (need : ℕ → ℕ × ℕ) (r X Z : Reg) :
    Decidable (QFTWorkspaceOKOf need r X Z) :=
  decidable_of_iff
    (Shor.Disjoint r X ∧ Shor.Disjoint r Z ∧ Shor.Disjoint X Z ∧ (need (regSize r)).1 ≤ regSize X ∧
      (need (regSize r)).2 ≤ regSize Z)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩,
     fun h => ⟨h.data_x_disjoint, h.data_z_disjoint, h.work_disjoint, h.x_large_enough, h.z_large_enough⟩⟩

/-! ## Pools -/

/-- The split widths `scaledCT` passes to its middle on a width-`w` register (`Hybrid.ctSplits`). -/
def ctSplitWidths : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, w =>
      if w ≤ 1 then [] else (w / 2, w - w / 2) :: (ctSplitWidths fuel (w - w / 2) ++ ctSplitWidths fuel (w / 2))

def splitWidths (w : ℕ) : List (ℕ × ℕ) := ctSplitWidths w w

/-- The operand widths a family slot passes to the policy middle (none for ApproxQFT's plan). -/
def familySites (q : QftChoice) (w : ℕ) : List (ℕ × ℕ) :=
  match q with
  | .exact => splitWidths w
  | .approx t => (splitWidths w).map fun p => (min p.1 t, min p.2 t)
  | .leading _ => []
  | .classic _ => []

/-- Every `PoolFit` site of the core at `(d, w)` (odd modulus): the three roots, every transform split
(the comparator members `wide` `d + 2`, `dataCarry` `d + 1`, `accum` `d + 1`, `lowWork` `w` at their
cutoffs, and the exact `a = −M` member on `lowWork`), P3 and P4. With no member cut the set is the
earlier `splitWidths (d + 2) ++ splitWidths (d + 1) ++ splitWidths w`. -/
def coreSiteWidths (shape : Shape) (d w : ℕ) : List (ℕ × ℕ) :=
  [(d, w), (w, d + 1), (d + 1, w), (1, d + 1), (w, d + 1)] ++
  familySites shape.q1 w ++ familySites shape.q2 (d + 1) ++ familySites shape.q5 w ++
  familySites (memberChoice shape.cmp.wide) (d + 2) ++ familySites (memberChoice shape.cmp.carry) (d + 1) ++
  familySites (memberChoice shape.cmp.accum) (d + 1) ++ familySites (memberChoice shape.cmp.low) w ++
  splitWidths w

/-- Distinct pairs, first occurrence order (the split families repeat widths). -/
def dedupPairs (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.eraseDups

/-- The pool sizes the core needs: `1 + max need` over its sites (`PoolFit`, both sides), for the
lowerer's reserve function (`Policy.reserveNeed` for a band policy, `Tree.reserveNeed` for a tree). -/
def poolNeedL (L : PhaseProductLowerer) (shape : Shape) (d w : ℕ) : ℕ × ℕ :=
  (dedupPairs (coreSiteWidths shape d w)).foldl (fun acc p =>
    let need := L.need (p.1 + 1) (p.2 + 1)
    (max acc.1 (1 + need.1), max acc.2 (1 + need.2))) (1, 1)

/-- `poolNeedL` at a band policy. -/
def poolNeed (P : ShorLoweringPolicy) (shape : Shape) (d w : ℕ) : ℕ × ℕ :=
  poolNeedL (PhaseProductLowerer.ofPolicy P) shape d w

/-- Disjoint pools as a `PolicyPools`, or why not. -/
def mkPools (X Z : Reg) : Except String PolicyPools :=
  if h : Shor.Disjoint X Z then .ok ⟨X, Z, h⟩ else .error "pools overlap"

/-- `canonicalPools`: the first `nx` bits of `data.reserve.drop 1`, the first `nz` of `work.reserve.drop 1`. -/
def contextPools (ctx : ArithmeticContext) (nx nz : ℕ) : Except String PolicyPools := do
  let X := (ctx.data.reserve.drop 1).take nx
  let Z := (ctx.work.reserve.drop 1).take nz
  if regSize X != nx || regSize Z != nz then
    throw s!"the reference reserves ({ctx.data.capacity}, {ctx.work.capacity}) cannot hold pools ({nx}, {nz})"
  mkPools X Z

/-! ## Roots, Step 3 layout, provider -/

def mkRoot (L : PhaseProductLowerer) (pl : PolicyPools) (x z : Reg) (ctrl : Option ℕ) (φ : Angle) :
    Except String (PolicyRoot L x z ctrl φ pl) :=
  if h : PoolFit L pl x z then
    match ctrl with
    | none => .ok (PolicyRoot.ofFit h none (fun _ hc => nomatch hc))
    | some c =>
        if hc : c ∉ x.qubits ++ pl.X.qubits ∧ c ∉ z.qubits ++ pl.Z.qubits then
          .ok (PolicyRoot.ofFit h (some c) (fun c' hc' => by cases hc'; exact hc))
        else .error "root: the control meets an operand or a pool"
  else .error s!"root ({regSize x}, {regSize z}) does not fit the pools"

def mkPhases (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools) :
    Except String (PolicyPhases L ctx pl) := do
  let load ← mkRoot L pl ctx.data.active ctx.work.active (some ctx.ctrl) (step1Coefficient ctx.c ctx.N)
  let subtract ← mkRoot L pl ctx.work.active (ctx.data.grow 1).active none
    (step2Coefficient ctx.N ctx.data ctx.work)
  let unload ← mkRoot L pl (ctx.data.grow 1).active ctx.work.active (some ctx.ctrl)
    (step5Coefficient (coreK5 ctx) ctx.N)
  return ⟨load, subtract, unload⟩

/-- The slot object of a family choice. -/
def qftSlot (L : PhaseProductLowerer) (pl : PolicyPools) : QftChoice → QFTSlot
  | .exact => scaledCT (policyMiddle L pl) 1
  | .approx t => approxCTWith (policyMiddle L pl) t
  | .leading t => fun r => lowerPlan (leadingPlan r t)
  | .classic m => fun r => lowerPlan (truncPlan r m)

/-- A comparator member's slot: the provider's own (exact) one, or the truncated CT at the cutoff. -/
def memberSlot (L : PhaseProductLowerer) (pl : PolicyPools) (exact : QFTSlot) : Option ℕ → QFTSlot
  | none => exact
  | some t => approxCTWith (policyMiddle L pl) t

/-- The hybrid's provider of a shape: the base provider, `withQFT` on the `work`/`data` slots, and,
when a comparator member is cut, `withCmp` (each uncut member keeps the base provider's slot; the
`a = −M` member is never replaced). -/
def provider (shape : Shape) (L : PhaseProductLowerer) (pl : PolicyPools) {ctx : ArithmeticContext}
    (r : PolicyPhases L ctx pl) : SiteProvider :=
  let base := if shape.balanced then balancedProvider L Balanced.defaultRule pl r else policyProvider L pl r
  let S := base.withQFT (qftSlot L pl shape.q1) (qftSlot L pl shape.q2) (qftSlot L pl shape.q5)
  if shape.cmp.any then
    S.withCmp (memberSlot L pl S.cmpWide shape.cmp.wide) (memberSlot L pl S.cmpCarry shape.cmp.carry)
      (memberSlot L pl S.cmpAccum shape.cmp.accum) (memberSlot L pl S.cmpLow shape.cmp.low)
  else S

/-- The core of a shape over a provider: `coreForFlag` under the flag-carry Step 3, else
`coreFor`. -/
def coreOf (shape : Shape) (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  if shape.step3Flag then S.coreForFlag ctx s else S.coreFor ctx s

/-- The site list of a shape over a provider (`siteListFlag` under the flag-carry Step 3). -/
def siteListOf (shape : Shape) (S : SiteProvider) (lab : Hybrid.Slot → Hybrid.Template)
    (ctx : ArithmeticContext) : List Hybrid.SiteEntry :=
  if shape.step3Flag then Hybrid.siteListFlag S lab ctx else Hybrid.siteList S lab ctx

/-- A provider with no circuits: its `calls` and `siteList` are the shape's, without lowering anything
(the slot sequence of `SiteProvider.calls` does not depend on the slot objects). -/
def shapeOnly : SiteProvider where
  qft1 := fun _ => .id
  qft2 := fun _ => .id
  qft5 := fun _ => .id
  cmpWide := fun _ => .id
  cmpCarry := fun _ => .id
  cmpAccum := fun _ => .id
  cmpLow := fun _ => .id
  cmpScaled := fun _ _ => .id
  site3 := fun _ _ _ => .id
  site4 := fun _ _ _ => .id
  load := .id
  subtract := .id
  unload := .id

/-! ## Contexts -/

/-- ForShor's reference layout as the hybrid's context, multiplier `c`, control `ctrl`. -/
def refContext (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ArithmeticContext :=
  let L := Reference.allocateReferenceLayout P inst m
  { c := c, N := inst.N, ctrl := ctrl, data := L.data, work := L.work, scratch := L.scratch,
    flag := L.flag
    hworkspace := Reference.reference_modMulCircuitWorkspaceOK P inst m
    hstep4 := (Reference.reference_layoutOK P inst m).step4Workspace }

/-- `refContext` on the reference layout of a lowerer (`PhaseProductLowerer.Reference`): the layout
whose reserves are the lowerer's. At `ofPolicy P` it is `refContext P`'s
(`PhaseProductLowerer.Reference.allocateReferenceLayout_ofPolicy`). -/
def refContextL (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ArithmeticContext :=
  let L := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  { c := c, N := inst.N, ctrl := ctrl, data := L.data, work := L.work, scratch := L.scratch,
    flag := L.flag
    hworkspace := PhaseProductLowerer.Reference.reference_modMulCircuitWorkspaceOK Lw inst m
    hstep4 := (PhaseProductLowerer.Reference.reference_layoutOK Lw inst m).step4Workspace }

local instance (e : ExtReg) (n : ℕ) : Decidable (e.CanGrow n) := inferInstanceAs (Decidable (n ≤ e.capacity))

/-- A fresh layout with roomy reserves: `ctrl = 0`, `flag = 1`, then `data` (`d` active, `2 + xR`
reserve: the carry, the pool `X`, a spare), `work` (`w` active, `1 + zR` reserve: the Step-4 helper and
the pool `Z`) and the comparator scratch ForShor's context type requires (the hybrid never touches it).
Every workspace fact is decided on the concrete registers. Used where ForShor's reference layout has
too little data reserve for pools beyond the exact need (the balanced split needs room to pad). -/
def roomyContext (N c d w xR zR : ℕ) : Except String ArithmeticContext := do
  let dA := Reg.interval 2 d
  let dR := Reg.interval (2 + d) (2 + xR)
  let wA := Reg.interval (4 + d + xR) w
  let wR := Reg.interval (4 + d + xR + w) (1 + zR)
  let s0 := 5 + d + xR + w + zR
  let sW := 2 + max ((d + 1) + w) (Nat.log2 (N + 1) + 1 + w)
  let sA := Reg.interval s0 sW
  let sR := Reg.interval (s0 + sW) 1
  if h1 : Shor.Disjoint dA dR then
  if h2 : Shor.Disjoint wA wR then
  if h3 : Shor.Disjoint sA sR then
    let data := ExtReg.withReserve dA dR h1
    let work := ExtReg.withReserve wA wR h2
    let scratch := ExtReg.withReserve sA sR h3
    if hw : data.CanGrow 2 ∧ work.CanGrow 1 ∧ ExtReg.OwnedDisjoint data work then
    if hg : (data.grow 1).CanGrow 1 ∧ work.CanGrow 1 ∧ scratch.CanGrow 1 ∧
        ExtReg.OwnedDisjoint work scratch ∧ ExtReg.OwnedDisjoint (data.grow 1) work ∧
        ExtReg.OwnedDisjoint (data.grow 1) scratch ∧ 1 ∉ (data.grow 1).ownedQubits ∧
        1 ∉ work.ownedQubits ∧ 1 ∉ scratch.ownedQubits ∧
        regSize scratch.active = cmpLtNWWidth N (data.grow 1).active work.active then
      return { c := c, N := N, ctrl := 0, data := data, work := work, scratch := scratch, flag := 1
               hworkspace := hw
               hstep4 :=
                 { data_can_grow := hg.1
                   mulWorkspace := Gate.PhaseProdWorkspace.ofExtRegs work scratch hg.2.1 hg.2.2.1 hg.2.2.2.1
                   mul_xReserve_eq := rfl
                   mul_zReserve_eq := rfl
                   data_work_disjoint := hg.2.2.2.2.1
                   data_scratch_disjoint := hg.2.2.2.2.2.1
                   work_scratch_disjoint := hg.2.2.2.1
                   flag_not_data := hg.2.2.2.2.2.2.1
                   flag_not_work := hg.2.2.2.2.2.2.2.1
                   flag_not_scratch := hg.2.2.2.2.2.2.2.2.1
                   scratch_width := hg.2.2.2.2.2.2.2.2.2 } }
    else throw "roomy context: step-4 workspace"
    else throw "roomy context: modular-multiplication workspace"
  else throw "roomy context: scratch"
  else throw "roomy context: work"
  else throw "roomy context: data"

/-- Everything a core instantiation needs, built and checked at a context. -/
structure CoreSetup (L : PhaseProductLowerer) (ctx : ArithmeticContext) where
  pX : ℕ
  pZ : ℕ
  pl : PolicyPools
  roots : PolicyPhases L ctx pl
  layout : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag

def coreSetup (L : PhaseProductLowerer) (shape : Shape) (ctx : ArithmeticContext) (slack : ℕ := 0) :
    Except String (CoreSetup L ctx) := do
  if valuation ctx != 0 then
    throw s!"even modulus N = {ctx.N}: the hybrid templates are emitted for odd moduli only"
  let (nx, nz) := poolNeedL L shape ctx.data.width ctx.work.width
  let (nx, nz) := (nx + slack, nz + slack)
  let pl ← contextPools ctx nx nz
  let roots ← mkPhases L ctx pl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    return ⟨nx, nz, pl, roots, ⟨hs.1, hs.2.1, hs.2.2⟩⟩
  else throw "step 3 layout: the helper or the flag meets dataCarry"

def single (q : ℕ) : ExtReg := ExtReg.ofReg (Reg.interval q 1)

/-- `hybrid_core`'s environment at a context. -/
def coreEnv (s : ShorPolicySubmission) (ctx : ArithmeticContext) (pX pZ : ℕ) : Env :=
  { w := fun nm =>
      if nm == "c" then some ctx.c else if nm == "N" then some ctx.N
      else if nm == "d" then some ctx.data.width else if nm == "w" then some ctx.work.width
      else if nm == "pX" then some pX else if nm == "pZ" then some pZ else none
    a := fun _ => none
    r := fun nm =>
      if nm == "ctrl" then some (single ctx.ctrl) else if nm == "data" then some ctx.data
      else if nm == "work" then some ctx.work else if nm == "flag" then some (single ctx.flag) else none
    opaqueW := policyOpaqueDispatch s.policy
    coeff := policyCoeffDispatch s }

def fuel : ℕ := policyFuel + 16

/-! ## Transform checks -/

/-- A width-`w` register and pools sized, for the lowerer's reserve function, for every split of `q`
on it. -/
def transformSetupL (L : PhaseProductLowerer) (w : ℕ) (sites : List (ℕ × ℕ)) :
    Except String (Reg × PolicyPools) := do
  let need := (dedupPairs sites).foldl (fun acc p =>
    let k := L.need (p.1 + 1) (p.2 + 1)
    (max acc.1 (1 + k.1), max acc.2 (1 + k.2))) ((1, 1) : ℕ × ℕ)
  let need := (max need.1 (L.qftWorkspaceNeed w).1, max need.2 (L.qftWorkspaceNeed w).2)
  let pl ← mkPools (Reg.interval w need.1) (Reg.interval (w + need.1) need.2)
  return (Reg.interval 0 w, pl)

/-- `transformSetupL` at a band policy. -/
def transformSetup (P : ShorLoweringPolicy) (w : ℕ) (sites : List (ℕ × ℕ)) :
    Except String (Reg × PolicyPools) :=
  transformSetupL (PhaseProductLowerer.ofPolicy P) w sites

def transformEnv (s : ShorPolicySubmission) (r : Reg) (pl : PolicyPools) (extra : List (String × ℕ)) :
    Env :=
  { w := fun nm =>
      if nm == "w" then some (regSize r) else if nm == "xWorkW" then some (regSize pl.X)
      else if nm == "zWorkW" then some (regSize pl.Z) else (extra.lookup nm)
    a := fun _ => none
    r := fun nm =>
      if nm == "r" then some (ExtReg.ofReg r) else if nm == "xWork" then some (ExtReg.ofReg pl.X)
      else if nm == "zWork" then some (ExtReg.ofReg pl.Z) else none
    opaqueW := policyOpaqueDispatch s.policy
    coeff := policyCoeffDispatch s }

def agree (what : String) (g real : LowGate) : Except String Unit :=
  if lowGateAgrees g real then .ok () else .error s!"{what}: instantiate disagrees with the hybrid's term"

/-- `qft` (lemma 10), `scaled_qft` (lemma 10s) and `approx_qft`/`leading_qft` at one width. -/
def checkTransformsAt (s : ShorPolicySubmission) (doc : Doc) (w : ℕ) (Ms cuts : List ℕ) :
    Except String ℕ := do
  let P := s.policy
  let L := PhaseProductLowerer.ofPolicy P
  let mut n := 0
  -- exact and scaled: pools for the exact split family
  let (r, pl) ← transformSetup P w (splitWidths w)
  if h : Policy.QFTWorkspaceOK P r pl.X pl.Z then
    let g ← instantiate doc "qft" (transformEnv s r pl []) fuel
    agree s!"qft w={w} vs scaledCT pm 1" g (scaledCT (policyMiddle L pl) 1 r)
    agree s!"qft w={w} vs lowerQFTPlan" g (lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h))
    agree s!"qft w={w} vs the lowerer's qftPlan" g (lowerQFTPlan (L.qftPlan r pl.X pl.Z h))
    n := n + 2
    for M in Ms do
      let g ← instantiate doc scaledName (transformEnv s r pl [("M", M)]) fuel
      agree s!"scaled_qft w={w} M={M} vs scaledCT pm (-M)" g (scaledCT (policyMiddle L pl) (-(M : ℤ)) r)
      agree s!"scaled_qft w={w} M={M} vs scaledQFTLowering" g (scaledQFTLowering L (-(M : ℤ)) r pl.X pl.Z h)
      n := n + 2
  else throw s!"qft workspace at w={w}"
  for t in cuts do
    let (r, pl) ← transformSetup P w (familySites (.approx t) w)
    let g ← instantiate doc approxName (transformEnv s r pl [("t", t)]) fuel
    agree s!"approx_qft w={w} t={t}" g (approxCTWith (policyMiddle L pl) t r)
    let g ← instantiate doc leadingName (transformEnv s r pl [("t", t)]) fuel
    agree s!"leading_qft w={w} t={t}" g (lowerPlan (leadingPlan r t))
    n := n + 2
    if doc.templates.any (·.name == classicName) then
      let g ← instantiate doc classicName (transformEnv s r pl [("t", t)]) fuel
      agree s!"classic_qft w={w} t={t}" g (lowerPlan (truncPlan r t))
      n := n + 1
  -- the width-level split families are the hybrid's
  if (ctSplits (Reg.interval 0 w)).map (fun p => (regSize p.1, regSize p.2)) != splitWidths w then
    throw s!"ctSplits widths at w={w}"
  for t in cuts do
    if (approxSplits t (Reg.interval 0 w)).map (fun p => (regSize p.1, regSize p.2)) !=
        familySites (.approx t) w then
      throw s!"approxSplits widths at w={w}, t={t}"
  return n + 1 + cuts.length

/-- `phase_gradient(n, N)` against `phaseGradient r (−N)`. -/
def checkGradientAt (s : ShorPolicySubmission) (doc : Doc) (n N : ℕ) : Except String Unit := do
  let r := Reg.interval 0 n
  let env : Env := { w := fun nm => if nm == "n" then some n else if nm == "N" then some N else none
                     a := fun _ => none, r := fun nm => if nm == "r" then some (ExtReg.ofReg r) else none
                     opaqueW := policyOpaqueDispatch s.policy, coeff := policyCoeffDispatch s }
  let g ← instantiate doc gradientName env fuel
  agree s!"phase_gradient n={n} N={N}" g (phaseGradient r (-(N : ℤ)))

/-! ## Core, round, coherent checks -/

/-- What a core check found besides agreement: whether the balanced split changed the core (the
balanced provider's core differs from the policy provider's), and whether the comparator member cuts
changed it (the core differs from the same shape's with every member exact). Both are `false` when
not applicable. -/
structure CoreCheck where
  balancedSplit : Bool := false
  membersCut : Bool := false
  deriving BEq, DecidableEq, Repr

/-- The core at one context: `hybrid_core` against the hybrid's provider's `coreFor`, and the walked
census against the hybrid's `siteList` of the same context. -/
def checkCoreAt (s : ShorPolicySubmission) (doc : Doc) (shape : Shape) (ctx : ArithmeticContext)
    (slack : ℕ := 0) : Except String CoreCheck := do
  let Lw := PhaseProductLowerer.ofPolicy s.policy
  let su ← coreSetup Lw shape ctx slack
  let real := coreOf shape (provider shape Lw su.pl su.roots) ctx su.layout
  let g ← instantiate doc coreName (coreEnv s ctx su.pX su.pZ) fuel
  agree s!"hybrid_core N={ctx.N} {shape.name}" g real
  -- the integration-level definitions of the same cores (by `rfl` or proved equal under `hybrid/`)
  let c := shape.cmp
  if shape.step3Flag then pure ()
  else if !shape.balanced then
    match shape.q1, shape.q2, shape.q5, c.wide, c.carry, c.accum, c.low with
    | .exact, .exact, .exact, none, none, none, none =>
        agree "hybridCoreWithFor" real (hybridCoreWithFor Lw ctx su.layout su.pl su.roots)
    | .approx t1, .approx t2, .approx t5, none, none, none, none =>
        agree "approxHybridCoreWithFor" real (approxHybridCoreWithFor Lw ctx su.layout su.pl su.roots t1 t2 t5)
    | .approx t1, .approx t2, .approx t5, some tW, some tD, some tA, some tL =>
        agree "approxCmpCoreWithMid" real
          (approxCmpCoreWithMid ctx su.layout su.roots (policyMiddle Lw su.pl) t1 t2 t5 tW tD tA tL)
    | _, _, _, _, _, _, _ => pure ()
  else
    match shape.q1, shape.q2, shape.q5, c.wide, c.carry, c.accum, c.low with
    | .leading t1, .approx t2, .leading t5, none, none, none, none =>
        agree "stackedProvider" real
          ((stackedProvider Lw Balanced.defaultRule su.pl su.roots t1 t2 t5).coreFor ctx su.layout)
    | .leading t1, .approx t2, .leading t5, some tW, some tD, some tA, some tL =>
        agree "cmpStackedProvider" real
          ((cmpStackedProvider Lw Balanced.defaultRule su.pl su.roots t1 t2 t5 tW tD tA tL).coreFor ctx su.layout)
    | _, _, _, _, _, _, _ => pure ()
  -- cut members: the pool premise `CmpApproxSitesFit` holds on these pools (an uncut member at a cutoff above every
  -- width, where `approxSplits` is the exact split family)
  if c.any then
    let big := ctx.data.width + ctx.work.width + 2
    if !decide (CmpApproxSitesFit Lw ctx su.pl (c.wide.getD big) (c.carry.getD big) (c.accum.getD big)
        (c.low.getD big)) then
      throw s!"pools ({su.pX}, {su.pZ}) do not satisfy CmpApproxSitesFit for {shape.name}"
  -- census: the walk at this context's widths is the hybrid's site list, with directions
  let wk ← walkCoreL Lw shape ctx.N ctx.data.width ctx.work.width su.pX su.pZ
  let entries := siteListOf shape (provider shape Lw su.pl su.roots) shape.labels ctx
  if wk.sites.length != entries.length then throw "census: site count differs from siteList"
  for (a, e) in wk.sites.zip entries do
    if a.key != rowKey e.row || a.adjoint != e.adj then
      throw s!"census at N={ctx.N}: walked {repr a.key} adj={a.adjoint} vs siteList {slotName e.slot} adj={e.adj}"
  -- non-vacuity: does the balanced provider's core differ from the policy provider's here, and do the
  -- member cuts change the core?
  let split := shape.balanced &&
    !lowGateAgrees real (coreOf shape (provider { shape with balanced := false } Lw su.pl su.roots) ctx su.layout)
  let cut := c.any &&
    !lowGateAgrees real (coreOf shape (provider { shape with cmp := {} } Lw su.pl su.roots) ctx su.layout)
  return { balancedSplit := split, membersCut := cut }

/-- `agrees` of `Reflect/PolicyReadout.lean` (private there): measurement positions exact, unitary
blocks by `lowGateAgrees`. -/
def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => lowGateAgrees a b
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

/-- The measured circuit at a reference instance: the schedule `forshor.readout-loop/v1` expanded with
`hybrid_round` (`H c ;; multiply ;; ffPhase c j ;; H c ;; measureReset c`) against
`Hybrid.measuredCircuit` of the hybrid's cores of the rounds. -/
def checkMeasuredAt (s : ShorPolicySubmission) (doc : Doc) (shape : Shape)
    (inst : ShorOrderFindingInstance) (m : ℕ) : Except String Unit := do
  let P := s.policy
  let Lw := PhaseProductLowerer.ofPolicy P
  let L := Reference.allocateReferenceLayout P inst m
  let rounds := Reference.referenceXWidth inst
  let ctrl := Shor.Readout.referenceControl P inst m
  let mult (j : ℕ) := inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N
  let su0 ← coreSetup Lw shape (refContext P inst m (mult 0) ctrl)
  let cores ← (List.range rounds).mapM fun j => do
    let ctx := refContext P inst m (mult j) ctrl
    let su ← coreSetup Lw shape ctx
    return coreOf shape (provider shape Lw su.pl su.roots) ctx su.layout
  let real := measuredCircuit L.data.active (fun j => cores.getD j .id) ctrl rounds
  let env : Env :=
    { w := fun nm =>
        if nm == "a" then some inst.a else if nm == "N" then some inst.N
        else if nm == "rounds" then some rounds else if nm == "yW" then some L.data.width
        else if nm == "workW" then some L.work.width else if nm == "pX" then some su0.pX
        else if nm == "pZ" then some su0.pZ else none
      a := fun _ => none
      r := fun nm => if nm == "ctrl" then some (single ctrl) else if nm == "y" then some L.data
        else if nm == "work" then some L.work else if nm == "flag" then some (single L.flag) else none
      opaqueW := policyOpaqueDispatch P
      coeff := policyCoeffDispatch s }
  let init := L.data.active.qubits.head?.elim LowGate.id LowGate.X
  let run ← (List.range rounds).foldlM (init := MLowGate.unitary .id) fun acc j => do
    let mul ← instantiate doc roundName (env.bindW "j" j) fuel
    pure (MLowGate.seq acc (.seq (.unitary (.H ctrl)) (.seq (.unitary mul)
      (.seq (.ffPhase ctrl j) (.seq (.unitary (.H ctrl)) (.measureReset ctrl))))))
  if !agreesM (.seq (.unitary init) run) real then
    throw s!"measured hybrid circuit disagrees at N={inst.N}, m={m}"

/-- The coherent circuit at a reference instance: `shor_hybrid` against `Hybrid.coherentCircuit` of the
cores (control `x[e]`, multiplier `a^(2^e) mod N`) with ForShor's lowered exponent IQFT. -/
def checkCoherentAt (s : ShorPolicySubmission) (doc : Doc) (shape : Shape)
    (inst : ShorOrderFindingInstance) (m : ℕ) : Except String Unit := do
  let P := s.policy
  let Lw := PhaseProductLowerer.ofPolicy P
  let L := Reference.allocateReferenceLayout P inst m
  let xs := L.x.active.qubits
  let su0 ← coreSetup Lw shape (refContext P inst m (inst.a % inst.N) (xs.headD 0))
  let cores ← (List.range xs.length).mapM fun e => do
    let ctx := refContext P inst m (inst.a ^ (2 ^ e) % inst.N) (xs.getD e 0)
    let su ← coreSetup Lw shape ctx
    return coreOf shape (provider shape Lw su.pl su.roots) ctx su.layout
  if hq : Policy.QFTReserveOK P L.x then
    let real := coherentCircuit L.x.active L.data.active (fun e _ => cores.getD e .id)
      (Policy.lowerGate P (IQFT L.x) hq)
    let env : Env :=
      { w := fun nm =>
          if nm == "a" then some inst.a else if nm == "N" then some inst.N
          else if nm == "xW" then some L.x.width else if nm == "yW" then some L.data.width
          else if nm == "workW" then some L.work.width else if nm == "pX" then some su0.pX
          else if nm == "pZ" then some su0.pZ else none
        a := fun _ => none
        r := fun nm => if nm == "x" then some L.x else if nm == "y" then some L.data
          else if nm == "work" then some L.work else if nm == "flag" then some (single L.flag) else none
        opaqueW := policyOpaqueDispatch P
        coeff := policyCoeffDispatch s }
    let g ← instantiate doc shorName env fuel
    agree s!"shor_hybrid N={inst.N} m={m}" g real
  else throw "exponent IQFT workspace"

/-! ## The tier -/

/-- The shapes every tier run checks besides the submitted one: the policy and balanced providers with
exact CT, both with cutoffs `(1, 2, 1)` (truncation engaged at every width), the balanced one with
ApproxQFT's plan on `work` and the hybrid's truncation on `data` (the stacked instance), and a cutoff
above `⌈w/2⌉` (15c: equal to the exact core); and the comparator members cut at cutoffs small
enough to truncate at the reference instances: on the balanced provider alone, on the policy provider
with every slot cut (`approxCmpCoreWithMid`), and on the stacked instance (`cmpStackedProvider`). -/
def sampleShapes : List Shape :=
  [⟨false, .exact, .exact, .exact, {}, false⟩, ⟨true, .exact, .exact, .exact, {}, false⟩,
   ⟨false, .approx 1, .approx 2, .approx 1, {}, false⟩, ⟨true, .approx 1, .approx 2, .approx 1, {}, false⟩,
   ⟨true, .leading 2, .approx 2, .leading 3, {}, false⟩, ⟨false, .approx 64, .approx 64, .approx 64, {}, false⟩,
   ⟨true, .classic 3, .classic 2, .classic 3, {}, false⟩] ++
  memberShapes
where
  memberShapes : List Shape :=
    [⟨true, .exact, .exact, .exact, ⟨some 1, some 1, some 1, some 1⟩, false⟩,
     ⟨false, .approx 1, .approx 2, .approx 1, ⟨some 1, some 2, some 1, some 2⟩, false⟩,
     ⟨true, .leading 2, .approx 2, .leading 3, ⟨some 2, some 1, some 2, some 1⟩, false⟩]

/-- The transform width ladder: ForShor's `qft` ladder for the policy plus the small widths every split
reaches. -/
def transformWidths (P : ShorLoweringPolicy) : List ℕ :=
  ([1, 2, 3, 5, 6, 7] ++ policyQFTWidthLadder P).eraseDups

/-- One timed item of the tier. -/
structure Item where
  probe : String
  check : String
  ms : ℕ
  deriving Repr

/-- Run one check, timed; progress on stderr. -/
def timed (probe what : String) (k : Unit → Except String α) : ExceptT String IO (α × Item) := do
  let t0 ← IO.monoMsNow
  let r ← IO.ofExcept (k ()) |>.toBaseIO
  let t1 ← IO.monoMsNow
  match r with
  | .error e => throw s!"{probe}: {what}: {e}"
  | .ok v =>
    IO.eprintln s!"  hybrid tier [{probe}] {what}: {t1 - t0} ms"
    return (v, ⟨probe, what, t1 - t0⟩)

/-- Which instances each part of the tier runs at, per probe. Whole circuits (every round of the
measured schedule, every exponent bit of the coherent circuit) run for the submitted shape; the
sampled shapes run as cores. -/
structure Plan where
  transforms : Bool := true
  /-- Which sampled shapes run (the submitted one always does). -/
  shapes : Shape → Bool := fun _ => true
  coreShapesAt : List (ShorOrderFindingInstance × ℕ)
  submittedCoreAt : List (ShorOrderFindingInstance × ℕ)
  circuitsAt : List (ShorOrderFindingInstance × ℕ)
  /-- Cores also on a roomy layout with pools `need + slack` (balanced splits engaged). -/
  roomyAt : List (ShorOrderFindingInstance × ℕ) := []
  roomyShapes : Shape → Bool := fun _ => true
  slack : ℕ := 16

/-- The tier on one probe submission `s'` and the probe document (`ref'`: reference templates with the
dispatchers rebuilt for `s'`; the hybrid templates of each checked shape are added). -/
def tierOn (label : String) (s' : ShorPolicySubmission) (ref' : Doc) (submitted : Shape) (plan : Plan) :
    ExceptT String IO (List Item) := do
  let mut items : List Item := []
  let base0 := withReference ref' submitted true
  -- the transform ladder checks `classic_qft` on every probe, whether or not the submitted shape uses it
  let base := if submitted.usesClassic then base0 else { base0 with templates := base0.templates ++ [classicQftTemplate] }
  if !base.wellFormed then throw s!"{label}: the document with the hybrid templates is not well formed"
  if plan.transforms then
    for w in transformWidths s'.policy do
      let (_, it) ← timed label s!"transforms w={w}" fun _ => checkTransformsAt s' base w [1, 15, 143] [0, 1, 2, 3, w]
      items := items ++ [it]
    let (_, it) ← timed label "phase gradients n in {1,2,3,6,10}, N in {15,143}" fun _ => do
      for n in [1, 2, 3, 6, 10] do
        for N in [15, 143] do
          checkGradientAt s' base n N
    items := items ++ [it]
  let shapes := (submitted :: sampleShapes.filter plan.shapes).eraseDups
  -- per member-cut shape: did a cut change the core at some instance (reference or roomy layout)?
  let mut memberEngaged : List Shape := []
  for shape in shapes do
    let doc := withReference ref' shape true
    if !doc.wellFormed then throw s!"{label}: the document with the hybrid templates of {shape.name} is not well formed"
    let insts := if shape == submitted then
        plan.coreShapesAt ++ plan.submittedCoreAt.filter fun p =>
          !plan.coreShapesAt.any fun q => q.1.N == p.1.N && q.1.a == p.1.a && q.2 == p.2
      else plan.coreShapesAt
    for (inst, m) in insts do
      let L := Reference.allocateReferenceLayout s'.policy inst m
      let (r, it) ← timed label s!"core [{shape.name}] N={inst.N} m={m}" fun _ =>
        checkCoreAt s' doc shape (refContext s'.policy inst m (inst.a % inst.N) (L.x.active.qubits.headD 0))
      if r.membersCut then memberEngaged := shape :: memberEngaged
      items := items ++ [{ it with check := it.check ++ (if shape.cmp.any then s!", member cuts engaged: {r.membersCut}" else "") }]
  let mut engaged := false
  for shape in shapes.filter plan.roomyShapes do
    let doc := withReference ref' shape true
    for (inst, m) in plan.roomyAt do
      let L := Reference.allocateReferenceLayout s'.policy inst m
      let (nx, nz) := poolNeed s'.policy shape L.data.width L.work.width
      let (e, it) ← timed label s!"core [{shape.name}] N={inst.N} roomy layout, pools need+{plan.slack}" fun _ => do
        let ctx ← roomyContext inst.N (inst.a % inst.N) L.data.width L.work.width (nx + plan.slack + 1)
          (nz + plan.slack)
        checkCoreAt s' doc shape ctx plan.slack
      if shape == submitted then engaged := engaged || e.balancedSplit
      if e.membersCut then memberEngaged := shape :: memberEngaged
      items := items ++ [{ it with check := it.check ++ (if shape.balanced then s!", balanced split engaged: {e.balancedSplit}" else "") ++
        (if shape.cmp.any then s!", member cuts engaged: {e.membersCut}" else "") }]
  if submitted.balanced && !plan.roomyAt.isEmpty && !engaged then
    throw s!"{label}: the balanced provider's core equals the policy provider's at every roomy instance (vacuous)"
  -- the sampled member-cut shapes cut below every member's half width at the reference instances: a
  -- core equal to the uncut one there means the cuts did not reach the circuit
  for shape in sampleShapes.memberShapes.filter fun sh => shapes.contains sh do
    if !memberEngaged.contains shape then
      throw s!"{label}: the member cuts of [{shape.name}] change no checked core (vacuous)"
  let doc := withReference ref' submitted true
  for (inst, m) in plan.circuitsAt do
    let (_, it) ← timed label s!"measured circuit N={inst.N} m={m}" fun _ => checkMeasuredAt s' doc submitted inst m
    let (_, it2) ← timed label s!"coherent circuit N={inst.N} m={m}" fun _ => checkCoherentAt s' doc submitted inst m
    items := items ++ [it, it2]
  return items

/-- The plans: every sampled shape and whole circuit at ForShor's two reference instances on the
scan-threshold probe (ForShor's default); on the own-rule probe (bands engaged inside the small
instances, where an unbalanced core costs about 36 s) the balanced shapes and the exact policy provider
at `N = 15`, the submitted shape also at `N = 143`, the whole circuits at `N = 15`. -/
def scanPlan : Plan :=
  { coreShapesAt := submissionShorInstances, submittedCoreAt := [], circuitsAt := submissionShorInstances
    roomyAt := submissionShorInstances }

def ownRulePlan : Plan :=
  { shapes := fun sh => sh.balanced || sh == ⟨false, .exact, .exact, .exact, {}, false⟩
    coreShapesAt := [(canaryInst, 0)], submittedCoreAt := [(largeInst, 1)],
    circuitsAt := [(canaryInst, 0)], roomyAt := [(canaryInst, 0)],
    roomyShapes := fun sh => sh.balanced }

/-- **The hybrid evaluation tier.** On the scan-threshold probe submission (ForShor's default) and on
the own-rule probe submission (thresholds where the policy's width rule first shrinks each table, so the
bands engage inside the small reference instances). -/
def hybridTier (s : ShorPolicySubmission) (ref : Doc) (submitted : Shape) : ExceptT String IO (List Item) := do
  let mut out := []
  for (label, probe?, plan) in [("scan-threshold probe", probeSubmission s, scanPlan),
      ("own-rule probe", probeSubmissionOwnRule s, ownRulePlan)] do
    match probe? with
    | none => throw s!"no {label} submission"
    | some s' => out := out ++ (← tierOn label s' (withDispatchers ref s'.policy) submitted plan)
  return out

end HRSHybrid
end IR
end Shor
