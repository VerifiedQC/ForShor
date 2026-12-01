import ForShor.Extensions.HRSHybrid.Templates
import ApproxPolicyCore
import ApproxQFT.Construction.CooleyTukey
import ApproxQFT.Construction.TablePhase
import ApproxQFT.Construction.Truncated
import ApproxQFT.Integration.ArithmeticContext
import ApproxQFT.Plan
import CoherentHybrid
import ComparatorApproxCore
import Hybrid.Admission
import Hybrid.BalancedMiddle
import Hybrid.ComparatorApprox
import Hybrid.ConstantPhase
import Hybrid.Construction
import Hybrid.FourierTranslate
import Hybrid.Layout
import Hybrid.PolicyMiddle
import Hybrid.PolicyPools
import Hybrid.PolicyRoot
import Hybrid.PolicyRootSupport
import Hybrid.QuantumSandwich
import Hybrid.Retained
import Hybrid.ScaledFourier
import Hybrid.ScaledQFT
import Hybrid.SiteProvider
import Hybrid.SplitTransfer
import Hybrid.Step3
import Hybrid.Step3Flag
import Hybrid.TwoSlot
import HybridCensus
import HybridCensus2048
import HybridCore
import LowRounds
import LowTelescope
import MeasuredHybrid
import PolicyCore
import PolicyHybridCore
import ProviderCmpApprox
import ProviderInstances
import ProviderStep3Flag
import ForShor.ShorVerification.Implementation.Lowerer.QFT

/-!
# The census of the emitted hybrid templates

A symbolic walk of a hybrid entry template at concrete widths, in execution order: every call to a
reference template (`qft`, `phase_product`, `cphase_product`, their balanced forms) and to the hybrid's
transform templates (`scaled_qft`, `approx_qft`, `leading_qft`) is a **site** (template, widths, cutoff,
executed direction); a `phase_gradient` call and every op is skeleton. The walk descends only into the
hybrid's own `hybrid_core`; it never unrolls a site, so it costs the same at `n = 2048` as at `n = 4`.
Widths follow ForShor's IR convention, the one `Hybrid.slotWidths` states: a transform is `(|r|, 0)`,
a product its call's first two width arguments, the grown widths `(|x| + 1, |z| + 1)`.

`hybridRowsCheck` compares the walked site sequence, position by position, with the hybrid's closed form
`Hybrid.hybridRows lab d w 0` (lemma 15d, `siteList_rows`), and the skeleton with
`census_coreSkeleton`'s `{h := 2w, x := 5, phase := 2(d+2), cnot := 2, toffoli := 2}`. The sampled check
against the hybrid's `siteList` of a real context (slot, template, widths **and** direction) is in
`Verify.lean`.

Angles and registers are not evaluated. A width that depends on an opaque function the walk does not
evaluate (`modpow`, `step5Const`: multipliers only) is unknown; an unknown width at a guard, a loop bound
or a site is an error, never a default.
-/

namespace Shor
namespace IR
namespace HRSHybrid

/-- One site of the walk. -/
structure SiteCall where
  template : String
  xw : ℕ
  zw : ℕ
  cutoff : Option ℕ
  adjoint : Bool
  deriving BEq, Repr

/-- The walk's result: sites in execution order, op counts, `phase_gradient` call widths. -/
structure Walk where
  sites : List SiteCall := []
  ops : List (String × ℕ) := []
  gradients : List ℕ := []
  deriving Repr

def addOp (ops : List (String × ℕ)) (name : String) (k : ℕ) : List (String × ℕ) :=
  match ops.find? (·.1 == name) with
  | some _ => ops.map fun p => if p.1 == name then (p.1, p.2 + k) else p
  | none => ops ++ [(name, k)]

def Walk.append (a b : Walk) : Walk :=
  { sites := a.sites ++ b.sites, ops := b.ops.foldl (fun acc p => addOp acc p.1 p.2) a.ops,
    gradients := a.gradients ++ b.gradients }

def Walk.adj (a : Walk) : Walk :=
  { a with sites := a.sites.reverse.map fun s => { s with adjoint := !s.adjoint } }

def Walk.opCount (a : Walk) (name : String) : ℕ := ((a.ops.find? (·.1 == name)).map (·.2)).getD 0

/-- Reference and transform templates: the sites. -/
def productTemplates : List String :=
  ["phase_product", "cphase_product", IR.Balanced.balancedName false, IR.Balanced.balancedName true]

def transformTemplates : List String := ["qft", scaledName, approxName, leadingName, classicName]

/-- Width evaluation with unknowns (`none`), the opaque functions a census needs evaluated. The QFT
workspace is the lowerer's (`PhaseProductLowerer.qftWorkspaceNeed`), so the census walks the same
templates for a band policy and for a tree. -/
partial def evalWOptL (L : PhaseProductLowerer) (env : String → Option ℕ) : WExpr → Option ℕ
  | .var name => env name
  | .lit k => some k
  | .add a b => return (← evalWOptL L env a) + (← evalWOptL L env b)
  | .sub a b => return (← evalWOptL L env a) - (← evalWOptL L env b)
  | .mul a b => return (← evalWOptL L env a) * (← evalWOptL L env b)
  | .div a b => return (← evalWOptL L env a) / (← evalWOptL L env b)
  | .max a b => return Nat.max (← evalWOptL L env a) (← evalWOptL L env b)
  | .min a b => return Nat.min (← evalWOptL L env a) (← evalWOptL L env b)
  | .opaque "pow" [b, e] => return (← evalWOptL L env b) ^ (← evalWOptL L env e)
  | .opaque "mod" [a, b] => return (← evalWOptL L env a) % (← evalWOptL L env b)
  | .opaque "qftXWork" [a] => return (L.qftWorkspaceNeed (← evalWOptL L env a)).1
  | .opaque "qftZWork" [a] => return (L.qftWorkspaceNeed (← evalWOptL L env a)).2
  | .opaque _ _ => none

def known (what : String) : Option ℕ → Except String ℕ
  | some k => .ok k
  | none => .error s!"census walk: {what} is not known at the census widths"

def evalGuardL (L : PhaseProductLowerer) (env : String → Option ℕ) : Prop' → Except String Bool
  | .lt x y => do
      let a ← known "guard" (evalWOptL L env x)
      let b ← known "guard" (evalWOptL L env y)
      pure (decide (a < b))
  | .le x y => do
      let a ← known "guard" (evalWOptL L env x)
      let b ← known "guard" (evalWOptL L env y)
      pure (decide (a ≤ b))
  | .eq x y => do
      let a ← known "guard" (evalWOptL L env x)
      let b ← known "guard" (evalWOptL L env y)
      pure (decide (a = b))
  | .testBit x y => do
      let a ← known "guard" (evalWOptL L env x)
      let b ← known "guard" (evalWOptL L env y)
      pure (Nat.testBit a b)

/-- Walk `node` of `d` in execution order. `fuel` bounds the descent into hybrid templates. -/
partial def walkL (L : PhaseProductLowerer) (d : Doc) (fuel : ℕ) (env : String → Option ℕ) :
    Node → Except String Walk
  | .op name _ _ _ _ => .ok (if name == "id" then {} else { ops := [(name, 1)] })
  | .seq body => body.foldlM (fun acc nd => return acc.append (← walkL L d fuel env nd)) {}
  | .adj body => return (← walkL L d fuel env body).adj
  | .cond g a b => do
      let t ← evalGuardL L env g
      walkL L d fuel env (if t then a else b)
  | .loop var lo hi body => do
      let l ← known "loop bound" (evalWOptL L env lo)
      let h ← known "loop bound" (evalWOptL L env hi)
      (List.range (h - l)).foldlM (fun acc i => do
        let env' := fun nm => if nm == var then some (l + i) else env nm
        return acc.append (← walkL L d fuel env' body)) {}
  | .call t wArgs _ _ => do
      let ev := evalWOptL L env
      if productTemplates.contains t then
        let xw ← known s!"{t} width" (ev (wArgs.getD 0 (.lit 0)))
        let zw ← known s!"{t} width" (ev (wArgs.getD 1 (.lit 0)))
        return { sites := [⟨t, xw, zw, none, false⟩] }
      else if transformTemplates.contains t then
        let w ← known s!"{t} width" (ev (wArgs.getD 0 (.lit 0)))
        let cut ← if t == approxName || t == leadingName || t == classicName then
            some <$> known s!"{t} cutoff" (ev (wArgs.getD 1 (.lit 0))) else pure none
        return { sites := [⟨t, w, 0, cut, false⟩] }
      else if t == gradientName then
        let k ← known "phase_gradient width" (ev (wArgs.getD 0 (.lit 0)))
        return { ops := [("Phase", k)], gradients := [k] }
      else
        if fuel = 0 then throw s!"census walk: fuel exhausted at {t}"
        match d.templates.find? (·.name == t) with
        | none => throw s!"census walk: unknown template {t}"
        | some tpl =>
            let vals := wArgs.map ev
            let env' := fun nm => ((tpl.wParams.zip vals).lookup nm).join
            walkL L d (fuel - 1) env' tpl.body

/-- `evalWOptL` at a band policy. -/
def evalWOpt (P : ShorLoweringPolicy) (env : String → Option ℕ) : WExpr → Option ℕ :=
  evalWOptL (PhaseProductLowerer.ofPolicy P) env

/-- `evalGuardL` at a band policy. -/
def evalGuard (P : ShorLoweringPolicy) (env : String → Option ℕ) : Prop' → Except String Bool :=
  evalGuardL (PhaseProductLowerer.ofPolicy P) env

/-- `walkL` at a band policy. -/
def walk (P : ShorLoweringPolicy) (d : Doc) (fuel : ℕ) (env : String → Option ℕ) :
    Node → Except String Walk :=
  walkL (PhaseProductLowerer.ofPolicy P) d fuel env

/-! ## The labels of the hybrid's site list -/

/-- ForShor IR template name and cutoff of a hybrid `Hybrid.Template` label. -/
def templateKey : Hybrid.Template → String × Option ℕ
  | .qft => ("qft", none)
  | .scaledQft => (scaledName, none)
  | .approxQft t => (approxName, some t)
  | .leadingQft t => (leadingName, some t)
  | .classicQft m => (classicName, some m)
  | .phaseProduct => ("phase_product", none)
  | .cphaseProduct => ("cphase_product", none)
  | .balancedPhaseProduct => (IR.Balanced.balancedName false, none)
  | .balancedCPhaseProduct => (IR.Balanced.balancedName true, none)

def QftChoice.template : QftChoice → Hybrid.Template
  | .exact => .qft
  | .approx t => .approxQft t
  | .leading t => .leadingQft t
  | .classic m => .classicQft m

/-- The hybrid's labels of a shape: `Hybrid.policyLabels` / `Hybrid.balancedLabels`, the family slots
replaced by `Hybrid.labelsWithQFT`, the comparator's `a = 1` members by `Hybrid.labelsWithCmp`
(`cmpLowM`, the `a = −M` member, keeps `scaledQft`). -/
def Shape.labels (shape : Shape) : Hybrid.Slot → Hybrid.Template :=
  Hybrid.labelsWithCmp
    (Hybrid.labelsWithQFT (if shape.balanced then Hybrid.balancedLabels else Hybrid.policyLabels)
      shape.q1.template shape.q2.template shape.q5.template)
    (memberChoice shape.cmp.wide).template (memberChoice shape.cmp.carry).template
    (memberChoice shape.cmp.accum).template (memberChoice shape.cmp.low).template

def slotName : Hybrid.Slot → String
  | .load => "load" | .qft1 => "qft1" | .qft2 => "qft2" | .subtract => "subtract"
  | .cmpWide => "cmpWide" | .cmpCarry => "cmpCarry" | .site3 => "site3" | .cmpAccum => "cmpAccum"
  | .site4Low => "site4Low" | .cmpLowM => "cmpLowM" | .cmpLow => "cmpLow"
  | .site4High => "site4High" | .unload => "unload" | .qft5 => "qft5"

/-- The QFT family of a transform slot; the products' step role. -/
def slotFamily : Hybrid.Slot → String
  | .qft1 | .qft5 => "work"
  | .qft2 => "data"
  | .cmpWide | .cmpCarry | .cmpAccum | .cmpLow | .cmpLowM => "comparator"
  | .load => "root R1" | .subtract => "root R2" | .unload => "root R5"
  | .site3 => "direct P3" | .site4Low => "direct P4a/P4b" | .site4High => "direct P4c"

def slotStep : Hybrid.Slot → ℕ
  | .load | .qft1 => 1
  | .qft2 | .subtract => 2
  | .cmpWide | .cmpCarry | .site3 => 3
  | .cmpAccum | .site4Low | .cmpLowM | .cmpLow | .site4High => 4
  | .unload | .qft5 => 5

/-- The census key of a walked site. -/
def SiteCall.key (s : SiteCall) : String × Option ℕ × ℕ × ℕ := (s.template, s.cutoff, s.xw, s.zw)

/-- The census key of a hybrid row. -/
def rowKey (r : Hybrid.Slot × Hybrid.Template × ℕ × ℕ) : String × Option ℕ × ℕ × ℕ :=
  ((templateKey r.2.1).1, (templateKey r.2.1).2, r.2.2.1, r.2.2.2)

/-- The environment of a core walk at widths `(d, w)` and pools `(pX, pZ)`; `c` is unknown. -/
def coreWalkEnv (N d w pX pZ : ℕ) : String → Option ℕ := fun nm =>
  if nm == "N" then some N else if nm == "d" then some d else if nm == "w" then some w
  else if nm == "pX" then some pX else if nm == "pZ" then some pZ else none

/-- Walk one `hybrid_core` of `shape` at `(d, w)`. -/
def walkCoreL (L : PhaseProductLowerer) (shape : Shape) (N d w pX pZ : ℕ) : Except String Walk :=
  let doc := HRSHybrid.doc shape true
  walkL L doc 4 (coreWalkEnv N d w pX pZ) (coreTemplate shape).body

/-- **Census agreement with the hybrid's closed form.** The walked sites are, position by position,
`Hybrid.hybridRows shape.labels d w 0`; the skeleton is `census_coreSkeleton`'s; every product
carries its two pool moves (`zeroExtend`, `zeroDealloc` per operand). Returns the rows. -/
def hybridRowsCheckL (L : PhaseProductLowerer) (shape : Shape) (N d w pX pZ : ℕ) :
    Except String (List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ) × Walk) := do
  let wk ← walkCoreL L shape N d w pX pZ
  let rows := if shape.step3Flag then Hybrid.hybridRowsFlag shape.labels d w 0
    else Hybrid.hybridRows shape.labels d w 0
  if wk.sites.length != rows.length then
    throw s!"census: {wk.sites.length} walked sites, {rows.length} rows in Hybrid.hybridRows"
  for (s, r) in wk.sites.zip rows do
    if s.key != rowKey r then
      throw s!"census: walked site {repr s.key} disagrees with Hybrid.hybridRows row \
        {slotName r.1} {repr (rowKey r)}"
  let products := (wk.sites.filter fun s => productTemplates.contains s.template).length
  let expect : List (String × ℕ) :=
    if shape.step3Flag then
      -- `census_coreSkeletonFlag`: one Step 3 gradient, no CNOT
      [("H", 2 * w), ("X", 5), ("Phase", d + 2), ("Toffoli", 2),
        ("zeroExtend", 2 * products), ("zeroDealloc", 2 * products)]
    else
    [("H", 2 * w), ("X", 5), ("Phase", 2 * (d + 2)), ("CNOT", 2), ("Toffoli", 2),
      ("zeroExtend", 2 * products), ("zeroDealloc", 2 * products)]
  for (nm, k) in expect do
    if wk.opCount nm != k then
      throw s!"census: skeleton {nm} = {wk.opCount nm}, expected {k}"
  if wk.ops.any (fun p => !(expect.map Prod.fst).contains p.1) then
    throw s!"census: unexpected ops {repr wk.ops}"
  if wk.gradients != (if shape.step3Flag then [d + 2] else [d + 2, d + 2]) then
    throw s!"census: phase gradients {repr wk.gradients}"
  return (rows, wk)

/-- `walkCoreL` at a band policy. -/
def walkCore (P : ShorLoweringPolicy) (shape : Shape) (N d w pX pZ : ℕ) : Except String Walk :=
  walkCoreL (PhaseProductLowerer.ofPolicy P) shape N d w pX pZ

/-- `hybridRowsCheckL` at a band policy. -/
def hybridRowsCheck (P : ShorLoweringPolicy) (shape : Shape) (N d w pX pZ : ℕ) :
    Except String (List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ) × Walk) :=
  hybridRowsCheckL (PhaseProductLowerer.ofPolicy P) shape N d w pX pZ

/-- Grouped census rows, in order of first occurrence: `(slot, template, cutoff, xw, zw, count)`. -/
def groupedRows (rows : List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ)) :
    List ((Hybrid.Slot × Hybrid.Template × ℕ × ℕ) × ℕ) :=
  Hybrid.tabulate rows

end HRSHybrid
end IR
end Shor
