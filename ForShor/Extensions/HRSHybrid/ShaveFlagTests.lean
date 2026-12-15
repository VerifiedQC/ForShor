import ForShor.Extensions.HRSHybrid.ShaveFlagTemplates
import ForShor.Extensions.HRSHybrid.ShaveFlag
import ForShor.Extensions.HRSHybrid.Proofs.ShaveFlag
import ForShor.Extensions.HRSHybrid.ShaveTests
import ForShor.Extensions.HRSHybrid.ShaveTreeTests

/-!
# The AF flag-carry hybrid templates against the AF provider's `coreForFlag`

At ForShor's reference instance (`a = 2`, `N = 15`), on the reference layout of the ancilla-free lowerer, with
Karatsuba and Toom-3 policies and three trees, every comparison gate by gate (`lowGateAgrees` / `agreesM`):

- `shave_hybrid_core` of `docFlag` = `(afProvider L ctx).coreForFlag ctx` (policy lowerer; and of `treeDocFlag`
  through the tree lowerer), at several multipliers;
- `shave_shor_hybrid` = `Hybrid.coherentCircuit` of those cores, the exponent IQFT through the AF lowerer;
- `shave_hybrid_round` = `Hybrid.measuredCircuit` of those cores;
- the oracle cores are the statement module's (`afFlagCoreAt`, `afTreeFlagCoreAt`).

Negative controls: the flag core is not the borrowed-helper core (as circuits and as printed templates, both
directions); the P3 sign mutant (`−2N/2^(d+1)`, the borrowed-helper sign) fails; the template surgery touched Step 3
only. Printed keys and names exist.
-/

namespace Shor.IR.HRSHybrid.ShaveFlagTests

open Hybrid Reflect ArithmeticAQFT Shor.Emit.Tests

def afL (P : ShorLoweringPolicy) : PhaseProductLowerer := PhaseProductLowerer.ofPolicyShaved P

/-- The oracle: the AF provider's flag core through any lowerer. -/
def afFlagCore (Lw : PhaseProductLowerer) (ctx : ArithmeticContext) : Except String LowGate :=
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    .ok ((Hybrid.AFProvider.afProvider Lw ctx).coreForFlag ctx ⟨hs.1, hs.2.1, hs.2.2⟩)
  else .error "step 3 layout"

def coreAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c : ℕ) (d : Doc) : Bool :=
  let ctx := refContextL (afL P) inst m c (ShaveTests.ctrlOf P inst m)
  match afFlagCore (afL P) ctx, instantiate d Shave.coreName (ShaveTests.coreEnvAF P ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

def treeCoreAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m c : ℕ)
    (d : Doc) : Bool :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let ctx := refContextL Lw inst m c (ShaveTreeTests.ctrlOf P t inst m)
  match afFlagCore Lw ctx, instantiate d Shave.coreName (ShaveTreeTests.coreEnvAF P t ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

/-- The coherent circuit through `Lw` against document `d`. -/
def coherentAgrees (Lw : PhaseProductLowerer) (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)
    (d : Doc) : Bool :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let xs := Lay.x.active.qubits
  let cores := (List.range xs.length).map fun e =>
    afFlagCore Lw (refContextL Lw inst m (inst.a ^ (2 ^ e) % inst.N) (xs.getD e 0))
  if cores.any (fun c => c.toOption.isNone) then false else
  if hq : (Lw.qftWorkspaceNeed Lay.x.width).1 + (Lw.qftWorkspaceNeed Lay.x.width).2 ≤ Lay.x.capacity then
    let real := coherentCircuit Lay.x.active Lay.data.active
      (fun e _ => ((cores.getD e (.error "")).toOption).getD .id) (LowGate.adj (Lw.lowerQFT Lay.x ⟨hq⟩))
    let env : Env :=
      { w := fun nm =>
          if nm == "a" then some inst.a else if nm == "N" then some inst.N
          else if nm == "xW" then some Lay.x.width else if nm == "yW" then some Lay.data.width
          else if nm == "workW" then some Lay.work.width else none
        a := fun _ => none
        r := fun nm => if nm == "x" then some Lay.x else if nm == "y" then some Lay.data
          else if nm == "work" then some Lay.work else if nm == "flag" then some (single Lay.flag) else none
        opaqueW := policyOpaqueDispatch P
        coeff := AFIR.coeffDispatch P }
    match instantiate d Shave.shorName env 4000 with
    | .ok g => lowGateAgrees g real
    | .error _ => false
  else false

/-- The measured circuit through `Lw` against document `d`. -/
def measuredAgrees (Lw : PhaseProductLowerer) (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)
    (d : Doc) : Bool :=
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := Reference.referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  let mult (j : ℕ) := inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N
  let cores := (List.range rounds).map fun j => afFlagCore Lw (refContextL Lw inst m (mult j) ctrl)
  if cores.any (fun c => c.toOption.isNone) then false else
  let real := measuredCircuit Lay.data.active (fun j => ((cores.getD j (.error "")).toOption).getD .id) ctrl rounds
  let env : Env :=
    { w := fun nm =>
        if nm == "a" then some inst.a else if nm == "N" then some inst.N
        else if nm == "rounds" then some rounds else if nm == "yW" then some Lay.data.width
        else if nm == "workW" then some Lay.work.width else none
      a := fun _ => none
      r := fun nm => if nm == "ctrl" then some (single ctrl) else if nm == "y" then some Lay.data
        else if nm == "work" then some Lay.work else if nm == "flag" then some (single Lay.flag) else none
      opaqueW := policyOpaqueDispatch P
      coeff := AFIR.coeffDispatch P }
  let init := Lay.data.active.qubits.head?.elim LowGate.id LowGate.X
  let run := (List.range rounds).foldlM (init := MLowGate.unitary .id) fun acc j => do
    let mul ← instantiate d Shave.roundName (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H ctrl)) (.seq (.unitary mul)
      (.seq (.ffPhase ctrl j) (.seq (.unitary (.H ctrl)) (.measureReset ctrl))))))
  match run with
  | .ok r => agreesM (.seq (.unitary init) r) real
  | .error _ => false

open ShaveTests (k3P)
open ShaveTreeTests (tK2 tLeafy tK3)

/-! ## Policy lowerer -/

#guard [2, 4, 7].all fun c => coreAgrees smallPolicy smallInst 0 c (Shave.docFlag smallPolicy false)
#guard [2, 13].all fun c => coreAgrees k3P smallInst 0 c (Shave.docFlag k3P false)
#guard coherentAgrees (afL smallPolicy) smallPolicy smallInst 0 (Shave.docFlag smallPolicy false)
#guard coherentAgrees (afL k3P) k3P smallInst 0 (Shave.docFlag k3P false)
#guard measuredAgrees (afL smallPolicy) smallPolicy smallInst 0 (Shave.docFlag smallPolicy true)
#guard measuredAgrees (afL k3P) k3P smallInst 0 (Shave.docFlag k3P true)

-- the oracle core is the statement module's `afFlagCoreAt`
#guard [2, 7].all fun c =>
  let ctx := refContextL (afL smallPolicy) smallInst 0 c (ShaveTests.ctrlOf smallPolicy smallInst 0)
  match afFlagCore (afL smallPolicy) ctx with
  | .ok real => lowGateAgrees
      (ShaveCert.afFlagCoreAt smallPolicy smallInst 0 c (ShaveTests.ctrlOf smallPolicy smallInst 0)) real
  | .error _ => false

/-! ## Tree lowerer -/

#guard [2, 4, 7].all fun c => treeCoreAgrees smallPolicy tK2 smallInst 0 c (Shave.treeDocFlag smallPolicy tK2 false)
#guard [2, 7].all fun c => treeCoreAgrees smallPolicy tLeafy smallInst 0 c (Shave.treeDocFlag smallPolicy tLeafy false)
#guard [2, 13].all fun c => treeCoreAgrees k3P tK3 smallInst 0 c (Shave.treeDocFlag k3P tK3 false)
#guard coherentAgrees (PhaseProductLowerer.ofTreeShaved smallPolicy tK2) smallPolicy smallInst 0
  (Shave.treeDocFlag smallPolicy tK2 false)
#guard coherentAgrees (PhaseProductLowerer.ofTreeShaved k3P tK3) k3P smallInst 0 (Shave.treeDocFlag k3P tK3 false)
#guard measuredAgrees (PhaseProductLowerer.ofTreeShaved smallPolicy tLeafy) smallPolicy smallInst 0
  (Shave.treeDocFlag smallPolicy tLeafy true)
#guard
  let Lw := PhaseProductLowerer.ofTreeShaved smallPolicy tK2
  let ctx := refContextL Lw smallInst 0 2 (ShaveTreeTests.ctrlOf smallPolicy tK2 smallInst 0)
  match afFlagCore Lw ctx with
  | .ok real => lowGateAgrees
      (ShaveCert.afTreeFlagCoreAt smallPolicy tK2 smallInst 0 2 (ShaveTreeTests.ctrlOf smallPolicy tK2 smallInst 0)) real
  | .error _ => false

/-! ## Negative controls -/

-- the flag core is a different circuit from the borrowed-helper core
#guard
  let ctx := refContextL (afL smallPolicy) smallInst 0 2 (ShaveTests.ctrlOf smallPolicy smallInst 0)
  match afFlagCore (afL smallPolicy) ctx, ShaveTests.afCore smallPolicy ctx with
  | .ok f, .ok b => !lowGateAgrees f b
  | _, _ => false
-- the borrowed-helper document fails against the flag oracle, and the flag document against the borrowed-helper one
#guard !coreAgrees smallPolicy smallInst 0 2 (Shave.doc smallPolicy false)
#guard
  let ctx := refContextL (afL smallPolicy) smallInst 0 2 (ShaveTests.ctrlOf smallPolicy smallInst 0)
  match ShaveTests.afCore smallPolicy ctx,
      instantiate (Shave.docFlag smallPolicy false) Shave.coreName (ShaveTests.coreEnvAF smallPolicy ctx) 4000 with
  | .ok real, .ok g => !lowGateAgrees g real
  | _, _ => false
-- the tree flag document is routed through the tree (it is not the policy flag document)
#guard !treeCoreAgrees smallPolicy tLeafy smallInst 0 2 (Shave.docFlag smallPolicy false)

partial def rewriteNode (f : Node → Option Node) (nd : Node) : Node :=
  match f nd with
  | some n' => n'
  | none =>
    match nd with
    | .seq b => .seq (b.map (rewriteNode f))
    | .adj b => .adj (rewriteNode f b)
    | .cond g a b => .cond g (rewriteNode f a) (rewriteNode f b)
    | .loop v lo hi b => .loop v lo hi (rewriteNode f b)
    | n => n

/-- The P3 sign mutant: the flag Step 3's `+2N/2^(d+1)` turned into the borrowed-helper `−2N/2^(d+1)`. -/
def m13 : Node → Node := rewriteNode fun
  | .call t w [.ratio (.mul (.lit 2) (.var "N")) den] r =>
      some (.call t w [.neg (.ratio (.mul (.lit 2) (.var "N")) den)] r)
  | _ => none

def mutate (f : Node → Node) (d : Doc) : Doc :=
  { d with templates := d.templates.map fun t => if t.name == Shave.coreName then { t with body := f t.body } else t }

#guard !coreAgrees smallPolicy smallInst 0 2 (mutate m13 (Shave.docFlag smallPolicy false))
#guard coreAgrees smallPolicy smallInst 0 2 (mutate id (Shave.docFlag smallPolicy false))

-- the surgery replaced Step 3 and nothing else
#guard match Shave.coreTemplate.body, Shave.coreFlagTemplate.body with
  | .seq [a1, a2, a3, a4, a5], .seq [b1, b2, b3, b4, b5] =>
      a1 == b1 && a2 == b2 && a4 == b4 && a5 == b5 && !(a3 == b3) && b3 == Shave.step3FlagNode
  | _, _ => false
#guard (Shave.flagTemplates.map (·.name)) == (Shave.templates.map (·.name))

/-! ## Printed keys and names -/

open Lean in
def docOf (sc : Bool) : Json := Shave.flagDocumentJson smallPolicy 6 sc .rossSelinger

open Lean in
def fbOf (sc : Bool) : Json :=
  Shave.treeFullBoardJsonFlag (ShorTreeSubmission.ofPolicy PolicySubmission.Policies.AfPp2048.policy) sc .rossSelinger

#guard [false, true].all fun sc => [docOf sc, fbOf sc].all fun j =>
  (j.getObjValAs? String "submitted_hybrid_step3").toOption == some "flag_carry" &&
  (match j.getObjVal? "qubit_label" with
    | .ok l => (l.getObjValAs? ℕ "lean_qubits").toOption == some (if sc then 4399 else 8495) &&
        ((l.getObjValAs? String "qubits_status").toOption.getD "").startsWith "Lean-certified"
    | .error _ => false) &&
  ((j.getObjValAs? String "certificate_status").toOption.getD "").startsWith "proved ("
#guard [false, true].all fun sc => ((docOf sc).getObjValAs? String "certificate").toOption ==
  some (Shave.flagCertificateFor false sc).1
#guard (match (Shave.flagDocumentJson smallPolicy 6 true .mixedFallback).getObjVal?
    "qubit_label" with
  | .ok l => (l.getObjValAs? ℕ "qubits").toOption == some 4400
  | .error _ => false)

open Lean Elab Command in
run_cmd do
  let names := ["Shor.IR.HRSHybrid.ShaveCert.afFlagHybrid_measured_peak2048",
    "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagHybrid_measured_peak2048",
    "Shor.IR.HRSHybrid.ShaveCert.afFlagHybrid_coherent_peak2048_printed",
    "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagHybrid_coherent_peak2048_printed",
    (Shave.flagCertificateFor false false).1, (Shave.flagCertificateFor false true).1,
    (Shave.flagCertificateFor true false).1, (Shave.flagCertificateFor true true).1,
    "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagCoherentHybrid", "Shor.IR.HRSHybrid.ShaveCert.afTreeFlagMeasuredHybrid"]
  for n in names do
    unless (← getEnv).contains n.toName do throwError s!"printed name {n} is not a declaration"

end Shor.IR.HRSHybrid.ShaveFlagTests
