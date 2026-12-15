import ForShor.Extensions.HRSHybrid.ShaveTemplates
import ForShor.Extensions.HRSHybrid.ShaveTreeTemplates
import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid
import ForShor.Extensions.HRSHybrid.ShaveTests
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCertificate
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCoherentPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShaveMeasuredPeak
import ForShor.Extensions.HRSHybrid.Proofs.ShavePrinted
import ForShor.Extensions.HRSHybrid.Verify
import Hybrid.AFProvider
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.Emit.Tests.Common

/-!
# The AF hybrid templates against the AF provider

At ForShor's reference instance (`a = 2`, `N = 15`), on the reference layout of the ancilla-free
lowerer (`refContextL (ofPolicyShaved P)`), with Karatsuba and Toom-3 policies:
- `shave_hybrid_core` = `(Hybrid.AFProvider.afProvider L ctx).coreFor ctx`, at three multipliers;
- `shave_shor_hybrid` = `Hybrid.coherentCircuit` of those cores, with the exponent IQFT through the AF
  lowerer.

Both are compared gate by gate (`lowGateAgrees`).
-/

namespace Shor.IR.HRSHybrid.ShaveTreeTests

open Hybrid Reflect ArithmeticAQFT Shor.Emit.Tests

def afL (P : ShorLoweringPolicy) (t : ShorLoweringTree) : PhaseProductLowerer := PhaseProductLowerer.ofTreeShaved P t

def afCore (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctx : ArithmeticContext) : Except String LowGate :=
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    .ok ((Hybrid.AFProvider.afProvider (afL P t) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩)
  else .error "step 3 layout"

def coreEnvAF (P : ShorLoweringPolicy) (_t : ShorLoweringTree) (ctx : ArithmeticContext) : Env :=
  { w := fun nm =>
      if nm == "c" then some ctx.c else if nm == "N" then some ctx.N
      else if nm == "d" then some ctx.data.width else if nm == "w" then some ctx.work.width else none
    a := fun _ => none
    r := fun nm =>
      if nm == "ctrl" then some (single ctx.ctrl) else if nm == "data" then some ctx.data
      else if nm == "work" then some ctx.work else if nm == "flag" then some (single ctx.flag) else none
    opaqueW := policyOpaqueDispatch P
    coeff := AFIR.coeffDispatch P }

def ctrlOf (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  (PhaseProductLowerer.Reference.allocateReferenceLayout (afL P t) inst m).x.active.qubits.headD 0

def coreAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m c : ℕ) : Bool :=
  let ctx := refContextL (afL P t) inst m c (ctrlOf P t inst m)
  match afCore P t ctx, instantiate (Shave.treeDoc P t false) Shave.coreName (coreEnvAF P t ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

def coherentAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  let Lw := afL P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let xs := Lay.x.active.qubits
  let cores := (List.range xs.length).map fun e =>
    afCore P t (refContextL Lw inst m (inst.a ^ (2 ^ e) % inst.N) (xs.getD e 0))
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
    match instantiate (Shave.treeDoc P t false) Shave.shorName env 4000 with
    | .ok g => lowGateAgrees g real
    | .error _ => false
  else false


def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]
def tK3 : ShorLoweringTree := .node 0 5 ![.bands, .leaf, .node 0 5 ![.leaf, .leaf, .leaf, .leaf, .leaf], .bands, .leaf]

#guard [2, 4, 7].all (coreAgrees smallPolicy tK2 smallInst 0)
#guard [2, 7].all (coreAgrees smallPolicy tLeafy smallInst 0)
#guard [2, 13].all (coreAgrees ShaveTests.k3P tK3 smallInst 0)
#guard coherentAgrees smallPolicy tK2 smallInst 0
#guard coherentAgrees smallPolicy tLeafy smallInst 0
#guard coherentAgrees ShaveTests.k3P tK3 smallInst 0
#guard coherentAgrees smallPolicy .bands smallInst 0

-- negative controls: the tree is routed (the tree core is not the policy core, and the tree doc is not the policy doc)
#guard
  let ctx := refContextL (afL smallPolicy tLeafy) smallInst 0 2 (ctrlOf smallPolicy tLeafy smallInst 0)
  match ShaveTests.afCore smallPolicy ctx, instantiate (Shave.treeDoc smallPolicy tLeafy false) Shave.coreName
      (coreEnvAF smallPolicy tLeafy ctx) 4000 with
  | .ok real, .ok g => !lowGateAgrees g real
  | _, _ => false
#guard
  let ctx := refContextL (afL smallPolicy tLeafy) smallInst 0 2 (ctrlOf smallPolicy tLeafy smallInst 0)
  match afCore smallPolicy tLeafy ctx, instantiate (Shave.doc smallPolicy false) Shave.coreName
      (coreEnvAF smallPolicy tLeafy ctx) 4000 with
  | .ok real, .ok g => !lowGateAgrees g real
  | _, _ => false

-- the printed core is the statement module's `afTreeCoreAt`
#guard
  let ctx := refContextL (afL smallPolicy tK2) smallInst 0 2 (ctrlOf smallPolicy tK2 smallInst 0)
  match afCore smallPolicy tK2 ctx with
  | .ok real => lowGateAgrees (ShaveCert.afTreeCoreAt smallPolicy tK2 smallInst 0 2 (ctrlOf smallPolicy tK2 smallInst 0)) real
  | .error _ => false

/-! The measured schedule with `shave_hybrid_round` against `Hybrid.measuredCircuit` of the AF cores
(control: the lowerer's reference control, one recycled qubit). -/

def measuredAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  let Lw := afL P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := Reference.referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  let mult (j : ℕ) := inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N
  let cores := (List.range rounds).map fun j => afCore P t (refContextL Lw inst m (mult j) ctrl)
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
    let mul ← instantiate (Shave.treeDoc P t true) Shave.roundName (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H ctrl)) (.seq (.unitary mul)
      (.seq (.ffPhase ctrl j) (.seq (.unitary (.H ctrl)) (.measureReset ctrl))))))
  match run with
  | .ok r => agreesM (.seq (.unitary init) r) real
  | .error _ => false

#guard measuredAgrees smallPolicy tK2 smallInst 0
#guard measuredAgrees smallPolicy tLeafy smallInst 0
#guard measuredAgrees ShaveTests.k3P tK3 smallInst 0

/-! The printed keys and names -/

open Lean in
def fbOf (sc : Bool) : Json := Shave.fullBoardJson (ShorTreeSubmission.ofPolicy PolicySubmission.Policies.AfPp2048.policy) sc .rossSelinger

#guard ((fbOf false).getObjValAs? String "entry").toOption == some Shave.shorName
#guard ((fbOf true).getObjValAs? String "entry").toOption == some Shave.roundName
#guard [false, true].all fun sc =>
  match (fbOf sc).getObjVal? "qubit_label" with
  | .ok l => (l.getObjValAs? ℕ "lean_qubits").toOption == some (if sc then 4399 else 8495) &&
      ((l.getObjValAs? String "qubits_status").toOption.getD "").startsWith "Lean-certified"
  | .error _ => false
#guard [false, true].all fun sc => (((fbOf sc).getObjValAs? String "certificate_status").toOption.getD "").startsWith "proved ("

open Lean Elab Command in
run_cmd do
  let names := ["Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_measured_peak2048",
    "Shor.IR.HRSHybrid.ShaveCert.afTreeHybrid_coherent_peak2048_printed",
    (Shave.treeCertificateFor false).1, (Shave.treeCertificateFor true).1,
    "Shor.IR.HRSHybrid.ShaveCert.afTreeCoherentHybrid", "Shor.IR.HRSHybrid.ShaveCert.afTreeMeasuredHybrid"]
  for n in names do
    unless (← getEnv).contains n.toName do throwError s!"printed name {n} is not a declaration"

end Shor.IR.HRSHybrid.ShaveTreeTests
