import ForShor.Extensions.HRSHybrid.ShaveCutTemplates
import ForShor.Extensions.HRSHybrid.ShaveCut
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCut
import ForShor.Extensions.HRSHybrid.ShaveFlagTests

/-!
# The AF cut hybrid templates against `Hybrid.AFCut.afCutCoreFor`

At ForShor's reference instance (`a = 2`, `N = 15`), on the reference layout of the ancilla-free lowerer, gate by
gate: the printed `shave_hybrid_core` of `docCut P a flag` = `afCutCoreFor L a flag ctx s` (policy and tree lowerers,
both Step 3s, three declarations covering every cut kind in every slot); the coherent and measured whole circuits.
Negative controls: the cut document against the uncut oracle and the uncut document against the cut oracle; a cutoff
off by one; the surgery with no cut is the uncut template; the oracle is the statement module's `afCutCoreAtL`.
-/

namespace Shor.IR.HRSHybrid.ShaveCutTests

open Hybrid Reflect ArithmeticAQFT Shor.Emit.Tests Hybrid.AFCut

def afL (P : ShorLoweringPolicy) : PhaseProductLowerer := PhaseProductLowerer.ofPolicyShaved P

def cutCore (Lw : PhaseProductLowerer) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (ctx : ArithmeticContext) :
    Except String LowGate :=
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    .ok (afCutCoreFor Lw a flag ctx ⟨hs.1, hs.2.1, hs.2.2⟩)
  else .error "step 3 layout"

def coreAgrees (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (c : ℕ) (d : Doc) : Bool :=
  let ctx := refContextL (afL P) smallInst 0 c (ShaveTests.ctrlOf P smallInst 0)
  match cutCore (afL P) a flag ctx, instantiate d Shave.coreName (ShaveTests.coreEnvAF P ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

def treeCoreAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (c : ℕ)
    (d : Doc) : Bool :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let ctx := refContextL Lw smallInst 0 c (ShaveTreeTests.ctrlOf P t smallInst 0)
  match cutCore Lw a flag ctx, instantiate d Shave.coreName (ShaveTreeTests.coreEnvAF P t ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

/-- The coherent circuit of the cut cores through `Lw` against document `d`. -/
def coherentAgrees (Lw : PhaseProductLowerer) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (d : Doc) : Bool :=
  let inst := smallInst
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst 0
  let xs := Lay.x.active.qubits
  let cores := (List.range xs.length).map fun e =>
    cutCore Lw a flag (refContextL Lw inst 0 (inst.a ^ (2 ^ e) % inst.N) (xs.getD e 0))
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

/-- The measured circuit of the cut cores through `Lw` against document `d`. -/
def measuredAgrees (Lw : PhaseProductLowerer) (P : ShorLoweringPolicy) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (d : Doc) : Bool :=
  let inst := smallInst
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst 0
  let rounds := Reference.referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst 0
  let mult (j : ℕ) := inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N
  let cores := (List.range rounds).map fun j => cutCore Lw a flag (refContextL Lw inst 0 (mult j) ctrl)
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

/-- Every cut kind in the `work`/`data` slots. -/
def aSlots : _root_.Shor.HybridApproxCT := { t1 := some (.truncated 1), t2 := some (.leadingBit 2), t5 := some (.classic 2) }
/-- Every comparator member cut. -/
def aMembers : _root_.Shor.HybridApproxCT := { wide := some 1, carry := some 2, accum := some 1, low := some 2 }
/-- Everything cut, kinds permuted. -/
def aAll : _root_.Shor.HybridApproxCT :=
  { t1 := some (.classic 3), t2 := some (.truncated 1), t5 := some (.leadingBit 1),
    wide := some 2, carry := some 1, accum := some 2, low := some 1 }

#guard [aSlots, aMembers, aAll].all fun a => [false, true].all fun fl =>
  [2, 7].all fun c => coreAgrees smallPolicy a fl c (Shave.docCut smallPolicy a fl false)
#guard [false, true].all fun fl => [2, 13].all fun c => coreAgrees k3P aAll fl c (Shave.docCut k3P aAll fl false)
#guard [false, true].all fun fl =>
  coherentAgrees (afL smallPolicy) smallPolicy aAll fl (Shave.docCut smallPolicy aAll fl false)
#guard [false, true].all fun fl =>
  measuredAgrees (afL smallPolicy) smallPolicy aAll fl (Shave.docCut smallPolicy aAll fl true)
#guard measuredAgrees (afL k3P) k3P aSlots false (Shave.docCut k3P aSlots false true)

-- trees
#guard [false, true].all fun fl => [2, 7].all fun c =>
  treeCoreAgrees smallPolicy tK2 aAll fl c (Shave.treeDocCut smallPolicy tK2 aAll fl false)
#guard treeCoreAgrees k3P tK3 aMembers true 2 (Shave.treeDocCut k3P tK3 aMembers true false)
#guard coherentAgrees (PhaseProductLowerer.ofTreeShaved smallPolicy tLeafy) smallPolicy aAll true
  (Shave.treeDocCut smallPolicy tLeafy aAll true false)
#guard measuredAgrees (PhaseProductLowerer.ofTreeShaved smallPolicy tK2) smallPolicy aSlots false
  (Shave.treeDocCut smallPolicy tK2 aSlots false true)

-- the oracle is the statement module's `afCutCoreAtL`
#guard [false, true].all fun fl =>
  let ctx := refContextL (afL smallPolicy) smallInst 0 2 (ShaveTests.ctrlOf smallPolicy smallInst 0)
  match cutCore (afL smallPolicy) aAll fl ctx with
  | .ok real => lowGateAgrees
      (ShaveCert.afCutCoreAtL (afL smallPolicy) aAll fl smallInst 0 2 (ShaveTests.ctrlOf smallPolicy smallInst 0)) real
  | .error _ => false

/-! ## Negative controls -/

-- the cuts are real: the cut core is not the uncut one, and the documents fail against the other oracle
#guard [aSlots, aMembers, aAll].all fun a => [false, true].all fun fl =>
  let ctx := refContextL (afL smallPolicy) smallInst 0 2 (ShaveTests.ctrlOf smallPolicy smallInst 0)
  match cutCore (afL smallPolicy) a fl ctx, cutCore (afL smallPolicy) {} fl ctx with
  | .ok c, .ok u => !lowGateAgrees c u
  | _, _ => false
#guard [aSlots, aMembers, aAll].all fun a => !coreAgrees smallPolicy a false 2 (Shave.doc smallPolicy false)
#guard [aSlots, aMembers, aAll].all fun a => !coreAgrees smallPolicy {} false 2 (Shave.docCut smallPolicy a false false)
-- a cutoff off by one fails
#guard !coreAgrees smallPolicy aAll false 2 (Shave.docCut smallPolicy { aAll with wide := some 3 } false false)
#guard !coreAgrees smallPolicy aAll false 2 (Shave.docCut smallPolicy { aAll with t2 := some (.truncated 2) } false false)
#guard !coreAgrees smallPolicy aSlots false 2 (Shave.docCut smallPolicy { aSlots with t5 := some (.leadingBit 2) } false false)
-- no cut: the surgery is the identity, and the uncut documents are reproduced
#guard (Shave.cutCoreTemplate {} false).body == Shave.coreTemplate.body
#guard (Shave.cutCoreTemplate {} true).body == Shave.coreFlagTemplate.body
#guard coreAgrees smallPolicy {} true 2 (Shave.docFlag smallPolicy false)
-- the `a = −M` member is never touched
#guard [aSlots, aMembers, aAll].all fun a => [false, true].all fun fl =>
  ((toString (repr (Shave.cutCoreTemplate a fl).body)).splitOn Shave.ctScaledName).length ==
    ((toString (repr Shave.coreTemplate.body)).splitOn Shave.ctScaledName).length

/-! ## Printed keys and names -/

open Lean in
def docOf (sc fl : Bool) : Json := Shave.cutDocumentJson smallPolicy 6 aAll fl sc .rossSelinger

#guard [false, true].all fun sc => [false, true].all fun fl =>
  let j := docOf sc fl
  (j.getObjVal? "submitted_hybrid_approx_ct").toOption.isSome &&
  (j.getObjVal? "cut_ledger").toOption.isSome &&
  ((j.getObjValAs? String "submitted_hybrid_step3").toOption == if fl then some "flag_carry" else none) &&
  (match j.getObjVal? "qubit_label" with
    | .ok l => (l.getObjValAs? ℕ "lean_qubits").toOption == some (if sc then 4399 else 8495)
    | .error _ => false) &&
  ((j.getObjValAs? String "certificate").toOption == some (Shave.cutCertificateFor false sc).1)

open Lean Elab Command in
run_cmd do
  let names := ["Shor.IR.HRSHybrid.ShaveCert.afCutHybrid_measured_peak2048",
    "Shor.IR.HRSHybrid.ShaveCert.afTreeCutHybrid_measured_peak2048",
    "Shor.IR.HRSHybrid.ShaveCert.afCutHybrid_coherent_peak2048_printed",
    "Shor.IR.HRSHybrid.ShaveCert.afTreeCutHybrid_coherent_peak2048_printed",
    (Shave.cutCertificateFor false false).1, (Shave.cutCertificateFor false true).1,
    (Shave.cutCertificateFor true false).1, (Shave.cutCertificateFor true true).1,
    "Shor.IR.HRSHybrid.ShaveCert.afCutMeasuredHybridL", "Shor.IR.HRSHybrid.ShaveCert.afCutCoherentHybridL",
    "Hybrid.AFCut.cutAllowanceW"]
  for n in names do
    unless (← getEnv).contains n.toName do throwError s!"printed name {n} is not a declaration"

end Shor.IR.HRSHybrid.ShaveCutTests
