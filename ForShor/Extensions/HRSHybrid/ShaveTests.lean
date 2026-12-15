import ForShor.Extensions.HRSHybrid.ShaveTemplates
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

namespace Shor.IR.HRSHybrid.ShaveTests

open Hybrid Reflect ArithmeticAQFT Shor.Emit.Tests

def afL (P : ShorLoweringPolicy) : PhaseProductLowerer := PhaseProductLowerer.ofPolicyShaved P

def afCore (P : ShorLoweringPolicy) (ctx : ArithmeticContext) : Except String LowGate :=
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    .ok ((Hybrid.AFProvider.afProvider (afL P) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩)
  else .error "step 3 layout"

def coreEnvAF (P : ShorLoweringPolicy) (ctx : ArithmeticContext) : Env :=
  { w := fun nm =>
      if nm == "c" then some ctx.c else if nm == "N" then some ctx.N
      else if nm == "d" then some ctx.data.width else if nm == "w" then some ctx.work.width else none
    a := fun _ => none
    r := fun nm =>
      if nm == "ctrl" then some (single ctx.ctrl) else if nm == "data" then some ctx.data
      else if nm == "work" then some ctx.work else if nm == "flag" then some (single ctx.flag) else none
    opaqueW := policyOpaqueDispatch P
    coeff := AFIR.coeffDispatch P }

def ctrlOf (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  (PhaseProductLowerer.Reference.allocateReferenceLayout (afL P) inst m).x.active.qubits.headD 0

def coreAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c : ℕ) : Bool :=
  let ctx := refContextL (afL P) inst m c (ctrlOf P inst m)
  match afCore P ctx, instantiate (Shave.doc P false) Shave.coreName (coreEnvAF P ctx) 4000 with
  | .ok real, .ok g => lowGateAgrees g real
  | _, _ => false

def coherentAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  let Lw := afL P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let xs := Lay.x.active.qubits
  let cores := (List.range xs.length).map fun e =>
    afCore P (refContextL Lw inst m (inst.a ^ (2 ^ e) % inst.N) (xs.getD e 0))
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
    match instantiate (Shave.doc P false) Shave.shorName env 4000 with
    | .ok g => lowGateAgrees g real
    | .error _ => false
  else false

def k3P : ShorLoweringPolicy := standardPolicy 3 (by decide)

#guard [2, 4, 7].all (coreAgrees smallPolicy smallInst 0)
#guard [2, 13].all (coreAgrees k3P smallInst 0)
#guard coherentAgrees smallPolicy smallInst 0
#guard coherentAgrees k3P smallInst 0

/-! The measured schedule with `shave_hybrid_round` against `Hybrid.measuredCircuit` of the AF cores
(control: the lowerer's reference control, one recycled qubit). -/

def measuredAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  let Lw := afL P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := Reference.referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  let mult (j : ℕ) := inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N
  let cores := (List.range rounds).map fun j => afCore P (refContextL Lw inst m (mult j) ctrl)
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
    let mul ← instantiate (Shave.doc P true) Shave.roundName (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H ctrl)) (.seq (.unitary mul)
      (.seq (.ffPhase ctrl j) (.seq (.unitary (.H ctrl)) (.measureReset ctrl))))))
  match run with
  | .ok r => agreesM (.seq (.unitary init) r) real
  | .error _ => false

#guard measuredAgrees smallPolicy smallInst 0
#guard measuredAgrees k3P smallInst 0

end Shor.IR.HRSHybrid.ShaveTests
