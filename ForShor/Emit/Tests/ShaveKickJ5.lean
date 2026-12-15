import ForShor.Emit.Reflect.AFKickFullDoc
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.ShorVerification.Submission.ShaveKickBoards
import ForShor.Emit.Tests.Common

/-!
# K3 cells: the J5 full board's printed kick document against the lowered kick-form circuit, gate by gate

The semiclassical schedule (`initY1`, then per round `H c ;; multiply ;; ffPhase c j ;; H c ;; measureReset c`) with
`kick_readout_round` of `KSym.j5DocK` as the multiply, read back through `KSym.instantiateKL` (the kicks as the
lowering's gadgets), is compared with `AF.KickBoards.j5SemiclassicalK` gate by gate: every scope kicked (AF-B2u, AF-B2r),
a mixed assignment (per-step forms and thresholds), and none (which is the printed J5 circuit). Instance `a = 2`,
`N = 15`, two policies. Negative control: the document of one assignment against the circuit of another.
-/

namespace Shor.KSym.J5Tests

open Shor Shor.AF Shor.AF.KickLower Shor.AF.KickBoards Shor.Emit.Tests

def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => Reflect.lowGateAgrees a b
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

def measuredFromKickDoc (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) : Except String MLowGate := do
  let L := PhaseProductLowerer.ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let c := PhaseProductLowerer.Reference.referenceControl L inst m
  let rounds := regSize RL.x.active
  let k := j5Run σ p RL
  let r : Realisation := .gadget k.p k.lay
  let env : IR.Env :=
    { w := fun name =>
        if name == "a" then some inst.a else if name == "N" then some inst.N
        else if name == "rounds" then some rounds
        else if name == "yW" then some RL.data.width else if name == "yCap" then some RL.data.capacity
        else if name == "workW" then some RL.work.width else if name == "workCap" then some RL.work.capacity
        else if name == "scratchW" then some RL.scratch.width
        else if name == "scratchCap" then some RL.scratch.capacity else none
      a := fun _ => none
      r := fun name =>
        if name == "ctrl" then some (ExtReg.ofReg (Reg.interval c 1)) else if name == "y" then some RL.data
        else if name == "work" then some RL.work else if name == "scratch" then some RL.scratch
        else if name == "flag" then some (ExtReg.ofReg (Reg.interval RL.flag 1)) else none
      opaqueW := Reflect.policyOpaqueDispatch P
      coeff := AFIR.coeffDispatch P }
  let d := KSym.j5DocK P σ p
  let init := RL.data.active.qubits.head?.elim LowGate.id LowGate.X
  let run ← (List.range rounds).foldlM (init := MLowGate.unitary .id) fun acc j => do
    let mul ← KSym.instantiateKL d r "kick_readout_round" (env.bindW "j" j)
    pure (MLowGate.seq acc (.seq (.unitary (.H c)) (.seq (.unitary mul)
      (.seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))))))
  pure (.seq (.unitary init) run)

def agrees (P : ShorLoweringPolicy) (σ σ' : KScopes) (p : KParams) : Bool :=
  match measuredFromKickDoc P σ p smallInst 2 with
  | .ok g => agreesM g (j5SemiclassicalK P σ' p smallInst 2)
  | .error _ => false

def off : KScopes := fun _ => none
def allU : KScopes := fun _ => some .b2u
def allR : KScopes := fun _ => some (.b2r 0)
def mixed : KScopes := fun s => match s with
  | .step1 | .step5 => some (.b2r 3) | .qftWork => some (.b2r 0) | .step2 => some .b2u | _ => none
def p6 : KParams := { W := 6, g := 1 }

#guard agrees smallPolicy off off p6
#guard agrees smallPolicy allU allU p6 && agrees smallPolicy allR allR p6 && agrees smallPolicy mixed mixed p6
#guard agrees (standardPolicy 3 (by decide)) mixed mixed p6
-- negative control
#guard !agrees smallPolicy mixed allU p6

/-! The transient's host (T5): the scratch's first qubit, not the flag, outside every operand of Steps 1 and 5 and the
control; the uncontrolled products' configuration index `tIdle` is one past the carries. -/
def RLs :=
  PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved smallPolicy) smallInst 2
#guard (j5Run allR p6 RLs).lay.t == RLs.scratch.active.qubits.head! && (j5Run allR p6 RLs).lay.t != RLs.flag
#guard !(j5Run allR p6 RLs).lay.tFresh && (j5Run allR p6 RLs).lay.tIdle == layoutTop RLs + 6 + 4
#guard !(RLs.data.grow 1).active.qubits.contains (scratchHost RLs) && !RLs.work.active.qubits.contains (scratchHost RLs) &&
  !RLs.data.reserve.qubits.contains (scratchHost RLs) && !RLs.work.reserve.qubits.contains (scratchHost RLs) &&
  scratchHost RLs != PhaseProductLowerer.Reference.referenceControl (PhaseProductLowerer.ofPolicyShaved smallPolicy) smallInst 2

end Shor.KSym.J5Tests
