import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.PolicyVerify
import ForShor.Emit.Reflect.AFShorDoc
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference

/-!
# `shave_shor`: the whole ancilla-free order-finding circuit

The full-board document (`AFSym.fullDoc P`) is instantiated at a small instance (`a = 2`, `N = 15`)
on the AF reference layout (`PhaseProductLowerer.ReferenceAF`, the scratch comparator). It is compared
gate by gate with the certified circuit
`ReferenceAF.circuitOf (ready_shaved P 1 inst m)`, which is `(ofPolicyShaved P).lowerGate (AF.fullBoardAF 1
(orderFindingApprox …))`. Every PP site, square+strip site, QFT, comparator and modular-exponentiation
round is in that comparison.
-/

namespace Shor.Emit.Tests.ShaveShor

open Shor PhaseProductLowerer.ReferenceAF

def afEnv (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : IR.Env :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  { w := fun name =>
      if name == "a" then some inst.a
      else if name == "N" then some inst.N
      else if name == "xW" then some (x L inst m).width
      else if name == "xCap" then some (x L inst m).capacity
      else if name == "yW" then some (data L inst m).width
      else if name == "yCap" then some (data L inst m).capacity
      else if name == "workW" then some (work L inst m).width
      else if name == "workCap" then some (work L inst m).capacity
      else if name == "scratchW" then some (scratch L inst m).width
      else if name == "scratchCap" then some (scratch L inst m).capacity
      else none
    a := fun _ => none
    r := fun name =>
      if name == "x" then some (x L inst m)
      else if name == "y" then some (data L inst m)
      else if name == "work" then some (work L inst m)
      else if name == "scratch" then some (scratch L inst m)
      else if name == "flag" then some (ExtReg.ofReg (Reg.interval (flag L inst m) 1))
      else none
    opaqueW := Reflect.policyOpaqueDispatch P
    coeff := AFIR.coeffDispatch P }

def shorAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  match IR.instantiate (AFSym.fullDoc P) "shave_shor" (afEnv P inst m) 4000 with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (circuitOf (ready_shaved P 1 inst m))

#guard shorAgrees smallPolicy smallInst 2
#guard shorAgrees (standardPolicy 3 (by decide)) smallInst 2

/-! ## The semiclassical readout (`shave_readout_round`, the 8,799 design)

The measured schedule (`forshor.readout-loop/v1`: `initY1`, then per round `H c ;; multiply ;; ffPhase c j
;; H c ;; measureReset c`) with `shave_readout_round` as the multiply is compared with
`(ofPolicyShaved P).lowerM (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical …))` on the
lowerer's reference layout. Measurement positions and record slots must match exactly, and the
unitary blocks by `lowGateAgrees`. -/

theorem mapUnitary_wsOK (L : PhaseProductLowerer) (f : Gate → Gate)
    (hf : ∀ g, L.GateWorkspaceOK g → L.GateWorkspaceOK (f g)) (G : MGate)
    (h : PhaseProductLowerer.MWorkspaceOK L G) : PhaseProductLowerer.MWorkspaceOK L (mapUnitary f G) := by
  induction G with
  | unitary g => exact hf g h
  | seq a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | _ => exact h

/-- The certified AF semiclassical circuit at the lowerer's reference layout. -/
def measuredReal (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let c := PhaseProductLowerer.Reference.referenceControl L inst m
  let rounds := regSize RL.x.active
  let G := orderFindingSemiclassical inst.a inst.N c rounds RL.data RL.work RL.scratch RL.flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  L.lowerM (mapUnitary (AF.fullBoardAF 1) G)
    (mapUnitary_wsOK L _ (fun g hg => AF.fullBoardAF_wsOK L rfl 1 g hg) G
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m rounds))

def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => Reflect.lowGateAgrees a b
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

/-- The schedule expanded with `shave_readout_round`. -/
def measuredFromDoc (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Except String MLowGate := do
  let L := PhaseProductLowerer.ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let c := PhaseProductLowerer.Reference.referenceControl L inst m
  let rounds := regSize RL.x.active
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
  let init := RL.data.active.qubits.head?.elim LowGate.id LowGate.X
  let run ← (List.range rounds).foldlM (init := MLowGate.unitary .id) fun acc j => do
    let mul ← IR.instantiate (AFSym.fullDoc P) "shave_readout_round" (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H c)) (.seq (.unitary mul)
      (.seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))))))
  pure (.seq (.unitary init) run)

def measuredAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  match measuredFromDoc P inst m with
  | .ok g => agreesM g (measuredReal P inst m)
  | .error _ => false

#guard measuredAgrees smallPolicy smallInst 2
#guard measuredAgrees (standardPolicy 3 (by decide)) smallInst 2

end Shor.Emit.Tests.ShaveShor
