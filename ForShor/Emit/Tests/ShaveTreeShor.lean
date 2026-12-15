import ForShor.Emit.Tests.ShaveShor
import ForShor.Emit.Reflect.AFTreeShorDoc
import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Tree
import ForShor.ShorVerification.Submission.ShaveJ5Printed

/-!
# The tree's full board: `treeFullDoc P t` against the J5 tree circuits

The tree's full-board document (`AFSym.treeFullDoc P t`) is instantiated at the small instance (`a = 2`, `N = 15`) on
the AF reference layout and compared gate by gate with
* `ReferenceAF.circuitOf (ready_treeShaved P t 1 inst m)` (`shave_shor`, the coherent J5 circuit through
  `ofTreeShaved P t`), and
* `ReferenceAF.j5TreeSemiclassical P t inst m` (the measured schedule with `shave_readout_round`).

The layout is the same as the policy's (both lowerers need no reserve), so `ShaveShor.afEnv` is reused.
Negative controls: the tree document against the policy's J5 circuit, and the policy's document against the tree
circuit, disagree for a tree that is not `bands`.
-/

namespace Shor.Emit.Tests.ShaveTreeShor

open Shor PhaseProductLowerer.ReferenceAF Shor.Emit.Tests.ShaveShor

def treeShorAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  match IR.instantiate (AFSym.treeFullDoc P t) "shave_shor" (afEnv P inst m) 4000 with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (circuitOf (ready_treeShaved P t 1 inst m))

def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]
def tK3 : ShorLoweringTree := .node 0 5 ![.bands, .leaf, .node 0 5 ![.leaf, .leaf, .leaf, .leaf, .leaf], .bands, .leaf]

#guard treeShorAgrees smallPolicy tK2 smallInst 2
#guard treeShorAgrees smallPolicy tLeafy smallInst 2
#guard treeShorAgrees (standardPolicy 3 (by decide)) tK3 smallInst 2
#guard treeShorAgrees smallPolicy .bands smallInst 2

-- negative controls: the tree is really routed
#guard match IR.instantiate (AFSym.treeFullDoc smallPolicy tLeafy) "shave_shor" (afEnv smallPolicy smallInst 2) 4000 with
  | .ok g => !Reflect.lowGateAgrees g (circuitOf (ready_shaved smallPolicy 1 smallInst 2))
  | .error _ => false
#guard match IR.instantiate (AFSym.fullDoc smallPolicy) "shave_shor" (afEnv smallPolicy smallInst 2) 4000 with
  | .ok g => !Reflect.lowGateAgrees g (circuitOf (ready_treeShaved smallPolicy tLeafy 1 smallInst 2))
  | .error _ => false

/-! ## The semiclassical readout -/

def measuredTreeFromDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Except String MLowGate := do
  let L := PhaseProductLowerer.ofTreeShaved P t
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
    let mul ← IR.instantiate (AFSym.treeFullDoc P t) "shave_readout_round" (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H c)) (.seq (.unitary mul)
      (.seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))))))
  pure (.seq (.unitary init) run)

def measuredTreeAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Bool :=
  match measuredTreeFromDoc P t inst m with
  | .ok g => agreesM g (j5TreeSemiclassical P t inst m)
  | .error _ => false

#guard measuredTreeAgrees smallPolicy tK2 smallInst 2
#guard measuredTreeAgrees smallPolicy tLeafy smallInst 2

/-! ## The printed keys -/

open Lean in
def fbOf (h sc : Bool) : Json :=
  AFSym.treeFullBoardJson (ShorTreeSubmission.ofPolicy PolicySubmission.Policies.AfPp2048.policy) h sc .rossSelinger

#guard ((fbOf false false).getObjValAs? String "entry").toOption == some "shave_shor"
#guard [false, true].all fun sc => (((fbOf false sc).getObjValAs? String "certificate_status").toOption.getD "").startsWith "proved ("
#guard ((fbOf false true).getObjValAs? String "entry").toOption == some "shave_readout_round"
#guard ((fbOf true false).getObjVal? "refused").isOk && !((fbOf true false).getObjVal? "shave_ir").isOk
#guard [false, true].all fun sc =>
  match (fbOf false sc).getObjVal? "qubit_label" with
  | .ok l => (l.getObjValAs? ℕ "lean_qubits").toOption == some (if sc then 8799 else 12893) &&
      ((l.getObjValAs? String "theorem").toOption.getD "").startsWith "Shor.PhaseProductLowerer.ReferenceAF.j5Tree"
  | .error _ => false

-- every printed name is a declaration
open Lean Elab Command in
run_cmd do
  let names := ["Shor.PhaseProductLowerer.ReferenceAF.j5TreeCoherentPeak2048",
    "Shor.PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical_peak2048",
    (AFSym.treeCertificateFor false).1, (AFSym.treeCertificateFor true).1,
    "Shor.PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical", "Shor.PhaseProductLowerer.ReferenceAF.ready_treeShaved"]
  for n in names do
    unless (← getEnv).contains n.toName do throwError s!"printed name {n} is not a declaration"

end Shor.Emit.Tests.ShaveTreeShor
