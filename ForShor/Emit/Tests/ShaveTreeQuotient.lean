import ForShor.Emit.Reflect.AFTreeQuotient
import ForShor.Emit.Tests.ShaveQuotient
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The tree's quotient-stream document, gate by gate (lane Q)

* `treeQuotientDoc P t` is well formed for three trees and `bands`.
* Its round keeps the Steps 1, 2 and 5 nodes of the tree's J5 round (`treeFullDoc`'s `shave_readout_round`). That
  round is certified against `j5TreeSemiclassical` by `Tests/ShaveTreeShor.measuredTreeAgrees`. Steps 3–4 are the W1
  templates.
* At `a = 2`, `N = 15` on the tree lowerer's reference layout, the round flattens to the tree's Steps 1–2 and Step 5
  around `toLow (step3 ++ step4)`.
* **Negative control.** For a tree that is not `bands`, the policy's quotient round disagrees with the tree's.
* The printed `full_board` keys: entry, label 4,412, certificate pending.
-/

namespace Shor.Emit.Tests.ShaveTreeQuotient

open Shor AFSym.Quotient Shor.Emit.Tests.ShaveQuotient

/-- The trees of `Tests/ShaveTreeShor.lean`. -/
def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]
def tK3 : ShorLoweringTree := .node 0 5 ![.bands, .leaf, .node 0 5 ![.leaf, .leaf, .leaf, .leaf, .leaf], .bands, .leaf]

def findT (d : IR.Doc) (n : String) : Option IR.Template := d.templates.find? (·.name == n)

#guard [tK2, tLeafy, .bands].all fun t => (treeQuotientDoc Emit.Tests.smallPolicy t).wellFormed
#guard (treeQuotientDoc (standardPolicy 3 (by decide)) tK3).wellFormed

/-- The tree's quotient round keeps the tree's J5 Steps 1, 2, 5 nodes. -/
def keepsTreeSteps (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Bool :=
  match (findT (AFSym.treeFullDoc P t) "shave_readout_round").bind (fun j => splitRound j.body),
      findT (treeQuotientDoc P t) "shave_quotient_readout_round" with
  | some (u1, u2, _, _, u5), some q => match q.body with
    | .seq [v1, v2, _, _, v5] => v1 == u1 && v2 == u2 && v5 == u5
    | _ => false
  | _, _ => false

/-- Every template the tree's J5 document and the tree's quotient document share is the same template (so Steps 1, 2,
5, their QFTs and every phase-product call route through the tree exactly as in the certified J5 tree document). -/
def sharesTreeTemplates (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Bool :=
  let j := AFSym.treeFullDoc P t
  let q := treeQuotientDoc P t
  j.templates.all fun tm => match findT q tm.name with
    | some tq => tq == tm
    | none => tm.name == "shave_shor" || tm.name == "shave_readout_round"

#guard [tK2, tLeafy, .bands].all (sharesTreeTemplates Emit.Tests.smallPolicy)
#guard sharesTreeTemplates (standardPolicy 3 (by decide)) tK3
#guard keepsTreeSteps Emit.Tests.smallPolicy tK2 && keepsTreeSteps Emit.Tests.smallPolicy tLeafy
#guard keepsTreeSteps (standardPolicy 3 (by decide)) tK3

/-- The round's environment on the tree lowerer's reference layout (`valid`, `greater`, `index` fresh). -/
def treeRoundEnv (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m j : ℕ) :
    IR.Env × List ℕ × List ℕ × ℕ × ℕ :=
  let L := PhaseProductLowerer.ofTreeShaved P t
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let c := PhaseProductLowerer.Reference.referenceControl L inst m
  let rounds := regSize RL.x.active
  let F := 100000
  let ib := AF.Quotient.indexWidth RL.work.width
  let e : IR.Env :=
    { w := fun name =>
        if name == "a" then some inst.a else if name == "N" then some inst.N
        else if name == "rounds" then some rounds else if name == "j" then some j
        else if name == "yW" then some RL.data.width else if name == "yCap" then some RL.data.capacity
        else if name == "workW" then some RL.work.width else if name == "workCap" then some RL.work.capacity
        else none
      a := fun _ => none
      r := fun name =>
        if name == "ctrl" then some (reg c 1) else if name == "y" then some RL.data
        else if name == "work" then some RL.work else if name == "flag" then some (reg RL.flag 1)
        else if name == "valid" then some (reg F 1) else if name == "greater" then some (reg (F + 1) 1)
        else if name == "index" then some (reg (F + 2) ib) else none
      opaqueW := Reflect.policyOpaqueDispatch P
      coeff := AFIR.coeffDispatch P }
  (e, (RL.data.grow 1).active.qubits, RL.work.active.qubits, RL.flag, F)

def withProbe (d : IR.Doc) (body : IR.Node) : IR.Doc :=
  { d with templates := d.templates ++ [{ ((findT d "shave_quotient_readout_round").getD AFSym.shaveReadoutRoundTemplate)
      with name := "probe", body := body }], entry := "probe" }

def treeRoundAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m j : ℕ) : Bool :=
  let d := treeQuotientDoc P t
  match findT d "shave_quotient_readout_round" with
  | some q => match q.body with
    | .seq [v1, v2, v3, v4, v5] =>
      let (e, data, work, flag, F) := treeRoundEnv P t inst m j
      let ib := AF.Quotient.indexWidth work.length
      let w1 := AF.Quotient.step3 inst.N data work flag ++
        AF.Quotient.step4 inst.N data work flag F (F + 1) ((List.range ib).map (· + (F + 2)))
      let run (b : IR.Node) := IR.instantiate (withProbe d b) "probe" e 4000
      match run q.body, run (.seq [v1, v2]), run (.seq [v3, v4]), run v5 with
      | .ok whole, .ok s12, .ok s34, .ok s5 =>
          Reflect.lowGateAgrees whole (.seq s12 (.seq s34 s5)) && flatQ s34 == some w1
      | _, _, _, _ => false
    | _ => false
  | none => false

#guard treeRoundAgrees Emit.Tests.smallPolicy tK2 Emit.Tests.smallInst 2 0
#guard treeRoundAgrees Emit.Tests.smallPolicy tLeafy Emit.Tests.smallInst 2 3
#guard treeRoundAgrees (standardPolicy 3 (by decide)) tK3 Emit.Tests.smallInst 2 1

-- negative control: the tree is really routed (the policy's quotient round differs from the tree's for `tLeafy`)
#guard
  let (e, _, _, _, _) := treeRoundEnv Emit.Tests.smallPolicy tLeafy Emit.Tests.smallInst 2 0
  match IR.instantiate (treeQuotientDoc Emit.Tests.smallPolicy tLeafy) "shave_quotient_readout_round" e 4000,
      IR.instantiate (quotientDoc Emit.Tests.smallPolicy) "shave_quotient_readout_round" e 4000 with
  | .ok a, .ok b => !Reflect.lowGateAgrees a b
  | _, _ => false

/-! ## The printed keys -/

open Lean in
def qfb : Json :=
  treeQuotientFullBoardJson (ShorTreeSubmission.ofPolicy PolicySubmission.Policies.AfPp2048.policy) .rossSelinger

#guard (qfb.getObjValAs? String "entry").toOption == some "shave_quotient_readout_round"
#guard (qfb.getObjValAs? String "certificate").toOption == some "Shor.AF.Quotient.quotientTreeSemiclassicalCorrect"
#guard ((qfb.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? Nat "qubits").toOption) == some 4412
#guard ((qfb.getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? String "theorem").toOption) ==
  some "Shor.AF.Quotient.quotientTreePeak2048"

end Shor.Emit.Tests.ShaveTreeQuotient
