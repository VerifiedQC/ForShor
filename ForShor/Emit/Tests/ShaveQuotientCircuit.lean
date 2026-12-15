import ForShor.ShorVerification.Implementation.AF.Quotient.Circuit
import ForShor.Emit.Reflect.AFQuotientBand
import ForShor.Emit.Tests.ShaveQuotient

/-!
# The quotient-stream board as a Lean circuit, against its printed documents (lane Q, Q-G / Q-B)

**Q-G.**
* Every round of J5's lowered semiclassical circuit (plain, tree, kick) has the five-step shape `replace34` needs.
* The printed quotient document's measured schedule (`shave_quotient_readout_round` per round) `agreesM`
  `quotientSemiclassical`, measurements and record slots included. The tree version agrees with
  `quotientTreeSemiclassical`.
* Kick form: with every scope off, `quotientSemiclassicalK` is `quotientSemiclassical`. With the catalytic data/work
  families in kick form it differs from the plain board, and it equals J5's kick circuit outside Steps 3–4.
* Negatives: J5's own circuit is not the quotient board, and W1 built for `N + 2` is caught.

**Q-B.** The banded quotient document is well formed. Its round is `bandTemplate` of the quotient round, and its
Steps 1, 2 and 5 are the nodes of A4's banded J5 round (`bandFullDoc`).
-/

namespace Shor.Emit.Tests.ShaveQuotientCircuit

open Shor AF.Quotient AFSym.Quotient PhaseProductLowerer Shor.Emit.Tests Shor.Emit.Tests.ShaveQuotient

def F : ℕ := 100000

/-- The printed W1 keeps its uncomputations as `adj` blocks; the Lean lists are flat. An `adj` of a classical block
(X / CNOT / Toffoli, each self-inverse) is the block reversed. Applied to both sides. -/
def normAdj : LowGate → LowGate
  | .seq a b => .seq (normAdj a) (normAdj b)
  | .adj g => match flatQ g with
    | some ops => AF.Quotient.toLow ops.reverse
    | none => .adj g
  | g => g

#guard Reflect.lowGateAgrees (normAdj (.adj (.H 0))) (.adj (.H 0))
#guard !Reflect.lowGateAgrees (normAdj (.adj (.H 0))) .id
#guard Reflect.lowGateAgrees (normAdj (.adj (.seq (.X 0) (.CNOT 0 1)))) (.seq (.CNOT 0 1) (.X 0))
#guard !Reflect.lowGateAgrees (normAdj (.adj (.seq (.X 0) (.CNOT 0 1)))) (.seq (.X 0) (.CNOT 0 1))

def agreesM : MLowGate → MLowGate → Bool
  | .unitary a, .unitary b => Reflect.lowGateAgrees (normAdj a) (normAdj b)
  | .seq a b, .seq c d => agreesM a c && agreesM b d
  | .measureReset a, .measureReset b => a == b
  | .ffPhase a j, .ffPhase b k => a == b && j == k
  | _, _ => false

/-! ## Shape -/

#guard let r := roundCount (ReferenceAF.j5Semiclassical smallPolicy smallInst 2); r.1 > 0 && r.1 == r.2
#guard let r := roundCount (ReferenceAF.j5Semiclassical (standardPolicy 3 (by decide)) smallInst 2); r.1 > 0 && r.1 == r.2

/-! ## The printed schedule = the circuit -/

/-- The measured schedule expanded from a quotient document (as `Tests/ShaveShor.measuredFromDoc`). -/
def measuredFromQDoc (d : IR.Doc) (L : PhaseProductLowerer) (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance)
    (m : ℕ) : Except String MLowGate := do
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let c := PhaseProductLowerer.Reference.referenceControl L inst m
  let rounds := regSize RL.x.active
  let ib := AF.Quotient.indexWidth RL.work.width
  let env : IR.Env :=
    { w := fun name =>
        if name == "a" then some inst.a else if name == "N" then some inst.N
        else if name == "rounds" then some rounds
        else if name == "yW" then some RL.data.width else if name == "yCap" then some RL.data.capacity
        else if name == "workW" then some RL.work.width else if name == "workCap" then some RL.work.capacity
        else none
      a := fun _ => none
      r := fun name =>
        if name == "ctrl" then some (ExtReg.ofReg (Reg.interval c 1)) else if name == "y" then some RL.data
        else if name == "work" then some RL.work else if name == "flag" then some (ExtReg.ofReg (Reg.interval RL.flag 1))
        else if name == "valid" then some (ExtReg.ofReg (Reg.interval F 1)) else if name == "greater" then some (ExtReg.ofReg (Reg.interval (F + 1) 1))
        else if name == "index" then some (ExtReg.ofReg (Reg.interval (F + 2) ib)) else none
      opaqueW := Reflect.policyOpaqueDispatch P
      coeff := AFIR.coeffDispatch P }
  let init := RL.data.active.qubits.head?.elim LowGate.id LowGate.X
  let run ← (List.range rounds).foldlM (init := MLowGate.unitary .id) fun acc j => do
    let mul ← IR.instantiate d "shave_quotient_readout_round" (env.bindW "j" j) 4000
    pure (MLowGate.seq acc (.seq (.unitary (.H c)) (.seq (.unitary mul)
      (.seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))))))
  pure (.seq (.unitary init) run)

def docAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  match measuredFromQDoc (quotientDoc P) (ofPolicyShaved P) P inst m with
  | .ok g => agreesM g (quotientSemiclassical P inst m F)
  | .error _ => false

#guard docAgrees smallPolicy smallInst 2
#guard docAgrees (standardPolicy 3 (by decide)) smallInst 2

def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tLeafy : ShorLoweringTree := .node 0 3 ![.leaf, .leaf, .leaf]

def treeDocAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Bool :=
  match measuredFromQDoc (treeQuotientDoc P t) (ofTreeShaved P t) P inst m with
  | .ok g => agreesM g (quotientTreeSemiclassical P t inst m F)
  | .error _ => false

#guard treeDocAgrees smallPolicy tK2 smallInst 2 && treeDocAgrees smallPolicy tLeafy smallInst 2

/-! ## Kick form -/

def off : AF.KickLower.KScopes := fun _ => none
/-- `quotient-catalytic`'s scopes: the data and work QFT families in kick form (AF-B2u). -/
def catDW : AF.KickLower.KScopes := fun s => match s with
  | .qftData | .qftWork => some .b2u
  | _ => none
def p6 : AF.KickLower.KParams := { W := 6, g := 1 }

#guard agreesM (quotientSemiclassicalK smallPolicy off p6 smallInst 2 F) (quotientSemiclassical smallPolicy smallInst 2 F)
#guard let r := roundCount (AF.KickBoards.j5SemiclassicalK smallPolicy catDW p6 smallInst 2); r.1 > 0 && r.1 == r.2
#guard !agreesM (quotientSemiclassicalK smallPolicy catDW p6 smallInst 2 F) (quotientSemiclassical smallPolicy smallInst 2 F)

/-- Round by round: the kick-form quotient round keeps J5's kick-form Steps 1, 2, 5 and carries W1 in Steps 3–4. -/
def roundsOf : MLowGate → List LowGate
  | .seq a (.seq (.unitary _) (.seq (.unitary u) (.seq (.ffPhase _ _) _))) => roundsOf a ++ [u]
  | .seq a b => roundsOf a ++ roundsOf b
  | _ => []

def kickRoundsAgree (P : ShorLoweringPolicy) (σ : AF.KickLower.KScopes) : Bool :=
  let w := w1Ref (ofPolicyShaved P) smallInst 2 F
  let j := roundsOf (AF.KickBoards.j5SemiclassicalK P σ p6 smallInst 2)
  let q := roundsOf (quotientSemiclassicalK P σ p6 smallInst 2 F)
  j.length == q.length && j.length > 0 && (j.zip q).all fun (a, b) =>
    match roundSplit a, roundSplit b with
    | some (a1, a2, _, _, a5), some (b1, b2, b3, b4, b5) =>
        Reflect.lowGateAgrees a1 b1 && Reflect.lowGateAgrees a2 b2 && Reflect.lowGateAgrees a5 b5 &&
          Reflect.lowGateAgrees (normAdj (.seq b3 b4)) (normAdj w)
    | some (a1, a2, _, _, a5), none => match b with
        | .seq b1 (.seq b2 (.seq b34 b5)) => Reflect.lowGateAgrees a1 b1 && Reflect.lowGateAgrees a2 b2 &&
            Reflect.lowGateAgrees a5 b5 && Reflect.lowGateAgrees (normAdj b34) (normAdj w)
        | _ => false
    | _, _ => false

#guard kickRoundsAgree smallPolicy catDW
#guard kickRoundsAgree smallPolicy off

/-! ## Negatives -/

#guard !agreesM (ReferenceAF.j5Semiclassical smallPolicy smallInst 2) (quotientSemiclassical smallPolicy smallInst 2 F)
#guard match measuredFromQDoc (quotientDoc smallPolicy) (ofPolicyShaved smallPolicy) smallPolicy smallInst 2 with
  | .ok g => !agreesM g (qSurgery (w1Low (smallInst.N + 2)
      ((PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved smallPolicy) smallInst 2).data.grow 1).active.qubits
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved smallPolicy) smallInst 2).work.active.qubits
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved smallPolicy) smallInst 2).flag F)
      (ReferenceAF.j5Semiclassical smallPolicy smallInst 2))
  | .error _ => false

/-! ## Q-B: banded families -/

def findT (d : IR.Doc) (n : String) : Option IR.Template := d.templates.find? (·.name == n)

#guard (quotientBandDoc smallPolicy ["data"]).wellFormed && (quotientBandDoc smallPolicy ["data", "work"]).wellFormed
#guard (treeQuotientBandDoc smallPolicy tK2 ["data"]).wellFormed
#guard quotientBandDoc smallPolicy [] == quotientDoc smallPolicy

/-- The banded quotient round keeps the banded J5 round's Steps 1, 2, 5 nodes (A4's `bandFullDoc`), W1 in 3–4. -/
def bandKeepsJ5 (P : ShorLoweringPolicy) (banded : List String) : Bool :=
  match (findT (AFSym.bandFullDoc P banded) "shave_readout_round").bind (fun t => splitRound t.body),
      findT (quotientBandDoc P banded) "shave_quotient_readout_round", roundT? with
  | some (u1, u2, _, _, u5), some q, some q0 => match q.body, q0.body with
    | .seq [v1, v2, v3, v4, v5], .seq [_, _, w3, w4, _] =>
        v1 == u1 && v2 == u2 && v5 == u5 && v3 == w3 && v4 == w4 && q.wParams.contains "cut_data"
    | _, _ => false
  | _, _, _ => false

#guard bandKeepsJ5 smallPolicy ["data"] && bandKeepsJ5 (standardPolicy 3 (by decide)) ["data"]
-- negative: the unbanded round's Steps 1-2 are not the banded J5's
#guard match (findT (AFSym.bandFullDoc smallPolicy ["data"]) "shave_readout_round").bind (fun t => splitRound t.body),
    roundT? with
  | some (u1, u2, _, _, _), some q0 => match q0.body with
    | .seq [v1, v2, _, _, _] => !(v1 == u1 && v2 == u2)
    | _ => false
  | _, _ => false

end Shor.Emit.Tests.ShaveQuotientCircuit
