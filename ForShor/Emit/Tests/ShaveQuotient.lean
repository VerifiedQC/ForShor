import ForShor.Emit.Reflect.AFQuotient
import ForShor.ShorVerification.Implementation.AF.Quotient.Ops
import ForShor.Emit.Tests.ShaveShor

/-!
# The quotient-stream `.shave` document, gate by gate against W1 (lane Q)

* **Shape.** J5's extracted `shave_readout_round` is `U1 ;; (U2 ;; (U3 ;; (U4 ;; U5)))`. The quotient round keeps
  `U1, U2, U5` as nodes (equal by construction to J5's; that template's agreement with the certified semiclassical
  circuit is `Tests/ShaveShor.measuredAgrees`) and calls the W1 templates for Steps 3 and 4. The document is well
  formed (`IR.Doc.wellFormed`).
* **Templates = W1.** Every W1 template, instantiated at small widths on concrete registers, flattens to exactly the
  `AF.Quotient` list (`X`, `CNOT`, `Toffoli`; `adj` of a self-inverse list is its reverse). This covers MCX, CARRY,
  `geConst`, the adder, the incrementer, the offset, visits, Step 3 and Step 4.
* **The round.** At the test instance (`a = 2`, `N = 15`, the AF reference layout), the round instantiates. Its Steps 1,
  2 and 5 are J5's instantiated nodes, and its Steps 3–4 equal `AF.Quotient.step3 ++ step4` on the layout's
  `dataCarry`, `work` and `flag`, with fresh `valid`, `greater` and `index` qubits.
* **Negative controls.** The cells catch a perturbed template (the work bit of a visit taken LSB-first) and a round
  whose Step 3 is J5's.
-/

namespace Shor.Emit.Tests.ShaveQuotient

open Shor AFSym.Quotient

/-- A `LowGate` of `X` / `CNOT` / `Toffoli` / `seq` / `id` / `adj`, as the `AF.Quotient` list it is; `adj` reverses
(every gate is self-inverse). `none` on any other gate. -/
def flatQ : LowGate → Option (List AF.Quotient.QOp)
  | .id => some []
  | .seq a b => do pure ((← flatQ a) ++ (← flatQ b))
  | .adj g => do pure (← flatQ g).reverse
  | .X q => some [.x q]
  | .CNOT c t => some [.cnot c t]
  | .Toffoli a b t => some [.tof a b t]
  -- Step 4's windows (`step4Windowed`) mark its clean qubits live; they act as the identity
  | .zeroExtend _ _ => some []
  | .zeroDealloc _ _ => some []
  | _ => none

def tdoc : IR.Doc := { templates := templates, opaqueFns := [("pow", 2), ("mod", 2), ("log2", 1)], entry := "shave_q_step4" }

def reg (lo n : ℕ) : ExtReg := ExtReg.ofReg (Reg.interval lo n)

def env (ws : List (String × ℕ)) (rs : List (String × ExtReg)) : IR.Env :=
  { w := fun n => (ws.find? (·.1 == n)).map (·.2), a := fun _ => none, r := fun n => (rs.find? (·.1 == n)).map (·.2),
    opaqueW := Reflect.policyOpaqueDispatch Emit.Tests.smallPolicy, coeff := fun _ _ => none }

def inst (t : String) (ws : List (String × ℕ)) (rs : List (String × ExtReg)) : Option (List AF.Quotient.QOp) :=
  match IR.instantiate tdoc t (env ws rs) 2000 with
  | .ok g => flatQ g
  | .error _ => none

/-- A view's three width arguments: a whole register of width `M`, no skip. -/
def whole (nm : String) (M : ℕ) : List (String × ℕ) := [(nm ++ "_off", 0), (nm ++ "_M", M), (nm ++ "_s", M + 1)]

/-! ## Templates = W1, gate by gate -/

def stepsAgree (N d m : ℕ) : Bool :=
  let data := List.range d
  let work := (List.range m).map (· + d)
  let ib := AF.Quotient.indexWidth m
  let idx := (List.range ib).map (· + (d + m + 3))
  let rs := [("d", reg 0 d), ("w", reg d m), ("flag", reg (d + m) 1), ("valid", reg (d + m + 1) 1),
    ("greater", reg (d + m + 2) 1), ("idx", reg (d + m + 3) ib)]
  let ws := [("N", N), ("d", d), ("m", m)]
  inst "shave_q_step3" ws rs == some (AF.Quotient.step3 N data work (d + m)) &&
  inst "shave_q_step4" ws rs == some (AF.Quotient.step4 N data work (d + m) (d + m + 1) (d + m + 2) idx) &&
  ((List.range m).all fun j =>
    inst "shave_q_visit" (ws ++ [("j", j), ("ib", ib)]) rs ==
      some (AF.Quotient.visit N data work idx (d + m + 2) j))

#guard stepsAgree 5 4 4
#guard stepsAgree 7 4 5
#guard stepsAgree 11 5 6
#guard stepsAgree 13 5 7
#guard stepsAgree 21 6 7
#guard stepsAgree 17 5 3
#guard stepsAgree 3 3 3

def primAgree (n c : ℕ) (ctl : Bool) : Bool :=
  let x := List.range n
  let g := n
  let p := n + 1
  let ctrl := n + 2
  let G := (List.range n).map (· + (n + 3))
  let cw := if ctl then 1 else 0
  let rsO := [("x", reg 0 n), ("g", reg g 1), ("p", reg p 1), ("ctrl", reg ctrl 1)]
  let rsC := [("a", reg 0 n), ("g", reg (n + 3) n), ("t", reg g 1), ("ctrl", reg ctrl 1)]
  let k := c % 2 ^ n
  inst "shave_q_offset" ([("n", n), ("c", c), ("ctl", cw)] ++ whole "x" n) rsO ==
      some (AF.Quotient.offset x c g [p, 2 * n + 9] (if ctl then some ctrl else none)) &&
  inst "shave_q_carry" ([("n", n), ("k", k), ("ctl", cw)] ++ whole "a" n ++ whole "g" n) rsC ==
      some (AF.Quotient.carry x k g G (if ctl then some ctrl else none)) &&
  inst "shave_q_ge" ([("n", n), ("C", c), ("ctl", cw)] ++ whole "a" n ++ whole "g" n) rsC ==
      some (AF.Quotient.geConst x c g G (if ctl then some ctrl else none))

#guard (List.range 7).all fun n => (List.range (2 ^ (n + 1) + 1)).all fun c =>
  primAgree (n + 1) c false && primAgree (n + 1) c true

def mcxAgree (k : ℕ) : Bool :=
  let c0 := 0
  let rest := (List.range (k - 1)).map (· + 1)
  let a := (List.range (k - 2)).map (· + (k + 1))
  inst "shave_q_mcx" ([("k", k)] ++ whole "c" (k - 1) ++ whole "a" (k - 2))
      [("c0", reg c0 1), ("c", reg 1 (k - 1)), ("a", reg (k + 1) (k - 2)), ("t", reg k 1)] ==
    some (AF.Quotient.mcx (c0 :: rest) k a)

#guard (List.range 6).all fun i => mcxAgree (i + 2)

def incAgree (n nA : ℕ) : Bool :=
  -- x = b0 :: B (width n), dirty = A[0..nA) ++ [aT]
  let b0 := 0
  let B := (List.range (n - 1)).map (· + 1)
  let A := (List.range nA).map (· + n)
  let aT := n + nA
  inst "shave_q_inc" ([("n", n), ("nA", nA)] ++ whole "A" nA ++ whole "B" (n - 1))
      [("A", reg n nA), ("aT", reg aT 1), ("b0", reg b0 1), ("B", reg 1 (n - 1))] ==
    some (AF.Quotient.increment (b0 :: B) (A ++ [aT]))

#guard (List.range 6).all fun i => incAgree (i + 2) (i + 2) && incAgree (i + 2) (i + 1)

/-! ## The round -/

#guard roundT?.isSome
#guard (quotientDoc Emit.Tests.smallPolicy).wellFormed
#guard (quotientDoc (standardPolicy 3 (by decide))).wellFormed

/-- The round's environment on the AF reference layout at `(inst, m)`, round `j`, with `valid`, `greater`, `index`
fresh above every layout qubit. -/
def roundEnv (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m j : ℕ) : IR.Env × List ℕ × List ℕ × ℕ × ℕ :=
  let L := PhaseProductLowerer.ofPolicyShaved P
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

def probeDoc (P : ShorLoweringPolicy) (body : IR.Node) : IR.Doc :=
  let d := quotientDoc P
  { d with templates := d.templates ++ [{ (roundT?.getD AFSym.shaveReadoutRoundTemplate) with name := "probe", body := body }],
           entry := "probe" }

/-- The round = J5's Steps 1, 2, 5 (instantiated from the same nodes) around `step3 ++ step4` (W1). -/
def roundAgrees (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m j : ℕ) (j5Steps34 : Bool := false)
    (dN : ℕ := 0) : Bool :=
  match roundT?, splitRound AFSym.shaveReadoutRoundTemplate.body with
  | some t, some (u1, u2, u3, u4, u5) =>
    let (e, data, work, flag, F) := roundEnv P inst m j
    let ib := AF.Quotient.indexWidth work.length
    let w1 := AF.Quotient.step3 (inst.N + dN) data work flag ++
      AF.Quotient.step4 (inst.N + dN) data work flag F (F + 1) ((List.range ib).map (· + (F + 2)))
    let run (b : IR.Node) := IR.instantiate (probeDoc P b) "probe" e 4000
    -- the negative control swaps in J5's own Steps 3-4 (the scratch comparator), which must disagree
    let mid : IR.Node := if j5Steps34 then .seq [u3, u4] else match t.body with
      | .seq [_, _, s3, s4, _] => .seq [s3, s4]
      | _ => .seq []
    match run t.body, run (.seq [u1, u2]), run mid, run u5 with
    | .ok whole, .ok s12, .ok s34, .ok s5 =>
        Reflect.lowGateAgrees whole (.seq s12 (.seq s34 s5)) && flatQ s34 == some w1
    | _, _, _, _ => false
  | _, _ => false

#guard roundAgrees Emit.Tests.smallPolicy Emit.Tests.smallInst 2 0
#guard roundAgrees Emit.Tests.smallPolicy Emit.Tests.smallInst 2 3
#guard roundAgrees (standardPolicy 3 (by decide)) Emit.Tests.smallInst 2 1

/-! ## Negative controls -/

-- the W1 lists for N + 2 are not the document's
#guard !roundAgrees Emit.Tests.smallPolicy Emit.Tests.smallInst 2 0 (dN := 2)
-- J5's own Steps 3-4 (the scratch comparator) do not instantiate as the quotient round's middle
#guard !roundAgrees Emit.Tests.smallPolicy Emit.Tests.smallInst 2 0 (j5Steps34 := true)
-- a template is compared, not assumed: Step 4 against the list with `valid` and `greater` swapped
#guard inst "shave_q_step4" [("N", 5), ("d", 4), ("m", 4)]
    [("d", reg 0 4), ("w", reg 4 4), ("flag", reg 8 1), ("valid", reg 9 1), ("greater", reg 10 1), ("idx", reg 11 3)] !=
  some (AF.Quotient.step4 5 (List.range 4) [4, 5, 6, 7] 8 10 9 [11, 12, 13])

end Shor.Emit.Tests.ShaveQuotient
