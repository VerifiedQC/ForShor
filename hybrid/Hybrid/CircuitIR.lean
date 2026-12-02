import Hybrid.PhysicalTransport
import Lean

namespace Hybrid
open Shor ArithmeticAQFT

/-- H-capable exact rational artifact tree. No arithmetic oracle constructor.
Radix is the pinned ordered block permutation, retained explicitly. -/
inductive CircuitIR where
  | id
  | seq (a b : CircuitIR)
  | adj (a : CircuitIR)
  | h (q : Nat)
  | x (q : Nat)
  | cx (c q : Nat)
  | ccx (c d q : Nat)
  | phase (q : Nat) (angle : ℚ)
  | radix (r : Reg) (m : Nat)

namespace CircuitIR

def lower : CircuitIR → LowGate
  | .id => .id
  | .seq a b => .seq a.lower b.lower
  | .adj a => .adj a.lower
  | .h q => .H q
  | .x q => .X q
  | .cx c q => .CNOT c q
  | .ccx c d q => .Toffoli c d q
  | .phase q t => .Phase q t
  | .radix r m => .RadixReverse r m

/-- Rejection is explicit for every macro outside this artifact language. -/
def encode : LowGate → Option CircuitIR
  | .id => some .id
  | .seq a b => do return .seq (← encode a) (← encode b)
  | .adj a => do return .adj (← encode a)
  | .H q => some (.h q)
  | .X q => some (.x q)
  | .CNOT c q => some (.cx c q)
  | .Toffoli c d q => some (.ccx c d q)
  | .Phase q t => some (.phase q t)
  | .RadixReverse r m => some (.radix r m)
  | _ => none

theorem encode_lower (t : CircuitIR) : encode t.lower = some t := by
  induction t <;> simp_all [lower,encode]

theorem lower_encode (g : LowGate) (t : CircuitIR) (h : encode g = some t) : t.lower = g := by
  induction g generalizing t with
  | seq a b ia ib =>
    cases ha : encode a with
    | none => simp [encode,ha] at h
    | some x =>
      cases hb : encode b with
      | none => simp [encode,ha,hb] at h
      | some y =>
        simp [encode,ha,hb] at h
        subst t
        simp only [lower,ia x ha,ib y hb]
  | adj a ia =>
    cases ha : encode a with
    | none => simp [encode,ha] at h
    | some x =>
      simp [encode,ha] at h
      subst t
      simp only [lower,ia x ha]
  | _ => simp only [encode,Option.some.injEq] at h; first | contradiction | subst t; rfl

/-- Compact-tree census counts every execution, including each adjoint. The
radix tariff is an explicit supplied convention, never an inferred swap count. -/
def census (radixCost : Reg → Nat → GateResources) : CircuitIR → GateResources
  | .id => {}
  | .seq a b => GateResources.seq (census radixCost a) (census radixCost b)
  | .adj a => census radixCost a
  | .h _ => {h := 1}
  | .x _ => {x := 1}
  | .cx _ _ => {cnot := 1}
  | .ccx _ _ _ => {toffoli := 1}
  | .phase _ _ => {rz := 1}
  | .radix r m => radixCost r m

theorem census_lower (M : LowGateResourceModel) (t : CircuitIR) :
    census M.radixReverse t = LowGate.resources M t.lower := by
  induction t <;> simp_all [census,lower,LowGate.resources]

theorem encoded_census (M : LowGateResourceModel) (g : LowGate) (t : CircuitIR)
    (h : encode g = some t) : census M.radixReverse t = LowGate.resources M g := by
  rw [census_lower,lower_encode g t h]

/-- The canonical tree is chronological. Adjoint nodes retain their exact
matched body, rather than relying on independently supplied reverse policies. -/
def json : CircuitIR → Lean.Json
  | .id => Lean.Json.mkObj [("op",.str "id")]
  | .seq a b => Lean.Json.mkObj [("op",.str "seq"),("body",.arr #[a.json,b.json])]
  | .adj a => Lean.Json.mkObj [("op",.str "adj"),("body",a.json)]
  | .h q => Lean.Json.mkObj [("op",.str "H"),("q",Lean.toJson q)]
  | .x q => Lean.Json.mkObj [("op",.str "X"),("q",Lean.toJson q)]
  | .cx c q => Lean.Json.mkObj [("op",.str "CNOT"),("ctrl",Lean.toJson c),("target",Lean.toJson q)]
  | .ccx c d q => Lean.Json.mkObj [("op",.str "Toffoli"),("c1",Lean.toJson c),("c2",Lean.toJson d),("target",Lean.toJson q)]
  | .phase q t => Lean.Json.mkObj [("op",.str "Phase"),("q",Lean.toJson q),
      ("num",.str (toString t.num)),("den",.str (toString t.den))]
  | .radix r m => Lean.Json.mkObj [("op",.str "RadixReverse"),("wires",Lean.toJson r.qubits),("split",Lean.toJson m)]

def document (t : CircuitIR) : Lean.Json := Lean.Json.mkObj
  [("schema",.str "forshor-hybrid.circuit/v1"),("angle_unit",.str "pi"),
   ("bit_order",.str "lsb_first"),("circuit",t.json)]

#print axioms encode_lower
#print axioms lower_encode
#print axioms census_lower
#print axioms encoded_census
end CircuitIR
end Hybrid
