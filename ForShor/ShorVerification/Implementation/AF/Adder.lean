import ForShor.ShorVerification.Framework.AbstractMachine.Gates

/-!
# Ancilla-free phase products: the gate-op language, Cuccaro halves and taps (D8, D9)

An ancilla-free node body is a list of `AF.Op`s: CNOTs and Toffolis (the in-place Cuccaro adders),
taps (a phase `θ · a · b` on two bits, as a 1×1 `SignedPhaseProd`: a 1-bit two's-complement value is
`-bit`, so the product reads `(-a)(-b) = ab`), controlled taps (1×1 `CSignedPhaseProd`), and
children (a signed phase product on two registers, lowered recursively). `Op.gate` is the `Gate` an
op stands for and `opsGate` the sequence.

The Cuccaro halves are the oracle's (`build_scope/oracle/gates.py`, Cuccaro et al. 2004):
`MAJ(c,b,a) = CNOT(a,b) CNOT(a,c) Tof(c,b,a)`, `UMA(c,b,a) = Tof(c,b,a) CNOT(a,c) CNOT(c,b)`; between
`majHalf A B cin` and `umaHalf A B cin` the wire `A[m-1]` holds the carry out of `A + B + cin`, and
after both `B = (A + B + cin) mod 2^m` with `A` and `cin` restored. Every gate here is self-inverse,
so the inverse of a list is its reverse.

Children carry a point index `l` (the tree route chooses each child's lowering by it); it does not
enter the gate.
-/

namespace Shor
namespace AF

/-- The one-qubit register on `q`, with no reserve (a tap operand). -/
def bitReg (q : ℕ) : ExtReg := ExtReg.ofReg (Reg.singleton q)

/-- One op of an ancilla-free node body. -/
inductive Op where
  /-- `t ^= c`. -/
  | cnot (c t : ℕ)
  /-- `t ^= a ∧ b`. -/
  | tof (a b t : ℕ)
  /-- Phase `θ · a · b`. -/
  | tap (θ : Angle) (a b : ℕ)
  /-- Phase `θ · c · a · b`. -/
  | ctap (θ : Angle) (c a b : ℕ)
  /-- Signed phase product `θ · ⟦X⟧ · ⟦Z⟧` of the child of point `l`. -/
  | child (l : ℕ) (θ : Angle) (X Z : Reg)
  /-- The same, controlled by `c`. -/
  | cchild (l : ℕ) (c : ℕ) (θ : Angle) (X Z : Reg)
  deriving Inhabited

/-- The gate an op stands for. -/
def Op.gate : Op → Gate
  | .cnot c t => Gate.CNOT c t
  | .tof a b t => Gate.Toffoli a b t
  | .tap θ a b => Gate.SignedPhaseProd θ (bitReg a) (bitReg b)
  | .ctap θ c a b => Gate.CSignedPhaseProd c θ (bitReg a) (bitReg b)
  | .child _ θ X Z => Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
  | .cchild _ c θ X Z => Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)

/-- The gate of an op list: `o₁ ;; o₂ ;; … ;; id`. -/
def opsGate : List Op → Gate
  | [] => Gate.id
  | o :: os => o.gate ;; opsGate os

/-- Qubit `i` of a qubit list (`0` past the end; never read there by the node programs). -/
def qAt (A : List ℕ) (i : ℕ) : ℕ := A.getD i 0

/-- Carry wire into position `i` of a ripple over `A`: `cin` at `0`, else `A[i-1]`. -/
def carryWire (A : List ℕ) (cin i : ℕ) : ℕ := if i = 0 then cin else qAt A (i - 1)

/-- The MAJ half of the Cuccaro adder `B += A + cin` (positions `0 … m-1`, `m = |A|`). -/
def majHalf (A B : List ℕ) (cin : ℕ) : List Op :=
  (List.range A.length).flatMap fun i =>
    [.cnot (qAt A i) (qAt B i), .cnot (qAt A i) (carryWire A cin i),
      .tof (carryWire A cin i) (qAt B i) (qAt A i)]

/-- The UMA half (positions `m-1 … 0`). -/
def umaHalf (A B : List ℕ) (cin : ℕ) : List Op :=
  (List.range A.length).reverse.flatMap fun i =>
    [.tof (carryWire A cin i) (qAt B i) (qAt A i), .cnot (qAt A i) (carryWire A cin i),
      .cnot (carryWire A cin i) (qAt B i)]

/-- The Cuccaro add with no carry out: the top position's MAJ·UMA collapses to
`CNOT(a,b) CNOT(c,b)` (`oracle/gates.add_nocarry`). Used by the returns. -/
def addNoCarry (A B : List ℕ) (cin : ℕ) : List Op :=
  let m := A.length
  majHalf (A.take (m - 1)) (B.take (m - 1)) cin ++
    [.cnot (qAt A (m - 1)) (qAt B (m - 1)), .cnot (carryWire A cin (m - 1)) (qAt B (m - 1))] ++
    umaHalf (A.take (m - 1)) (B.take (m - 1)) cin

/-- A block of taps `Σ_p θ_p · b · p` (`oracle/pp_af.Taps.block`): plain taps, or controlled taps
(the `ccp` form: one `CCPhase` per tap) when a control is given. No tap is dropped for its angle. -/
def tapBlock (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) : List Op :=
  match ctrl with
  | none => lst.map fun pθ => .tap pθ.2 b pθ.1
  | some c => lst.map fun pθ => .ctap pθ.2 c b pθ.1

end AF
end Shor
