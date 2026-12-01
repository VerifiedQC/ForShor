import ForShor.ShorVerification.ElemGate.Program.Statement

/-!
# The design contract

`DesignParam` is what a submitter supplies: an adder and subtractor and a negation, as programs, with the scratch
each needs. `DesignParam.Correct` is what they must satisfy, stated with `Prog.Implements`; `DesignParam.LinearCost`
bounds their gates linearly in the width; `DesignParam.RenameInvariant` says they do not depend on which qubits they
are given.
-/

namespace Shor

open RegEncoding

/-- The programs a submitter supplies: an in-place adder and subtractor, and a negation, each over a clean scratch
register whose size is a function of the operand width. -/
structure DesignParam where
  /-- `add sub a b anc`: `a ← a + b mod 2 ^ w`, or `a ← a - b mod 2 ^ w` when `sub`, for `a`, `b` of width `w`,
  with scratch `anc`. -/
  add : Bool → (a b anc : Reg) → Prog
  /-- Scratch qubits `add` uses at width `w`. -/
  addAnc : ℕ → ℕ
  /-- `negate r anc`: `r ← -r mod 2 ^ w` for `r` of width `w`, with scratch `anc`. -/
  negate : (r anc : Reg) → Prog
  /-- Scratch qubits `negate` uses at width `w`. -/
  negateAnc : ℕ → ℕ

/-- `x + y`, or `x - y` when `sub`, modulo `2 ^ w`, for `y < 2 ^ w`. -/
def addMod (sub : Bool) (w x y : ℕ) : ℕ := if sub then (x + (2 ^ w - y)) % 2 ^ w else (x + y) % 2 ^ w

/-- What a submitted design must satisfy: on the basis states with clean scratch, each program writes its result
into the target register and leaves every other qubit, the scratch included, as it was. -/
structure DesignParam.Correct (D : DesignParam) (qs : QSemantics) [RegEncoding qs.Basis] [ElemGateClass qs]
    [MeasureClass qs] : Prop where
  add : ∀ (sub : Bool) (a b anc : Reg), Disjoint a b → Disjoint a anc → Disjoint b anc →
    regSize b = regSize a → regSize anc = D.addAnc (regSize a) →
    (D.add sub a b anc).Implements qs (fun β => toNat anc β = 0)
      (fun β => writeNat a (addMod sub (regSize a) (toNat a β) (toNat b β)) β)
  negate : ∀ (r anc : Reg), Disjoint r anc → regSize anc = D.negateAnc (regSize r) →
    (D.negate r anc).Implements qs (fun β => toNat anc β = 0)
      (fun β => writeNat r ((2 ^ regSize r - toNat r β) % 2 ^ regSize r) β)

/-- A design that does not depend on which qubits it is given: on registers renamed by an injective map, each program
is the program on the original registers, renamed by the same map. A design's programs can then be emitted once per
width, on placeholder registers, and renamed into place outside Lean. -/
def DesignParam.RenameInvariant (D : DesignParam) : Prop :=
  ∀ (ρ : ℕ → ℕ) (hρ : Function.Injective ρ),
    (∀ (sub : Bool) (a b anc : Reg),
      D.add sub (a.rename hρ) (b.rename hρ) (anc.rename hρ) = (D.add sub a b anc).rename ρ) ∧
    ∀ r anc : Reg, D.negate (r.rename hρ) (anc.rename hρ) = (D.negate r anc).rename ρ

/-- A design whose programs have at most `c * (width + 1)` gates, for one constant `c`. -/
def DesignParam.LinearCost (D : DesignParam) : Prop :=
  ∃ c : ℕ, (∀ (sub : Bool) (a b anc : Reg), (D.add sub a b anc).resources.gates ≤ c * (regSize a + 1)) ∧
    ∀ r anc : Reg, (D.negate r anc).resources.gates ≤ c * (regSize r + 1)

end Shor
