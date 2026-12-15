/-
Provenance (VE-2, the phase-gradient catalyst; by hand, statement layer). IF source: streamed_full:15–26, 48–49
(H then ZPow(−2^{−i}) on bit i), PR "Deterministic phases, QFT, and catalyst", OB:94, ES:18.
-/
import ForShor.Extensions.VE2.Erase

/-!
# The phase-gradient catalyst (VE-P8 targets)

`gradState B b = 2^{-w/2} Σ_{k<2^w} e^{−2πi k/2^w} |b with B := k⟩` (`w = |B|`). IF prepares it with a Hadamard and
the phase `ZPow(−2^{i+1−w})` on bit `i` (`prepGrad`), and realises every phase site by adding a register into it.

* `GradPrep` (C1): `prepGrad B` sends a ket with `B = 0` to `gradState B`.
* `GradKick` (C2): adding `±2^sh · src` into `B` (ForShor's `Gate.AddScaled`) multiplies `gradState` by
  `e^{2πi (±2^sh · src)/2^w}` (`src` read two's-complement, as `AddScaled` does).
* `GradRows` (C3, main): a list of such rows multiplies it by `e^{2πi (Σ ±2^sh) · src / 2^w}`: a dyadic phase
  site is exact on the catalyst.
-/

open Shor

namespace Shor.VE2.Grad

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- The phase-gradient state on `B`, the other qubits as in `b`. -/
noncomputable def gradState (B : Reg) (b : qs.Basis) : qs.State :=
  ∑ k ∈ Finset.range (2 ^ B.width),
    ((((1 / Real.sqrt (2 ^ B.width) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ B.width : ℝ) * Complex.I)) •
      qs.ket (RegEncoding.writeNat B k b))

/-- IF's preparation: on bit `i` of `B`, a Hadamard then `Phase(−2^(i+1)/2^w)` (units of `π`). -/
def prepGrad (B : Reg) : LowGate :=
  (List.range B.width).foldl
    (fun acc i => acc ;; (LowGate.H (W1.Lookup.qAt B i) ;;
      LowGate.Phase (W1.Lookup.qAt B i) (-(2 ^ (i + 1) : ℚ) / 2 ^ B.width))) LowGate.id

/-- A list of rows `(shift, negate)`: each adds `±2^shift · src` into `B`. -/
def rowsGate (B src : ExtReg) : List (ℕ × Bool) → Gate
  | [] => Gate.id
  | (sh, ng) :: l => Gate.AddScaled B src ng sh ;; rowsGate B src l

/-- The signed weight `Σ ±2^shift` of a row list. -/
def rowsWeight : List (ℕ × Bool) → ℤ
  | [] => 0
  | (sh, ng) :: l => (if ng then (-1 : ℤ) else 1) * 2 ^ sh + rowsWeight l

/-- The kickback phase `e^{2πi a / 2^w}`. -/
noncomputable def kick (w : ℕ) (a : ℤ) : ℂ := Complex.exp ((2 * Real.pi * (a : ℝ) / 2 ^ w : ℝ) * Complex.I)

variable (qs) in
/-- **C1: the preparation.** -/
def GradPrep [LowerGateClass qs] : Prop :=
  ∀ (B : Reg) (b : qs.Basis), RegEncoding.toNat B b = 0 →
    LowerGateClass.evalL (prepGrad B) (qs.ket b) = gradState B b

variable (qs) in
/-- **C2: one row kicks back.** -/
def GradKick [GateSemanticsCore qs] : Prop :=
  ∀ (B src : ExtReg) (ng : Bool) (sh : ℕ) (b : qs.Basis), ExtReg.ActiveDisjoint B src →
    qs.eval (Gate.AddScaled B src ng sh) (gradState B.active b) =
      kick B.active.width ((if ng then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b) • gradState B.active b

variable (qs) in
/-- **C3 (main): a row list kicks back its total weight.** -/
def GradRows [GateSemanticsCore qs] : Prop :=
  ∀ (B src : ExtReg) (rows : List (ℕ × Bool)) (b : qs.Basis), ExtReg.ActiveDisjoint B src →
    qs.eval (rowsGate B src rows) (gradState B.active b) =
      kick B.active.width (rowsWeight rows * extToInt src b) • gradState B.active b

end Shor.VE2.Grad
