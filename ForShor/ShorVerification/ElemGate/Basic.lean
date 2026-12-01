import ForShor.ShorVerification.Framework.Semantics.GateSemantics

/-!
# The elementary gate language

`ElemGate` is the language below `LowGate`: circuits built from `H`, `X`, `Phase`, `CNOT`, `Toffoli` and `SWAP`
by sequencing and adjoint. `ElemGateClass` is its semantic interface: an evaluator on states and the action of each
gate on a basis ket, with the laws `LowerGateClass` states for the five gates it shares. `ElemGate.gateCount` counts
the gates of a circuit, with no cost model. `ElemGate.rename ρ` replaces every qubit `q` by `ρ q`.
-/

universe u

namespace Shor

/-- The elementary gate language. -/
inductive ElemGate : Type
  | id : ElemGate
  | seq : ElemGate → ElemGate → ElemGate
  | adj : ElemGate → ElemGate
  | H : ℕ → ElemGate
  | X : ℕ → ElemGate
  | Phase : ℕ → Angle → ElemGate
  | CNOT : ℕ → ℕ → ElemGate
  | Toffoli : ℕ → ℕ → ℕ → ElemGate
  | SWAP : ℕ → ℕ → ElemGate
deriving Inhabited

/-- `U ;; V` runs `U`, then `V`. -/
infixr:80 " ;; " => ElemGate.seq
/-- Adjoint of an elementary gate. -/
prefix:90 "†" => ElemGate.adj

/-- The number of gates of an elementary circuit; a `SWAP`, a relabeling of two wires, counts as none. -/
def ElemGate.gateCount : ElemGate → ℕ
  | .id => 0
  | .seq U V => gateCount U + gateCount V
  | .adj U => gateCount U
  | .H _ | .X _ | .Phase _ _ | .CNOT _ _ | .Toffoli _ _ _ => 1
  | .SWAP _ _ => 0

/-- The circuit with every qubit `q` replaced by `ρ q`. -/
def ElemGate.rename (ρ : ℕ → ℕ) : ElemGate → ElemGate
  | .id => .id
  | .seq U V => .seq (U.rename ρ) (V.rename ρ)
  | .adj U => .adj (U.rename ρ)
  | .H q => .H (ρ q)
  | .X q => .X (ρ q)
  | .Phase q θ => .Phase (ρ q) θ
  | .CNOT c t => .CNOT (ρ c) (ρ t)
  | .Toffoli c₁ c₂ t => .Toffoli (ρ c₁) (ρ c₂) (ρ t)
  | .SWAP p q => .SWAP (ρ p) (ρ q)

open RegEncoding in
/-- The basis state with the bits of qubits `p` and `q` exchanged. -/
def swapBasis {Basis : Type u} [RegEncoding Basis] (p q : ℕ) (b : Basis) : Basis :=
  writeNat (qubitReg q) (if bit p b then 1 else 0) (writeNat (qubitReg p) (if bit q b then 1 else 0) b)

open RegEncoding in
/-- Semantic interface for the elementary gate language in a quantum semantics. -/
class ElemGateClass (qs : QSemantics) [RegEncoding qs.Basis] : Type where
  /-- The action of an elementary circuit on a state. -/
  evalE : ElemGate → qs.State → qs.State

  evalE_id : ∀ ψ, evalE .id ψ = ψ

  evalE_seq : ∀ U V ψ, evalE (U ;; V) ψ = evalE V (evalE U ψ)

  evalE_adj_apply : ∀ E ψ, evalE (†E) (evalE E ψ) = ψ

  evalE_add : ∀ E ψ φ, evalE E (ψ + φ) = evalE E ψ + evalE E φ

  evalE_smul : ∀ E (a : ℂ) ψ, evalE E (a • ψ) = a • evalE E ψ

  evalE_H_ket : ∀ q b, evalE (.H q) (qs.ket b) =
    (1 / Real.sqrt (2 : ℝ) : ℂ) • (qs.ket (writeNat (qubitReg q) 0 b) +
      (if bit q b then (-1 : ℂ) else 1) • qs.ket (writeNat (qubitReg q) 1 b))

  evalE_X_ket : ∀ q b, evalE (.X q) (qs.ket b) =
    qs.ket (writeNat (qubitReg q) (if bit q b then 0 else 1) b)

  evalE_Phase_ket : ∀ q θ b, evalE (.Phase q θ) (qs.ket b) =
    if bit q b then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) • qs.ket b else qs.ket b

  evalE_CNOT_ket : ∀ ctrl target b, evalE (.CNOT ctrl target) (qs.ket b) = qs.ket (cnotBasis ctrl target b)

  evalE_Toffoli_ket : ∀ c₁ c₂ target b,
    evalE (.Toffoli c₁ c₂ target) (qs.ket b) = qs.ket (toffoliBasis c₁ c₂ target b)

  evalE_SWAP_ket : ∀ p q b, evalE (.SWAP p q) (qs.ket b) = qs.ket (swapBasis p q b)

/-- `⟦E⟧ₑ ψ`: the elementary circuit `E` applied to the state `ψ`. -/
notation:100 "⟦" E "⟧ₑ " ψ:max => ElemGateClass.evalE (qs := _) E ψ

/-- Print `ElemGateClass.evalE E ψ` as `⟦E⟧ₑ ψ`. -/
@[app_unexpander ElemGateClass.evalE] def unexpandEvalE : Lean.PrettyPrinter.Unexpander
  | `($_ $E $ψ) => `(⟦$E⟧ₑ $ψ)
  | _ => throw ()

end Shor
