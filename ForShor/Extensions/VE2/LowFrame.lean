/-
Handoff (lane ve, uncommitted): the `LowGate` frame lemmas that both window assemblies need. Intended path:
ForShor/Extensions/VE2/LowFrame.lean. Statements only (`Prop`s); see HANDOFF.md for the proof route.
-/
import ForShor.Extensions.VE2.Proofs.GradQFT

/-!
# Frame lemmas for VE-P18's `LowGate` fragment (`sf_IsoFrag`: `id`, `;;`, `H`, `CNOT`, `Phase`)

* `fragWires L`: the qubits a fragment mentions.
* `fragInv L`: its syntactic inverse (reverse order, `Phase q (−θ)`; `H`, `CNOT` self-inverse).
* `FragInvClaim` (F1): `evalL (fragInv L) ∘ evalL L = id = evalL L ∘ evalL (fragInv L)`. Hence
  `evalL (LowGate.adj L) = evalL (fragInv L)`, from `LowerGateClass.evalL_adj_apply` and surjectivity.
* `FragOffClaim` (F2): for a qubit `q ∉ fragWires L`, `evalL L` commutes with `measProj (qubitReg q) o`, `X q`
  and `H q`. This is the linear-map form of `W1.ActsOff` used by `QroamConj.MapActsOff` and `Compose.SiteOff`.
* `FragAdjOffClaim` (F3): the same for `LowGate.adj L` (from F1 and F2 applied to `fragInv L`).

Uses: the pgQFTs in `winC`/`winX` are off the bank, flag, fq, A, anc and the U4 workspace. They preserve every
`CleanClosure` of a predicate on those bits, and the auxiliary slots commute past them.
-/

open Shor

namespace Shor.VE2.GradQFT

/-- The qubits a fragment `LowGate` mentions (other constructors: none; they are outside the fragment). -/
def fragWires : LowGate → List ℕ
  | .seq U V => fragWires U ++ fragWires V
  | .H q => [q]
  | .Phase q _ => [q]
  | .CNOT c t => [c, t]
  | _ => []

/-- The syntactic inverse of a fragment `LowGate`. -/
def fragInv : LowGate → LowGate
  | .seq U V => .seq (fragInv V) (fragInv U)
  | .Phase q θ => .Phase q (-θ)
  | L => L

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- **F1.** -/
def FragInvClaim : Prop :=
  ∀ L : LowGate, sf_IsoFrag L → ∀ ψ : qs.State,
    LowerGateClass.evalL (fragInv L) (LowerGateClass.evalL L ψ) = ψ ∧
      LowerGateClass.evalL L (LowerGateClass.evalL (fragInv L) ψ) = ψ

/-- **F2.** -/
def FragOffClaim [GateSemanticsFacts qs] : Prop :=
  ∀ L : LowGate, sf_IsoFrag L → ∀ q, q ∉ fragWires L → ∀ φ : qs.State,
    (∀ o, MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL L φ) =
      LowerGateClass.evalL L (MeasureClass.measProj (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (LowerGateClass.evalL L φ) = LowerGateClass.evalL L (qs.eval (Gate.X q) φ) ∧
    qs.eval (Gate.H q) (LowerGateClass.evalL L φ) = LowerGateClass.evalL L (qs.eval (Gate.H q) φ)

/-- **F3.** -/
def FragAdjOffClaim [GateSemanticsFacts qs] : Prop :=
  ∀ L : LowGate, sf_IsoFrag L → ∀ q, q ∉ fragWires L → ∀ φ : qs.State,
    (∀ o, MeasureClass.measProj (qubitReg q) o (LowerGateClass.evalL (LowGate.adj L) φ) =
      LowerGateClass.evalL (LowGate.adj L) (MeasureClass.measProj (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (LowerGateClass.evalL (LowGate.adj L) φ) =
      LowerGateClass.evalL (LowGate.adj L) (qs.eval (Gate.X q) φ) ∧
    qs.eval (Gate.H q) (LowerGateClass.evalL (LowGate.adj L) φ) =
      LowerGateClass.evalL (LowGate.adj L) (qs.eval (Gate.H q) φ)

/-- The wires of IF's parity-gradient QFT are its wire list. -/
def PgWiresClaim : Prop := ∀ (ws : List ℕ) (b : ℕ), ∀ q ∈ fragWires (pgQFT ws b), q ∈ ws

end Shor.VE2.GradQFT
