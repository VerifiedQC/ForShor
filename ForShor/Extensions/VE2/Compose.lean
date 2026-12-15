/-
Provenance (VE-2, items 5–7 statement layer: error composition, catalyst lifetimes, readout windows; by hand,
Props only). IF source: PR "Composable output metric" (PROOF.2026-10-11T094000.md:36–38: ideal prefixes and actual
suffixes, measurement/reset/trace contract D, TV ≤ Σ terms), PR:34 (catalyst charged once per lifetime by
contractivity). ForShor pattern: `Readout/Proofs/Approx.lean` (`l2_readout_sub_le`, `sum_abs_recordProb_sub_le`),
here for `MGateX` programs and any step list.
-/
import ForShor.Extensions.VE2.MGateXLaws

/-!
# Error composition for `MGateX` programs (VE-P12 targets)

A branching state `ψ : MState qs` has mass `Σ_r ‖ψ r‖²`. `mnorm ψ = √(Σ'_r ‖ψ r‖²)`; `lawDist u v = Σ'_r |p_u(r) − p_v(r)|`
(ℓ¹ distance of the record laws, = 2·TV).

* `EvalSub` (C1): `MGateX.eval` commutes with subtraction (linearity on branching states).
* `Contract` (C2): an `Isom` program preserves the mass of a difference: measurement, reset and record-controlled
  isometries never increase the distance between two runs.
* `Telescope` (C3, main): for a step list run from `ψ₀`, if each actual step is within `ε_k` (in `mnorm`) of the
  ideal step **on the ideal prefix state** and every actual step is `Isom`, the actual and ideal runs are within
  `Σ ε_k`. A catalyst whose preparation is off by `ε` is one such step: charged once (PR:34).
* `LawDist` (C4): two unit-mass states have `lawDist ≤ 2 · mnorm (u − v)`.
* `ComposeTV` (C5): C3 + C4: `lawDist(actual, ideal) ≤ 2 Σ ε_k`, i.e. TV ≤ Σ ε_k.
-/

namespace Shor.VE2.Compose

open Shor Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-- `mnorm ψ = √(Σ'_r ‖ψ r‖²)`. -/
noncomputable def mnorm (ψ : MState qs) : ℝ := Real.sqrt (∑' r, ‖ψ r‖ ^ 2)

/-- The ℓ¹ distance of the record laws. -/
noncomputable def lawDist (u v : MState qs) : ℝ := ∑' r, |recordProb u r - recordProb v r|

/-- Run a step list in order. -/
noncomputable def runSteps : List MGateX → MState qs → MState qs
  | [], ψ => ψ
  | a :: l, ψ => runSteps l (a.eval ψ)

/-- The ideal prefix state before step `k`. -/
noncomputable def prefixState (ideal : List MGateX) (ψ₀ : MState qs) (k : ℕ) : MState qs :=
  runSteps qs (ideal.take k) ψ₀

/-- Finite mass. -/
def Mass (ψ : MState qs) : Prop := Summable fun r => ‖ψ r‖ ^ 2

/-- **C1.** -/
def EvalSub : Prop := ∀ (P : MGateX) (ψ φ : MState qs), P.eval (ψ - φ) = P.eval ψ - P.eval φ

/-- **C2.** -/
def Contract : Prop :=
  ∀ (P : MGateX), P.Isom qs → ∀ ψ φ : MState qs, Mass qs (ψ - φ) →
    Mass qs (P.eval ψ - P.eval φ) ∧ mnorm qs (P.eval ψ - P.eval φ) = mnorm qs (ψ - φ)

/-- **C3 (main): telescoping with ideal prefixes and actual suffixes.** -/
def Telescope : Prop :=
  ∀ (ideal actual : List MGateX) (ε : ℕ → ℝ) (ψ₀ : MState qs),
    ideal.length = actual.length → Mass qs ψ₀ →
    (∀ a ∈ ideal, a.Isom qs) → (∀ a ∈ actual, a.Isom qs) →
    (∀ k, k < ideal.length →
      mnorm qs ((actual.getD k (.unitary Gate.id)).eval (prefixState qs ideal ψ₀ k) -
        (ideal.getD k (.unitary Gate.id)).eval (prefixState qs ideal ψ₀ k)) ≤ ε k) →
    mnorm qs (runSteps qs actual ψ₀ - runSteps qs ideal ψ₀) ≤ ∑ k ∈ Finset.range ideal.length, ε k

/-- **C4.** -/
def LawDist : Prop :=
  ∀ u v : MState qs, HasSum (recordProb u) 1 → HasSum (recordProb v) 1 →
    lawDist qs u v ≤ 2 * mnorm qs (u - v)

/-- **C5: TV ≤ Σ ε_k** for unit-norm inputs. -/
def ComposeTV : Prop :=
  ∀ (ideal actual : List MGateX) (ε : ℕ → ℝ) (ψ₀ : qs.State), ‖ψ₀‖ = 1 →
    ideal.length = actual.length →
    (∀ a ∈ ideal, a.Isom qs) → (∀ a ∈ actual, a.Isom qs) →
    (∀ k, k < ideal.length →
      mnorm qs ((actual.getD k (.unitary Gate.id)).eval (prefixState qs ideal (MState.init ψ₀) k) -
        (ideal.getD k (.unitary Gate.id)).eval (prefixState qs ideal (MState.init ψ₀) k)) ≤ ε k) →
    lawDist qs (runSteps qs actual (MState.init ψ₀)) (runSteps qs ideal (MState.init ψ₀)) ≤
      2 * ∑ k ∈ Finset.range ideal.length, ε k

/-- A `LowGate` acts as the identity on the qubits `S`: it commutes with their outcome projectors, `X` and `H`. -/
def SiteOff (G : LowGate) (S : List ℕ) : Prop :=
  ∀ q ∈ S, ∀ φ : qs.State,
    (∀ o, MeasureClass.measProj (qs := qs) (qubitReg q) o (LowerGateClass.evalL G φ) =
      LowerGateClass.evalL G (MeasureClass.measProj (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (LowerGateClass.evalL G φ) = LowerGateClass.evalL G (qs.eval (Gate.X q) φ) ∧
    qs.eval (Gate.H q) (LowerGateClass.evalL G φ) = LowerGateClass.evalL G (qs.eval (Gate.H q) φ)

end Shor.VE2.Compose
