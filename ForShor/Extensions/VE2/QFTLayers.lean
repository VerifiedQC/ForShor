/-
Provenance (VE-2, item 4 statement layer: truncated parity-gradient QFT layers; by hand, Props only). IF source:
PR:30 (PROOF.2026-10-11T094000.md: "Truncating a layer at precision b costs π(2^{-min(b,full)} − 2^{-full}). The
bound centers each omitted gate by a global scalar"), OB:43–48 (`qft_error`, the pinned layer census; here
`Budget.qftCensus`). Diagonal phase maps: VE-P9's `Leaf.DiagPhase` (turns), with `DiagNormClaim` proved.
-/
import ForShor.Extensions.VE2.Proofs.Leaf
import ForShor.Extensions.VE2.Budget

/-!
# Truncated QFT layers (VE-P11 targets)

A layer is a diagonal phase map. Truncating it at precision `p` drops turns `δ(b) ∈ [0, D]` on every basis ket.
For a layer of full width `f > p` whose dropped bits have weights `2^{−k}`, `p < k ≤ f`, this gives
`D = 2^{−p} − 2^{−f}` (`Budget.qftTerm p f`). Centering by the global phase `e^{2πi·D/2}` halves the spread.

* `LayerCentered` (C1): `‖E ψ − e^{2πi D/2} · T ψ‖ ≤ π · D · ‖ψ‖`.
* `LayeredCircuit` (C2, main): a circuit alternating norm-preserving linear maps with layers, exact versus truncated,
  is within `π Σ_l D_l` of the exact one, up to the product of the centering phases.
* `CensusLayers` (C3): for IF's census at width `w` and precision `p` (`qftLayerWidths`), the `D_l` sum to
  `Budget.qftCensus w p`.
-/

namespace Shor.VE2.QFTLayers

open Shor Shor.VE2.Leaf

variable {qs : QSemantics}

/-- `T` truncates `E` by `δ(b) ∈ [0, D]` turns on every basis ket. -/
def LayerTrunc (E T : DiagPhase qs) (D : ℚ) : Prop :=
  ∀ b, 0 ≤ E.turn b - T.turn b ∧ E.turn b - T.turn b ≤ D

/-- The centering phase `e^{2πi·D/2}`. -/
noncomputable def center (D : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((D / 2 : ℚ) : ℝ) : ℂ))

/-- One stage: a norm-preserving linear map, then a layer (exact `E`, truncated `T`, spread `D`). -/
structure Stage (qs : QSemantics) where
  V : qs.State →ₗ[ℂ] qs.State
  V_norm : ∀ ψ, ‖V ψ‖ = ‖ψ‖
  E : DiagPhase qs
  T : DiagPhase qs
  D : ℚ
  trunc : LayerTrunc E T D

/-- The exact circuit (head stage first). -/
def exactRun : List (Stage qs) → qs.State → qs.State
  | [], ψ => ψ
  | s :: l, ψ => exactRun l (s.E.op (s.V ψ))

/-- The truncated circuit. -/
def truncRun : List (Stage qs) → qs.State → qs.State
  | [], ψ => ψ
  | s :: l, ψ => truncRun l (s.T.op (s.V ψ))

variable (qs) in
/-- **C1: one centered layer.** -/
def LayerCentered : Prop :=
  ∀ (E T : DiagPhase qs) (D : ℚ), LayerTrunc E T D →
    ∀ ψ : qs.State, ‖E.op ψ - center D • T.op ψ‖ ≤ Real.pi * (D : ℝ) * ‖ψ‖

variable (qs) in
/-- **C2 (main): a layered circuit.** -/
def LayeredCircuit : Prop :=
  ∀ (l : List (Stage qs)) (ψ : qs.State),
    ‖exactRun l ψ - (l.map fun s => center s.D).prod • truncRun l ψ‖ ≤
      Real.pi * ((l.map fun s => (s.D : ℝ)).sum) * ‖ψ‖

/-- IF's layer full widths at width `w` (OB:45): `w + 1` twice, then `w − i + 1` for `i < w − 1`. -/
def qftLayerWidths (w : ℕ) : List ℕ := [w + 1, w + 1] ++ (List.range (w - 1)).map fun i => w - i + 1

/-- **C3: the census.** -/
def CensusLayers : Prop :=
  ∀ w p : ℕ, ((qftLayerWidths w).map fun f => Budget.qftTerm p f).sum = Budget.qftCensus w p

end Shor.VE2.QFTLayers
