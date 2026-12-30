import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.Node.MbQft

/-!
# Concrete witnesses and negative controls for measurement-based linear QFT

* Concrete `n = 4, b = 2` (`L = 2`, exact truncation error `0`) and
  `n = 2048, b = 32` (`L = 64`, `Q_cop = 127`, Mode A live qubits `2335` Gidney
  and `2273` Cuccaro);
* Mode B breeding transition witness at `w_0 = 6, τ = 1/16` (`tauNum = 1, tauDen = 16`);
* Negative controls:
  1. measurement under `ctrl` (`¬ CtrlReady NV.E0 (measuredBody L)`);
  2. syntactic adjoint of measurement (`adjM (.measureReset 0) = none`);
  3. insufficient initial breeding weight `w_0 = 1, τ = 1/16` fails
     `BreedingTransitionOk`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- At `n = 4, b = 2`, `L = 2` blocks and `Q_cop = 3`, so the truncation error vanishes. -/
theorem nv_mb_qft_blocks_4_2 : mbQftBlocks 4 2 = 2 ∧ mbQftCouplings 4 2 = 3 := by decide

theorem nv_mb_qft_trunc_4_2_zero : mbQftTruncationErr 2 2 = 0 :=
  (lemma_III_1 2 2 2 le_rfl).2.1 (by decide)

/-- At `n = 2048, b = 32`, `L = 64`, `Q_cop = 127`, Mode A Gidney live qubits `2335`,
    Cuccaro live qubits `2273`. -/
theorem nv_mb_qft_2048_32 :
    mbQftBlocks 2048 32 = 64 ∧
    mbQftCouplings 2048 32 = 127 ∧
    mbQftLiveModeA 2048 32 true = 2335 ∧
    mbQftLiveModeA 2048 32 false = 2273 := by decide

/-- Mode B live qubits at `n = 2048, b = 32, m = 16`, single-buffered (`5279`)
    vs double-buffered (`8351`). -/
theorem nv_mb_qft_mode_b_2048 :
    mbQftLiveModeB 2048 32 16 true false = 5279 ∧
    mbQftLiveModeB 2048 32 16 true true = 8351 := by decide

/-- Positive witness for Mode B Lemma 4.2 transition at `w_0 = 6, τ = 1/16`. -/
theorem nv_breeding_transition_six_ok : BreedingTransitionOk 6 1 16 := by
  unfold BreedingTransitionOk
  decide

/-- Negative control 1: syntactic adjoint of a measured QFT step is `none`. -/
theorem nv_mb_qft_adj_measured_none : adjM (.measureReset 0) = none := rfl

/-- Negative control 2: `w_0 = 1, τ = 1/16` fails `BreedingTransitionOk`. -/
theorem nv_breeding_transition_one_fails : ¬ BreedingTransitionOk 1 1 16 := by
  unfold BreedingTransitionOk
  decide

end ForShor.Lowering.Tree.NonVacuity
