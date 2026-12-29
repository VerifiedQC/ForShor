import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.Node.MultiplierProviders

/-!
# Concrete witnesses and negative controls for multiplier providers (`quotient_stream`, `split_step_compare`)

* `quotient_stream` witnesses at `n = 128`, `n = 2048` (`4413` live qubits), and
  `n = 16384`;
* `split_step_compare` witnesses at `n = 128`, `n = 2048` (`10506` grow live
  qubits and `8945` ancilla-free live qubits), and `n = 16384`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Concrete `quotient_stream` witnesses at `n = 128`, `n = 2048`, and `n = 16384`. -/
theorem nv_quotient_live_width_128 :
    quotientIndexWidth 147 = 8 ∧ quotientLiveWidth 128 147 = 289 := by decide

theorem nv_quotient_live_width_2048 :
    quotientIndexWidth 2347 = 12 ∧ quotientCleanPeak 2347 = 14 ∧
    quotientLiveWidth 2048 2347 = 4413 := by decide

theorem nv_quotient_live_width_16384 :
    quotientIndexWidth 18779 = 15 ∧ quotientLiveWidth 16384 18779 = 35184 := by decide

/-- Concrete `split_step_compare` witnesses at `n = 128`, `n = 2048` (`10506` grow,
    `8945` ancilla-free), and `n = 16384`. -/
theorem nv_split_widths_128 :
    (splitLoWidth 128 147, splitHiWidth 128 147) = (139, 139) := by decide

theorem nv_split_widths_2048 :
    (splitLoWidth 2048 2347, splitHiWidth 2048 2347) = (2199, 2199) ∧
    splitLiveWidth 2048 2347 1 898 898 1709 = 10506 ∧
    splitLiveWidth 2048 2347 1 0 0 148 = 8945 := by decide

theorem nv_split_widths_16384 :
    (splitLoWidth 16384 18779, splitHiWidth 16384 18779) = (17583, 17583) := by decide

end ForShor.Lowering.Tree.NonVacuity
