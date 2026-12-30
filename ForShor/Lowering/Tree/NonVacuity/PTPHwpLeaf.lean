import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.PTPHwpLeaf
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform

/-!
# Concrete witnesses and negative controls for `PTPHwpLeaf`

* Concrete chunk AND, rotation, and scratch counts at `m = 4, 8, 16`.
* Concrete coherent (`8 T/AND`) vs measured (`4 T/AND`) site T counts under a
  sampled-mean table witness at `n = 128`, `n = 2048`, and `n = 16384`.
* Concrete width-range witnesses `inRange 128`, `inRange 2048`, `inRange 16384`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Concrete `SampledMeanTable` witness. -/
def sampledMeanWitness : SampledMeanTable where
  meanT := fun k => 3 * (k : ℚ) + 1
  pos := by intro k; positivity

/-- Concrete chunk counts for `m = 4, 8, 16`. -/
theorem nv_hwp_chunks :
    (hwpChunkAnds 4 = 3 ∧ hwpChunkRotations 4 = 3 ∧ hwpChunkScratch 4 = 7) ∧
    (hwpChunkAnds 8 = 7 ∧ hwpChunkRotations 8 = 4 ∧ hwpChunkScratch 8 = 15) ∧
    (hwpChunkAnds 16 = 15 ∧ hwpChunkRotations 16 = 5 ∧ hwpChunkScratch 16 = 31) := by
  decide

/-- Coherent (`measured = false`, 8 T/AND) vs measured (`measured = true`, 4 T/AND)
unit and T counts at `n = 128, 2048, 16384`. -/
theorem nv_hwp_coherent_vs_measured_128_2048_16384 :
    inRange 128 ∧ inRange 2048 ∧ inRange 16384 ∧
    hwpTotalUnits false 16 7 = 46 ∧
    hwpTotalUnits true 16 7 = 23 ∧
    hwpSiteTExact sampledMeanWitness false 16 7 13 8 = 509 ∧
    hwpSiteTExact sampledMeanWitness true 16 7 13 8 = 417 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    (unfold hwpSiteTExact hwpTotalUnits sampledMeanWitness; norm_num)

end ForShor.Lowering.Tree.NonVacuity
