import ScratchFreeConfig

/-!
# Smoke check for the scratch-free core (adapter lemma 16) at the N = 3 fixture

`integration/CoreFixture.lean`'s configuration (`ArithmeticAQFT.ValidCoreChecks.cfg`, scratch
13–25) with its scratch register forgotten (`ScratchFreeConfig.ofModMul`), pools `X = [3]`,
`Z = [12]` (`PolicyCoreFixture.pools`), the empty-band policy, roots from `Phases.ofFit`. The fit
premises are decided by the kernel on the scratch-free definitions directly. A basis state with the
old scratch qubit 13 set lies in the scratch-free input code but not in the old core input code, and
the core implements the specification on it.
-/

namespace Hybrid
open Shor ArithmeticAQFT

namespace ScratchFreeFixture

open ArithmeticAQFT.ValidCoreChecks PolicyCoreFixture

/-- The fixture with its scratch register forgotten. -/
noncomputable abbrev sfx : ScratchFreeConfig (1/4 : ℝ) := ScratchFreeConfig.ofModMul cfg

theorem profile : sfx.Profile := by
  change 2 ≤ 2 ∧ 3 < 2^2
  decide

set_option maxRecDepth 16384 in
theorem pools_fit : sfx.Pools pools := by decide +kernel

set_option maxRecDepth 16384 in
theorem sites_fit : sfx.SitesFit lowerer pools := by decide +kernel

set_option maxRecDepth 16384 in
theorem approx_fit : sfx.ApproxFit lowerer pools 1 1 1 := by decide +kernel

theorem capacity : sfx.LeafCapacity :=
  ScratchFreeConfig.leafCapacity_of cfg PolicyReachFixture.fixture_capacity

noncomputable def roots : sfx.Phases lowerer pools := ScratchFreeConfig.Phases.ofFit pools_fit sites_fit

theorem fixture_eval {ψ : Model.State} (hψ : ψ ∈ sfx.inputCode) :
    LowerGateClass.evalL (qs := Model.qs) (sfx.core lowerer profile pools roots) ψ = sfx.approxSpec ψ :=
  sfx.core_eval lowerer hP profile pools pools_fit sites_fit roots capacity hψ

theorem fixture_error : ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧ ∀ ψ ∈ sfx.inputCode,
    ‖evalLowCLM (sfx.approxCore lowerer profile pools roots 1 1 1) ψ - sfx.idealSpec ψ‖ ≤
      (stepErr K (1/4) + (ctBound (regSize sfx.work.active) 1 : ℝ) +
        2 * (ctBound (regSize (sfx.data.grow 1).active) 1 : ℝ) +
        (ctBound (regSize sfx.work.active) 1 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := ScratchFreeConfig.approxCore_error
  exact ⟨K, hK, hmax, fun ψ hψ =>
    h _ sfx profile lowerer hP pools pools_fit sites_fit 1 1 1 approx_fit roots capacity ψ hψ⟩

theorem fixture_peak :
    (sfx.core lowerer profile pools roots).peakQubitsFor lowerer.policy.negation sfx.base =
      12 + (hybridPhasePeaks P 2 6 sfx.valuation).foldr max 0 :=
  sfx.core_peak_card hP (PhaseProductLowerer.ofPolicyFacts P) profile pools pools_fit sites_fit roots

/-- A basis state with the old scratch qubit 13 set: in the scratch-free code, not in the old. -/
def dirtyBasis : Model.ModelBasis := fun q => decide (q = 13)

theorem dirty_mem : Model.ket dirtyBasis ∈ sfx.inputCode :=
  Frame.ket_mem_retainedCode ⟨by decide, by decide⟩

theorem dirty_not_old : Model.ket dirtyBasis ∉ coreInputCode (configContext cfg) := by
  intro h
  have hb : CoreBasisInput (configContext cfg) dirtyBasis :=
    Frame.mem_retainedCode.mp h dirtyBasis (by simp [Model.ket])
  exact absurd (hb.2 13 (by decide)) (by decide)

theorem dirty_eval :
    LowerGateClass.evalL (qs := Model.qs) (sfx.core lowerer profile pools roots) (Model.ket dirtyBasis) =
      sfx.approxSpec (Model.ket dirtyBasis) :=
  fixture_eval dirty_mem

#print axioms pools_fit
#print axioms sites_fit
#print axioms approx_fit
#print axioms roots
#print axioms fixture_eval
#print axioms fixture_error
#print axioms fixture_peak
#print axioms dirty_mem
#print axioms dirty_not_old
#print axioms dirty_eval

end ScratchFreeFixture

end Hybrid
