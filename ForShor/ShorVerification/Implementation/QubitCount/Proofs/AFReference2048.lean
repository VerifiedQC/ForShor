import ForShor.ShorVerification.Implementation.Lowerer.Reference.AFLayout
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The ancilla-free reference circuit at `n = 2048`: the peak recursion and the targets

**Design covered: the scratch comparator** (ForShor's reference circuit), AF square+strip sites,
through `PhaseProductLowerer.ofPolicyShaved` at the AF-tuned policy `AfPp2048` (negation `oneQubit`).

* `afPeak_recursion_2048` (proved by the kernel): at the reference widths (exponent 4095 or 4096,
  data 2048, work 2347, scratch 4398) the AF order-finding peak recursion is `3`, and one AF
  multiplication's is `3`: the Step-3 comparator (`step3Peak .oneQubit`); every AF site is `0`.
* `CoherentTarget2048` is the claim P-AF7 proves from `ReferencePeakAFStmt`: the AF reference circuit
  peaks at `xW + 8795 + 3`, i.e. **12,893** at `xW = 4095` (12,894 at 4096), D §2 "AF native +
  unsigned". `coherent_total_2048` is the arithmetic.
* The semiclassical figure is `SemiclassicalPeakAFStmt` at the reference registers: base
  `1 + 2049 + 2347 + 4398 + 1 = 8796` plus `3` = **8,799** (`semiclassical_total_2048`).

Upstream comparison (same widths, `RefPp2048`, scan): the plain reference circuit peaks at
`xW + 8795 + 23724` and the balanced one at `xW + 8795 + 936`
(`PolicyNumerals/RefPp2048.lean`).
-/

namespace Shor

namespace PhaseProductLowerer

namespace ReferenceAF

open QubitCount

/-- The AF lowerer of the AF-tuned reference policy. -/
abbrev afLowerer2048 : PhaseProductLowerer :=
  ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy

/-- **Kernel fact.** The AF peak recursions at the 2048 reference widths. -/
theorem afPeak_recursion_2048 :
    Rec.orderFindingPeakLAF afLowerer2048 AF.zeroWalk 4095 2048 2347 4398 = 3 ∧
      Rec.orderFindingPeakLAF afLowerer2048 AF.zeroWalk 4096 2048 2347 4398 = 3 ∧
      Rec.modMulPeakWithLAF afLowerer2048 AF.zeroWalk 2048 2347 4398 = 3 := by
  decide +kernel

/-- **The 2048 target (scratch comparator, coherent readout), ρ = 1.** -/
def CoherentTarget2048 : Prop := Reference2048PeakAFIs afLowerer2048 1 3

/-- The coherent total at exponent width 4095: 12,893. -/
theorem coherent_total_2048 : 4095 + 8795 + 3 = 12893 := rfl

/-- The semiclassical total: control 1, data with carry 2049, work 2347, scratch 4398, flag 1, plus
the AF multiplication's peak 3: 8,799. -/
theorem semiclassical_total_2048 : 1 + 2049 + 2347 + 4398 + 1 + 3 = 8799 := rfl

end ReferenceAF

end PhaseProductLowerer

end Shor
