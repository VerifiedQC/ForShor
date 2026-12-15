import ProviderInstances
import Hybrid.AFSites

/-!
# The HRS-PP-hybrid with ancilla-free sites: provider, terms and the 4,399 peak (J5, P-AF7)

**Design covered: the HRS-PP-hybrid comparator** (`submittedComparator := .hrsPPHybrid`: no scratch
register), every phase product of the hybrid core ancilla-free, through an ancilla-free lowerer `L`
(need `0`; `PhaseProductLowerer.ofPolicyShaved P`):

* the **middle** `afMiddle L x z θ` is `PhaseProdUsingAF θ x z` lowered by `L`
  (`AF.lowerPhaseProdUsingAF`): no `PolicyPools`, no one-bit extensions;
* the **QFT and approximate-CT families** are the hybrid's own transforms over that middle
  (`scaledCT (afMiddle L) a`): every twiddle product is an AF site, so the families hold no
  workspace;
* the **roots** R1, R2 and R5 are the AF macro on the roots' registers, with the roots' angles
  (`AF.lowerCPhaseProdUsingAF` / `AF.lowerPhaseProdUsingAF`);
* the direct products P3, P4a/P4b/P4c are the middle.

`afProvider L ctx` is that `SiteProvider`, beside `policyProvider L pl r` (`ProviderInstances.lean`);
nothing upstream changes. With every term `0` (`afTerms`), the generic `core_peak_card` gives the
core's peak as its base: `data + work + 4` (control, flag, dataTop, Step-4 helper).

**At `n = 2048`** (data 2048, work 2347 = n + e, e = 299): **4,399** = 2n + e + 4
(`AFPeak2048Stmt`): D §2's floor with Ross–Selinger synthesis. With mixed-fallback synthesis the
engine adds its one measured ancilla (**4,400**). That holder is not modelled in Lean, so the Lean
label is 4,399.

The provider's two obligations (exactness on the pools' code, the per-site walks at `0`) are proved at
the configuration level in `ForShor/ShorVerification/Implementation/AF/Proofs/Hybrid.lean` (P-AF9:
`afProvider_exact`, `afProvider_walks`, `afBench2048`). The peak follows from the walks by `core_peak_card`
(`afPeak_of_walks`, proved here). Context-level forms of the two obligations, quantified over every
`ArithmeticContext` with no layout hypothesis, were stated here in round 5 and removed in round 7: they were
too strong (the control may lie in an operand, `oddPart` may be even, `work.width` may be `0`, and the walks
lacked `L.need = AF.zeroNeed`), and nothing used them.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

namespace AFProvider

/-- The ancilla-free middle: the unsigned product on the unextended registers, lowered by `L`. -/
def afMiddle (L : PhaseProductLowerer) : Middle := fun x z θ => AF.lowerPhaseProdUsingAF L θ x z

/-- Pools with no qubits: the AF provider needs none (its pool code is `True`). -/
def emptyPools : PolicyPools := ⟨Reg.empty, Reg.empty, by simp [Shor.Disjoint, Reg.empty]⟩

/-- **The ancilla-free site provider** of the hybrid core. -/
def afProvider (L : PhaseProductLowerer) (ctx : ArithmeticContext) : SiteProvider where
  qft1 := scaledCT (afMiddle L) 1
  qft2 := scaledCT (afMiddle L) 1
  qft5 := scaledCT (afMiddle L) 1
  cmpWide := scaledCT (afMiddle L) 1
  cmpCarry := scaledCT (afMiddle L) 1
  cmpAccum := scaledCT (afMiddle L) 1
  cmpLow := scaledCT (afMiddle L) 1
  cmpScaled := scaledCT (afMiddle L)
  site3 := afMiddle L
  site4 := afMiddle L
  load := AF.lowerCPhaseProdUsingAF L ctx.ctrl (step1Coefficient ctx.c ctx.N) ctx.data.active
    ctx.work.active
  subtract := AF.lowerPhaseProdUsingAF L (step2Coefficient ctx.N ctx.data ctx.work) ctx.work.active
    (dataCarry ctx)
  unload := AF.lowerCPhaseProdUsingAF L ctx.ctrl (step5Coefficient (coreK5 ctx) ctx.N) (dataCarry ctx)
    ctx.work.active

/-- The provider's terms: every site and every transform `0` (no sign bits, no reserve, no
workspace). Parallel of `policyTermsOf`. -/
def afTerms : CoreTerms where
  load := 0
  qft1 := 0
  qft2 := 0
  subtract := 0
  cmpWide := 0
  cmpCarry := 0
  site3 := 0
  cmpAccum := 0
  site4Low := 0
  cmpLowM := 0
  cmpLow := 0
  site4High := 0
  unload := 0
  qft5 := 0

/-- The AF terms total `0`. -/
theorem afTerms_total (high : Reg) : afTerms.total high = 0 := by
  simp [CoreTerms.total, afTerms, bodyTerm]

/-- **The AF hybrid core peaks at its base** (from the walks, by `core_peak_card`). -/
theorem afPeak_of_walks {L : PhaseProductLowerer} {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg))
    (hW : (afProvider L (configContext cfg)).Walks (configContext cfg) L.policy.negation afTerms)
    (iso : FullControlIsolated (configContext cfg)) :
    ((afProvider L (configContext cfg)).core cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 := by
  rw [SiteProvider.core_peak_card cfg profile hW iso, afTerms_total]

/-- **Statement (the 2048 target, HRS-PP-hybrid).** At data width 2048 and work width 2347 the AF
hybrid core peaks at **4,399** = 2n + e + 4 (Ross–Selinger synthesis; the engine's mixed-fallback
row adds one measured ancilla, 4,400). -/
def AFPeak2048Stmt (L : PhaseProductLowerer) : Prop :=
  ∀ {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)),
    (configContext cfg).data.width = 2048 → (configContext cfg).work.width = 2347 →
    FullControlIsolated (configContext cfg) →
    ((afProvider L (configContext cfg)).core cfg profile).peakQubitsFor L.policy.negation
      (hybridBase (configContext cfg)) = 4399

/-- `AFPeak2048Stmt` from the walks (proved here: the arithmetic `2048 + 2347 + 4 = 4399`). -/
theorem afPeak2048_of_walks {L : PhaseProductLowerer}
    (hW : ∀ {η : ℝ} (cfg : ModMulConfig η),
      (afProvider L (configContext cfg)).Walks (configContext cfg) L.policy.negation afTerms) :
    AFPeak2048Stmt L := by
  intro η cfg profile hd hw iso
  rw [afPeak_of_walks cfg profile (hW cfg) iso, hd, hw]

end AFProvider

end Hybrid
