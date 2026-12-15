import ForShor.Extensions.HRSHybrid.ShaveCertificate
import ForShor.ShorVerification.Implementation.Reference.Contract

/-!
# The coherent AF hybrid's qubit count at 2048 (statement; package P-AF14)

P-AF9 proved the measured AF hybrid's peak (the core's, 4,399). The coherent AF hybrid
(`ShaveCert.afCoherentHybrid`, what `forshor_policy_submission` prints for `.shave` + `.hrsPPHybrid` with the
coherent readout) keeps the whole exponent register live beside every core.

**The count.** From the live set `x ∪ data ∪ work ∪ {flag, carry, Step-4 helper}` (the hybrid's
`coherentLive`), each AF core walks at `+0` (`afTerms`, `afProvider_walks`). The final inverse exponent QFT,
lowered through `ofPolicyShaved P`, peaks at `+2` (its two extension bits; `Rec.qftPeakOf` of the lowerer's zero
need). The hybrid's generic `coherentCircuit_walk` makes the circuit's peak `|live| + max (0, 2)`:

  `xW + (2048 + 2347 + 3) + 2` = **8,495** at the reference exponent width `xW = 4,095` (8,496 at 4,096).

This is the form of the hybrid's `coherentHybrid2048_peak` (the policy core) with the AF core's term `0`.

`AFHybridCoherentPeak2048Stmt` states it for every admissible policy and every odd 2048-bit modulus.
**Proof open: package P-AF14.**
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount

/-- The coherent AF hybrid's live set on the reference layout: the exponent register, data, work, the flag, the
data carry and the Step-4 helper (`coherentLive` of the hybrid). -/
def coherentLiveAt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let ctx := refContextL Lw inst m 1 (Lay.x.active.qubits.headD 0)
  regQubitSet Lay.x.active ∪ regQubitSet Lay.data.active ∪ regQubitSet Lay.work.active ∪
    {Lay.flag, dataTop ctx, step4Helper ctx}

/-- **Statement (P-AF14).** At every odd 2048-bit modulus, the printed coherent AF hybrid returns to its live set and
peaks at `xW + 4,398 + 2` (8,495 at `xW = 4,095`). -/
def AFHybridCoherentPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      ∀ hq : (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK
        (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m2048).x,
      (coherentLiveAt P inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afCoherentHybrid P inst m2048 hq) true (coherentLiveAt P inst m2048) = coherentLiveAt P inst m2048 ∧
        (afCoherentHybrid P inst m2048 hq).peakQubitsFor (PhaseProductLowerer.ofPolicyShaved P).policy.negation
            (coherentLiveAt P inst m2048) =
          referenceXWidth inst + 4398 + 2

end ShaveCert
end HRSHybrid
end IR
end Shor
