import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid

/-!
# The measured AF hybrid's qubit count at 2048 (the printed circuit, policy and tree forms)

`afPeak2048_shaved` (P-AF9) is one core's peak. These statements are about the printed measured circuits
`afMeasuredHybrid P inst m2048` and `afTreeMeasuredHybrid P t inst m2048` (`initY1`, then `referenceXWidth` rounds of
H / core / ffPhase / H / measure-reset on the reference control). From the hybrid base of the reference context (the
control, the flag, data, the data carry, work, the Step-4 helper: `measuredBaseAt`), each circuit returns to the base and
peaks at its size, 4,399 at every 2048-bit modulus. Proofs: `Proofs/ShaveMeasuredPeak.lean`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount

/-- The measured circuit's live base: the hybrid base of the reference context at the reference control. -/
def measuredBaseAt (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  hybridBase (refContextL Lw inst m 1 (PhaseProductLowerer.Reference.referenceControl Lw inst m))

/-- The same base through the tree lowerer (the layout is the policy's: both lowerers need no reserve). -/
def measuredBaseAtTree (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Finset ℕ :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  hybridBase (refContextL Lw inst m 1 (PhaseProductLowerer.Reference.referenceControl Lw inst m))

/-- **Statement.** At every 2048-bit modulus the printed measured AF hybrid returns to its base and peaks at 4,399. -/
def AFHybridMeasuredPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    (measuredBaseAt P inst m2048).card = 4399 ∧
      MLowGate.after (afMeasuredHybrid P inst m2048) (measuredBaseAt P inst m2048) = measuredBaseAt P inst m2048 ∧
      (afMeasuredHybrid P inst m2048).peakQubitsFor (PhaseProductLowerer.ofPolicyShaved P).policy.negation
        (measuredBaseAt P inst m2048) = 4399

/-- **Statement.** The tree form. -/
def AFTreeHybridMeasuredPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible → ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    (measuredBaseAtTree P t inst m2048).card = 4399 ∧
      MLowGate.after (afTreeMeasuredHybrid P t inst m2048) (measuredBaseAtTree P t inst m2048) =
        measuredBaseAtTree P t inst m2048 ∧
      (afTreeMeasuredHybrid P t inst m2048).peakQubitsFor (PhaseProductLowerer.ofTreeShaved P t).policy.negation
        (measuredBaseAtTree P t inst m2048) = 4399

end ShaveCert
end HRSHybrid
end IR
end Shor
