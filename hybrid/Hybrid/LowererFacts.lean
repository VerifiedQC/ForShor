import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.Lowerer.Instances
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.BalancedNeed
import ForShor.ShorVerification.Implementation.Lowerer.AngleFree
import ForShor.ShorVerification.Implementation.Lowerer.Reference.BalancedFits
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BlocksL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.LowererQFT
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.LowererWalk
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BandBridges

/-!
# Notation for what the hybrid reads from a phase-product lowerer

`PhaseProductLowerer.Facts L` carries a lowerer's footprint and peak facts. The hybrid states its peak
theorems with the abbreviations below, so that they read as the band-policy statements did
(`Rec.qftPeak P n`, `Rec.ppPeak P`, `Rec.sitePeak P R`): at `ofPolicyFacts P` the reserve function
`F.peak.need` is `Rec.peakReserve P`.
-/

namespace Hybrid
open Shor

/-- Peak extra qubits of the lowered QFT on `n` qubits, through the facts of `L`. -/
abbrev qftPeakL {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (n : ℕ) : ℕ :=
  QubitCount.Rec.qftPeakOf F.peak.need n

/-- Peak extra qubits of one phase product on widths `wx`, `wz` (capacities are not read). -/
abbrev ppPeakL {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (wx _cx wz _cz : ℕ) : ℕ :=
  F.peak.need wx wz

/-- Peak extra qubits of a balanced phase-product site, through the facts of `L`. -/
abbrev sitePeakL {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (R : Balanced.Rule)
    (wx cx wz cz : ℕ) : ℕ :=
  sitePeakOf F.peak.need L.need R wx cx wz cz

theorem qftPeakL_lt_two {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) {n : ℕ}
    (h : n < 2) : qftPeakL F n = 0 :=
  QubitCount.qftPeakOf_lt_two _ h

theorem qftPeakL_split {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) {n : ℕ}
    (h : 2 ≤ n) :
    qftPeakL F n = max (2 + F.peak.need (n / 2 + 1) (n - n / 2 + 1))
      (max (qftPeakL F (n / 2)) (qftPeakL F (n - n / 2))) :=
  QubitCount.qftPeakOf_split _ h

end Hybrid
