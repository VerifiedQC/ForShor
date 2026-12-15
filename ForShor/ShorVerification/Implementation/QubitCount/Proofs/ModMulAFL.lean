import ForShor.ShorVerification.Implementation.QubitCount.Proofs.OrderFindingL
import ForShor.ShorVerification.Implementation.AF.Sites

/-!
# Qubit count with ancilla-free sites: the modular multiplier and order finding (J5, P-AF7)

`ModMulL.lean` / `OrderFindingL.lean` for the circuits whose `PhaseProdUsing` / `CPhaseProdUsing`
macro sites are replaced by ancilla-free sites (`AF.unextend`, or the full board's square+strip
`AF.fullBoardAF ρ`), lowered through an ancilla-free lowerer (every product walked with need `0`).

Upstream's step peaks are `2 + pp(…)` at a phase-product site (`Rec.modMulPhasePeaksWithL`): the two
zero-extended sign bits of the macro, plus the product's reserve. At an AF site both are gone, so the
site contributes `0` (`thm:modmulPeakAF`); the QFT peaks (`Rec.qftPeakOf`) and the Step-3 comparator
(`step3Peak`) are unchanged. The QFT twiddles remain upstream's lowering here; the AF QFT
(`AF.lowerQFTAF`) is a separate consumer, and `Rec.orderFindingPeakLAFQ` is the recursion with it
(only the comparator's scratch remains). Note: at need `0` all three recursions are `3` at the Row6f
reference widths (`orderFindingPeakL`, `orderFindingPeakLAF`, `orderFindingPeakLAFQ`; evaluated
2026-12-10): the peak extra is set by the Step-3 comparator and the QFT, not by the sites' `+2`. The J5
qubit gain is in the reference layout's register widths (the balanced padding sized into the work and
scratch registers), which an AF reference layout must drop.

The claims are `Prop` definitions: `AF.ModMulPeakAFStmt pass` (the block-walk fact, as `core_factL`)
and `AF.OrderFindingPeakAFStmt pass` (the lowered circuit's peak, as `orderFindingPeakL`), for `pass` =
`AF.unextend` or `AF.fullBoardAF ρ`.
-/

namespace Shor
namespace QubitCount

open Gate

namespace Rec

/-- `modMulPhasePeaksWithL` with every phase-product site ancilla-free: `0` in place of `2 + pp(…)`. -/
def modMulPhasePeaksWithLAF (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (dW wW sW : ℕ) : List ℕ :=
  [ 0
  , qftPeakOf need wW
  , qftPeakOf need (dW + 1)
  , 0
  , step3Peak Lw.policy.negation sW
  , qftPeakOf need sW
  , 0
  , 0 ]

/-- Peak extra qubits of one controlled modular multiplication with ancilla-free sites. -/
def modMulPeakWithLAF (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (dW wW sW : ℕ) : ℕ :=
  (modMulPhasePeaksWithLAF Lw need dW wW sW).foldr max 0

/-- `orderFindingPeakWithL` with ancilla-free sites. -/
def orderFindingPeakLAF (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (xW dW wW sW : ℕ) : ℕ :=
  max (if 0 < xW then modMulPeakWithLAF Lw need dW wW sW else 0) (qftPeakOf need xW)

/-- The step peaks when the QFTs are ancilla-free too (`AF.lowerQFTAF`: no workspace, `0`): only
the Step-3 comparator remains. -/
def modMulPhasePeaksWithLAFQ (Lw : PhaseProductLowerer) (sW : ℕ) : List ℕ :=
  [0, 0, 0, 0, step3Peak Lw.policy.negation sW, 0, 0, 0]

/-- Peak extra qubits of one controlled modular multiplication, sites and QFTs ancilla-free. -/
def modMulPeakWithLAFQ (Lw : PhaseProductLowerer) (sW : ℕ) : ℕ :=
  (modMulPhasePeaksWithLAFQ Lw sW).foldr max 0

/-- The order-finding peak with ancilla-free sites and QFTs. -/
def orderFindingPeakLAFQ (Lw : PhaseProductLowerer) (xW sW : ℕ) : ℕ :=
  if 0 < xW then modMulPeakWithLAFQ Lw sW else 0

end Rec

end QubitCount

namespace AF

open QubitCount

/-- The ancilla-free walk need. -/
abbrev zeroWalk : ℕ → ℕ → ℕ := fun _ _ => 0

/-- **Statement (`thm:modmulPeakAF`).** The controlled modular multiplication with ancilla-free
sites returns to its start set and peaks `Rec.modMulPeakWithLAF` above it, every product walked at
`0` (the block-walk form of `core_factL`). -/
def ModMulPeakAFStmt (Lw : PhaseProductLowerer) (pass : Gate → Gate) : Prop :=
  ∀ (c N ctrl flag : ℕ) (D W S : ExtReg) (L : Finset ℕ) (hmod : ModMulCircuitWorkspaceOK D W)
    (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag),
    MulSpace D W S flag ctrl L →
    SFactL Lw zeroWalk (fun _ _ _ _ => 0) (pass (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) true L L
      (L.card + Rec.modMulPeakWithLAF Lw zeroWalk D.width W.width S.width)

/-- **Statement.** The order-finding circuit with ancilla-free sites, lowered through `Lw` whose
products walk at `0`, peaks at its base set's size plus `Rec.orderFindingPeakLAF` (the form of
`orderFindingPeakL`). -/
def OrderFindingPeakAFStmt (Lw : PhaseProductLowerer) (pass : Gate → Gate) : Prop :=
  PhaseProductLowerer.PlanWalk Lw zeroWalk → PhaseProductLowerer.CPlanWalk Lw zeroWalk →
    Lw.policy.Admissible →
    ∀ (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ) (hmod : ModMulCircuitWorkspaceOK y work)
      (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
      (hws : Lw.GateWorkspaceOK (pass (orderFindingApprox a N x y work scratch flag hmod hs4))),
      OrderFindingSpaceLayout x y work scratch flag →
      (Lw.lowerGate (pass (orderFindingApprox a N x y work scratch flag hmod hs4)) hws).peakQubitsFor
          Lw.policy.negation (orderFindingBaseSet x y work scratch flag)
        = x.width + (y.width + 1) + work.width + scratch.width + 1
          + Rec.orderFindingPeakLAF Lw zeroWalk x.width y.width work.width scratch.width

end AF

end Shor
