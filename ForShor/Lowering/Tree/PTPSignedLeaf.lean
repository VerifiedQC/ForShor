import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The signed triple shell (`node_sound_ptp_signed_leaf`)

The signed-product leaf form at three operands: the shell whose diagonal is
`exp(i π φ ⟦x⟧ ⟦y⟧ ⟦z⟧)` on two's-complement inputs — the library's own
`Shor.PTP.ptpEigenphase` (`PhaseTripleProduct/Statement.lean`), read through the
PTP phase operator.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The signed triple shell's workspace law, as a parameter named after the Rust
function `signed_triple_need`. -/
structure SignedTripleNeed where
  signedTripleNeed : ℕ → ℕ → ℕ → ℕ
  nonneg : ∀ x y z, 0 ≤ signedTripleNeed x y z
  mono : ∀ x y z x' y' z', x ≤ x' → y ≤ y' → z ≤ z' →
    signedTripleNeed x y z ≤ signedTripleNeed x' y' z'

/-- What the signed triple shell provider delivers from `ptp_lowerExact_correct`
and the `signed_triple_need` workspace law. -/
structure SignedTripleLeafSound
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (N : SignedTripleNeed) (Pt : Shor.PTP.PTPPolicy)
    (X : Fin 3 → ExtReg) (n : ℕ) (Wq : List ℕ) (G : Angle → LowGate) (φ : Angle)
    (c : CoreContract) : Prop where
  honours : Honours E c
  diag : ∀ (U : Shor.PTP.PTPPhaseOp qs X φ) (ψ : qs.State),
    Shor.PTP.PTPCleanState qs X n Wq ψ →
    LowerGateClass.evalL (qs := qs) (G φ) ψ = U.op ψ
  census : Shor.PTP.PTPExactCensus Pt n (G φ)
  shifts : Pt.ShiftsFitX n
  neg_eq : E.negation = Pt.negation
  peak_eq : c.peak c.inLive = (X 0).width + (X 1).width + (X 2).width +
    N.signedTripleNeed (X 0).width (X 1).width (X 2).width

set_option linter.unusedVariables false in
/-- **`node_sound_ptp_signed_leaf`.** For every width in range, the signed triple
shell lowers to the circuit the merged shave-and-signed walk builds, its diagonal
is the PTP phase on two's-complement inputs, its peak is the operands plus
`signed_triple_need`, and its receipt row matches the exact-board Toffoli census. -/
theorem node_sound_ptp_signed_leaf
    (E : CostEnv) (N : SignedTripleNeed)
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (n : ℕ) (hn : inRange n)
    (Pt : Shor.PTP.PTPPolicy) (X : Fin 3 → ExtReg) (base : ℕ) (φ : Angle)
    (hcheck : Pt.check = true) (hwidth : ∀ s, (X s).width = n)
    (hgood : Shor.PTP.Good X n base)
    (Wq : List ℕ) (G : Angle → LowGate)
    (himpl : Shor.PTP.PolicyImplX Pt X n Wq G)
    (c : CoreContract) (R : Receipt)
    (hsigned : SignedTripleLeafSound qs E N Pt X n Wq G φ c)
    (hden : c.den = .unitary (G φ))
    (hlive : c.inLive = regQubitSet (X 0).active ∪ regQubitSet (X 1).active ∪
      regQubitSet (X 2).active)
    (hclean : c.clean = true)
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      (∀ (U : Shor.PTP.PTPPhaseOp qs X φ) (ψ : qs.State),
        Shor.PTP.PTPCleanState qs X n Wq ψ →
        LowerGateClass.evalL (qs := qs) (G φ) ψ = U.op ψ) ∧
      R.peakQubits = (X 0).width + (X 1).width + (X 2).width +
        N.signedTripleNeed (X 0).width (X 1).width (X 2).width ∧
      R.toffoli = (Shor.PTP.ptpResourcesX Pt n).toffoli := by
  refine ⟨hsigned.honours, ⟨hsigned.honours, hclean, hsigned.honours.clean_spec hclean⟩,
    hsigned.diag, hR.peak_eq.symm.trans hsigned.peak_eq, ?_⟩
  rw [← hR.toffoli_eq]
  have htof := hsigned.honours.cost_exact.toffoli_eq
  simp only [CoreContract.cost] at htof
  rw [htof, hden, toffoliCount, resourcesM, hsigned.neg_eq]
  exact (hsigned.census.1 hsigned.shifts).2.1

end ForShor.Lowering.Tree
