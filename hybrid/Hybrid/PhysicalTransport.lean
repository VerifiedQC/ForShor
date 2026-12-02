import Phased
import ApproxQFT.Model.Bridge
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel
import PhaseProduct.Physical.Scoped

namespace Hybrid

open Shor ArithmeticAQFT PhaseProduct.Physical

abbrev physicalBits (b : Model.ModelBasis) : Bits Nat :=
  StreamedComparator.ForShor.bits b

/-- Literal translation with the shared pi-unit convention. -/
abbrev lowerPhysical := StreamedComparator.ForShor.lowerPhased

theorem lowerPhysical_ket {p : Circuit Nat} (hv : Valid p) {b : Model.ModelBasis} {θ : ℚ}
    (h : run p (physicalBits b) = (physicalBits b, θ)) :
    evalLowCLM (lowerPhysical p) (Model.ket b) = PhaseProduct.phase 1 θ • Model.ket b :=
  StreamedComparator.ForShor.eval_lower_phased_ket_of_run Model.qs hv h

/-- Membership in the emitted LowGate footprint is precisely literal gate addressing. -/
theorem lowerPhysical_support (p : Circuit Nat) (q : Nat) :
    q ∈ (lowerPhysical p).usedQubits ↔ ∃ g ∈ p, q ∈ g.address := by
  induction p with
  | nil => simp [StreamedComparator.ForShor.lowerPhased, LowGate.usedQubits]
  | cons g p ih =>
    cases g <;>
      simp [StreamedComparator.ForShor.lowerPhased, StreamedComparator.ForShor.lowerPhaseGate,
        LowGate.usedQubits, PhaseProduct.Physical.Gate.address, ih, or_assoc]

theorem lowerPhysical_confined {p : Circuit Nat} {A : Set Nat} (h : Supported p A) :
    ∀ q ∈ (lowerPhysical p).usedQubits, q ∈ A := by
  intro q hq
  obtain ⟨g, hg, hq⟩ := (lowerPhysical_support p q).mp hq
  exact h g hg hq

noncomputable def diagonal (θ : Model.ModelBasis → ℚ) : Model.State →ₗ[ℂ] Model.State :=
  Model.liftMap (fun b => PhaseProduct.phase 1 (θ b) • Model.ket b)

theorem lowerPhysical_diagonal {p : Circuit Nat} (hv : Valid p)
    (θ : Model.ModelBasis → ℚ)
    (h : ∀ b, run p (physicalBits b) = (physicalBits b, θ b)) :
    (evalLowCLM (lowerPhysical p)).toLinearMap = diagonal θ := by
  apply Model.lift_ext
  intro b
  simpa only [diagonal, Model.liftMap_ket, ContinuousLinearMap.coe_coe] using lowerPhysical_ket hv (h b)

theorem lowerPhysical_clean_state {p : Circuit Nat} (hv : Valid p) (l : Layout Nat)
    (θ : Model.ModelBasis → ℚ)
    (h : ∀ b, Clean l (physicalBits b) →
      run p (physicalBits b) = (physicalBits b, θ b))
    (ψ : Model.State) (clean : ∀ b ∈ ψ.support, Clean l (physicalBits b)) :
    evalLowCLM (lowerPhysical p) ψ = diagonal θ ψ := by
  classical
  have ext : (evalLowCLM (lowerPhysical p)).toLinearMap =
      Model.liftMap (fun b => evalLowCLM (lowerPhysical p) (Model.ket b)) := by
    apply Model.lift_ext
    intro b
    rw [Model.liftMap_ket]
    rfl
  change (evalLowCLM (lowerPhysical p)).toLinearMap ψ = diagonal θ ψ
  rw [ext, diagonal, Model.liftMap_eq_sum, Model.liftMap_eq_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [lowerPhysical_ket hv (h b (clean b hb))]

#print axioms lowerPhysical_ket
#print axioms lowerPhysical_support
#print axioms lowerPhysical_diagonal
#print axioms lowerPhysical_clean_state

end Hybrid
