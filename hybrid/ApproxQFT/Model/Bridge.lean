import ApproxQFT.Statement
import ApproxQFT.Proofs.Composition
import ForShor.ShorVerification.Model.Standard.LowGates

namespace ArithmeticAQFT

open Shor

noncomputable section

def evalLowCLM (g : LowGate) : Model.State →L[ℂ] Model.State :=
  (Model.evalLG g).toLinearIsometry.toContinuousLinearMap

def evalHighCLM (g : Gate) : Model.State →L[ℂ] Model.State :=
  (Model.evalG g).toLinearIsometry.toContinuousLinearMap

@[simp] theorem evalLowCLM_apply (g : LowGate) (ψ : Model.State) :
    evalLowCLM g ψ = LowerGateClass.evalL (qs := Model.qs) g ψ := rfl

@[simp] theorem evalHighCLM_apply (g : Gate) (ψ : Model.State) :
    evalHighCLM g ψ = Model.qs.eval g ψ := rfl

theorem evalLow_norm (g : LowGate) (ψ : Model.State) : ‖evalLowCLM g ψ‖ = ‖ψ‖ :=
  (Model.evalLG g).norm_map ψ

theorem evalHigh_norm (g : Gate) (ψ : Model.State) : ‖evalHighCLM g ψ‖ = ‖ψ‖ :=
  (Model.evalG g).norm_map ψ

theorem evalLow_opNorm_le (g : LowGate) : ‖evalLowCLM g‖ ≤ 1 :=
  (Model.evalLG g).toLinearIsometry.norm_toContinuousLinearMap_le

theorem evalHigh_opNorm_le (g : Gate) : ‖evalHighCLM g‖ ≤ 1 :=
  (Model.evalG g).toLinearIsometry.norm_toContinuousLinearMap_le

theorem evalLow_adj_left (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj (evalLowCLM g ψ) = ψ := (Model.evalLG g).symm_apply_apply ψ

theorem evalLow_adj_right (g : LowGate) (ψ : Model.State) :
    evalLowCLM g (evalLowCLM g.adj ψ) = ψ := (Model.evalLG g).apply_symm_apply ψ

theorem evalHigh_adj_left (g : Gate) (ψ : Model.State) :
    evalHighCLM g.adj (evalHighCLM g ψ) = ψ := (Model.evalG g).symm_apply_apply ψ

theorem evalHigh_adj_right (g : Gate) (ψ : Model.State) :
    evalHighCLM g (evalHighCLM g.adj ψ) = ψ := (Model.evalG g).apply_symm_apply ψ

/-- The ideal inverse must take ready inputs back to ready inputs. Forward
and reverse cleanup of the implementation are separate frame obligations. -/
def certifiedOnCode (r : ExtReg) (circuit : LowGate) (S : Submodule ℂ Model.State)
    (bound : ℚ) (hn : 0 ≤ bound)
    (herr : ∀ ψ ∈ S, ‖evalLowCLM circuit ψ - evalHighCLM (.QFT r) ψ‖ ≤ (bound : ℝ) * ‖ψ‖)
    (hideal : ∀ ψ ∈ S, evalHighCLM (.adj (.QFT r)) ψ ∈ S)
    (hforward : ∀ ψ ∈ S, evalLowCLM circuit ψ ∈ S)
    (hreverse : ∀ ψ ∈ S, evalLowCLM circuit.adj ψ ∈ S) : CertifiedQFT Model.qs r where
  circuit := circuit
  ready := S
  bound := bound
  bound_nonneg := hn
  error := herr
  inverse_error := inverse_error_on (Model.evalLG circuit) (Model.evalG (.QFT r)) S bound hideal herr
  preserves_ready := hforward
  inverse_preserves_ready := hreverse

end
end ArithmeticAQFT
