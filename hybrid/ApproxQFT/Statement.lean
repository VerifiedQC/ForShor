import ForShor.ShorVerification.Framework.Semantics.LowGateSemantics

namespace ArithmeticAQFT

open Shor

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]

/-- Homogeneous forward and inverse guarantees on a provider's readiness code. -/
structure CertifiedQFT (r : ExtReg) where
  circuit : LowGate
  ready : Submodule ℂ qs.State
  bound : ℚ
  bound_nonneg : 0 ≤ bound
  error : ∀ ψ ∈ ready, ‖⟦circuit⟧ₗ ψ - qs.eval (.QFT r) ψ‖ ≤ (bound : ℝ) * ‖ψ‖
  inverse_error : ∀ ψ ∈ ready,
    ‖⟦circuit.adj⟧ₗ ψ - qs.eval (.adj (.QFT r)) ψ‖ ≤ (bound : ℝ) * ‖ψ‖
  preserves_ready : ∀ ψ ∈ ready, ⟦circuit⟧ₗ ψ ∈ ready
  inverse_preserves_ready : ∀ ψ ∈ ready, ⟦circuit.adj⟧ₗ ψ ∈ ready

/-- Only the declared reserve qubits must start at zero. All spectator assignments are allowed. -/
def cleanReserveCode (reserve : List ℕ) : Submodule ℂ qs.State :=
  Submodule.span ℂ {ψ | ∃ b, (∀ q ∈ reserve, RegEncoding.bit q b = false) ∧ ψ = qs.ket b}

variable {qs} {r : ExtReg}

/-- A caller fixes the code; a witness of nontriviality excludes vacuous providers. -/
structure DeclaredQFT (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] (r : ExtReg) (code : Submodule ℂ qs.State) where
  provider : CertifiedQFT qs r
  ready_eq : provider.ready = code
  code_ne_bot : code ≠ ⊥

def CertifiedQFT.forDirect (P : CertifiedQFT qs r) (h : P.ready = ⊤) (b : qs.Basis) :
    DeclaredQFT qs r ⊤ where
  provider := P
  ready_eq := h
  code_ne_bot := by
    intro he
    have hm : qs.ket b ∈ (⊤ : Submodule ℂ qs.State) := Submodule.mem_top
    rw [he] at hm
    exact qs.ket_ne_zero b (by simpa using hm)

def CertifiedQFT.forReserve (P : CertifiedQFT qs r) (reserve : List ℕ)
    (h : P.ready = cleanReserveCode qs reserve) (b : qs.Basis)
    (hb : ∀ q ∈ reserve, RegEncoding.bit q b = false) :
    DeclaredQFT qs r (cleanReserveCode qs reserve) where
  provider := P
  ready_eq := h
  code_ne_bot := by
    intro he
    have hm : qs.ket b ∈ cleanReserveCode qs reserve := Submodule.subset_span ⟨b, hb, rfl⟩
    rw [he] at hm
    exact qs.ket_ne_zero b (by simpa using hm)

end ArithmeticAQFT
