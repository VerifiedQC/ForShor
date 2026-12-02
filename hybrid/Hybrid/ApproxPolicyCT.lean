import ApproxQFT.Proofs.Truncation
import ApproxQFT.Proofs.Composition

/-!
# Code-restricted gate error (adapter lemma 8, part 1)

`GateError u v ε` (`ApproxQFT/Proofs/Truncation.lean`) bounds `u - v` on every state. A policy
middle is exact only where its pools are zero, so the approximate-CT error with policy products
holds only on a code `S`. `GateErrorOn S u v ε` is the same bound for `ψ ∈ S`.

* `GateErrorOn.refl`, `GateError.on`, `GateErrorOn.mono`.
* `GateErrorOn.seq_on'`: `u ;; v` against `u' ;; v'`, from the errors of `u` on `S` and of `v` on
  `T`, when the reference first gate `u'` maps `S` into `T` (the approximate gate `u` needs no
  invariance: its discrepancy is transported isometrically). `seq_on` is the case `S = T`.
* `GateErrorOn.adjoint_on`: adjoints, when the reference inverse `v.adj` maps `S` into `S`
  (`inverse_error_on`).
-/

namespace ArithmeticAQFT
open Shor

/-- Homogeneous error of `u` against `v` on the states of the code `S`. -/
def GateErrorOn (S : Submodule ℂ Model.State) (u v : LowGate) (ε : ℚ) : Prop :=
  ∀ ψ ∈ S, ‖evalLowCLM u ψ - evalLowCLM v ψ‖ ≤ (ε : ℝ) * ‖ψ‖

namespace GateErrorOn

variable {S T : Submodule ℂ Model.State}

theorem refl (S : Submodule ℂ Model.State) (g : LowGate) : GateErrorOn S g g 0 :=
  fun ψ _ => by simp

theorem mono {u v : LowGate} {ε : ℚ} (h : GateErrorOn T u v ε) (hST : S ≤ T) :
    GateErrorOn S u v ε :=
  fun ψ hψ => h ψ (hST hψ)

theorem le {u v : LowGate} {ε δ : ℚ} (h : GateErrorOn S u v ε) (hεδ : ε ≤ δ) :
    GateErrorOn S u v δ := by
  intro ψ hψ
  refine (h ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact_mod_cast hεδ

/-- Sequencing across two codes: the reference first gate carries `S` into `T`. -/
theorem seq_on' {u u' v v' : LowGate} {a b : ℚ}
    (hu : GateErrorOn S u u' a) (hv : GateErrorOn T v v' b)
    (hST : ∀ ψ ∈ S, evalLowCLM u' ψ ∈ T) :
    GateErrorOn S (.seq u v) (.seq u' v') (a + b) := by
  intro ψ hψ
  change ‖evalLowCLM v (evalLowCLM u ψ) - evalLowCLM v' (evalLowCLM u' ψ)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evalLowCLM v (evalLowCLM u' ψ)) _).trans ?_
  rw [← map_sub, evalLow_norm, Rat.cast_add, add_mul]
  have h := hv (evalLowCLM u' ψ) (hST ψ hψ)
  rw [evalLow_norm] at h
  exact add_le_add (hu ψ hψ) h

/-- Sequencing on one code: the reference first gate maps `S` into `S`. -/
theorem seq_on {u u' v v' : LowGate} {a b : ℚ}
    (hu : GateErrorOn S u u' a) (hv : GateErrorOn S v v' b)
    (hS : ∀ ψ ∈ S, evalLowCLM u' ψ ∈ S) :
    GateErrorOn S (.seq u v) (.seq u' v') (a + b) :=
  seq_on' hu hv hS

/-- Adjoints, when the reference inverse maps the code into itself. -/
theorem adjoint_on {u v : LowGate} {ε : ℚ} (h : GateErrorOn S u v ε)
    (hv : ∀ ψ ∈ S, evalLowCLM v.adj ψ ∈ S) :
    GateErrorOn S u.adj v.adj ε := by
  intro ψ hψ
  exact inverse_error_on (Model.evalLG u) (Model.evalLG v) S (ε : ℝ) hv h ψ hψ

end GateErrorOn

/-- An everywhere bound is a bound on every code. -/
theorem GateError.on {u v : LowGate} {ε : ℚ} (h : GateError u v ε)
    (S : Submodule ℂ Model.State) : GateErrorOn S u v ε :=
  fun ψ _ => h ψ

theorem gateErrorOn_top_iff {u v : LowGate} {ε : ℚ} :
    GateErrorOn ⊤ u v ε ↔ GateError u v ε :=
  ⟨fun h ψ => h ψ Submodule.mem_top, fun h => h.on ⊤⟩

#print axioms GateErrorOn.refl
#print axioms GateErrorOn.seq_on'
#print axioms GateErrorOn.seq_on
#print axioms GateErrorOn.adjoint_on
#print axioms GateError.on

end ArithmeticAQFT
