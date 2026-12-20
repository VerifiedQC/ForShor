import ForShor.Extensions.VE2.Windowed.SpanLinear
import ForShor.Extensions.VE2.Windowed.SpanAppend

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical

section Observation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem measuredOn_span {τ : ℚ} {w wz A n : ℕ} {H : Wired.Heap} {p : NProg}
    (hp : MeasuredOn τ w wz A H p) (hn : 0 < n) (a : ℕ → ℂ)
    (b : ℕ → Model.qs.Basis) (x z : ℕ → ℕ → Bool)
    (live : ∀ i < n, Live w wz H (x i) (z i) (b i)) :
    let φ := fun i => Grad.gradState (qs := Model.qs) (cat w H) (b i)
    let target := fun i => Borrowed.word 33 (leafTurn τ w wz A 32 (x i) (z i))
    MeasuredAction p (∑ i ∈ Finset.range n, a i • φ i)
      (∑ i ∈ Finset.range n, a i • (Grad.kick 33 (target i) • φ i)) := by
  intro φ target
  refine measuredAction_linear (p := p) hn a φ (fun i => Grad.kick 33 (target i) • φ i) ?_
  intro i hi
  exact hp (b i) (x i) (z i) (live i hi)

#print axioms measuredOn_span

theorem measuredOn_span_append_publicMass_linear_eq
    {τ : ℚ} {w wz A n : ℕ} {H : Wired.Heap} {p q u v : NProg}
    (hp : MeasuredOn τ w wz A H p) (hq : MeasuredOn τ w wz A H q)
    (hn : 0 < n) (a : ℕ → ℂ) (b : ℕ → Model.qs.Basis) (x z : ℕ → ℕ → Bool)
    (live : ∀ i < n, Live w wz H (x i) (z i) (b i))
    (χ : ℕ → Model.qs.State) (pre : Record) (c : ℂ) (T : Model.qs.State →ₗ[ℂ] E) :
    let φ := fun i => Grad.gradState (qs := Model.qs) (cat w H) (b i)
    let target := fun i => Borrowed.word 33 (leafTurn τ w wz A 32 (x i) (z i))
    let η := fun i => Grad.kick 33 (target i) • φ i
    let ψ := ∑ i ∈ Finset.range n, a i • φ i
    (∀ i < n, MeasuredAction u (η i) (χ i)) →
    (∀ i < n, MeasuredAction v (η i) (χ i)) →
    publicMass (fun y => ‖T y‖ ^ 2) (p ++ u) (prefixInput pre c ψ) =
      publicMass (fun y => ‖T y‖ ^ 2) (q ++ v) (prefixInput pre c ψ) := by
  intro φ target η ψ hu hv
  exact append_publicMass_linear_eq
    (measuredOn_span hp hn a b x z live) (measuredAction_linear hn a η χ hu)
    (measuredOn_span hq hn a b x z live) (measuredAction_linear hn a η χ hv)
    pre c T

#print axioms measuredOn_span_append_publicMass_linear_eq

end Observation

end Shor.VE2.Native.GeneralLeaf
