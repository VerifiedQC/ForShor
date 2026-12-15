import ForShor.Shared.PhaseProduct.Physical.Circuit

namespace PhaseProduct.Physical

variable {Q R : Type} [DecidableEq Q]

/-- The inverse permutation is the classical part of the emitted inverse circuit. -/
def basisEquiv (p : Circuit Q) (h : Valid p) : Bits Q ≃ Bits Q where
  toFun s := (run p s).1
  invFun s := (run (inverse p) s).1
  left_inv s := congrArg Prod.fst (run_inverse h s)
  right_inv s := by
    simpa only [inverse_inverse] using congrArg Prod.fst (run_inverse (inverse_valid h) s)

noncomputable def unitPhase (a : ℚ) : ℂ := PhaseProduct.phase 1 a

theorem unitPhase_add (a b : ℚ) : unitPhase (a+b) = unitPhase a * unitPhase b := by
  simp [unitPhase, PhaseProduct.phase, mul_add, Complex.exp_add]

/-- Schrödinger amplitudes indexed by physical bits and any untouched reference. -/
noncomputable def evolve (p : Circuit Q) (h : Valid p) :
    (Bits Q × R → ℂ) →ₗ[ℂ] (Bits Q × R → ℂ) where
  toFun ψ sr := let s := (basisEquiv p h).symm sr.1
                unitPhase (run p s).2 * ψ (s,sr.2)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem evolve_at (p : Circuit Q) (h : Valid p) (ψ : Bits Q × R → ℂ)
    (s : Bits Q) (r : R) :
    evolve p h ψ ((run p s).1,r) = unitPhase (run p s).2 * ψ (s,r) := by
  change unitPhase (run p ((basisEquiv p h).symm ((basisEquiv p h) s))).2 *
    ψ ((basisEquiv p h).symm ((basisEquiv p h) s),r) = _
  rw [Equiv.symm_apply_apply]

theorem evolve_inverse (p : Circuit Q) (h : Valid p) (ψ : Bits Q × R → ℂ) :
    evolve (inverse p) (inverse_valid h) (evolve p h ψ) = ψ := by
  funext ⟨s,r⟩
  have cancel := evolve_at (inverse p) (inverse_valid h) (evolve p h ψ) (run p s).1 r
  rw [run_inverse h, evolve_at] at cancel
  rw [← mul_assoc, ← unitPhase_add] at cancel
  simpa [unitPhase, PhaseProduct.phase] using cancel

theorem evolve_norm (p : Circuit Q) (h : Valid p) (ψ : Bits Q × R → ℂ) (s : Bits Q) (r : R) :
    ‖evolve p h ψ ((run p s).1,r)‖ = ‖ψ (s,r)‖ := by
  rw [evolve_at, norm_mul, unitPhase, PhaseProduct.phase_norm, one_mul]

inductive Role where
  | data | control | clean | dirty | frame
  deriving DecidableEq, Repr

/-- A partition indexed by physical identity. The frame is an explicit role. -/
abbrev Layout (Q : Type) := Q → Role
abbrev Payload (l : Layout Q) := {q // l q ≠ .clean} → Bool
abbrev Logical (l : Layout Q) := {q // l q = .data ∨ l q = .control} → Bool

def toLogical (l : Layout Q) (s : Bits Q) : Logical l := fun q => s q.val

def encode (l : Layout Q) (v : Payload l) : Bits Q := fun q =>
  if h : l q ≠ .clean then v ⟨q,h⟩ else false

def decodePayload (l : Layout Q) (s : Bits Q) : Payload l := fun q => s q.val

omit [DecidableEq Q] in
@[simp] theorem decode_encode (l : Layout Q) (v : Payload l) :
    decodePayload l (encode l v) = v := by
  funext q
  simp [decodePayload, encode, q.property]

omit [DecidableEq Q] in
theorem encode_injective (l : Layout Q) : Function.Injective (encode l) :=
  Function.LeftInverse.injective (decode_encode l)

def Clean (l : Layout Q) (s : Bits Q) := ∀ q, l q = .clean → s q = false

omit [DecidableEq Q] in
theorem encode_clean (l : Layout Q) (v : Payload l) : Clean l (encode l v) := by
  intro q h
  simp [encode,h]

omit [DecidableEq Q] in
theorem clean_decode {l : Layout Q} {s : Bits Q} (h : Clean l s) :
    encode l (decodePayload l s) = s := by
  funext q
  by_cases hc : l q = .clean <;> simp [encode, decodePayload, hc, h q]

/-- Insertion of zero amplitudes outside the clean code is a linear embedding. -/
noncomputable def embed (l : Layout Q) : (Payload l × R → ℂ) →ₗ[ℂ] (Bits Q × R → ℂ) := by
  classical
  exact {
    toFun := fun ψ sr => if Clean l sr.1 then ψ (decodePayload l sr.1, sr.2) else 0
    map_add' := by intro a b; funext sr; by_cases h : Clean l sr.1 <;> simp [h]
    map_smul' := by intro a b; funext sr; by_cases h : Clean l sr.1 <;> simp [h] }

omit [DecidableEq Q] in
@[simp] theorem embed_at (l : Layout Q) (ψ : Payload l × R → ℂ) (v : Payload l) (r : R) :
    embed l ψ (encode l v,r) = ψ (v,r) := by simp [embed, encode_clean]

omit [DecidableEq Q] in
theorem embed_outside (l : Layout Q) (ψ : Payload l × R → ℂ) (s : Bits Q) (r : R)
    (h : ¬Clean l s) : embed l ψ (s,r) = 0 := by simp [embed,h]

/-- Squared norm of each reference slice is preserved, including entangled inputs. -/
theorem embed_isometry [Fintype Q] (l : Layout Q) (ψ : Payload l × R → ℂ) (r : R) :
    ∑ s : Bits Q, ‖embed l ψ (s,r)‖ ^ 2 = ∑ v : Payload l, ‖ψ (v,r)‖ ^ 2 := by
  classical
  let e : Payload l ↪ Bits Q := ⟨encode l, encode_injective l⟩
  let f := fun s : Bits Q => ‖embed l ψ (s,r)‖ ^ 2
  change ∑ s, f s = _
  calc
    _ = ∑ s ∈ Finset.univ.map e, f s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hout
      have h : ¬Clean l s := by
        intro hc
        exact hout (Finset.mem_map.mpr ⟨decodePayload l s, Finset.mem_univ _, clean_decode hc⟩)
      simp [f, embed_outside _ _ _ _ h]
    _ = _ := by simp [Finset.sum_map, f, e]

/-- Equality of the emitted circuit on its code. Exponents are in rational pi units. -/
def Exact (p : Circuit Q) (l : Layout Q) (f : Logical l → ℚ) : Prop :=
  ∀ s, Clean l s → run p s = (s,f (toLogical l s))

noncomputable def ideal (l : Layout Q) (f : Logical l → ℚ) (ψ : Payload l × R → ℂ)
    (vr : Payload l × R) : ℂ := unitPhase (f (toLogical l (encode l vr.1))) * ψ vr

/-- Exact operator equality on arbitrary amplitudes. Borrowed and protected
labels occur only in the amplitude, never in the prescribed phase function. -/
theorem exact_reference {p : Circuit Q} {l : Layout Q} {f : Logical l → ℚ}
    (hv : Valid p) (hw : Exact p l f) (ψ : Payload l × R → ℂ) :
    evolve p hv (embed l ψ) = embed l (ideal l f ψ) := by
  funext ⟨t,r⟩
  obtain ⟨s,hs⟩ := (basisEquiv p hv).surjective t
  change (run p s).1 = t at hs
  subst t
  rw [evolve_at]
  by_cases h : Clean l s
  · rw [hw s h]
    simp [embed, h, ideal, clean_decode h]
  · have ho : ¬Clean l (run p s).1 := by
      intro ht
      have hfix := congrArg Prod.fst (hw (run p s).1 ht)
      have he := (basisEquiv p hv).injective hfix
      exact h (he ▸ ht)
    rw [embed_outside _ _ _ _ h, embed_outside _ _ _ _ ho, mul_zero]

end PhaseProduct.Physical
