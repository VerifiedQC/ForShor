import ForShor.Extensions.VE2.BorrowedSite
import ForShor.Extensions.VE2.LoweredBridge
import ForShor.Extensions.VE2.Setup

/-! Q1 simulation for *different* physical and reference site bodies. The
measured version consumes the actual `p.toX`, including its auxiliary writes. -/
namespace Shor.VE2.Native
open Borrowed GradFrame Grad
open LowerGateClass (evalL evalL_smul)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {K : ℕ} {π : List Bool} {amp : Record → ℂ}
  {Ψ Φ : MState qs} {cat hel : Reg} {Q P : qs.Basis → Prop} {n r : LowGate}

omit [GateSemanticsFacts qs] [MeasureClass qs] in
/-- An amplitude-weighted or absent native branch inherits the main frame. -/
theorem Sim.prepared (h : Sim K π amp Ψ Φ) (entry : ∀ y, Prepared cat P (Φ y)) :
    ∀ x, Prepared cat P (Ψ x) := by
  intro x
  by_cases hx : x.length = K + π.length
  · obtain ⟨χ, hc, he⟩ := entry (proj K π x)
    exact ⟨amp x • χ, .smul _ hc, by rw [h.rel x hx, he, evalL_smul]⟩
  · exact ⟨0, .zero, by rw [h.low x hx, MGate.lowGate_evalL_zero_state]⟩

/-- Coherent site: no change to the record projection or its weights. -/
theorem Sim.borrowed (h : Sim K π amp Ψ Φ) (a : OnGrad qs cat Q n r)
    (sub : ∀ b, P b → Q b) (entry : ∀ y, Prepared cat P (Φ y)) :
    Sim K π amp ((MLowGateX.unitary n).eval Ψ) ((lowX r).eval Φ) ∧
    ∀ y, Prepared cat P ((lowX r).eval Φ y) := by
  constructor
  · exact h.map (evalL n) (evalL r) (MGate.lowGate_evalL_zero_state n)
      (MGate.lowGate_evalL_zero_state r) (evalL_smul n) fun y => (a.transport sub (entry y)).1
  · intro y
    obtain ⟨eq, hp⟩ := a.transport sub (entry y)
    change Prepared cat P (evalL r (Φ y))
    rwa [← eq]

/-- Pure native program. `AndOK` is separate: coherent agreement alone
does not justify any measured uncomputation. -/
theorem Sim.borrowed_pure (h : Sim K π amp Ψ Φ) (p : NProg) (hp : p.Pure)
    (a : OnGrad qs cat Q p.coh r) (sub : ∀ b, P b → Q b)
    (entry : ∀ y, Prepared cat P (Φ y)) (ok : ∀ y, AndOK p (Φ y)) :
    Sim K (π ++ List.replicate p.numMeas true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas)
      (p.toX.eval Ψ) ((lowX r).eval Φ) ∧ ∀ y, Prepared cat P ((lowX r).eval Φ y) := by
  refine ⟨?_, (h.borrowed a sub entry).2⟩
  exact h.pure p hp (evalL r) (MGate.lowGate_evalL_zero_state r)
    (fun y => (a.transport sub (entry y)).1) ok

/-- A sufficient per-ket `AndOK` input when the only requirements for
legal inverse ANDs are a prepared catalyst and clean leased helpers. -/
theorem Borrowed.andOK (p : NProg) (clean : ∀ b, P b → RegEncoding.toNat hel b = 0)
    (ok : ∀ b : qs.Basis, RegEncoding.toNat cat b = 0 → RegEncoding.toNat hel b = 0 →
      AndOK p (gradState cat b)) {ψ : qs.State} (h : Prepared cat P ψ) : AndOK p ψ := by
  obtain ⟨χ, hc, rfl⟩ := h
  refine andOK_cc_map p (prepGrad cat)
    (P := fun b => RegEncoding.toNat cat b = 0 ∧ RegEncoding.toNat hel b = 0)
    (fun b hb => ?_) ⟨toNat_zero' cat, toNat_zero' hel⟩
    (W1.Step.cc_mono (fun b hb => ⟨hb.1, clean b hb.2⟩) hc)
  rw [Reference.ve_p8_prep qs cat b hb.1]
  exact ok b hb.1 hb.2

end Shor.VE2.Native
