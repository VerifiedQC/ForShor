import ForShor.Extensions.VE2.LoweredSites

/-! VE-Q1 §4.2. Physical localization and preservation of a span are distinct.
The semantic result uses the D4 all-ket diagonal identification, never an
inference from `ownedFoot`. In particular it works for correlated predicates. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics)
  [RegEncoding qs.Basis] [LowerGateClass qs] (i : ℕ)

/-- Site identities and arbitrary-predicate frame for the corresponding setup. -/
structure SiteFrame : Prop where
  same : [R.site1 i, R.site2 i, R.site5 i] = [(S i).site1, (S i).site2, (S i).site5]
  preserves : ∀ (g : LowGate), g ∈ [(S i).site1, (S i).site2, (S i).site5] →
    ∀ {Q : qs.Basis → Prop} {φ : qs.State}, CleanClosure Q φ →
      CleanClosure Q (LowerGateClass.evalL g φ)

variable {R S qs i}

theorem Linked.siteFrame [GateSemanticsFacts qs] [MeasureClass qs] (h : R.Linked S)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) : R.SiteFrame S qs i := by
  have w := h.window i hi
  refine ⟨by rw [w.site1, w.site2, w.site5], ?_⟩
  intro g hg Q φ hφ
  rw [← w.site1, ← w.site2, ← w.site5] at hg
  exact d.preserves hg hφ

theorem SiteFrame.hp (f : R.SiteFrame S qs i) {g : LowGate}
    (hg : g ∈ [(S i).site1, (S i).site2, (S i).site5]) {Q : qs.Basis → Prop} {φ : qs.State}
    (hφ : CleanClosure (fun b => RegEncoding.toNat R.hp b = 0 ∧ Q b) φ) :
    CleanClosure (fun b => RegEncoding.toNat R.hp b = 0 ∧ Q b) (LowerGateClass.evalL g φ) :=
  f.preserves g hg hφ

theorem Linked.site_pair [GateSemanticsFacts qs] [MeasureClass qs] (h : R.Linked S)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) {g g' : LowGate}
    (hg : (g, g') ∈ [(R.site1 i, (S i).site1), (R.site2 i, (S i).site2), (R.site5 i, (S i).site5)])
    {Q : qs.Basis → Prop} {φ : qs.State} (hφ : CleanClosure Q φ) :
    LowerGateClass.evalL g φ = LowerGateClass.evalL g' φ ∧ CleanClosure Q (LowerGateClass.evalL g φ) := by
  have w := h.window i hi
  rw [w.site1, w.site2, w.site5] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨rfl, (h.siteFrame hi d).preserves _ (by simp) hφ⟩

#print axioms Linked.siteFrame
#print axioms SiteFrame.hp
#print axioms Linked.site_pair
end Shor.VE2.Native.RunLayout
