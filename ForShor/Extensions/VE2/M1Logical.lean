import ForShor.Extensions.VE2.NativeSuccess

/-! The projections land in the compact flag/bank/readout record. Only then
does `Run.logicalOutcome` select and decode the logical readout bits. -/
namespace Shor.VE2.Native.M1
open W1.F0

variable {qs qs' : QSemantics} {u : MState qs} {v : MState qs'}
  {p q : Record → Record} {η : ℝ} {S : ℕ → Setup η}

private theorem group_sel (p : Record → Record) (sel : Record → ℕ)
    (hu : Summable (recordProb u)) (o : ℕ) :
    lawSel (sel ∘ p) u o = ∑' y, if sel y = o then Cat.push p (recordProb u) y else 0 := by
  let f (x : Record) := if sel (p x) = o then recordProb u x else 0
  have hf : Summable f := by
    apply (hu.indicator {x | sel (p x) = o}).congr
    intro x
    simp [f, Set.indicator]
  have h : HasSum (Cat.push p f) (lawSel (sel ∘ p) u o) := Cat.push_sum p hf.hasSum
  rw [← h.tsum_eq]
  apply tsum_congr
  intro y
  split <;> rename_i ho
  · rw [Cat.push, Cat.push]
    apply tsum_congr
    intro x
    by_cases he : p x = y <;> simp [f, he, ho]
  · rw [Cat.push]
    have hz (x : Record) : (if p x = y then f x else 0) = 0 := by
      by_cases he : p x = y <;> simp [f, he, ho]
    simp only [hz, tsum_zero]

/-- Different physical and virtual record maps are allowed. The equality is
pointwise on the whole output law, with no postselection or renormalization. -/
theorem lawSel_eq_of_push (sel : Record → ℕ) (hu : Summable (recordProb u))
    (hv : Summable (recordProb v))
    (he : ∀ y, Cat.push p (recordProb u) y = Cat.push q (recordProb v) y) :
    lawSel (sel ∘ p) u = lawSel (sel ∘ q) v := by
  funext o
  rw [group_sel p sel hu, group_sel q sel hv, funext he]

/-- Exact equality for all real weights, including both order-recovery tests. -/
theorem weighted_eq_of_push (S : ℕ → Setup η) (hu : Summable (recordProb u))
    (hv : Summable (recordProb v))
    (he : ∀ y, Cat.push p (recordProb u) y = Cat.push q (recordProb v) y) (w : ℕ → ℝ) :
    weightedSuccess (2 ^ 4096) w (lawSel (Run.logicalOutcome S 157 ∘ p) u) =
      weightedSuccess (2 ^ 4096) w (lawSel (Run.logicalOutcome S 157 ∘ q) v) :=
  congrArg (weightedSuccess (2 ^ 4096) w) (lawSel_eq_of_push _ hu hv he)

variable [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {R : RunLayout} {inst : ShorOrderFindingInstance} {b : qs.Basis}

/-- Same V9 witness and synthesized pulse program. The reference summability
comes from `Inputs.native_mass`, independently of the choice of decoder. -/
theorem native_logical_eq (h : R.Inputs S inst qs b) (hv : Summable (recordProb v))
    (he : ∀ y, Cat.push p (recordProb v) y =
      Cat.push q (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y) :
    lawSel (Run.logicalOutcome S 157 ∘ p) v =
      lawSel (Run.logicalOutcome S 157 ∘ q) (R.nativePulses.eval (MState.init (qs.ket b))) ∧
    ∀ w : ℕ → ℝ, weightedSuccess (2 ^ 4096) w (lawSel (Run.logicalOutcome S 157 ∘ p) v) =
      R.succNative S b q w := by
  have hu := h.native_mass.1.summable
  exact ⟨lawSel_eq_of_push _ hv hu he, weighted_eq_of_push S hv hu he⟩

end Shor.VE2.Native.M1
