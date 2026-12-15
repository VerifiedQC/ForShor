/-
Provenance (VE-P11 promotion). `sf_runs/VE-P11/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2d`
at 583ae4898, $0.71; check-final PASS 3/3, every target kernel-checked, axioms [propext, Classical.choice,
Quot.sound]; sf-judge and both reference judges faithful; transcript clean). Claims: C1 `LayerCentered`, C2
`LayeredCircuit` (main), C3 `CensusLayers`. Verbatim except: reference-name aliases in `Shor.VE2.Reference`
(`packages/VE-P11/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks appended.
-/
import ForShor.Extensions.VE2.QFTLayers

namespace Shor.VE2.QFTLayers

open Shor Shor.VE2.Leaf

section sf
variable {qs : QSemantics}

theorem sf_decomp (ψ : qs.State) :
    ∃ (s : Finset qs.Basis) (a : qs.Basis → ℂ), ψ = ∑ b ∈ s, a b • qs.ket b := by
  classical
  revert ψ
  refine qs.state_induction _ ⟨∅, fun _ => 0, by simp⟩ ?_ ?_ ?_
  · rintro ψ φ ⟨s, a, rfl⟩ ⟨s', a', rfl⟩
    refine ⟨s ∪ s', fun b => (if b ∈ s then a b else 0) + (if b ∈ s' then a' b else 0), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (f := fun b => (if b ∈ s then a b else 0) • qs.ket b)]
      · exact Finset.sum_congr rfl fun b hb => by simp [hb]
      · intro b _ hb; simp [hb]
    · rw [← Finset.sum_subset Finset.subset_union_right (f := fun b => (if b ∈ s' then a' b else 0) • qs.ket b)]
      · exact Finset.sum_congr rfl fun b hb => by simp [hb]
      · intro b _ hb; simp [hb]
  · rintro c ψ ⟨s, a, rfl⟩
    exact ⟨s, fun b => c * a b, by simp [Finset.smul_sum, smul_smul]⟩
  · intro b
    exact ⟨{b}, fun _ => 1, by simp⟩

theorem sf_diag_isometry (U : DiagPhase qs) (ψ : qs.State) : ‖U.op ψ‖ = ‖ψ‖ := by
  obtain ⟨s, a, rfl⟩ := sf_decomp ψ
  rw [sf_diag_op_sum]
  have h1 : ∀ b, ‖Complex.exp (2 * Real.pi * Complex.I * ((U.turn b : ℝ) : ℂ))‖ = 1 := by
    intro b
    have : 2 * (Real.pi : ℂ) * Complex.I * (((U.turn b : ℝ)) : ℂ)
        = ((2 * Real.pi * (U.turn b : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have : ‖∑ b ∈ s, (a b * Complex.exp (2 * Real.pi * Complex.I * ((U.turn b : ℝ) : ℂ))) • qs.ket b‖ ^ 2
      = ‖∑ b ∈ s, a b • qs.ket b‖ ^ 2 := by
    rw [sf_norm_sq_sum, sf_norm_sq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [norm_mul, h1, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem sf_center_norm (D : ℚ) : ‖center D‖ = 1 := by
  unfold center
  have : 2 * (Real.pi : ℂ) * Complex.I * (((D / 2 : ℚ) : ℝ) : ℂ)
      = ((2 * Real.pi * ((D / 2 : ℚ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

/-- The diagonal phase map `center D • T`. -/
noncomputable def sf_centerDiag (T : DiagPhase qs) (D : ℚ) : DiagPhase qs where
  op := fun ψ => center D • T.op ψ
  op_add := fun ψ χ => by simp [T.op_add]
  op_smul := fun a ψ => by simp [T.op_smul, smul_comm a]
  turn := fun b => T.turn b + D / 2
  op_ket := fun b => by
    rw [T.op_ket, smul_smul, center, ← Complex.exp_add]
    congr 2
    push_cast; ring

theorem sf_C1 : LayerCentered qs := by
  intro E T D h ψ
  have key := Shor.VE2.Reference.ve_p9_norm qs E (sf_centerDiag T D) (D / 2) ?_ ψ
  · have : (2 * Real.pi * (((D / 2 : ℚ)) : ℝ)) = Real.pi * (D : ℝ) := by push_cast; ring
    rw [this] at key
    exact key
  · intro b
    obtain ⟨h0, h1⟩ := h b
    have := sf_distZ_le_abs_sub_int (E.turn b - (T.turn b + D / 2)) 0
    refine this.trans ?_
    simp only [Int.cast_zero, sub_zero]
    rw [abs_le]; constructor <;> linarith

theorem sf_exactRun_add (l : List (Stage qs)) : ∀ x y, exactRun l (x + y) = exactRun l x + exactRun l y := by
  induction l with
  | nil => intro x y; rfl
  | cons s l ih => intro x y; simp only [exactRun, map_add, s.E.op_add]; exact ih _ _

theorem sf_exactRun_smul (l : List (Stage qs)) : ∀ (a : ℂ) x, exactRun l (a • x) = a • exactRun l x := by
  induction l with
  | nil => intro a x; rfl
  | cons s l ih => intro a x; simp only [exactRun, map_smul, s.E.op_smul]; exact ih _ _

theorem sf_truncRun_smul (l : List (Stage qs)) : ∀ (a : ℂ) x, truncRun l (a • x) = a • truncRun l x := by
  induction l with
  | nil => intro a x; rfl
  | cons s l ih => intro a x; simp only [truncRun, map_smul, s.T.op_smul]; exact ih _ _

theorem sf_exactRun_norm (l : List (Stage qs)) : ∀ x, ‖exactRun l x‖ = ‖x‖ := by
  induction l with
  | nil => intro x; rfl
  | cons s l ih => intro x; simp only [exactRun]; rw [ih, sf_diag_isometry, s.V_norm]

theorem sf_exactRun_sub (l : List (Stage qs)) (x y : qs.State) :
    exactRun l (x - y) = exactRun l x - exactRun l y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, sf_exactRun_add, sf_exactRun_smul, neg_one_smul, ← sub_eq_add_neg]

theorem sf_C2 : LayeredCircuit qs := by
  intro l
  induction l with
  | nil => intro ψ; simp [exactRun, truncRun]
  | cons s l ih =>
    intro ψ
    have hxn : ‖s.V ψ‖ = ‖ψ‖ := s.V_norm ψ
    have hC1 := sf_C1 (qs := qs) s.E s.T s.D s.trunc (s.V ψ)
    have hB : ‖center s.D • s.T.op (s.V ψ)‖ = ‖s.V ψ‖ := by
      rw [norm_smul, sf_center_norm, one_mul, sf_diag_isometry]
    have hIH := ih (center s.D • s.T.op (s.V ψ))
    have e1 : exactRun (s :: l) ψ = exactRun l (s.E.op (s.V ψ)) := rfl
    have e3 : ((s :: l).map fun s => center s.D).prod • truncRun (s :: l) ψ
        = (l.map fun s => center s.D).prod • truncRun l (center s.D • s.T.op (s.V ψ)) := by
      show ((s :: l).map fun s => center s.D).prod • truncRun l (s.T.op (s.V ψ)) = _
      rw [List.map_cons, List.prod_cons, mul_comm, mul_smul, sf_truncRun_smul]
    rw [e1, e3]
    have split : exactRun l (s.E.op (s.V ψ)) - (l.map fun s => center s.D).prod •
          truncRun l (center s.D • s.T.op (s.V ψ))
        = exactRun l (s.E.op (s.V ψ) - center s.D • s.T.op (s.V ψ)) +
          (exactRun l (center s.D • s.T.op (s.V ψ)) - (l.map fun s => center s.D).prod •
            truncRun l (center s.D • s.T.op (s.V ψ))) := by
      rw [sf_exactRun_sub]; abel
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [sf_exactRun_norm]
    simp only [List.map_cons, List.sum_cons]
    rw [hB, hxn] at hIH
    rw [hxn] at hC1
    nlinarith [hC1, hIH]

theorem sf_range_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sf_C3 : CensusLayers := by
  intro w p
  unfold qftLayerWidths Budget.qftCensus
  rw [List.map_append, List.sum_append, List.map_map, Function.comp_def, sf_range_sum]
  simp [two_mul]

end sf

theorem layerCentered (qs : QSemantics) : LayerCentered qs := sf_C1
theorem layeredCircuit (qs : QSemantics) : LayeredCircuit qs := sf_C2
theorem censusLayers : CensusLayers := sf_C3

end Shor.VE2.QFTLayers


namespace Shor.VE2.Reference
open Shor Shor.VE2.QFTLayers

/-- Reference-name alias (`packages/VE-P11/_judge/Reference.lean`). -/
theorem ve_p11_layer (qs : QSemantics) : LayerCentered qs :=
  Shor.VE2.QFTLayers.layerCentered qs

/-- Reference-name alias (`packages/VE-P11/_judge/Reference.lean`). -/
theorem ve_p11_circuit (qs : QSemantics) : LayeredCircuit qs :=
  Shor.VE2.QFTLayers.layeredCircuit qs

/-- Reference-name alias (`packages/VE-P11/_judge/Reference.lean`). -/
theorem ve_p11_census : CensusLayers :=
  Shor.VE2.QFTLayers.censusLayers

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p11_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p11_layer

/-- info: 'Shor.VE2.Reference.ve_p11_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p11_circuit

/-- info: 'Shor.VE2.Reference.ve_p11_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p11_census
