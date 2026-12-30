import ForShor.Lowering.Tree.Grammar
import ForShor.Lowering.Tree.Contract
import ForShor.Lowering.Tree.Node.Template
import ForShor.Lowering.Tree.Registry
import ForShor.Lowering.Tree.Connector.Statements
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.Lowering.Tree.Connector.Structural
import ForShor.Lowering.Tree.Transfer
import ForShor.ShorVerification.Implementation.Lowerer.Statement

/-!
# Dispatch: policy and tree to lowerer, coherence, unitarity, ordered controls, δ budget

The re-anchor of the dispatch layer onto the library's own definitions.

* C1 `policy_and_tree_to_lowerer`: a band policy whose every table is admissible,
  with a well-formed tree, gives the admissible lowerer `PhaseProductLowerer.ofTree P t`,
  whose reserve is `Shor.Tree.reserveNeed P t` and whose `choose` is the first band
  whose threshold the width reaches.
* C2 `coherent_has_unitary`, `coherent_iff_unitaryOf`, `unitaryOf_norm`: a measurement-free
  `MLowGate` (`coherentM`) has a unitary body (`unitaryOf`), and every `LowGate` preserves the
  norm under any `LowerGateClass` semantics.
* C3 `ordered_two_ctrl_ket`, `ordered_two_ctrl_swap`: the ordered two-control gate
  `X · Toffoli · X` flips the target exactly when the first control is set and the second clear;
  swapping the controls' roles changes the gate on a basis state.
* C4 `delta_budget_sound_one`, `delta_budget_overdraw`: a per-step pool
  `m · stepErr 1600 η + Σ ρ_j < δ` bounds the success loss below `δ` at factor one
  (`probability_of_success_pool_delta`); at equality the pool premise fails.

The semantic theorems quantify over an abstract `LowerGateClass` / `QSemantics`; the
concrete witnesses at the standard model `Shor.Model.qs` are in `NonVacuity.lean`
(`DispatchNV`).
-/

namespace ForShor.Lowering.Tree.Dispatch
open Shor

/-! ## C1 -/

/-- Conclusion (1) is `hcerts` unfolded (`ShorLoweringPolicy.Admissible` is a `def` over
exactly that binder); `_hdesc`, `_htree` are kept verbatim from the claim. -/
theorem policy_and_tree_to_lowerer (P : Shor.ShorLoweringPolicy) (t : Shor.ShorLoweringTree)
    (_hdesc : 0 < P.bands.length) (_htree : t.wellFormed P = true)
    (hcerts : ∀ b ∈ P.bands, b.table.Admissible) :
    P.Admissible ∧ (Shor.PhaseProductLowerer.ofTree P t).policy.Admissible ∧
    (Shor.PhaseProductLowerer.ofTree P t).need = _root_.Shor.Tree.reserveNeed P t ∧
    ∀ w, P.choose w = (P.bands.find? fun b => decide (b.threshold ≤ w)).map Shor.PolicyBand.table ∧
      ∀ T, P.choose w = some T → T.Admissible := by
  have hP : P.Admissible := hcerts
  exact ⟨hP, hP, rfl, fun w => ⟨rfl, fun T h => Shor.ShorLoweringPolicy.Admissible.of_choose hP h⟩⟩

/-! ## C2 (a) -/

theorem sf_unitaryOf_isSome_coherent (g : Shor.MLowGate) (u : Shor.LowGate)
    (h : ForShor.Lowering.Tree.unitaryOf g = some u) :
    ForShor.Lowering.Tree.coherentM g = true := by
  induction g generalizing u with
  | unitary g => simp [ForShor.Lowering.Tree.coherentM]
  | seq a b iha ihb =>
    simp only [ForShor.Lowering.Tree.unitaryOf] at h
    rcases hA : ForShor.Lowering.Tree.unitaryOf a with _ | ua <;>
      rcases hB : ForShor.Lowering.Tree.unitaryOf b with _ | ub <;> simp [hA, hB] at h
    simp [ForShor.Lowering.Tree.coherentM, iha ua hA, ihb ub hB]
  | measureReset _ => simp [ForShor.Lowering.Tree.unitaryOf] at h
  | ffPhase _ _ => simp [ForShor.Lowering.Tree.unitaryOf] at h

theorem coherent_has_unitary (g : Shor.MLowGate)
    (h : ForShor.Lowering.Tree.coherentM g = true) :
    ∃ u, ForShor.Lowering.Tree.unitaryOf g = some u := by
  induction g with
  | unitary g => exact ⟨g, rfl⟩
  | seq a b iha ihb =>
    simp only [ForShor.Lowering.Tree.coherentM, Bool.and_eq_true] at h
    obtain ⟨ua, hua⟩ := iha h.1
    obtain ⟨ub, hub⟩ := ihb h.2
    exact ⟨.seq ua ub, by simp [ForShor.Lowering.Tree.unitaryOf, hua, hub]⟩
  | measureReset _ => simp [ForShor.Lowering.Tree.coherentM] at h
  | ffPhase _ _ => simp [ForShor.Lowering.Tree.coherentM] at h

theorem coherent_iff_unitaryOf (g : Shor.MLowGate) :
    ForShor.Lowering.Tree.coherentM g = true ↔
      (ForShor.Lowering.Tree.unitaryOf g).isSome = true := by
  rw [Option.isSome_iff_exists]
  exact ⟨coherent_has_unitary g, fun ⟨u, hu⟩ => sf_unitaryOf_isSome_coherent g u hu⟩

/-! ## C4 -/

theorem sf_sum_stepErr_pool (m : ℕ) (η : ℝ) (ρ : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, (Shor.stepErr 1600 η + ρ j)
      = (m : ℝ) * Shor.stepErr 1600 η + ∑ j ∈ Finset.range m, ρ j := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section Budget
variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsCore qs]

theorem delta_budget_sound_one (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Shor.Reg) (r Q : ℕ)
    (Gapprox Gideal : Shor.Gate) (ψ : qs.State) (m : ℕ) (η δ : ℝ) (ρ : ℕ → ℝ)
    (_hη : 0 < η) (_hδ : 0 < δ) (_hρ : ∀ j < m, 0 ≤ ρ j)
    (hψ : ‖ψ‖ = 1) (hQ : 2 ^ Shor.regSize x ≤ Q)
    (hpool : (m : ℝ) * Shor.stepErr 1600 η + ∑ j ∈ Finset.range m, ρ j < δ)
    (hdist : ‖qs.eval Gapprox ψ - qs.eval Gideal ψ‖
      ≤ ∑ j ∈ Finset.range m, (Shor.stepErr 1600 η + ρ j)) :
    Shor.probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gapprox) (ψ := ψ)
      >
    Shor.probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gideal) (ψ := ψ)
      - δ := by
  exact Shor.probability_of_success_pool_delta (qs := qs) T verify x r Q Gapprox Gideal ψ
    (∑ j ∈ Finset.range m, (Shor.stepErr 1600 η + ρ j)) δ hψ hQ hdist
    (by rw [sf_sum_stepErr_pool]; exact hpool)

end Budget

/-- Shows only that the premise `ε < δ` of the pool lemma fails at the boundary (strict
bound); it does not claim the probability conclusion fails. -/
theorem delta_budget_overdraw :
    ∃ (m : ℕ) (η δ : ℝ) (ρ : ℕ → ℝ), 0 < η ∧ 0 < δ ∧ (∀ j < m, 0 ≤ ρ j) ∧
      δ ≤ (m : ℝ) * Shor.stepErr 1600 η + ∑ j ∈ Finset.range m, ρ j ∧
      ¬ ((m : ℝ) * Shor.stepErr 1600 η + ∑ j ∈ Finset.range m, ρ j < δ) := by
  have h : Shor.stepErr 1600 ((3200:ℝ)⁻¹) = 1 := by unfold Shor.stepErr; norm_num
  refine ⟨1, (3200:ℝ)⁻¹, 1, fun _ => 0, by norm_num, by norm_num, fun _ _ => le_rfl, ?_, ?_⟩ <;> simp [h]


section BasisLevel
variable {Basis : Type _} [RegEncoding Basis]

theorem sf_bit_qr_zero (q : ℕ) (b : Basis) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 0 b) = false := by
  simpa using bit_writeNat_qubitReg q 0 b (by norm_num)

theorem sf_bit_qr_one (q : ℕ) (b : Basis) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 1 b) = true := by
  simpa using bit_writeNat_qubitReg q 1 b (by norm_num)

theorem sf_bit_qr_ne (q p v : ℕ) (b : Basis) (hp : p ≠ q) :
    RegEncoding.bit p (RegEncoding.writeNat (qubitReg q) v b) = RegEncoding.bit p b := by
  apply RegEncoding.bit_writeNat_out
  simpa [qubitReg, Reg.singleton] using hp

/-- flip bit `q` -/
def sf_flip (q : ℕ) (b : Basis) : Basis :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

theorem sf_bit_flip_self (q : ℕ) (b : Basis) :
    RegEncoding.bit q (sf_flip q b) = !(RegEncoding.bit q b) := by
  unfold sf_flip
  cases h : RegEncoding.bit q b
  · simp [sf_bit_qr_one]
  · simp [sf_bit_qr_zero]

theorem sf_bit_flip_ne (q p : ℕ) (b : Basis) (hp : p ≠ q) :
    RegEncoding.bit p (sf_flip q b) = RegEncoding.bit p b := sf_bit_qr_ne _ _ _ _ hp

theorem sf_flip_flip (q : ℕ) (b : Basis) : sf_flip q (sf_flip q b) = b := by
  apply RegEncoding.basis_ext; intro p
  by_cases hp : p = q
  · subst hp; rw [sf_bit_flip_self, sf_bit_flip_self]; simp
  · rw [sf_bit_flip_ne _ _ _ hp, sf_bit_flip_ne _ _ _ hp]

theorem sf_flip_ne (q : ℕ) (b : Basis) : sf_flip q b ≠ b := by
  intro h
  have := congrArg (RegEncoding.bit q) h
  rw [sf_bit_flip_self] at this
  cases hb : RegEncoding.bit q b <;> simp [hb] at this
end BasisLevel

section GateLevel
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem sf_evalL_zero (L : LowGate) : LowerGateClass.evalL (qs := qs) L 0 = 0 :=
  LowerGateClass.evalL_zero qs L

theorem sf_inner_evalL_of_ket (L : LowGate)
    (hk : ∀ b b' : qs.Basis, inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b'))
    (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL L ψ) (LowerGateClass.evalL L φ) = inner ℂ ψ φ := by
  have hket : ∀ b φ, inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L φ) = inner ℂ (qs.ket b) φ := by
    intro b φ
    refine qs.state_induction (fun φ => inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L φ) = inner ℂ (qs.ket b) φ) ?_ ?_ ?_ ?_ φ
    · simp [sf_evalL_zero L]
    · intro ψ φ hψ hφ
      rw [LowerGateClass.evalL_add, inner_add_right, inner_add_right, hψ, hφ]
    · intro a ψ hψ
      rw [LowerGateClass.evalL_smul, inner_smul_right, inner_smul_right, hψ]
    · exact hk b
  refine qs.state_induction (fun ψ => ∀ φ, inner ℂ (LowerGateClass.evalL L ψ)
    (LowerGateClass.evalL L φ) = inner ℂ ψ φ) ?_ ?_ ?_ ?_ ψ φ
  · intro φ; simp [sf_evalL_zero L]
  · intro ψ ψ' hψ hψ' φ
    rw [LowerGateClass.evalL_add, inner_add_left, inner_add_left, hψ, hψ']
  · intro a ψ hψ φ
    rw [LowerGateClass.evalL_smul, inner_smul_left, inner_smul_left, hψ]
  · exact hket

theorem sf_norm_evalL_of_inner (L : LowGate)
    (h : ∀ ψ φ : qs.State, inner ℂ (LowerGateClass.evalL L ψ) (LowerGateClass.evalL L φ)
      = inner ℂ ψ φ) (φ : qs.State) :
    ‖LowerGateClass.evalL L φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (LowerGateClass.evalL L φ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) φ, h]

theorem sf_evalL_adj_injective (L : LowGate) :
    Function.Injective (LowerGateClass.evalL (qs := qs) (LowGate.adj L)) := by
  intro a b h
  have h' := congrArg (LowerGateClass.evalL (qs := qs) (LowGate.adj (LowGate.adj L))) h
  rwa [LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply] at h'

theorem sf_evalL_apply_adj (L : LowGate) (ψ : qs.State) :
    LowerGateClass.evalL L (LowerGateClass.evalL (LowGate.adj L) ψ) = ψ := by
  apply sf_evalL_adj_injective (qs := qs) L
  rw [LowerGateClass.evalL_adj_apply]

theorem sf_inner_evalL_of_ketperm (g : LowGate)
    (hk : ∀ b : qs.Basis, ∃ c, LowerGateClass.evalL g (qs.ket b) = qs.ket c)
    (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL g ψ) (LowerGateClass.evalL g φ) = inner ℂ ψ φ := by
  refine sf_inner_evalL_of_ket _ ?_ ψ φ
  intro b b'
  obtain ⟨c, hc⟩ := hk b
  obtain ⟨d, hd⟩ := hk b'
  by_cases e : b = b'
  · subst b'
    rw [hc, qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
  have ne : c ≠ d := by
    intro eq
    subst d
    have h := congrArg (LowerGateClass.evalL (qs := qs) (LowGate.adj g)) (hc.trans hd.symm)
    rw [LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply] at h
    exact e (qs.ket_inj h)
  rw [hc, hd, qs.ket_inner_eq_zero_of_ne ne, qs.ket_inner_eq_zero_of_ne e]

theorem sf_H_ket_inner (q : ℕ) (b b' : qs.Basis) :
    inner ℂ (LowerGateClass.evalL (LowGate.H q) (qs.ket b))
        (LowerGateClass.evalL (LowGate.H q) (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b') := by
  rw [LowerGateClass.evalL_H_ket, LowerGateClass.evalL_H_ket]
  set b0 := RegEncoding.writeNat (qubitReg q) 0 b with hb0
  set b1 := RegEncoding.writeNat (qubitReg q) 1 b with hb1
  set c0 := RegEncoding.writeNat (qubitReg q) 0 b' with hc0
  set c1 := RegEncoding.writeNat (qubitReg q) 1 b' with hc1
  have hq0 : RegEncoding.bit q b0 = false := sf_bit_qr_zero q b
  have hq1 : RegEncoding.bit q b1 = true := sf_bit_qr_one q b
  have hr0 : RegEncoding.bit q c0 = false := sf_bit_qr_zero q b'
  have hr1 : RegEncoding.bit q c1 = true := sf_bit_qr_one q b'
  have h01 : b0 ≠ c1 := fun h => by rw [h, hr1] at hq0; exact Bool.noConfusion hq0
  have h10 : b1 ≠ c0 := fun h => by rw [h, hr0] at hq1; exact Bool.noConfusion hq1
  by_cases hE : ∀ p, p ≠ q → RegEncoding.bit p b = RegEncoding.bit p b'
  · have e0 : b0 = c0 := by
      apply RegEncoding.basis_ext; intro p
      by_cases hp : p = q
      · subst hp; rw [hq0, hr0]
      · rw [hb0, hc0, sf_bit_qr_ne _ _ _ _ hp, sf_bit_qr_ne _ _ _ _ hp]
        exact hE p hp
    have e1 : b1 = c1 := by
      apply RegEncoding.basis_ext; intro p
      by_cases hp : p = q
      · subst hp; rw [hq1, hr1]
      · rw [hb1, hc1, sf_bit_qr_ne _ _ _ _ hp, sf_bit_qr_ne _ _ _ _ hp]
        exact hE p hp
    have i00 : inner ℂ (qs.ket b0) (qs.ket c0) = 1 := qs.ket_inner_eq_of_eq e0
    have i11 : inner ℂ (qs.ket b1) (qs.ket c1) = 1 := qs.ket_inner_eq_of_eq e1
    have i01 : inner ℂ (qs.ket b0) (qs.ket c1) = 0 := qs.ket_inner_eq_zero_of_ne h01
    have i10 : inner ℂ (qs.ket b1) (qs.ket c0) = 0 := qs.ket_inner_eq_zero_of_ne h10
    have hh2 : ((1 / Real.sqrt (2 : ℝ) : ℂ)) * ((1 / Real.sqrt (2 : ℝ) : ℂ)) = 1 / 2 := by
      have : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast this
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      field_simp
      rw [h2]
    have hconj : (starRingEnd ℂ) ((1 / Real.sqrt (2 : ℝ) : ℂ)) = ((1 / Real.sqrt (2 : ℝ) : ℂ)) := by
      simp only [map_div₀, map_one, Complex.conj_ofReal]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, i00, i11, i01,
      i10, hconj]
    by_cases hbb : b = b'
    · subst hbb
      rw [qs.ket_inner_eq_of_eq rfl]
      cases RegEncoding.bit q b <;> simp <;> linear_combination 2 * hh2
    · have hbit : RegEncoding.bit q b ≠ RegEncoding.bit q b' := by
        intro h
        apply hbb
        apply RegEncoding.basis_ext; intro p
        by_cases hp : p = q
        · subst hp; exact h
        · exact hE p hp
      rw [qs.ket_inner_eq_zero_of_ne hbb]
      cases h1 : RegEncoding.bit q b <;> cases h2 : RegEncoding.bit q b' <;>
        rw [h1, h2] at hbit <;> simp at hbit <;> simp
  · have n00 : b0 ≠ c0 := fun e => hE (fun p hp => by
      have := congrArg (RegEncoding.bit p) e
      rwa [hb0, hc0, sf_bit_qr_ne _ _ _ _ hp, sf_bit_qr_ne _ _ _ _ hp] at this) |>.elim
    have n11 : b1 ≠ c1 := fun e => hE (fun p hp => by
      have := congrArg (RegEncoding.bit p) e
      rwa [hb1, hc1, sf_bit_qr_ne _ _ _ _ hp, sf_bit_qr_ne _ _ _ _ hp] at this) |>.elim
    have hbb : b ≠ b' := fun e => hE (fun p _ => by rw [e])
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      qs.ket_inner_eq_zero_of_ne n00, qs.ket_inner_eq_zero_of_ne n11,
      qs.ket_inner_eq_zero_of_ne h01, qs.ket_inner_eq_zero_of_ne h10,
      qs.ket_inner_eq_zero_of_ne hbb]
    simp

theorem sf_inner_evalL_H (q : ℕ) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL (LowGate.H q) ψ)
        (LowerGateClass.evalL (LowGate.H q) φ) = inner ℂ ψ φ :=
  sf_inner_evalL_of_ket _ (sf_H_ket_inner q) ψ φ

theorem sf_inner_evalL_Phase (q : ℕ) (θ : Angle) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL (LowGate.Phase q θ) ψ)
        (LowerGateClass.evalL (LowGate.Phase q θ) φ) = inner ℂ ψ φ :=
  Shor.inner_evalL_Phase (qs := qs) q θ ψ φ

theorem sf_inner_evalL_all (u : LowGate) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL u ψ) (LowerGateClass.evalL u φ) = inner ℂ ψ φ := by
  induction u generalizing ψ φ with
  | id => rw [LowerGateClass.evalL_id, LowerGateClass.evalL_id]
  | seq U V ihU ihV =>
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, ihV, ihU]
  | adj U ih =>
    have := ih (LowerGateClass.evalL (LowGate.adj U) ψ) (LowerGateClass.evalL (LowGate.adj U) φ)
    rw [sf_evalL_apply_adj, sf_evalL_apply_adj] at this
    exact this.symm
  | H q => exact sf_inner_evalL_H q ψ φ
  | X q => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_X_ket q b⟩) ψ φ
  | Phase q θ => exact sf_inner_evalL_Phase q θ ψ φ
  | CNOT c t => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_CNOT_ket c t b⟩) ψ φ
  | Toffoli a b t => exact sf_inner_evalL_of_ketperm _ (fun x => ⟨_, LowerGateClass.evalL_Toffoli_ket a b t x⟩) ψ φ
  | ShiftL r n => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_shiftL_ket_total r n b⟩) ψ φ
  | ShiftR r n => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_shiftR_ket_total r n b⟩) ψ φ
  | Negate r => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_negate_ket_total r b⟩) ψ φ
  | AddScaled d s ng sh => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_addScaled_ket_total d s ng sh b⟩) ψ φ
  | zeroExtend r n => rw [LowerGateClass.evalL_zeroExtend_id, LowerGateClass.evalL_zeroExtend_id]
  | signExtend r n => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_signExtend_ket_total r n b⟩) ψ φ
  | zeroDealloc r n => rw [LowerGateClass.evalL_zeroDealloc_id, LowerGateClass.evalL_zeroDealloc_id]
  | signDealloc r n => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_signDealloc_ket_total r n b⟩) ψ φ
  | RadixReverse r m => exact sf_inner_evalL_of_ketperm _ (fun b => ⟨_, LowerGateClass.evalL_radixReverse_ket_total r m b⟩) ψ φ

theorem unitaryOf_norm (u : LowGate) (ψ : qs.State) :
    ‖LowerGateClass.evalL (qs := qs) u ψ‖ = ‖ψ‖ :=
  sf_norm_evalL_of_inner u (sf_inner_evalL_all u) ψ



theorem sf_three_gate_ket (e0 e1 t : ℕ) (h01 : e0 ≠ e1) (h0t : e0 ≠ t) (h1t : e1 ≠ t)
    (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (LowGate.seq (LowGate.X e1) (LowGate.seq (LowGate.Toffoli e0 e1 t) (LowGate.X e1))) (qs.ket b)
      = qs.ket (if RegEncoding.bit e0 b = true ∧ RegEncoding.bit e1 b = false then sf_flip t b else b) := by
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_X_ket, LowerGateClass.evalL_seq,
    LowerGateClass.evalL_Toffoli_ket, LowerGateClass.evalL_X_ket]
  change qs.ket (sf_flip e1 (toffoliBasis e0 e1 t (sf_flip e1 b))) = _
  congr 1
  have b0 : RegEncoding.bit e0 (sf_flip e1 b) = RegEncoding.bit e0 b := sf_bit_flip_ne _ _ _ h01
  have b1 : RegEncoding.bit e1 (sf_flip e1 b) = !RegEncoding.bit e1 b := sf_bit_flip_self _ _
  have bt : RegEncoding.bit t (sf_flip e1 b) = RegEncoding.bit t b := sf_bit_flip_ne _ _ _ h1t.symm
  unfold toffoliBasis
  rw [if_neg (by simp [h01, h0t, h1t])]
  by_cases hc : RegEncoding.bit e0 b = true ∧ RegEncoding.bit e1 b = false
  · rw [if_pos hc, if_pos (by rw [b0, b1]; simp [hc.1, hc.2])]
    apply RegEncoding.basis_ext; intro p
    change RegEncoding.bit p (sf_flip e1 (sf_flip t (sf_flip e1 b))) = RegEncoding.bit p (sf_flip t b)
    by_cases hp1 : p = e1
    · subst hp1
      rw [sf_bit_flip_self, sf_bit_flip_ne _ _ _ h1t, sf_bit_flip_self, sf_bit_flip_ne _ _ _ h1t]; simp
    · by_cases hpt : p = t
      · subst hpt
        rw [sf_bit_flip_ne _ _ _ hp1, sf_bit_flip_self, sf_bit_flip_self, sf_bit_flip_ne _ _ _ hp1]
      · rw [sf_bit_flip_ne _ _ _ hp1, sf_bit_flip_ne _ _ _ hpt, sf_bit_flip_ne _ _ _ hp1,
          sf_bit_flip_ne _ _ _ hpt]
  · rw [if_neg hc, if_neg (by rw [b0, b1]; intro h; apply hc; refine ⟨h.1, ?_⟩; simpa using h.2)]
    exact sf_flip_flip _ _

theorem ordered_two_ctrl_ket (c0 c1 t sense : ℕ) (h01 : c0 ≠ c1) (h0t : c0 ≠ t) (h1t : c1 ≠ t)
    (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (LowGate.seq (LowGate.X (if sense = 1 then c1 else c0))
          (LowGate.seq (LowGate.Toffoli (if sense = 1 then c0 else c1)
              (if sense = 1 then c1 else c0) t)
            (LowGate.X (if sense = 1 then c1 else c0)))) (qs.ket b)
      = qs.ket (if RegEncoding.bit (if sense = 1 then c0 else c1) b = true ∧
            RegEncoding.bit (if sense = 1 then c1 else c0) b = false then
          RegEncoding.writeNat (qubitReg t) (if RegEncoding.bit t b then 0 else 1) b else b) := by
  by_cases hs : sense = 1
  · simp only [hs, if_true]
    exact sf_three_gate_ket c0 c1 t h01 h0t h1t b
  · simp only [hs, if_false]
    exact sf_three_gate_ket c1 c0 t h01.symm h1t h0t b

theorem ordered_two_ctrl_swap (c0 c1 t : ℕ) (h01 : c0 ≠ c1) (h0t : c0 ≠ t) (h1t : c1 ≠ t) :
    ∃ b : qs.Basis,
      LowerGateClass.evalL (qs := qs)
        (LowGate.seq (LowGate.X c0) (LowGate.seq (LowGate.Toffoli c1 c0 t) (LowGate.X c0)))
        (qs.ket b)
      ≠ LowerGateClass.evalL (qs := qs)
        (LowGate.seq (LowGate.X c1) (LowGate.seq (LowGate.Toffoli c0 c1 t) (LowGate.X c1)))
        (qs.ket b) := by
  refine ⟨RegEncoding.writeNat (qubitReg c0) 1 RegEncoding.zero, ?_⟩
  set b : qs.Basis := RegEncoding.writeNat (qubitReg c0) 1 RegEncoding.zero with hb
  have hb0 : RegEncoding.bit c0 b = true := sf_bit_qr_one _ _
  have hb1 : RegEncoding.bit c1 b = false := by
    rw [hb, sf_bit_qr_ne _ _ _ _ h01.symm, RegEncoding.bit_zero]
  have e0 := ordered_two_ctrl_ket (qs := qs) c0 c1 t 0 h01 h0t h1t b
  have e1 := ordered_two_ctrl_ket (qs := qs) c0 c1 t 1 h01 h0t h1t b
  simp only [zero_ne_one, one_ne_zero, ↓reduceIte] at e0 e1
  rw [e0, e1]
  simp only [zero_ne_one, one_ne_zero, ↓reduceIte, hb0, hb1, true_and, Bool.false_eq_true, and_false,
    and_true]
  intro h
  exact sf_flip_ne t b (qs.ket_inj h).symm

end GateLevel

end ForShor.Lowering.Tree.Dispatch
