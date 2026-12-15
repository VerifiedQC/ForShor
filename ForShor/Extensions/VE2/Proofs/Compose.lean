/-
Provenance (VE-P12 promotion). `sf_runs/VE-P12/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2d`
at 583ae4898; check-final PASS 5/5, every target kernel-checked, standard axioms; sf-judge and both reference
judges faithful; transcript clean). Claims: C1 `EvalSub`, C2 `Contract`, C3 `Telescope` (main), C4 `LawDist`, C5 `ComposeTV` (TV ≤ Σ ε_k). Verbatim except: reference-name aliases in `Shor.VE2.Reference`
(`packages/VE-P12/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks appended.
-/
import ForShor.Extensions.VE2.Compose

namespace Shor.VE2.Compose

open Shor Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-! ### N0: linearity helpers -/

/-- N0a: a gate's evaluation as a bundled linear map. -/
noncomputable def sf_gateLin (U : Gate) : qs.State →ₗ[ℂ] qs.State where
  toFun := qs.eval U
  map_add' := GateSemanticsCore.eval_add U
  map_smul' := GateSemanticsCore.eval_smul U

/-- N0b: a low-level gate's evaluation as a bundled linear map. -/
noncomputable def sf_lowLin (L : LowGate) : qs.State →ₗ[ℂ] qs.State where
  toFun := LowerGateClass.evalL (qs := qs) L
  map_add' := LowerGateClass.evalL_add L
  map_smul' := LowerGateClass.evalL_smul L

/-- N0c: `measureResetBranch` commutes with subtraction. -/
theorem sf_mrb_sub (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    (q : Nat) (b : Bool) (φ χ : qs.State) :
    measureResetBranch (qs := qs) q b (φ - χ) = measureResetBranch (qs := qs) q b φ - measureResetBranch (qs := qs) q b χ := by
  unfold measureResetBranch
  cases b
  · simp [map_sub]
  · simp only [ite_true, map_sub]
    exact (sf_gateLin qs (Gate.X q)).map_sub _ _

/-! ### N1: C1 -/

theorem sf_evalSub : EvalSub qs := by
  intro P
  induction P with
  | unitary g =>
    intro ψ φ; funext r
    exact (sf_gateLin qs g).map_sub _ _
  | seq a b iha ihb =>
    intro ψ φ
    show MGateX.eval b (MGateX.eval a (ψ - φ)) = MGateX.eval b (MGateX.eval a ψ) - MGateX.eval b (MGateX.eval a φ)
    rw [iha, ihb]
  | measureReset q =>
    intro ψ φ; funext r
    simp only [MGateX.eval, Pi.sub_apply]
    split_ifs with h
    · simp
    · exact sf_mrb_sub qs _ _ _ _
  | ffPhase q j =>
    intro ψ φ; funext r
    exact (sf_lowLin qs _).map_sub _ _
  | ffLow f =>
    intro ψ φ; funext r
    exact (sf_lowLin qs _).map_sub _ _

theorem sf_mnorm_nonneg (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    (f : MState qs) : 0 ≤ mnorm qs f := by
  exact Real.sqrt_nonneg _

theorem sf_mass_add (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    {f g : MState qs} (hf : Mass qs f) (hg : Mass qs g) :
    Mass qs (f + g) ∧ mnorm qs (f + g) ≤ mnorm qs f + mnorm qs g := by
  have h := Real.Lp_add_le_tsum_of_nonneg (p := 2) (f := fun r => ‖f r‖) (g := fun r => ‖g r‖)
    (by norm_num) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by simpa [Real.rpow_two] using (show Summable fun r => ‖f r‖ ^ 2 from hf)) (by simpa [Real.rpow_two] using (show Summable fun r => ‖g r‖ ^ 2 from hg))
  simp only [Real.rpow_two] at h
  obtain ⟨hs, hle⟩ := h
  have hmono : ∀ r, ‖(f + g) r‖ ^ 2 ≤ (‖f r‖ + ‖g r‖) ^ 2 := fun r =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hsum : Mass qs (f + g) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hmono hs
  refine ⟨hsum, ?_⟩
  unfold mnorm
  calc Real.sqrt (∑' r, ‖(f + g) r‖ ^ 2) ≤ Real.sqrt (∑' r, (‖f r‖ + ‖g r‖) ^ 2) :=
        Real.sqrt_le_sqrt (hsum.tsum_le_tsum hmono hs)
    _ ≤ _ := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        simpa using hle

theorem sf_mass_neg (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    {f : MState qs} (hf : Mass qs f) : Mass qs (-f) := by
  simpa [Mass] using hf

theorem sf_mass_sub {f g : MState qs} (hf : Mass qs f) (hg : Mass qs g) : Mass qs (f - g) := by
  rw [sub_eq_add_neg]; exact (sf_mass_add qs hf (sf_mass_neg qs hg)).1

theorem sf_mnorm_zero (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    : mnorm qs (0 : MState qs) = 0 := by
  simp [mnorm]

/-! ### N3: C2 -/

theorem sf_contract : Contract qs := by
  intro P hP ψ φ hm
  rw [← sf_evalSub qs P ψ φ]
  have hd : HasSum (recordProb (ψ - φ)) (∑' r, ‖(ψ - φ) r‖ ^ 2) := hm.hasSum
  have h2 := Shor.VE2.hasSum_recordProb_eval P hP hd
  refine ⟨h2.summable, ?_⟩
  unfold mnorm
  have := h2.tsum_eq
  simp only [recordProb] at this
  rw [this]

theorem sf_hasSum_runSteps (l : List MGateX) (hl : ∀ a ∈ l, a.Isom qs) {ψ : MState qs} {s : ℝ}
    (h : HasSum (recordProb ψ) s) : HasSum (recordProb (runSteps qs l ψ)) s := by
  induction l generalizing ψ with
  | nil => exact h
  | cons a l ih =>
    exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      (Shor.VE2.hasSum_recordProb_eval a (hl a List.mem_cons_self) h)

theorem sf_contract_list (l : List MGateX) (hl : ∀ a ∈ l, a.Isom qs) (ψ φ : MState qs)
    (hm : Mass qs (ψ - φ)) :
    Mass qs (runSteps qs l ψ - runSteps qs l φ) ∧
      mnorm qs (runSteps qs l ψ - runSteps qs l φ) = mnorm qs (ψ - φ) := by
  induction l generalizing ψ φ with
  | nil => exact ⟨hm, rfl⟩
  | cons a l ih =>
    obtain ⟨m1, e1⟩ := sf_contract qs a (hl a List.mem_cons_self) ψ φ hm
    obtain ⟨m2, e2⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _ _ m1
    exact ⟨m2, e2.trans e1⟩

theorem sf_prefixState_zero (ideal : List MGateX) (ψ₀ : MState qs) :
    prefixState qs ideal ψ₀ 0 = ψ₀ := by
  simp [prefixState, runSteps]

theorem sf_prefixState_succ (a : MGateX) (l : List MGateX) (ψ₀ : MState qs) (k : ℕ) :
    prefixState qs (a :: l) ψ₀ (k + 1) = prefixState qs l (a.eval ψ₀) k := by
  unfold prefixState
  rw [List.take_succ_cons]
  rfl

theorem sf_getD_succ (a d : MGateX) (l : List MGateX) (k : ℕ) :
    (a :: l).getD (k + 1) d = l.getD k d := by
  simp

theorem sf_telescope : Telescope qs := by
  intro ideal
  induction ideal with
  | nil =>
    intro actual ε ψ₀ hlen hm hI hA hε
    cases actual with
    | nil => simp [runSteps, sf_mnorm_zero]
    | cons => simp at hlen
  | cons a l ih =>
    intro actual ε ψ₀ hlen hm hI hA hε
    cases actual with
    | nil => simp at hlen
    | cons a' l' =>
      have hlen' : l.length = l'.length := by simpa using hlen
      have hI_a := hI a List.mem_cons_self
      have hA_a' := hA a' List.mem_cons_self
      have hI_l : ∀ b ∈ l, b.Isom qs := fun b hb => hI b (List.mem_cons_of_mem _ hb)
      have hA_l' : ∀ b ∈ l', b.Isom qs := fun b hb => hA b (List.mem_cons_of_mem _ hb)
      have h0 : HasSum (recordProb ψ₀) (∑' r, ‖ψ₀ r‖ ^ 2) := hm.hasSum
      have h1 := Shor.VE2.hasSum_recordProb_eval a hI_a h0
      have h1' := Shor.VE2.hasSum_recordProb_eval a' hA_a' h0
      have hm1 : Mass qs (a.eval ψ₀) := h1.summable
      have hm1' : Mass qs (a'.eval ψ₀) := h1'.summable
      have hd1 : Mass qs (a'.eval ψ₀ - a.eval ψ₀) := sf_mass_sub qs hm1' hm1
      obtain ⟨mA, eA⟩ := sf_contract_list qs l' hA_l' (a'.eval ψ₀) (a.eval ψ₀) hd1
      have e0 := hε 0 (by simp)
      rw [List.getD_cons_zero, List.getD_cons_zero, sf_prefixState_zero] at e0
      have ih' := ih l' (fun k => ε (k + 1)) (a.eval ψ₀) hlen' hm1 hI_l hA_l' (by
        intro k hk
        have := hε (k + 1) (by simpa using hk)
        rwa [sf_getD_succ, sf_getD_succ, sf_prefixState_succ] at this)
      have hR := sf_hasSum_runSteps qs l' hA_l' h1
      have hR2 := sf_hasSum_runSteps qs l hI_l h1
      have mB := sf_mass_sub qs hR.summable hR2.summable
      have key : runSteps qs (a' :: l') ψ₀ - runSteps qs (a :: l) ψ₀ =
          (runSteps qs l' (a'.eval ψ₀) - runSteps qs l' (a.eval ψ₀)) +
          (runSteps qs l' (a.eval ψ₀) - runSteps qs l (a.eval ψ₀)) := by
        simp only [runSteps]; abel
      rw [key]
      have hadd := (sf_mass_add qs mA mB).2
      rw [eA] at hadd
      rw [List.length_cons, Finset.sum_range_succ']
      linarith

/-! ### N8: C4 -/

theorem sf_lawDist : LawDist qs := by
  intro u v hu hv
  have hd : Mass qs (u - v) := sf_mass_sub qs hu.summable hv.summable
  have hS : Summable (fun r => (‖u r‖ + ‖v r‖) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      ((hu.summable.mul_left 2).add (hv.summable.mul_left 2) : Summable (fun r => 2 * recordProb u r + 2 * recordProb v r))
    unfold recordProb
    nlinarith [sq_nonneg (‖u r‖ - ‖v r‖)]
  have hT : ∑' r, (‖u r‖ + ‖v r‖) ^ 2 ≤ 4 := by
    have h4 : HasSum (fun r => 2 * recordProb u r + 2 * recordProb v r) (2 * 1 + 2 * 1) :=
      (hu.mul_left 2).add (hv.mul_left 2)
    calc ∑' r, (‖u r‖ + ‖v r‖) ^ 2 ≤ ∑' r, (2 * recordProb u r + 2 * recordProb v r) :=
          hS.tsum_le_tsum (fun r => by unfold recordProb; nlinarith [sq_nonneg (‖u r‖ - ‖v r‖)]) h4.summable
      _ = 4 := by rw [h4.tsum_eq]; norm_num
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) (f := fun r => ‖u r‖ + ‖v r‖)
    (g := fun r => ‖(u - v) r‖) Real.HolderConjugate.two_two (fun _ => by positivity) (fun _ => norm_nonneg _)
    (by simpa [Real.rpow_two] using hS) (by simpa [Real.rpow_two] using (show Summable fun r => ‖(u - v) r‖ ^ 2 from hd))
  have hsm := Real.summable_mul_of_Lp_Lq_of_nonneg (p := 2) (q := 2) (f := fun r => ‖u r‖ + ‖v r‖)
    (g := fun r => ‖(u - v) r‖) Real.HolderConjugate.two_two (fun _ => by positivity) (fun _ => norm_nonneg _)
    (by simpa [Real.rpow_two] using hS) (by simpa [Real.rpow_two] using (show Summable fun r => ‖(u - v) r‖ ^ 2 from hd))
  have hpt : ∀ r, |recordProb u r - recordProb v r| ≤ (‖u r‖ + ‖v r‖) * ‖(u - v) r‖ := fun r => by
    have h1 : |‖u r‖ - ‖v r‖| ≤ ‖(u - v) r‖ := by
      simpa using abs_norm_sub_norm_le (u r) (v r)
    calc |recordProb u r - recordProb v r| = (‖u r‖ + ‖v r‖) * |‖u r‖ - ‖v r‖| := by
          unfold recordProb
          rw [show ‖u r‖ ^ 2 - ‖v r‖ ^ 2 = (‖u r‖ + ‖v r‖) * (‖u r‖ - ‖v r‖) by ring, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ ‖u r‖ + ‖v r‖)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum : Summable (fun r => |recordProb u r - recordProb v r|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsm
  unfold lawDist
  calc _ ≤ ∑' r, (‖u r‖ + ‖v r‖) * ‖(u - v) r‖ := hsum.tsum_le_tsum hpt hsm
    _ ≤ _ := hcs
    _ ≤ 2 * mnorm qs (u - v) := by
        unfold mnorm
        rw [Real.sqrt_eq_rpow]
        simp only [Real.rpow_two]
        have : (∑' r, (‖u r‖ + ‖v r‖) ^ 2) ^ ((1:ℝ) / 2) ≤ 4 ^ ((1:ℝ)/2) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hT (by norm_num)
        have h4 : (4:ℝ) ^ ((1:ℝ)/2) = 2 := by
          rw [← Real.sqrt_eq_rpow]; rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [h4] at this
        simpa [Real.sqrt_eq_rpow, mul_comm] using mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (∑' r, ‖(u - v) r‖ ^ 2))

/-! ### N9: C5 -/

theorem sf_composeTV : ComposeTV qs := by
  intro ideal actual ε ψ₀ hnorm hlen hI hA hε
  have h0 : HasSum (recordProb (MState.init (qs := qs) ψ₀)) 1 := by
    simpa [hnorm] using MGate.hasSum_recordProb_init (qs := qs) ψ₀
  have hT := sf_telescope qs ideal actual ε (MState.init ψ₀) hlen h0.summable hI hA hε
  have hA' := sf_hasSum_runSteps qs actual hA h0
  have hI' := sf_hasSum_runSteps qs ideal hI h0
  have hL := sf_lawDist qs _ _ hA' hI'
  linarith


end Shor.VE2.Compose

namespace Shor.VE2.Reference
open Shor Shor.VE2 Shor.VE2.Compose

/-- Reference-name alias (`packages/VE-P12/_judge/Reference.lean`). -/
theorem ve_p12_evalsub (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] : EvalSub qs :=
  Shor.VE2.Compose.sf_evalSub qs

/-- Reference-name alias (`packages/VE-P12/_judge/Reference.lean`). -/
theorem ve_p12_contract (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] : Contract qs :=
  Shor.VE2.Compose.sf_contract qs

/-- Reference-name alias (`packages/VE-P12/_judge/Reference.lean`). -/
theorem ve_p12_telescope (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] : Telescope qs :=
  Shor.VE2.Compose.sf_telescope qs

/-- Reference-name alias (`packages/VE-P12/_judge/Reference.lean`). -/
theorem ve_p12_lawdist (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] : LawDist qs :=
  Shor.VE2.Compose.sf_lawDist qs

/-- Reference-name alias (`packages/VE-P12/_judge/Reference.lean`). -/
theorem ve_p12_compose (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] : ComposeTV qs :=
  Shor.VE2.Compose.sf_composeTV qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p12_evalsub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p12_evalsub

/-- info: 'Shor.VE2.Reference.ve_p12_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p12_contract

/-- info: 'Shor.VE2.Reference.ve_p12_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p12_telescope

/-- info: 'Shor.VE2.Reference.ve_p12_lawdist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p12_lawdist

/-- info: 'Shor.VE2.Reference.ve_p12_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p12_compose
