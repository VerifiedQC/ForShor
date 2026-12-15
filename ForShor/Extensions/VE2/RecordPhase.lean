import ForShor.Extensions.VE2.Proofs.Compose

/-! Classical-record phase transport for the extension-local `MGateX` language.
Each output of a reset has exactly one predecessor record. No relative phase is
removed between coherent components of the same branch. -/

namespace Shor.VE2.Native.Words
open Compose

variable {qs : QSemantics} {u v w : MState qs}

def SamePhase (u v : MState qs) : Prop :=
  ∃ z : Record → ℂ, (∀ r, ‖z r‖ = 1) ∧ ∀ r, u r = z r • v r

theorem SamePhase.refl (ψ : MState qs) : SamePhase ψ ψ :=
  ⟨fun _ => 1, fun _ => norm_one, fun _ => (one_smul ℂ _).symm⟩

theorem SamePhase.trans (h : SamePhase u v) (g : SamePhase v w) : SamePhase u w := by
  obtain ⟨z, hz, hu⟩ := h
  obtain ⟨a, ha, hv⟩ := g
  exact ⟨fun r => z r * a r, fun r => by rw [norm_mul, hz, ha, one_mul],
    fun r => by rw [hu, hv, smul_smul]⟩

theorem SamePhase.records (h : SamePhase u v) : recordProb u = recordProb v := by
  obtain ⟨z, hz, hu⟩ := h
  funext r
  rw [recordProb, recordProb, hu, norm_smul, hz, one_mul]

variable [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

theorem SamePhase.eval (h : SamePhase u v) (g : MGateX) : SamePhase (g.eval u) (g.eval v) := by
  induction g generalizing u v with
  | seq a b ha hb => exact hb (ha h)
  | measureReset q =>
    obtain ⟨z, hz, hu⟩ := h
    refine ⟨fun r => z r.dropLast, fun r => hz _, fun r => ?_⟩
    simp only [MGateX.eval]
    split
    · exact (smul_zero _).symm
    · rw [hu, measureResetBranch_smul]
  | unitary g =>
    obtain ⟨z, hz, hu⟩ := h
    exact ⟨z, hz, fun r => by rw [eval_unitary, eval_unitary, hu]; exact qs.eval_smul _ _ _⟩
  | ffLow f =>
    obtain ⟨z, hz, hu⟩ := h
    exact ⟨z, hz, fun r => by rw [eval_ffLow, eval_ffLow, hu, LowerGateClass.evalL_smul]⟩
  | ffPhase q j =>
    obtain ⟨z, hz, hu⟩ := h
    exact ⟨z, hz, fun r => by simp only [MGateX.eval, hu, LowerGateClass.evalL_smul]⟩

/-- All future record probabilities are invariant, including adaptive later choices. -/
theorem SamePhase.future_records (h : SamePhase u v) (suffix : List MGateX) :
    recordProb (runSteps qs suffix u) = recordProb (runSteps qs suffix v) := by
  induction suffix generalizing u v with
  | nil => exact h.records
  | cons g l ih => exact ih (h.eval g)

/-- A local comparison, uniformly over normalized branching inputs. -/
structure StepEstimate (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs] (a i : MGateX) (e : ℝ) : Prop where
  actual : a.Isom qs
  ideal : i.Isom qs
  close : ∀ ψ : MState qs, HasSum (recordProb ψ) 1 →
    ∃ ref : MState qs, SamePhase ref (i.eval ψ) ∧ mnorm qs (a.eval ψ - ref) ≤ e

namespace StepEstimate

/-- Lift pointwise aligned estimates using the physical branches' squared norms,
without normalizing or counting the number of nonempty records. -/
theorem feedback {A I : Record → LowGate} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : (MGateX.ffLow A).Isom qs) (hi : (MGateX.ffLow I).Isom qs)
    (h : ∀ r, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ φ : qs.State,
      ‖LowerGateClass.evalL (A r) φ - z • LowerGateClass.evalL (I r) φ‖ ≤ δ * ‖φ‖) :
    StepEstimate qs (.ffLow A) (.ffLow I) δ := by
  choose z hz he using h
  refine ⟨ha, hi, ?_⟩
  intro ψ hψ
  let ref : MState qs := fun r => z r • LowerGateClass.evalL (I r) (ψ r)
  refine ⟨ref, ⟨z, hz, fun _ => rfl⟩, ?_⟩
  let Δ := (MGateX.ffLow A).eval ψ - ref
  have hle (r : Record) : ‖Δ r‖ ^ 2 ≤ δ ^ 2 * recordProb ψ r := by
    rw [recordProb, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he r (ψ r)) 2
  have hs := hψ.mul_left (δ ^ 2)
  have hd : Mass qs Δ := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hs.summable
  refine (Real.sqrt_le_sqrt (hd.tsum_le_tsum hle hs.summable)).trans ?_
  rw [hs.tsum_eq, mul_one, Real.sqrt_sq hδ]

theorem same (g : MGateX) (hg : g.Isom qs) : StepEstimate qs g g 0 := by
  refine ⟨hg, hg, fun ψ _ => ⟨g.eval ψ, SamePhase.refl _, ?_⟩⟩
  rw [sub_self, sf_mnorm_zero]

variable {a i b j : MGateX} {e d : ℝ}

theorem seq (h : StepEstimate qs a i e) (k : StepEstimate qs b j d) :
    StepEstimate qs (.seq a b) (.seq i j) (e + d) := by
  refine ⟨⟨h.actual, k.actual⟩, ⟨h.ideal, k.ideal⟩, ?_⟩
  intro ψ hψ
  obtain ⟨x, hx, h₁⟩ := h.close ψ hψ
  have mx : HasSum (recordProb x) 1 := hx.records.symm ▸ hasSum_recordProb_eval i h.ideal hψ
  obtain ⟨y, hy, h₂⟩ := k.close x mx
  have my : HasSum (recordProb y) 1 := hy.records.symm ▸ hasSum_recordProb_eval j k.ideal mx
  refine ⟨y, hy.trans (hx.eval j), ?_⟩
  have hc := sf_contract qs b k.actual (a.eval ψ) x
    (sf_mass_sub qs (hasSum_recordProb_eval a h.actual hψ).summable mx.summable)
  have ht := (sf_mass_add qs hc.1 (sf_mass_sub qs
    (hasSum_recordProb_eval b k.actual mx).summable my.summable)).2
  rw [sub_add_sub_cancel, hc.2] at ht
  exact ht.trans (add_le_add h₁ h₂)

/-- A common isometric suffix may contain measurements, resets and arbitrary feedback. -/
theorem tv (h : StepEstimate qs a i e) (suffix : List MGateX)
    (hs : ∀ g ∈ suffix, g.Isom qs) {ψ : MState qs} (hψ : HasSum (recordProb ψ) 1) :
    lawDist qs (runSteps qs suffix (a.eval ψ)) (runSteps qs suffix (i.eval ψ)) / 2 ≤ e := by
  obtain ⟨x, hx, he⟩ := h.close ψ hψ
  have mx : HasSum (recordProb x) 1 := hx.records.symm ▸ hasSum_recordProb_eval i h.ideal hψ
  have ma := hasSum_recordProb_eval a h.actual hψ
  have hd := sf_lawDist qs _ _ (sf_hasSum_runSteps qs suffix hs ma) (sf_hasSum_runSteps qs suffix hs mx)
  rw [(sf_contract_list qs suffix hs _ _ (sf_mass_sub qs ma.summable mx.summable)).2] at hd
  unfold lawDist at hd ⊢
  rw [hx.future_records suffix] at hd
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (hd.trans (by rw [mul_comm e]; exact mul_le_mul_of_nonneg_left he (by norm_num)))

end StepEstimate
end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.SamePhase.future_records
#print axioms Shor.VE2.Native.Words.StepEstimate.seq
#print axioms Shor.VE2.Native.Words.StepEstimate.tv
