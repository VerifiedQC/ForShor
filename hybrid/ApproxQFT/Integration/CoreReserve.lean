import ApproxQFT.Integration.ArithmeticLowering

namespace ArithmeticAQFT

open Shor Gate

/-- The first data reserve is the active carry during Steps 2–5. -/
def coreReserve (ctx : ArithmeticContext) : List ℕ :=
  (ctx.data.grow 1).reserve.qubits ++ ctx.work.reserve.qubits ++ ctx.scratch.reserve.qubits

theorem cleanReserveCode_antitone {a b : List ℕ} (h : a ⊆ b) :
    cleanReserveCode Model.qs b ≤ cleanReserveCode Model.qs a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.subset_span ⟨k, fun q hq => hk q (h hq), rfl⟩

private theorem exactReserve_subset (L : PhaseProductLowerer) (r : ExtReg) :
    exactReserve L r ⊆ r.reserve.qubits := by
  intro q hq
  rcases List.mem_append.mp hq with hx | hz
  · exact List.mem_of_mem_take hx
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hz)

private theorem work_subset (ctx : ArithmeticContext) :
    ctx.work.reserve.qubits ⊆ coreReserve ctx := by
  intro q h; simp [coreReserve, h]

private theorem carry_subset (ctx : ArithmeticContext) :
    (ctx.data.grow 1).reserve.qubits ⊆ coreReserve ctx := by
  intro q h; simp [coreReserve, h]

private theorem scratch_subset (ctx : ArithmeticContext) :
    ctx.scratch.reserve.qubits ⊆ coreReserve ctx := by
  intro q h; simp [coreReserve, h]

theorem site_reserve_subset (ctx : ArithmeticContext) (s : Site) :
    (siteRegister ctx s).reserve.qubits ⊆ coreReserve ctx := by
  cases s <;> first
    | exact work_subset ctx
    | exact carry_subset ctx
    | change ctx.hstep4.mulWorkspace.zReserve.qubits ⊆ _
      rw [ctx.hstep4.mul_zReserve_eq]
      exact scratch_subset ctx

theorem coreReserve_le_provider (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site) :
    cleanReserveCode Model.qs (coreReserve ctx) ≤
      (A.choice (siteRole s)).code A.compiler (siteRegister ctx s) := by
  cases A.choice (siteRole s) with
  | exact => exact cleanReserveCode_antitone (List.Subset.trans (exactReserve_subset ..) (site_reserve_subset ..))
  | arithmeticCT t => exact cleanReserveCode_antitone (List.Subset.trans (tableReserve_subset ..) (site_reserve_subset ..))
  | classic | directCT => exact le_top

private def Keeps (B : List ℕ) (U : Model.State ≃ₗᵢ[ℂ] Model.State) : Prop :=
  ∀ ⦃ψ⦄, ψ ∈ cleanReserveCode Model.qs B → U ψ ∈ cleanReserveCode Model.qs B

private def Frames (B : List ℕ) (g : Gate) : Prop :=
  Keeps B (Model.evalG g) ∧ Keeps B (Model.evalG g).symm

private theorem keeps_of_ket {B : List ℕ} {U : Model.State ≃ₗᵢ[ℂ] Model.State}
    (h : ∀ b : Model.ModelBasis, (∀ q ∈ B, b q = false) →
      U (Model.ket b) ∈ cleanReserveCode Model.qs B) : Keeps B U := by
  change cleanReserveCode Model.qs B ≤ (cleanReserveCode Model.qs B).comap U.toLinearEquiv.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

private theorem perm_frames {B : List ℕ} (σ : Equiv.Perm Model.ModelBasis)
    (fixes : ∀ b q, q ∈ B → σ b q = b q) :
    Keeps B (Model.permLift σ) ∧ Keeps B (Model.permLift σ).symm := by
  constructor <;> apply keeps_of_ket <;> intro b hb
  · rw [Model.permLift_ket]
    exact Submodule.subset_span ⟨σ b, fun q hq => (fixes b q hq).trans (hb q hq), rfl⟩
  · have hinv : (Model.permLift σ).symm (Model.ket b) = Model.ket (σ.symm b) := by
      apply (Model.permLift σ).injective
      simp
    rw [hinv]
    apply Submodule.subset_span
    refine ⟨σ.symm b, ?_, rfl⟩
    intro q hq
    have h := fixes (σ.symm b) q hq
    rw [σ.apply_symm_apply] at h
    exact h.symm.trans (hb q hq)

private theorem diag_frames (B : List ℕ) (φ : Model.ModelBasis → ℂ) (hφ : ∀ b, ‖φ b‖ = 1) :
    Keeps B (Model.diagLift φ hφ) ∧ Keeps B (Model.diagLift φ hφ).symm := by
  constructor <;> apply keeps_of_ket <;> intro b hb
  · rw [Model.diagLift_ket]
    exact (cleanReserveCode Model.qs B).smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · change Model.liftMap _ (Model.ket b) ∈ _
    rw [Model.liftMap_ket]
    exact (cleanReserveCode Model.qs B).smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)

private theorem frames_seq {B : List ℕ} {a b : Gate} (ha : Frames B a) (hb : Frames B b) :
    Frames B (.seq a b) := ⟨fun _ h => hb.1 (ha.1 h), fun _ h => ha.2 (hb.2 h)⟩

private theorem frames_id (B : List ℕ) : Frames B .id := ⟨fun _ h => h, fun _ h => h⟩

private theorem frames_Hreg (r : Reg) (B : List ℕ) (hd : r.qubits.Disjoint B) :
    Frames B (H_reg r) := by
  have fold (l : List ℕ) (hl : l.Disjoint B) (acc : Gate) (ha : Frames B acc) :
      Frames B (l.foldl (fun a q => .seq (.H q) a) acc) := by
    induction l generalizing acc with
    | nil => exact ha
    | cons q l ih =>
      have hq : (qubitReg q).qubits.Disjoint B := by
        intro v hv
        have e : v = q := List.mem_singleton.mp hv
        exact e ▸ hl (List.mem_cons_self ..)
      apply ih (fun _ hm => hl (List.mem_cons_of_mem _ hm)) _ (frames_seq ?_ ha)
      exact ⟨fun _ h => blockMap_preserves_reserve _ _ hq Model.hadamardMatrix h,
        fun _ h => blockMap_preserves_reserve _ _ hq (star Model.hadamardMatrix) h⟩
  exact fold _ hd _ (frames_id B)

private theorem frames_phase (B : List ℕ) (p : Angle) (x z : Reg) (ws : PhaseProdWorkspace x z) :
    Frames B (PhaseProdUsing p x z ws) := diag_frames B _ (Model.phaseProdDiag_norm p (ws.xExt.grow 1) (ws.zExt.grow 1))

private theorem frames_cphase (B : List ℕ) (c : ℕ) (p : Angle) (x z : Reg) (ws : PhaseProdWorkspace x z) :
    Frames B (CPhaseProdUsing c p x z ws) := diag_frames B _ (Model.cPhaseProdDiag_norm c p (ws.xExt.grow 1) (ws.zExt.grow 1))

private theorem frames_QFT (B : List ℕ) (r : ExtReg) (hd : r.active.qubits.Disjoint B) :
    Frames B (.QFT r) :=
  ⟨fun _ h => blockMap_preserves_reserve _ _ hd (Model.qftMatrix r.width) h,
   fun _ h => inverseQFT_preserves_reserve _ _ hd h⟩

private theorem active_disjoint_reserve {a b : ExtReg} (h : a.OwnedDisjoint b) :
    a.active.qubits.Disjoint b.reserve.qubits :=
  fun _ h₁ h₂ => h (List.mem_append_left _ h₁) (List.mem_append_right _ h₂)

private theorem carry_disjoint (ctx : ArithmeticContext) :
    (ctx.data.grow 1).active.qubits.Disjoint (coreReserve ctx) :=
  List.disjoint_append_right.mpr ⟨List.disjoint_append_right.mpr
    ⟨(ctx.data.grow 1).active_reserve_disjoint, active_disjoint_reserve ctx.hstep4.data_work_disjoint⟩,
    active_disjoint_reserve ctx.hstep4.data_scratch_disjoint⟩

private theorem work_disjoint (ctx : ArithmeticContext) :
    ctx.work.active.qubits.Disjoint (coreReserve ctx) :=
  List.disjoint_append_right.mpr ⟨List.disjoint_append_right.mpr
    ⟨active_disjoint_reserve ctx.hstep4.data_work_disjoint.symm, ctx.work.active_reserve_disjoint⟩,
    active_disjoint_reserve ctx.hstep4.work_scratch_disjoint⟩

private theorem scratch_disjoint (ctx : ArithmeticContext) :
    ctx.scratch.active.qubits.Disjoint (coreReserve ctx) :=
  List.disjoint_append_right.mpr ⟨List.disjoint_append_right.mpr
    ⟨active_disjoint_reserve ctx.hstep4.data_scratch_disjoint.symm,
      active_disjoint_reserve ctx.hstep4.work_scratch_disjoint.symm⟩, ctx.scratch.active_reserve_disjoint⟩

private theorem flag_outside (ctx : ArithmeticContext) : ctx.flag ∉ coreReserve ctx := by
  simp only [coreReserve, List.mem_append]
  rintro ((hd | hw) | hs)
  · exact ctx.hstep4.flag_not_data (List.mem_append_right _ hd)
  · exact ctx.hstep4.flag_not_work (List.mem_append_right _ hw)
  · exact ctx.hstep4.flag_not_scratch (List.mem_append_right _ hs)

private theorem site_disjoint (ctx : ArithmeticContext) (s : Site) :
    (siteRegister ctx s).active.qubits.Disjoint (coreReserve ctx) := by
  cases s <;> first | exact work_disjoint ctx | exact carry_disjoint ctx | exact scratch_disjoint ctx

private theorem frames_cnot {B : List ℕ} (c t : ℕ) (ht : t ∉ B) : Frames B (.CNOT c t) := by
  apply perm_frames (Model.cnotPerm c t)
  intro b q hq
  have hne : q ≠ t := fun he => ht (he ▸ hq)
  rw [Model.cnotPerm_apply, Model.cnotBasis_eq]
  split <;> first | rfl | split <;> simp [Function.update_of_ne hne]

private theorem frames_step3 (ctx : ArithmeticContext) :
    Frames (coreReserve ctx) (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) := by
  apply frames_seq
  · apply perm_frames (Model.cmpGeConstPerm ..)
    intro b q hq
    have hne : q ≠ ctx.flag := fun he => flag_outside ctx (he ▸ hq)
    rw [Model.cmpGeConstPerm_apply, Model.cmpGeConstBasis_eq]
    split <;> simp [Function.update_of_ne hne]
  · apply perm_frames (Model.csubConstPerm ..)
    intro b q hq
    have hf : ctx.flag ∉ (ctx.data.grow 1).active.qubits :=
      fun hm => ctx.hstep4.flag_not_data (List.mem_append_left _ hm)
    rw [Model.csubConstPerm_apply, Model.csubConstBasis_of_not_mem hf]
    exact Model.mWriteNat_agree_off _ _ _ _ (fun hm => carry_disjoint ctx hm hq)

private theorem frames_difference (ctx : ArithmeticContext) :
    Frames (coreReserve ctx)
      (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) := by
  apply frames_seq (frames_id _)
  apply frames_seq
  · apply perm_frames (Model.negatePerm ctx.scratch)
    intro b q hq
    exact Model.mWriteNat_agree_off _ _ _ _ (fun hm => scratch_disjoint ctx hm hq)
  · apply frames_seq _ (frames_id _)
    apply perm_frames (Model.addScaledPerm ..)
    intro b q hq
    rw [Model.addScaledPerm_apply]
    by_cases hd : ctx.scratch.ActiveDisjoint ((ctx.data.grow 1).grow 1)
    · rw [Model.addScaledBasis_of_disjoint hd]
      exact Model.mWriteNat_agree_off _ _ _ _ (fun hm => scratch_disjoint ctx hm hq)
    · rw [Model.addScaledBasis_of_not_disjoint hd]

private def PlanReady (A : ArithmeticPolicy) (ctx : ArithmeticContext) (p : ArithmeticPlan) :=
  Frames (coreReserve ctx) (p.erase ctx) ∧
    ∀ ⦃ψ⦄, ψ ∈ cleanReserveCode Model.qs (coreReserve ctx) → p.ProviderReady A ctx ψ

private theorem ready_atom {A ctx g h} (hf : Frames (coreReserve ctx) g) :
    PlanReady A ctx (.atom g h) := ⟨hf, fun _ _ => trivial⟩

private theorem ready_qft (A : ArithmeticPolicy) (ctx : ArithmeticContext) (s : Site) :
    PlanReady A ctx (.qft s) :=
  ⟨frames_QFT _ _ (site_disjoint ctx s), fun _ h => coreReserve_le_provider A ctx s h⟩

private theorem ready_seq {A ctx a b} (ha : PlanReady A ctx a) (hb : PlanReady A ctx b) :
    PlanReady A ctx (.seq a b) :=
  ⟨frames_seq ha.1 hb.1, fun _ h => ⟨ha.2 h, hb.2 (ha.1.1 h)⟩⟩

private theorem ready_adj {A ctx a} (ha : PlanReady A ctx a) : PlanReady A ctx (.adj a) :=
  ⟨⟨ha.1.2, ha.1.1⟩, fun _ h => ha.2 (ha.1.2 h)⟩

set_option maxRecDepth 8192 in
private theorem corePlan_ready (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    PlanReady A ctx (corePlan ctx) := by
  have sandwich (s t : Site) {g : Gate} {h} (hg : Frames (coreReserve ctx) g) :
      PlanReady A ctx (.seq (.qft s) (.seq (.atom g h) (.adj (.qft t)))) :=
    ready_seq (ready_qft A ctx s) (ready_seq (ready_atom hg) (ready_adj (ready_qft A ctx t)))
  have hf := frames_Hreg _ _ (work_disjoint ctx)
  refine ready_seq ?_ (ready_seq ?_ (ready_seq (ready_atom (frames_step3 ctx)) (ready_seq ?_ ?_)))
  · exact ready_seq (ready_atom hf)
      (ready_seq (ready_atom (frames_cphase _ _ _ _ _ _)) (ready_adj (ready_qft ..)))
  · exact sandwich _ _ (frames_phase _ _ _ _ _)
  · refine ready_seq (sandwich _ _ (frames_phase _ _ _ _ _))
      (ready_seq (ready_atom (frames_difference ctx)) ?_)
    exact ready_seq (ready_atom (frames_cnot _ _ (flag_outside ctx)))
      (ready_seq (ready_adj (ready_atom (frames_difference ctx)))
        (ready_adj (sandwich _ _ (frames_phase _ _ _ _ _))))
  · exact ready_adj (ready_seq (ready_atom hf)
      (ready_seq (ready_atom (frames_cphase _ _ _ _ _ _)) (ready_adj (ready_qft ..))))

/-- Each recursive call is ready on its actual ideal-prefix input, including inverse replay. -/
theorem corePlan_providerReady (A : ArithmeticPolicy) (ctx : ArithmeticContext) {ψ : Model.State}
    (h : ψ ∈ cleanReserveCode Model.qs (coreReserve ctx)) :
    (corePlan ctx).ProviderReady A ctx ψ := (corePlan_ready A ctx).2 h

set_option maxRecDepth 8192 in
/-- The baseline arithmetic core preserves the selected common reserve in both directions. -/
theorem coreGate_reserve_frame (ctx : ArithmeticContext) (A : ArithmeticPolicy) {ψ : Model.State}
    (h : ψ ∈ cleanReserveCode Model.qs (coreReserve ctx)) :
    Model.evalG ctx.coreGate ψ ∈ cleanReserveCode Model.qs (coreReserve ctx) ∧
    (Model.evalG ctx.coreGate).symm ψ ∈ cleanReserveCode Model.qs (coreReserve ctx) :=
  ⟨(corePlan_ready A ctx).1.1 h, (corePlan_ready A ctx).1.2 h⟩

end ArithmeticAQFT
