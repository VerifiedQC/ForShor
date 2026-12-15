import ForShor.ShorVerification.Submission.ShaveJ5AqftKickCert

/-!
# J5 + driver + kick forms: D0 and D3, by hand (lane B, build 19)

* D0 `planAll_attPiece`: the per-piece transports compose along the plan (seq: the triangle inequality, the upstream
  gate an isometry; adj: the inverse of both). Pure algebra: no cleanliness is used.
* D3 `j5AqftK_core_error_of`: `J5AqftKickCoreErrorStmt` from the nodes D1, D2, Dc. The plan's bound is the kicked
  core's ledger plus `coreQFTBudget` (`corePlan_budget`); the attached upstream core is within `stepErr` of the
  attached ideal (`Att` is an isometry on catalyst-clean states, `sf16r2_Att_norm`).
-/

namespace Hybrid
namespace J5Aqft
namespace KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

theorem attBound_seq {k : KRun} {La Lb : LowGate} {Ga Gb : Gate} {βa βb : ℝ} {ψ : Model.State}
    (ha : AttBound k La Ga βa ψ) (hb : AttBound k Lb Gb βb (Model.evalG Ga ψ)) :
    AttBound k (.seq La Lb) (.seq Ga Gb) (βa + βb) ψ := by
  unfold AttBound at *
  rw [LinearIsometryEquiv.norm_map] at hb
  change ‖Model.evalLG Lb (Model.evalLG La (att k ψ)) - att k (Model.evalG Gb (Model.evalG Ga ψ))‖ ≤ _
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.evalLG Lb (att k (Model.evalG Ga ψ))) _).trans
    (add_le_add ?_ hb)
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact ha

theorem attBound_adj {k : KRun} {L : LowGate} {G : Gate} {β : ℝ} {ψ : Model.State}
    (h : AttBound k L G β ((Model.evalG G).symm ψ)) : AttBound k (.adj L) (.adj G) β ψ := by
  unfold AttBound at *
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h
  change ‖(Model.evalLG L).symm (att k ψ) - att k ((Model.evalG G).symm ψ)‖ ≤ _
  rw [← (Model.evalLG L).norm_map ((Model.evalLG L).symm (att k ψ) - att k ((Model.evalG G).symm ψ)), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact h

theorem epsOf_add (p : KParams) (u v : ℚ) : epsOf p (u + v) = epsOf p u + epsOf p v := by
  unfold epsOf
  push_cast
  ring

theorem pieceBound_seq (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (a b : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.seq a b).erase ctx)) :
    pieceBound P k cls A ctx (.seq a b) h = pieceBound P k cls A ctx a h.1 + pieceBound P k cls A ctx b h.2 := by
  unfold pieceBound
  have e : ledgerUnits (j5LowerRK P (k.withMode .ledger) cls A ctx (.seq a b) h) =
      ledgerUnits (j5LowerRK P (k.withMode .ledger) cls A ctx a h.1) +
        ledgerUnits (j5LowerRK P (k.withMode .ledger) cls A ctx b h.2) := rfl
  rw [e, epsOf_add, ArithmeticPlan.budget, Rat.cast_add]
  ring

theorem pieceBound_adj (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) (a : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK ((ArithmeticPlan.adj a).erase ctx)) :
    pieceBound P k cls A ctx (.adj a) h = pieceBound P k cls A ctx a h := rfl

/-- **D0.** The per-piece transports compose to the plan's. -/
theorem planAll_attPiece (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (A : ArithmeticPolicy)
    (ctx : ArithmeticContext) :
    ∀ (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (p.erase ctx)) (ψ : Model.State),
      PlanAll ctx A.compiler (AttPiece P k cls A ctx) p h ψ → AttPiece P k cls A ctx p h ψ
  | .atom _ _, _, _, H => H
  | .qft _, _, _, H => H
  | .seq a b, h, ψ, H => by
      have ha := planAll_attPiece P k cls A ctx a h.1 ψ H.1
      have hb := planAll_attPiece P k cls A ctx b h.2 _ H.2
      unfold AttPiece
      rw [pieceBound_seq]
      exact attBound_seq ha hb
  | .adj a, h, ψ, H => by
      have ha := planAll_attPiece P k cls A ctx a h _ H
      unfold AttPiece
      rw [pieceBound_adj]
      exact attBound_adj ha

theorem planAll_mono {ctx : ArithmeticContext} {L : PhaseProductLowerer}
    {Q Q' : (p : ArithmeticPlan) → L.GateWorkspaceOK (p.erase ctx) → Model.State → Prop}
    (hQ : ∀ p h ψ, Q p h ψ → Q' p h ψ) :
    ∀ (p : ArithmeticPlan) (h : L.GateWorkspaceOK (p.erase ctx)) (ψ : Model.State),
      PlanAll ctx L Q p h ψ → PlanAll ctx L Q' p h ψ
  | .atom _ _, h, ψ, H => hQ _ h ψ H
  | .qft _, h, ψ, H => hQ _ h ψ H
  | .seq a b, h, ψ, H => ⟨planAll_mono hQ a h.1 ψ H.1, planAll_mono hQ b h.2 _ H.2⟩
  | .adj a, h, _, H => planAll_mono hQ a h _ H

theorem planAll_and {ctx : ArithmeticContext} {L : PhaseProductLowerer}
    {Q Q' : (p : ArithmeticPlan) → L.GateWorkspaceOK (p.erase ctx) → Model.State → Prop} :
    ∀ (p : ArithmeticPlan) (h : L.GateWorkspaceOK (p.erase ctx)) (ψ : Model.State),
      PlanAll ctx L Q p h ψ → PlanAll ctx L Q' p h ψ → PlanAll ctx L (fun p h ψ => Q p h ψ ∧ Q' p h ψ) p h ψ
  | .atom _ _, _, _, H, H' => ⟨H, H'⟩
  | .qft _, _, _, H, H' => ⟨H, H'⟩
  | .seq a b, h, ψ, H, H' => ⟨planAll_and a h.1 ψ H.1 H'.1, planAll_and b h.2 _ H.2 H'.2⟩
  | .adj a, h, _, H, H' => planAll_and a h _ H H'

theorem sf_Cl_mono {S S' : Set ℕ} (hS : S' ⊆ S) {ψ : Model.qs.State} (h : AFP12.sf_Cl Model.qs S ψ) :
    AFP12.sf_Cl Model.qs S' ψ := by
  unfold AFP12.sf_Cl at h ⊢
  induction h with
  | zero => exact CleanClosure.zero
  | ket b hb => exact CleanClosure.ket b (fun q hq => hb q (hS hq))
  | add _ _ ha hb => exact CleanClosure.add ha hb
  | smul z _ ha => exact CleanClosure.smul z ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- **D3.** The core claim from the nodes D1, D2, Dc. -/
theorem j5AqftK_core_error_of (h1 : J5AqftKickPiecesStmt) (h2 : J5AqftKickDriverSitesStmt)
    (hc : J5AqftKickSpectatorStmt) (P : ShorLoweringPolicy) : J5AqftKickCoreErrorStmt P := by
  intro hP σ p RL η cfg ch hL iso fits hw ψ hψ hcl
  let k := j5Run σ p RL
  let ctx := configContext cfg
  let A : ArithmeticPolicy := ⟨ofPolicyShaved P, ch⟩
  have hall : PlanAll ctx A.compiler (AttPiece P k (j5Classifier RL) A ctx) (corePlan ctx) hw ψ := by
    refine planAll_mono ?_ _ _ _ (planAll_and _ _ _ (h1 P hP σ p RL cfg ch hL iso fits hw ψ hψ hcl)
      (h2 P hP σ p RL cfg ch hL iso fits hw ψ hψ hcl))
    intro q h φ H
    by_cases hk : Kicked A q
    · exact H.1 hk
    · exact H.2 hk
  have hD := planAll_attPiece P k (j5Classifier RL) A ctx (corePlan ctx) hw ψ hall
  have hpb : pieceBound P k (j5Classifier RL) A ctx (corePlan ctx) hw =
      kickEps P σ p RL ch ctx hw + (coreQFTBudget A ctx : ℝ) := by
    unfold pieceBound
    rw [corePlan_budget]
    rfl
  unfold AttPiece AttBound at hD
  rw [hpb] at hD
  have hG : Model.evalG ((corePlan ctx).erase ctx) ψ = Model.evalG cfg.approxGate ψ := by
    rw [corePlan_erase]; rfl
  rw [hG] at hD
  -- the attached upstream core against the attached ideal
  have hcat : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay) ψ :=
    sf_Cl_mono (fun q hq => Or.inr hq) hcl
  obtain ⟨hca, hci⟩ := hc σ p RL cfg hL iso ψ hψ hcat
  have hfit : LayoutFits (sf_catForm σ) p k.lay := sf16r2_catForm_fits σ p hL.scopes _ _
  have hdiff : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Model.evalG cfg.idealGate ψ)]
    exact CleanClosure.add hca (CleanClosure.smul _ hci)
  have hnorm : ‖att k (Model.evalG cfg.approxGate ψ) - att k (Model.evalG cfg.idealGate ψ)‖ =
      ‖Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ‖ := by
    rw [← map_sub]
    exact sf16r2_Att_norm (qs := Model.qs) (sf_catForm σ) p k.lay hfit _ hdiff
  obtain ⟨K, _, hK, he⟩ := arithmetic_error_homogeneous
  have hη := cfg.env.precision.1
  have hstep : stepErr K η ≤ stepErr 1600 η := by
    unfold stepErr
    apply Real.sqrt_le_sqrt
    gcongr
  have harith : ‖Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ‖ ≤ stepErr 1600 η * ‖ψ‖ :=
    (he η cfg ψ (coreInput_valid cfg hψ)).trans (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))
  change ‖Model.evalLG (j5LowerRK P k (j5Classifier RL) A ctx (corePlan ctx) hw) (att k ψ) -
    att k (Model.evalG cfg.idealGate ψ)‖ ≤ _
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (att k (Model.evalG cfg.approxGate ψ)) _).trans
    (add_le_add hD ?_)
  rw [hnorm]
  exact harith

end KickCert
end J5Aqft
end Hybrid
