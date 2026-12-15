import ForShor.ShorVerification.Submission.ShaveJ5Aqft
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5

/-!
# P-AF21: the J5 core with the approximate-QFT driver (promoted; sf_runs/P-AF21/run1, 6/7 + the disproof)

Run declarations kept as they are (`Hybrid.J5Aqft.sf_*`, P-AF21 run 1 `lean/Final.lean`, kernel-checked, axioms
`[propext, Classical.choice, Quot.sound]`, judged faithful). The reference names (`_judge/Reference.lean`) at the end:
`j5_erase`, `j5Aqft_baseline`, `j5Aqft_core_error`, `j5Aqft_measured`, `j5Aqft_coherent`, `j5Aqft_nonvacuous`.

`thm:peak` (`J5AqftPeakStmt`) is **false as stated**: `j5Aqft_peak_false` (the Step-3 scratch unit stays live after
`j5AqftCore` with a non-exact scratch role); it holds with an exact scratch (`j5Aqft_peak_scratchExact`).

**The repaired core** `j5AqftCoreR` (lane B, by hand below): it evaluates as `j5AqftCore` (`j5AqftCoreR_evalLG`), is it
with an exact scratch (`j5AqftCoreR_exact`), so the baseline, the core error, the measured and the coherent bounds hold
for it (`j5AqftR_*`), and its peak with an exact scratch (`j5AqftR_peak_scratchExact`). Its peak in general is
`J5AqftPeakRStmt` (package P-AF21p).
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount

/-- Plan-level seq nodes never have a bare `zeroExtend` as erased first child. -/
inductive sf_NoZE (ctx : ArithmeticContext) : ArithmeticPlan → Prop
  | atom (g : Gate) (h : qftTrace g = []) : sf_NoZE ctx (.atom g h)
  | qft (s : Site) : sf_NoZE ctx (.qft s)
  | seq (a b : ArithmeticPlan) : (∀ r n, a.erase ctx ≠ Gate.zeroExtend r n) →
      sf_NoZE ctx a → sf_NoZE ctx b → sf_NoZE ctx (.seq a b)
  | adj (a : ArithmeticPlan) : sf_NoZE ctx a → sf_NoZE ctx (.adj a)

theorem sf_j5Erase_eq (ctx : ArithmeticContext) {p : ArithmeticPlan} (h : sf_NoZE ctx p) :
    j5Erase ctx p = AF.fullBoardAF 1 (p.erase ctx) := by
  induction h with
  | atom g h => rfl
  | qft s => rfl
  | seq a b hne _ _ iha ihb =>
      simp only [j5Erase, ArithmeticPlan.erase, AF.fullBoardAF] at iha ihb ⊢
      rw [Shor.AF7bP.unextendBy_seq _ _ hne, iha, ihb]
  | adj a _ iha =>
      simp only [j5Erase, ArithmeticPlan.erase, AF.fullBoardAF] at iha ⊢
      rw [Shor.AF7bP.unextendBy_adj, iha]

theorem sf_noZE_core (ctx : ArithmeticContext) : sf_NoZE ctx (corePlan ctx) := by
  repeat' first
    | apply sf_NoZE.seq
    | apply sf_NoZE.adj
    | apply sf_NoZE.qft
    | apply sf_NoZE.atom
  all_goals first
    | exact Shor.AFP12.sf_Hreg_ne_zE _
    | (intro r n h; cases h)

theorem sf_j5_erase : J5EraseStmt := fun ctx => by
  rw [sf_j5Erase_eq ctx (sf_noZE_core ctx)]
  rfl

theorem sf_j5Lower_exact (L : PhaseProductLowerer) (ctx : ArithmeticContext) :
    ∀ (p : ArithmeticPlan) (h : L.GateWorkspaceOK (j5Erase ctx p)),
      j5Lower (ArithmeticPolicy.baseline L) ctx p h = L.lowerGate (j5Erase ctx p) h
  | .atom _ _, _ => rfl
  | .qft _, _ => rfl
  | .seq a b, h => congrArg₂ LowGate.seq (sf_j5Lower_exact L ctx a h.1) (sf_j5Lower_exact L ctx b h.2)
  | .adj a, h => congrArg LowGate.adj (sf_j5Lower_exact L ctx a h)

theorem sf_j5_baseline (P : ShorLoweringPolicy) : J5AqftBaselineStmt P := fun ctx hw => by
  unfold j5AqftCore j5Core
  exact (sf_j5Lower_exact _ ctx (corePlan ctx) _).trans
    (PhaseProductLowerer.lowerGate_congr _ (sf_j5_erase ctx) _ _)

theorem sf_j5_nv :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      ∀ L r, (FourierChoice.directCT 1).Fits L r ∧ (FourierChoice.classic 1).Fits L r :=
  ⟨PolicySubmission.Policies.AfPp2048.admissible, fun L r =>
    ⟨⟨by simp [FourierChoice.ParameterOK, PositiveParameter], trivial⟩,
     ⟨by simp [FourierChoice.ParameterOK, PositiveParameter], trivial⟩⟩⟩

section sf_core
open Shor.AFP12 Shor.PhaseProductLowerer
def sf_J5Atoms (P : ShorLoweringPolicy) (S : Set ℕ) : ArithmeticPlan → Prop
  | .atom g _ => ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK g,
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S g (AF.fullBoardAF 1 g) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 g hg)
  | .qft _ => True
  | .seq a b => sf_J5Atoms P S a ∧ sf_J5Atoms P S b
  | .adj a => sf_J5Atoms P S a

theorem sf_J5Atoms_seq {P : ShorLoweringPolicy} {S : Set ℕ} {a b : ArithmeticPlan}
    (ha : sf_J5Atoms P S a) (hb : sf_J5Atoms P S b) : sf_J5Atoms P S (.seq a b) := ⟨ha, hb⟩

theorem sf_J5Atoms_adj {P : ShorLoweringPolicy} {S : Set ℕ} {a : ArithmeticPlan}
    (ha : sf_J5Atoms P S a) : sf_J5Atoms P S (.adj a) := ha

theorem sf_J5Atoms_qft {P : ShorLoweringPolicy} {S : Set ℕ} (s : Site) :
    sf_J5Atoms P S (.qft s) := trivial

theorem sf_J5Atoms_atom {P : ShorLoweringPolicy} {S : Set ℕ} {g : Gate} {h : qftTrace g = []}
    (ha : ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK g,
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S g (AF.fullBoardAF 1 g) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 g hg)) :
    sf_J5Atoms P S (.atom g h) := ha

/-- L2 -/
theorem sf_j5_tr_cphase1 (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (hcx : ctx.ctrl ∉ ctx.data.active.qubits) (hcz : ctx.ctrl ∉ ctx.work.active.qubits) (phi : Angle) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (Gate.CPhaseProdUsing ctx.ctrl phi ctx.data.active ctx.work.active ctx.hworkspace.step1Workspace),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) (sf_S ctx.data ctx.work ctx.scratch)
        (Gate.CPhaseProdUsing ctx.ctrl phi ctx.data.active ctx.work.active ctx.hworkspace.step1Workspace)
        (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctx.ctrl phi ctx.data.active ctx.work.active
          ctx.hworkspace.step1Workspace)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) := by
  intro hg
  refine sf_Tr_cmacro P _ ctx.ctrl phi _ hcx hcz ?_ ?_ hg
  · exact fun q hq => Or.inl (List.mem_of_mem_take hq)
  · exact fun q hq => Or.inr (Or.inl (List.mem_of_mem_take hq))

theorem sf_j5_tr_cphase5 (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (hcx : ctx.ctrl ∉ (ctx.data.grow 1).active.qubits) (hcz : ctx.ctrl ∉ ctx.work.active.qubits) (phi : Angle) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (Gate.CPhaseProdUsing ctx.ctrl phi (ctx.data.grow 1).active ctx.work.active ctx.hworkspace.step5Workspace),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) (sf_S ctx.data ctx.work ctx.scratch)
        (Gate.CPhaseProdUsing ctx.ctrl phi (ctx.data.grow 1).active ctx.work.active ctx.hworkspace.step5Workspace)
        (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctx.ctrl phi (ctx.data.grow 1).active ctx.work.active
          ctx.hworkspace.step5Workspace)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) := by
  intro hg
  refine sf_Tr_cmacro P _ ctx.ctrl phi _ hcx hcz ?_ ?_ hg
  · exact fun q hq => Or.inl (List.mem_of_mem_take hq)
  · exact fun q hq => Or.inr (Or.inl (List.mem_of_mem_take hq))

theorem sf_j5_tr_phase2 (P : ShorLoweringPolicy) (ctx : ArithmeticContext) (phi : Angle) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (Gate.PhaseProdUsing phi ctx.work.active (ctx.data.grow 1).active ctx.hworkspace.step2Workspace),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) (sf_S ctx.data ctx.work ctx.scratch)
        (Gate.PhaseProdUsing phi ctx.work.active (ctx.data.grow 1).active ctx.hworkspace.step2Workspace)
        (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active (ctx.data.grow 1).active
          ctx.hworkspace.step2Workspace)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) := by
  intro hg
  refine sf_Tr_macro P _ phi _ ?_ ?_ hg
  · exact fun q hq => Or.inr (Or.inl (List.mem_of_mem_take hq))
  · exact fun q hq => Or.inl (List.mem_of_mem_take hq)

theorem sf_j5_tr_phase4 (P : ShorLoweringPolicy) (ctx : ArithmeticContext) (phi : Angle) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) (sf_S ctx.data ctx.work ctx.scratch)
        (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active ctx.hstep4.mulWorkspace)
        (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi ctx.work.active ctx.scratch.active
          ctx.hstep4.mulWorkspace)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) := by
  intro hg
  refine sf_Tr_macro P _ phi _ ?_ ?_ hg
  · intro q hq
    rw [sf_mulWorkspace_xExt_newBits ctx.hstep4] at hq
    exact Or.inr (Or.inl (List.mem_of_mem_take hq))
  · intro q hq
    rw [sf_mulWorkspace_zExt_newBits ctx.hstep4] at hq
    exact Or.inr (Or.inr (List.mem_of_mem_take hq))

theorem sf_j5_tr_hreg (P : ShorLoweringPolicy) (S : Set ℕ) (W : Reg) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (H_reg W),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S (H_reg W) (AF.fullBoardAF 1 (H_reg W)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) :=
  fun hg => sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) W) hg

theorem sf_j5_tr_step3 (P : ShorLoweringPolicy) (S : Set ℕ) (ctx : ArithmeticContext) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S
        (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag)
        (AF.fullBoardAF 1 (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) :=
  fun hg => sf_Tr_fba_fix (AF7bP.step3_fix _ _ _ _ _ _) hg

theorem sf_j5_tr_diff (P : ShorLoweringPolicy) (S : Set ℕ) (ctx : ArithmeticContext) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S
        (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow)
        (AF.fullBoardAF 1 (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch
          ctx.hstep4.data_can_grow)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) :=
  fun hg => sf_Tr_fba_fix (AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _) hg

theorem sf_j5_tr_cnot (P : ShorLoweringPolicy) (S : Set ℕ) (s f : ℕ) :
    ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (Gate.CNOT s f),
      sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) S (Gate.CNOT s f)
        (AF.fullBoardAF 1 (Gate.CNOT s f)) hg
        (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 _ hg) :=
  fun hg => sf_Tr_fba_fix rfl hg


-- L3
set_option maxRecDepth 8192 in
theorem sf_J5Atoms_corePlan (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (iso : FullControlIsolated ctx) :
    sf_J5Atoms P (sf_S ctx.data ctx.work ctx.scratch) (corePlan ctx) := by
  have hcd : ctx.ctrl ∉ ctx.data.active.qubits := fun h => iso.1 (List.mem_append_left _ h)
  have hcg : ctx.ctrl ∉ (ctx.data.grow 1).active.qubits := by
    intro h
    apply iso.1
    rw [← Gate.ExtReg.ownedQubits_grow ctx.data 1]
    exact List.mem_append_left _ h
  have hcw : ctx.ctrl ∉ ctx.work.active.qubits := fun h => iso.2.1 (List.mem_append_left _ h)
  have sandwich (s t : Site) {g : Gate} {h}
      (hg : ∀ hg : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK g,
        sf_Tr Model.qs (PhaseProductLowerer.ofPolicyShaved P) (sf_S ctx.data ctx.work ctx.scratch) g
          (AF.fullBoardAF 1 g) hg
          (AF.fullBoardAF_wsOK (PhaseProductLowerer.ofPolicyShaved P) rfl 1 g hg)) :
      sf_J5Atoms P (sf_S ctx.data ctx.work ctx.scratch)
        (.seq (.qft s) (.seq (.atom g h) (.adj (.qft t)))) :=
    sf_J5Atoms_seq (sf_J5Atoms_qft _) (sf_J5Atoms_seq (sf_J5Atoms_atom hg)
      (sf_J5Atoms_adj (sf_J5Atoms_qft _)))
  have hH := sf_j5_tr_hreg P (sf_S ctx.data ctx.work ctx.scratch) ctx.work.active
  have hdiff := sf_j5_tr_diff P (sf_S ctx.data ctx.work ctx.scratch) ctx
  refine sf_J5Atoms_seq ?_ (sf_J5Atoms_seq ?_ (sf_J5Atoms_seq (sf_J5Atoms_atom
    (sf_j5_tr_step3 P _ ctx)) (sf_J5Atoms_seq ?_ ?_)))
  · exact sf_J5Atoms_seq (sf_J5Atoms_atom hH)
      (sf_J5Atoms_seq (sf_J5Atoms_atom (sf_j5_tr_cphase1 P ctx hcd hcw _))
        (sf_J5Atoms_adj (sf_J5Atoms_qft _)))
  · exact sandwich _ _ (sf_j5_tr_phase2 P ctx _)
  · refine sf_J5Atoms_seq (sandwich _ _ (sf_j5_tr_phase4 P ctx _))
      (sf_J5Atoms_seq (sf_J5Atoms_atom hdiff) ?_)
    exact sf_J5Atoms_seq (sf_J5Atoms_atom (sf_j5_tr_cnot P _ _ _))
      (sf_J5Atoms_seq (sf_J5Atoms_adj (sf_J5Atoms_atom hdiff))
        (sf_J5Atoms_adj (sandwich _ _ (sf_j5_tr_phase4 P ctx _))))
  · exact sf_J5Atoms_adj (sf_J5Atoms_seq (sf_J5Atoms_atom hH)
      (sf_J5Atoms_seq (sf_J5Atoms_atom (sf_j5_tr_cphase5 P ctx hcg hcw _))
        (sf_J5Atoms_adj (sf_J5Atoms_qft _))))

/-- L4 -/
theorem sf_sfCl_of_cleanReserve (ctx : ArithmeticContext) {ψ : Model.State}
    (h : ψ ∈ cleanReserveCode Model.qs (coreReserve ctx)) :
    sf_Cl Model.qs (sf_S ctx.data ctx.work ctx.scratch) ψ := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, hb, rfl⟩ := hm
    refine CleanClosure.ket b (fun q hq => hb q ?_)
    simp only [coreReserve, sf_S, Set.mem_ofPred_eq, List.mem_append] at hq ⊢
    rcases hq with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | zero => exact CleanClosure.zero
  | add _ _ _ _ hi hj => exact CleanClosure.add hi hj
  | smul z _ _ hi => exact CleanClosure.smul z hi

theorem sf_j5_lower_error_gen (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (S : Set ℕ)
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s))
    (p : ArithmeticPlan) (hn : (p.erase ctx).NoIdeal)
    (hd : _root_.Disjoint S (p.erase ctx).sf_writeSupport)
    (ha : sf_J5Atoms P S p) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (p.erase ctx))
    (hw' : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (j5Erase ctx p)) (ψ : Model.State)
    (hcl : sf_Cl Model.qs S ψ)
    (cr : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceCleanState Model.qs (p.erase ctx) hw ψ)
    (pr : p.ProviderReady ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx ψ) :
    ‖Model.evalLG (j5Lower ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx p hw') ψ -
        Model.evalG (p.erase ctx) ψ‖ ≤
      ((p.budget (ArithmeticPolicy.roleBound ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx) : ℚ) : ℝ) * ‖ψ‖ := by
  induction p generalizing ψ with
  | atom g h0 =>
    obtain ⟨c', e⟩ := ha hw ψ hcl cr
    have he := PhaseProductLowerer.lowerGate_correctness Model.qs (PhaseProductLowerer.ofPolicyShaved P)
      hP (AF.fullBoardAF 1 g) hw' ψ c'
    change ‖LowerGateClass.evalL (qs := Model.qs)
      ((PhaseProductLowerer.ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 g) hw') ψ - Model.qs.eval g ψ‖ ≤
        (0 : ℚ) * ‖ψ‖
    rw [he, e]
    simp
  | qft s =>
    exact ArithmeticPlan.lower_error ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx hP fits (.qft s) hw ψ cr pr
  | seq a b ia ib =>
    have hd' : _root_.Disjoint S ((a.erase ctx).sf_writeSupport ∪ (b.erase ctx).sf_writeSupport) := hd
    have hd_a := (Set.disjoint_union_right.mp hd').1
    have hd_b := (Set.disjoint_union_right.mp hd').2
    have hn_a : (a.erase ctx).NoIdeal := hn.1
    have hn_b : (b.erase ctx).NoIdeal := hn.2
    let U := Model.evalLG (j5Lower ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx b hw'.2)
    let x := Model.evalG (a.erase ctx) ψ
    have he := PhaseProductLowerer.lowerGate_correct Model.qs (PhaseProductLowerer.ofPolicyShaved P) hP
      (a.erase ctx) hw.1 ψ cr.1
    have hclx : sf_Cl Model.qs S x := sf_pres_cl (sf_pres_of_write hn_a hd_a) hcl
    have hc : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceCleanState Model.qs (b.erase ctx) hw.2 x := by
      change (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceCleanState Model.qs (b.erase ctx) hw.2
        (Model.qs.eval (a.erase ctx) ψ)
      rw [← he]
      exact cr.2
    have h₁ := ia hn_a hd_a ha.1 hw.1 hw'.1 ψ hcl cr.1 pr.1
    have h₂ := ib hn_b hd_b ha.2 hw.2 hw'.2 x hclx hc pr.2
    change ‖U (Model.evalLG (j5Lower ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx a hw'.1) ψ) -
      Model.evalG (b.erase ctx) x‖ ≤ _
    rw [ArithmeticPlan.budget, Rat.cast_add, add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub, U.norm_map]
      exact h₁
    · simpa only [x, LinearIsometryEquiv.norm_map] using h₂
  | adj a ia =>
    let U := Model.evalLG (j5Lower ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx a hw')
    let F := Model.evalG (a.erase ctx)
    have hn_a : (a.erase ctx).NoIdeal := hn
    have hd_a : _root_.Disjoint S (a.erase ctx).sf_writeSupport := hd
    have hcl' : sf_Cl Model.qs S (F.symm ψ) := by
      have : F.symm ψ = Model.qs.eval (Gate.adj (a.erase ctx)) ψ := rfl
      rw [this]
      exact sf_pres_cl (sf_pres_adj (sf_pres_of_write hn_a hd_a)) hcl
    have he := ia hn_a hd_a ha hw hw' (F.symm ψ) hcl' cr pr
    change ‖U (F.symm ψ) - F (F.symm ψ)‖ ≤ _ * ‖F.symm ψ‖ at he
    rw [F.apply_symm_apply, F.symm.norm_map, norm_sub_rev] at he
    change ‖U.symm ψ - F.symm ψ‖ ≤ _
    rwa [← U.norm_map (U.symm ψ - F.symm ψ), map_sub, U.apply_symm_apply]

/-! ## L6 -/

set_option maxRecDepth 8192 in
theorem sf_j5_core_error {η : ℝ} (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : ModMulConfig η)
    (ch : Role → FourierChoice) (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
      (siteRegister (configContext cfg) s))
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    ‖Model.evalLG (j5AqftCore P ch (configContext cfg) hw) ψ - Model.evalG (configContext cfg).coreGate ψ‖ ≤
      (coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext cfg) : ℝ) * ‖ψ‖ := by
  let ctx := configContext cfg
  have hres := coreInput_reserve ctx hψ
  have h := sf_j5_lower_error_gen P hP ch ctx (sf_S ctx.data ctx.work ctx.scratch) fits (corePlan ctx)
    (Readout.cmodMul_noIdeal ctx.hworkspace ctx.hstep4)
    (sf_disjoint_core ctx.hworkspace ctx.hstep4)
    (sf_J5Atoms_corePlan P ctx iso) hw (j5Erase_wsOK _ rfl ctx _ hw) ψ
    (sf_sfCl_of_cleanReserve ctx hres)
    (coreInput_compilerReady cfg _ hP iso hw hψ)
    (corePlan_providerReady _ ctx hres)
  refine h.trans_eq ?_
  rw [corePlan_budget]
  rfl

/-! ## L7 -/

set_option maxRecDepth 8192 in
theorem sf_j5_core (P : ShorLoweringPolicy) : J5AqftCoreErrorStmt P := by
  intro hP η cfg ch iso fits hw ψ hψ
  obtain ⟨K, _, hK, he⟩ := arithmetic_error_homogeneous
  have hη := cfg.env.precision.1
  have hstep : stepErr K η ≤ stepErr 1600 η := by
    unfold stepErr
    apply Real.sqrt_le_sqrt
    gcongr
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.evalG cfg.approxGate ψ) _).trans
    (add_le_add (sf_j5_core_error P hP cfg ch iso fits hw hψ) ?_)
  exact (he η cfg ψ (coreInput_valid cfg hψ)).trans
    (mul_le_mul_of_nonneg_right hstep (norm_nonneg _))

end sf_core

/-- The core spec of the J5 driver core, built from `sf_j5_core`. -/
noncomputable def sf_j5Spec (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (ch : Role → FourierChoice)
    (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (configContext cfg) s))
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate) :
    LowCoreSpec where
  gate := j5AqftCore P ch (configContext cfg) hw
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := (coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext cfg) : ℝ) + stepErr 1600 η
  error := fun _ hψ => sf_j5_core P hP cfg ch iso fits hw _ hψ

theorem sf_j5_measured (P : ShorLoweringPolicy) : J5AqftMeasuredStmt P := by
  intro hP a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm η cfgOf ch iso fits hw hround hPb
  exact lowRounds_dist_of_cfgCores a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm cfgOf
    (fun j => sf_j5Spec P hP (cfgOf j) ch (iso j) (fun s => fits j s) (hw j))
    (fun _ _ => rfl) (fun _ _ => rfl) hround hPb

theorem sf_j5_coherent (P : ShorLoweringPolicy) : J5AqftCoherentStmt P := by
  intro hP η S cfgOf ch iso fits hw I ctrls e hideal hS hI ψ hψ
  exact lowSteps_dist_of_cfgCores S cfgOf
    (fun e c => sf_j5Spec P hP (cfgOf e c) ch (iso e c) (fun s => fits e c s) (hw e c)) I ctrls e
    (fun _ => rfl) (fun _ => rfl) hideal hS hI ψ hψ

section sf_peakfalse
def sf_P0 : ShorLoweringPolicy := { bands := [], sorted := by simp }

theorem sf_P0_adm : sf_P0.Admissible := fun b hb => by simp [sf_P0] at hb

def sf_reg (qs : List ℕ) (h : qs.Nodup := by decide) : Reg := ⟨qs, h⟩
local instance sf_inst1 (e : ExtReg) (n : ℕ) : Decidable (e.CanGrow n) :=
  inferInstanceAs (Decidable (n ≤ e.capacity))

local instance sf_inst2 (a b : ExtReg) : Decidable (a.OwnedDisjoint b) :=
  decidable_of_iff (∀ q ∈ a.ownedQubits, q ∉ b.ownedQubits) List.disjoint_left.symm

def sf_data := ExtReg.withReserve (sf_reg [0]) (sf_reg [1,2,3]) (by simp [Shor.Disjoint, sf_reg])
def sf_work := ExtReg.withReserve (sf_reg [4,5]) (sf_reg [6,7]) (by simp [Shor.Disjoint, sf_reg])
def sf_scratch := ExtReg.withReserve (sf_reg [8,9,10,11,12,13]) (sf_reg [14,15]) (by simp [Shor.Disjoint, sf_reg])

def sf_ctx : ArithmeticContext where
  c := 1
  N := 2
  ctrl := 16
  flag := 17
  data := sf_data
  work := sf_work
  scratch := sf_scratch
  hworkspace := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  hstep4 := {
    data_can_grow := by decide +kernel
    mulWorkspace := Gate.PhaseProdWorkspace.ofExtRegs sf_work sf_scratch
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    mul_xReserve_eq := rfl
    mul_zReserve_eq := rfl
    data_work_disjoint := by decide +kernel
    data_scratch_disjoint := by decide +kernel
    work_scratch_disjoint := by decide +kernel
    flag_not_data := by decide +kernel
    flag_not_work := by decide +kernel
    flag_not_scratch := by decide +kernel
    scratch_width := by decide +kernel }

set_option maxRecDepth 4096 in
theorem sf_hw0 : (PhaseProductLowerer.ofPolicyShaved sf_P0).GateWorkspaceOK sf_ctx.coreGate := by
  dsimp only [ArithmeticContext.coreGate, CmodMulInPlaceCore, step1, step2, step3, step4, step5,
    cmpLtNW, cmpLtNWDifference, fastConstMulInto, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing,
    H_reg, regQubits, sf_ctx, sf_work, sf_reg, ExtReg.withReserve, List.foldl, PhaseProductLowerer.GateWorkspaceOK]
  all_goals repeat' first | decide +kernel | constructor


def sf_L0 : Finset ℕ := {0,1,4,5,8,9,10,11,12,13,16,17}

theorem sf_L0_ms : MulSpace sf_ctx.data sf_ctx.work sf_ctx.scratch sf_ctx.flag sf_ctx.ctrl sf_L0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def sf_ch0 : Role → FourierChoice := fun _ => FourierChoice.classic 1

theorem sf_fits0 : ∀ s, (sf_ch0 (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved sf_P0) (siteRegister sf_ctx s) :=
  fun _ => ⟨le_refl 1, trivial⟩

set_option maxRecDepth 100000 in
theorem sf_key : 14 ∈ after (j5AqftCore sf_P0 sf_ch0 sf_ctx sf_hw0) true sf_L0 := by
  decide +kernel


theorem sf_j5_peak_false : ∃ P : ShorLoweringPolicy, ¬ J5AqftPeakStmt P := by
  refine ⟨sf_P0, fun H => ?_⟩
  have h := (H sf_P0_adm sf_ch0 (fun t h => by simp [sf_ch0] at h) sf_ctx sf_hw0 sf_L0 sf_L0_ms sf_fits0).1
  have h14 := sf_key
  rw [h] at h14
  revert h14
  decide +kernel

end sf_peakfalse

section sf_peakB

/-! ## B1-B2: atoms stay QFT-free under `fullBoardAF 1` -/

theorem sf_pk_qftTrace_opsGate : ∀ ops : List AF.Op, qftTrace (AF.opsGate ops) = []
  | [] => rfl
  | o :: os => by
    cases o <;> simp [AF.opsGate, AF.Op.gate, qftTrace, sf_pk_qftTrace_opsGate os]

theorem sf_pk_qftTrace_macroSite {f : Angle → Reg → Reg → Gate} {cf : ℕ → Angle → Reg → Reg → Gate}
    (hf : ∀ φ x z, qftTrace (f φ x z) = []) (hcf : ∀ c φ x z, qftTrace (cf c φ x z) = [])
    {G g : Gate} (h : AF.macroSite? f cf G = some g) : qftTrace g = [] := by
  unfold AF.macroSite? at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h
      cases h; exact hf _ _ _
    · split_ifs at h
      cases h; exact hcf _ _ _ _
    · cases h
  · cases h

theorem sf_pk_qftTrace_unext {f : Angle → Reg → Reg → Gate} {cf : ℕ → Angle → Reg → Reg → Gate}
    (hf : ∀ φ x z, qftTrace (f φ x z) = []) (hcf : ∀ c φ x z, qftTrace (cf c φ x z) = []) :
    ∀ G : Gate, qftTrace G = [] → qftTrace (AF.unextendBy f cf G) = [] := by
  intro G
  induction G with
  | seq U V ihU ihV =>
    intro h
    simp only [qftTrace, List.append_eq_nil_iff] at h
    rw [AF.unextendBy]
    cases hm : AF.macroSite? f cf (.seq U V) with
    | some g => exact sf_pk_qftTrace_macroSite hf hcf hm
    | none => simp only [qftTrace, ihU h.1, ihV h.2, List.append_nil]
  | adj U ih =>
    intro h
    simp only [qftTrace, List.map_eq_nil_iff, List.reverse_eq_nil_iff] at h
    simp only [AF.unextendBy, qftTrace, ih h, List.reverse_nil, List.map_nil]
  | _ => intro h; exact h

theorem sf_pk_qftTrace_fba {g : Gate} (h : qftTrace g = []) : qftTrace (AF.fullBoardAF 1 g) = [] :=
  sf_pk_qftTrace_unext (fun _ _ _ => sf_pk_qftTrace_opsGate _)
    (fun _ _ _ _ => sf_pk_qftTrace_opsGate _) g h

/-! ## B3-B5: the atom-mapped plan -/

def sf_pk_j5Plan : ArithmeticPlan → ArithmeticPlan
  | .atom g h => .atom (AF.fullBoardAF 1 g) (sf_pk_qftTrace_fba h)
  | .qft s => .qft s
  | .seq a b => .seq (sf_pk_j5Plan a) (sf_pk_j5Plan b)
  | .adj a => .adj (sf_pk_j5Plan a)

theorem sf_pk_j5Plan_erase (ctx : ArithmeticContext) :
    ∀ p : ArithmeticPlan, (sf_pk_j5Plan p).erase ctx = j5Erase ctx p
  | .atom _ _ => rfl
  | .qft _ => rfl
  | .seq a b => congrArg₂ Gate.seq (sf_pk_j5Plan_erase ctx a) (sf_pk_j5Plan_erase ctx b)
  | .adj a => congrArg Gate.adj (sf_pk_j5Plan_erase ctx a)

theorem sf_pk_j5Lower_eq (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    ∀ (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (j5Erase ctx p))
      (h' : A.compiler.GateWorkspaceOK ((sf_pk_j5Plan p).erase ctx)),
      j5Lower A ctx p h = (sf_pk_j5Plan p).lower A ctx h'
  | .atom _ _, _, _ => rfl
  | .qft _, _, _ => rfl
  | .seq a b, h, h' =>
    congrArg₂ LowGate.seq (sf_pk_j5Lower_eq A ctx a h.1 h'.1) (sf_pk_j5Lower_eq A ctx b h.2 h'.2)
  | .adj a, h, h' => congrArg LowGate.adj (sf_pk_j5Lower_eq A ctx a h h')

theorem sf_pk_allExact_j5Plan (A : ArithmeticPolicy) :
    ∀ p : ArithmeticPlan, AqftPeak.AllExact A p → AqftPeak.AllExact A (sf_pk_j5Plan p)
  | .atom _ _, _ => trivial
  | .qft _, h => h
  | .seq a b, h => ⟨sf_pk_allExact_j5Plan A a h.1, sf_pk_allExact_j5Plan A b h.2⟩
  | .adj a, h => sf_pk_allExact_j5Plan A a h

/-! ## B6: erase of the Step-4 plan -/

inductive sf_pk_NoZE (ctx : ArithmeticContext) : ArithmeticPlan → Prop
  | atom (g : Gate) (h : qftTrace g = []) : sf_pk_NoZE ctx (.atom g h)
  | qft (s : Site) : sf_pk_NoZE ctx (.qft s)
  | seq (a b : ArithmeticPlan) : (∀ r n, a.erase ctx ≠ Gate.zeroExtend r n) →
      sf_pk_NoZE ctx a → sf_pk_NoZE ctx b → sf_pk_NoZE ctx (.seq a b)
  | adj (a : ArithmeticPlan) : sf_pk_NoZE ctx a → sf_pk_NoZE ctx (.adj a)

theorem sf_pk_j5Erase_eq (ctx : ArithmeticContext) {p : ArithmeticPlan} (h : sf_pk_NoZE ctx p) :
    j5Erase ctx p = AF.fullBoardAF 1 (p.erase ctx) := by
  induction h with
  | atom g h => rfl
  | qft s => rfl
  | seq a b hne _ _ iha ihb =>
      simp only [j5Erase, ArithmeticPlan.erase, AF.fullBoardAF] at iha ihb ⊢
      rw [Shor.AF7bP.unextendBy_seq _ _ hne, iha, ihb]
  | adj a _ iha =>
      simp only [j5Erase, ArithmeticPlan.erase, AF.fullBoardAF] at iha ⊢
      rw [Shor.AF7bP.unextendBy_adj, iha]

theorem sf_pk_noZE_step4 (ctx : ArithmeticContext) : sf_pk_NoZE ctx (AqftPeak.step4Plan ctx) := by
  repeat' first
    | apply sf_pk_NoZE.seq
    | apply sf_pk_NoZE.adj
    | apply sf_pk_NoZE.qft
    | apply sf_pk_NoZE.atom
  all_goals (intro r n h; cases h)

/-! ## B7: the J5 step facts -/

abbrev sf_pk_A (P : ShorLoweringPolicy) (ch : Role → FourierChoice) : ArithmeticPolicy :=
  ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩

section Steps
open AqftPeak
variable {P : ShorLoweringPolicy} {ch : Role → FourierChoice} {ctx : ArithmeticContext} {L : Finset ℕ}


theorem sf_pk_atom {g g' : Gate} (hg : qftTrace g = []) (e : AF.fullBoardAF 1 g = g') {d : Bool}
    {M : Finset ℕ} {q : ℕ}
    (h : SFactL (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk (fun _ _ _ _ => 0) g' d L M q) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.atom (AF.fullBoardAF 1 g) (sf_pk_qftTrace_fba hg)) d L M q :=
  PFact.atom (A := sf_pk_A P ch) (F := PhaseProductLowerer.ofPolicyShavedFacts P) _
    (by rw [e]; exact h)

theorem sf_pk_step1 (hfw : (ch .work).ReserveFits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx .step1))
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (sf_pk_j5Plan (step1Plan ctx)) true L L
      (L.card + max 0 (max 0 (roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step1).width (ch .work)))) := by
  have sf := AF.siteFacts_strip (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk 1
  have f1 := SFactL.H_reg (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) h.work_live true
  have f2 := sf.2 ctx.ctrl ((2 * (((ctx.c + ctx.N - 1) % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ))
    ctx.data.active ctx.work.active true L h.ctrl_mem h.data_active_live h.work_live
  have f3 : PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.adj (.qft .step1)) true L L
      (L.card + roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step1).width (ch .work)) :=
    PFact.adj (PFact.site' (A := (sf_pk_A P ch)) (F := (PhaseProductLowerer.ofPolicyShavedFacts P)) (ctx := ctx) .step1 hfw h.work_live h.work_res false)
  exact PFact.seq (sf_pk_atom (qftTrace_H_reg' _) (AF7bP.Hreg_fix _ _ _) f1)
    (PFact.seq (sf_pk_atom rfl (AF7bP.unextendBy_cmacro _ _ _ _ _ _ _) f2) f3)

theorem sf_pk_step2
    (hfd : (ch .dataCarry).ReserveFits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx .step2Enter))
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (sf_pk_j5Plan (step2Plan ctx)) true L L
      (L.card + max (roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step2Enter).width (ch .dataCarry))
        (max 0 (roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step2Enter).width (ch .dataCarry)))) := by
  have sf := AF.siteFacts_strip (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk 1
  have f1 : PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.qft .step2Enter) true L L
      (L.card + roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step2Enter).width (ch .dataCarry)) :=
    PFact.site' (A := (sf_pk_A P ch)) (F := (PhaseProductLowerer.ofPolicyShavedFacts P)) (ctx := ctx) .step2Enter hfd h.data_live h.data_res true
  have f2 := sf.1 ((2 * (ctx.N : ℚ)) / (2 : ℚ) ^ (regSize ctx.work.active + regSize (ctx.data.grow 1).active))
    ctx.work.active (ctx.data.grow 1).active true L h.work_live h.data_live
  have f3 : PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.adj (.qft .step2Exit)) true L L
      (L.card + roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step2Enter).width (ch .dataCarry)) :=
    PFact.adj (PFact.site' (A := (sf_pk_A P ch)) (F := (PhaseProductLowerer.ofPolicyShavedFacts P)) (ctx := ctx) .step2Exit hfd h.data_live h.data_res false)
  exact PFact.seq f1 (PFact.seq (sf_pk_atom rfl (AF7bP.unextendBy_macro _ _ _ _ _ _) f2) f3)

theorem sf_pk_step3 (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (sf_pk_j5Plan (step3Plan ctx)) true L (L ∪ allocBits ctx.scratch 1)
      (L.card + step3Peak P.negation ctx.scratch.width) :=
  sf_pk_atom rfl (AF7bP.step3_fix _ _ _ _ _ _)
    (step3_factL (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
      (pc := fun _ _ _ _ => 0) ctx.N ctx.hstep4 h)

theorem sf_pk_step4 (hcs : ch .scratch = .exact)
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (sf_pk_j5Plan (step4Plan ctx)) true (L ∪ allocBits ctx.scratch 1) L
      (L.card + max (Rec.qftPeakOf AF.zeroWalk ctx.scratch.width)
        (max 0 (1 + negationScratch P.negation ctx.scratch.width))) := by
  refine PFact.ofExact (sf_pk_allExact_j5Plan (sf_pk_A P ch) _ (step4_allExact (A := (sf_pk_A P ch)) hcs)) ?_
  rw [sf_pk_j5Plan_erase, sf_pk_j5Erase_eq ctx (sf_pk_noZE_step4 ctx)]
  exact AF7bP.step4_factLAF (AF.siteFacts_strip _ _ 1) ctx.N ctx.hstep4 h

theorem sf_pk_step5 (hfw : (ch .work).ReserveFits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx .step1))
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (sf_pk_j5Plan (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))) true L L
      (L.card + max (max (roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step1).width (ch .work)) 0) 0) := by
  have sf := AF.siteFacts_strip (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk 1
  have fH := SFactL.H_reg (Lw := PhaseProductLowerer.ofPolicyShaved P) (need := AF.zeroWalk)
    (pc := fun _ _ _ _ => 0) h.work_live false
  have fC := sf.2 ctx.ctrl ((2 * ((step5Constant ctx.c ctx.N % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ))
    (ctx.data.grow 1).active ctx.work.active false L h.ctrl_mem h.data_live h.work_live
  have fQ : PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx (.adj (.qft .step5)) false L L
      (L.card + roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) (siteRegister ctx .step1).width (ch .work)) :=
    PFact.adj (PFact.site' (A := (sf_pk_A P ch)) (F := (PhaseProductLowerer.ofPolicyShavedFacts P)) (ctx := ctx) .step5 hfw h.work_live h.work_res true)
  exact PFact.adj (d := true) (PFact.seqB (PFact.seqB fQ
    (sf_pk_atom rfl (AF7bP.unextendBy_cmacro _ _ _ _ _ _ _) fC))
    (sf_pk_atom (qftTrace_H_reg' _) (AF7bP.Hreg_fix _ _ _) fH))

end Steps

/-! ## B9: the J5 core walk -/

theorem sf_pk_j5Core (P : ShorLoweringPolicy) (hP : P.Admissible) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) (L : Finset ℕ)
    (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L) :
    after (j5Core P ctx hw) true L = L ∧
      peak (scratchFor P.negation) (j5Core P ctx hw) true L =
        L.card + Rec.modMulPeakWithLAF (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
          ctx.data.width ctx.work.width ctx.scratch.width := by
  have g := (AF7bC.modmulPeakAF (PhaseProductLowerer.ofPolicyShaved P) 1).2 ctx.c ctx.N ctx.ctrl ctx.flag
    ctx.data ctx.work ctx.scratch L ctx.hworkspace ctx.hstep4 h
  obtain ⟨a, p⟩ := lower_walkL (PhaseProductLowerer.ofPolicyShaved P)
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.need (PhaseProductLowerer.ofPolicyShavedFacts P).peak.walk
    (PhaseProductLowerer.ofPolicyShavedFacts P).peak.cwalk hP _ (AF.fullBoardAF_wsOK _ rfl 1 _ hw) true L g.1
  exact ⟨a.trans g.2.1, p.trans g.2.2⟩

/-! ## B10: role terms at need 0 -/

theorem sf_pk_roleTerm_le (P : ShorLoweringPolicy) (n : ℕ) (c : FourierChoice) :
    AqftPeak.roleTerm (PhaseProductLowerer.ofPolicyShavedFacts P) n c ≤ Rec.qftPeakOf AF.zeroWalk n := by
  cases c <;> first | exact le_of_eq rfl | exact Nat.zero_le _

/-! ## B8, B11: the repaired peak statement -/

/-- Repaired version: body of `J5AqftPeakStmt` verbatim plus the hypothesis `ch .scratch = .exact`. -/
def sf_J5AqftPeakExactStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (ch : Role → FourierChoice), (∀ t, ch .scratch ≠ .arithmeticCT t) → ch .scratch = .exact →
      ∀ (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
        (L : Finset ℕ), MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L →
        (∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) →
        after (j5AqftCore P ch ctx hw) true L = L ∧
          peak (scratchFor P.negation) (j5AqftCore P ch ctx hw) true L ≤
            peak (scratchFor P.negation) (j5Core P ctx hw) true L

theorem sf_j5_peak_scratchExact (P : ShorLoweringPolicy) : sf_J5AqftPeakExactStmt P := by
  intro hP ch _hne hcs ctx hw L h fits
  have hw' : (sf_pk_A P ch).compiler.GateWorkspaceOK ((sf_pk_j5Plan (corePlan ctx)).erase ctx) := by
    rw [sf_pk_j5Plan_erase]; exact j5Erase_wsOK _ rfl ctx (corePlan ctx) hw
  have heq : j5AqftCore P ch ctx hw = (sf_pk_j5Plan (corePlan ctx)).lower (sf_pk_A P ch) ctx hw' :=
    sf_pk_j5Lower_eq _ ctx _ _ _
  have f1 := sf_pk_step1 (P := P) (ch := ch) (fits .step1).2 h
  have f2 := sf_pk_step2 (P := P) (ch := ch) (fits .step2Enter).2 h
  have f3 := sf_pk_step3 (P := P) (ch := ch) h
  have f4 := sf_pk_step4 (P := P) (ch := ch) hcs h
  have f5 := sf_pk_step5 (P := P) (ch := ch) (fits .step1).2 h
  have hall := AqftPeak.PFact.seq f1 (AqftPeak.PFact.seq f2 (AqftPeak.PFact.seq f3 (AqftPeak.PFact.seq f4 f5)))
  replace hall : AqftPeak.PFact (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx
      (sf_pk_j5Plan (corePlan ctx)) true L L _ := hall
  obtain ⟨g, a, p⟩ := hall
  obtain ⟨a', p'⟩ := AqftPeak.lower_walk_aqft (sf_pk_A P ch) (PhaseProductLowerer.ofPolicyShavedFacts P) ctx hP
    _ hw' true L g
  obtain ⟨-, pc⟩ := sf_pk_j5Core P hP ctx hw L h
  rw [heq]
  refine ⟨a'.trans a, ?_⟩
  have p'' := p'.trans p
  change peak (scratchFor P.negation) _ true L = _ at p''
  rw [p'', pc]
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : (siteRegister ctx .step2Enter).width = ctx.data.width + 1 := ExtReg.width_grow ctx.data 1 hcap1
  have hw0 : (siteRegister ctx .step1).width = ctx.work.width := rfl
  have bW := sf_pk_roleTerm_le P (siteRegister ctx .step1).width (ch .work)
  have bD := sf_pk_roleTerm_le P (siteRegister ctx .step2Enter).width (ch .dataCarry)
  rw [hw0] at bW ⊢
  rw [hw1] at bD ⊢
  have hn := one_le_negationScratch P.negation ctx.scratch.width
  simp only [Rec.modMulPeakWithLAF, Rec.modMulPhasePeaksWithLAF, List.foldr, step3Peak,
    PhaseProductLowerer.ofPolicyShaved_policy] at *
  apply Nat.add_le_add_left
  repeat' apply max_le
  all_goals omega

end sf_peakB


/-! ## Reference names (P-AF21) -/

theorem j5_erase : J5EraseStmt := sf_j5_erase
theorem j5Aqft_baseline (P : ShorLoweringPolicy) : J5AqftBaselineStmt P := sf_j5_baseline P
theorem j5Aqft_core_error (P : ShorLoweringPolicy) : J5AqftCoreErrorStmt P := sf_j5_core P
theorem j5Aqft_measured (P : ShorLoweringPolicy) : J5AqftMeasuredStmt P := sf_j5_measured P
theorem j5Aqft_coherent (P : ShorLoweringPolicy) : J5AqftCoherentStmt P := sf_j5_coherent P
theorem j5Aqft_nonvacuous :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      (∀ (L : PhaseProductLowerer) (r : ExtReg), (FourierChoice.directCT 1).Fits L r ∧ (FourierChoice.classic 1).Fits L r) :=
  sf_j5_nv
/-- `thm:peak` is false as stated (P-AF21 run 1). -/
theorem j5Aqft_peak_false : ∃ P : ShorLoweringPolicy, ¬ J5AqftPeakStmt P := sf_j5_peak_false
/-- `thm:peak` with an exact scratch role (P-AF21 run 1). -/
theorem j5Aqft_peak_scratchExact (P : ShorLoweringPolicy) : sf_J5AqftPeakExactStmt P := sf_j5_peak_scratchExact P

/-! ## The repaired core (lane B, by hand) -/

theorem scratchRelease_evalLG (ctx : ArithmeticContext) (c : FourierChoice) (s : Site) (g : LowGate) :
    Model.evalLG (scratchRelease ctx c s g) = Model.evalLG g := by
  cases s <;> cases c <;> rfl

theorem j5LowerR_evalLG (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    ∀ (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (j5Erase ctx p)),
      Model.evalLG (j5LowerR A ctx p h) = Model.evalLG (j5Lower A ctx p h)
  | .atom _ _, _ => rfl
  | .qft s, _ => scratchRelease_evalLG ctx _ s _
  | .seq a b, h => congrArg₂ LinearIsometryEquiv.trans (j5LowerR_evalLG A ctx a h.1) (j5LowerR_evalLG A ctx b h.2)
  | .adj a, h => congrArg LinearIsometryEquiv.symm (j5LowerR_evalLG A ctx a h)

theorem j5LowerR_eq (A : ArithmeticPolicy) (ctx : ArithmeticContext) (hA : A.choice .scratch = .exact) :
    ∀ (p : ArithmeticPlan) (h : A.compiler.GateWorkspaceOK (j5Erase ctx p)), j5LowerR A ctx p h = j5Lower A ctx p h
  | .atom _ _, _ => rfl
  | .qft s, h => by
    cases s
    case step4ComputeEnter =>
      show scratchRelease ctx (A.choice .scratch) .step4ComputeEnter _ = _
      rw [hA]; rfl
    all_goals rfl
  | .seq a b, h => congrArg₂ LowGate.seq (j5LowerR_eq A ctx hA a h.1) (j5LowerR_eq A ctx hA b h.2)
  | .adj a, h => congrArg LowGate.adj (j5LowerR_eq A ctx hA a h)

/-- The repaired core evaluates as the P-AF21 core (`zeroDealloc` is the identity). -/
theorem j5AqftCoreR_evalLG (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    Model.evalLG (j5AqftCoreR P ch ctx hw) = Model.evalLG (j5AqftCore P ch ctx hw) :=
  j5LowerR_evalLG _ ctx _ _

/-- With an exact scratch role the repaired core is the P-AF21 core. -/
theorem j5AqftCoreR_exact (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) (h : ch .scratch = .exact) :
    j5AqftCoreR P ch ctx hw = j5AqftCore P ch ctx hw :=
  j5LowerR_eq ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ ctx h _ _

/-- `thm:baseline` for the repaired core. -/
theorem j5AqftR_baseline (P : ShorLoweringPolicy) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    j5AqftCoreR P (fun _ => .exact) ctx hw = j5Core P ctx hw :=
  (j5AqftCoreR_exact P _ ctx hw rfl).trans (j5Aqft_baseline P ctx hw)

/-- `thm:core` for the repaired core. -/
theorem j5AqftR_core_error (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (ch : Role → FourierChoice) (hiso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (configContext cfg) s))
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext cfg).coreGate) :
    ∀ ψ ∈ coreInputCode (configContext cfg),
      ‖Model.evalLG (j5AqftCoreR P ch (configContext cfg) hw) ψ - Model.evalG cfg.idealGate ψ‖ ≤
        ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext cfg) : ℝ) + stepErr 1600 η) * ‖ψ‖ := by
  intro ψ hψ
  rw [j5AqftCoreR_evalLG]
  exact j5Aqft_core_error P hP cfg ch hiso fits hw ψ hψ

theorem j5R_lowRounds_eval (U V : ℕ → LowGate) (h : ∀ j, Model.evalLG (U j) = Model.evalLG (V j)) (c m : ℕ)
    (ψ : MState Model.qs) : (lowRounds U c m).eval ψ = (lowRounds V c m).eval ψ := by
  rw [lowRounds_eval, lowRounds_eval]
  have hL : (fun j => lowL (qs := Model.qs) (U j)) = fun j => lowL (V j) := by
    funext j
    exact LinearMap.ext fun φ => by
      show Model.evalLG (U j) φ = Model.evalLG (V j) φ
      rw [h j]
  rw [hL]

theorem j5R_lowSteps_evalLG (A B : ℕ → ℕ → LowGate) (h : ∀ e c, Model.evalLG (A e c) = Model.evalLG (B e c)) :
    ∀ (e : ℕ) (ctrls : List ℕ), Model.evalLG (lowSteps A e ctrls) = Model.evalLG (lowSteps B e ctrls)
  | _, [] => rfl
  | e, c :: cs => congrArg₂ LinearIsometryEquiv.trans (h e c) (j5R_lowSteps_evalLG A B h (e + 1) cs)

/-- `thm:measured` for the repaired cores. -/
theorem j5AqftR_measured (P : ShorLoweringPolicy) (hP : P.Admissible) (a N m : ℕ) (data : Reg) (c : ℕ)
    (Pb : Model.qs.Basis → Prop) (h1 : 1 < N) (hN : N ≤ ASize data) (hcop : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPd : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hin : InRangeOn c data N Pb ψ₀) (hn : ‖ψ₀‖ = 1)
    {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (ch : Role → FourierChoice)
    (hiso : ∀ j, FullControlIsolated (configContext (cfgOf j)))
    (fits : ∀ j s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (configContext (cfgOf j)) s))
    (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf j)).coreGate)
    (hcfg : ∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
      (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c)
    (hz : ∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) :
    ∑ w : List.Vector Bool m,
        |recordProb ((lowRounds (fun j => j5AqftCoreR P ch (configContext (cfgOf j)) (hw j)) c m).eval
            (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m,
          ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩ (configContext (cfgOf j)) : ℝ) +
            stepErr 1600 η) := by
  rw [j5R_lowRounds_eval _ (fun j => j5AqftCore P ch (configContext (cfgOf j)) (hw j))
    (fun j => j5AqftCoreR_evalLG P ch _ (hw j))]
  exact j5Aqft_measured P hP a N m data c Pb h1 hN hcop hc hPc hPd ψ₀ hin hn cfgOf ch hiso fits hw hcfg hz

/-- `thm:coherent` for the repaired cores. -/
theorem j5AqftR_coherent (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} (S : Submodule ℂ Model.State)
    (cfgOf : ℕ → ℕ → ModMulConfig η) (ch : Role → FourierChoice)
    (hiso : ∀ e c, FullControlIsolated (configContext (cfgOf e c)))
    (fits : ∀ e c s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
      (siteRegister (configContext (cfgOf e c)) s))
    (hw : ∀ e c, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (configContext (cfgOf e c)).coreGate)
    (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ)
    (hI1 : ∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i))
    (hS : ∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i))))
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) :
    ∀ ψ ∈ S,
      ‖evalLowCLM (lowSteps (fun e c => j5AqftCoreR P ch (configContext (cfgOf e c)) (hw e c)) e ctrls) ψ
          - evalHighCLM (highSteps I e ctrls) ψ‖
        ≤ (∑ i ∈ Finset.range ctrls.length,
            ((coreQFTBudget ⟨PhaseProductLowerer.ofPolicyShaved P, ch⟩
              (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ) + stepErr 1600 η)) * ‖ψ‖ := by
  intro ψ hψ
  have h := j5R_lowSteps_evalLG (fun e c => j5AqftCoreR P ch (configContext (cfgOf e c)) (hw e c))
    (fun e c => j5AqftCore P ch (configContext (cfgOf e c)) (hw e c)) (fun e c => j5AqftCoreR_evalLG P ch _ (hw e c)) e ctrls
  have hc : evalLowCLM (lowSteps (fun e c => j5AqftCoreR P ch (configContext (cfgOf e c)) (hw e c)) e ctrls) =
      evalLowCLM (lowSteps (fun e c => j5AqftCore P ch (configContext (cfgOf e c)) (hw e c)) e ctrls) := by
    unfold evalLowCLM; rw [h]
  rw [hc]
  exact j5Aqft_coherent P hP S cfgOf ch hiso fits hw I ctrls e hI1 hS hI ψ hψ

/-- `thm:peak` for the repaired core with an exact scratch role (from P-AF21 run 1). -/
theorem j5AqftR_peak_scratchExact (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (hne : ∀ t, ch .scratch ≠ .arithmeticCT t) (hex : ch .scratch = .exact) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) (L : Finset ℕ)
    (hL : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) :
    after (j5AqftCoreR P ch ctx hw) true L = L ∧
      peak (scratchFor P.negation) (j5AqftCoreR P ch ctx hw) true L ≤
        peak (scratchFor P.negation) (j5Core P ctx hw) true L := by
  rw [j5AqftCoreR_exact P ch ctx hw hex]
  exact j5Aqft_peak_scratchExact P hP ch hne hex ctx hw L hL fits

set_option maxRecDepth 100000 in
/-- The repaired core on P-AF21 run 1's counterexample (`sf_key`: there the unrepaired core leaves qubit 14 live):
it returns to the live set. -/
theorem j5AqftR_toy_after : after (j5AqftCoreR sf_P0 sf_ch0 sf_ctx sf_hw0) true sf_L0 = sf_L0 := by
  decide +kernel

end J5Aqft
end Hybrid
