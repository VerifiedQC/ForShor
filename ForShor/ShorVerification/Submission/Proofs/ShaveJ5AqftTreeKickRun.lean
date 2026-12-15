import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCore
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCertFinal
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft

/-!
# Tree J5 + AQFT driver + kick forms: D4

Lift the tree core estimate to the image of the clean input space under `att`. Only the
ideal trajectory must remain in that image. The low gates and rounding ledger both use
the same tree throughout the run.
-/

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- Measured tree driver loop, starting from the catalyst-attached input. -/
def J5AqftTreeKickMeasuredStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout)
      (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop),
      1 < N → N ≤ ASize data → Nat.Coprime a N → c ∉ data.qubits →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x)) →
      (∀ x v, Pb x → Pb (RegEncoding.writeNat data v x)) →
      (∀ x, Pb x → ∀ q ∈ coreT σ p RL, RegEncoding.bit q x = false) →
      ∀ (ψ₀ : Model.qs.State), InRangeOn c data N Pb ψ₀ → ‖ψ₀‖ = 1 →
      ∀ {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (ch : Role → FourierChoice),
        (∀ j, KickCoreLayout σ p RL (configContext (cfgOf j))) →
        (∀ j, FullControlIsolated (configContext (cfgOf j))) →
        (∀ j s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext (cfgOf j)) s)) →
        ∀ (hw : ∀ j, (ofTreeShaved P t).GateWorkspaceOK (configContext (cfgOf j)).coreGate),
        (∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
          (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c) →
        (∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) →
        ∑ w : List.Vector Bool m,
            |recordProb ((lowRounds (fun j => j5AqftTreeCoreRK P t (j5Run σ p RL) (j5Classifier RL) ch
                  (configContext (cfgOf j)) (hw j)) c m).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1
              - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init (att (j5Run σ p RL) ψ₀))) w.1|
          ≤ 2 * ∑ j ∈ Finset.range m,
              (kickEpsT P t σ p RL ch (configContext (cfgOf j)) (hw j) +
                (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext (cfgOf j)) : ℝ) + stepErr 1600 η)

/-- Coherent tree driver chain on the catalyst-attached image of the invariant subspace. -/
def J5AqftTreeKickCoherentStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) {η : ℝ} (S : Submodule ℂ Model.State)
      (cfgOf : ℕ → ℕ → ModMulConfig η) (ch : Role → FourierChoice),
      (∀ e c, KickCoreLayout σ p RL (configContext (cfgOf e c))) →
      (∀ e c, FullControlIsolated (configContext (cfgOf e c))) →
      (∀ e c s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext (cfgOf e c)) s)) →
      ∀ (hw : ∀ e c, (ofTreeShaved P t).GateWorkspaceOK (configContext (cfgOf e c)).coreGate)
        (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i)) →
      (∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i)))) →
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) →
      (∀ ψ ∈ S, AFP12.sf_Cl Model.qs (coreT σ p RL) ψ) →
      ∀ ψ ∈ S,
        ‖evalLowCLM (lowSteps (fun e c => j5AqftTreeCoreRK P t (j5Run σ p RL) (j5Classifier RL) ch
              (configContext (cfgOf e c)) (hw e c)) e ctrls) (att (j5Run σ p RL) ψ)
            - evalHighCLM (highSteps I e ctrls) (att (j5Run σ p RL) ψ)‖
          ≤ (∑ i ∈ Finset.range ctrls.length,
              (kickEpsT P t σ p RL ch (configContext (cfgOf (e + i) (ctrls.getD i 0))) (hw (e + i) (ctrls.getD i 0)) +
                (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ) +
                stepErr 1600 η)) * ‖ψ‖

/-- Both tree run estimates from the corresponding single-core estimate. -/
def J5AqftTreeKickRunStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree), TreeCoreErrorStmt P t →
    J5AqftTreeKickMeasuredStmt P t ∧ J5AqftTreeKickCoherentStmt P t

namespace TreeRun

private theorem evalG_xStr (g : Gate) (reg : Reg) (n : ℕ)
    (hg : ∀ q ∈ reg.qubits, q ∉ Frame.gfoot g) (ψ : Model.State) :
    Model.evalG g (sf_evalLin (qs := Model.qs) (sf16r2_xStr reg n) ψ) =
      sf_evalLin (qs := Model.qs) (sf16r2_xStr reg n) (Model.evalG g ψ) := by
  let xs (l : List ℕ) := l.foldr (fun i acc => LowGate.seq (.X (reg.qubits.getD i 0)) acc) .id
  have aux (l : List ℕ) (hl : ∀ i ∈ l, i < reg.width) (φ : Model.State) :
      Model.evalG g (Model.evalLG (xs l) φ) = Model.evalLG (xs l) (Model.evalG g φ) := by
    induction l generalizing φ with
    | nil => rfl
    | cons i l ih =>
      have hi : reg.qubits.getD i 0 ∈ reg.qubits := by
        rw [List.getD_eq_getElem _ _ (hl i List.mem_cons_self)]
        exact List.getElem_mem _
      change Model.evalG g (Model.evalLG (xs l) (Frame.Xq (reg.qubits.getD i 0) φ)) =
        Model.evalLG (xs l) (Frame.Xq (reg.qubits.getD i 0) (Model.evalG g φ))
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), Frame.evalG_comm g (hg _ hi)]
  exact aux ((List.range reg.width).filter (fun i => n.testBit i))
    (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1) ψ

/-- Locality applies to the ideal multiplier even outside the valid input span. -/
private theorem evalG_att (k : KRun) (g : Gate) (hg : ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot g)
    (ψ : Model.State) : Model.evalG g (att k ψ) = att k (Model.evalG g ψ) := by
  unfold att sf16r2_AttK
  cases sf_catForm k.σ <;>
    simp only [sf16r2_Att, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, evalG_xStr g k.lay.cat _ hg]

variable {σ : KScopes} {p : KParams} {RL : Shor.Reference.ReferenceShorLayout} {η : ℝ}

private theorem ideal_off_cat {cfg : ModMulConfig η} (hl : KickCoreLayout σ p RL (configContext cfg)) :
    ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ Frame.gfoot cfg.idealGate := by
  intro q hq
  have htop : layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1 q (List.mem_append_left _ hq)
  simp only [ModMulConfig.idealGate, Frame.gfoot, Finset.mem_insert, List.mem_toFinset]
  rintro (rfl | hd)
  · exact (not_lt_of_ge htop) (sf_layoutTop_gt RL _ (Or.inl hl.ctrl))
  · change q ∈ (configContext cfg).data.active.qubits at hd
    rw [hl.data] at hd
    exact (not_lt_of_ge htop) (sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hd))))

private theorem att_norm (hs : ScopesOK σ p) {ψ : Model.State} (hψ : AFP12.sf_Cl Model.qs (coreT σ p RL) ψ) :
    ‖att (j5Run σ p RL) ψ‖ = ‖ψ‖ :=
  sf16r2_Att_norm (qs := Model.qs) (sf_catForm σ) p (j5Run σ p RL).lay
    (sf16r2_catForm_fits σ p hs _ _) ψ (sf_Cl_mono (fun _ h => Or.inr h) hψ)

private theorem core_error_att {P : ShorLoweringPolicy} {t : ShorLoweringTree}
    (core : TreeCoreErrorStmt P t) (hP : P.Admissible) (cfg : ModMulConfig η)
    (ch : Role → FourierChoice) (hl : KickCoreLayout σ p RL (configContext cfg))
    (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext cfg) s))
    (hw : (ofTreeShaved P t).GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg)) (hc : AFP12.sf_Cl Model.qs (coreT σ p RL) ψ) :
    ‖evalLowCLM (j5AqftTreeCoreRK P t (j5Run σ p RL) (j5Classifier RL) ch (configContext cfg) hw)
        (att (j5Run σ p RL) ψ) - evalHighCLM cfg.idealGate (att (j5Run σ p RL) ψ)‖ ≤
      (kickEpsT P t σ p RL ch (configContext cfg) hw + (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext cfg) : ℝ) +
        stepErr 1600 η) * ‖att (j5Run σ p RL) ψ‖ := by
  rw [att_norm hl.scopes hc]
  have h := core hP σ p RL cfg ch hl iso fits hw ψ hψ hc
  rw [← evalG_att _ _ (ideal_off_cat hl)] at h
  exact h

/-- Only ideal branches just after the Hadamard need membership in the chosen subspace. -/
private theorem rounds_dist (c m : ℕ) (U : ℕ → Gate) (A : ℕ → LowGate) (ε : ℕ → ℝ)
    (S : Submodule ℂ Model.State) (ψ : Model.qs.State) (hn : ‖ψ‖ = 1)
    (hv : ∀ j < m, ∀ r : Record, r.length = j →
      Model.qs.eval (.H c) ((readoutRounds U c j).eval (MState.init ψ) r) ∈ S)
    (hu : ∀ j < m, ∀ φ ∈ S, ‖evalLowCLM (A j) φ - evalHighCLM (U j) φ‖ ≤ ε j * ‖φ‖) :
    ∑ w : List.Vector Bool m, |recordProb ((lowRounds A c m).eval (MState.init ψ)) w.1 -
      recordProb ((readoutRounds U c m).eval (MState.init ψ)) w.1| ≤ 2 * ∑ j ∈ Finset.range m, ε j := by
  let T := fun j => lowL (qs := Model.qs) (A j)
  let R := fun j => exactPhase (qs := Model.qs) c j
  have ht : ∀ j < m, ∀ φ, ‖T j φ‖ ≤ ‖φ‖ := fun j _ φ => (evalLow_norm (A j) φ).le
  have hr : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ, ‖R j r φ‖ ≤ ‖φ‖ :=
    fun _ _ _ _ _ => (norm_evalL_phase (qs := Model.qs) _ _ _).le
  have hd := l2_linImpl_sub_le c U T R S ε (fun _ => 0) ψ m ht hv hu
    (fun _ _ _ _ _ => by simp only [R, exactPhase, lowL_apply, sub_self, norm_zero, zero_mul, le_refl]) hr
  have hA := l2_linImpl_le c T R ψ m ht hr
  have hU := l2_readoutRounds U c ψ m
  simp only [hn, add_zero, mul_one] at hd hA hU
  rw [lowRounds_eval]
  refine (sum_abs_recordProb_sub_le m _ _).trans (mul_le_mul ?_ hd (l2_nonneg _ _) (by norm_num))
  exact (add_le_add hA hU.le).trans (by norm_num)

/-- Attachment commutes branchwise with the ideal prefix, including feed-forward and reset. -/
private theorem rounds_att (k : KRun) (U : ℕ → Gate) (c : ℕ) (ψ : Model.qs.State)
    (hc : c ∉ k.lay.cat.qubits) (j : ℕ) (hu : ∀ i < j, ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot (U i)) :
    (readoutRounds U c j).eval (MState.init (att k ψ)) =
      fun r => att k ((readoutRounds U c j).eval (MState.init ψ) r) := by
  induction j with
  | zero =>
    funext r
    simp only [readoutRounds, MGate.eval, GateSemanticsCore.eval_id, MState.init]
    split <;> simp
  | succ j ih =>
    rw [readoutRounds_succ_eval, readoutRounds_succ_eval, ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))]
    let tail : MLowGate := .seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))
    let v := (readoutRounds U c j).eval (MState.init ψ)
    have hne : ∀ q ∈ k.lay.cat.qubits, q ≠ c := fun _ h e => hc (e ▸ h)
    have hh : ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot (.H c) := by
      simpa [Frame.gfoot] using hne
    have ht : ∀ q ∈ k.lay.cat.qubits, q ∉ tail.lowSupport := by
      simpa [tail, MLowGate.lowSupport, LowGate.lowFootprint] using hne
    change tail.eval (fun r => Model.evalG (U j) (Model.evalG (.H c) (att k (v r)))) =
      fun r => att k (tail.eval (fun s => Model.evalG (U j) (Model.evalG (.H c) (v s))) r)
    simp only [evalG_att k _ hh, evalG_att k _ (hu j (Nat.lt_succ_self j))]
    exact sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay tail ht
      (fun r => Model.evalG (U j) (Model.evalG (.H c) (v r)))

private theorem valid_clean {data : Reg} {N : ℕ} {Pb : Model.qs.Basis → Prop} {T : Set ℕ}
    (h : ∀ x, Pb x → ∀ q ∈ T, RegEncoding.bit q x = false)
    {ψ : Model.qs.State} (hψ : ψ ∈ ValidSpan (qs := Model.qs) data N Pb) : AFP12.sf_Cl Model.qs T ψ := by
  unfold ValidSpan at hψ
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hx
    exact CleanClosure.ket x (h x hx)
  | zero => exact CleanClosure.zero
  | add _ _ _ _ ha hb => exact CleanClosure.add ha hb
  | smul z _ _ ha => exact CleanClosure.smul z ha

end TreeRun

set_option maxRecDepth 8192 in
/-- The measured loop uses the attached image of the valid span on each ideal branch. -/
theorem j5AqftTreeK_measured_of (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (core : TreeCoreErrorStmt P t) : J5AqftTreeKickMeasuredStmt P t := by
  intro hP σ p RL a N m data c Pb hN hNd ha hc hPc hPd clean ψ hψ hn η cfgOf ch hl iso fits hw hcfg hz
  let k := j5Run σ p RL
  let U := schedule a N m data c
  let A := fun j => j5AqftTreeCoreRK P t k (j5Classifier RL) ch (configContext (cfgOf j)) (hw j)
  let ε := fun j => kickEpsT P t σ p RL ch (configContext (cfgOf j)) (hw j) +
    (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext (cfgOf j)) : ℝ) + stepErr 1600 η
  let S := ValidSpan (qs := Model.qs) data N Pb
  have hi : ∀ j < m, (cfgOf j).idealGate = U j := by
    intro j hj
    obtain ⟨hc', hN', hd', hctrl⟩ := hcfg j hj
    rw [ModMulConfig.idealGate, hc', hN', hd', hctrl]
    rfl
  have hS : ψ ∈ S := by
    refine Submodule.span_mono ?_ hψ
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hn' : ‖att k ψ‖ = 1 := (TreeRun.att_norm (hl 0).scopes (TreeRun.valid_clean clean hS)).trans hn
  refine TreeRun.rounds_dist c m U A ε (S.map (att k)) (att k ψ) hn' ?_ ?_
  · intro j hj r _
    have hoff : ∀ i < m, ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot (U i) := by
      intro i hi'
      rw [← hi i hi']
      exact TreeRun.ideal_off_cat (hl i)
    have hcat : c ∉ k.lay.cat.qubits := fun h => hoff j hj c h (by simp [U, schedule, Frame.gfoot])
    have hh : ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot (.H c) := by
      intro q hq
      exact fun h => hcat (Finset.mem_singleton.mp h ▸ hq)
    rw [TreeRun.rounds_att k U c ψ hcat j (fun i h => hoff i (h.trans hj))]
    refine ⟨_, H_mem_validSpan c data N Pb hc hPc _
      (inRangeOn_semiclassicalIdeal_rounds a N m data c Pb hN hNd ha hc hPd ψ hψ j r), ?_⟩
    exact (TreeRun.evalG_att k _ hh _).symm
  · rintro j hj _ ⟨w, hwS, rfl⟩
    have hcode : w ∈ coreInputCode (configContext (cfgOf j)) := by
      apply validSpan_le_coreInput (cfgOf j) (hz j hj)
      change w ∈ ValidSpan (qs := Model.qs) (cfgOf j).env.data.active (cfgOf j).env.N Pb
      rw [(hcfg j hj).2.2.1, (hcfg j hj).2.1]
      exact hwS
    rw [← hi j hj]
    have h := TreeRun.core_error_att (σ := σ) (p := p) (RL := RL) (η := η) core hP (cfgOf j) ch
      (hl j) (iso j) (fits j) (hw j) w hcode (TreeRun.valid_clean (data := data) (N := N) clean hwS)
    exact h

set_option maxRecDepth 8192 in
/-- The ideal coherent steps preserve the attached image by locality and invariance of `S`. -/
theorem j5AqftTreeK_coherent_of (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (core : TreeCoreErrorStmt P t) : J5AqftTreeKickCoherentStmt P t := by
  intro hP σ p RL η S cfgOf ch hl iso fits hw I ctrls e hI hcode hinv hclean ψ hψ
  let k := j5Run σ p RL
  let A := fun n c => j5AqftTreeCoreRK P t k (j5Classifier RL) ch (configContext (cfgOf n c)) (hw n c)
  let ε := fun n c => kickEpsT P t σ p RL ch (configContext (cfgOf n c)) (hw n c) +
    (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext (cfgOf n c)) : ℝ) + stepErr 1600 η
  have bound := lowSteps_dist_le (S.map (att k)) A I (fun n => ε n (ctrls.getD (n - e) 0)) ctrls e
    (fun i φ hφ => ?_) (fun i φ hφ => ?_) (att k ψ) ⟨ψ, hψ, rfl⟩
  · have hn : ‖att k ψ‖ = ‖ψ‖ := TreeRun.att_norm (hl 0 0).scopes (hclean ψ hψ)
    simp only [Nat.add_sub_cancel_left, hn] at bound
    exact bound
  · obtain ⟨w, hwS, rfl⟩ := hφ
    rw [← hI i, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ i.2]
    have h := TreeRun.core_error_att (σ := σ) (p := p) (RL := RL) (η := η) core hP
      (cfgOf (e + i.val) (ctrls.get i)) ch
      (hl _ _) (iso _ _) (fits _ _) (hw _ _) w (hcode i hwS) (hclean w hwS)
    exact h
  · obtain ⟨w, hwS, rfl⟩ := hφ
    refine ⟨_, hinv i w hwS, ?_⟩
    rw [← hI i]
    exact (TreeRun.evalG_att k _ (TreeRun.ideal_off_cat (hl _ _)) w).symm

/-- Tree D4: measured and coherent bounds with just the tree core estimate as premise. -/
theorem j5AqftTreeK_run : J5AqftTreeKickRunStmt := fun P t core =>
  ⟨j5AqftTreeK_measured_of P t core, j5AqftTreeK_coherent_of P t core⟩

/-- D1 suffices for both runs via the tree D0/D2/Dc/D3 assembly. -/
theorem j5AqftTreeK_run_of_pieces (h1 : TreePiecesStmt) (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    J5AqftTreeKickMeasuredStmt P t ∧ J5AqftTreeKickCoherentStmt P t :=
  j5AqftTreeK_run P t (j5AqftTreeK_core_error_of_pieces h1 P t)

end Hybrid.J5Aqft.KickCert
