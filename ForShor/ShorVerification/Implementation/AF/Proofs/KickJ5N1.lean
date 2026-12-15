import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5NodesHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# J5 kick certificate nodes: the site and twiddle leaf errors (package P-AF16n1, promoted; `sf_runs/P-AF16n1/run1`)

`sf_leaf_site_error : sf16r2_leaf_site_error_Stmt`, `sf_twiddle_leaf_error : sf16r2_twiddle_leaf_error_Stmt` (2 of 3;
the run was cut before `KTrA_qft`). Run declarations verbatim; no `sorry`.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section SFHelpers

set_option linter.unusedSectionVars false

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- N1 (ket). `Att` of a ket is `S0`-clean when `S0` avoids the catalyst register; no `LayoutFits`. -/
theorem sf_Att_ket_span0 (f : Form) (p : KParams) (lay : KLayout) (S0 : Set ℕ)
    (hS0 : ∀ q ∈ S0, q ∉ lay.cat.qubits) (b : qs.Basis) (hb : ∀ q ∈ S0, RegEncoding.bit q b = false) :
    AFP12.sf_Cl qs S0 (sf16r2_Att qs f p lay (qs.ket b)) := by
  have hk : ∀ k : ℕ, CleanClosure (AFP12.sf_P0 qs S0)
      (LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) (qs.ket b)) := by
    intro k
    unfold sf16r2_xStr
    rw [sf16r2_xStr_aux]
    refine CleanClosure.ket _ ?_
    intro q hq
    rw [Readout.bit_flipBits_of_not_mem, hb q hq]
    intro q' hq' e
    subst e
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hq'
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hq'
    rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hi)] at *
    exact hS0 _ hq (List.getElem_mem _)
  cases f with
  | b3 => exact CleanClosure.ket b hb
  | b2r m =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply]
    have : ∀ (s : Finset ℕ) (c : ℕ → ℂ), CleanClosure (AFP12.sf_P0 qs S0)
        (∑ k ∈ s, c k • (sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k)) (qs.ket b)) := by
      intro s c
      induction s using Finset.induction_on with
      | empty => simpa using CleanClosure.zero
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (CleanClosure.smul _ (hk a)).add ih
    exact this _ (fun k => _)
  | b2u =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply]
    have : ∀ (s : Finset ℕ) (c : ℕ → ℂ), CleanClosure (AFP12.sf_P0 qs S0)
        (∑ k ∈ s, c k • (sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k)) (qs.ket b)) := by
      intro s c
      induction s using Finset.induction_on with
      | empty => simpa using CleanClosure.zero
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (CleanClosure.smul _ (hk a)).add ih
    exact this _ (fun k => _)

/-- N1 (state). `Att` of an `S ∪ cat`-clean state is `S0`-clean for `S0 ⊆ S` off the catalyst. -/
theorem sf_Att_cl0 (f : Form) (p : KParams) (lay : KLayout) (S0 S : Set ℕ) (hsub : S0 ⊆ S)
    (hS0 : ∀ q ∈ S0, q ∉ lay.cat.qubits) (w : qs.State)
    (hw : AFP12.sf_Cl qs (S ∪ sf16r2_catSet lay) w) :
    AFP12.sf_Cl qs S0 (sf16r2_Att qs f p lay w) := by
  have key : ∀ w, CleanClosure (AFP12.sf_P0 qs (S ∪ sf16r2_catSet lay)) w →
      AFP12.sf_Cl qs S0 (sf16r2_Att qs f p lay w) := by
    intro w hw
    induction hw with
    | zero => rw [map_zero]; exact CleanClosure.zero
    | ket b hb => exact sf_Att_ket_span0 f p lay S0 hS0 b (fun q hq => hb q (Or.inl (hsub hq)))
    | add _ _ ih1 ih2 => rw [map_add]; exact ih1.add ih2
    | smul a _ ih => rw [map_smul]; exact ih.smul a
  exact key w hw

/-- N3. Two linear maps agreeing on `S0`-clean kets agree on every `S0`-clean state. -/
theorem sf_agree_of_cl (K P : qs.State →ₗ[ℂ] qs.State) (S0 : Set ℕ)
    (h : ∀ b : qs.Basis, (∀ q ∈ S0, RegEncoding.bit q b = false) → K (qs.ket b) = P (qs.ket b))
    (ψ : qs.State) (hψ : AFP12.sf_Cl qs S0 ψ) : K ψ = P ψ := by
  induction hψ with
  | zero => simp
  | ket b hb => exact h b hb
  | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  | smul a _ ih => rw [map_smul, map_smul, ih]

/-- N3 (combined). If `K = P` on `S0`-clean kets (`S0 ⊆ S`, off the catalyst), then `K (Att w) = P (Att w)`. -/
theorem sf_b3_agree_Att (K P : qs.State →ₗ[ℂ] qs.State) (cf : Form) (p : KParams) (lay : KLayout)
    (S0 S : Set ℕ) (hsub : S0 ⊆ S) (hS0 : ∀ q ∈ S0, q ∉ lay.cat.qubits)
    (h : ∀ b : qs.Basis, (∀ q ∈ S0, RegEncoding.bit q b = false) → K (qs.ket b) = P (qs.ket b))
    (w : qs.State) (hw : AFP12.sf_Cl qs (S ∪ sf16r2_catSet lay) w) :
    K (sf16r2_Att qs cf p lay w) = P (sf16r2_Att qs cf p lay w) :=
  sf_agree_of_cl K P S0 h _ (sf_Att_cl0 cf p lay S0 S hsub hS0 w hw)

/-- N2. Abstract diagonal error through `Att`: if `K`, `P` act diagonally (phases within `δ`) on each
`catState cf b` with `b` `S`- and cat-clear, then `‖K (Att cf w) - P (Att cf w)‖ ≤ δ ‖w‖`. -/
theorem sf_diag_error_Att (cf : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits cf p lay)
    (K P : qs.State →ₗ[ℂ] qs.State) (S : Set ℕ) (δ : ℝ)
    (hdiag : ∀ b : qs.Basis, (∀ q ∈ S, RegEncoding.bit q b = false) →
      (∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false) → ∃ zc wc : ℂ,
        K (catState qs cf p lay b) = zc • catState qs cf p lay b ∧
        P (catState qs cf p lay b) = wc • catState qs cf p lay b ∧ ‖zc - wc‖ ≤ δ)
    (w : qs.State) (hw : AFP12.sf_Cl qs (S ∪ sf16r2_catSet lay) w) :
    ‖K (sf16r2_Att qs cf p lay w) - P (sf16r2_Att qs cf p lay w)‖ ≤ δ * ‖w‖ := by
  let ι := {b : qs.Basis // (∀ q ∈ S, RegEncoding.bit q b = false) ∧ ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false}
  let e : ι → qs.State := fun i => catState qs cf p lay i.1
  have he : Orthonormal ℂ e := by
    have := sf_N5_catState_orthonormal (qs := qs) cf p lay hfit
    exact this.comp (fun i : ι => (⟨i.1, i.2.2⟩ : {b : qs.Basis // ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false}))
      (fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hd : ∀ i : ι, ∃ zc wc : ℂ, K (e i) = zc • e i ∧ P (e i) = wc • e i ∧ ‖zc - wc‖ ≤ δ :=
    fun i => hdiag i.1 i.2.1 i.2.2
  choose zc wc hK hPr hδ using hd
  have hspan := sf16r2_CatSpan_of_Att cf p lay hfit S w hw
  have hcl : AFP12.sf_Cl qs (sf16r2_catSet lay) w :=
    AFP12.sf_cl_mono (fun b hb q hq => hb q (Or.inr hq)) hw
  have := sf_N5_diag e he K P zc wc hK hPr δ hδ _
    (by
      refine Submodule.span_mono ?_ hspan
      rintro φ ⟨b, hbS, hbc, rfl⟩
      exact ⟨⟨b, hbS, hbc⟩, rfl⟩)
  rwa [sf16r2_Att_norm cf p lay hfit w hcl] at this

/-- N4. Form case split for a kicked site `σ s = some f`. -/
theorem sf_form_cases (σ : KScopes) (s : KScope) (f : Form) (hf : σ s = some f) (hne : f ≠ .b3) :
    (sf_catForm σ = .b2r bigMstar ∧ ∃ m, sf_relabel σ f = .b2r m) ∨
      (sf_catForm σ = .b2u ∧ sf_relabel σ f = .b2u) := by
  have hmem : s ∈ KScope.all := by cases s <;> simp [KScope.all]
  have hr : ∀ m, f = .b2r m → σ.anyB2r = true := by
    intro m hm
    unfold KScopes.anyB2r
    rw [List.any_eq_true]
    exact ⟨s, hmem, by rw [hf, hm]⟩
  cases f with
  | b3 => exact absurd rfl hne
  | b2r m =>
    left
    have := hr m rfl
    refine ⟨?_, m, ?_⟩
    · simp [sf_catForm, this]
    · simp [sf_relabel]
  | b2u =>
    by_cases h : σ.anyB2r = true
    · left
      refine ⟨by simp [sf_catForm, h], bigMstar, by simp [sf_relabel, h]⟩
    · right
      refine ⟨?_, by simp [sf_relabel, h]⟩
      have h2 : (KScope.all.any (fun s => σ s == some .b2u)) = true := by
        rw [List.any_eq_true]
        exact ⟨s, hmem, by simp [hf]⟩
      simp [sf_catForm, h, h2]

theorem sf_catState_b2r_irrel (m m' : ℕ) (p : KParams) (lay : KLayout) (b : qs.Basis) :
    catState qs (.b2r m) p lay b = catState qs (.b2r m') p lay b := rfl

theorem sf_LayoutFits_b2r_irrel (m m' : ℕ) (p : KParams) (lay : KLayout) :
    LayoutFits (.b2r m) p lay ↔ LayoutFits (.b2r m') p lay := Iff.rfl

theorem sf_Att_b2r_irrel (m m' : ℕ) (p : KParams) (lay : KLayout) :
    sf16r2_Att qs (.b2r m) p lay = sf16r2_Att qs (.b2r m') p lay := rfl


theorem sf_relabel_widths (σ : KScopes) (f : Form) (a b : ℕ) (h : B2uWidthsOK f a b) :
    B2uWidthsOK (sf_relabel σ f) a b := by
  cases f with
  | b3 => exact h
  | b2r m => exact h
  | b2u =>
    by_cases hr : σ.anyB2r = true
    · intro h'; simp [sf_relabel, hr] at h'
    · simpa [sf_relabel, hr] using h

end SFHelpers

theorem sf_leaf_site_error_proof : sf16r2_leaf_site_error_Stmt := by
  intro qs _ _ _ P hP t k hmode htF s f hf ctrl phi x z hfit hw tc htc hph hap S hS w hw'
  obtain ⟨hr1, hr2, hr3⟩ := sf_N8_relabel_same k.σ k.p k.lay tc f
    (siteOps P t (f.config k.p tc) 1 ctrl phi x z)
  have hsite : siteS P t (ofPolicyShaved P) k 1 s ctrl phi x z =
      opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    have hreal : k.real f = f.realisation k.p k.lay := by
      cases f <;> simp [KRun.real, Form.realisation, hmode]
    subst htc
    unfold siteS
    rw [hf]
    simp [siteK, KRun.tWindow, htF, hreal, sf16r2_tc]
  rw [hsite]
  have hAtt : sf16r2_AttK qs k w = sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w := rfl
  rw [hAtt]
  have hO := AF15.sf_ofReg_owned
  have hxz : Disjoint x z ∧ ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits := by
    obtain ⟨hod, hcc, -, -⟩ := hph
    refine ⟨?_, ?_⟩
    · unfold ExtReg.OwnedDisjoint at hod
      rw [hO, hO] at hod
      exact hod
    · intro c hc'
      have := hcc c hc'
      rw [hO, hO] at this
      exact ⟨this.1, this.2.1⟩
  have hapq : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ k.lay.cat.qubits := by
    intro q hq
    refine (hap q ?_).1
    rcases hq with hq | hq | hq
    · exact Or.inl (by rw [hO]; exact hq)
    · exact Or.inr (Or.inl (by rw [hO]; exact hq))
    · exact Or.inr (Or.inr (Or.inl hq))
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := hfit
    have hSd : ∀ b : qs.Basis, (∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, RegEncoding.bit q b = false) →
        sf_evalLin (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (qs.ket b) =
          sf_evalLin (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false)) (qs.ket b) := by
      intro b hb
      obtain ⟨hK, -⟩ := AF.site_diag qs P t .b3 k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit3
        (fun h => by cases h) hph hap (hb tc (Or.inl rfl)) (fun q hq => hb q (Or.inr hq))
      obtain ⟨α, hα, hcd⟩ := hK
      have hcd0 : circDist α (usingPhase ctrl phi x z b) = 0 :=
        le_antisymm (by simpa [allowance] using hcd) (abs_nonneg _)
      have hpr := sf_N10_printed_diag P hP .b3 k.p k.lay ctrl phi x z b hxz.1 hxz.2 hapq
      have heq := sf_N4_eq_of_circDist_zero _ _ hcd0
      have hα' : LowerGateClass.evalL (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (qs.ket b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • qs.ket b := hα
      have hpr' : LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false))
          (qs.ket b) = Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • qs.ket b := hpr
      show LowerGateClass.evalL (qs := qs) _ _ = LowerGateClass.evalL (qs := qs) _ _
      rw [hα', hpr', heq]
    have hsub : {q | q = tc ∨ q ∈ k.lay.car.qubits} ⊆ S := by
      rintro q (rfl | hq)
      · exact hS.1
      · exact hS.2 q hq
    have hS0 : ∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, q ∉ k.lay.cat.qubits := by
      rintro q (rfl | hq)
      · exact (hap q (Or.inr (Or.inr (Or.inr rfl)))).1
      · intro hc
        exact hfit3.2.1 hc hq
    have hag := sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay _ S hsub hS0 hSd w hw'
    have hag' : LowerGateClass.evalL (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) =
        LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false))
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) := hag
    rw [hag', sub_self, norm_zero]
    simp [allowance]
  · have key : (∀ b : qs.Basis, catState qs (sf_catForm k.σ) k.p k.lay b =
        catState qs (sf_relabel k.σ f) k.p k.lay b) ∧ LayoutFits (sf_catForm k.σ) k.p k.lay := by
      rcases sf_form_cases k.σ s f hf hb3 with ⟨hc, m, hm⟩ | ⟨hc, hm⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, (sf_LayoutFits_b2r_irrel _ _ _ _).1 hfit⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, hfit⟩
    have hph' : ProdHyps ((sf_relabel k.σ f).config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      rw [hr1]; exact hph
    refine sf_diag_error_Att (sf_catForm k.σ) k.p k.lay key.2
      (sf_evalLin (qs := qs) (opsLow (f.realisation k.p k.lay)
        (siteOps P t (f.config k.p tc) 1 ctrl phi x z)))
      (sf_evalLin (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false)))
      S (Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ)) ?_ w hw'
    intro b hbS hbc
    obtain ⟨hK, -⟩ := AF.site_diag qs P t (sf_relabel k.σ f) k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit
      (sf_relabel_widths k.σ f _ _ hw) hph' hap (hbS tc hS.1) (fun q hq => hbS q (hS.2 q hq))
    obtain ⟨α, hα, hcd⟩ := hK
    have hα' : LowerGateClass.evalL (qs := qs) (opsLow (f.realisation k.p k.lay)
        (siteOps P t (f.config k.p tc) 1 ctrl phi x z)) (catState qs (sf_relabel k.σ f) k.p k.lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs (sf_relabel k.σ f) k.p k.lay b := by
      rw [← hr1, ← hr2]; exact hα
    have hcd' : circDist α (usingPhase ctrl phi x z b) ≤
        allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
      rw [← hr3, ← hr1]; exact hcd
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I), Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · show LowerGateClass.evalL (qs := qs) _ _ = _
      rw [key.1 b]; exact hα'
    · show LowerGateClass.evalL (qs := qs) _ _ = _
      rw [key.1 b]
      exact sf_N10_printed_diag P hP _ k.p k.lay ctrl phi x z b hxz.1 hxz.2 hapq
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd'

theorem sf_leaf_site_error : sf16r2_leaf_site_error_Stmt := sf_leaf_site_error_proof

theorem sf_extToInt_congr {B : Type*} [RegEncoding B] (e : ExtReg) {b b' : B}
    (h : ∀ q ∈ e.active.qubits, RegEncoding.bit q b = RegEncoding.bit q b') :
    extToInt e b = extToInt e b' := by
  unfold extToInt ExtReg.toNat
  rw [sf_toNat_congr e.active b b' h]

theorem sf_freshZero_of_bits {B : Type*} [RegEncoding B] (r : Reg) {b : B}
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = false) : FreshZero r b := by
  unfold FreshZero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < regSize r
  · rw [← RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩]
    exact h _ (List.get_mem _ _)
  · replace hi := not_lt.mp hi
    have l1 := RegEncoding.toNat_lt_ASize r b
    have l1' : RegEncoding.toNat r b < 2 ^ i :=
      lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) hi)
    exact Nat.testBit_lt_two_pow l1'

section N6
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_N6_printed_prod_diag (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams)
    (lay : KLayout) (phi : Angle) (X Z : ExtReg) (b : qs.Basis)
    (hod : ExtReg.OwnedDisjoint X Z)
    (hap : ∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∉ lay.cat.qubits)
    (hres : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, RegEncoding.bit q b = false) :
    LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z) (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (prodPhase none phi X Z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z)) _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  have hws : (ofPolicyShaved P).WorkspaceOK X Z := by
    refine ⟨hod, ?_, ?_⟩ <;> simp [PhaseProductLowerer.ofPolicyShaved_need, AF.zeroNeed]
  have hclean : RecursiveWorkspaceCleanState qs X Z (qs.ket b') := by
    refine CleanClosure.ket b' ?_
    have hz : ∀ R : Reg, (∀ q ∈ R.qubits, RegEncoding.bit q b' = false) → FreshZero R b' :=
      fun R h => sf_freshZero_of_bits R h
    have hnot : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, RegEncoding.bit q b' = false := by
      intro q hq
      rw [hb' q (hap q (by
        rcases List.mem_append.mp hq with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr (List.mem_append_right _ h)))]
      exact hres q hq
    refine ⟨hz _ (fun q hq => hnot q ?_), hz _ (fun q hq => hnot q ?_)⟩
    · exact List.mem_append_left _ (List.mem_of_mem_take hq)
    · exact List.mem_append_right _ (List.mem_of_mem_take hq)
  rw [PhaseProductLowerer.lowerSignedPhaseProd_correct qs _ hP phi X Z _ hws hclean,
    PhaseSemantics.eval_SignedPhaseProd_ket]
  have hx : extToInt X b' = extToInt X b :=
    sf_extToInt_congr X (fun q hq => hb' q (hap q (Or.inl (List.mem_append_left _ hq))))
  have hz : extToInt Z b' = extToInt Z b :=
    sf_extToInt_congr Z (fun q hq => hb' q (hap q (Or.inr (List.mem_append_left _ hq))))
  rw [hx, hz]
  congr 2
  simp only [prodPhase, Option.all_none, ite_true, AF.sval_bits_eq_extToInt, Angle.toReal]
  push_cast
  ring

end N6


theorem sf_N7_ledger_prodS (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (phi : Angle) (X Z : ExtReg) :
    epsOf k.p (ledgerUnits (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s phi X Z)) =
      Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ) := by
  simp only [prodS, KRun.withMode, hf, lowerPhaseProductK]
  cases f <;> simp [KRun.real, allowance, sf_ledger_opsLow_silent, epsOf] <;>
    exact sf_N15_ledger_ops _ _



theorem sf_twiddle_leaf_error : sf16r2_twiddle_leaf_error_Stmt := by
  intro qs _ _ _ P hP t k hmode s f hf phi X Z hfit hw hph hap S hS w hw'
  have hreal : k.real f = f.realisation k.p k.lay := by
    cases f <;> simp [KRun.real, Form.realisation, hmode]
  have hprod : prodS P t (ofPolicyShaved P) k s phi X Z =
      opsLow (f.realisation k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) := by
    simp [prodS, hf, lowerPhaseProductK, hreal]
  rw [hprod]
  have hod : ExtReg.OwnedDisjoint X Z := hph.1
  obtain ⟨hStc, hScar, hSres⟩ := hS
  have hnc : ∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∉ k.lay.cat.qubits := fun q hq =>
    (hap q (by rcases hq with h | h
               · exact Or.inl h
               · exact Or.inr (Or.inl h))).1
  have hresO : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)
  have hAtt : sf16r2_AttK qs k = sf16r2_Att qs (sf_catForm k.σ) k.p k.lay := rfl
  rw [hAtt]
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := by simpa [sf_relabel] using hfit
    have hall : allowance .b3 k.p (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z) = 0 := by
      simp [allowance]
    rw [hall]
    suffices h : sf_evalLin (qs := qs)
        (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) =
        sf_evalLin (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z)
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) by
      change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
      rw [h]; simp
    refine sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay
      {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits ∨ q ∈ X.reserve.qubits ++ Z.reserve.qubits} S ?_ ?_ ?_ w hw'
    · rintro q (hq | h | h)
      · rw [hq]; exact hStc
      · exact hScar q h
      · exact hSres q h
    · rintro q (hq | h | h)
      · rw [hq]; exact (hap _ (Or.inr (Or.inr (Or.inr rfl)))).1
      · have := hfit3.2.1
        rw [Disjoint, List.disjoint_left] at this
        exact fun hc => this hc h
      · exact hnc q (hresO q h)
    · intro b hb
      obtain ⟨α, hα, hcd⟩ := AF.prod_diag qs P t .b3 k.p k.lay k.lay.tIdle none phi X Z b hP hfit3
        (fun h => by cases h) hph hap (hb _ (Or.inl rfl)) (fun q hq => hb q (Or.inr (Or.inl hq)))
      have hc0 : circDist α (prodPhase none phi X Z b) = 0 := by
        have h1 := AF11.SF.sf_circDist_nonneg α (prodPhase none phi X Z b)
        have h2 : circDist α (prodPhase none phi X Z b) ≤ 0 := by simpa [allowance] using hcd
        exact le_antisymm h2 h1
      have h6 := sf_N6_printed_prod_diag (qs := qs) P hP .b3 k.p k.lay phi X Z b hod hnc
        (fun q hq => hb q (Or.inr (Or.inr hq)))
      change LowerGateClass.evalL (qs := qs) _ (qs.ket b) = LowerGateClass.evalL (qs := qs) _ (qs.ket b)
      have hα' : LowerGateClass.evalL (qs := qs)
          (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (qs.ket b) = _ := hα
      have h6' : LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z)
          (qs.ket b) = _ := h6
      rw [hα', h6', sf_N4_eq_of_circDist_zero α _ hc0]
  · obtain hcases := sf_form_cases k.σ s f hf hb3
    obtain ⟨hcfg, hreal', hall⟩ := sf_N8_relabel_same k.σ k.p k.lay k.lay.tIdle f
      (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z)
    have hfc : LayoutFits (sf_catForm k.σ) k.p k.lay ∧
        ∀ b, catState qs (sf_catForm k.σ) k.p k.lay b = catState qs (sf_relabel k.σ f) k.p k.lay b := by
      rcases hcases with ⟨h1, m, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]; rfl⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]⟩
    obtain ⟨hfitcf, hcs⟩ := hfc
    have hw2 : B2uWidthsOK (sf_relabel k.σ f) X.width Z.width := by
      cases f with
      | b3 => exact absurd rfl hb3
      | b2r m => intro h; simp [sf_relabel] at h
      | b2u => intro _; exact hw rfl
    change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
    refine sf_diag_error_Att (sf_catForm k.σ) k.p k.lay hfitcf _ _ S
      (Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ))
      ?_ w hw'
    intro b hbS hbc
    obtain ⟨α, hα, hcd⟩ := AF.prod_diag qs P t (sf_relabel k.σ f) k.p k.lay k.lay.tIdle none phi X Z b hP hfit
      hw2 (by rw [hcfg]; exact hph) hap (hbS _ hStc)
      (fun q hq => hbS q (hScar q hq))
    rw [hcfg] at hα hcd
    rw [hreal'] at hα
    rw [hall] at hcd
    have h6 := sf_N6_printed_prod_diag (qs := qs) P hP (sf_catForm k.σ) k.p k.lay phi X Z b hod hnc
      (fun q hq => hbS q (hSres q hq))
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I),
      Complex.exp (((Angle.toReal (prodPhase none phi X Z b) : ℝ) : ℂ) * Complex.I), ?_, h6, ?_⟩
    · change LowerGateClass.evalL (qs := qs) _ _ = _
      rw [hcs b]; exact hα
    · refine (sf_N4_chord α _).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcd) Real.pi_pos.le



end SF16
end AF
end Shor
