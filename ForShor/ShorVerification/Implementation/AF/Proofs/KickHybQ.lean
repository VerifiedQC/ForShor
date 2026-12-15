import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybNodes
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Final

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section SF17Helpers

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf17_hyb_printed_diag (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams) (lay : KLayout)
    (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (b : qs.Basis) (hxz : Disjoint x z)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (hap : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ lay.cat.qubits) :
    LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false))
        (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  have hev := sf_evalL_lowerOps (qs := qs) P hP ctrl x z hxz hc _ (AF.callChild_okd 0 ctrl phi x z false false)
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false)))
    _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  rw [hev]
  have hx : RegEncoding.toNat x b' = RegEncoding.toNat x b :=
    sf_toNat_congr x b' b (fun q hq => hb' q (hap q (Or.inl hq)))
  have hz : RegEncoding.toNat z b' = RegEncoding.toNat z b :=
    sf_toNat_congr z b' b (fun q hq => hb' q (hap q (Or.inr (Or.inl hq))))
  have hu : ∀ R : Reg, KickForm.valOn R false (fun q => RegEncoding.bit q b) = ((RegEncoding.toNat R b : ℕ) : ℚ) := by
    intro R
    rw [sf_valOn_false, AF.uval_bits_eq_toNat]
    simp
  cases ctrl with
  | none =>
    have e1 : qs.eval (AF.opsGate (callChild 0 none phi x z false false)) (qs.ket b') =
        qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b') := rfl
    rw [e1, AF7aH.A11 qs phi x z hxz b', hx, hz]
    congr 2
    simp only [usingPhase, Option.all_none, ite_true, hu, Angle.toReal]
    push_cast
    ring
  | some c =>
    have hcb : RegEncoding.bit c b' = RegEncoding.bit c b := hb' c (hap c (Or.inr (Or.inr rfl)))
    have e1 : qs.eval (AF.opsGate (callChild 0 (some c) phi x z false false)) (qs.ket b') =
        qs.eval (Gate.CPhaseProdUsingAF c phi x z) (qs.ket b') := rfl
    rw [e1, AF7aH.A11c qs c phi x z hxz (hc c rfl).1 (hc c rfl).2 b', hcb, hx, hz]
    cases hb : RegEncoding.bit c b
    · simp [usingPhase, hb, Angle.toReal]
    · simp only [usingPhase, Option.all_some, hb, ite_true, hu, Angle.toReal]
      congr 2
      push_cast
      ring

end SF17Helpers

theorem sf_hyb_leaf_using_proof : sf_hyb_leaf_using_Stmt := by
  intro P hP k hmode hF s f hf hfit ctrl phi x z hxz hc hw tc htc hph hap Q hQ w hw'
  have hwin : sf_evalL (let g := opsLow (k.real f) (usingOps P .bands (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g) =
      sf_evalL (opsLow (k.real f) (usingOps P .bands (f.config k.p tc) ctrl phi x z)) := by
    show sf_evalL (if ctrl.isSome then k.tWindow _ else _) = _
    split_ifs
    · exact sf_evalL_tWindow k _
    · rfl
  rw [hwin]
  have hreal : k.real f = f.realisation k.p k.lay := by
    cases f <;> simp [KRun.real, Form.realisation, hmode]
  rw [hreal]
  obtain ⟨hr1, hr2, hr3⟩ := sf_N8_relabel_same k.σ k.p k.lay tc f
    (usingOps P .bands (f.config k.p tc) ctrl phi x z)
  have hAtt : sf16r2_AttK Model.qs k w = sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w := rfl
  rw [hAtt]
  have hO := AF15.sf_ofReg_owned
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
    have hSd : ∀ b : Model.qs.Basis, (∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, RegEncoding.bit q b = false) →
        sf_evalLin (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P .bands (Form.b3.config k.p tc) ctrl phi x z)) (Model.qs.ket b) =
          sf_evalLin (qs := Model.qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false)) (Model.qs.ket b) := by
      intro b hb
      obtain ⟨-, hK⟩ := AF.site_diag Model.qs P .bands .b3 k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit3
        (fun h => by cases h) hph hap (hb tc (Or.inl rfl)) (fun q hq => hb q (Or.inr hq))
      obtain ⟨α, hα, hcd⟩ := hK
      have hcd0 : circDist α (usingPhase ctrl phi x z b) = 0 :=
        le_antisymm (by simpa [allowance] using hcd) (abs_nonneg _)
      have hpr := sf17_hyb_printed_diag (qs := Model.qs) P hP .b3 k.p k.lay ctrl phi x z b hxz hc hapq
      have heq := sf_N4_eq_of_circDist_zero _ _ hcd0
      have hα' : LowerGateClass.evalL (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P .bands (Form.b3.config k.p tc) ctrl phi x z)) (Model.qs.ket b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • Model.qs.ket b := hα
      have hpr' : LowerGateClass.evalL (qs := Model.qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false))
          (Model.qs.ket b) = Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • Model.qs.ket b := hpr
      show LowerGateClass.evalL (qs := Model.qs) _ _ = LowerGateClass.evalL (qs := Model.qs) _ _
      rw [hα', hpr', heq]
    have hsub : {q | q = tc ∨ q ∈ k.lay.car.qubits} ⊆ Q := by
      rintro q (rfl | hq)
      · exact hQ.1
      · exact hQ.2 q hq
    have hS0 : ∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, q ∉ k.lay.cat.qubits := by
      rintro q (rfl | hq)
      · exact (hap q (Or.inr (Or.inr (Or.inr rfl)))).1
      · intro hc
        exact hfit3.2.1 hc hq
    have hag := sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay _ Q hsub hS0 hSd w hw'
    have hag' : LowerGateClass.evalL (qs := Model.qs) (opsLow (Form.b3.realisation k.p k.lay)
            (usingOps P .bands (Form.b3.config k.p tc) ctrl phi x z)) (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w) =
        LowerGateClass.evalL (qs := Model.qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false))
          (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w) := hag
    show ‖LowerGateClass.evalL (qs := Model.qs) _ _ - LowerGateClass.evalL (qs := Model.qs) _ _‖ ≤ _
    rw [hag', sub_self, norm_zero]
    simp [allowance]
  · have key : (∀ b : Model.qs.Basis, catState Model.qs (sf_catForm k.σ) k.p k.lay b =
        catState Model.qs (sf_relabel k.σ f) k.p k.lay b) ∧ LayoutFits (sf_catForm k.σ) k.p k.lay := by
      rcases sf_form_cases k.σ s f hf hb3 with ⟨hc, m, hm⟩ | ⟨hc, hm⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, (sf_LayoutFits_b2r_irrel _ _ _ _).1 hfit⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, hfit⟩
    have hph' : ProdHyps ((sf_relabel k.σ f).config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      rw [hr1]; exact hph
    have hmain := sf_diag_error_Att (qs := Model.qs) (sf_catForm k.σ) k.p k.lay key.2
      (sf_evalLin (qs := Model.qs) (opsLow (f.realisation k.p k.lay)
        (usingOps P .bands (f.config k.p tc) ctrl phi x z)))
      (sf_evalLin (qs := Model.qs) (lowerOps (ofPolicyShaved P) (callChild 0 ctrl phi x z false false)))
      Q (Real.pi * ((allowance f k.p (usingOps P .bands (f.config k.p tc) ctrl phi x z) : ℚ) : ℝ)) ?_ w hw'
    · exact hmain
    intro b hbS hbc
    obtain ⟨-, hK⟩ := AF.site_diag Model.qs P .bands (sf_relabel k.σ f) k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit
      (sf_relabel_widths k.σ f _ _ hw) hph' hap (hbS tc hQ.1) (fun q hq => hbS q (hQ.2 q hq))
    obtain ⟨α, hα, hcd⟩ := hK
    have hα' : LowerGateClass.evalL (qs := Model.qs) (opsLow (f.realisation k.p k.lay)
        (usingOps P .bands (f.config k.p tc) ctrl phi x z)) (catState Model.qs (sf_relabel k.σ f) k.p k.lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState Model.qs (sf_relabel k.σ f) k.p k.lay b := by
      rw [← hr1, ← hr2]; exact hα
    have hcd' : circDist α (usingPhase ctrl phi x z b) ≤
        allowance f k.p (usingOps P .bands (f.config k.p tc) ctrl phi x z) := by
      rw [← hr3, ← hr1]; exact hcd
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I), Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · show LowerGateClass.evalL (qs := Model.qs) _ _ = _
      rw [key.1 b]; exact hα'
    · show LowerGateClass.evalL (qs := Model.qs) _ _ = _
      rw [key.1 b]
      exact sf17_hyb_printed_diag (qs := Model.qs) P hP _ k.p k.lay ctrl phi x z b hxz hc hapq
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd'



/-- `sf_Good` without the two `regSize < 2^20` conjuncts. -/
def sf17_Good (B : ℕ) (k : KRun) (s : KScope) (x z : Reg) : Prop :=
  Disjoint x z ∧ (∀ q ∈ x.qubits, q < B) ∧ (∀ q ∈ z.qubits, q < B) ∧
  ∀ f, k.σ s = some f →
    B2uWidthsOK f x.width z.width ∧
    ProdHyps (f.config k.p k.lay.tIdle) none (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    ApartT k.lay k.lay.tIdle none (ExtReg.ofReg x) (ExtReg.ofReg z)

/-- Corrected `sf_HKPL_mid_Stmt` (extra hypothesis `B ≤ sentinel`). -/
abbrev sf17_mid_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (_hBs : B ≤ sentinel) (k : KRun) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (x z : Reg) (θ : Angle)
    (_hG : sf17_Good B k s x z) (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (middleK P .bands (ofPolicyShaved P) k s x z θ) (Hybrid.AFProvider.afMiddle (ofPolicyShaved P) x z θ)
      (middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s x z θ)

/-- Corrected `sf_HKPL_root_Stmt` (extra hypotheses `B ≤ sentinel`, `t = tIdle`). -/
abbrev sf17_root_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (B : ℕ) (_hBs : B ≤ sentinel) (k : KRun)
    (_hT : k.lay.t = k.lay.tIdle) (_hmode : k.mode = .gadget)
    (_hF : k.lay.tFresh = true) (s : KScope)
    (_hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (_hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (_hG : sf17_Good B k s x z) (_hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q),
    sf_HKPL k Q (rootK P .bands (ofPolicyShaved P) k s ctrl phi x z)
      (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c phi x z)
      (rootK P .bands (ofPolicyShaved P) (k.withMode .ledger) s ctrl phi x z)


/-!
# The hybrid kick certificates' nodes (package P-AF16hq, promoted; `sf_runs/P-AF16hq/run1`, 7/7 in corrected form)

Four node statements of `KickHybNodes.lean` are **false as frozen**, and the run proves corrected forms:
* `HKPL_mid` needs `B ≤ sentinel` (`sf17_mid_Stmt`);
* `HKPL_root` needs `B ≤ sentinel` and `t = tIdle` (`sf17_root_Stmt`);
* `HKPL_core` needs `Q ≥ layoutTop` (`sf17_core2_Stmt`);
* `HKPL_qftExp`'s footprint conjunct is false (`Q ⊇ x.reserve` is the QFT's workspace; witness `a = 2, N = 3, m = 2`); the
  bound-only `sf17_qft_HB` replaces it.
The corrected premises are discharged inside `sf_hyb_coh_dist_proof` / `sf_hyb_meas_dist_proof`, which are the frozen
`sf_hyb_coh_dist_Stmt` / `sf_hyb_meas_dist_Stmt` **verbatim** (every hybrid instance). `sf_hyb_leaf_using_proof` likewise.
Run declarations verbatim; no `sorry`.
-/

/-- Every qubit of the gate lies below `B`. -/
def sf17_Ok (B : ℕ) (g : LowGate) : Prop := ∀ q ∈ g.lowFootprint, q < B

theorem sf17_Ok_seq (B : ℕ) (a b : LowGate) : sf17_Ok B (LowGate.seq a b) ↔ sf17_Ok B a ∧ sf17_Ok B b := by
  unfold sf17_Ok
  simp only [LowGate.lowFootprint, Finset.mem_union]
  constructor
  · intro h; exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  · rintro ⟨h1, h2⟩ q (hq | hq)
    · exact h1 q hq
    · exact h2 q hq

theorem sf17_Ok_adj (B : ℕ) (a : LowGate) : sf17_Ok B (LowGate.adj a) ↔ sf17_Ok B a := by
  unfold sf17_Ok
  simp only [LowGate.lowFootprint]

/-- The environment: `Q ∪ cat` sits at or above `B`, and `B` is below the sentinel. -/
def sf17_Env (k : KRun) (Q : Set ℕ) (B : ℕ) : Prop :=
  (∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) ∧ B ≤ sentinel

theorem sf17_shared {k : KRun} {Q : Set ℕ} {B : ℕ} (E : sf17_Env k Q B) {g : LowGate} (hg : sf17_Ok B g) :
    sf_HKPL k Q g g g :=
  sf_HKPL_of_eq k Q g g (sf16r2_ledger_eq_zero g (fun h => by have := hg _ h; have := E.2; omega))
    (fun q hq h => by have := hg q h; have := E.1 q hq; omega)

section Constructs
variable {k : KRun} {Q : Set ℕ} {B : ℕ}

theorem sf17_seq3 {K₁ P₁ L₁ K₂ P₂ L₂ K₃ P₃ L₃ : LowGate}
    (h₁ : sf_HKPL k Q K₁ P₁ L₁) (h₂ : sf_HKPL k Q K₂ P₂ L₂) (h₃ : sf_HKPL k Q K₃ P₃ L₃) :
    sf_HKPL k Q (LowGate.seq K₁ (LowGate.seq K₂ K₃)) (LowGate.seq P₁ (LowGate.seq P₂ P₃))
      (LowGate.seq L₁ (LowGate.seq L₂ L₃)) :=
  sf_HKPL_seq k Q _ _ _ _ _ _ h₁ (sf_HKPL_seq k Q _ _ _ _ _ _ h₂ h₃)

theorem sf17_load₂ (E : sf17_Env k Q B) {F F' FL : QFTSlot} {r r' rL : LowGate} {z : Reg}
    (hF : sf_HKPL k Q (F z) (F' z) (FL z)) (hr : sf_HKPL k Q r r' rL)
    (hO : sf17_Ok B (load₂ F' r' z)) :
    sf_HKPL k Q (load₂ F r z) (load₂ F' r' z) (load₂ FL rL z) := by
  unfold load₂ at hO ⊢
  rw [sf17_Ok_seq] at hO
  exact sf17_seq3 (sf17_shared E hO.1) hr (sf_HKPL_adj k Q _ _ _ hF)

theorem sf17_subtract₂ {F F' FL : QFTSlot} {r r' rL : LowGate} {z : Reg}
    (hF : sf_HKPL k Q (F z) (F' z) (FL z)) (hr : sf_HKPL k Q r r' rL) :
    sf_HKPL k Q (subtract₂ F r z) (subtract₂ F' r' z) (subtract₂ FL rL z) := by
  unfold subtract₂
  exact sf17_seq3 hF hr (sf_HKPL_adj k Q _ _ _ hF)

theorem sf17_fourierTranslate {F F' FL U U' UL : LowGate}
    (hF : sf_HKPL k Q F F' FL) (hG : sf_HKPL k Q U U' UL) :
    sf_HKPL k Q (fourierTranslate F U) (fourierTranslate F' U') (fourierTranslate FL UL) := by
  unfold fourierTranslate
  exact sf17_seq3 hF hG (sf_HKPL_adj k Q _ _ _ hF)

theorem sf17_computeCopyUncompute {C C' CL Y Y' YL : LowGate}
    (hC : sf_HKPL k Q C C' CL) (hY : sf_HKPL k Q Y Y' YL) :
    sf_HKPL k Q (computeCopyUncompute C Y) (computeCopyUncompute C' Y') (computeCopyUncompute CL YL) := by
  unfold computeCopyUncompute
  exact sf17_seq3 hC hY (sf_HKPL_adj k Q _ _ _ hC)

theorem sf17_splitActions {F F' FL a a' aL b b' bL c c' cL : LowGate}
    (hF : sf_HKPL k Q F F' FL) (ha : sf_HKPL k Q a a' aL) (hb : sf_HKPL k Q b b' bL)
    (hc : sf_HKPL k Q c c' cL) :
    sf_HKPL k Q (splitActions F a b c) (splitActions F' a' b' c') (splitActions FL aL bL cL) := by
  unfold splitActions
  exact sf_HKPL_seq k Q _ _ _ _ _ _ hF (sf17_seq3 ha hb (sf_HKPL_seq k Q _ _ _ _ _ _ hc (sf_HKPL_adj k Q _ _ _ hF)))

theorem sf17_fourierMulG {Fa Fa' FaL F1 F1' F1L : LowGate}
    (ha : sf_HKPL k Q Fa Fa' FaL) (h1 : sf_HKPL k Q F1 F1' F1L) :
    sf_HKPL k Q (fourierMulG Fa F1) (fourierMulG Fa' F1') (fourierMulG FaL F1L) := by
  unfold fourierMulG
  exact sf_HKPL_seq k Q _ _ _ _ _ _ ha (sf_HKPL_adj k Q _ _ _ h1)

/-- A middle-slot triple holds at the operand pair `(x, z)` for every angle. -/
def sf17_SiteR (k : KRun) (Q : Set ℕ) (Mk Mp Ml : Middle) (x z : Reg) : Prop :=
  ∀ θ, sf_HKPL k Q (Mk x z θ) (Mp x z θ) (Ml x z θ)

theorem sf17_splitTransferG {Mk Mp Ml : Middle} {a : ℤ} {x z : Reg}
    {Fz Fz' FzL Fa Fa' FaL F1 F1' F1L : LowGate}
    (hs : sf17_SiteR k Q Mk Mp Ml x z)
    (hFz : sf_HKPL k Q Fz Fz' FzL) (hFa : sf_HKPL k Q Fa Fa' FaL) (hF1 : sf_HKPL k Q F1 F1' F1L) :
    sf_HKPL k Q (splitTransferG Mk a x z Fz Fa F1) (splitTransferG Mp a x z Fz' Fa' F1')
      (splitTransferG Ml a x z FzL FaL F1L) := by
  unfold splitTransferG
  exact sf17_splitActions hFz (hs _) (sf17_fourierMulG hFa hF1) (hs _)

theorem sf17_splitTransferRegionG {Mk Mp Ml : Middle} {a : ℤ} {x high z : Reg}
    {Fz Fz' FzL Fa Fa' FaL F1 F1' F1L : LowGate}
    (hs1 : sf17_SiteR k Q Mk Mp Ml high z) (hs : sf17_SiteR k Q Mk Mp Ml x z)
    (hFz : sf_HKPL k Q Fz Fz' FzL) (hFa : sf_HKPL k Q Fa Fa' FaL) (hF1 : sf_HKPL k Q F1 F1' F1L) :
    sf_HKPL k Q (splitTransferRegionG Mk a x high z Fz Fa F1) (splitTransferRegionG Mp a x high z Fz' Fa' F1')
      (splitTransferRegionG Ml a x high z FzL FaL F1L) := by
  unfold splitTransferRegionG
  exact sf17_splitActions hFz (sf_HKPL_seq k Q _ _ _ _ _ _ (hs1 _) (hs _)) (sf17_fourierMulG hFa hF1) (hs _)

theorem sf17_splitTransferWithHighG {Mk Mp Ml : Middle} {a : ℤ} {x high z : Reg}
    {Fz Fz' FzL Fa Fa' FaL F1 F1' F1L : LowGate}
    (hs1 : sf17_SiteR k Q Mk Mp Ml high z) (hs : sf17_SiteR k Q Mk Mp Ml x z)
    (hFz : sf_HKPL k Q Fz Fz' FzL) (hFa : sf_HKPL k Q Fa Fa' FaL) (hF1 : sf_HKPL k Q F1 F1' F1L) :
    sf_HKPL k Q (splitTransferWithHighG Mk a x high z Fz Fa F1) (splitTransferWithHighG Mp a x high z Fz' Fa' F1')
      (splitTransferWithHighG Ml a x high z FzL FaL F1L) := by
  unfold splitTransferWithHighG
  by_cases h : regSize high = 0
  · simp only [h, ite_true]
    exact sf17_splitTransferG hs hFz hFa hF1
  · simp only [h, ite_false]
    exact sf17_splitTransferRegionG hs1 hs hFz hFa hF1

theorem sf17_streamedComparatorG (E : sf17_Env k Q B) {Mk Mp Ml : Middle} {l : Hybrid.Layout} {M : ℕ}
    {Fz Fz' FzL Fa Fa' FaL F1 F1' F1L : LowGate}
    (hs1 : sf17_SiteR k Q Mk Mp Ml l.highWork l.accum) (hs : sf17_SiteR k Q Mk Mp Ml l.lowWork l.accum)
    (hFz : sf_HKPL k Q Fz Fz' FzL) (hFa : sf_HKPL k Q Fa Fa' FaL) (hF1 : sf_HKPL k Q F1 F1' F1L)
    (hO : sf17_Ok B (maskedCopy l)) :
    sf_HKPL k Q (streamedComparatorG Mk l M Fz Fa F1) (streamedComparatorG Mp l M Fz' Fa' F1')
      (streamedComparatorG Ml l M FzL FaL F1L) := by
  unfold streamedComparatorG streamBodyG
  have hm := sf17_shared E hO
  exact sf_HKPL_seq k Q _ _ _ _ _ _ hm
    (sf17_computeCopyUncompute (sf17_splitTransferWithHighG hs1 hs hFz hFa hF1) hm)

theorem sf17_scaledTranslationG {Mk Mp Ml : Middle} {a : ℤ} {source accum : Reg} {F F' FL : LowGate}
    (hs : sf17_SiteR k Q Mk Mp Ml source accum) (hF : sf_HKPL k Q F F' FL) :
    sf_HKPL k Q (scaledTranslationG Mk a source accum F) (scaledTranslationG Mp a source accum F')
      (scaledTranslationG Ml a source accum FL) := by
  unfold scaledTranslationG
  exact sf17_fourierTranslate hF (hs _)

theorem sf17_constantTranslationG (E : sf17_Env k Q B) {r : Reg} {c : ℤ} {F F' FL : LowGate}
    (hF : sf_HKPL k Q F F' FL) (hO : sf17_Ok B (phaseGradient r c)) :
    sf_HKPL k Q (constantTranslationG r c F) (constantTranslationG r c F')
      (constantTranslationG r c FL) := by
  unfold constantTranslationG
  exact sf17_fourierTranslate hF (sf17_shared E hO)

theorem sf17_comparisonG (E : sf17_Env k Q B) {data : Reg} {helper flag : ℕ}
    (layout : Hybrid.Step3.Layout data helper flag) {N : ℕ} {Fw Fw' FwL : LowGate}
    (hF : sf_HKPL k Q Fw Fw' FwL)
    (hO : sf17_Ok B (Step3.comparisonG layout N Fw')) :
    sf_HKPL k Q (Step3.comparisonG layout N Fw) (Step3.comparisonG layout N Fw')
      (Step3.comparisonG layout N FwL) := by
  have hO' := hO
  unfold Step3.comparisonG at hO'
  simp only [sf17_Ok_seq, sf17_Ok_adj, computeCopyUncompute, constantTranslationG, fourierTranslate] at hO'
  obtain ⟨⟨hC, ⟨-, hG, -⟩, -⟩, hX⟩ := hO'
  unfold Step3.comparisonG
  dsimp only
  exact sf_HKPL_seq k Q _ _ _ _ _ _
    (sf_HKPL_seq k Q _ _ _ _ _ _ (sf17_shared E hC)
      (sf17_computeCopyUncompute (sf17_constantTranslationG E hF hG) (sf17_shared E hC)))
    (sf17_shared E hX)

theorem sf17_step3G (E : sf17_Env k Q B) {Mk Mp Ml : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Hybrid.Step3.Layout data helper flag) {N : ℕ} {Fw Fw' FwL Fd Fd' FdL : LowGate}
    (hs : sf17_SiteR k Q Mk Mp Ml (qubitReg flag) data)
    (hFw : sf_HKPL k Q Fw Fw' FwL) (hFd : sf_HKPL k Q Fd Fd' FdL)
    (hO : sf17_Ok B (Step3.step3G Mp layout N Fw' Fd')) :
    sf_HKPL k Q (Step3.step3G Mk layout N Fw Fd) (Step3.step3G Mp layout N Fw' Fd')
      (Step3.step3G Ml layout N FwL FdL) := by
  have hO' := hO
  unfold Step3.step3G at hO'
  rw [sf17_Ok_seq] at hO'
  unfold Step3.step3G
  exact sf_HKPL_seq k Q _ _ _ _ _ _ (sf17_comparisonG E layout hFw hO'.1) (sf17_scaledTranslationG hs hFd)

theorem sf17_coreFor (E : sf17_Env k Q B) {S S' SL : SiteProvider} {ctx : ArithmeticAQFT.ArithmeticContext}
    {s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag}
    (h1 : sf_HKPL k Q (S.qft1 ctx.work.active) (S'.qft1 ctx.work.active) (SL.qft1 ctx.work.active))
    (hload : sf_HKPL k Q S.load S'.load SL.load)
    (h2 : sf_HKPL k Q (S.qft2 (ctx.data.grow 1).active) (S'.qft2 (ctx.data.grow 1).active)
      (SL.qft2 (ctx.data.grow 1).active))
    (hsub : sf_HKPL k Q S.subtract S'.subtract SL.subtract)
    (hw : sf_HKPL k Q (S.cmpWide (Step3.wide s)) (S'.cmpWide (Step3.wide s)) (SL.cmpWide (Step3.wide s)))
    (hc : sf_HKPL k Q (S.cmpCarry (ctx.data.grow 1).active) (S'.cmpCarry (ctx.data.grow 1).active)
      (SL.cmpCarry (ctx.data.grow 1).active))
    (hs3 : sf17_SiteR k Q S.site3 S'.site3 SL.site3 (qubitReg ctx.flag) (ctx.data.grow 1).active)
    (ha : sf_HKPL k Q (S.cmpAccum (coreLayout ctx).accum) (S'.cmpAccum (coreLayout ctx).accum)
      (SL.cmpAccum (coreLayout ctx).accum))
    (hsc : sf_HKPL k Q (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
      (S'.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
      (SL.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork))
    (hlow : sf_HKPL k Q (S.cmpLow (coreLayout ctx).lowWork) (S'.cmpLow (coreLayout ctx).lowWork)
      (SL.cmpLow (coreLayout ctx).lowWork))
    (hs4h : sf17_SiteR k Q S.site4 S'.site4 SL.site4 (coreLayout ctx).highWork (coreLayout ctx).accum)
    (hs4l : sf17_SiteR k Q S.site4 S'.site4 SL.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum)
    (h5 : sf_HKPL k Q (S.qft5 ctx.work.active) (S'.qft5 ctx.work.active) (SL.qft5 ctx.work.active))
    (hunload : sf_HKPL k Q S.unload S'.unload SL.unload)
    (hO : sf17_Ok B (S'.coreFor ctx s)) :
    sf_HKPL k Q (S.coreFor ctx s) (S'.coreFor ctx s) (SL.coreFor ctx s) := by
  unfold SiteProvider.coreFor at hO ⊢
  simp only [sf17_Ok_seq] at hO
  obtain ⟨hOa, hOb, hOc, hOd, hOe⟩ := hO
  rw [sf17_Ok_adj] at hOe
  refine sf_HKPL_seq k Q _ _ _ _ _ _ (sf17_load₂ E h1 hload hOa) ?_
  refine sf_HKPL_seq k Q _ _ _ _ _ _ (sf17_subtract₂ h2 hsub) ?_
  refine sf_HKPL_seq k Q _ _ _ _ _ _ (sf17_step3G E s hs3 hw hc hOc) ?_
  refine sf_HKPL_seq k Q _ _ _ _ _ _ ?_ (sf_HKPL_adj k Q _ _ _ (sf17_load₂ E h5 hunload hOe))
  have hOd' := hOd
  unfold SiteProvider.stage4 streamedComparatorG at hOd'
  simp only [sf17_Ok_seq] at hOd'
  exact sf17_streamedComparatorG E hs4h hs4l ha hsc hlow hOd'.1

end Constructs

/-! ### Registers of the core context -/

/-- A register inside `[0,B)` and of width below `bigMstar`. -/
def sf17_RegOk (B : ℕ) (r : Reg) : Prop := (∀ q ∈ r.qubits, q < B) ∧ regSize r < bigMstar

theorem sf17_grow_sub (e : ExtReg) {q : ℕ} (h : q ∈ (e.grow 1).active.qubits) : q ∈ e.ownedQubits := by
  simp only [ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, ExtReg.ownedQubits, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_take h)

theorem sf17_regs {ctx : ArithmeticAQFT.ArithmeticContext} {B : ℕ}
    (hdB : ∀ q ∈ ctx.data.ownedQubits, q < B) (hwB : ∀ q ∈ ctx.work.ownedQubits, q < B)
    (hsd : regSize ctx.data.active + 2 < bigMstar) (hsw : regSize ctx.work.active < bigMstar)
    (hh : step3Helper ctx ∈ ctx.work.active.qubits)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    sf17_RegOk B ctx.data.active ∧ sf17_RegOk B ctx.work.active ∧ sf17_RegOk B (ctx.data.grow 1).active ∧
    sf17_RegOk B (Step3.wide s) ∧ sf17_RegOk B (coreLayout ctx).accum ∧
    sf17_RegOk B (coreLayout ctx).lowWork ∧ sf17_RegOk B (coreLayout ctx).highWork := by
  have hdA : ∀ q ∈ ctx.data.active.qubits, q < B := fun q h =>
    hdB q (List.mem_append_left _ h)
  have hwA : ∀ q ∈ ctx.work.active.qubits, q < B := fun q h =>
    hwB q (List.mem_append_left _ h)
  have hg := sf_regSize_grow_le ctx.data
  have hgq : ∀ q ∈ (ctx.data.grow 1).active.qubits, q < B := fun q h => hdB q (sf17_grow_sub _ h)
  have hlow : ∀ q ∈ (coreLayout ctx).lowWork.qubits, q ∈ ctx.work.active.qubits := fun q h => by
    simp only [coreLayout, Reg.take] at h; exact List.mem_of_mem_take h
  have hhigh : ∀ q ∈ (coreLayout ctx).highWork.qubits, q ∈ ctx.work.active.qubits := fun q h => by
    simp only [coreLayout, Reg.drop] at h; exact List.mem_of_mem_drop h
  have hlowS : regSize (coreLayout ctx).lowWork ≤ regSize ctx.work.active := by
    simp only [coreLayout, regSize, Reg.width, Reg.take, List.length_take]; omega
  have hhighS : regSize (coreLayout ctx).highWork ≤ regSize ctx.work.active := by
    simp only [coreLayout, regSize, Reg.width, Reg.drop, List.length_drop]; omega
  refine ⟨⟨hdA, by omega⟩, ⟨hwA, hsw⟩, ⟨hgq, by omega⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun q h => hwA q (hlow q h), by omega⟩,
    ⟨fun q h => hwA q (hhigh q h), by omega⟩⟩
  · intro q h
    simp only [Step3.wide, Reg.append, qubitReg, Reg.singleton, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hgq q h
    · subst h; exact hwA _ hh
  · simp only [Step3.wide, regSize, Reg.width, Reg.append, qubitReg, Reg.singleton, List.length_append,
      List.length_singleton] at hg hsd ⊢
    omega
  · intro q h
    simp only [Layout.accum_qubits, coreLayout, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hdA q h
    · subst h; exact hwB _ (List.mem_append_right _ (step4Helper_mem ctx))
  · simp only [Layout.accum, regSize, Reg.width, Reg.append, qubitReg, Reg.singleton, List.length_append,
      List.length_singleton, coreLayout] at hsd ⊢
    omega


/-! ### `Good` operands -/

theorem sf17_good (B : ℕ) (k : KRun) (s : KScope) (x z : Reg) (hxz : Shor.Disjoint x z)
    (hxB : ∀ q ∈ x.qubits, q < B) (hzB : ∀ q ∈ z.qubits, q < B)
    (hxs : regSize x < bigMstar) (hzs : regSize z < bigMstar)
    (hI : B ≤ k.lay.tIdle) (hcat : ∀ q ∈ k.lay.cat.qubits, B ≤ q) (hcar : ∀ q ∈ k.lay.car.qubits, B ≤ q)
    (ht1 : k.lay.tIdle ∉ k.lay.cat.qubits) (ht2 : k.lay.tIdle ∉ k.lay.car.qubits) :
    sf17_Good B k s x z := by
  refine ⟨hxz, hxB, hzB, ?_⟩
  intro f _
  have hx0 : ∀ q ∈ (ExtReg.ofReg x).ownedQubits, q < B := by
    intro q hq; simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] at hq; exact hxB q hq
  have hz0 : ∀ q ∈ (ExtReg.ofReg z).ownedQubits, q < B := by
    intro q hq; simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] at hq; exact hzB q hq
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _
    exact ⟨hxs, hzs⟩
  · simp only [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty, List.append_nil]
    exact hxz
  · intro c hc; cases hc
  · intro h; have := hx0 _ h; have : (f.config k.p k.lay.tIdle).t = k.lay.tIdle := rfl
    omega
  · intro h; have := hz0 _ h; have : (f.config k.p k.lay.tIdle).t = k.lay.tIdle := rfl
    omega
  · intro q hq
    rcases hq with hq | hq | hq | hq
    · have := hx0 _ hq
      exact ⟨fun h => by have := hcat q h; omega, fun h => by have := hcar q h; omega⟩
    · have := hz0 _ hq
      exact ⟨fun h => by have := hcat q h; omega, fun h => by have := hcar q h; omega⟩
    · cases hq
    · subst hq; exact ⟨ht1, ht2⟩


/-- Copy of `sf_HKPL_scaledCT` with `sf17_Good` and no size premise. -/
theorem sf17_HKPL_scaledCT (B : ℕ) (k : KRun) (Q : Set ℕ) (s : KScope)
    (Mk Mp Ml : Middle)
    (hmid : ∀ x z θ, sf17_Good B k s x z → sf_HKPL k Q (Mk x z θ) (Mp x z θ) (Ml x z θ))
    (a : ℤ) (r : Reg) (hr : ∀ q ∈ r.qubits, q < B)
    (hgood : ∀ x z, (∀ q ∈ x.qubits, q ∈ r.qubits) → (∀ q ∈ z.qubits, q ∈ r.qubits) → Disjoint x z →
      sf17_Good B k s x z)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (scaledCT Mk a r) (scaledCT Mp a r) (scaledCT Ml a r) := by
  have key : ∀ n : ℕ, ∀ r : Reg, regSize r ≤ n → (∀ q ∈ r.qubits, q < B) →
      (∀ x z, (∀ q ∈ x.qubits, q ∈ r.qubits) → (∀ q ∈ z.qubits, q ∈ r.qubits) → Disjoint x z →
        sf17_Good B k s x z) →
      sf_HKPL k Q (scaledCT Mk a r) (scaledCT Mp a r) (scaledCT Ml a r) := by
    intro n
    induction n with
    | zero =>
      intro r hr hrB _
      have h0 : regSize r = 0 := by omega
      have e : ∀ m : Middle, scaledCT m a r = .id := fun m => by rw [scaledCT]; simp [h0]
      rw [e Mk, e Mp, e Ml]
      exact sf_HKPL_of_eq k Q _ _ rfl (by simp [LowGate.lowFootprint])
    | succ n ih =>
      intro r hr hrB hg
      by_cases hle : regSize r ≤ 1
      · by_cases h1 : regSize r = 1
        · have e : ∀ m : Middle, scaledCT m a r = .H (r.lowQubit (by omega)) :=
            fun m => by rw [scaledCT]; simp [h1]
          rw [e Mk, e Mp, e Ml]
          have hq : r.lowQubit (by omega) ∈ r.qubits := List.get_mem _ _
          refine sf_HKPL_of_eq k Q _ _ rfl ?_
          intro q hq' hf
          simp only [LowGate.lowFootprint, Finset.mem_singleton] at hf
          subst hf
          have := hB _ hq'
          have := hrB _ hq
          omega
        · have h0 : regSize r = 0 := by omega
          have e : ∀ m : Middle, scaledCT m a r = .id := fun m => by rw [scaledCT]; simp [h0]
          rw [e Mk, e Mp, e Ml]
          exact sf_HKPL_of_eq k Q _ _ rfl (by simp [LowGate.lowFootprint])
      · have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
        have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
        have lsub : ∀ q ∈ (leftReg r).qubits, q ∈ r.qubits := fun q h => by
          simp [leftReg, splitLeft, Reg.take] at h; exact List.mem_of_mem_take h
        have rsub : ∀ q ∈ (rightReg r).qubits, q ∈ r.qubits := fun q h => by
          simp [rightReg, splitRight, Reg.drop] at h; exact List.mem_of_mem_drop h
        have hdis : Shor.Disjoint (leftReg r) (rightReg r) := by
          exact List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)
        have e : ∀ m : Middle, scaledCT m a r = (scaledCT m a (rightReg r) ;;
            m (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) ;;
            scaledCT m a (leftReg r) ;; .RadixReverse r (regSize r / 2)) :=
          fun m => scaledCT_of_two_le m a r (by omega)
        rw [e Mk, e Mp, e Ml]
        have hgR := hg
        refine sf_HKPL_seq k Q _ _ _ _ _ _
          (ih _ hR (fun q h => hrB q (rsub q h))
            (fun x z hx hz hd => hg x z (fun q h => rsub q (hx q h)) (fun q h => rsub q (hz q h)) hd)) ?_
        refine sf_HKPL_seq k Q _ _ _ _ _ _
          (hmid _ _ _ (hg _ _ lsub rsub hdis)) ?_
        refine sf_HKPL_seq k Q _ _ _ _ _ _
          (ih _ hL (fun q h => hrB q (lsub q h))
            (fun x z hx hz hd => hg x z (fun q h => lsub q (hx q h)) (fun q h => lsub q (hz q h)) hd)) ?_
        refine sf_HKPL_of_eq k Q _ _ rfl ?_
        intro q hq' hf
        simp only [LowGate.lowFootprint, List.mem_toFinset] at hf
        have := hB _ hq'
        have := hrB _ hf
        omega
  exact key _ r le_rfl hr hgood


theorem sf17_sub_size {x r : Reg} (h : ∀ q ∈ x.qubits, q ∈ r.qubits) : regSize x ≤ regSize r := by
  unfold regSize Reg.width
  exact (x.nodup.subperm (fun q hq => h q hq)).length_le

theorem sf17_helper_mem (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hodd : inst.N % 2 = 1) :
    step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) ∈
      (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).work.active.qubits := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width
    (L := PhaseProductLowerer.ofPolicyShaved P) (inst := inst) (m := m)
  have hN : 1 ≤ inst.N := by have := inst.range; omega
  have hd : 1 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  refine Hybrid.getElem!_zero_mem _ ?_
  show 0 < (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active.qubits.length
  have e : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
    inst m).work.active = (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).work.active.qubits.length := rfl
  omega

set_option maxHeartbeats 2000000 in
/-- **N7 core, with the two missing side conditions made explicit**: `Q` at or above `layoutTop`, and the
register widths below `2^20` (the threshold built into `sf17_Good`). -/
theorem sf17_core_aux (hmid : sf17_mid_Stmt) (hroot : sf17_root_Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (hQ : (hybridRun P σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q) :
    sf_HKPL (hybridRun P σ p inst m .gadget) Q (afCoreAtK P σ p inst m c ctrl .gadget)
      (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl) (afCoreAtK P σ p inst m c ctrl .ledger) := by
  obtain ⟨hF, -, -, -, -, -, -⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  have hhB := lk_hybrid_hB P σ p inst m .gadget
  have hsent := (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1
  have hcatB : ∀ q ∈ (hybridRun P σ p inst m .gadget).lay.cat.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q :=
    fun q h => hhB q (Or.inr (Or.inr (Or.inr h)))
  have hcarB : ∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q :=
    fun q h => hhB q (Or.inr (Or.inr (Or.inl h)))
  have htI := hhB _ (Or.inl rfl)
  have ht1 : (hybridRun P σ p inst m .gadget).lay.tIdle ∉ (hybridRun P σ p inst m .gadget).lay.cat.qubits := by
    intro h
    simp [hybridRun, runLayout, KLayout.above, Reg.interval] at h
    omega
  have ht2 : (hybridRun P σ p inst m .gadget).lay.tIdle ∉ (hybridRun P σ p inst m .gadget).lay.car.qubits := by
    intro h
    simp [hybridRun, runLayout, KLayout.above, Reg.interval] at h
  set B := layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) with hBd
  have hBs : layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ sentinel :=
    le_of_lt hsent
  have hT : (hybridRun P σ p inst m .gadget).lay.t = (hybridRun P σ p inst m .gadget).lay.tIdle :=
    (sf_hyb_run_facts P σ p hσ inst m .gadget).2.1
  have E : sf17_Env (hybridRun P σ p inst m .gadget) Q
      (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)) := by
    refine ⟨?_, hBs⟩
    intro q hq
    rcases hq with hq | hq
    · exact hQB q hq
    · exact hcatB q hq
  have hfit : ∀ s f, (hybridRun P σ p inst m .gadget).σ s = some f →
      LayoutFits (sf_relabel (hybridRun P σ p inst m .gadget).σ f) (hybridRun P σ p inst m .gadget).p
        (hybridRun P σ p inst m .gadget).lay :=
    fun s f hf => sf_N8_layoutFits σ p hσ _ none s f hf
  have mid := fun s x z θ hG => hmid P hP _ hBs (hybridRun P σ p inst m .gadget) rfl hF s (hfit s) Q hQ x z θ hG E.1
  have root := fun s ctrl' phi x z hG hc' => hroot P hP _ hBs (hybridRun P σ p inst m .gadget) hT rfl hF s (hfit s) Q hQ ctrl' phi x z hG hc' E.1
  have good : ∀ s (x z : Reg), Shor.Disjoint x z → sf17_RegOk B x → sf17_RegOk B z →
      sf17_Good (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m))
        (hybridRun P σ p inst m .gadget) s x z :=
    fun s x z hd hx hz => sf17_good B _ s x z hd hx.1 hz.1 hx.2 hz.2 htI hcatB hcarB ht1 ht2
  have scaled : ∀ s (a : ℤ) (r : Reg), sf17_RegOk B r →
      sf_HKPL (hybridRun P σ p inst m .gadget) Q (scaledCT (middleK P .bands (ofPolicyShaved P) (hybridRun P σ p inst m .gadget) s) a r)
        (scaledCT (Hybrid.AFProvider.afMiddle (ofPolicyShaved P)) a r)
        (scaledCT (middleK P .bands (ofPolicyShaved P) ((hybridRun P σ p inst m .gadget).withMode .ledger) s) a r) := by
    intro s a r hr
    refine sf17_HKPL_scaledCT B _ Q s _ _ _ (fun x z θ hG => mid s x z θ hG) a r hr.1 ?_ E.1
    intro x z hx hz hd
    exact good s x z hd ⟨fun q h => hr.1 q (hx q h), lt_of_le_of_lt (sf17_sub_size hx) hr.2⟩
      ⟨fun q h => hr.1 q (hz q h), lt_of_le_of_lt (sf17_sub_size hz) hr.2⟩
  have hxd := PhaseProductLowerer.Reference.reference_exponent_data_disjoint (ofPolicyShaved P) inst m
  have hxw := PhaseProductLowerer.Reference.reference_exponent_work_disjoint (ofPolicyShaved P) inst m
  have hcB : ctrl < B := sf_layoutTop_gt _ ctrl (Or.inl (List.mem_append_left _ hctrl))
  have hcd : ctrl ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data.ownedQubits :=
    fun h => hxd (List.mem_append_left _ hctrl) h
  have hcw : ctrl ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work.ownedQubits :=
    fun h => hxw (List.mem_append_left _ hctrl) h
  have hO0 := sf_hyb_static_foot P hP inst m hK hodd c ctrl hc hctrl
  unfold afCoreAtK IR.HRSHybrid.ShaveCert.afCoreAt at hO0 ⊢
  dsimp only at hO0 ⊢
  by_cases hs : step3Helper (refContextL (ofPolicyShaved P) inst m c ctrl) ∉
        ((refContextL (ofPolicyShaved P) inst m c ctrl).data.grow 1).active.qubits ∧
      (refContextL (ofPolicyShaved P) inst m c ctrl).flag ∉
        ((refContextL (ofPolicyShaved P) inst m c ctrl).data.grow 1).active.qubits ∧
      step3Helper (refContextL (ofPolicyShaved P) inst m c ctrl) ≠ (refContextL (ofPolicyShaved P) inst m c ctrl).flag
  swap
  · simp only [dite_eq_right hs]
    exact sf17_shared E (by intro q hq; simp [LowGate.lowFootprint] at hq)
  simp only [dite_eq_left hs] at hO0 ⊢
  have hh := sf17_helper_mem P inst m c ctrl hodd
  have hdw := (refContextL (ofPolicyShaved P) inst m c ctrl).hworkspace.2.2
  have hdB : ∀ q ∈ (refContextL (ofPolicyShaved P) inst m c ctrl).data.ownedQubits, q < B :=
    fun q h => sf_layoutTop_gt _ q (Or.inr (Or.inl h))
  have hwB : ∀ q ∈ (refContextL (ofPolicyShaved P) inst m c ctrl).work.ownedQubits, q < B :=
    fun q h => sf_layoutTop_gt _ q (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨hx21, hd21, hw23, -⟩ := sf_ref_widths inst m hK
  have hbig : (2:ℕ) ^ 23 + 4 < bigMstar := by unfold bigMstar; norm_num
  have hsd : regSize (refContextL (ofPolicyShaved P) inst m c ctrl).data.active + 2 < bigMstar := by
    have : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data.active
        < 2 ^ 21 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]; exact hd21
    have h2 : (2:ℕ) ^ 21 < 2 ^ 23 := by norm_num
    show regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data.active + 2 < bigMstar
    omega
  have hsw : regSize (refContextL (ofPolicyShaved P) inst m c ctrl).work.active < bigMstar := by
    have : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work.active
        < 2 ^ 23 := by
      show Reg.width (Reg.interval _ _) < _
      rw [sf_interval_width]; exact hw23
    show regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work.active < bigMstar
    omega
  obtain ⟨rD, rW, rC, rWide, rAcc, rLow, rHigh⟩ := sf17_regs hdB hwB hsd hsw hh ⟨hs.1, hs.2.1, hs.2.2⟩
  set ctx := refContextL (ofPolicyShaved P) inst m c ctrl with hctxd
  have hfB : ctx.flag < B := sf_layoutTop_gt _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hdA : ∀ q ∈ ctx.data.active.qubits, q ∈ ctx.data.ownedQubits := fun q h => List.mem_append_left _ h
  have hwA : ∀ q ∈ ctx.work.active.qubits, q ∈ ctx.work.ownedQubits := fun q h => List.mem_append_left _ h
  have hDis : ∀ {a b : List ℕ}, (∀ q ∈ a, q ∈ ctx.data.ownedQubits) → (∀ q ∈ b, q ∈ ctx.work.ownedQubits) →
      a.Disjoint b := fun ha hb q hqa hqb => hdw (ha q hqa) (hb q hqb)
  have dDW : Shor.Disjoint ctx.data.active ctx.work.active := hDis hdA hwA
  have dCW : Shor.Disjoint (ctx.data.grow 1).active ctx.work.active := hDis (fun q h => sf17_grow_sub _ h) hwA
  have dWC : Shor.Disjoint ctx.work.active (ctx.data.grow 1).active := fun q h1 h2 => dCW h2 h1
  have rF : sf17_RegOk B (qubitReg ctx.flag) := by
    refine ⟨?_, ?_⟩
    · intro q hq; simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq; subst hq; exact hfB
    · simp [qubitReg, Reg.singleton, regSize, Reg.width, bigMstar]
  have dFC : Shor.Disjoint (qubitReg ctx.flag) (ctx.data.grow 1).active := by
    intro q hq hq'
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    subst hq; exact hs.2.1 hq'
  have hc1 : ∀ (x z : Reg), (∀ q ∈ x.qubits, q ∈ ctx.data.ownedQubits) → (∀ q ∈ z.qubits, q ∈ ctx.work.ownedQubits) →
      sf17_RegOk B x → sf17_RegOk B z → ∀ c', some ctx.ctrl = some c' → c' ∉ x.qubits ∧ c' ∉ z.qubits ∧ c' < B := by
    intro x z hx hz _ _ c' h
    cases h
    exact ⟨fun h => hcd (hx _ h), fun h => hcw (hz _ h), hcB⟩
  refine sf17_coreFor E (scaled .qftWork 1 _ rW)
    (root .step1 (some ctx.ctrl) _ _ _ (good .step1 _ _ dDW rD rW) (hc1 _ _ hdA hwA rD rW))
    (scaled .qftData 1 _ rC)
    (root .step2 none _ _ _ (good .step2 _ _ dWC rW rC) (by intro c' h; cases h))
    (scaled .qftComparator 1 _ rWide) (scaled .qftComparator 1 _ rC)
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ dFC rF rC))
    (scaled .qftComparator 1 _ rAcc) (scaled .qftComparator _ _ rLow) (scaled .qftComparator 1 _ rLow)
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ (Hybrid.Layout.high_accum _) rHigh rAcc))
    (fun θ => mid .hybridSite _ _ θ (good .hybridSite _ _ (Hybrid.Layout.low_accum _) rLow rAcc))
    (scaled .qftWork 1 _ rW)
    (root .step5 (some ctx.ctrl) _ _ _ (good .step5 _ _ dCW rC rW)
      (hc1 _ _ (fun q h => sf17_grow_sub _ h) hwA rC rW))
    hO0



/-- `sf_HKPL_core_Stmt` with the two side conditions it needs: `Q` at or above `layoutTop` (else `Q = univ`
makes the footprint conjunct false), and register widths below `2^20` (the threshold inside `sf17_Good`). -/
abbrev sf17_core2_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (hybridRun P σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q),
    sf_HKPL (hybridRun P σ p inst m .gadget) Q (afCoreAtK P σ p inst m c ctrl .gadget)
      (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl) (afCoreAtK P σ p inst m c ctrl .ledger)

theorem sf17_core2_of (hmid : sf17_mid_Stmt) (hroot : sf17_root_Stmt) : sf17_core2_Stmt :=
  fun P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB =>
    sf17_core_aux hmid hroot P hP σ p hσ inst m hK hodd c ctrl hc hctrl Q hQ hQB

open Hybrid.AFP14 in
theorem sf17_printed_foot (P : ShorLoweringPolicy) (ctrl : Option ℕ) (a : Angle) (x z : Reg) :
    ∀ q ∈ (AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl a x z false false)).lowFootprint,
      q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q := by
  intro q hq
  have h := sf_ownedFoot_lowerOps P ctrl a x z
  have e := sf_ownedFoot_of_primOnly _ (sf_prim_lowerOps P (AF.callChild 0 ctrl a x z false false))
  rw [e.2, ← e.1] at hq
  have := h hq
  simp only [AF7aH.cl, List.mem_toFinset, List.mem_append] at this
  cases ctrl with
  | none => simpa using this
  | some c =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  
theorem sf17_ledger_site (k : KRun) (f : Form) (ops : List KOp) (ctrl : Option ℕ) :
    epsOf k.p (ledgerUnits (let g := opsLow ((k.withMode .ledger).real f) ops
      if ctrl.isSome then (k.withMode .ledger).tWindow g else g)) =
      Real.pi * ((allowance f k.p ops : ℚ) : ℝ) := by
  have hw : ∀ g : LowGate, (k.withMode .ledger).tWindow g = g := by
    intro g; simp [KRun.tWindow, KRun.withMode]
    intro _ h; exact absurd h (by decide)
  simp only [hw, ite_self]
  cases f <;> simp [KRun.real, KRun.withMode, allowance, sf_ledger_opsLow_silent, epsOf] <;>
    exact sf_N15_ledger_ops _ _

/-- The printed gate's footprint avoids `Q ∪ cat` when its qubits are below `B`. -/
theorem sf17_printed_avoid (P : ShorLoweringPolicy) (B : ℕ) (k : KRun) (Q : Set ℕ)
    (_hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (ctrl : Option ℕ) (a : Angle) (x z : Reg)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B) (hc : ∀ c, ctrl = some c → c < B) :
    ∀ q ∈ (AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl a x z false false)).lowFootprint,
      q < B := by
  intro q hq
  rcases sf17_printed_foot P ctrl a x z q hq with h | h | h
  · exact hx q h
  · exact hz q h
  · subst h; exact hc _ rfl

theorem sf17_printed_HKPL (P : ShorLoweringPolicy) (B : ℕ) (k : KRun) (Q : Set ℕ)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (hBs : B ≤ sentinel) (ctrl : Option ℕ) (a : Angle) (x z : Reg)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B) (hc : ∀ c, ctrl = some c → c < B)
    (Lg : LowGate) (hL : Lg = AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl a x z false false)) :
    sf_HKPL k Q (AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl a x z false false))
      (AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl a x z false false)) Lg := by
  have hlt := sf17_printed_avoid P B k Q hB ctrl a x z hx hz hc
  refine sf_HKPL_of_eq k Q _ _ ?_ ?_
  · rw [hL]
    refine sf16r2_ledger_eq_zero _ fun h => ?_
    have := hlt _ h
    omega
  · intro q hq h
    have := hlt q h
    have := hB q hq
    omega

theorem sf17_some_HKPL (hleaf : sf_hyb_leaf_using_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (k : KRun) (hmode : k.mode = .gadget) (hF : k.lay.tFresh = true) (s : KScope) (f : Form)
    (hf : k.σ s = some f) (hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) (_hBs : B ≤ sentinel)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (hxz : Disjoint x z)
    (hx : ∀ q ∈ x.qubits, q < B) (hz : ∀ q ∈ z.qubits, q < B)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (htc : tc = sf16r2_tc k ctrl)
    (hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hQ : tc ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (Kg Lg : LowGate)
    (hK : Kg = (let g := opsLow (k.real f) (usingOps P .bands (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then k.tWindow g else g))
    (hL : Lg = (let g := opsLow ((k.withMode .ledger).real f) (usingOps P .bands (f.config k.p tc) ctrl phi x z)
               if ctrl.isSome then (k.withMode .ledger).tWindow g else g)) :
    sf_HKPL k Q Kg (AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl phi x z false false)) Lg := by
  have hlt := sf17_printed_avoid P B k Q hB ctrl phi x z hx hz (fun c h => (hc c h).2.2)
  refine ⟨fun q hq h => ?_, fun w hw' => ?_⟩
  · have := hlt q h
    have := hB q hq
    omega
  · have h := hleaf P hP k hmode hF s f hf hfit ctrl phi x z hxz (fun c h => ⟨(hc c h).1, (hc c h).2.1⟩)
      hw tc htc hph hap Q hQ w hw'
    rw [hK, hL, sf17_ledger_site]
    exact h

/-- `sf_HKPL_mid_Stmt` with the extra hypothesis `B ≤ sentinel` (needed: without it the `σ s = none` case can
have nonzero printed ledger). -/
theorem sf17_HKPL_mid_of (hleaf : sf_hyb_leaf_using_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (hBs : B ≤ sentinel) (k : KRun) (hmode : k.mode = .gadget)
    (hF : k.lay.tFresh = true) (s : KScope)
    (hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q) (x z : Reg) (θ : Angle)
    (hG : sf17_Good B k s x z) (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (middleK P .bands (ofPolicyShaved P) k s x z θ) (Hybrid.AFProvider.afMiddle (ofPolicyShaved P) x z θ)
      (middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s x z θ) := by
  obtain ⟨hxz, hx, hz, hG⟩ := hG
  have hnone : ∀ c : ℕ, (none : Option ℕ) = some c → c < B := fun c h => by cases h
  have hAM : Hybrid.AFProvider.afMiddle (ofPolicyShaved P) x z θ =
      AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 none θ x z false false) := rfl
  rw [hAM]
  cases hs : k.σ s with
  | none =>
    have e1 : middleK P .bands (ofPolicyShaved P) k s x z θ =
        AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 none θ x z false false) := by
      simp [middleK, hs, hAM]
    have e2 : middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s x z θ =
        AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 none θ x z false false) := by
      simp [middleK, KRun.withMode, hs, hAM]
    rw [e1]
    exact sf17_printed_HKPL P B k Q hB hBs none θ x z hx hz hnone _ e2
  | some f =>
    obtain ⟨hw, hph, hap⟩ := hG f hs
    have e1 : middleK P .bands (ofPolicyShaved P) k s x z θ =
        (let g := opsLow (k.real f) (usingOps P .bands (f.config k.p k.lay.tIdle) none θ x z)
          if (none : Option ℕ).isSome then k.tWindow g else g) := by
      simp [middleK, hs]
    have e2 : middleK P .bands (ofPolicyShaved P) (k.withMode .ledger) s x z θ =
        (let g := opsLow ((k.withMode .ledger).real f) (usingOps P .bands (f.config k.p k.lay.tIdle) none θ x z)
          if (none : Option ℕ).isSome then (k.withMode .ledger).tWindow g else g) := by
      simp [middleK, KRun.withMode, hs]
    exact sf17_some_HKPL hleaf P hP B k hmode hF s f hs (hfit f hs) Q hB hBs none θ x z hxz hx hz
      (fun c h => by cases h) hw k.lay.tIdle (by simp [sf16r2_tc]) hph hap hQ _ _ e1 e2

/-- `sf_HKPL_root_Stmt` with the extra hypotheses `B ≤ sentinel` and `k.lay.t = k.lay.tIdle`
(the latter only matters for `ctrl = some _`). -/
theorem sf17_HKPL_root_of (hleaf : sf_hyb_leaf_using_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (B : ℕ)
    (hBs : B ≤ sentinel) (k : KRun) (hT : k.lay.t = k.lay.tIdle) (hmode : k.mode = .gadget)
    (hF : k.lay.tFresh = true) (s : KScope)
    (hfit : ∀ f, k.σ s = some f → LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (Q : Set ℕ) (hQ : k.lay.tIdle ∈ Q ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Q)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hG : sf17_Good B k s x z) (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits ∧ c < B)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (rootK P .bands (ofPolicyShaved P) k s ctrl phi x z)
      (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c phi x z)
      (rootK P .bands (ofPolicyShaved P) (k.withMode .ledger) s ctrl phi x z) := by
  obtain ⟨hxz, hx, hz, hG⟩ := hG
  have hPr : (match ctrl with
        | none => AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z
        | some c => AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c phi x z) =
      AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl phi x z false false) := by
    cases ctrl <;> rfl
  rw [hPr]
  have htc : sf16r2_tc k ctrl = k.lay.tIdle := by
    simp only [sf16r2_tc, hT, ite_self]
  cases hs : k.σ s with
  | none =>
    have e1 : rootK P .bands (ofPolicyShaved P) k s ctrl phi x z =
        AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl phi x z false false) := by
      rw [← hPr]; simp only [rootK, hs]; cases ctrl <;> rfl
    have e2 : rootK P .bands (ofPolicyShaved P) (k.withMode .ledger) s ctrl phi x z =
        AF.lowerOps (ofPolicyShaved P) (AF.callChild 0 ctrl phi x z false false) := by
      rw [← hPr]; simp only [rootK, KRun.withMode, hs]; cases ctrl <;> rfl
    rw [e1]
    exact sf17_printed_HKPL P B k Q hB hBs ctrl phi x z hx hz (fun c h => (hc c h).2.2) _ e2
  | some f =>
    obtain ⟨hw, hph, hap⟩ := hG f hs
    have e1 : rootK P .bands (ofPolicyShaved P) k s ctrl phi x z =
        (let g := opsLow (k.real f) (usingOps P .bands (f.config k.p k.lay.tIdle) ctrl phi x z)
          if ctrl.isSome then k.tWindow g else g) := by
      simp only [rootK, hs, hT]; cases ctrl <;> simp
    have e2 : rootK P .bands (ofPolicyShaved P) (k.withMode .ledger) s ctrl phi x z =
        (let g := opsLow ((k.withMode .ledger).real f) (usingOps P .bands (f.config k.p k.lay.tIdle) ctrl phi x z)
          if ctrl.isSome then (k.withMode .ledger).tWindow g else g) := by
      simp only [rootK, KRun.withMode, hs, hT]; cases ctrl <;> simp
    have hph' : ProdHyps (f.config k.p k.lay.tIdle) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      obtain ⟨h1, -, h3, h4⟩ := hph
      refine ⟨h1, ?_, h3, h4⟩
      intro c hcc
      have hcB := hc c hcc
      refine ⟨?_, ?_, ?_⟩
      · simpa [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] using hcB.1
      · simpa [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] using hcB.2.1
      · have := hB k.lay.tIdle (Or.inl hQ.1)
        show c ≠ k.lay.tIdle
        omega
    have hap' : ApartT k.lay k.lay.tIdle ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      intro q hq
      rcases hq with hq | hq | hq | hq
      · exact hap q (Or.inl hq)
      · exact hap q (Or.inr (Or.inl hq))
      · have hcB := hc q hq
        constructor
        · intro hh
          have := hB q (Or.inr hh)
          omega
        · intro hh
          have := hB q (Or.inl (hQ.2 q hh))
          omega
      · exact hap q (Or.inr (Or.inr (Or.inr hq)))
    exact sf17_some_HKPL hleaf P hP B k hmode hF s f hs (hfit f hs) Q hB hBs ctrl phi x z hxz hx hz hc hw
      k.lay.tIdle htc.symm hph' hap' hQ _ _ e1 e2


/-- Bound-only hybrid predicate (no footprint conjunct). -/
def sf17_HB (k : KRun) (Q : Set ℕ) (K P : LowGate) (b : ℝ) : Prop :=
  ∀ w : Model.qs.State, AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) w →
    ‖sf_evalL K (sf16r2_AttK Model.qs k w) - sf_evalL P (sf16r2_AttK Model.qs k w)‖ ≤ b * ‖w‖

/-- Sequence with a bound-only last component. -/
theorem sf17_HB_seq (k : KRun) (Q : Set ℕ) (K₁ P₁ K₂ P₂ : LowGate) (b₁ b₂ : ℝ)
    (h₁ : sf_HKP k Q K₁ P₁ b₁) (h₂ : sf17_HB k Q K₂ P₂ b₂) :
    sf17_HB k Q (LowGate.seq K₁ K₂) (LowGate.seq P₁ P₂) (b₁ + b₂) := by
  intro w hw
  have hcl : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) (sf_evalL P₁ w) :=
    sf_lowGate_cl_pres P₁ _ h₁.1 w hw
  have hc : sf_evalL P₁ (sf16r2_AttK Model.qs k w) = sf16r2_AttK Model.qs k (sf_evalL P₁ w) :=
    sf_AttK_comm k P₁ (fun q hq => h₁.1 q (Or.inr hq)) w
  have s : ‖sf_evalL K₂ (sf_evalL K₁ (sf16r2_AttK Model.qs k w)) -
      sf_evalL P₂ (sf_evalL P₁ (sf16r2_AttK Model.qs k w))‖ ≤
      ‖sf_evalL K₁ (sf16r2_AttK Model.qs k w) - sf_evalL P₁ (sf16r2_AttK Model.qs k w)‖ +
      ‖sf_evalL K₂ (sf_evalL P₁ (sf16r2_AttK Model.qs k w)) -
        sf_evalL P₂ (sf_evalL P₁ (sf16r2_AttK Model.qs k w))‖ :=
    sf_hybrid_seq (sf_evalLin (qs := Model.qs) K₂) (sf_evalL P₂) (sf_N1_norm _)
      (sf_evalL K₁) (sf_evalL P₁) (sf16r2_AttK Model.qs k w)
  have a1 := h₁.2 w hw
  have a2 := h₂ _ hcl
  rw [← hc] at a2
  have e : sf_evalL (LowGate.seq K₁ K₂) (sf16r2_AttK Model.qs k w) =
      sf_evalL K₂ (sf_evalL K₁ (sf16r2_AttK Model.qs k w)) := LowerGateClass.evalL_seq _ _ _
  have e' : sf_evalL (LowGate.seq P₁ P₂) (sf16r2_AttK Model.qs k w) =
      sf_evalL P₂ (sf_evalL P₁ (sf16r2_AttK Model.qs k w)) := LowerGateClass.evalL_seq _ _ _
  rw [e, e']
  have hn : ‖sf_evalL P₁ w‖ = ‖w‖ := sf_N1_norm _ _
  rw [hn] at a2
  linarith

/-- `lowSteps` by list induction. -/
theorem sf17_lowSteps (k : KRun) (Q : Set ℕ) (AK AP AL : ℕ → ℕ → LowGate) (l : List ℕ)
    (hA : ∀ c ∈ l, ∀ e, sf_HKPL k Q (AK e c) (AP e c) (AL e c)) :
    ∀ e, sf_HKPL k Q (lowSteps AK e l) (lowSteps AP e l) (lowSteps AL e l) := by
  induction l with
  | nil =>
    intro e
    exact sf_HKPL_of_eq k Q _ _ rfl (by simp [LowGate.lowFootprint])
  | cons c l ih =>
    intro e
    rw [lowSteps_cons, lowSteps_cons, lowSteps_cons]
    exact sf_HKPL_seq k Q _ _ _ _ _ _ (hA c (List.mem_cons_self ..) e)
      (ih (fun c' hc' => hA c' (List.mem_cons_of_mem _ hc')) (e + 1))

theorem sf17_ledger_retH (l : List ℕ) (acc : LowGate) :
    ledgerUnits (l.foldl (fun acc q => LowGate.seq (LowGate.H q) acc) acc) = ledgerUnits acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [ledgerUnits]

theorem sf17_ledger_hRegLow (x : Reg) : ledgerUnits (hRegLow x) = 0 := by
  unfold hRegLow retainedHadamards
  rw [sf17_ledger_retH]
  rfl

theorem sf17_ledger_initY1 (y : Reg) : ledgerUnits (initY1Low y) = 0 := by
  unfold initY1Low
  split <;> rfl

open AFP12 in
theorem sf17_qft_HB (hqft : sf16r2_KTrA_qft_Stmt) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x)
    (T : Set ℕ)
    (hT : (hybridRun P σ p inst m .gadget).lay.tIdle ∈ T ∧
      (∀ q ∈ (hybridRun P σ p inst m .gadget).lay.car.qubits, q ∈ T) ∧
      (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.reserve.qubits,
        q ∈ T))
    (hr : ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits,
      q ∉ T) :
    sf17_HB (hybridRun P σ p inst m .gadget) T
      (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P) (hybridRun P σ p inst m .gadget) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq))
      (LowGate.adj ((ofPolicyShaved P).lowerQFT
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq))
      (epsOf p (ledgerUnits (LowGate.adj (lowerQFTK P .bands (ofPolicyShaved P)
        (hybridRun P σ p inst m .ledger) .qftExponent
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x hq)))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT RL.x) := hq
  have hxo : ∀ q ∈ RL.x.ownedQubits, q < layoutTop RL := fun q h => sf_layoutTop_gt RL q (Or.inl h)
  have hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL := by
    intro q hq'
    exact hxo q (by simpa [Gate.qubitSupport] using hq')
  have hsent : sentinel ∉ (sf_printed P (Gate.QFT RL.x) hws).lowFootprint := fun h => by
    have h1 := hsq _ (sf_printed_foot_sub P _ hws sentinel h)
    have h2 : layoutTop RL < sentinel := (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1
    omega
  have hW : regSize RL.x.active < bigMstar := (sf_N8_widths P inst m hK).1.1
  let cls : Classifier := ⟨fun _ _ _ => none, fun _ => some .qftExponent, fun _ _ _ => none⟩
  have hQ : sf16r2_KTrA Model.qs P .bands k 1 cls T (Gate.QFT RL.x) hws
      (sf_budget P .bands k 1 cls (Gate.QFT RL.x) hws) := by
    cases hf : σ .qftExponent with
    | none =>
      have u := sf16r2_KTrA_qft_unkicked_proof (qs := Model.qs) P .bands k cls T RL.x hws
        (fun s h => by cases h; exact hf) hsent
      rw [u.2]; exact u.1
    | some f =>
      refine hqft (qs := Model.qs) P hP .bands k cls rfl T RL.x hws .qftExponent rfl f hf
        (sf_N8_layoutFits σ p hσ _ _ _ f hf) hW ?_ ⟨hT.2.2, hT.2.1, hT.1⟩ hr
      intro q hq'
      have hl := hxo q hq'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := hcat q (List.mem_append_left _ h); omega
      · have := hcat q (List.mem_append_right _ h); omega
      · omega
  have hdX : ∀ q ∈ RL.x.active.qubits, q ∉ T ∪ sf16r2_catSet k.lay := by
    intro q hq' hA
    rcases hA with hA | hA
    · exact hr q hq' hA
    · have := hcat q (List.mem_append_left _ hA)
      have := hxo q (List.mem_append_left _ hq')
      omega
  have pq : sf_Pres Model.qs (T ∪ sf16r2_catSet k.lay) (Gate.QFT RL.x) :=
    sf_pres_of_write trivial (Set.disjoint_left.2 fun q hqA hq' => hdX q hq' hqA)
  have hws' : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj (Gate.QFT RL.x)) := hws
  have tr : sf_Tr Model.qs (ofPolicyShaved P) (T ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT RL.x))
      (AF.fullBoardAF 1 (Gate.adj (Gate.QFT RL.x))) hws'
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws') :=
    sf_Tr_fba_fix (G := Gate.adj (Gate.QFT RL.x)) rfl hws'
  have hKadj := sf16r2_KTrA_adj (qs := Model.qs) P hP .bands k 1 cls T T (Gate.QFT RL.x) hws _ hQ
    (fun q hq' h => by have := hsq q h; have := hcat q (List.mem_append_left _ hq'); omega)
    (fun w hCl hc => by
      obtain ⟨e, l, cl⟩ := sf_hop hP subset_rfl tr (sf_pres_adj pq) hCl hc
      exact ⟨by rw [e]; exact cl, by rw [e]; exact hc⟩)
  intro w hw
  have hc : (ofPolicyShaved P).GateWorkspaceCleanState Model.qs (Gate.adj (Gate.QFT RL.x)) hws w := by
    show QFTWorkspaceCleanState Model.qs ((ofPolicyShaved P).qftXWork RL.x) ((ofPolicyShaved P).qftZWork RL.x)
      (Model.qs.eval (Gate.adj (Gate.QFT RL.x)) w)
    have hcl := AFP12.sf_pres_cl (sf_pres_adj pq) hw
    refine AFP12.sf_cl_mono (qs := Model.qs) (fun b hb => ?_) hcl
    have hz : ∀ R : Reg, (∀ q ∈ R.qubits, q ∈ RL.x.reserve.qubits) → FreshZero R b :=
      fun R hR => AFP12.sf_freshZero_of_bits R b (fun q hq' => hb q (Or.inl (hT.2.2 q (hR q hq'))))
    exact ⟨hz _ (fun _ h => List.mem_of_mem_take h),
      hz _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
  exact hKadj w hw hc
/-- Upgrade a clean set `Q0` to a larger `T` whose extra qubits avoid the footprint. -/
theorem sf17_HKP_upgrade (k : KRun) (Q0 T : Set ℕ) (K P : LowGate) (b : ℝ)
    (h : sf_HKP k Q0 K P b) (hsub : Q0 ⊆ T) (hfp : ∀ q ∈ T, q ∉ Q0 → q ∉ P.lowFootprint) :
    sf_HKP k T K P b := by
  refine ⟨fun q hq hm => ?_, fun w hw => ?_⟩
  · rcases hq with hq | hq
    · by_cases h0 : q ∈ Q0
      · exact h.1 q (Or.inl h0) hm
      · exact hfp q hq h0 hm
    · exact h.1 q (Or.inr hq) hm
  · refine h.2 w ?_
    refine AFP12.sf_cl_mono (qs := Model.qs) (fun b hb => ?_) hw
    intro q hq
    exact hb q (Set.union_subset_union_left _ hsub hq)

theorem sf17_HKPL_upgrade (k : KRun) (Q0 T : Set ℕ) (K P L : LowGate)
    (h : sf_HKPL k Q0 K P L) (hsub : Q0 ⊆ T) (hfp : ∀ q ∈ T, q ∉ Q0 → q ∉ P.lowFootprint) :
    sf_HKPL k T K P L := sf17_HKP_upgrade k Q0 T K P _ h hsub hfp

theorem sf_hyb_coh_dist_of2 (hcore : sf17_core2_Stmt) : sf_hyb_coh_dist_Stmt := by
  intro H3 P hP σ p hσ inst m hK hodd hq
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hresTop : ∀ q ∈ RL.x.reserve.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (List.mem_append_right _ h))
  have hB : ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) →
      layoutTop RL ≤ q := lk_hybrid_hB P σ p inst m .gadget
  -- the clean set
  set T : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits ∨ q ∈ RL.x.reserve.qubits} with hTdef
  have hT : k.lay.tIdle ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ (∀ q ∈ RL.x.reserve.qubits, q ∈ T) :=
    ⟨Or.inl rfl, fun q hq => Or.inr (Or.inl hq), fun q hq => Or.inr (Or.inr hq)⟩
  -- a gate below layoutTop avoiding the reserve avoids T ∪ cat
  have hnoT : ∀ g : LowGate, (∀ q ∈ g.lowFootprint, q < layoutTop RL) →
      (∀ q ∈ g.lowFootprint, q ∉ RL.x.reserve.qubits) →
      ∀ q ∈ T ∪ sf16r2_catSet k.lay, q ∉ g.lowFootprint := by
    intro g h1 h2 q hq hm
    rcases hq with (h | h | h) | h
    · have := hB q (Or.inl h); have := h1 q hm; omega
    · have := hB q (Or.inr (Or.inr (Or.inl h))); have := h1 q hm; omega
    · exact h2 q hm h
    · have := hB q (Or.inr (Or.inr (Or.inr h))); have := h1 q hm; omega
  have hxres : ∀ q ∈ RL.x.active.qubits, q ∉ RL.x.reserve.qubits := fun q h1 h2 =>
    List.disjoint_left.mp RL.x.active_reserve_disjoint h1 h2
  have hyres : ∀ q ∈ RL.data.active.qubits, q ∉ RL.x.reserve.qubits := fun q h1 h2 =>
    List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint
      (ofPolicyShaved P) inst m) (List.mem_append_right _ h2) (List.mem_append_left _ h1)
  -- shell
  have hshell1 : sf_HKPL k T (hRegLow RL.x.active) (hRegLow RL.x.active) (hRegLow RL.x.active) := by
    refine sf_HKPL_of_eq k T _ _ (sf17_ledger_hRegLow _) (hnoT _ ?_ ?_)
    · intro q hq'
      unfold hRegLow retainedHadamards at hq'
      rcases sf_retH_foot _ _ q hq' with h | h
      · simp [LowGate.lowFootprint] at h
      · exact hx q h
    · intro q hq'
      unfold hRegLow retainedHadamards at hq'
      rcases sf_retH_foot _ _ q hq' with h | h
      · simp [LowGate.lowFootprint] at h
      · exact hxres q h
  have hshell2 : sf_HKPL k T (initY1Low RL.data.active) (initY1Low RL.data.active) (initY1Low RL.data.active) :=
    sf_HKPL_of_eq k T _ _ (sf17_ledger_initY1 _)
      (hnoT _ (fun q h => hd q (sf_initY1Low_foot _ q h)) (fun q h => hyres q (sf_initY1Low_foot _ q h)))
  set Q0 : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits} with hQ0def
  have hQ0B : ∀ q ∈ Q0, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with h | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
  have hQ0T : Q0 ⊆ T := fun q hq => by
    rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hcop : ∀ e, Nat.Coprime (inst.a ^ (2 ^ e) % inst.N) inst.N := fun e =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hsteps := sf17_lowSteps k T
    (fun e q => afCoreAtK P σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .gadget)
    (fun e q => IR.HRSHybrid.ShaveCert.afCoreAt P inst m (inst.a ^ (2 ^ e) % inst.N) q)
    (fun e q => afCoreAtK P σ p inst m (inst.a ^ (2 ^ e) % inst.N) q .ledger) RL.x.active.qubits
    (fun c hc e => sf17_HKPL_upgrade k Q0 T _ _ _
      (hcore P hP σ p hσ inst m hK hodd _ c (hcop e) hc Q0 ⟨Or.inl rfl, fun q hq => Or.inr hq⟩ hQ0B)
      hQ0T (fun q hq hq0 hm => by
        rcases hq with h | h | h
        · exact hq0 (Or.inl h)
        · exact hq0 (Or.inr h)
        · exact sf_hyb_static_reserve P hP inst m hK hodd _ c (hcop e) hc q hm h)) 0
  have hQ := sf17_qft_HB H3 P hP σ p hσ inst m hK hq T hT (fun q h hT' => by
    rcases hT' with h' | h' | h'
    · have := htop; have := hx q h; omega
    · have := hcat q (List.mem_append_right _ h'); have := hx q h; omega
    · exact hxres q h h')
  have key := sf17_HB_seq k T _ _ _ _ _ _ hshell1
    (sf17_HB_seq k T _ _ _ _ _ _ hshell2 (sf17_HB_seq k T _ _ _ _ _ _ hsteps hQ))
  have hcl0 : AFP12.sf_Cl Model.qs (T ∪ sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have key0 := key _ hcl0
  rw [ket_norm_one Model.qs _, mul_one] at key0
  rw [hrun]
  unfold afCoherentHybridK IR.HRSHybrid.ShaveCert.afCoherentHybrid coherentCircuit
  dsimp only
  refine key0.trans (le_of_eq ?_)
  have hkp : k.p = p := rfl
  simp only [hkp, ledgerUnits, sf17_ledger_hRegLow, sf17_ledger_initY1, epsOf]
  push_cast
  ring


theorem sf17_ledger_rounds (U : ℕ → LowGate) (c m : ℕ) :
    ledgerUnitsM (lowRounds U c m) = ∑ j ∈ Finset.range m, ledgerUnits (U j) := by
  induction m with
  | zero => simp [lowRounds, ledgerUnitsM, ledgerUnits]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    show ledgerUnitsM (lowRounds U c k) + ledgerUnitsM (lowRound c (U k) k) = _
    congr 1
    simp [lowRound, ledgerUnitsM, ledgerUnits]

theorem sf17_ledger_meas (y : Reg) (U : ℕ → LowGate) (c m : ℕ) :
    ledgerUnitsM (measuredCircuit y U c m) = ∑ j ∈ Finset.range m, ledgerUnits (U j) := by
  show ledgerUnitsM (.unitary (initY1Low y)) + ledgerUnitsM (lowRounds U c m) = _
  rw [sf17_ledger_rounds]
  simp [ledgerUnitsM, sf17_ledger_initY1]

theorem sf17_epsOf_sum (p : KParams) (s : ℕ → ℚ) (n : ℕ) :
    epsOf p (∑ j ∈ Finset.range n, s j) = ∑ j ∈ Finset.range n, epsOf p (s j) := by
  unfold epsOf
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]

theorem sf_hyb_meas_dist_of2 (hcore : sf17_core2_Stmt) : sf_hyb_meas_dist_Stmt := by
  intro _H3 P hP σ p hσ inst m hK hodd
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m with hctrl_def
  set rounds := Reference.referenceXWidth inst with hrounds
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : ctrl ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  have hB := lk_hybrid_hB P σ p inst m .gadget
  -- the clean set
  set Qm : Set ℕ := {q | q = k.lay.tIdle ∨ q ∈ k.lay.car.qubits} with hQm
  have hQ : k.lay.tIdle ∈ Qm ∧ ∀ q ∈ k.lay.car.qubits, q ∈ Qm :=
    ⟨Or.inl rfl, fun q hq => Or.inr hq⟩
  have hQB : ∀ q ∈ Qm, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with h | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
  have hQtop : ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, layoutTop RL ≤ q := by
    intro q hq
    rcases hq with (h | h) | h
    · exact hB q (Or.inl h)
    · exact hB q (Or.inr (Or.inr (Or.inl h)))
    · exact hB q (Or.inr (Or.inr (Or.inr h)))
  have hcore' := hcore P hP σ p hσ inst m hK hodd
  let Kf : ℕ → LowGate := fun j => afCoreAtK P σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .gadget
  let Lf : ℕ → LowGate := fun j => afCoreAtK P σ p inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl .ledger
  let Pf : ℕ → LowGate := fun j => IR.HRSHybrid.ShaveCert.afCoreAt P inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl
  have hcop : ∀ j, Nat.Coprime (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) inst.N := fun j =>
    Shor.Readout.coprime_pow_mod _ _ inst.coprime _
  have hPfoot : ∀ j, ∀ q ∈ (Pf j).lowFootprint, q < layoutTop RL := fun j q hq =>
    sf_hyb_static_foot P hP inst m hK hodd _ _ (hcop j) hctrl q hq
  have hcl_nofoot : ∀ g : LowGate, (∀ q ∈ g.lowFootprint, q < layoutTop RL) →
      ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, q ∉ g.lowFootprint := by
    intro g hg q hq hm
    have := hQtop q hq
    have := hg q hm
    omega
  have hlowsupp : ∀ j, ∀ q ∈ (lowRounds Pf ctrl j).lowSupport, q < layoutTop RL :=
    fun j => sf_lowRounds_supp Pf ctrl _ (hx _ hctrl) hPfoot j
  have hlow_nofoot : ∀ j, ∀ q ∈ Qm ∪ sf16r2_catSet k.lay, q ∉ (lowRounds Pf ctrl j).lowSupport := by
    intro j q hq hm
    have := hQtop q hq
    have := hlowsupp j q hm
    omega
  have hcatfoot : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (lowRounds Pf ctrl j).lowSupport := by
    intro j q hq
    exact hlow_nofoot j q (Or.inr hq)
  have hHfoot : ∀ q ∈ (LowGate.H ctrl).lowFootprint, q < layoutTop RL := by
    intro q hq
    simp only [LowGate.lowFootprint, Finset.mem_singleton] at hq
    rw [hq]; exact hx _ hctrl
  have hYfoot : ∀ q ∈ (initY1Low RL.data.active).lowFootprint, q < layoutTop RL := fun q hq =>
    hd q (sf_initY1Low_foot _ q hq)
  have hcl0 : ∀ Q : Set ℕ, AFP12.sf_Cl Model.qs Q (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    fun Q => CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  set w0 := sf_evalL (initY1Low RL.data.active) (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) with hw0
  have hcw0 : AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w0 :=
    sf_lowGate_cl_pres _ _ (hcl_nofoot _ hYfoot) _ (hcl0 _)
  have hcatY : ∀ q ∈ sf16r2_catSet k.lay, q ∉ (initY1Low RL.data.active).lowFootprint :=
    fun q hq => hcl_nofoot _ hYfoot q (Or.inr hq)
  set ψ0 := Model.qs.eval (initY1 RL.data.active)
    (runState Model.qs k (RegEncoding.zero (Basis := Model.qs.Basis))) with hψ0def
  have hψ0 : ψ0 = sf16r2_AttK Model.qs k w0 := by
    rw [hψ0def, ← evalL_initY1Low]
    change sf_evalL _ (runState Model.qs k _) = _
    rw [hrun, sf_AttK_comm k _ hcatY]
  have hnorm_att : ∀ w, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w → ‖sf16r2_AttK Model.qs k w‖ = ‖w‖ :=
    fun w hw => sf16r2_Att_norm _ _ _ hfit w
      (sf_zero_cl _ _ (fun q hq => sf_cl_proj_zero _ hw (Or.inr hq)))
  let Inv : Model.qs.State → Prop := fun φ =>
    ∃ w, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) w ∧ φ = sf16r2_AttK Model.qs k w
  have hK' : ∀ j < rounds, ∀ φ, Inv φ →
      ‖sf_evalL (Kf j) φ - sf_evalL (Pf j) φ‖ ≤ epsOf p (ledgerUnits (Lf j)) * ‖φ‖ := by
    rintro j hj φ ⟨w, hw, rfl⟩
    rw [hnorm_att w hw]
    exact (hcore' _ ctrl (hcop j) hctrl Qm hQ hQB).2 w hw
  have hInv' : ∀ j < rounds, ∀ r,
      Inv (sf_evalL (LowGate.H ctrl) (((lowRounds Pf ctrl j).eval (MState.init ψ0)) r)) := by
    intro j hj r
    have e1 := sf_MState_init_Att (sf_catForm k.σ) k.p k.lay w0
    have e2 := sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay (lowRounds Pf ctrl j)
      (hcatfoot j) (MState.init w0)
    have hinitcl : ∀ r, AFP12.sf_Cl Model.qs (Qm ∪ sf16r2_catSet k.lay) (MState.init w0 r) := by
      intro r
      unfold MState.init
      split_ifs
      · exact hcw0
      · exact CleanClosure.zero
    have hcl1 := sf_mlow_cl_pres (lowRounds Pf ctrl j) (Qm ∪ sf16r2_catSet k.lay) (hlow_nofoot j)
      (MState.init w0) hinitcl r
    have e3 : (lowRounds Pf ctrl j).eval (MState.init ψ0) =
        fun r => sf16r2_AttK Model.qs k ((lowRounds Pf ctrl j).eval (MState.init w0) r) := by
      rw [hψ0]
      change (lowRounds Pf ctrl j).eval (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay w0)) = _
      rw [e1, e2]
      rfl
    refine ⟨sf_evalL (LowGate.H ctrl) ((lowRounds Pf ctrl j).eval (MState.init w0) r),
      sf_lowGate_cl_pres _ _ (hcl_nofoot _ hHfoot) _ hcl1, ?_⟩
    rw [e3]
    exact sf_AttK_comm k _ (fun q hq => hcl_nofoot _ hHfoot q (Or.inr hq)) _
  have key := sf_hyb_rounds Kf Pf ctrl rounds ψ0 Inv (fun j => epsOf p (ledgerUnits (Lf j))) hK' hInv'
  have h1 : ‖ψ0‖ = 1 := by rw [hψ0def, norm_eval_gate]; exact hnorm
  rw [h1, mul_one] at key
  unfold afMeasuredHybridK IR.HRSHybrid.ShaveCert.afMeasuredHybrid
  dsimp only
  rw [measuredCircuit_eval, measuredCircuit_eval, sf17_ledger_meas, sf17_epsOf_sum]
  exact key

theorem sf17_mid_proof : sf17_mid_Stmt := fun P hP B hBs k hmode hF s hfit Q hQ x z θ hG hB =>
  sf17_HKPL_mid_of sf_hyb_leaf_using_proof P hP B hBs k hmode hF s hfit Q hQ x z θ hG hB

theorem sf17_root_proof : sf17_root_Stmt := fun P hP B hBs k hT hmode hF s hfit Q hQ ctrl phi x z hG hc hB =>
  sf17_HKPL_root_of sf_hyb_leaf_using_proof P hP B hBs k hT hmode hF s hfit Q hQ ctrl phi x z hG hc hB

theorem sf17_core2_proof : sf17_core2_Stmt := sf17_core2_of sf17_mid_proof sf17_root_proof

theorem sf_hyb_coh_dist_proof : sf_hyb_coh_dist_Stmt := sf_hyb_coh_dist_of2 sf17_core2_proof

theorem sf_hyb_meas_dist_proof : sf_hyb_meas_dist_Stmt := sf_hyb_meas_dist_of2 sf17_core2_proof

end SF16
end AF
end Shor
