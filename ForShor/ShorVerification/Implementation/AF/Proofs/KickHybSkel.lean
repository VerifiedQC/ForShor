import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5NodesHand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCertificate
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach

/-!
# The hybrid kick certificates' skeleton (package P-AF16hn run 1, promoted in part; `sf_runs/P-AF16hn/run1`)

The run (0/2 at its cap) assembled both hybrid claims from 14 nodes; its definitions and proved nodes (N1 run facts,
N2 frame facts, N3 combinators, `sf_HKPL_scaledCT`, `sf_hyb_rounds`, the catalyst invariants, the measured `l2` norm)
are here, verbatim in `Shor.AF.SF16`, with N6 (`sf_hyb_static_foot`, `_reserve`, `_sentinel`) proved by hand (`lk_*`:
the printed core names only the control, the flag and the data and work registers). The 7 open nodes are `Prop`s in
`KickHybNodes.lean`. No `sorry`.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- Evaluate a low gate in `Model.qs`. -/
noncomputable abbrev sf_evalL (g : LowGate) : Model.qs.State → Model.qs.State :=
  LowerGateClass.evalL (qs := Model.qs) g

/-- The hybrid predicate (N3): kicked `K` and printed `P` agree to within `b` on catalyst-attached states
that are clean on `Q ∪ cat`; `P` avoids `Q ∪ cat`. -/
def sf_HKP (k : KRun) (Q : Set ℕ) (K P : LowGate) (b : ℝ) : Prop :=
  (∀ q ∈ Q ∪ sf16r2_catSet k.lay, q ∉ P.lowFootprint) ∧
  ∀ w : Model.qs.State, AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) w →
    ‖sf_evalL K (sf16r2_AttK Model.qs k w) - sf_evalL P (sf16r2_AttK Model.qs k w)‖ ≤ b * ‖w‖

/-- Ledger-indexed form: the budget is that of the ledger-mode tree `Lg`. -/
def sf_HKPL (k : KRun) (Q : Set ℕ) (K P Lg : LowGate) : Prop :=
  sf_HKP k Q K P (epsOf k.p (ledgerUnits Lg))

/-- `Good` operands of a middle/root call: inside `[0,B)`, disjoint, small, and the site hypotheses
(for every form of scope `s`; uncontrolled, transient index `tIdle`). -/
def sf_Good (B : ℕ) (k : KRun) (s : KScope) (x z : Reg) : Prop :=
  Disjoint x z ∧ (∀ q ∈ x.qubits, q < B) ∧ (∀ q ∈ z.qubits, q < B) ∧ regSize x < 2 ^ 20 ∧ regSize z < 2 ^ 20 ∧
  ∀ f, k.σ s = some f →
    B2uWidthsOK f x.width z.width ∧
    ProdHyps (f.config k.p k.lay.tIdle) none (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    ApartT k.lay k.lay.tIdle none (ExtReg.ofReg x) (ExtReg.ofReg z)

/-! ## N1 -/

/-- N1 `hyb_run_facts`: layout / `Att` / `runState` bookkeeping of `hybridRun`. -/
theorem sf_hyb_run_facts (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode) :
    (hybridRun P σ p inst m mode).lay.tFresh = true ∧
    (hybridRun P σ p inst m mode).lay.t = (hybridRun P σ p inst m mode).lay.tIdle ∧
    (∀ q ∈ (hybridRun P σ p inst m mode).lay.cat.qubits ++ (hybridRun P σ p inst m mode).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q) ∧
    layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤
      (hybridRun P σ p inst m mode).lay.tIdle ∧
    LayoutFits (sf_catForm σ) p (hybridRun P σ p inst m mode).lay ∧
    runState Model.qs (hybridRun P σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis)) =
      sf16r2_AttK Model.qs (hybridRun P σ p inst m mode) (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) ∧
    ‖runState Model.qs (hybridRun P σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis))‖ = 1 := by
  have hlay : (hybridRun P σ p inst m mode).lay = runLayout σ p
      (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)) none := rfl
  have hge := sf_runLayout_ge σ p
    (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)) none
  have hfit : LayoutFits (sf_catForm σ) p (hybridRun P σ p inst m mode).lay := by
    rw [hlay]; exact sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet (hybridRun P σ p inst m mode).lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState Model.qs (hybridRun P σ p inst m mode) (RegEncoding.zero (Basis := Model.qs.Basis)) =
      sf16r2_AttK Model.qs (hybridRun P σ p inst m mode)
        (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  refine ⟨?_, ?_, ?_, ?_, hfit, hrun, ?_⟩
  · rw [hlay]; simp [runLayout, KLayout.above]
  · rw [hlay]; simp [runLayout, KLayout.above]
  · rw [hlay]; exact hge.1
  · rw [hlay]; exact hge.2
  · rw [hrun]
    change ‖sf16r2_Att Model.qs (sf_catForm σ) p (hybridRun P σ p inst m mode).lay
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))‖ = 1
    rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
    exact ket_norm_one Model.qs _

/-! ## N2 frame facts -/

open Readout MeasureClass in
theorem sf_cl_proj_zero (Q : Set ℕ) {ψ : Model.qs.State} (h : AFP12.sf_Cl Model.qs Q ψ) {q : ℕ} (hq : q ∈ Q) :
    measProj (qubitReg q) 1 ψ = 0 := by
  have h' : CleanClosure (AFP12.sf_P0 Model.qs Q) ψ := h
  clear h
  induction h' with
  | zero => simp
  | ket b hb => rw [measProj_qubitReg_ket, hb q hq]; simp
  | add _ _ i1 i2 => simp [map_add, i1, i2]
  | smul a _ i => simp [map_smul, i]

open Readout MeasureClass in
theorem sf_zero_cl (Q : Set ℕ) (ψ : Model.qs.State) (hz : ∀ q ∈ Q, measProj (qubitReg q) 1 ψ = 0) :
    AFP12.sf_Cl Model.qs Q ψ := by
  obtain ⟨s, d, hs, hd, rfl⟩ := AFP12.sf_cl_decomp (qs := Model.qs) (AFP12.sf_P0 Model.qs Q) ψ
  have hzd : ∀ q ∈ Q, measProj (qubitReg q) 1 d = 0 := by
    intro q hq
    have := hz q hq
    rw [map_add, sf_cl_proj_zero Q hs hq, zero_add] at this
    exact this
  have hin : ∀ b, inner ℂ (Model.qs.ket b) d = 0 := by
    intro b
    by_cases hb : AFP12.sf_P0 Model.qs Q b
    · exact AFP12.sf_cl_orth _ (CleanClosure.ket b hb) hd
    · simp only [AFP12.sf_P0, not_forall] at hb
      obtain ⟨q, hq, hbq⟩ := hb
      have hbq' : RegEncoding.bit q b = true := by simpa using hbq
      have hk : measProj (qubitReg q) 1 (Model.qs.ket b) = Model.qs.ket b := by
        rw [measProj_qubitReg_ket]; simp [hbq']
      calc inner ℂ (Model.qs.ket b) d = inner ℂ (measProj (qubitReg q) 1 (Model.qs.ket b)) d := by rw [hk]
        _ = inner ℂ (Model.qs.ket b) (measProj (qubitReg q) 1 d) :=
            MeasureClass.measProj_selfAdjoint _ _ _ _
        _ = 0 := by rw [hzd q hq]; simp
  have key : ∀ x : Model.qs.State, inner ℂ x d = 0 := by
    intro x
    refine Model.qs.state_induction (fun x => inner ℂ x d = 0) ?_ ?_ ?_ ?_ x
    · simp
    · intro a b ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro a b hb; rw [inner_smul_left, hb, mul_zero]
    · exact hin
  have hd0 : d = 0 := inner_self_eq_zero.mp (key d)
  rw [hd0, add_zero]; exact hs

/-- N2(a) `lowGate_cl_pres`. -/
theorem sf_lowGate_cl_pres (g : LowGate) (Q : Set ℕ) (h : ∀ q ∈ Q, q ∉ g.lowFootprint)
    (ψ : Model.qs.State) (hψ : AFP12.sf_Cl Model.qs Q ψ) : AFP12.sf_Cl Model.qs Q (sf_evalL g ψ) := by
  refine sf_zero_cl Q _ (fun q hq => ?_)
  have h1 := Readout.lowGate_commProj (qs := Model.qs) g (h q hq) 1 ψ
  rw [← h1, sf_cl_proj_zero Q hψ hq]
  exact MGate.lowGate_evalL_zero_state g

/-- N2(b) `mlow_cl_pres`. -/
theorem sf_mlow_cl_pres (g : MLowGate) (Q : Set ℕ) (h : ∀ q ∈ Q, q ∉ g.lowSupport)
    (ψ : MState Model.qs) (hψ : ∀ r, AFP12.sf_Cl Model.qs Q (ψ r)) :
    ∀ r, AFP12.sf_Cl Model.qs Q (g.eval ψ r) := by
  intro r
  refine sf_zero_cl Q _ (fun q hq => ?_)
  have h1 := congrFun (Readout.MLowGate.eval_commProj (qs := Model.qs) g (h q hq) 1 ψ) r
  have h2 : (fun r => MeasureClass.measProj (qubitReg q) 1 (ψ r)) = (0 : ℂ) • ψ := by
    funext r; simp [sf_cl_proj_zero Q (hψ r) hq]
  rw [h2, Readout.MLowGate.eval_smul] at h1
  simpa using h1.symm

/-- N2(c) `evalL_inWindow` (kick-run version): in a run, `tWindow` does not change `evalL`. -/
theorem sf_evalL_tWindow (k : KRun) (g : LowGate) : sf_evalL (k.tWindow g) = sf_evalL g := by
  unfold KRun.tWindow
  split_ifs
  · funext ψ
    unfold inWindow
    split_ifs
    · rfl
    · simp only [sf_evalL, LowerGateClass.evalL_seq, LowerGateClass.evalL_zeroExtend_id,
        LowerGateClass.evalL_zeroDealloc_id]
  · rfl


/-! ## N3 combinators -/

theorem sf_AttK_comm (k : KRun) (g : LowGate) (hg : ∀ q ∈ sf16r2_catSet k.lay, q ∉ g.lowFootprint)
    (w : Model.qs.State) :
    sf_evalL g (sf16r2_AttK Model.qs k w) = sf16r2_AttK Model.qs k (sf_evalL g w) :=
  sf16r2_Att_comm (qs := Model.qs) (sf_catForm k.σ) k.p k.lay g (fun q hq => hg q hq) w

theorem sf_HKP_of_eq (k : KRun) (Q : Set ℕ) (K : LowGate)
    (hfp : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, q ∉ K.lowFootprint) : sf_HKP k Q K K 0 := by
  refine ⟨hfp, fun w _ => ?_⟩
  simp

/-- NOTE: as stated in the skeleton (`Q' ⊆ Q`, no footprint hypothesis) this is false (the hypothesis
`Cl (Q' ∪ cat) w` is weaker than `Cl (Q ∪ cat) w`).  Corrected form: `Q ⊆ Q'` and the footprint of `P`
avoids `Q' ∪ cat`. -/
theorem sf_HKP_mono (k : KRun) (Q Q' : Set ℕ) (K P : LowGate) (b b' : ℝ) (hQ : Q ⊆ Q') (hb : b ≤ b')
    (hfp : ∀ q ∈ Q' ∪ sf16r2_catSet k.lay, q ∉ P.lowFootprint)
    (h : sf_HKP k Q K P b) : sf_HKP k Q' K P b' := by
  refine ⟨hfp, fun w hw => ?_⟩
  have hw' : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) w := by
    refine AFP12.sf_cl_mono (qs := Model.qs) (fun b hb q hq => ?_) hw
    exact hb q (Set.union_subset_union_left _ hQ hq)
  exact (h.2 w hw').trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem sf_HKP_seq (k : KRun) (Q : Set ℕ) (K₁ P₁ K₂ P₂ : LowGate) (b₁ b₂ : ℝ)
    (h₁ : sf_HKP k Q K₁ P₁ b₁) (h₂ : sf_HKP k Q K₂ P₂ b₂) :
    sf_HKP k Q (LowGate.seq K₁ K₂) (LowGate.seq P₁ P₂) (b₁ + b₂) := by
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · simp only [LowGate.lowFootprint, Finset.mem_union, not_or]
    exact ⟨h₁.1 q hq, h₂.1 q hq⟩
  · have hcl : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) (sf_evalL P₁ w) :=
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
    have a2 := h₂.2 _ hcl
    rw [← hc] at a2
    have e : sf_evalL (LowGate.seq K₁ K₂) (sf16r2_AttK Model.qs k w) =
        sf_evalL K₂ (sf_evalL K₁ (sf16r2_AttK Model.qs k w)) := LowerGateClass.evalL_seq _ _ _
    have e' : sf_evalL (LowGate.seq P₁ P₂) (sf16r2_AttK Model.qs k w) =
        sf_evalL P₂ (sf_evalL P₁ (sf16r2_AttK Model.qs k w)) := LowerGateClass.evalL_seq _ _ _
    rw [e, e']
    have hn : ‖sf_evalL P₁ w‖ = ‖w‖ := sf_N1_norm _ _
    rw [hn] at a2
    linarith

theorem sf_HKP_adj (k : KRun) (Q : Set ℕ) (K P : LowGate) (b : ℝ) (h : sf_HKP k Q K P b) :
    sf_HKP k Q K.adj P.adj b := by
  refine ⟨fun q hq => h.1 q hq, fun w hw => ?_⟩
  have hfa : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, q ∉ (LowGate.adj P).lowFootprint := h.1
  have hcl : AFP12.sf_Cl Model.qs (Q ∪ sf16r2_catSet k.lay) (sf_evalL (LowGate.adj P) w) :=
    sf_lowGate_cl_pres _ _ hfa w hw
  have hc : sf_evalL (LowGate.adj P) (sf16r2_AttK Model.qs k w) =
      sf16r2_AttK Model.qs k (sf_evalL (LowGate.adj P) w) :=
    sf_AttK_comm k _ (fun q hq => hfa q (Or.inr hq)) w
  set φ := sf16r2_AttK Model.qs k (sf_evalL (LowGate.adj P) w) with hφ
  set A := sf16r2_AttK Model.qs k w with hA
  have hPr : sf_evalL P φ = A := by
    rw [← hc]; exact Readout.evalL_apply_adj (qs := Model.qs) P A
  have hlin : ∀ (g : LowGate) (x : Model.qs.State), sf_evalLin (qs := Model.qs) g x = sf_evalL g x :=
    fun g x => rfl
  have key0 := sf_hybrid_adj (sf_evalLin (qs := Model.qs) K) (sf_evalLin (qs := Model.qs) P)
      (sf_evalLin (qs := Model.qs) (LowGate.adj K)) (sf_evalLin (qs := Model.qs) (LowGate.adj P))
      (fun φ => by rw [hlin, hlin]; exact LowerGateClass.evalL_adj_apply K φ)
      (fun φ => by rw [hlin, hlin]; exact LowerGateClass.evalL_adj_apply P φ)
      (fun a => by rw [hlin]; exact sf_N1_norm _ a) φ
  simp only [hlin] at key0
  have key' : ‖sf_evalL (LowGate.adj K) (sf_evalL P φ) - sf_evalL (LowGate.adj P) (sf_evalL P φ)‖ =
      ‖sf_evalL P φ - sf_evalL K φ‖ := key0
  have a : ‖sf_evalL K φ - sf_evalL P φ‖ ≤ b * ‖sf_evalL (LowGate.adj P) w‖ := h.2 _ hcl
  have hn : ‖sf_evalL (LowGate.adj P) w‖ = ‖w‖ := sf_N1_norm _ _
  rw [hPr] at key' a
  rw [hn] at a
  rw [key', norm_sub_rev]
  exact a

theorem sf_HKPL_of_eq (k : KRun) (Q : Set ℕ) (K Lg : LowGate) (hL : ledgerUnits Lg = 0)
    (hfp : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, q ∉ K.lowFootprint) : sf_HKPL k Q K K Lg := by
  have := sf_HKP_of_eq k Q K hfp
  unfold sf_HKPL
  rw [hL]
  simpa [epsOf] using this

theorem sf_HKPL_seq (k : KRun) (Q : Set ℕ) (K₁ P₁ L₁ K₂ P₂ L₂ : LowGate)
    (h₁ : sf_HKPL k Q K₁ P₁ L₁) (h₂ : sf_HKPL k Q K₂ P₂ L₂) :
    sf_HKPL k Q (LowGate.seq K₁ K₂) (LowGate.seq P₁ P₂) (LowGate.seq L₁ L₂) := by
  have := sf_HKP_seq k Q K₁ P₁ K₂ P₂ _ _ h₁ h₂
  unfold sf_HKPL
  have e : epsOf k.p (ledgerUnits (LowGate.seq L₁ L₂)) =
      epsOf k.p (ledgerUnits L₁) + epsOf k.p (ledgerUnits L₂) := by
    simp only [ledgerUnits, epsOf]; push_cast; ring
  rw [e]; exact this

theorem sf_HKPL_adj (k : KRun) (Q : Set ℕ) (K P L : LowGate) (h : sf_HKPL k Q K P L) :
    sf_HKPL k Q K.adj P.adj L.adj := by
  exact sf_HKP_adj k Q K P _ h


/-! ## N4 kicked `usingOps` leaf -/

/-! ## N5 -/

/-- N5 `HKPL_scaledCT`. -/
theorem sf_HKPL_scaledCT (B : ℕ) (k : KRun) (Q : Set ℕ) (s : KScope)
    (Mk Mp Ml : Middle)
    (hmid : ∀ x z θ, sf_Good B k s x z → sf_HKPL k Q (Mk x z θ) (Mp x z θ) (Ml x z θ))
    (a : ℤ) (r : Reg) (hr : ∀ q ∈ r.qubits, q < B) (_hsz : regSize r ≤ 2 ^ 20)
    (hgood : ∀ x z, (∀ q ∈ x.qubits, q ∈ r.qubits) → (∀ q ∈ z.qubits, q ∈ r.qubits) → Disjoint x z →
      sf_Good B k s x z)
    (hB : ∀ q ∈ Q ∪ sf16r2_catSet k.lay, B ≤ q) :
    sf_HKPL k Q (scaledCT Mk a r) (scaledCT Mp a r) (scaledCT Ml a r) := by
  have key : ∀ n : ℕ, ∀ r : Reg, regSize r ≤ n → (∀ q ∈ r.qubits, q < B) →
      (∀ x z, (∀ q ∈ x.qubits, q ∈ r.qubits) → (∀ q ∈ z.qubits, q ∈ r.qubits) → Disjoint x z →
        sf_Good B k s x z) →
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

/-! ## N6 static layout / footprint / sentinel -/

section LKStatic
set_option autoImplicit false
open Hybrid Hybrid.AFP14 ArithmeticAQFT Shor.QubitCount

theorem lk_afFoot (P : ShorLoweringPolicy) (ctx : ArithmeticContext) :
    (Hybrid.AFProvider.afProvider (PhaseProductLowerer.ofPolicyShaved P) ctx).Foot ctx
      Hybrid.AFProvider.emptyPools.wires := by
  have hmid := sf_afMiddle_footIn P
  have hw := sf_emptyPools_wires
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid 1 _
  · exact Hybrid.scaledCT_ownedFoot_in _ hmid _ _
  · exact hmid _ _
  · exact hmid _ _
  · exact fun _ => hmid _ _
  · have h := sf_ownedFoot_lowerOps P (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) ctx.data.active ctx.work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto
  · have h := sf_ownedFoot_lowerOps P none (step2Coefficient ctx.N ctx.data ctx.work) ctx.work.active (dataCarry ctx)
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.nil_append, List.mem_toFinset, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset]
    tauto
  · have h := sf_ownedFoot_lowerOps P (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) (dataCarry ctx) ctx.work.active
    intro q hq
    have := h hq
    simp only [AF7aH.cl, List.cons_append, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at this
    simp only [hw, Finset.union_empty, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    tauto

theorem lk_afCorePools (ctx : ArithmeticContext) : CorePools ctx Hybrid.AFProvider.emptyPools := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    simp [Hybrid.AFProvider.emptyPools, Reg.empty] at hq

/-- The printed hybrid core names only the control, the flag and the data and work registers (owned). -/
theorem lk_afCoreAt_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint,
      q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) := by
  intro q hq
  unfold IR.HRSHybrid.ShaveCert.afCoreAt at hq
  dsimp only at hq
  split at hq
  · by_cases h3 : step3Helper (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl) ∈
        (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl).work.active.qubits
    · have := SiteProvider.coreFor_ownedFoot (lk_afFoot P _) (lk_afCorePools _) _ h3
        (LowGate.lowFootprint_subset_ownedFoot _ hq)
      exact List.mem_toFinset.mp this
    · exfalso; apply h3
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
  · simp [LowGate.lowFootprint] at hq

theorem lk_coreOwned_cases (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl q : ℕ)
    (h : q ∈ coreOwned (IR.HRSHybrid.refContextL (PhaseProductLowerer.ofPolicyShaved P) inst m c ctrl)) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m
    q = ctrl ∨ q = RL.flag ∨ q ∈ RL.data.ownedQubits ∨ q ∈ RL.work.ownedQubits := by
  simp only [coreOwned, IR.HRSHybrid.refContextL, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem lk_hyb_static_foot (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m) := by
  intro q hq
  apply sf_layoutTop_gt
  rcases lk_coreOwned_cases P inst m c ctrl q (lk_afCoreAt_foot P inst m c ctrl q hq) with h | h | h | h
  · subst h; exact Or.inl (List.mem_append_left _ hctrl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem lk_hyb_static_reserve (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x.reserve.qubits := by
  intro q hq hr
  have hxo : q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P)
      inst m).x.ownedQubits := List.mem_append_right _ hr
  rcases lk_coreOwned_cases P inst m c ctrl q (lk_afCoreAt_foot P inst m c ctrl q hq) with h | h | h | h
  · subst h
    exact List.disjoint_left.mp (PhaseProductLowerer.Reference.allocateReferenceLayout
      (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active_reserve_disjoint hctrl hr
  · subst h
    exact PhaseProductLowerer.Reference.reference_flag_outside_exponent _ inst m hxo
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_data_disjoint _ inst m) hxo h
  · exact List.disjoint_left.mp (PhaseProductLowerer.Reference.reference_exponent_work_disjoint _ inst m) hxo h

end LKStatic

/-- N6(a): every qubit of the printed core is below `layoutTop`. -/
theorem sf_hyb_static_foot (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) :=
  lk_hyb_static_foot P inst m c ctrl hctrl

/-- N6(a'): (coherent) the printed core avoids the exponent reserve. -/
theorem sf_hyb_static_reserve (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint,
      q ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.reserve.qubits :=
  lk_hyb_static_reserve P inst m c ctrl hctrl

/-- N6(c): sentinel is not in the printed core's footprint (so unkicked pieces have ledger `0`). -/
theorem sf_hyb_static_sentinel (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits) :
    sentinel ∉ (IR.HRSHybrid.ShaveCert.afCoreAt P inst m c ctrl).lowFootprint :=
  fun h => absurd (lk_hyb_static_foot P inst m c ctrl hctrl _ h) (Nat.not_lt.mpr (le_of_lt (sf16r2_layoutTop_lt_sentinel P hP inst m hK).1))

/-! ## N7 -/

/-! ## N8 exponent inverse QFT (uses the assumed J5 node `sf16r2_KTrA_qft`) -/

/-! ## N9 / N10 coherent -/

/-! ## helpers for N10 / N12 -/

section CatInvHelpers
open Readout MeasureClass

theorem sf_measProj_commXL (R : Reg) {q : ℕ} (h : q ∉ R.qubits) (o : ℕ) (ψ : Model.qs.State) :
    measProj R o (LowerGateClass.evalL (qs := Model.qs) (LowGate.X q) ψ) =
      LowerGateClass.evalL (qs := Model.qs) (LowGate.X q) (measProj R o ψ) := by
  have := linearMap_ext_ket ((measProj R o).toLinearMap.comp (lowL (LowGate.X q)))
    ((lowL (LowGate.X q)).comp (measProj R o).toLinearMap) (fun b => by
      simp only [LinearMap.comp_apply, lowL_apply, ContinuousLinearMap.coe_coe]
      rw [evalL_X_ket_flipBit, MeasureClass.measProj_ket, MeasureClass.measProj_ket,
        toNat_flipBit h]
      split_ifs
      · rw [evalL_X_ket_flipBit]
      · rw [MGate.lowGate_evalL_zero_state]) ψ
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at this
  exact this

theorem sf_measProj_xStr_aux (R : Reg) (o : ℕ) (qf : ℕ → ℕ) (l : List ℕ) (hl : ∀ i ∈ l, qf i ∉ R.qubits)
    (ψ : Model.qs.State) :
    measProj R o (LowerGateClass.evalL (qs := Model.qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id) ψ) =
      LowerGateClass.evalL (qs := Model.qs) (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id)
        (measProj R o ψ) := by
  induction l generalizing ψ with
  | nil => simp [LowerGateClass.evalL_id]
  | cons i l ih =>
    rw [List.foldr_cons, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      sf_measProj_commXL R (hl i (List.mem_cons_self ..)) o ψ]

theorem sf_measProj_Att (R : Reg) (f : Form) (p : KParams) (lay : KLayout) (o : ℕ)
    (hR : ∀ q ∈ lay.cat.qubits, q ∉ R.qubits) (ψ : Model.qs.State) :
    measProj R o (sf16r2_Att Model.qs f p lay ψ) =
      sf16r2_Att Model.qs f p lay (measProj R o ψ) := by
  have hx : ∀ k ψ', measProj R o (sf_evalLin (qs := Model.qs) (sf16r2_xStr lay.cat k) ψ') =
      sf_evalLin (qs := Model.qs) (sf16r2_xStr lay.cat k) (measProj R o ψ') := by
    intro k ψ'
    show measProj R o (LowerGateClass.evalL (qs := Model.qs) (sf16r2_xStr lay.cat k) ψ') =
      LowerGateClass.evalL (qs := Model.qs) (sf16r2_xStr lay.cat k) (measProj R o ψ')
    unfold sf16r2_xStr
    apply sf_measProj_xStr_aux
    intro i hi hmem
    simp only [List.mem_filter, List.mem_range] at hi
    refine hR _ ?_ hmem
    rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hi.1)]
    exact List.getElem_mem _
  cases f with
  | b3 => rfl
  | b2r m =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]
  | b2u =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hx]

theorem sf_measProj_cl (R : Reg) (o : ℕ) (Q : Set ℕ) {ψ : Model.qs.State}
    (h : AFP12.sf_Cl Model.qs Q ψ) : AFP12.sf_Cl Model.qs Q (measProj R o ψ) := by
  have h' : CleanClosure (AFP12.sf_P0 Model.qs Q) ψ := h
  show CleanClosure (AFP12.sf_P0 Model.qs Q) _
  refine AFP12.sf_cl_map (qs := Model.qs) (fun x => measProj R o x) (fun x y => map_add _ _ _)
    (fun a x => map_smul _ _ _) (fun b hb => ?_) h'
  show CleanClosure _ (measProj R o (Model.qs.ket b))
  rw [MeasureClass.measProj_ket]
  split_ifs
  · exact CleanClosure.ket b hb
  · exact CleanClosure.zero

theorem sf_probMeas_Att (R : Reg) (o : ℕ) (f : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits f p lay)
    (hR : ∀ q ∈ lay.cat.qubits, q ∉ R.qubits) (ψ : Model.qs.State)
    (hψ : AFP12.sf_Cl Model.qs (sf16r2_catSet lay) ψ) :
    probMeas R o (sf16r2_Att Model.qs f p lay ψ) = probMeas R o ψ := by
  unfold probMeas
  rw [sf_measProj_Att R f p lay o hR,
    sf16r2_Att_norm f p lay hfit _ (sf_measProj_cl R o _ hψ)]

theorem sf_retH_foot (l : List ℕ) (acc : LowGate) :
    ∀ q ∈ (l.foldl (fun acc q => LowGate.seq (LowGate.H q) acc) acc).lowFootprint,
      q ∈ acc.lowFootprint ∨ q ∈ l := by
  induction l generalizing acc with
  | nil => intro q hq; exact Or.inl hq
  | cons a l ih =>
    intro q hq
    rcases ih _ q hq with h | h
    · simp only [LowGate.lowFootprint, Finset.mem_union, Finset.mem_singleton] at h
      rcases h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self ..)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem sf_lowSteps_foot (A : ℕ → ℕ → LowGate) (B : ℕ) (l : List ℕ)
    (hA : ∀ c ∈ l, ∀ e, ∀ q ∈ (A e c).lowFootprint, q < B) :
    ∀ e, ∀ q ∈ (lowSteps A e l).lowFootprint, q < B := by
  induction l with
  | nil => intro e q hq; simp [lowSteps, LowGate.lowFootprint] at hq
  | cons c l ih =>
    intro e q hq
    rw [lowSteps_cons] at hq
    simp only [LowGate.lowFootprint, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact hA c (List.mem_cons_self ..) e q hq
    · exact ih (fun c' hc' => hA c' (List.mem_cons_of_mem _ hc')) (e + 1) q hq

theorem sf_initY1Low_foot (y : Reg) : ∀ q ∈ (initY1Low y).lowFootprint, q ∈ y.qubits := by
  intro q hq
  unfold initY1Low at hq
  split at hq
  · simp [LowGate.lowFootprint] at hq
  · rename_i a rest hy
    simp only [LowGate.lowFootprint, Finset.mem_singleton] at hq
    rw [hq, hy]; exact List.mem_cons_self ..

/-- The printed coherent circuit lies below `layoutTop`. -/
theorem sf_coh_foot (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq).lowFootprint,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  unfold IR.HRSHybrid.ShaveCert.afCoherentHybrid coherentCircuit at hqm
  simp only [LowGate.lowFootprint, Finset.mem_union] at hqm
  rcases hqm with h | h | h | h
  · unfold hRegLow retainedHadamards at h
    rcases sf_retH_foot _ _ q h with h | h
    · simp [LowGate.lowFootprint] at h
    · exact hx q h
  · exact hd q (sf_initY1Low_foot _ q h)
  · refine sf_lowSteps_foot _ _ _ (fun c hc e q' hq' => ?_) 0 q h
    exact sf_hyb_static_foot P hP inst m hK hodd _ c
      (Shor.Readout.coprime_pow_mod _ _ inst.coprime _) hc q' hq'
  · have hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT RL.x) := hq
    have h1 := sf_N7_printed_footprint P (Gate.QFT RL.x) hws
    have h2 : q ∈ (↑((ofPolicyShaved P).lowerGate (Gate.QFT RL.x) hws).lowFootprint : Set ℕ) := by
      exact h
    have h3 := h1 h2
    refine sf_layoutTop_gt RL q (Or.inl ?_)
    simpa [Gate.qubitSupport] using h3

end CatInvHelpers

/-- N10 `hyb_coh_catinv`: printed coherent success is the same from `runState` and from `ket 0`. -/
theorem sf_hyb_coh_catinv (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) (T : ℕ → ℕ)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x) :
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq)
      (ψ := runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))) =
    probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (r := ord inst.a inst.N inst.coprime)
      (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
      (C := IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq)
      (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq).lowFootprint, q < layoutTop RL :=
    sf_coh_foot P hP inst m hK hodd hq
  have hcatfoot : ∀ q ∈ sf16r2_catSet k.lay, q ∉ (IR.HRSHybrid.ShaveCert.afCoherentHybrid P inst m hq).lowFootprint := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 := hfoot q hm
    omega
  have hR : ∀ q ∈ k.lay.cat.qubits, q ∉ RL.x.active.qubits := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 : q < layoutTop RL := sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, hm]))
    omega
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  rw [hrun]
  unfold probability_of_success
  refine Finset.sum_congr rfl (fun o _ => ?_)
  congr 1
  change MeasureClass.probMeas _ o (sf_evalL _ (sf16r2_AttK Model.qs k _)) = _
  rw [sf_AttK_comm k _ hcatfoot]
  exact sf_probMeas_Att _ o _ _ _ hfit hR _ (sf_lowGate_cl_pres _ _ hcatfoot _ hcl0)

/-! ## N11 / N12 measured -/

/-- N11 `hyb_rounds`: generic `lowRounds` telescoping on a invariant set of states. -/
theorem sf_hyb_rounds (K P : ℕ → LowGate) (c m : ℕ) (ψ0 : Model.qs.State)
    (Inv : Model.qs.State → Prop) (δ : ℕ → ℝ)
    (hK : ∀ j < m, ∀ φ, Inv φ → ‖sf_evalL (K j) φ - sf_evalL (P j) φ‖ ≤ δ j * ‖φ‖)
    (hInv : ∀ j < m, ∀ r, Inv (sf_evalL (LowGate.H c) (((lowRounds P c j).eval (MState.init ψ0)) r))) :
    Readout.l2 m ((lowRounds K c m).eval (MState.init ψ0) - (lowRounds P c m).eval (MState.init ψ0)) ≤
      (∑ j ∈ Finset.range m, δ j) * ‖ψ0‖ := by
  have hR1 : ∀ j φ r, ‖(fun (j : ℕ) => Readout.exactPhase (qs := Model.qs) c j) j r φ‖ ≤ ‖φ‖ := by
    intro j φ r
    simp only [Readout.exactPhase, Readout.lowL_apply]
    exact (norm_evalL_phase _ _ _).le
  have hv1 : ∀ j, Readout.l2 j ((lowRounds P c j).eval (MState.init ψ0)) = ‖ψ0‖ := by
    intro j
    induction j with
    | zero =>
      have : (lowRounds P c 0).eval (MState.init ψ0) = MState.init ψ0 := by
        funext r; simp [lowRounds, MLowGate.eval, LowerGateClass.evalL_id]
      rw [this, Readout.l2_init]
    | succ k ih =>
      have eP : (lowRounds P c (k + 1)).eval (MState.init ψ0) =
          (lowRound c (P k) k).eval ((lowRounds P c k).eval (MState.init ψ0)) := rfl
      rw [eP, lowRound_eval, linRound, Readout.l2_roundTail, ← ih]
      refine Readout.l2_eq_of_branch_eq k _ _ fun r _ => ?_
      simp only [Readout.exactPhase, Readout.lowL_apply]
      erw [norm_evalL_phase]
      exact (ArithmeticAQFT.evalLow_norm _ _).trans (norm_eval_gate _ _)
  induction m with
  | zero =>
    have := Readout.l2_le_of_branch_le 0
      ((lowRounds K c 0).eval (MState.init ψ0) - (lowRounds P c 0).eval (MState.init ψ0))
      (MState.init ψ0) 0 fun r _ => by
        simp [lowRounds, MLowGate.eval, LowerGateClass.evalL_id]
    simpa using this
  | succ k ih =>
    have ih' := ih (fun j hj φ hφ => hK j (by omega) φ hφ) (fun j hj r => hInv j (by omega) r)
    have eK : (lowRounds K c (k + 1)).eval (MState.init ψ0) =
        (lowRound c (K k) k).eval ((lowRounds K c k).eval (MState.init ψ0)) := rfl
    have eP : (lowRounds P c (k + 1)).eval (MState.init ψ0) =
        (lowRound c (P k) k).eval ((lowRounds P c k).eval (MState.init ψ0)) := rfl
    rw [eK, eP, lowRound_eval, lowRound_eval, linRound, linRound, ← Readout.MGate_eval_sub, Readout.l2_roundTail]
    set u := (lowRounds K c k).eval (MState.init ψ0) with hu
    set v := (lowRounds P c k).eval (MState.init ψ0) with hv
    set A : MState Model.qs := fun r => Readout.exactPhase c k r (Readout.lowL (K k) (Model.qs.eval (Gate.H c) ((u - v) r)))
      with hA
    set B : MState Model.qs := fun r => Readout.exactPhase c k r (Readout.lowL (K k) (Model.qs.eval (Gate.H c) (v r))
      - Readout.lowL (P k) (Model.qs.eval (Gate.H c) (v r))) with hB
    have hsplit : (fun r => Readout.exactPhase c k r (Readout.lowL (K k) (Model.qs.eval (Gate.H c) (u r))))
        - (fun r => Readout.exactPhase c k r (Readout.lowL (P k) (Model.qs.eval (Gate.H c) (v r)))) = A + B := by
      funext r
      simp only [hA, hB, Pi.sub_apply, Pi.add_apply, Readout.gate_eval_sub, map_sub]
      abel
    rw [hsplit]
    have hAle : Readout.l2 k A ≤ 1 * Readout.l2 k (u - v) := Readout.l2_le_of_branch_le k _ _ 1 fun r hr => by
      refine (hR1 k _ r).trans ((ArithmeticAQFT.evalLow_norm _ _).le.trans ?_)
      rw [norm_eval_gate, one_mul]
    have hBle : Readout.l2 k B ≤ δ k * Readout.l2 k v := Readout.l2_le_of_branch_le k _ _ (δ k) fun r hr => by
      refine (hR1 k _ r).trans ?_
      have hI : Inv (Model.qs.eval (Gate.H c) (v r)) := by
        have := hInv k (by omega) r
        unfold sf_evalL at this
        rwa [LowerGateClass.evalL_H] at this
      have h1 := hK k (by omega) _ hI
      simp only [Readout.lowL_apply]
      rw [norm_eval_gate] at h1
      exact h1
    have hsum : Readout.l2 k (A + B) ≤ Readout.l2 k A + Readout.l2 k B := Readout.l2_add_le k A B
    have hδ : δ k * Readout.l2 k v = δ k * ‖ψ0‖ := by rw [hv, hv1 k]
    rw [Finset.sum_range_succ]
    nlinarith

section MeasHelpers
open Readout

theorem sf_l2_linImpl_eq (c : ℕ) (T : ℕ → Model.qs.State →ₗ[ℂ] Model.qs.State)
    (R : ℕ → Record → Model.qs.State →ₗ[ℂ] Model.qs.State) (ψ0 : Model.qs.State) (m : ℕ)
    (hT : ∀ j φ, ‖T j φ‖ = ‖φ‖) (hR : ∀ j r φ, ‖R j r φ‖ = ‖φ‖) :
    l2 m (linImpl c T R m (MState.init ψ0)) = ‖ψ0‖ := by
  induction m with
  | zero => exact l2_init ψ0
  | succ k ih =>
    show l2 (k + 1) (linRound c (T k) (R k) (linImpl c T R k (MState.init ψ0))) = _
    rw [linRound, l2_roundTail, ← ih]
    exact l2_eq_of_branch_eq k _ _ (fun r _ => by
      show ‖R k r (T k (Model.qs.eval (Gate.H c) _))‖ = _
      rw [hR, hT, norm_eval_gate])

theorem sf_l2_measuredCircuit (y : Reg) (U : ℕ → LowGate) (c m : ℕ) (ψ0 : Model.qs.State) :
    l2 m ((measuredCircuit y U c m).eval (MState.init ψ0)) = ‖ψ0‖ := by
  rw [measuredCircuit_eval, lowRounds_eval]
  exact (sf_l2_linImpl_eq c (fun j => lowL (U j)) (fun j => exactPhase c j) _ m
    (fun j φ => sf_N1_norm (U j) φ) (fun j r φ => norm_evalL_phase _ _ φ)).trans (norm_eval_gate _ _)

theorem sf_lowRounds_supp (U : ℕ → LowGate) (c B : ℕ) (hc : c < B)
    (hU : ∀ j, ∀ q ∈ (U j).lowFootprint, q < B) :
    ∀ m, ∀ q ∈ (lowRounds U c m).lowSupport, q < B := by
  intro m
  induction m with
  | zero => intro q hq; simp [lowRounds, MLowGate.lowSupport, LowGate.lowFootprint] at hq
  | succ k ih =>
    intro q hq
    simp only [lowRounds, lowRound, MLowGate.lowSupport, Finset.mem_union, LowGate.lowFootprint,
      Finset.mem_singleton] at hq
    rcases hq with h | h | h | h | h | h
    · exact ih q h
    · rw [h]; exact hc
    · exact hU k q h
    · rw [h]; exact hc
    · rw [h]; exact hc
    · rw [h]; exact hc

/-- The printed measured circuit lies below `layoutTop`. -/
theorem sf_meas_foot (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) :
    ∀ q ∈ (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hqm
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hx : ∀ q ∈ RL.x.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inl (by simp [ExtReg.ownedQubits, h]))
  have hd : ∀ q ∈ RL.data.active.qubits, q < layoutTop RL := fun q h =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, h])))
  have hctrl : PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m ∈ RL.x.active.qubits := by
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    rw [this]; exact List.mem_cons_self ..
  unfold IR.HRSHybrid.ShaveCert.afMeasuredHybrid measuredCircuit at hqm
  simp only [MLowGate.lowSupport, Finset.mem_union] at hqm
  rcases hqm with h | h
  · exact hd q (sf_initY1Low_foot _ q h)
  · exact sf_lowRounds_supp _ _ _ (hx _ hctrl)
      (fun j q' hq' => sf_hyb_static_foot P hP inst m hK hodd _ _
        (Shor.Readout.coprime_pow_mod _ _ inst.coprime _) hctrl q' hq') _ q h

theorem sf_MState_init_Att (f : Form) (p : KParams) (lay : KLayout) (w : Model.qs.State) :
    MState.init (sf16r2_Att Model.qs f p lay w) = fun r => sf16r2_Att Model.qs f p lay (MState.init w r) := by
  funext r
  unfold MState.init
  split_ifs
  · rfl
  · exact (map_zero _).symm

end MeasHelpers

/-- N12(a): both circuits have `l2 = 1` from `runState`. -/
theorem sf_hyb_meas_l2_one (P : ShorLoweringPolicy) (_hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1) :
    Readout.l2 (Reference.referenceXWidth inst)
      ((afMeasuredHybridK P σ p inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 ∧
    Readout.l2 (Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
          (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) = 1 := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  constructor
  · unfold afMeasuredHybridK
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]
  · unfold IR.HRSHybrid.ShaveCert.afMeasuredHybrid
    dsimp only
    rw [sf_l2_measuredCircuit, hnorm]

/-- N12(b): printed measured success is the same from `runState` and from `ket 0`. -/
theorem sf_hyb_meas_catinv (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hK : KickSizeOK inst m) (hodd : inst.N % 2 = 1) (T : ℕ → ℕ) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
        (MState.init (runState Model.qs (hybridRun P σ p inst m) (RegEncoding.zero (Basis := Model.qs.Basis))))) =
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
      (Reference.referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ Reference.referenceXWidth inst)
      ((IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
        (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))) := by
  obtain ⟨hF, ht, hcat, htop, hfit, hrun, hnorm⟩ := sf_hyb_run_facts P σ p hσ inst m .gadget
  set k := hybridRun P σ p inst m .gadget with hk
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m with hRL
  have hfoot : ∀ q ∈ (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).lowSupport, q < layoutTop RL :=
    sf_meas_foot P hP inst m hK hodd
  have hcatfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).lowSupport := by
    intro q hq' hm
    have h1 := hcat q (List.mem_append_left _ hq')
    have h2 := hfoot q hm
    omega
  have hcl0 : AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hinitcl : ∀ r, AFP12.sf_Cl Model.qs (sf16r2_catSet k.lay)
      (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))) r) := by
    intro r
    unfold MState.init
    split_ifs
    · exact hcl0
    · exact CleanClosure.zero
  rw [hrun]
  refine Readout.probability_of_success_M_congr _ _ _ _ _ (fun rec => ?_)
  unfold recordProb
  have e1 := sf_MState_init_Att (sf_catForm k.σ) k.p k.lay
    (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))
  have e2 := sf16r2_Att_comm_M_proof (qs := Model.qs) (sf_catForm k.σ) k.p k.lay
    (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m) hcatfoot
    (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis))))
  have hcl1 := sf_mlow_cl_pres (IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m) (sf16r2_catSet k.lay)
    hcatfoot _ hinitcl rec
  change ‖(IR.HRSHybrid.ShaveCert.afMeasuredHybrid P inst m).eval
      (MState.init (sf16r2_Att Model.qs (sf_catForm k.σ) k.p k.lay _)) rec‖ ^ 2 = _
  rw [e1, e2]
  dsimp only
  exact congrArg (fun t => t ^ 2) (sf16r2_Att_norm (sf_catForm σ) p k.lay hfit _ hcl1)

section LKhB
open IR.HRSHybrid.ShaveKick

/-- `sf_HKPL_scaledCT`'s premise `hB` at `B = layoutTop RL`: the hybrid run's idle index, transient, carries and
catalyst all sit at or above the layout's top, for every policy, instance, precision and mode (both readouts share
`hybridRun`). -/
theorem lk_hybrid_hB (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (md : KMode) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m
    let k := hybridRun P σ p inst m md
    ∀ q, (q = k.lay.tIdle ∨ q = k.lay.t ∨ q ∈ k.lay.car.qubits ∨ q ∈ k.lay.cat.qubits) → layoutTop RL ≤ q := by
  intro RL k q hq
  have h := sf_runLayout_ge σ p (layoutTop RL) none
  rcases hq with h1 | h1 | h1 | h1
  · rw [h1]; exact h.2
  · rw [h1]; show layoutTop RL ≤ (runLayout σ p (layoutTop RL) none).t
    have := h.2; simpa [runLayout, KLayout.above] using this
  · exact h.1 q (List.mem_append_right _ h1)
  · exact h.1 q (List.mem_append_left _ h1)

end LKhB

end SF16

/-! ## N13 / N14 finals -/

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF
end Shor
