/-
Provenance (VE-P21 promotion bridge, lane ve2; owner APPROVED 2026-12-14). `sf_runs/VE-P21/run1/lean/Final.lean`:
route B v2 sketch-first run on `wb-frozen-VE2l` at 771a292e9. CHECK 1/1, `Shor.W1.Setup.sf_step4_swap` kernel-checked,
banned [], axioms [propext, Classical.choice, Quot.sound]. FID and both reference judges found it faithful; the transcript
flags were reviewed (scratch files and its own directories). Claim C1: `Setup.Step4SwapClaim` (W1's sharp window bound
survives any step-4 gate agreeing with `G4` on `GoodK` with a clean workspace `R` outside the window and keeping
blocks). Verbatim, except for the reference-name alias in `Shor.VE2.Reference` (`packages/VE-P21/_judge/Reference.lean`)
and the pinned `#guard_msgs` axiom check appended.
-/
/-
VE-P21 skeleton: `Step4SwapClaim` by re-running W1's sharp window proof with step 4 replaced by `G4'`.
Sources: W1/Sharp.lean (window_bound_sharp, modMul_step_sharp), W1/Window.lean (block_agree, decompose, err_cc,
ideal_cc), W1/Alg1W/FinalModMul.lean (modMul_approx_valid_dist_sharp), W1/Alg1W/Step34Exact.lean
(alg1_step34_reference_exact), W1/Alg1W/Algorithm1Expansion.lean (alg1_trace_of_valid).
Key idea: conjugate `G4'` by `X = xorConst Lj (Tj v)` (G4X) so the lookup commutes through it (KeepsBlocks alone
does not give `piece_xor`); G4X agrees with W1's `G4` on GoodK kets with R clean.
-/
import ForShor.Extensions.VE2.WinParts
import ForShor.Extensions.W1.Alg1W.FinalModMul
import ForShor.Extensions.W1.Alg1W.Step34Exact

open Shor Shor.W1 Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup
open Shor.W1.Lookup (xorConst)

namespace Shor.W1.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- Block-`v` conjugate of `G4'` by the lookup xor `X = xorConst Lj (Tj v)`. -/
noncomputable def sf_G4X (v : ℕ) (G4' : Gate) : Gate :=
  xorConst s.Lj (s.Tj v) ;; G4' ;; xorConst s.Lj (s.Tj v)

/-- Block `v` of the valid inputs with the extra workspace `R` clean. -/
def sf_BlkR (R : Reg) (v : ℕ) (b : qs.Basis) : Prop := s.Blk (qs := qs) v b ∧ RegEncoding.toNat R b = 0

/-- ForShor's staged core of `s.cfg v` (at free window `ε`) with step 4 replaced by `G`:
`U1 ;; U2 ;; step3 ;; G ;; U5`. -/
noncomputable def sf_stage {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (v : ℕ) (G : Gate) :
    Gate :=
  Alg1W.ModMulConfig.U1 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h) ;;
  Alg1W.ModMulConfig.U2 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h) ;;
  step3 s.env.N (s.env.data.grow 1) s.env.scratch s.flag ;; G ;;
  Alg1W.ModMulConfig.U5 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h)

theorem sf_xorWrite_toNat (m : ℕ) (hm : m < ASize s.Lj) (c : qs.Basis) :
    RegEncoding.toNat s.Lj (Lookup.xorWrite s.Lj m c) = RegEncoding.toNat s.Lj c ^^^ m := by
  unfold Lookup.xorWrite
  rw [RegEncoding.toNat_writeNat_of_lt _ _ _
    (Lookup.xor_lt_ASize _ (RegEncoding.toNat_lt_ASize _ _) hm)]

theorem sf_reg_xor (m : ℕ) (c : qs.Basis) (r : Reg) (hr : ∀ q ∈ r.qubits, s.own q) :
    RegEncoding.toNat r (Lookup.xorWrite s.Lj m c) = RegEncoding.toNat r c :=
  Lookup.toNat_xorWrite_disjoint (fun q h1 h2 => s.L_not_own h2 (hr q h1)) m c

theorem sf_goodK_xor (ε : ℝ) (m : ℕ) (c : qs.Basis) :
    s.GoodK ε (Lookup.xorWrite s.Lj m c) ↔ s.GoodK ε c := by
  have hd : ∀ q ∈ (s.env.data.grow 1).active.qubits, s.own q := fun q h => Or.inl (s.dataGrow_owned h)
  have hw : ∀ q ∈ s.env.work.active.qubits, s.own q := fun q h => Or.inr (Or.inl (s.work_owned h))
  have hsa : ∀ q ∈ s.env.scratch.active.qubits, s.own q := fun q h =>
    Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  have hdn : ∀ q ∈ ((s.env.data.grow 1).newBits 1).qubits, s.own q := fun q h =>
    Or.inl (List.mem_append_right _ (by
      simp only [ExtReg.newBits, ExtReg.grow, ExtReg.remainingReserve, Reg.take, Reg.drop] at h
      exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have hwn : ∀ q ∈ (s.env.work.newBits 1).qubits, s.own q := fun q h =>
    Or.inr (Or.inl (List.mem_append_right _ (by
      simp only [ExtReg.newBits, Reg.take] at h
      exact List.mem_of_mem_take h)))
  have hsn : ∀ q ∈ (s.env.scratch.newBits 1).qubits, s.own q := fun q h =>
    Or.inr (Or.inr (Or.inl (List.mem_append_right _ (by
      simp only [ExtReg.newBits, Reg.take] at h
      exact List.mem_of_mem_take h))))
  unfold GoodK ExtReg.FreshFor FreshZero
  rw [s.sf_reg_xor qs m c _ hdn, s.sf_reg_xor qs m c _ hwn, s.sf_reg_xor qs m c _ hsa,
    s.sf_reg_xor qs m c _ hsn, s.sf_reg_xor qs m c _ hd, s.sf_reg_xor qs m c _ hw]

variable [GateSemanticsFacts qs]

/-- N7. Conjugation keeps the block structure (Lj restored, A/anc/Fresh untouched). -/
theorem sf_keepsBlocks_G4X (v : ℕ) (G4' : Gate) (hK : s.KeepsBlocks qs G4') :
    s.KeepsBlocks qs (s.sf_G4X v G4') := by
  intro b
  have hm := s.Tj_ASize v
  obtain ⟨c', hc', hA, hL, hanc, hF⟩ := hK (Lookup.xorWrite s.Lj (s.Tj v) b)
  refine ⟨Lookup.xorWrite s.Lj (s.Tj v) c', ?_, ?_, ?_, ?_, ?_⟩
  · unfold sf_G4X
    simp only [QSemantics.eval_seq, Lookup.eval_xorConst_ket _ hm, hc']
  · rw [Lookup.toNat_xorWrite_disjoint s.A_Lj, hA, Lookup.toNat_xorWrite_disjoint s.A_Lj]
  · rw [s.sf_xorWrite_toNat qs _ hm, hL, s.sf_xorWrite_toNat qs _ hm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rw [Lookup.toNat_xorWrite_disjoint s.Lj_anc.symm, hanc, Lookup.toNat_xorWrite_disjoint s.Lj_anc.symm]
  · have h1 : ∀ c : qs.Basis, s.Fresh (Lookup.xorWrite s.Lj (s.Tj v) c) ↔ s.Fresh c := fun c => by
      unfold Fresh
      refine forall_congr' fun q => imp_congr_right fun hq => ?_
      rw [Lookup.bit_xorWrite_out _ _ _ (s.freshQ_free hq).2]
    rw [h1, hF, h1]

/-- N8. `G4X` agrees with W1's step 4 on the good kets with `R` clean (`piece_xor (piece_G4)`, GoodK and `R`
are `Lj`-independent: `Lj` is outside own/R; `Tj v < ASize Lj`). -/
theorem sf_G4X_eq_G4 (ε : ℝ) (R : Reg) (hR : ∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits)
    (v : ℕ) (_hv : v ∈ Finset.range (2 ^ s.A.width)) (G4' : Gate)
    (hG : ∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 →
      qs.eval G4' (qs.ket b) = qs.eval s.G4 (qs.ket b)) :
    ∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 →
      qs.eval (s.sf_G4X v G4') (qs.ket b) = qs.eval s.G4 (qs.ket b) := by
  intro b hb hRb
  have hm := s.Tj_ASize v
  have hc : s.A.get ⟨0, s.A_pos⟩ ∈ s.A.qubits := s.A_get_mem _
  have hGc := hG (Lookup.xorWrite s.Lj (s.Tj v) b) ((s.sf_goodK_xor qs ε _ b).2 hb)
    (by rw [Lookup.toNat_xorWrite_disjoint (fun q h1 h2 => (hR q h1).2.2.1 h2), hRb])
  unfold sf_G4X
  simp only [QSemantics.eval_seq, Lookup.eval_xorConst_ket _ hm] at hGc ⊢
  rw [hGc, ← Lookup.eval_xorConst_ket _ hm, s.piece_xor (s.piece_G4 _) hc,
    Lookup.eval_xorConst_xorConst, Nat.xor_self, Lookup.eval_xorConst_zero]
omit [GateSemanticsFacts qs] in
/-- N5. Decomposition of the `R`-clean valid span into address blocks (copy of `Setup.decompose` carrying `R=0`). -/
theorem sf_decompose_R (R : Reg) {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, (s.Valid qs b ∧ RegEncoding.toNat R b = 0) ∧ φ = qs.ket b}) :
    ∃ comp : ℕ → qs.State, (∀ v, CleanClosure (s.sf_BlkR qs R v) (comp v)) ∧
      ψ = ∑ v ∈ Finset.range (2 ^ s.A.width), comp v := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨fun u => if u = RegEncoding.toNat s.A b then qs.ket b else 0, fun u => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact CleanClosure.ket b ⟨⟨hb.1, h.symm⟩, hb.2⟩
      · exact CleanClosure.zero
    · rw [Finset.sum_ite_eq', ite_eq_left]
      exact Finset.mem_range.2 (by simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize s.A b)
  | zero => exact ⟨fun _ => 0, fun _ => CleanClosure.zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h₁, rfl⟩ := hx
    obtain ⟨c₂, h₂, rfl⟩ := hy
    exact ⟨fun v => c₁ v + c₂ v, fun v => CleanClosure.add (h₁ v) (h₂ v),
      Finset.sum_add_distrib.symm⟩
  | smul a x _ hx =>
    obtain ⟨c, h, rfl⟩ := hx
    exact ⟨fun v => a • c v, fun v => CleanClosure.smul a (h v), Finset.smul_sum⟩

theorem sf_stage_eval {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (v : ℕ) (G : Gate)
    (ψ : qs.State) :
    qs.eval (s.sf_stage qs h v G) ψ =
      qs.eval (Gate.adj s.GH) (qs.eval (Gate.adj (s.P5 v)) (qs.eval s.GQ5 (qs.eval G
        (qs.eval s.G3 (qs.eval s.G2 (qs.eval s.GQ1 (qs.eval (s.P1 v) (qs.eval s.GH ψ)))))))) := by
  have hmod : step5Constant (s.K v) s.env.N % s.env.N = s.T₂ v := Nat.mod_eq_of_lt (s.T₂_lt v)
  have e : s.sf_stage qs h v G =
      (s.GH ;; s.P1 v ;; s.GQ1) ;; s.G2 ;; s.G3 ;; G ;;
        Gate.adj (s.GH ;; s.P5 v ;; IQFT s.ws5.zExt) := by
    simp only [sf_stage, Alg1W.ModMulConfig.U1, Alg1W.ModMulConfig.U2, Alg1W.ModMulConfig.U5, Sharp.cfgW, cfg,
      step1, step5, hmod, step2]
    rfl
  rw [e]
  simp only [eval_seq]
  rw [eval_adj_seq s.GH (s.P5 v ;; IQFT s.ws5.zExt) (H_reg_noIdeal _) rfl,
    eval_adj_seq (s.P5 v) (IQFT s.ws5.zExt) rfl rfl]
  rfl

theorem sf_kb_sec {G : Gate} (hK : s.KeepsBlocks qs G) {v T : ℕ} {ψ : qs.State}
    (h : CleanClosure (s.Sec v T) ψ) : CleanClosure (s.Sec v T) (qs.eval G ψ) := by
  refine cc_map (evalL G) (fun b hb => ?_) h
  obtain ⟨b', e, h1, h2, h3, h4⟩ := hK b
  rw [evalL_apply, e]
  refine CleanClosure.ket _ ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hb.1
  · rw [h3]; exact hb.2.1
  · rw [h2]; exact hb.2.2.1
  · exact h4.mpr hb.2.2.2

variable [LowerGateClass qs]

/-- N6. Block agreement with G4X. -/
theorem sf_block_agree {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (v : ℕ) (G4' : Gate)
    (hK : s.KeepsBlocks qs G4') {ψ : qs.State} (hψ : CleanClosure (s.Sec v 0) ψ) :
    qs.eval (s.WG4 G4') ψ = qs.eval (s.sf_stage qs h v (s.sf_G4X v G4')) ψ := by
  have hc : s.ctrl v ∈ s.A.qubits := s.A_get_mem _
  have hAF : ∀ {T : ℕ} {φ : qs.State}, CleanClosure (s.Sec v T) φ → CleanClosure s.AF φ :=
    fun hφ => cc_mono (fun _ hb => ⟨hb.2.1, hb.2.2.2⟩) hφ
  have h1 := s.piece_sec (s.piece_GH (s.ctrl v)) hψ
  have h2 := s.piece_sec (s.piece_P1 v) h1
  have h3 := s.piece_sec (s.piece_GQ1 (s.ctrl v)) h2
  have h4 := s.piece_sec (s.piece_G2 (s.ctrl v)) h3
  have h5 := s.piece_sec (s.piece_G3 (s.ctrl v)) h4
  set y := qs.eval s.G3 (qs.eval s.G2 (qs.eval s.GQ1 (qs.eval (s.P1 v) (qs.eval s.GH ψ)))) with hy
  have hXy := s.xor_sec (s.Tj_ASize v) h5
  rw [Nat.zero_xor] at hXy
  have hz := s.sf_kb_sec qs hK hXy
  set z := qs.eval G4' (qs.eval (xorConst s.Lj (s.Tj v)) y) with hzdef
  have hw := s.xor_sec (s.Tj_ASize v) hz
  rw [Nat.xor_self] at hw
  set w := qs.eval (xorConst s.Lj (s.Tj v)) z with hwdef
  have hzw : z = qs.eval (xorConst s.Lj (s.Tj v)) w := by
    rw [hwdef, Lookup.eval_xorConst_xorConst, Nat.xor_self, Lookup.eval_xorConst_zero]
  have h7 := s.piece_sec (s.piece_GQ5 (s.ctrl v)) hw
  have h8 := s.piece_sec (s.piece_P5 v) h7
  have h9 := s.piece_sec (Piece.adj (s.piece_GH (s.ctrl v))) h8
  have hstage : qs.eval (s.sf_G4X v G4') y = w := by
    simp only [sf_G4X, eval_seq]
    rfl
  rw [sf_stage_eval, hstage]
  have hl : qs.eval (s.WG4 G4') ψ = qs.eval s.LKJ (qs.eval (Gate.adj s.GH) (qs.eval s.U5g (qs.eval s.GQ5
      (qs.eval G4' (qs.eval s.G3 (qs.eval s.G2 (qs.eval s.GQ1 (qs.eval s.U1g (qs.eval s.GH
        (qs.eval s.LKJ ψ)))))))))) := by
    simp only [WG4, eval_seq]
  have hL0 : qs.eval s.LKJ ψ = qs.eval (xorConst s.Lj (s.Tj v)) ψ := by
    rw [LKJ, s.lookup_on_block _ (fun a _ => s.Tj_ASize a) hψ]
  have h1x := s.xor_sec (s.Tj_ASize v) h1
  rw [Nat.zero_xor] at h1x
  have h7x := s.xor_sec (s.Tj_ASize v) h7
  rw [Nat.zero_xor] at h7x
  rw [hl, hL0, s.piece_xor (s.piece_GH _) hc, s.U1g_eq (hAF h1x), s.U1_xor v h1,
    s.piece_xor (s.piece_GQ1 _) hc, s.piece_xor (s.piece_G2 _) hc, s.piece_xor (s.piece_G3 _) hc, ← hzdef, hzw,
    s.piece_xor (s.piece_GQ5 _) hc, s.U5g_eq (hAF h7x), s.U5_xor v h7,
    s.piece_xor (Piece.adj (s.piece_GH _)) hc]
  rw [LKJ, s.lookup_on_block _ (fun a _ => s.Tj_ASize a) (s.xor_sec (s.Tj_ASize v) h9),
    Lookup.eval_xorConst_xorConst, Nat.xor_self, Lookup.eval_xorConst_zero]

omit [LowerGateClass qs] in
/-- N6'. The error of block `v` stays in `{A = v}` (copy of `err_cc` using KeepsBlocks for the G4X stage). -/

theorem sf_keeps_addr {G : Gate} (hK : s.KeepsBlocks qs G) {v : ℕ} {ψ : qs.State}
    (hψ : CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v) ψ) :
    CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v) (qs.eval G ψ) := by
  refine cc_map (evalL (qs := qs) G) (fun b hb => ?_) hψ
  obtain ⟨b', hb', hA, -⟩ := hK b
  rw [evalL_apply, hb']
  exact CleanClosure.ket _ (hA.trans hb)

/-- N6'. The error of block `v` stays in `{A = v}` (copy of `err_cc` using KeepsBlocks for the G4X stage). -/
theorem sf_err_cc {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (R : Reg) (v : ℕ) (G4' : Gate)
    (hK : s.KeepsBlocks qs G4') {ψ : qs.State} (hψ : CleanClosure (s.sf_BlkR qs R v) ψ) :
    CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v)
      (qs.eval (s.WG4 G4') ψ - qs.eval s.idealWindow ψ) := by
  have hB : CleanClosure (s.Blk (qs := qs) v) ψ := cc_mono (fun _ hb => hb.1) hψ
  rw [s.sf_block_agree qs h v G4' hK (s.Blk_sec hB), s.ideal_cc hB]
  refine cc_sub ?_ (s.ideal_addr hB)
  have hA := cc_mono (fun _ hb => hb.2) hB
  unfold sf_stage
  simp only [eval_seq]
  have p1 : s.piece (s.ctrl v) (Alg1W.ModMulConfig.U1 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h)) :=
    (piece_H _).seq ((piece_CPPU1 s.env.circuit_workspace _ _).seq (piece_IQFT1 s.env.circuit_workspace _))
  have p2 : s.piece (s.ctrl v) (Alg1W.ModMulConfig.U2 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h)) :=
    piece_step2 s.env.circuit_workspace s.env.N _
  have p5 : s.piece (s.ctrl v) (Alg1W.ModMulConfig.U5 (Basis := qs.Basis) (Sharp.cfgW (s.cfg v) h)) :=
    ((piece_H _).seq ((piece_CPPU5 s.env.circuit_workspace _ _).seq (piece_IQFT5 s.env.circuit_workspace _))).adj
  exact s.piece_addr p5 (s.sf_keeps_addr qs (s.sf_keepsBlocks_G4X qs v G4' hK)
    (s.piece_addr (piece_step3 s.env.N (s.ctrl v)) (s.piece_addr p2 (s.piece_addr p1 hA))))


end Shor.W1.Setup


namespace Shor.W1.Alg1W

open Shor

private lemma sf_disj_newBits_self (e : ExtReg) (n : ℕ) : Shor.Disjoint (e.newBits n) e.active := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hqNew hqActive
  have h := e.active_reserve_disjoint
  rw [Shor.Disjoint, List.disjoint_left] at h
  exact h hqActive (List.mem_of_mem_take hqNew)

private lemma sf_disj_newBits_owned (x z : ExtReg) (n : ℕ) (h : ExtReg.OwnedDisjoint x z) :
    Shor.Disjoint (x.newBits n) z.active := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hqx hqz
  rw [ExtReg.OwnedDisjoint, List.disjoint_left] at h
  exact h (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inr (List.mem_of_mem_take hqx))
    (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hqz)

private lemma sf_disj_active_owned (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z) :
    Shor.Disjoint x.active z.active := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hqx hqz
  rw [ExtReg.OwnedDisjoint, List.disjoint_left] at h
  exact h (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hqx)
    (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hqz)

private lemma sf_take_two_tail {α : Type*} (xs : List α) : (xs.take 2).tail = xs.tail.take 1 := by
  cases xs with
  | nil => simp
  | cons _ xs => cases xs <;> simp

private lemma sf_fresh_grow {Basis : Type*} [RegEncoding Basis] (e : ExtReg) (b : Basis)
    (hcap : e.CanGrow 2) (hfresh : e.FreshFor 2 b) : (e.grow 1).FreshFor 1 b := by
  unfold ExtReg.FreshFor FreshZero at hfresh ⊢
  let r2 : Reg := e.newBits 2
  have hr2 : regSize r2 = 2 := by simpa [r2] using Gate.ExtReg.newBits_size e 2 hcap
  let m : SplitPoint r2 := ⟨1, by omega⟩
  have hsplit := RegEncoding.toNat_split (r := r2) (m := m) (b := b)
  have hright : splitRight r2 m = (e.grow 1).newBits 1 := by
    simp [r2, m, splitRight, ExtReg.grow, ExtReg.newBits, ExtReg.remainingReserve, Reg.drop, Reg.take,
      sf_take_two_tail]
  have hr2zero : RegEncoding.toNat r2 b = 0 := by simpa [r2] using hfresh
  dsimp at hsplit
  rw [hr2zero] at hsplit
  have hzero : RegEncoding.toNat (splitRight r2 m) b = 0 := by
    have hmul : ASize (splitLeft r2 m) * RegEncoding.toNat (splitRight r2 m) b = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with hleft | hrightZero
    · have hpos : 0 < ASize (splitLeft r2 m) := by simp [ASize]
      omega
    · exact hrightZero
  simpa [hright] using hzero

lemma sf_toNat_b3 {Basis : Type*} [RegEncoding Basis] (r xext work flagR : Reg)
    (hX : Shor.Disjoint r xext) (hW : Shor.Disjoint r work) (hF : Shor.Disjoint r flagR)
    (b : Basis) (t s red cmp : ℕ) :
    RegEncoding.toNat r (RegEncoding.writeNat flagR cmp (RegEncoding.writeNat xext red
      (RegEncoding.writeNat xext s (RegEncoding.writeNat work t b)))) = RegEncoding.toNat r b := by
  rw [RegEncoding.toNat_left_write_right r flagR hF, RegEncoding.toNat_left_write_right r xext hX,
    RegEncoding.toNat_left_write_right r xext hX, RegEncoding.toNat_left_write_right r work hW]

end Shor.W1.Alg1W

namespace Shor.W1.Alg1W

open Shor

lemma sf_red_mod (N a : ℕ) (P : Prop) [Decidable P] (hP : P ↔ N ≤ a) (h : a < 2 * N) :
    (if P then a - N else a) = a % N := by
  by_cases hov : N ≤ a
  · rw [ite_eq_left (hP.mpr hov), Nat.mod_eq_sub_mod hov, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right (fun hp => hov (hP.mp hp)), Nat.mod_eq_of_lt (by omega)]

lemma sf_window (N D M' M t β ε : ℝ) (hMM : M' = M) (hN : 0 < N) (hcap : N ≤ D) (hM : 0 < M) (hε : 0 < ε)
    (h : |β / N - t / M'| < ε / D) : |N * t / M - β| ≤ ε := by
  rw [hMM] at h
  have hD : 0 < D := lt_of_lt_of_le hN hcap
  have key : N * t / M - β = -(N * (β / N - t / M)) := by field_simp; ring
  rw [key, abs_neg, abs_mul, abs_of_pos hN]
  calc N * |β / N - t / M| ≤ N * (ε / D) := mul_le_mul_of_nonneg_left h.le hN.le
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hD]; nlinarith

/-- The step-3 output of a reference ket is a single ket that is good for step 4 (`GoodK` in `cfg` terms),
and agrees with `b` on every register disjoint from `xext`, `work`, `flag`. -/
lemma sf_step3_good (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] {ε : ℝ}
    (cfg : ModMulConfig ε) (ψ : qs.State) (tr : Alg1Trace qs cfg ψ) (b : qs.Basis) (hb : b ∈ tr.support)
    (t : Fin (ASize cfg.env.work.active)) (ht : t ∈ alg1GoodLabels cfg b) (hphase_ne : tr.phaseCoeff b t ≠ 0) :
    ∃ b3 : qs.Basis,
      qs.eval (step3 cfg.env.N (cfg.env.data.grow 1) cfg.env.scratch cfg.flag)
        (qs.ket (RegEncoding.writeNat (cfg.env.data.grow 1).active (alg1Step2Value cfg b)
          (RegEncoding.writeNat cfg.env.work.active t.1 b))) = qs.ket b3 ∧
      ((cfg.env.data.grow 1).FreshFor 1 b3 ∧ cfg.env.work.FreshFor 1 b3 ∧
        RegEncoding.toNat cfg.env.scratch.active b3 = 0 ∧ cfg.env.scratch.FreshFor 1 b3 ∧
        ∃ x β : ℕ, x < cfg.env.N ∧ β < cfg.env.N ∧
          RegEncoding.toNat (cfg.env.data.grow 1).active b3 = (x + β) % cfg.env.N ∧
          (1 ≤ x ∨ RegEncoding.toNat cfg.env.work.active b3 = 0) ∧
          |(cfg.env.N : ℝ) * (RegEncoding.toNat cfg.env.work.active b3 : ℝ) /
            2 ^ (regSize cfg.env.work.active) - β| ≤ ε) ∧
      ∀ r : Reg, Shor.Disjoint r (cfg.env.data.grow 1).active → Shor.Disjoint r cfg.env.work.active →
        Shor.Disjoint r (qubitReg cfg.flag) → RegEncoding.toNat r b3 = RegEncoding.toNat r b := by
  classical
  let xext : Reg := (cfg.env.data.grow 1).active
  let work : Reg := cfg.env.work.active
  let flagReg : Reg := qubitReg cfg.flag
  have hXW : Shor.Disjoint xext work := by
    rw [Shor.Disjoint, List.disjoint_left]
    intro q hqX hqW
    have h := cfg.env.circuit_workspace.dataCarry_work_disjoint
    rw [ExtReg.OwnedDisjoint, List.disjoint_left] at h
    exact h (List.mem_append_left _ hqX) (List.mem_append_left _ hqW)
  have hflagX_out : QubitOutside cfg.flag xext := by
    intro hq
    apply cfg.layout.2.1
    have howned : cfg.flag ∈ (cfg.env.data.grow 1).ownedQubits := List.mem_append_left _ hq
    simpa [Gate.ExtReg.ownedQubits_grow] using howned
  have hflagW_out : QubitOutside cfg.flag work := by
    intro hq
    exact cfg.layout.2.2.1 (List.mem_append_left _ hq)
  have hflagX : Shor.Disjoint flagReg xext := disjoint_qubitReg_of_outside hflagX_out
  have hXflag : Shor.Disjoint xext flagReg := Shor.Disjoint.symm hflagX
  have hflagW : Shor.Disjoint flagReg work := disjoint_qubitReg_of_outside hflagW_out
  have hWflag : Shor.Disjoint work flagReg := Shor.Disjoint.symm hflagW
  let s : ℕ := alg1Step2Value cfg b
  let y : ℕ := alg1OutputValue cfg b
  let w0 : qs.Basis := RegEncoding.writeNat cfg.env.work.active t.1 b
  let b2 : qs.Basis := RegEncoding.writeNat xext s w0
  let red : ℕ := if alg1Overflow cfg b then s - cfg.env.N else s
  let cmp : ℕ := if alg1Overflow cfg b then 1 else 0
  let b3 : qs.Basis := RegEncoding.writeNat flagReg cmp (RegEncoding.writeNat xext red b2)
  have hb_good : GoodModMulBasisInput qs cfg.env.N cfg.env.data cfg.env.work cfg.flag b :=
    tr.input_good b hb
  have hs_cap : s < ASize xext := by
    simpa [s, xext] using alg1Step2Value_lt_dataCarry_capacity cfg b hb_good
  have hred_eq_y : red = y := by
    dsimp [red, s, y]
    exact alg1_step3_reduces_to_modmul cfg b hb_good
  have hy_cap : y < ASize xext := by
    rw [← hred_eq_y]
    dsimp [red]
    split_ifs <;> omega
  have hred_cap : red < ASize xext := by rw [hred_eq_y]; exact hy_cap
  have hflag_clean_b2 : RegEncoding.toNat flagReg b2 = 0 := by
    calc RegEncoding.toNat flagReg b2 = RegEncoding.toNat flagReg w0 :=
          RegEncoding.toNat_left_write_right flagReg xext hflagX w0 s
      _ = RegEncoding.toNat flagReg b :=
          RegEncoding.toNat_left_write_right flagReg cfg.env.work.active hflagW b t.1
      _ = 0 := by simpa [flagReg] using hb_good.2.2.2.2
  have hx_b2 : RegEncoding.toNat xext b2 = s := RegEncoding.toNat_writeNat_of_lt xext s w0 hs_cap
  have hstep3 : qs.eval (step3 cfg.env.N (cfg.env.data.grow 1) cfg.env.scratch cfg.flag) (qs.ket b2) =
      qs.ket b3 := by
    have hraw := eval_step3_clean_ket (qs := qs) cfg.env.N (cfg.env.data.grow 1) cfg.env.scratch cfg.flag
      b2 hflagX_out (by simpa [flagReg] using hflag_clean_b2)
    simpa [b3, red, cmp, flagReg, xext, hx_b2, s] using hraw
  have hx_b3 : RegEncoding.toNat xext b3 = y := by
    calc RegEncoding.toNat xext b3 = RegEncoding.toNat xext (RegEncoding.writeNat xext red b2) :=
          RegEncoding.toNat_left_write_right xext flagReg hXflag _ cmp
      _ = red := RegEncoding.toNat_writeNat_of_lt xext red b2 hred_cap
      _ = y := hred_eq_y
  have hwork_b3 : RegEncoding.toNat cfg.env.work.active b3 = t.1 := by
    calc RegEncoding.toNat cfg.env.work.active b3
          = RegEncoding.toNat cfg.env.work.active (RegEncoding.writeNat xext red b2) :=
          RegEncoding.toNat_left_write_right cfg.env.work.active flagReg hWflag _ cmp
      _ = RegEncoding.toNat cfg.env.work.active b2 :=
          RegEncoding.toNat_right_write_left xext cfg.env.work.active hXW b2 red
      _ = RegEncoding.toNat cfg.env.work.active w0 :=
          RegEncoding.toNat_right_write_left xext cfg.env.work.active hXW w0 s
      _ = t.1 := RegEncoding.toNat_writeNat_of_lt cfg.env.work.active t.1 b t.isLt
  have hDataWorkOwned : ExtReg.OwnedDisjoint (cfg.env.data.grow 1) cfg.env.work :=
    cfg.step4_workspace.data_work_disjoint
  have hWorkDataOwned : ExtReg.OwnedDisjoint cfg.env.work (cfg.env.data.grow 1) :=
    List.Disjoint.symm hDataWorkOwned
  have hDataScratchOwned : ExtReg.OwnedDisjoint (cfg.env.data.grow 1) cfg.env.scratch :=
    cfg.step4_workspace.data_scratch_disjoint
  have hScratchDataOwned : ExtReg.OwnedDisjoint cfg.env.scratch (cfg.env.data.grow 1) :=
    List.Disjoint.symm hDataScratchOwned
  have hWorkScratchOwned : ExtReg.OwnedDisjoint cfg.env.work cfg.env.scratch :=
    cfg.step4_workspace.work_scratch_disjoint
  have hScratchWorkOwned : ExtReg.OwnedDisjoint cfg.env.scratch cfg.env.work :=
    List.Disjoint.symm hWorkScratchOwned
  have hDataNewW : Shor.Disjoint ((cfg.env.data.grow 1).newBits 1) cfg.env.work.active :=
    sf_disj_newBits_owned (cfg.env.data.grow 1) cfg.env.work 1 hDataWorkOwned
  have hDataNewX : Shor.Disjoint ((cfg.env.data.grow 1).newBits 1) xext := by
    simpa [xext] using sf_disj_newBits_self (cfg.env.data.grow 1) 1
  have hDataNewFlag : Shor.Disjoint ((cfg.env.data.grow 1).newBits 1) flagReg :=
    Shor.Disjoint.symm (disjoint_qubitReg_of_outside (fun hq => cfg.step4_workspace.flag_not_data
      (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inr (List.mem_of_mem_take hq))))
  have hWorkNewX : Shor.Disjoint (cfg.env.work.newBits 1) xext := by
    simpa [xext] using sf_disj_newBits_owned cfg.env.work (cfg.env.data.grow 1) 1 hWorkDataOwned
  have hWorkNewW : Shor.Disjoint (cfg.env.work.newBits 1) cfg.env.work.active :=
    sf_disj_newBits_self cfg.env.work 1
  have hWorkNewFlag : Shor.Disjoint (cfg.env.work.newBits 1) flagReg :=
    Shor.Disjoint.symm (disjoint_qubitReg_of_outside (fun hq => cfg.step4_workspace.flag_not_work
      (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inr (List.mem_of_mem_take hq))))
  have hScratchNewW : Shor.Disjoint (cfg.env.scratch.newBits 1) cfg.env.work.active :=
    sf_disj_newBits_owned cfg.env.scratch cfg.env.work 1 hScratchWorkOwned
  have hScratchNewX : Shor.Disjoint (cfg.env.scratch.newBits 1) xext := by
    simpa [xext] using sf_disj_newBits_owned cfg.env.scratch (cfg.env.data.grow 1) 1 hScratchDataOwned
  have hScratchNewFlag : Shor.Disjoint (cfg.env.scratch.newBits 1) flagReg :=
    Shor.Disjoint.symm (disjoint_qubitReg_of_outside (fun hq => cfg.step4_workspace.flag_not_scratch
      (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inr (List.mem_of_mem_take hq))))
  have hScratchW : Shor.Disjoint cfg.env.scratch.active cfg.env.work.active :=
    sf_disj_active_owned cfg.env.scratch cfg.env.work hScratchWorkOwned
  have hScratchX : Shor.Disjoint cfg.env.scratch.active xext := by
    simpa [xext] using sf_disj_active_owned cfg.env.scratch (cfg.env.data.grow 1) hScratchDataOwned
  have hScratchFlag : Shor.Disjoint cfg.env.scratch.active flagReg :=
    Shor.Disjoint.symm (disjoint_qubitReg_of_outside (fun hq => cfg.step4_workspace.flag_not_scratch
      (by rw [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hq)))
  have hkeep : ∀ r : Reg, Shor.Disjoint r xext → Shor.Disjoint r cfg.env.work.active →
      Shor.Disjoint r flagReg → RegEncoding.toNat r b3 = RegEncoding.toNat r b :=
    fun r h1 h2 h3 => sf_toNat_b3 r xext cfg.env.work.active flagReg h1 h2 h3 b t.1 s red cmp
  have hdataFresh0 : (cfg.env.data.grow 1).FreshFor 1 b :=
    sf_fresh_grow cfg.env.data b cfg.env.circuit_workspace.1 hb_good.2.1
  have hNpos : 0 < cfg.env.N := lt_trans Nat.zero_lt_one cfg.env.modulus_gt_one
  refine ⟨b3, hstep3, ⟨?_, ?_, ?_, ?_, ?_⟩, hkeep⟩
  · unfold ExtReg.FreshFor FreshZero at hdataFresh0 ⊢
    rw [hkeep _ hDataNewX hDataNewW hDataNewFlag]; exact hdataFresh0
  · have h0 := hb_good.2.2.2.1
    unfold ExtReg.FreshFor FreshZero at h0 ⊢
    rw [hkeep _ hWorkNewX hWorkNewW hWorkNewFlag]; exact h0
  · rw [hkeep _ hScratchX hScratchW hScratchFlag]; exact tr.scratch_zero b hb
  · have h0 := tr.scratch_fresh b hb
    unfold ExtReg.FreshFor FreshZero at h0 ⊢
    rw [hkeep _ hScratchNewX hScratchNewW hScratchNewFlag]; exact h0
  · refine ⟨RegEncoding.toNat cfg.env.data.active b, alg1TargetResidue cfg b, hb_good.1,
      alg1TargetResidue_lt_N cfg b, ?_, ?_, ?_⟩
    · -- data value
      change RegEncoding.toNat xext b3 = _
      rw [hx_b3, ← hred_eq_y]
      have hxN := hb_good.1
      have hβN := alg1TargetResidue_lt_N cfg b
      exact sf_red_mod cfg.env.N (alg1Step2Value cfg b) (alg1Overflow cfg b) Iff.rfl
        (by unfold alg1Step2Value; omega)
    · -- x ≥ 1 or t = 0
      by_cases hx0 : RegEncoding.toNat cfg.env.data.active b = 0
      · right
        rw [hwork_b3]
        have hcross := tr.step34_support b hb t ht hphase_ne
        have hnov : ¬ alg1Overflow cfg b := by
          have hβN := alg1TargetResidue_lt_N cfg b
          simp only [alg1Overflow, alg1Step2Value, hx0]; omega
        have hy0 : alg1OutputValue cfg b = 0 := by
          unfold alg1OutputValue; split_ifs <;> simp [hx0]
        have hnc : ¬ alg1Step4CrossCondition cfg b t := fun h => hnov (hcross.mp h)
        unfold alg1Step4CrossCondition at hnc
        rw [hy0, zero_mul] at hnc
        by_contra htne
        exact hnc (Nat.mul_pos hNpos (Nat.pos_of_ne_zero htne))
      · left; omega
    · -- window
      simp only [hwork_b3]
      have hgood := (Finset.mem_filter.mp ht).2
      have hN : (0 : ℝ) < cfg.env.N := by exact_mod_cast hNpos
      have hcap : (cfg.env.N : ℝ) ≤ (ASize cfg.env.data.active : ℝ) := by
        exact_mod_cast cfg.env.data_capacity
      have hD : (0 : ℝ) < (ASize cfg.env.data.active : ℝ) := lt_of_lt_of_le hN hcap
      have hM : (ASize cfg.env.work.active : ℝ) = 2 ^ regSize cfg.env.work.active := by
        simp [ASize]
      have hMpos : (0 : ℝ) < 2 ^ regSize cfg.env.work.active := by positivity
      exact sf_window _ _ _ _ _ _ _ hM hN hcap hMpos cfg.env.precision.1 hgood
end Shor.W1.Alg1W

namespace Shor.W1.Setup

open Shor.W1.Alg1W

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- Two gates agreeing on the kets with nonzero coefficients agree on a double-sum reference state. -/
theorem sf_eval_ref_congr [GateSemanticsFacts qs] {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ) (c : ι → ℂ) (d : ι → κ → ℂ)
    (f : ι → κ → qs.Basis) (G1 G2 : Gate)
    (hf : ∀ i ∈ S, ∀ k ∈ T i, c i ≠ 0 → d i k ≠ 0 →
      qs.eval G1 (qs.ket (f i k)) = qs.eval G2 (qs.ket (f i k))) :
    qs.eval G1 (∑ i ∈ S, c i • ∑ k ∈ T i, d i k • qs.ket (f i k)) =
      qs.eval G2 (∑ i ∈ S, c i • ∑ k ∈ T i, d i k • qs.ket (f i k)) := by
  have e : ∀ G : Gate, qs.eval G (∑ i ∈ S, c i • ∑ k ∈ T i, d i k • qs.ket (f i k)) =
      ∑ i ∈ S, c i • ∑ k ∈ T i, d i k • qs.eval G (qs.ket (f i k)) := by
    intro G
    rw [← evalL_apply (qs := qs)]
    simp only [map_sum, map_smul, evalL_apply]
  rw [e, e]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  by_cases hc : c i = 0
  · simp [hc]
  · congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    by_cases hd : d i k = 0
    · simp [hd]
    · rw [hf i hi k hk hc hd]

/-- Kets of the `R`-clean block are orthogonal to every ket with `R ≠ 0`. -/
theorem sf_inner_R (R : Reg) (v : ℕ) {ψ : qs.State} (hψ : CleanClosure (s.sf_BlkR qs R v) ψ) :
    ∀ b : qs.Basis, RegEncoding.toNat R b ≠ 0 → inner ℂ (qs.ket b) ψ = 0 := by
  intro b hb
  induction hψ with
  | zero => simp
  | ket b' hb' =>
    have hne : b ≠ b' := fun he => hb (he ▸ hb'.2)
    exact qs.ket_inner_eq_zero_of_ne hne
  | add _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
  | smul a _ ih => rw [inner_smul_right, ih, mul_zero]

/-- The trace's input coefficients are the ket amplitudes. -/
theorem sf_inputCoeff_eq [GateSemanticsFacts qs] {ε : ℝ} (cfg : Alg1W.ModMulConfig ε) {ψ : qs.State} (tr : Alg1W.Alg1Trace qs cfg ψ)
    (b : qs.Basis) (hb : b ∈ tr.support) : inner ℂ (qs.ket b) ψ = tr.inputCoeff b := by
  classical
  conv_lhs => rw [tr.input_eq]
  rw [inner_sum, Finset.sum_eq_single b]
  · rw [inner_smul_right, qs.ket_inner_eq_of_eq rfl, mul_one]
  · intro b' _ hne
    rw [inner_smul_right, qs.ket_inner_eq_zero_of_ne (Ne.symm hne), mul_zero]
  · intro hn; exact absurd hb hn

/-- `R` is disjoint from the registers written by steps 3–4. -/
theorem sf_R_disj (R : Reg)
    (hR : ∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits) :
    Shor.Disjoint R (s.env.data.grow 1).active ∧ Shor.Disjoint R s.env.work.active ∧
      Shor.Disjoint R (qubitReg s.flag) := by
  refine ⟨fun q hq hx => (hR q hq).1 (Or.inl (s.dataGrow_owned hx)),
    fun q hq hw => (hR q hq).1 (Or.inr (Or.inl (s.work_owned hw))), fun q hq hf => ?_⟩
  have : q = s.flag := by simpa [qubitReg, Reg.singleton] using hf
  exact (hR q hq).1 (Or.inr (Or.inr (Or.inr this)))

/-- `h34` with step 4 replaced by `G`: exact on the step-2 reference of an `R`-clean input. -/
theorem sf_step34_G [GateSemanticsFacts qs] {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (R : Reg)
    (hR : ∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits)
    (v : ℕ) (G : Gate)
    (hG : ∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 →
      qs.eval G (qs.ket b) = qs.eval s.G4 (qs.ket b))
    {ψ : qs.State} (hP : ∀ b : qs.Basis, RegEncoding.toNat R b ≠ 0 → inner ℂ (qs.ket b) ψ = 0)
    (tr : Alg1W.Alg1Trace qs (Sharp.cfgW (s.cfg v) h) ψ) :
    qs.eval (step3 s.env.N (s.env.data.grow 1) s.env.scratch s.flag ;; G) tr.afterStep2Ref =
      tr.afterStep34Ref := by
  classical
  rw [← Alg1W.alg1_step34_reference_exact qs (Sharp.cfgW (s.cfg v) h) ψ tr]
  unfold Alg1W.Alg1Trace.afterStep2Ref
  apply sf_eval_ref_congr
  intro b hb t ht hc hd
  obtain ⟨b3, hs3, hgood, hkeep⟩ := sf_step3_good qs (Sharp.cfgW (s.cfg v) h) ψ tr b hb t ht hd
  have hR0 : RegEncoding.toNat R b = 0 := by
    by_contra hne
    exact hc ((sf_inputCoeff_eq qs _ tr b hb).symm.trans (hP b hne))
  obtain ⟨d1, d2, d3⟩ := s.sf_R_disj R hR
  have hRb3 : RegEncoding.toNat R b3 = 0 := (hkeep R d1 d2 d3).trans hR0
  have hs3' : qs.eval (step3 s.env.N (s.env.data.grow 1) s.env.scratch s.flag)
      (qs.ket (RegEncoding.writeNat ((Sharp.cfgW (s.cfg v) h).env.data.grow 1).active
        (Alg1W.alg1Step2Value (Sharp.cfgW (s.cfg v) h) b)
        (RegEncoding.writeNat (Sharp.cfgW (s.cfg v) h).env.work.active t.1 b))) = qs.ket b3 := hs3
  simp only [Alg1W.ModMulConfig.U34, qs.eval_seq]
  rw [hs3', hs3]
  exact hG b3 hgood hRb3

end Shor.W1.Setup

namespace Shor.W1.Setup

open Shor.W1.Alg1W

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- Unit-norm version: copy of `Alg1W.modMul_approx_valid_dist_sharp` with `U34 := step3 ;; G`. -/
theorem sf_modMul_unit {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (R : Reg)
    (hR : ∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits)
    (v : ℕ) (G : Gate)
    (hG : ∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 →
      qs.eval G (qs.ket b) = qs.eval s.G4 (qs.ket b))
    {ψ : qs.State} (hψ : (Sharp.cfgW (s.cfg v) h).ValidUnitState qs ψ)
    (hP : ∀ b : qs.Basis, RegEncoding.toNat R b ≠ 0 → inner ℂ (qs.ket b) ψ = 0) :
    ‖qs.eval (s.sf_stage qs h v G) ψ - qs.eval (s.cfg v).idealGate ψ‖ ≤
      Sharp.winErr ε s.env.data.active s.env.work.active := by
  classical
  let cfg := Sharp.cfgW (s.cfg v) h
  obtain ⟨_hTail, hStep1Sq, hStep5Sq⟩ := Alg1W.alg1_qpe_tail_uniform qs
  have hStep2Sq := Alg1W.alg1_step2_trace_sharp qs
  have hUnit : cfg.ValidUnitState qs ψ := hψ
  have hη : 0 ≤ ε := le_of_lt cfg.env.precision.1
  rcases Alg1W.alg1_trace_of_valid qs cfg ψ hψ.1 with ⟨tr, _⟩
  have hStep1Bound : ‖qs.eval (Alg1W.ModMulConfig.U1 (Basis := qs.Basis) cfg) ψ - tr.goodStep1‖ ≤
      Real.sqrt (Alg1W.alg1Beta cfg) := Alg1W.norm_le_sqrt_of_sq_le (hStep1Sq ε cfg ψ tr hUnit)
  have hStep2Bound : ‖qs.eval (Alg1W.ModMulConfig.U2 (Basis := qs.Basis) cfg) tr.goodStep1 - tr.afterStep2Ref‖ ≤
      2 * Real.pi * ε := by
    have := Alg1W.norm_le_sqrt_of_sq_le (hStep2Sq ε cfg ψ tr hUnit)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hStep5Bound : ‖qs.eval (Alg1W.ModMulConfig.U5 (Basis := qs.Basis) cfg) tr.afterStep34Ref -
      qs.eval (Alg1W.ModMulConfig.idealGate cfg) ψ‖ ≤ Real.sqrt (Alg1W.alg1Beta cfg) :=
    Alg1W.norm_le_sqrt_of_sq_le (hStep5Sq ε cfg ψ tr hUnit)
  let U1 := Alg1W.ModMulConfig.U1 (Basis := qs.Basis) cfg
  let U2 := Alg1W.ModMulConfig.U2 (Basis := qs.Basis) cfg
  let U34 := step3 s.env.N (s.env.data.grow 1) s.env.scratch s.flag ;; G
  let U5 := Alg1W.ModMulConfig.U5 (Basis := qs.Basis) cfg
  let post1 : Gate := U2 ;; U34 ;; U5
  let post2 : Gate := U34 ;; U5
  let ψ0 : qs.State := qs.eval post1 (qs.eval U1 ψ)
  let ψ1 : qs.State := qs.eval post1 tr.goodStep1
  let ψ2 : qs.State := qs.eval post2 tr.afterStep2Ref
  let ψI : qs.State := qs.eval (Alg1W.ModMulConfig.idealGate cfg) ψ
  have h1 : ‖ψ0 - ψ1‖ ≤ Real.sqrt (Alg1W.alg1Beta cfg) := by
    have hIso :
        ‖qs.eval post1 (qs.eval U1 ψ) - qs.eval post1 tr.goodStep1‖ = ‖qs.eval U1 ψ - tr.goodStep1‖ :=
      eval_isometry qs post1 (by intro φ χ; simpa using qs.inner_preserved post1 φ χ) (qs.eval U1 ψ) tr.goodStep1
    calc ‖ψ0 - ψ1‖ = ‖qs.eval U1 ψ - tr.goodStep1‖ := by simpa [ψ0, ψ1] using hIso
      _ ≤ _ := by simpa [U1] using hStep1Bound
  have h2 : ‖ψ1 - ψ2‖ ≤ 2 * Real.pi * ε := by
    have hIso :
        ‖qs.eval post2 (qs.eval U2 tr.goodStep1) - qs.eval post2 tr.afterStep2Ref‖ =
          ‖qs.eval U2 tr.goodStep1 - tr.afterStep2Ref‖ :=
      eval_isometry qs post2 (by intro φ χ; simpa using qs.inner_preserved post2 φ χ)
        (qs.eval U2 tr.goodStep1) tr.afterStep2Ref
    calc ‖ψ1 - ψ2‖ = ‖qs.eval post2 (qs.eval U2 tr.goodStep1) - qs.eval post2 tr.afterStep2Ref‖ := by
          simp only [ψ1, ψ2, post1, post2, qs.eval_seq]
      _ = ‖qs.eval U2 tr.goodStep1 - tr.afterStep2Ref‖ := hIso
      _ ≤ _ := by simpa [U2] using hStep2Bound
  have h34 : qs.eval U34 tr.afterStep2Ref = tr.afterStep34Ref :=
    s.sf_step34_G qs h R hR v G hG hP tr
  have h3 : ‖ψ2 - ψI‖ ≤ Real.sqrt (Alg1W.alg1Beta cfg) := by
    calc ‖ψ2 - ψI‖ = ‖qs.eval U5 tr.afterStep34Ref - qs.eval (Alg1W.ModMulConfig.idealGate cfg) ψ‖ := by
          simp only [ψ2, ψI, post2, qs.eval_seq, h34]
      _ ≤ _ := by simpa [U5] using hStep5Bound
  have hCore : qs.eval (s.sf_stage qs h v G) ψ = ψ0 := by
    simp only [sf_stage, ψ0, post1, U1, U2, U34, U5, qs.eval_seq]
    rfl
  have hI : qs.eval (s.cfg v).idealGate ψ = ψI := rfl
  calc ‖qs.eval (s.sf_stage qs h v G) ψ - qs.eval (s.cfg v).idealGate ψ‖ = ‖ψ0 - ψI‖ := by
        rw [hCore, hI]
    _ ≤ ‖ψ0 - ψ1‖ + ‖ψ1 - ψ2‖ + ‖ψ2 - ψI‖ := Alg1W.norm_chain_three ψ0 ψ1 ψ2 ψI
    _ ≤ Real.sqrt (Alg1W.alg1Beta cfg) + 2 * Real.pi * ε + Real.sqrt (Alg1W.alg1Beta cfg) := by gcongr
    _ = Sharp.winErr ε s.env.data.active s.env.work.active := by
        show _ = Alg1W.sharpErr cfg
        unfold Alg1W.sharpErr; ring

/-- N1-N4. ForShor's sharp modular-multiplication bound with the step-3/4 block `step3 ;; G`: copy of
`Alg1W.modMul_approx_valid_dist_sharp` + `modMul_step_sharp` (scaling). Only `h34` changes: for kets of the
reference with nonzero coefficient, `eval (step3 ;; G) = eval (step3 ;; step4)` (GoodK of b3 from
`eval_step3_clean_ket`, window from `data_capacity`, x>=1-or-t=0 from `step34_support`; R = 0 since
`inputCoeff b = 0` when `R b != 0`), then the existing `alg1_step34_reference_exact`. -/
theorem sf_modMul_step {ε : ℝ} (h : Sharp.WinOK ε s.env.data.active s.env.work.active) (R : Reg)
    (hR : ∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits)
    (v : ℕ) (G : Gate)
    (hG : ∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 →
      qs.eval G (qs.ket b) = qs.eval s.G4 (qs.ket b))
    (_hK : s.KeepsBlocks qs G) {ψ : qs.State} (hψ : CleanClosure (s.sf_BlkR qs R v) ψ) :
    ‖qs.eval (s.sf_stage qs h v G) ψ - qs.eval (s.cfg v).idealGate ψ‖ ≤
      Sharp.winErr ε s.env.data.active s.env.work.active * ‖ψ‖ := by
  have hc : (s.cfg v).ValidState qs ψ := s.valid_cc (cc_mono (fun _ hb => hb.1) hψ)
  have hP := s.sf_inner_R qs R v hψ
  by_cases h0 : ψ = 0
  · subst h0
    rw [QSemantics.eval_zero, QSemantics.eval_zero]
    simp
  · have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
    have hne : ((‖ψ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hu1 : ‖(((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
      exact inv_mul_cancel₀ hn.ne'
    have huv : (s.cfg v).ValidState qs ((((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ) := by
      unfold ModMulConfig.ValidState at hc ⊢
      exact Submodule.smul_mem _ _ hc
    have hPu : ∀ b : qs.Basis, RegEncoding.toNat R b ≠ 0 →
        inner ℂ (qs.ket b) ((((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ) = 0 := by
      intro b hb; rw [inner_smul_right, hP b hb, mul_zero]
    have hcu : (((‖ψ‖ : ℝ) : ℂ)) • ((((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ) = ψ := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have e1 : ∀ G' : Gate, qs.eval G' ψ =
        (((‖ψ‖ : ℝ) : ℂ)) • qs.eval G' ((((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ) := fun G' => by
      rw [← QSemantics.eval_smul qs G', hcu]
    have h1 := s.sf_modMul_unit qs h R hR v G hG (ψ := (((‖ψ‖ : ℝ) : ℂ)⁻¹) • ψ) ⟨huv, hu1⟩ hPu
    rw [e1 (s.sf_stage qs h v G), e1 (s.cfg v).idealGate, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn.le

end Shor.W1.Setup

namespace Shor.W1.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]


/-- **The step-4 swap**, derived from the nodes (copy of `window_bound_sharp`). -/
theorem sf_step4_swap : s.Step4SwapClaim qs := by
  intro ε hε R hR G4' hG hK ψ hψ
  obtain ⟨comp, hcomp, rfl⟩ := s.sf_decompose_R qs R hψ
  have hne : ∀ i j : ℕ, i ≠ j → ∀ b b' : qs.Basis, RegEncoding.toNat s.A b = i →
      RegEncoding.toNat s.A b' = j → b ≠ b' := by
    rintro i j hij b b' hb hb' rfl
    exact hij (hb.symm.trans hb')
  have hsum : qs.eval (s.WG4 G4') (∑ v ∈ Finset.range (2 ^ s.A.width), comp v) -
      qs.eval s.idealWindow (∑ v ∈ Finset.range (2 ^ s.A.width), comp v) =
      ∑ v ∈ Finset.range (2 ^ s.A.width),
        (qs.eval (s.WG4 G4') (comp v) - qs.eval s.idealWindow (comp v)) := by
    have e1 := map_sum (evalL (qs := qs) (s.WG4 G4')) comp (Finset.range (2 ^ s.A.width))
    have e2 := map_sum (evalL (qs := qs) s.idealWindow) comp (Finset.range (2 ^ s.A.width))
    simp only [evalL_apply] at e1 e2
    rw [e1, e2, Finset.sum_sub_distrib]
  rw [hsum]
  refine norm_sum_le_of_blocks _ comp _ _ (Sharp.winErr_nonneg hε)
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb.1.2 hb'.1.2) (hcomp i) (hcomp j))
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb hb')
      (s.sf_err_cc qs hε R i G4' hK (hcomp i)) (s.sf_err_cc qs hε R j G4' hK (hcomp j))) (fun v hv => ?_)
  have hcc : CleanClosure (s.Blk (qs := qs) v) (comp v) := cc_mono (fun _ hb => hb.1) (hcomp v)
  have hsec : CleanClosure (s.Sec v 0) (comp v) := s.Blk_sec hcc
  rw [s.sf_block_agree qs hε v G4' hK hsec, s.ideal_cc hcc]
  exact s.sf_modMul_step qs hε R hR v (s.sf_G4X v G4')
    (s.sf_G4X_eq_G4 qs ε R hR v hv G4' hG) (s.sf_keepsBlocks_G4X qs v G4' hK) (hcomp v)

end Shor.W1.Setup

namespace Shor.VE2.Reference

open Shor Shor.W1

/-- Reference-name alias (`packages/VE-P21/_judge/Reference.lean`). -/
theorem ve_p21_main {η : ℝ} (s : W1.Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] : s.Step4SwapClaim qs :=
  Shor.W1.Setup.sf_step4_swap s qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p21_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p21_main
