/-
Provenance (W1 E-D4 and tasks T3, T4, T5). Port of the sections "The composite", "Sectors", "Item 3", "Item 4" and
"Items 5 and 6" of `projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Window.lean`
(repository `extensions/shortdlp_submissions`, file commit 638452f, HEAD 6fb11a4; written against ForShor a4628e5).
Changes from QW's three-pass window (lookup T₁; xor-lookup T₁⊕T₂; unlookup T₂; PTPJoin's specification operators):
* one joint lookup `LKJ` before and the same lookup after (coherent erase); QW's operation 8 (`LKX`) is gone;
* U1 and U5 are ForShor's ancilla-free `PTP.AF.lowerFuel` (`PTP.ptpU`, unsigned reads) on `(L1, data, work)` and
  `(data with carry, L5, work)`, not `phaseOp`; their agreement with ForShor's `CPhaseProdUsing` on a block
  (`U1_xor`, `U5_xor`) goes through `PTP.ptpU_eq_CSPP`, the halves of the joint word (`Lookup.toNat_halves`) and the
  freshness of the two sign qubits (`Setup.Fresh`, carried in the sector `Sec`);
* QW's item 7 (J3, cleanliness at the padded PTP calls) is not needed and not ported.
`ideal_prefix`, `ideal_block`, `decompose`, `ideal_cc`, `ideal_addr` are verbatim up to names.
-/
import ForShor.Extensions.W1.Setup

/-!
# W1: one window (E-D4, coherent erase) and its bound (T3–T5)

`W` is, in this order: the joint lookup `LKJ` (`L1 ^= A1(v)`, `L5 ^= A5(v)`); `H_reg work`; **U1** (PTP at `2/N` on
`(L1, data, work)`); step 1's `IQFT`; ForShor's steps 2, 3, 4; `†IQFT`; **U5** (PTP at `−2/N` on
`(data with carry, L5, work)`); `†H_reg work`; the joint lookup again (coherent erase).

* `block_agree` (T3): on the sector of address value `v` (`A = v`, `Lj = 0`, lookup ancillas zero, the two sign
  qubits zero), `W = eval (cfg v).approxGate`: ForShor's `CmodMulInPlaceCore (K v)`, controlled by an address qubit
  set in `v`.
* `ideal_block` (T4): the ideal window is ForShor's ideal gate of `cfg v` on such kets.
* `window_bound` (T5): `‖W ψ − eval idealWindow ψ‖ ≤ stepErr 1600 η · ‖ψ‖` on the span of the valid kets (valid for
  Algorithm 1, `Lj = 0`, lookup ancillas zero).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step
open Shor.W1.Lookup (xorConst lookupGate xorWrite)

namespace Shor.W1.Setup

variable {η : ℝ} (s : Setup η)

/-! ## The composite -/

/-- The sector of block `v` with value `T` in the joint word, clean lookup ancillas and fresh sign qubits. -/
def Sec {Basis : Type*} [RegEncoding Basis] (v T : ℕ) (b : Basis) : Prop :=
  RegEncoding.toNat s.A b = v ∧ RegEncoding.toNat s.anc b = 0 ∧ RegEncoding.toNat s.Lj b = T ∧ s.Fresh b

/-- Hadamards on the work register. -/
def GH : Gate := H_reg s.env.work.active
/-- The inverse QFT of step 1. -/
def GQ1 : Gate := IQFT s.ws1.zExt
/-- Algorithm 1's step 2. -/
def G2 : Gate := step2 s.env.N s.env.data s.env.work s.env.circuit_workspace
/-- Algorithm 1's step 3. -/
def G3 : Gate := step3 s.env.N (s.env.data.grow 1) s.env.scratch s.flag
/-- Algorithm 1's step 4 (ForShor's exact `cmpLtNW`). -/
def G4 : Gate := Shor.step4 s.env.N (s.env.data.grow 1) s.env.work s.env.scratch s.flag s.step4
/-- The adjoint of step 5's inverse QFT. -/
def GQ5 : Gate := Gate.adj (IQFT s.ws5.zExt)
/-- ForShor's step-1 phase product of block `v` (the reference U1 agrees with on block `v`). -/
noncomputable def P1 (v : ℕ) : Gate :=
  Gate.CPhaseProdUsing (s.ctrl v) (2 * ((s.T₁ v : ℕ) : ℚ) / (s.env.N : ℚ)) s.env.data.active
    s.env.work.active s.ws1
/-- ForShor's step-5 phase product of block `v` (before the adjoint). -/
noncomputable def P5 (v : ℕ) : Gate :=
  Gate.CPhaseProdUsing (s.ctrl v) (2 * ((s.T₂ v : ℕ) : ℚ) / (s.env.N : ℚ))
    (s.env.data.grow 1).active s.env.work.active s.ws5

section Composite

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **U1**: the ancilla-free PTP at `2/N` on `(L1, data, work)`, unsigned. -/
noncomputable def U1 : qs.State →ₗ[ℂ] qs.State :=
  PTP.ptpUL qs s.Pt s.P s.φ s.L1 s.env.data.active s.env.work.active

/-- **U5**: the ancilla-free PTP at `−2/N` on `(data with carry, L5, work)`, unsigned. -/
noncomputable def U5 : qs.State →ₗ[ℂ] qs.State :=
  PTP.ptpUL qs s.Pt s.P (-s.φ) (s.env.data.grow 1).active s.L5 s.env.work.active

/-- **E-D4. The W1 window, coherent erase.** -/
noncomputable def W : qs.State →ₗ[ℂ] qs.State :=
  evalL s.LKJ ∘ₗ evalL (Gate.adj s.GH) ∘ₗ s.U5 qs ∘ₗ evalL s.GQ5 ∘ₗ evalL s.G4 ∘ₗ evalL s.G3 ∘ₗ
    evalL s.G2 ∘ₗ evalL s.GQ1 ∘ₗ s.U1 qs ∘ₗ evalL s.GH ∘ₗ evalL s.LKJ

theorem W_apply (ψ : qs.State) :
    s.W qs ψ =
      qs.eval s.LKJ (qs.eval (Gate.adj s.GH) (s.U5 qs (qs.eval s.GQ5 (qs.eval s.G4 (qs.eval s.G3
        (qs.eval s.G2 (qs.eval s.GQ1 (s.U1 qs (qs.eval s.GH (qs.eval s.LKJ ψ)))))))))) := rfl

end Composite

/-! ### Pieces of this setup -/

theorem piece_GH (c : ℕ) : s.piece c s.GH := piece_H c
theorem piece_GQ1 (c : ℕ) : s.piece c s.GQ1 := piece_IQFT1 s.env.circuit_workspace c
theorem piece_G2 (c : ℕ) : s.piece c s.G2 := piece_step2 s.env.circuit_workspace s.env.N c
theorem piece_G3 (c : ℕ) : s.piece c s.G3 := piece_step3 s.env.N c
theorem piece_G4 (c : ℕ) : s.piece c s.G4 := piece_step4 s.env.N s.step4 c
theorem piece_GQ5 (c : ℕ) : s.piece c s.GQ5 := (piece_IQFT5 s.env.circuit_workspace c).adj
theorem piece_P1 (v : ℕ) : s.piece (s.ctrl v) (s.P1 v) := piece_CPPU1 s.env.circuit_workspace _ _
theorem piece_P5 (v : ℕ) : s.piece (s.ctrl v) (Gate.adj (s.P5 v)) :=
  (piece_CPPU5 s.env.circuit_workspace _ _).adj
theorem piece_approx (v : ℕ) : s.piece (s.ctrl v) (s.cfg v).approxGate :=
  piece_core s.env.circuit_workspace s.env.N s.step4 _ _

/-! ### Sectors -/

section Sector

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem piece_not_writes {c : ℕ} {G : Gate} (hG : s.piece c G) {r : Reg}
    (hr : ∀ q ∈ r.qubits, ¬ s.own q) : ∀ q ∈ r.qubits, q ∉ G.writes :=
  fun q hq hw => hr q hq (hG.2.1 q hw).own

/-- A piece keeps the block sector. -/
theorem piece_sec {c : ℕ} {G : Gate} (hG : s.piece c G) {v T : ℕ} {ψ : qs.State}
    (h : CleanClosure (s.Sec v T) ψ) : CleanClosure (s.Sec v T) (qs.eval G ψ) := by
  refine cleanClosure_eval G hG.1 (fun b b' hb => ?_) h
  unfold Sec Fresh
  rw [agree_toNat (s.piece_not_writes hG fun q hq => s.A_not_own hq) hb,
    agree_toNat (s.piece_not_writes hG fun q hq => s.anc_not_own hq) hb,
    agree_toNat (s.piece_not_writes hG fun q hq => s.L_not_own hq) hb]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun q => imp_congr_right fun hq => ?_)))
  rw [hb q fun hw => (s.freshQ_free hq).1 (hG.2.1 q hw)]

/-- A piece keeps the address register. -/
theorem piece_addr {c : ℕ} {G : Gate} (hG : s.piece c G) {v : ℕ} {ψ : qs.State}
    (h : CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v) ψ) :
    CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v) (qs.eval G ψ) := by
  refine cleanClosure_eval G hG.1 (fun b b' hb => ?_) h
  rw [agree_toNat (s.piece_not_writes hG fun q hq => s.A_not_own hq) hb]

/-- A piece controlled by an address qubit commutes with every constant XOR into the joint word. -/
theorem piece_xor {c : ℕ} {G : Gate} (hG : s.piece c G) (hc : c ∈ s.A.qubits) (m : ℕ)
    (ψ : qs.State) :
    qs.eval G (qs.eval (xorConst s.Lj m) ψ) = qs.eval (xorConst s.Lj m) (qs.eval G ψ) := by
  rw [xorConst_eq_xs]
  refine eval_xs_comm G hG.1 _ (fun q hq hs => ?_) ψ
  have hL := Lookup.xorTargets_sub _ _ hq
  rcases Piece.support hG q hs with h | h
  · exact s.L_not_own hL h
  · exact s.A_Lj (h ▸ hc) hL

theorem xor_sec {v T m : ℕ} (hm : m < ASize s.Lj) {ψ : qs.State}
    (h : CleanClosure (s.Sec v T) ψ) :
    CleanClosure (s.Sec v (T ^^^ m)) (qs.eval (xorConst s.Lj m) ψ) := by
  refine cc_map (evalL (xorConst s.Lj m)) (fun b hb => ?_) h
  rw [evalL_apply, Lookup.eval_xorConst_ket _ hm]
  refine CleanClosure.ket _ ⟨?_, ?_, ?_, ?_⟩
  · rw [Lookup.toNat_xorWrite_disjoint s.A_Lj]; exact hb.1
  · rw [Lookup.toNat_xorWrite_disjoint s.Lj_anc.symm]; exact hb.2.1
  · unfold xorWrite
    rw [RegEncoding.toNat_writeNat_of_lt _ _ _
      (Lookup.xor_lt_ASize _ (RegEncoding.toNat_lt_ASize _ _) hm), hb.2.2.1]
  · intro q hq
    rw [Lookup.bit_xorWrite_out _ _ _ (s.freshQ_free hq).2]
    exact hb.2.2.2 q hq

/-- On a block sector, a lookup is the constant XOR of its table value. -/
theorem lookup_on_block (Tab : ℕ → ℕ) (hTab : ∀ a < 2 ^ s.A.width, Tab a < ASize s.Lj)
    {v T : ℕ} {ψ : qs.State} (h : CleanClosure (s.Sec v T) ψ) :
    qs.eval (lookupGate s.A s.Lj s.anc Tab) ψ = qs.eval (xorConst s.Lj (Tab v)) ψ :=
  Lookup.eval_lookupGate_block _ _ _ Tab s.A_Lj s.A_anc s.Lj_anc s.anc_width hTab v
    (cc_mono (fun _ hb => ⟨hb.1, hb.2.1⟩) h)

omit [GateSemanticsFacts qs] in
theorem bit_ctrl (v : ℕ) (b : qs.Basis) :
    RegEncoding.bit (s.ctrl v) b = (RegEncoding.toNat s.A b).testBit (s.ctrlIdx v) :=
  RegEncoding.bit_eq_testBit_toNat s.A b (s.ctrlIdx v)

end Sector

/-! ## The phase loads against ForShor's phase products -/

section Phase

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

omit [LowerGateClass qs] in
/-- At `T = 0` ForShor's phase product is the identity whatever the control. -/
theorem CPPU_zero {x z : Reg} (c : ℕ) (ws : Gate.PhaseProdWorkspace x z) (ψ : qs.State) :
    qs.eval (Gate.CPhaseProdUsing c (2 * ((0 : ℕ) : ℚ) / (s.env.N : ℚ)) x z ws) ψ = ψ := by
  rw [eval_CPPU]
  exact eval_CSPP_zero c (by simp) _ _ ψ

omit [LowerGateClass qs] in
theorem adj_CPPU_zero {x z : Reg} (c : ℕ) (ws : Gate.PhaseProdWorkspace x z) (ψ : qs.State) :
    qs.eval (Gate.adj (Gate.CPhaseProdUsing c (2 * ((0 : ℕ) : ℚ) / (s.env.N : ℚ)) x z ws)) ψ = ψ := by
  rw [eval_adj_CPPU]
  exact eval_CSPP_zero c (by simp) _ _ ψ

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem halves_of_sec {v : ℕ} {b : qs.Basis} (hb : s.Sec v (s.Tj v) b) :
    RegEncoding.toNat s.L1 b = s.T₁ v ∧ RegEncoding.toNat s.L5 b = s.T₂ v :=
  Lookup.toNat_halves s.L1 s.L5 s.L15 b (a := s.T₁ v) (c := s.T₂ v) (s.T₁_lt_pow v) hb.2.2.1

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem halves_of_sec_zero {v : ℕ} {b : qs.Basis} (hb : s.Sec v 0 b) :
    RegEncoding.toNat s.L1 b = 0 ∧ RegEncoding.toNat s.L5 b = 0 :=
  Lookup.toNat_halves s.L1 s.L5 s.L15 b (a := 0) (c := 0) (Nat.two_pow_pos _)
    (by rw [mul_zero, add_zero]; exact hb.2.2.1)

/-- **Step 1's phase load after the joint lookup, on block `v`** (T3). -/
theorem U1_xor (v : ℕ) {ψ : qs.State} (hψ : CleanClosure (s.Sec v 0) ψ) :
    s.U1 qs (qs.eval (xorConst s.Lj (s.Tj v)) ψ) =
      qs.eval (xorConst s.Lj (s.Tj v)) (qs.eval (s.P1 v) ψ) := by
  unfold U1
  rw [PTP.ptpUL_apply]
  by_cases hex : ∃ i, i < s.A.width ∧ v.testBit i = true
  · have h1 := s.xor_sec (s.Tj_ASize v) hψ
    rw [Nat.zero_xor] at h1
    rw [PTP.ptpU_eq_CSPP qs s.Pt_check s.P_adm s.φ s.ops1 (s.ctrl v) ((s.T₁ v : ℕ) : ℤ)
      (s.ws1.xExt.grow 1) (s.ws1.zExt.grow 1) (S := s.Sec v (s.Tj v)) (fun b hb => ?_) h1]
    · have hang : s.φ * ((((s.T₁ v : ℕ) : ℤ)) : ℚ) = 2 * ((s.T₁ v : ℕ) : ℚ) / (s.env.N : ℚ) := by
        unfold φ; push_cast; ring
      rw [hang, ← eval_CPPU (s.ctrl v) _ s.ws1]
      exact s.piece_xor (s.piece_P1 v) (s.A_get_mem _) _ ψ
    · refine ⟨by rw [s.bit_ctrl, hb.1]; exact s.ctrlIdx_pos hex, ?_⟩
      have hL1 := (s.halves_of_sec hb).1
      have hxg : extToInt (s.ws1.xExt.grow 1) b = ((RegEncoding.toNat s.env.data.active b : ℕ) : ℤ) :=
        extToInt_grow_one _ s.ws1.xExt_canGrow (fun q hq => hb.2.2.2 q (Or.inl hq))
      have hzg : extToInt (s.ws1.zExt.grow 1) b = ((RegEncoding.toNat s.env.work.active b : ℕ) : ℤ) :=
        extToInt_grow_one _ s.ws1.zExt_canGrow (fun q hq => hb.2.2.2 q (Or.inr hq))
      rw [PTP.valf_false, PTP.valf_false, PTP.valf_false, hL1, hxg, hzg]
  · rw [s.Tj_neg hex, Lookup.eval_xorConst_zero, Lookup.eval_xorConst_zero]
    unfold P1
    rw [s.T₁_neg hex, s.CPPU_zero]
    refine PTP.ptpU_eq_id qs s.Pt_check s.P_adm s.φ s.ops1 (S := s.Sec v 0) (fun b hb => ?_) hψ
    rw [PTP.valf_false, (s.halves_of_sec_zero hb).1]
    simp

/-- **Step 5's phase load before the erase, on block `v`** (T3). -/
theorem U5_xor (v : ℕ) {ψ : qs.State} (hψ : CleanClosure (s.Sec v 0) ψ) :
    s.U5 qs (qs.eval (xorConst s.Lj (s.Tj v)) ψ) =
      qs.eval (xorConst s.Lj (s.Tj v)) (qs.eval (Gate.adj (s.P5 v)) ψ) := by
  unfold U5
  rw [PTP.ptpUL_apply]
  by_cases hex : ∃ i, i < s.A.width ∧ v.testBit i = true
  · have h1 := s.xor_sec (s.Tj_ASize v) hψ
    rw [Nat.zero_xor] at h1
    rw [PTP.ptpU_eq_CSPP qs s.Pt_check s.P_adm (-s.φ) s.ops5 (s.ctrl v) ((s.T₂ v : ℕ) : ℤ)
      (s.ws5.xExt.grow 1) (s.ws5.zExt.grow 1) (S := s.Sec v (s.Tj v)) (fun b hb => ?_) h1]
    · have hang : -s.φ * ((((s.T₂ v : ℕ) : ℤ)) : ℚ) = -(2 * ((s.T₂ v : ℕ) : ℚ) / (s.env.N : ℚ)) := by
        unfold φ; push_cast; ring
      rw [hang, ← eval_adj_CPPU (s.ctrl v) _ s.ws5]
      exact s.piece_xor (s.piece_P5 v) (s.A_get_mem _) _ ψ
    · refine ⟨by rw [s.bit_ctrl, hb.1]; exact s.ctrlIdx_pos hex, ?_⟩
      have hL5 := (s.halves_of_sec hb).2
      have hxg : extToInt (s.ws5.xExt.grow 1) b =
          ((RegEncoding.toNat (s.env.data.grow 1).active b : ℕ) : ℤ) :=
        extToInt_grow_one _ s.ws5.xExt_canGrow (fun q hq => hb.2.2.2 q (Or.inl hq))
      have hzg : extToInt (s.ws5.zExt.grow 1) b = ((RegEncoding.toNat s.env.work.active b : ℕ) : ℤ) :=
        extToInt_grow_one _ s.ws5.zExt_canGrow (fun q hq => hb.2.2.2 q (Or.inr hq))
      rw [PTP.valf_false, PTP.valf_false, PTP.valf_false, hL5, hxg, hzg]
      ring
  · rw [s.Tj_neg hex, Lookup.eval_xorConst_zero, Lookup.eval_xorConst_zero]
    unfold P5
    rw [s.T₂_neg hex, s.adj_CPPU_zero]
    refine PTP.ptpU_eq_id qs s.Pt_check s.P_adm (-s.φ) s.ops5 (S := s.Sec v 0) (fun b hb => ?_) hψ
    rw [PTP.valf_false (R := s.L5), (s.halves_of_sec_zero hb).2]
    simp

end Phase

/-! ## T3: block agreement -/

section Block

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- ForShor's five-step core of block `v`, written out with its two adjoints unfolded. -/
theorem approx_eval (v : ℕ) (ψ : qs.State) :
    qs.eval (s.cfg v).approxGate ψ =
      qs.eval (Gate.adj s.GH) (qs.eval (Gate.adj (s.P5 v)) (qs.eval s.GQ5 (qs.eval s.G4
        (qs.eval s.G3 (qs.eval s.G2 (qs.eval s.GQ1 (qs.eval (s.P1 v) (qs.eval s.GH ψ)))))))) := by
  have hmod : step5Constant (s.K v) s.env.N % s.env.N = s.T₂ v := Nat.mod_eq_of_lt (s.T₂_lt v)
  have e : (s.cfg v).approxGate =
      (s.GH ;; s.P1 v ;; s.GQ1) ;; s.G2 ;; s.G3 ;; s.G4 ;;
        Gate.adj (s.GH ;; s.P5 v ;; IQFT s.ws5.zExt) := by
    simp only [ModMulConfig.approxGate, cfg, CmodMulInPlaceCore, step1, step5, hmod]
    rfl
  rw [e]
  simp only [eval_seq]
  rw [eval_adj_seq s.GH (s.P5 v ;; IQFT s.ws5.zExt) (H_reg_noIdeal _) rfl,
    eval_adj_seq (s.P5 v) (IQFT s.ws5.zExt) rfl rfl]
  rfl

variable [LowerGateClass qs]

/-- **T3. Block agreement.** On the sector of block `v` with a zero joint word, clean lookup ancillas and fresh
sign qubits, the W1 window is ForShor's `CmodMulInPlaceCore` of `cfg v`. -/
theorem block_agree (v : ℕ) {ψ : qs.State} (hψ : CleanClosure (s.Sec v 0) ψ) :
    s.W qs ψ = qs.eval (s.cfg v).approxGate ψ := by
  have hc : s.ctrl v ∈ s.A.qubits := s.A_get_mem _
  have h1 := s.piece_sec (s.piece_GH (s.ctrl v)) hψ
  have h2 := s.piece_sec (s.piece_P1 v) h1
  have h3 := s.piece_sec (s.piece_GQ1 (s.ctrl v)) h2
  have h4 := s.piece_sec (s.piece_G2 (s.ctrl v)) h3
  have h5 := s.piece_sec (s.piece_G3 (s.ctrl v)) h4
  have h6 := s.piece_sec (s.piece_G4 (s.ctrl v)) h5
  have h7 := s.piece_sec (s.piece_GQ5 (s.ctrl v)) h6
  have h8 := s.piece_sec (s.piece_P5 v) h7
  have h9 := s.piece_sec (Piece.adj (s.piece_GH (s.ctrl v))) h8
  rw [W_apply, approx_eval]
  rw [LKJ, s.lookup_on_block _ (fun a _ => s.Tj_ASize a) hψ, s.piece_xor (s.piece_GH _) hc,
    s.U1_xor v h1, s.piece_xor (s.piece_GQ1 _) hc, s.piece_xor (s.piece_G2 _) hc,
    s.piece_xor (s.piece_G3 _) hc, s.piece_xor (s.piece_G4 _) hc, s.piece_xor (s.piece_GQ5 _) hc,
    s.U5_xor v h7, s.piece_xor (Piece.adj (s.piece_GH _)) hc]
  rw [s.lookup_on_block _ (fun a _ => s.Tj_ASize a) (s.xor_sec (s.Tj_ASize v) h9),
    Lookup.eval_xorConst_xorConst, Nat.xor_self, Lookup.eval_xorConst_zero]

/-- **T3, ket form.** -/
theorem block_agree_ket (v : ℕ) (b : qs.Basis) (hA : RegEncoding.toNat s.A b = v)
    (hL : RegEncoding.toNat s.Lj b = 0) (hanc : RegEncoding.toNat s.anc b = 0) (hF : s.Fresh b) :
    s.W qs (qs.ket b) = qs.eval (s.cfg v).approxGate (qs.ket b) :=
  s.block_agree v (CleanClosure.ket b ⟨hA, hanc, hL, hF⟩)

end Block

/-! ## T4: the ideal window on a block -/

section Ideal

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_seqList_append (l₁ l₂ : List Gate) (ψ : qs.State) :
    qs.eval (Lookup.seqList (l₁ ++ l₂)) ψ =
      qs.eval (Lookup.seqList l₂) (qs.eval (Lookup.seqList l₁) ψ) := by
  induction l₁ generalizing ψ with
  | nil => rw [List.nil_append, Lookup.seqList, eval_id]
  | cons g l ih => rw [List.cons_append, Lookup.seqList, Lookup.seqList, eval_seq, eval_seq, ih]

theorem qAt_not_data {n : ℕ} (hn : n < s.A.width) :
    Lookup.qAt s.A n ∉ s.env.data.active.qubits := by
  rw [Lookup.qAt_eq_get s.A ⟨n, hn⟩]
  exact s.ctrl_not_data ⟨n, hn⟩

theorem data_lt_ASize {x : ℕ} (hx : x < s.env.N) : x < ASize s.env.data.active :=
  lt_of_lt_of_le hx s.env.data_capacity

theorem ctrl_not_data' (v : ℕ) : s.ctrl v ∉ s.env.data.active.qubits := s.ctrl_not_data _

/-- The first `n` ideal multiplications of the window on a ket. -/
theorem ideal_prefix (b : qs.Basis) (hx : RegEncoding.toNat s.env.data.active b < s.env.N) :
    ∀ n ≤ s.A.width,
      qs.eval (Lookup.seqList ((List.range n).map fun i =>
          Gate.idealCtrlModMul (s.k i) s.env.N s.env.data.active (Lookup.qAt s.A i))) (qs.ket b) =
        qs.ket (RegEncoding.writeNat s.env.data.active
          ((∏ i ∈ Finset.range n, if (RegEncoding.toNat s.A b).testBit i then s.k i else 1) *
            RegEncoding.toNat s.env.data.active b % s.env.N) b)
  | 0, _ => by
    simp only [List.range_zero, List.map_nil, Lookup.seqList, eval_id, Finset.range_zero,
      Finset.prod_empty, one_mul, Nat.mod_eq_of_lt hx, RegEncoding.writeNat_toNat]
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, eval_seqList_append,
      ideal_prefix b hx n (by omega)]
    simp only [List.map_cons, List.map_nil, Lookup.seqList, eval_seq, eval_id]
    have hlt : (∏ i ∈ Finset.range n, if (RegEncoding.toNat s.A b).testBit i then s.k i else 1) *
        RegEncoding.toNat s.env.data.active b % s.env.N < s.env.N := Nat.mod_lt _ s.N_pos
    rw [IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_ket_exact _ _ _ _ _
      s.env.modulus_gt_one s.env.data_capacity (s.k_coprime n (by omega)) (s.qAt_not_data (by omega))
      (by rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (s.data_lt_ASize hlt)]; exact hlt),
      writeNat_overwrite_same_reg, RegEncoding.toNat_writeNat_of_lt _ _ _ (s.data_lt_ASize hlt),
      RegEncoding.bit_writeNat_out _ _ _ _ (s.qAt_not_data (by omega)),
      Lookup.bit_qAt s.A b (by omega), Finset.prod_range_succ]
    congr 2
    split_ifs
    · rw [Nat.mul_mod_mod]; congr 1; ring
    · rw [mul_one]

/-- **T4. The ideal window on a block.** On a ket whose data value is below `N`, the ideal window is ForShor's
ideal gate of `cfg v`, `v` the address value. -/
theorem ideal_block (b : qs.Basis) (hx : RegEncoding.toNat s.env.data.active b < s.env.N) :
    qs.eval s.idealWindow (qs.ket b) =
      qs.eval (s.cfg (RegEncoding.toNat s.A b)).idealGate (qs.ket b) := by
  set v := RegEncoding.toNat s.A b with hv
  rw [idealWindow, s.ideal_prefix b hx _ le_rfl]
  show _ = qs.eval (Gate.idealCtrlModMul (s.K v) s.env.N s.env.data.active (s.ctrl v)) (qs.ket b)
  rw [IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_ket_exact _ _ _ _ _
    s.env.modulus_gt_one s.env.data_capacity (s.K_coprime v) (s.ctrl_not_data' v) hx, s.bit_ctrl]
  congr 2
  by_cases hex : ∃ i, i < s.A.width ∧ v.testBit i = true
  · rw [← hv, s.ctrlIdx_pos hex, ite_eq_left rfl, K, ← Finset.prod_filter, Nat.mod_mul_mod]
  · rw [← hv, s.ctrlIdx_neg hex, ite_eq_right Bool.false_ne_true, Finset.prod_eq_one, one_mul,
      Nat.mod_eq_of_lt hx]
    intro i hi
    exact ite_eq_right_iff.2 fun hb => absurd ⟨i, Finset.mem_range.1 hi, hb⟩ hex

end Ideal

/-! ## T5: the window bound -/

section Bound

variable {qs : QSemantics} [RegEncoding qs.Basis]

variable (qs) in
/-- The valid inputs of the window: valid for Algorithm 1, with the joint word and the lookup ancillas zero. -/
def Valid (b : qs.Basis) : Prop :=
  GoodAlgorithm1BasisInput qs s.env.N s.env.data s.env.work s.env.scratch s.flag b ∧
    RegEncoding.toNat s.Lj b = 0 ∧ RegEncoding.toNat s.anc b = 0

/-- Block `v` of the valid inputs. -/
def Blk (v : ℕ) (b : qs.Basis) : Prop := s.Valid qs b ∧ RegEncoding.toNat s.A b = v

theorem A_data_active : s.A.qubits.Disjoint s.env.data.active.qubits := fun q hq hd => by
  obtain ⟨i, rfl⟩ := s.mem_A_get hq
  exact s.ctrl_not_data i hd

/-- A valid input is a finite sum of its address blocks. -/
theorem decompose {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}) :
    ∃ comp : ℕ → qs.State, (∀ v, CleanClosure (s.Blk v) (comp v)) ∧
      ψ = ∑ v ∈ Finset.range (2 ^ s.A.width), comp v := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨fun u => if u = RegEncoding.toNat s.A b then qs.ket b else 0, fun u => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact CleanClosure.ket b ⟨hb, h.symm⟩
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

theorem valid_cc {v : ℕ} {ψ : qs.State} (h : CleanClosure (s.Blk v) ψ) :
    (s.cfg v).ValidState qs ψ := by
  unfold ModMulConfig.ValidState
  induction h with
  | zero => exact Submodule.zero_mem _
  | ket b hb => exact Submodule.subset_span ⟨b, hb.1.1, rfl⟩
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul a _ ih => exact Submodule.smul_mem _ a ih

theorem Blk_sec {v : ℕ} {ψ : qs.State} (h : CleanClosure (s.Blk v) ψ) :
    CleanClosure (s.Sec v 0) ψ :=
  cc_mono (fun _ hb => ⟨hb.2, hb.1.2.2, hb.1.2.1,
    s.fresh_of_good hb.1.1.1.2.1 hb.1.1.1.2.2.2.1⟩) h

variable [GateSemanticsFacts qs]

theorem ideal_cc {v : ℕ} {ψ : qs.State} (h : CleanClosure (s.Blk v) ψ) :
    qs.eval s.idealWindow ψ = qs.eval (s.cfg v).idealGate ψ := by
  induction h with
  | zero => rw [eval_zero, eval_zero]
  | ket b hb =>
    rw [← hb.2]
    exact s.ideal_block b hb.1.1.1.1
  | add _ _ ih1 ih2 => rw [eval_add, eval_add, ih1, ih2]
  | smul a _ ih => rw [eval_smul, eval_smul, ih]

theorem ideal_addr {v : ℕ} {ψ : qs.State} (h : CleanClosure (s.Blk v) ψ) :
    CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v)
      (qs.eval (s.cfg v).idealGate ψ) := by
  refine cc_map (evalL (s.cfg v).idealGate) (fun b hb => ?_) h
  rw [evalL_apply]
  show CleanClosure _
    (qs.eval (Gate.idealCtrlModMul (s.K v) s.env.N s.env.data.active (s.ctrl v)) (qs.ket b))
  rw [IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_ket_exact _ _ _ _ _
    s.env.modulus_gt_one s.env.data_capacity (s.K_coprime v) (s.ctrl_not_data' v) hb.1.1.1.1]
  refine CleanClosure.ket _ ?_
  rw [Lookup.toNat_writeNat_disjoint s.A_data_active]
  exact hb.2

variable [LowerGateClass qs]

/-- The error of block `v` stays in block `v`. -/
theorem err_cc {v : ℕ} {ψ : qs.State} (h : CleanClosure (s.Blk v) ψ) :
    CleanClosure (fun b : qs.Basis => RegEncoding.toNat s.A b = v)
      (s.W qs ψ - qs.eval s.idealWindow ψ) := by
  rw [s.block_agree v (s.Blk_sec h), s.ideal_cc h]
  exact cc_sub (s.piece_addr (s.piece_approx v) (cc_mono (fun _ hb => hb.2) h)) (s.ideal_addr h)

/-- `PTP_BlockAgree` for the W1 window. -/
theorem ptp_block_agree (comp : ℕ → qs.State) (hcomp : ∀ v, CleanClosure (s.Blk v) (comp v)) :
    PTP_BlockAgree qs (Finset.range (2 ^ s.A.width)) (s.W qs) (evalL s.idealWindow) comp s.cfg :=
  fun v _ => ⟨s.block_agree v (s.Blk_sec (hcomp v)), s.ideal_cc (hcomp v)⟩

/-- **T5. The one-window theorem.** For every input in the span of the valid kets (valid for Algorithm 1, joint
word zero, lookup ancillas zero), the W1 window is within `stepErr 1600 η · ‖ψ‖ = √(3200 η) · ‖ψ‖` of the ideal
window. -/
theorem window_bound {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}) :
    ‖s.W qs ψ - qs.eval s.idealWindow ψ‖ ≤ stepErr 1600 η * ‖ψ‖ := by
  obtain ⟨comp, hcomp, rfl⟩ := s.decompose hψ
  have hne : ∀ i j : ℕ, i ≠ j → ∀ b b' : qs.Basis, RegEncoding.toNat s.A b = i →
      RegEncoding.toNat s.A b' = j → b ≠ b' := by
    rintro i j hij b b' hb hb' rfl
    exact hij (hb.symm.trans hb')
  exact ptp_window_step qs _ (s.W qs) (evalL s.idealWindow) comp s.cfg
    (fun v _ => s.valid_cc (hcomp v)) (s.ptp_block_agree comp hcomp)
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb.2 hb'.2)
      (hcomp i) (hcomp j))
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb hb')
      (s.err_cc (hcomp i)) (s.err_cc (hcomp j)))

end Bound

end Shor.W1.Setup

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Setup.block_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.block_agree

/-- info: 'Shor.W1.Setup.ideal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.ideal_block

/-- info: 'Shor.W1.Setup.window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.window_bound
