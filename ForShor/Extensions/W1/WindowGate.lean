/-
Provenance (W1 engineering: the Gate realisation of the window, for VE-P3). New (drafted in the campaign's `lean/drafts/`).
-/
import ForShor.Extensions.W1.Chain

/-!
# W1: a `Gate` realisation of the window

`MGate.unitary` takes a `Gate`, but the W1 window `Setup.W` is a linear map (its phase triple products are
`LowGate`s). This module gives a `Gate` `Setup.WG` that equals `Setup.W` on every state whose lookup ancillas and
two sign qubits are zero, in particular on the window's valid span (`WG_eq_W_valid`).

The uncontrolled unsigned phase triple product `exp(iπ a · T · y · z)` is the `Gate`
`ptpGate a T yE zE = ∏_{ℓ < |T|} CSignedPhaseProd (T[ℓ]) (a · 2^ℓ) yE zE` (one controlled signed phase product per
table bit; `ptpGate_ket`). On fresh states it agrees with `PTP.ptpU` (`U1g_eq`, `U5g_eq`).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step
open Shor.W1.Lookup (xorConst lookupGate xorWrite)

namespace Shor.W1.Setup

/-- The uncontrolled unsigned phase triple product with table register `T`, as a `Gate`. -/
def ptpGate (a : Angle) (T : Reg) (yE zE : ExtReg) : Gate :=
  Lookup.seqList ((List.range T.width).map fun ℓ =>
    Gate.CSignedPhaseProd (Lookup.qAt T ℓ) (a * 2 ^ ℓ) yE zE)

section PtpGate

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem ptpGate_prefix (a : Angle) (T : Reg) (yE zE : ExtReg) (b : qs.Basis) :
    ∀ n, n ≤ T.width →
      qs.eval (Lookup.seqList ((List.range n).map fun ℓ =>
          Gate.CSignedPhaseProd (Lookup.qAt T ℓ) (a * 2 ^ ℓ) yE zE)) (qs.ket b) =
        Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
          ((((RegEncoding.toNat T b % 2 ^ n : ℕ) : ℂ)) * ((extToInt yE b : ℤ) : ℂ) *
            ((extToInt zE b : ℤ) : ℂ))) • qs.ket b
  | 0, _ => by
    simp only [List.range_zero, List.map_nil, Lookup.seqList, eval_id, pow_zero, Nat.mod_one,
      Nat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_smul]
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, eval_seqList_append, ptpGate_prefix a T yE zE b n (by omega)]
    simp only [List.map_cons, List.map_nil, Lookup.seqList, eval_seq, eval_id, eval_smul]
    rw [PhaseSemantics.eval_CSignedPhaseProd_ket (qs := qs), Lookup.bit_qAt T b (i := n) (by omega),
      Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases hbit : (RegEncoding.toNat T b).testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero]
    · rw [ite_eq_left_of_eq_true _ _ (eq_self true), smul_smul, ← Complex.exp_add, Bool.toNat_true, mul_one]
      congr 2
      rw [Angle.toReal_mul_rat]
      push_cast
      ring

/-- **The ket law of `ptpGate`.** -/
theorem ptpGate_ket (a : Angle) (T : Reg) (yE zE : ExtReg) (b : qs.Basis) :
    qs.eval (ptpGate a T yE zE) (qs.ket b) =
      Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
        ((((RegEncoding.toNat T b : ℕ) : ℂ)) * ((extToInt yE b : ℤ) : ℂ) * ((extToInt zE b : ℤ) : ℂ))) •
        qs.ket b := by
  have h := ptpGate_prefix a T yE zE b T.width le_rfl
  have hlt : RegEncoding.toNat T b < 2 ^ T.width := by
    simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize T b
  rwa [Nat.mod_eq_of_lt hlt] at h

end PtpGate

variable {η : ℝ} (s : Setup η)

/-- U1 as a `Gate`. -/
def U1g : Gate := ptpGate s.φ s.L1 (s.ws1.xExt.grow 1) (s.ws1.zExt.grow 1)

/-- U5 as a `Gate`. -/
def U5g : Gate := ptpGate (-s.φ) s.L5 (s.ws5.xExt.grow 1) (s.ws5.zExt.grow 1)

/-- **The W1 window as a `Gate`.** -/
def WG : Gate :=
  s.LKJ ;; s.GH ;; s.U1g ;; s.GQ1 ;; s.G2 ;; s.G3 ;; s.G4 ;; s.GQ5 ;; s.U5g ;; Gate.adj s.GH ;; s.LKJ

/-- Lookup ancillas zero and both sign qubits zero. -/
def AF {Basis : Type*} [RegEncoding Basis] (b : Basis) : Prop := RegEncoding.toNat s.anc b = 0 ∧ s.Fresh b

section Realise

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem U1g_eq {ψ : qs.State} (h : CleanClosure s.AF ψ) : qs.eval s.U1g ψ = s.U1 qs ψ := by
  induction h with
  | zero => rw [eval_zero, map_zero]
  | ket b hb =>
    rw [U1, PTP.ptpUL_apply, PTP.ptpU_ket qs s.Pt_check s.P_adm s.φ s.ops1 b, U1g, ptpGate_ket]
    have hxg : extToInt (s.ws1.xExt.grow 1) b = ((RegEncoding.toNat s.env.data.active b : ℕ) : ℤ) :=
      extToInt_grow_one _ s.ws1.xExt_canGrow (fun q hq => hb.2 q (Or.inl hq))
    have hzg : extToInt (s.ws1.zExt.grow 1) b = ((RegEncoding.toNat s.env.work.active b : ℕ) : ℤ) :=
      extToInt_grow_one _ s.ws1.zExt_canGrow (fun q hq => hb.2 q (Or.inr hq))
    rw [hxg, hzg]
    simp only [PTP.eigenU, PTP.valf_false, Int.cast_natCast]
  | add _ _ ih1 ih2 => rw [eval_add, map_add, ih1, ih2]
  | smul c _ ih => rw [eval_smul, map_smul, ih]

theorem U5g_eq {ψ : qs.State} (h : CleanClosure s.AF ψ) : qs.eval s.U5g ψ = s.U5 qs ψ := by
  induction h with
  | zero => rw [eval_zero, map_zero]
  | ket b hb =>
    rw [U5, PTP.ptpUL_apply, PTP.ptpU_ket qs s.Pt_check s.P_adm (-s.φ) s.ops5 b, U5g, ptpGate_ket]
    have hxg : extToInt (s.ws5.xExt.grow 1) b =
        ((RegEncoding.toNat (s.env.data.grow 1).active b : ℕ) : ℤ) :=
      extToInt_grow_one _ s.ws5.xExt_canGrow (fun q hq => hb.2 q (Or.inl hq))
    have hzg : extToInt (s.ws5.zExt.grow 1) b = ((RegEncoding.toNat s.env.work.active b : ℕ) : ℤ) :=
      extToInt_grow_one _ s.ws5.zExt_canGrow (fun q hq => hb.2 q (Or.inr hq))
    rw [hxg, hzg]
    simp only [PTP.eigenU, PTP.valf_false, Int.cast_natCast]
    congr 2
    ring
  | add _ _ ih1 ih2 => rw [eval_add, map_add, ih1, ih2]
  | smul c _ ih => rw [eval_smul, map_smul, ih]

omit [LowerGateClass qs] in
/-- A piece keeps `AF`. -/
theorem piece_AF {c : ℕ} {G : Gate} (hG : s.piece c G) {ψ : qs.State} (h : CleanClosure s.AF ψ) :
    CleanClosure s.AF (qs.eval G ψ) := by
  refine cleanClosure_eval G hG.1 (fun b b' hb => ?_) h
  unfold AF Fresh
  rw [agree_toNat (s.piece_not_writes hG fun q hq => s.anc_not_own hq) hb]
  refine and_congr Iff.rfl (forall_congr' fun q => imp_congr_right fun hq => ?_)
  rw [hb q fun hw => (s.freshQ_free hq).1 (hG.2.1 q hw)]

omit [LowerGateClass qs] in
/-- The joint lookup keeps `AF`. -/
theorem LKJ_AF {ψ : qs.State} (h : CleanClosure s.AF ψ) : CleanClosure s.AF (qs.eval s.LKJ ψ) := by
  refine cc_map (evalL s.LKJ) (fun b hb => ?_) h
  rw [evalL_apply, LKJ, Lookup.eval_lookupGate_ket _ _ _ _ s.A_Lj s.A_anc s.Lj_anc s.anc_width
    (fun a _ => s.Tj_ASize a) b hb.1]
  refine CleanClosure.ket _ ⟨?_, fun q hq => ?_⟩
  · rw [Lookup.toNat_xorWrite_disjoint s.Lj_anc.symm]; exact hb.1
  · rw [Lookup.bit_xorWrite_out _ _ _ (s.freshQ_free hq).2]; exact hb.2 q hq

/-- U1 keeps `AF` (it is diagonal). -/
theorem U1_AF {ψ : qs.State} (h : CleanClosure s.AF ψ) : CleanClosure s.AF (s.U1 qs ψ) :=
  PTP.ptpU_cc qs s.Pt_check s.P_adm _ s.ops1 h

/-- **The Gate realisation.** On every state whose lookup ancillas and sign qubits are zero, `WG = W`. -/
theorem WG_eq_W {ψ : qs.State} (h : CleanClosure s.AF ψ) : qs.eval s.WG ψ = s.W qs ψ := by
  have h1 := s.LKJ_AF h
  have h2 := s.piece_AF (s.piece_GH 0) h1
  have h3 := s.U1_AF h2
  have h4 := s.piece_AF (s.piece_GQ1 0) h3
  have h5 := s.piece_AF (s.piece_G2 0) h4
  have h6 := s.piece_AF (s.piece_G3 0) h5
  have h7 := s.piece_AF (s.piece_G4 0) h6
  have h8 := s.piece_AF (s.piece_GQ5 0) h7
  simp only [WG, eval_seq]
  rw [W_apply, s.U1g_eq h2, s.U5g_eq h8]

/-- **The Gate realisation on the valid span** (the hypothesis `W1FamilyE` asks for). -/
theorem WG_eq_W_valid {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}) :
    qs.eval s.WG ψ = s.W qs ψ :=
  s.WG_eq_W (cc_mono (fun _ hb => ⟨hb.2.2, s.fresh_of_good hb.1.1.2.1 hb.1.1.2.2.2.1⟩)
    (cc_of_mem_span hψ))

end Realise

end Shor.W1.Setup

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Setup.WG_eq_W_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.WG_eq_W_valid
