/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). Component bridges: each IF-native component against
lane ve's Gate-level component, from the exact package Props (VE-Q1a–e, *hypotheses*) and lane ve's proved laws
(VE-P5 `ve_p5_main`, VE-P8 `ve_p8_prep`, VE-P19 `ve_p19_main` and its lemmas, ForShor's `eval_step3_clean_ket`).
-/
import ForShor.Extensions.VE2.LoweredPureOps
import ForShor.Extensions.VE2.Proofs.QROAM
import ForShor.Extensions.VE2.Proofs.Grad
import ForShor.Extensions.VE2.Proofs.EraseStep

/-!
# Component bridges (conditional on VE-Q1a–e)

Every bridge is stated on the span (`CleanClosure`) of the kets its package Prop speaks about, so that it applies
to any branch of a branching state, and returns both the coherent agreement and the AND-adjoint precondition.

* `lookup_agree` (VE-Q1a `NativeLookupKet`, VE-P5): native lookup = `QROAM.qroam` (lane ve's ancillas may differ).
* `qft_agree` (VE-Q1d `NativeQFTGrad`, VE-P8): native QFT (and adjoint) = `pgQFT` after the catalyst preparation.
* `u3_agree` (VE-Q1c `NativeU3Ket`): native U3 = ForShor's `step3`.
* `u4body_agree` (VE-Q1e `NativeU4Spec`): the native XOR body = any `sU4` meeting lane ve's `SignedU4Spec`.
* `erase_branch` (VE-Q1b `NativeEraseBlock`, patched; VE-P19): branch by branch, the native measured erase is
  `(1/√2)^{#AND}` times lane ve's measured `eraseX`.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem eval_zero' [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (U : Gate) : qs.eval U (0 : qs.State) = 0 := by
  have := GateSemanticsCore.eval_smul (qs := qs) U 0 0
  rw [zero_smul, zero_smul] at this; exact this

/-- Two additive, homogeneous maps agreeing on the `P`-kets agree on their span. -/
theorem cc_agree [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {P : qs.Basis → Prop} (F G : qs.State → qs.State)
    (hFa : ∀ φ χ, F (φ + χ) = F φ + F χ) (hFs : ∀ (a : ℂ) φ, F (a • φ) = a • F φ)
    (hGa : ∀ φ χ, G (φ + χ) = G φ + G χ) (hGs : ∀ (a : ℂ) φ, G (a • φ) = a • G φ)
    (hk : ∀ b, P b → F (qs.ket b) = G (qs.ket b)) {φ : qs.State} (h : CleanClosure P φ) : F φ = G φ := by
  induction h with
  | zero =>
    have h1 := hFs 0 0; have h2 := hGs 0 0
    rw [zero_smul, zero_smul] at h1 h2; rw [h1, h2]
  | ket b hb => exact hk b hb
  | add _ _ ih₁ ih₂ => rw [hFa, hGa, ih₁, ih₂]
  | smul a _ ih => rw [hFs, hGs, ih]

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem cc_agree_LG (g : LowGate) (U : Gate) {P : qs.Basis → Prop}
    (hk : ∀ b, P b → LowerGateClass.evalL g (qs.ket b) = qs.eval U (qs.ket b)) {φ : qs.State}
    (h : CleanClosure P φ) : LowerGateClass.evalL g φ = qs.eval U φ :=
  cc_agree _ _ (LowerGateClass.evalL_add g) (LowerGateClass.evalL_smul g) (GateSemanticsCore.eval_add U)
    (GateSemanticsCore.eval_smul U) hk h

theorem cc_mono [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {P Q : qs.Basis → Prop} (hPQ : ∀ b, P b → Q b) {φ : qs.State} (h : CleanClosure P φ) :
    CleanClosure Q φ := by
  induction h with
  | zero => exact .zero
  | ket b hb => exact .ket b (hPQ b hb)
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul a _ ih => exact .smul a ih

theorem toNat_zero' [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (r : Reg) : RegEncoding.toNat r (RegEncoding.zero : qs.Basis) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
  by_cases hi : i < regSize r
  · have := RegEncoding.bit_eq_testBit_toNat r (RegEncoding.zero : qs.Basis) ⟨i, hi⟩
    rw [RegEncoding.bit_zero] at this; exact this.symm
  · apply Nat.testBit_lt_two_pow
    have := RegEncoding.toNat_lt_ASize r (RegEncoding.zero : qs.Basis)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by unfold regSize at hi ⊢; omega))

/-- `AndOK` on the image of a span under a linear map, from the kets (the zero ket among them). -/
theorem andOK_cc_map [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (p : NProg) (g : LowGate) {P : qs.Basis → Prop}
    (hk : ∀ b, P b → AndOK p (LowerGateClass.evalL g (qs.ket b))) (hz : P RegEncoding.zero) {χ : qs.State}
    (h : CleanClosure P χ) : AndOK p (LowerGateClass.evalL g χ) := by
  induction h with
  | zero => rw [MGate.lowGate_evalL_zero_state]; exact andOK_zero_of p (hk _ hz)
  | ket b hb => exact hk b hb
  | add _ _ ih₁ ih₂ => rw [LowerGateClass.evalL_add]; exact andOK_add p ih₁ ih₂
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact andOK_smul p a ih

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem andOK_cc (p : NProg) {P : qs.Basis → Prop} (hk : ∀ b, P b → AndOK p (qs.ket b))
    (hz : P RegEncoding.zero) {φ : qs.State} (h : CleanClosure P φ) : AndOK p φ := by
  have := andOK_cc_map p LowGate.id (P := P) (fun b hb => by rw [LowerGateClass.evalL_id]; exact hk b hb) hz h
  rwa [LowerGateClass.evalL_id] at this

/-! ## Lookup (VE-Q1a) -/

/-- **Lookup bridge.** -/
theorem lookup_agree (hN : NativeLookupKet qs) (Ahi Alo bank ancN ancV : Reg) (W : ℕ) (T : ℕ → ℕ)
    (d1 : Ahi.qubits.Disjoint Alo.qubits) (d2 : Ahi.qubits.Disjoint bank.qubits)
    (d3 : Ahi.qubits.Disjoint ancN.qubits) (d4 : Alo.qubits.Disjoint bank.qubits)
    (d5 : Alo.qubits.Disjoint ancN.qubits) (d6 : bank.qubits.Disjoint ancN.qubits)
    (e3 : Ahi.qubits.Disjoint ancV.qubits) (e5 : Alo.qubits.Disjoint ancV.qubits)
    (e6 : bank.qubits.Disjoint ancV.qubits)
    (hw : bank.width = 2 ^ Alo.width * W) (ha : Ahi.width = ancN.width + 1) (ha1 : 1 ≤ ancN.width)
    (haV : Ahi.width ≤ ancV.width + 1) (hT : ∀ v, T v < 2 ^ W) {φ : qs.State}
    (h : CleanClosure (fun b => RegEncoding.toNat bank b = 0 ∧ RegEncoding.toNat ancN b = 0 ∧
      RegEncoding.toNat ancV b = 0) φ) :
    LowerGateClass.evalL (NProg.coh (lookupN Ahi Alo bank ancN W T)) φ =
        qs.eval (QROAM.qroam Ahi Alo bank ancV W T) φ ∧ AndOK (lookupN Ahi Alo bank ancN W T) φ := by
  have hk := fun b (hb : RegEncoding.toNat bank b = 0 ∧ RegEncoding.toNat ancN b = 0 ∧
      RegEncoding.toNat ancV b = 0) =>
    hN Ahi Alo bank ancN W T d1 d2 d3 d4 d5 d6 hw ha ha1 hT b hb.1 hb.2.1
  refine ⟨cc_agree_LG _ _ (fun b hb => ?_) h,
    andOK_cc _ (fun b hb => (hk b hb).2) ⟨toNat_zero' _, toNat_zero' _, toNat_zero' _⟩ h⟩
  rw [(hk b hb).1, Shor.VE2.Reference.ve_p5_main qs Ahi Alo bank ancV W T d1 d2 e3 d4 e5 e6 hw haV hT b hb.1
    hb.2.2]

/-! ## QFT (VE-Q1d) -/

/-- **QFT bridge**, on the catalyst-prepared span. -/
theorem qft_agree (hQ : NativeQFTGrad qs) (Rw cat hel : Reg) (b : ℕ) (h1 : 1 ≤ Rw.width) (h3 : 3 ≤ b)
    (hb : b ≤ cat.width) (hh : hel.width = b - 2) (hnd : (Rw.qubits ++ cat.qubits ++ hel.qubits).Nodup)
    {χ : qs.State}
    (h : CleanClosure (fun x => RegEncoding.toNat cat x = 0 ∧ RegEncoding.toNat hel x = 0) χ) :
    (LowerGateClass.evalL (NProg.coh (qftN Rw.qubits b cat.qubits.reverse hel.qubits))
          (LowerGateClass.evalL (Grad.prepGrad cat) χ) =
        LowerGateClass.evalL (GradQFT.pgQFT Rw.qubits b) (LowerGateClass.evalL (Grad.prepGrad cat) χ) ∧
      AndOK (qftN Rw.qubits b cat.qubits.reverse hel.qubits) (LowerGateClass.evalL (Grad.prepGrad cat) χ)) ∧
    (LowerGateClass.evalL (NProg.coh (NProg.adj (qftN Rw.qubits b cat.qubits.reverse hel.qubits)))
          (LowerGateClass.evalL (Grad.prepGrad cat) χ) =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT Rw.qubits b))
          (LowerGateClass.evalL (Grad.prepGrad cat) χ) ∧
      AndOK (NProg.adj (qftN Rw.qubits b cat.qubits.reverse hel.qubits))
        (LowerGateClass.evalL (Grad.prepGrad cat) χ)) := by
  have hk := fun x (hx : RegEncoding.toNat cat x = 0 ∧ RegEncoding.toNat hel x = 0) =>
    hQ Rw cat hel b h1 h3 hb hh hnd x hx.1 hx.2
  have hp := fun x (hx : RegEncoding.toNat cat x = 0 ∧ RegEncoding.toNat hel x = 0) =>
    Shor.VE2.Reference.ve_p8_prep qs cat x hx.1
  have hz : RegEncoding.toNat cat (RegEncoding.zero : qs.Basis) = 0 ∧
      RegEncoding.toNat hel (RegEncoding.zero : qs.Basis) = 0 := ⟨toNat_zero' _, toNat_zero' _⟩
  have ag : ∀ g₁ g₂ : LowGate, (∀ x, RegEncoding.toNat cat x = 0 ∧ RegEncoding.toNat hel x = 0 →
      LowerGateClass.evalL g₁ (Grad.gradState cat x) = LowerGateClass.evalL g₂ (Grad.gradState cat x)) →
      LowerGateClass.evalL g₁ (LowerGateClass.evalL (Grad.prepGrad cat) χ) =
        LowerGateClass.evalL g₂ (LowerGateClass.evalL (Grad.prepGrad cat) χ) := by
    intro g₁ g₂ hg
    refine cc_agree (fun φ => LowerGateClass.evalL g₁ (LowerGateClass.evalL (Grad.prepGrad cat) φ))
      (fun φ => LowerGateClass.evalL g₂ (LowerGateClass.evalL (Grad.prepGrad cat) φ)) ?_ ?_ ?_ ?_ ?_ h
    · intro φ ψ; simp only [LowerGateClass.evalL_add]
    · intro a φ; simp only [LowerGateClass.evalL_smul]
    · intro φ ψ; simp only [LowerGateClass.evalL_add]
    · intro a φ; simp only [LowerGateClass.evalL_smul]
    · intro x hx; show LowerGateClass.evalL g₁ _ = LowerGateClass.evalL g₂ _; rw [hp x hx]; exact hg x hx
  refine ⟨⟨ag _ _ (fun x hx => (hk x hx).1.1),
      andOK_cc_map _ _ (fun x hx => by rw [hp x hx]; exact (hk x hx).1.2) hz h⟩,
    ⟨ag _ _ (fun x hx => (hk x hx).2.1),
      andOK_cc_map _ _ (fun x hx => by rw [hp x hx]; exact (hk x hx).2.2) hz h⟩⟩

/-! ## U3 (VE-Q1c) -/

/-- **U3 bridge**: the native U3 is ForShor's `step3` on its clean span. -/
theorem u3_agree (hU : NativeU3Ket qs) (n N : ℕ) (dc H : Reg) (flag : ℕ) (x_ext scratch : ExtReg)
    (h1 : 1 ≤ n) (hdc : dc.width = n + 1) (hH : H.width = 2 * n + 1) (hN : N < 2 ^ (n + 1))
    (hnd : (dc.qubits ++ H.qubits ++ [flag]).Nodup) (hxe : x_ext.active = dc)
    (hout : QubitOutside flag x_ext.active) {φ : qs.State}
    (h : CleanClosure (fun x => RegEncoding.toNat (qubitReg flag) x = 0 ∧ RegEncoding.toNat H x = 0) φ) :
    LowerGateClass.evalL (NProg.coh (u3N n N dc.qubits flag H.qubits)) φ = qs.eval (step3 N x_ext scratch flag) φ ∧
      AndOK (u3N n N dc.qubits flag H.qubits) φ := by
  have hk := fun x (hx : RegEncoding.toNat (qubitReg flag) x = 0 ∧ RegEncoding.toNat H x = 0) =>
    hU n N dc H flag h1 hdc hH hN hnd x (bit_false_of_qubitReg_toNat_zero (qs := qs) flag x hx.1) hx.2
  refine ⟨cc_agree_LG _ _ (fun x hx => ?_) h,
    andOK_cc _ (fun x hx => (hk x hx).2) ⟨toNat_zero' _, toNat_zero' _⟩ h⟩
  rw [(hk x hx).1, eval_step3_clean_ket (qs := qs) N x_ext scratch flag x hout hx.1, hxe]

/-! ## U4 body (VE-Q1e) -/

/-- **U4 bridge**: the native XOR body is any `sU4` meeting lane ve's `SignedU4Spec`, on the span of the kets that
are clean for both. -/
theorem u4body_agree (hU : NativeU4Spec qs) {n m N g : ℕ} {dc work acc rp gh : Reg} {flag : ℕ}
    (hN : N < 2 ^ n) (hn : 1 ≤ n) (hm : 1 ≤ m) (hdc : dc.width = n + 1) (hwk : work.width = m)
    (hwc : u4Wc n m N g = n + g + 2) (hacc : acc.width = n + g + 2) (hrp : rp.width = g + 1)
    (hgh : gh.width = 3 * (n + g + 2) - 1)
    (hnd : (dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup)
    (hfl : flag ∉ dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits)
    (sU4 : Gate) (dataE workE : ExtReg) (Clean : qs.Basis → Prop)
    (hS : U4.SignedU4Spec qs sU4 N m g dataE workE flag Clean) (hd : dataE.active = dc) (hw : workE.active = work)
    (hz : Clean RegEncoding.zero) {φ : qs.State}
    (h : CleanClosure (fun x => Clean x ∧ RegEncoding.toNat acc x = 0 ∧ RegEncoding.toNat rp x = 0 ∧
      RegEncoding.toNat gh x = 0) φ) :
    LowerGateClass.evalL (NProg.coh (u4BodyN n m N g dc.qubits work.qubits flag acc.qubits rp.qubits gh.qubits)) φ =
        qs.eval sU4 φ ∧
      AndOK (u4BodyN n m N g dc.qubits work.qubits flag acc.qubits rp.qubits gh.qubits) φ := by
  have hk := fun x (hx : Clean x ∧ RegEncoding.toNat acc x = 0 ∧ RegEncoding.toNat rp x = 0 ∧
      RegEncoding.toNat gh x = 0) =>
    hU n m N g dc work acc rp gh flag hN hn hm hdc hwk hwc hacc hrp hgh hnd hfl x hx.2.1 hx.2.2.1 hx.2.2.2
  refine ⟨cc_agree_LG _ _ (fun x hx => ?_) h,
    andOK_cc _ (fun x hx => (hk x hx).2) ⟨hz, toNat_zero' _, toNat_zero' _, toNat_zero' _⟩ h⟩
  rw [(hk x hx).1, hS x hx.1, hd, hw]
  congr 2
  cases RegEncoding.bit flag x <;>
    cases U4.u4Pred N m g (RegEncoding.toNat dc x) (RegEncoding.toNat work x) <;> rfl

/-! ## Erase (VE-Q1b, patched) -/

theorem inv_sqrt_two_pow (w : ℕ) :
    (((1 / Real.sqrt (2 ^ w) : ℝ) : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ w := by
  rw [← Complex.ofReal_pow]
  congr 1
  have e : Real.sqrt (2 ^ w) = Real.sqrt 2 ^ w := by
    rw [show (2 : ℝ) ^ w = (Real.sqrt 2 ^ w) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]
    exact Real.sqrt_sq (by positivity)
  rw [e, div_pow, one_pow]

/-- **Erase bridge.** Branch by branch, the native measured erase (one-hot wires `oh`, unary ancillas `anc`) of
lane ve's setup is `(1/√2)^{#AND}` times lane ve's measured `eraseX`; the AND slots `y` are appended after the bank
slots `z`. -/
theorem erase_branch (hE : NativeEraseBlock qs) {η : ℝ} (s : Setup η) (oh anc : Reg)
    (hA2 : 2 ≤ s.w.A.width) (hoh : oh.width = 2 ^ (s.w.A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = s.w.A.width - s.w.A.width / 2)
    (d1 : s.w.A.qubits.Disjoint s.bank.qubits) (d2 : s.w.A.qubits.Disjoint oh.qubits)
    (d3 : s.w.A.qubits.Disjoint anc.qubits) (d4 : s.bank.qubits.Disjoint oh.qubits)
    (d5 : s.bank.qubits.Disjoint anc.qubits) (d6 : oh.qubits.Disjoint anc.qubits)
    (hB : ∀ v, s.B v < 2 ^ s.bank.width) (o : ℕ) (ψ : MState qs) (hsupp : ∀ r : Record, r.length ≠ o → ψ r = 0)
    (hcl : ∀ r, CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0)
      (ψ r)) :
    (∀ r z y : Record, r.length = o → z.length = s.bank.width → y.length = eraseAndSlots s.w.A.width →
      (NProg.toX (eraseN s.w.A s.bank oh anc s.B o)).eval ψ (r ++ z ++ y) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ eraseAndSlots s.w.A.width •
          (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval ψ (r ++ z)) ∧
    (∀ x : Record, x.length ≠ o + s.bank.width + eraseAndSlots s.w.A.width →
      (NProg.toX (eraseN s.w.A s.bank oh anc s.B o)).eval ψ x = 0) := by
  obtain ⟨hA, hS⟩ := hE s.w.A s.bank oh anc s.B (fun b => s.sf_Q qs b) (Gate.adj s.qroamG) hA2 hoh hanc
    d1 d2 d3 d4 d5 d6 hB (fun b hP hb => s.sf_N3_adj qs b ⟨hb, hP⟩) o ψ hsupp
    (fun r => cc_mono (fun b hb => ⟨hb.1.1, hb.2.1, hb.2.2, hb.1.2.1, hb.1.2.2⟩) (hcl r))
  refine ⟨fun r z y hr hz hy => ?_, hS⟩
  have hP : ∀ r, CleanClosure (s.sf_P qs) (ψ r) := fun r => cc_mono (fun b hb => hb.1) (hcl r)
  have hz' : z.length = s.bank.qubits.length := hz
  have hR := Shor.VE2.sf_eval_measureList (qs := qs) s.bank.qubits
    ((MGateX.unitary (H_reg s.bank)).eval ((MGateX.unitary (Gate.adj s.qroamG)).eval ψ)) r z hz'
  try simp only [MGateX.eval] at hR
  rw [hA r z y hr hz hy, Shor.VE2.Reference.ve_p19_main s qs o ψ hsupp hP]
  simp only [Shor.VE2.auxBank, MGateX.eval]
  rw [hR, (Shor.VE2.Setup.sf_N5_closure s qs z hz (ψ r) (hP r)).2, inv_sqrt_two_pow, smul_smul]
  rfl

end

end Shor.VE2.Native
