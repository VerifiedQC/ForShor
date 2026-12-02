import Hybrid.Construction
import Hybrid.StreamArithmetic
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.CmpLtNW

namespace Hybrid

open Shor ArithmeticAQFT

def streamBodyBasis (l : Layout) (M : Nat) (b : Model.ModelBasis) : Model.ModelBasis :=
  let a := -(M : ℤ)
  let lo := splitRemainder (ASize l.lowWork) a (RegEncoding.toNat l.lowWork b)
  let high := splitQuotient (ASize l.lowWork) a (RegEncoding.toNat l.lowWork b) +
    a * (RegEncoding.toNat l.highWork b : ℤ)
  RegEncoding.writeNat l.accum (translatedLabel l.accum (RegEncoding.toNat l.accum b : ℤ) high)
    (RegEncoding.writeNat l.lowWork lo b)

def maskedCopyBasis (l : Layout) (b : Model.ModelBasis) : Model.ModelBasis :=
  Function.update b l.flag (xor (b l.flag) ((!b l.top) && b l.helper))

def streamedComparatorBasis (l : Layout) (N : Nat) (b : Model.ModelBasis) : Model.ModelBasis :=
  Function.update b l.flag (xor (b l.flag)
    (decide (RegEncoding.toNat l.fullData b * ASize l.work < N * RegEncoding.toNat l.work b)))

theorem streamBody_basis (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle)
    (l : Layout) (M : Nat) (hM : Odd (M : ℤ))
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (streamBody middle l M) (Model.qs.ket b) =
      Model.qs.ket (streamBodyBasis l M b) :=
  splitTransferWithHigh_basis Model.qs middle code hmiddle _ hM.neg l.lowWork l.highWork l.accum
    l.low_accum l.high_accum lowStable accumStable b hb

private theorem modelX_ket (q : Nat) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (.X q) (Model.qs.ket b) =
      Model.qs.ket (Model.xBasis q b) :=
  LowerGateClass.evalL_X_ket (qs := Model.qs) q b

theorem maskedCopy_basis (l : Layout) (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (maskedCopy l) (Model.qs.ket b) =
      Model.qs.ket (maskedCopyBasis l b) := by
  simp only [maskedCopy, LowerGateClass.evalL_seq, modelX_ket, LowerGateClass.evalL_Toffoli_ket]
  congr 1
  change Model.xBasis l.top (toffoliBasis (Basis := Model.ModelBasis) l.top l.helper l.flag
    (Model.xBasis l.top b)) = _
  unfold maskedCopyBasis
  simp only [Model.toffoliBasis_eq, Model.xBasis_eq]
  have hft := l.flag_ne_top
  have hfh := l.flag_ne_helper
  have hth := l.top_ne_helper
  simp only [hth, hft.symm, hfh.symm, or_false, ite_false, Function.update_self,
    Function.update_of_ne hth.symm]
  funext q
  by_cases hqf : q = l.flag
  · subst q
    cases ht : b l.top <;> cases hh : b l.helper <;> cases hf : b l.flag <;>
      simp [hf, hft, hft.symm]
  · by_cases hqt : q = l.top
    · subst q
      cases ht : b l.top <;> cases hh : b l.helper <;> simp [ht, hft.symm]
    · cases ht : b l.top <;> cases hh : b l.helper <;> simp [hqf, hqt]

private theorem read_flag_update (r : Reg) {flag : Nat} (hf : flag ∉ r.qubits)
    (b : Model.ModelBasis) (v : Bool) :
    RegEncoding.toNat r (Function.update b flag v) = RegEncoding.toNat r b := by
  change Model.toNatList r.qubits (Function.update b flag v) = Model.toNatList r.qubits b
  apply Model.toNatList_congr
  intro q hq
  have hqf : q ≠ flag := by
    intro he
    subst q
    exact hf hq
  exact Function.update_of_ne hqf _ _

private theorem write_flag_update (r : Reg) {flag : Nat} (hf : flag ∉ r.qubits)
    (n : ℕ) (b : Model.ModelBasis) (v : Bool) :
    RegEncoding.writeNat r n (Function.update b flag v) =
      Function.update (RegEncoding.writeNat r n b) flag v := by
  repeat rw [Model.writeNat_eq]
  funext q
  by_cases he : q = flag
  · subst q
    simp [Model.mWriteNat, hf]
  · simp [Model.mWriteNat, he]

theorem streamBodyBasis_flag_update (l : Layout) (M : Nat) (b : Model.ModelBasis) (v : Bool) :
    streamBodyBasis l M (Function.update b l.flag v) =
      Function.update (streamBodyBasis l M b) l.flag v := by
  have hf : l.flag ∉ l.accum.qubits := by simp [l.flag_not_data, l.flag_ne_helper]
  simp only [streamBodyBasis, read_flag_update l.lowWork l.flag_not_low,
    read_flag_update l.highWork l.flag_not_high, read_flag_update l.accum hf,
    write_flag_update l.lowWork l.flag_not_low, write_flag_update l.accum hf]

theorem streamBodyBasis_top (l : Layout) (M : Nat) (b : Model.ModelBasis) :
    streamBodyBasis l M b l.top = b l.top := by
  change RegEncoding.bit l.top (streamBodyBasis l M b) = RegEncoding.bit l.top b
  simp only [streamBodyBasis, l.top_write_accum, l.top_write_low]

private theorem streamBodyBasis_packed (l : Layout) (M : Nat) (b : Model.ModelBasis) :
    (RegEncoding.toNat l.lowWork (streamBodyBasis l M b) : ℤ) +
        (ASize l.lowWork : ℤ) * (RegEncoding.toNat l.accum (streamBodyBasis l M b) : ℤ) =
      ((ASize l.lowWork : ℤ) * (RegEncoding.toNat l.accum b : ℤ) -
        (M : ℤ) * (RegEncoding.toNat l.work b : ℤ)) %
        ((ASize l.lowWork : ℤ) * (ASize l.accum : ℤ)) := by
  let K := ASize l.lowWork
  let B := ASize l.accum
  let a : ℤ := -(M : ℤ)
  let L := RegEncoding.toNat l.lowWork b
  let H := RegEncoding.toNat l.highWork b
  let V := RegEncoding.toNat l.accum b
  let lo := splitRemainder K a L
  let hi := translatedLabel l.accum (V : ℤ) (splitQuotient K a L + a * (H : ℤ))
  let output := RegEncoding.writeNat l.accum hi (RegEncoding.writeNat l.lowWork lo b)
  have hK : 0 < (K : ℤ) := by exact_mod_cast (show 0 < K by simp [K, ASize])
  have hB : 0 < (B : ℤ) := by exact_mod_cast (show 0 < B by simp [B, ASize])
  have hlo : lo < K := splitRemainder_lt (by simp [K, ASize]) a L
  have hhi : hi < B := translatedLabel_lt .. 
  have hreadL : RegEncoding.toNat l.lowWork output = lo := by
    unfold output
    rw [RegEncoding.toNat_left_write_right _ _ l.low_accum]
    exact RegEncoding.toNat_writeNat_of_lt _ _ _ hlo
  have hreadH : RegEncoding.toNat l.accum output = hi :=
    RegEncoding.toNat_writeNat_of_lt _ _ _ hhi
  have hcastLo : (lo : ℤ) = StreamArithmetic.low K a L := by
    unfold lo splitRemainder StreamArithmetic.low
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')
  have hcastHi : (hi : ℤ) = StreamArithmetic.high K B a ((L : ℤ)) ((V : ℤ) - (M : ℤ) * (H : ℤ)) := by
    unfold hi translatedLabel StreamArithmetic.high
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hB.ne')]
    unfold splitQuotient StreamArithmetic.quotient a B
    congr 1
    ring
  change (RegEncoding.toNat l.lowWork output : ℤ) + (K : ℤ) * (RegEncoding.toNat l.accum output : ℤ) = _
  rw [hreadL, hreadH, hcastLo, hcastHi, StreamArithmetic.split_product hK hB, l.read_work]
  push_cast
  rfl

private theorem streamBodyBasis_helper (l : Layout) (M : Nat) (b : Model.ModelBasis) :
    streamBodyBasis l M b l.helper =
      decide ((ASize l.data : ℤ) * (ASize l.lowWork : ℤ) ≤
        (((RegEncoding.toNat l.data b : ℤ) + (if b l.helper then (ASize l.data : ℤ) else 0)) *
          (ASize l.lowWork : ℤ) - (M : ℤ) * (RegEncoding.toNat l.work b : ℤ)) %
          (2 * ((ASize l.data : ℤ) * (ASize l.lowWork : ℤ)))) := by
  let out := streamBodyBasis l M b
  have hhelp := l.helper_of_read_accum out
  change out l.helper = _ at hhelp ⊢
  rw [hhelp]
  have hp := streamBodyBasis_packed l M b
  rw [l.asize_accum, l.read_accum b] at hp
  push_cast at hp
  have hp' : (RegEncoding.toNat l.lowWork out : ℤ) +
        (ASize l.lowWork : ℤ) * (RegEncoding.toNat l.accum out : ℤ) =
      (((RegEncoding.toNat l.data b : ℤ) + (if b l.helper then (ASize l.data : ℤ) else 0)) *
          (ASize l.lowWork : ℤ) - (M : ℤ) * (RegEncoding.toNat l.work b : ℤ)) %
          (2 * ((ASize l.data : ℤ) * (ASize l.lowWork : ℤ))) := by
    have hh : ((RegEncoding.bit l.helper b).toNat : ℤ) =
        (if b l.helper then 1 else 0) := by
      change ((b l.helper).toNat : ℤ) = _
      cases b l.helper <;> decide
    have hv : (ASize l.data : ℤ) * (if b l.helper then 1 else 0) =
        (if b l.helper then (ASize l.data : ℤ) else 0) := by
      cases b l.helper <;> simp
    rw [hh, hv] at hp
    change (RegEncoding.toNat l.lowWork out : ℤ) +
      (ASize l.lowWork : ℤ) * (RegEncoding.toNat l.accum out : ℤ) = _ at hp
    rw [hp]
    congr 1 <;> ring
  rw [← hp']
  congr 1
  apply propext
  have hk : (0 : ℤ) < ASize l.lowWork := by
    exact_mod_cast (show 0 < ASize l.lowWork by simp [ASize])
  have hlo : (0 : ℤ) ≤ (RegEncoding.toNat l.lowWork out : ℤ) := by positivity
  have hlt : (RegEncoding.toNat l.lowWork out : ℤ) < ASize l.lowWork := by
    exact_mod_cast RegEncoding.toNat_lt_ASize l.lowWork out
  constructor
  · intro h
    have h' : (ASize l.data : ℤ) ≤ RegEncoding.toNat l.accum out := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left h' hk.le
    nlinarith
  · intro h
    by_contra hn
    have h' : (RegEncoding.toNat l.accum out : ℤ) + 1 ≤ ASize l.data := by exact_mod_cast (show _ from Nat.succ_le_of_lt (Nat.lt_of_not_ge hn))
    have hm := mul_le_mul_of_nonneg_left h' hk.le
    nlinarith

#print axioms streamBody_basis
#print axioms maskedCopy_basis
#print axioms streamBodyBasis_helper

theorem maskFlag_body (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (b : Model.ModelBasis) :
    xor (xor (b l.flag) ((!b l.top) && b l.helper))
      ((!b l.top) && streamBodyBasis l M b l.helper) =
      xor (b l.flag)
        (decide (RegEncoding.toNat l.fullData b * ASize l.work < N * RegEncoding.toNat l.work b)) := by
  let K := ASize l.lowWork
  let B := ASize l.data
  let S := ASize l.highWork
  let D := RegEncoding.toNat l.data b
  let W := RegEncoding.toNat l.work b
  let F := RegEncoding.toNat l.fullData b
  have hk : 0 < K := by simp [K, ASize]
  have hb : 0 < B := by simp [B, ASize]
  have hs : 0 < S := by simp [S, ASize]
  have hd : D < B := RegEncoding.toNat_lt_ASize l.data b
  have hw : W < K*S := by
    change W < ASize l.lowWork * ASize l.highWork
    rw [← l.asize_work]
    exact RegEncoding.toNat_lt_ASize l.work b
  have hP : M*W < B*K := by
    calc
      M*W < M*(K*S) := Nat.mul_lt_mul_of_pos_left hw ad.positive
      _ = N*K := by rw [ad.split]; change _ = (M*S)*K; ring
      _ < B*K := Nat.mul_lt_mul_of_pos_right ad.fits hk
  rw [streamBodyBasis_helper]
  have ha := StreamArithmetic.masked_flag (K := K) (B := B) (D := D) (P := (M : ℤ)*W)
    (by exact_mod_cast hk) (by exact_mod_cast hb)
    ⟨by positivity, by exact_mod_cast hd⟩
    ⟨by positivity, by exact_mod_cast hP⟩ (b l.flag) (b l.top) (b l.helper)
  have hRead : (F : ℤ) = (D : ℤ) + (if b l.top then (B : ℤ) else 0) := by
    unfold F
    rw [l.read_fullData]
    change ((RegEncoding.toNat l.data b + ASize l.data * (b l.top).toNat : ℕ) : ℤ) = _
    cases ht : b l.top <;> simp [B, D]
  rw [← hRead] at ha
  have hI : ((F : ℤ) * (K : ℤ) < (M : ℤ) * (W : ℤ)) ↔
      F * ASize l.work < N * W := by
    rw [l.asize_work, ad.split]
    have hh : ((F : ℤ)*K < (M : ℤ)*W) ↔ F*K < M*W := by exact_mod_cast Iff.rfl
    rw [hh]
    change (F*K < M*W) ↔ F*(K*S) < (M*S)*W
    have hEq : F*(K*S) = (F*K)*S := by ring
    have hEq' : (M*S)*W = (M*W)*S := by ring
    rw [hEq, hEq']
    exact (Nat.mul_lt_mul_right hs).symm
  simpa only [hI, K, B, D, W, F] using ha

set_option maxHeartbeats 1500000 in
theorem streamedComparator_basis (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle)
    (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparator middle l M) (Model.qs.ket b) =
      Model.qs.ket (streamedComparatorBasis l N b) := by
  let C := maskedCopyBasis l
  let P := streamBodyBasis l M
  let out := streamedComparatorBasis l N b
  have hC : code (C b) := flagStable _ _ hb
  have hO : code out := flagStable _ _ hb
  unfold streamedComparator
  apply doubleCopy_basis Model.qs (maskedCopy l) (streamBody middle l M) C P b out
    (maskedCopy_basis l)
  · exact streamBody_basis middle code hmiddle l M ad.odd lowStable accumStable _ hC
  · exact streamBody_basis middle code hmiddle l M ad.odd lowStable accumStable _ hO
  · change maskedCopyBasis l (streamBodyBasis l M (maskedCopyBasis l b)) =
      streamBodyBasis l M (streamedComparatorBasis l N b)
    simp only [maskedCopyBasis, streamedComparatorBasis, streamBodyBasis_flag_update,
      Function.update_self, Function.update_of_ne l.flag_ne_top.symm,
      Function.update_of_ne l.flag_ne_helper.symm, Function.update_idem, streamBodyBasis_top]
    rw [maskFlag_body l ad b]

theorem streamedComparatorBasis_frame (l : Layout) (N : Nat) (b : Model.ModelBasis)
    {q : Nat} (hq : q ≠ l.flag) : streamedComparatorBasis l N b q = b q :=
  Function.update_of_ne hq _ _

theorem streamedComparator_adj_basis (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle)
    (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparator middle l M).adj
      (Model.qs.ket (streamedComparatorBasis l N b)) = Model.qs.ket b := by
  rw [← streamedComparator_basis middle code hmiddle l ad lowStable accumStable flagStable b hb]
  exact LowerGateClass.evalL_adj_apply (qs := Model.qs) _ _

theorem streamedComparator_upstream_ket (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle)
    (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    {data work scratch : ExtReg} (hData : l.fullData = data.active) (hWork : l.work = work.active)
    (ws : CmpLtNWWorkspace N data work scratch l.flag)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (b : Model.ModelBasis) (hb : code b)
    (hDataFresh : data.FreshFor 1 b) (hWorkFresh : work.FreshFor 1 b)
    (hScratchZero : RegEncoding.toNat scratch.active b = 0) (hScratchFresh : scratch.FreshFor 1 b) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparator middle l M) (Model.qs.ket b) =
      Model.qs.eval (cmpLtNW N data work scratch l.flag ws) (Model.qs.ket b) := by
  have hOld := eval_cmp_lt_nw_ket (qs := Model.qs) N data work scratch l.flag ws b
    hDataFresh hWorkFresh hScratchZero hScratchFresh
  rw [streamedComparator_basis middle code hmiddle l ad lowStable accumStable flagStable b hb]
  simp only [QSemantics.eval] at hOld ⊢
  rw [hOld]
  congr 1
  unfold streamedComparatorBasis
  rw [hData, hWork, Model.writeNat_eq]
  let compare := Model.mToNat data.active b * ASize work.active < N * Model.mToNat work.active b
  change Function.update b l.flag (xor (b l.flag) (decide compare)) =
    Model.mWriteNat (qubitReg l.flag)
      (if b l.flag then if compare then 0 else 1 else if compare then 1 else 0) b
  cases hf : b l.flag <;> by_cases hc : compare <;> simp [hf, hc, Model.mWriteNat_qubitReg]

#print axioms streamedComparator_basis
#print axioms streamedComparatorBasis_frame
#print axioms streamedComparator_adj_basis
#print axioms streamedComparator_upstream_ket
/-- Both the provider code and the old comparator's ready code are
explicit at the reached state. The output equality holds on their entire
complex span, including coherent superpositions and spectator registers. -/
theorem streamedComparator_upstream_on_code (middle : Middle) (code : Model.ModelBasis → Prop)
    (hmiddle : MiddleExact Model.qs code middle)
    (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    {data work scratch : ExtReg} (hData : l.fullData = data.active) (hWork : l.work = work.active)
    (ws : CmpLtNWWorkspace N data work scratch l.flag)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    {pred : Model.ModelBasis → Prop}
    (ready : ∀ b, pred b → code b ∧ data.FreshFor 1 b ∧ work.FreshFor 1 b ∧
      RegEncoding.toNat scratch.active b = 0 ∧ scratch.FreshFor 1 b)
    {ψ : Model.State} (hψ : ψ ∈ Submodule.span ℂ (Model.qs.ket '' {b | pred b})) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparator middle l M) ψ =
      Model.qs.eval (cmpLtNW N data work scratch l.flag ws) ψ := by
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨hc, hd, hw, hz, hs⟩ := ready b hb
    exact streamedComparator_upstream_ket middle code hmiddle l ad hData hWork ws
      lowStable accumStable flagStable b hc hd hw hz hs
  | zero =>
    rw [GateSemanticsCore.eval_zero]
    simpa using LowerGateClass.evalL_smul (qs := Model.qs) (streamedComparator middle l M)
      (0 : ℂ) (0 : Model.State)
  | add v w _ _ hv hw =>
    simp only [QSemantics.eval] at hv hw ⊢
    rw [LowerGateClass.evalL_add, GateSemanticsCore.eval_add, hv, hw]
  | smul a v _ hv =>
    simp only [QSemantics.eval] at hv ⊢
    rw [LowerGateClass.evalL_smul, GateSemanticsCore.eval_smul, hv]

#print axioms streamedComparator_upstream_on_code
end Hybrid

