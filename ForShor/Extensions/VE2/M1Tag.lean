import ForShor.Extensions.VE2.PhysicalErase
import ForShor.Extensions.VE2.LoweredLowFrame
import ForShor.Extensions.VE2.LoweredSites
import ForShor.Extensions.VE2.LoweredCountsQ
import ForShor.Extensions.VE2.Proofs.QroamConj

set_option warningAsError true

/-! The comparison map on one address sector is a string of Xs on the junk
suffix. It commutes through the measured middle, including either guard value. -/
namespace Shor.VE2.Native.M1
open W1 PhysicalErase LowerGateClass

variable {η : ℝ} {s : Setup η} {B : ℕ → ℕ}

structure Mask (s : Setup η) (B : ℕ → ℕ) : Prop where
  fits : ∀ v, B v < 2 ^ s.bank.width
  front : ∀ v, B v % 2 ^ s.Wd = s.B v % 2 ^ s.Wd

def protectedBits (s : Setup η) := s.fq :: (s.bank.qubits ++ s.w.A.qubits ++ s.w.anc.qubits)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

def Tagged (s : Setup η) (B : ℕ → ℕ) (u v : qs.State) : Prop :=
  CleanClosure (s.sf_P qs) v ∧ u = qs.eval (retag s B) v

def Tags (s : Setup η) (B : ℕ → ℕ) (u v : MState qs) : Prop := ∀ x, Tagged s B (u x) (v x)

private theorem targets (m : Mask s B) (v : ℕ) :
    Lookup.xorTargets s.bank (s.B v ^^^ B v) ⊆ s.junkQ := by
  intro q hq
  obtain ⟨i, hi, ht, rfl⟩ := (Lookup.mem_xorTargets _ _).mp hq
  have hge : s.Wd ≤ i := by
    by_contra! h
    have he := congrArg (fun n : ℕ => n.testBit i) (m.front v)
    simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and] at he
    simp [Nat.testBit_xor, he] at ht
  have hidx : i - s.Wd < (s.bank.qubits.drop s.Wd).length := by
    rw [List.length_drop]; change i < s.bank.qubits.length at hi; omega
  have e := List.getElem_mem hidx
  change i < s.bank.qubits.length at hi
  simpa only [List.getElem_drop, Nat.add_sub_of_le hge, Lookup.qAt, List.getD_eq_getElem _ _ hi,
    Setup.junkQ] using e

private theorem sector (m : Mask s B) (v : ℕ) {φ : qs.State}
    (h : CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat s.w.A b = v) φ) :
    qs.eval (retag s B) φ = qs.eval (Gate.xs (Lookup.xorTargets s.bank (s.B v ^^^ B v))) φ := by
  induction h with
  | zero => rw [QSemantics.eval_zero, QSemantics.eval_zero]
  | add _ _ a b => rw [QSemantics.eval_add, QSemantics.eval_add, a, b]
  | smul c _ a => rw [QSemantics.eval_smul, QSemantics.eval_smul, a]
  | ket b hb =>
    have hbank := hb.1.1.trans (congrArg s.B hb.2)
    have hfit : s.B v < ASize s.bank := hbank ▸ RegEncoding.toNat_lt_ASize s.bank b
    rw [retagKet s B m.fits b hb.1, hb.2, ← Step.xorConst_eq_xs,
      Lookup.eval_xorConst_ket _ (Lookup.xor_lt_ASize _ hfit (m.fits v)), Lookup.xorWrite,
      hbank, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

variable {u v : qs.State} {g : LowGate}

theorem Tagged.low (h : Tagged s B u v) (m : Mask s B) (off : Compose.SiteOff qs g s.junkQ)
    (keep : ∀ a (φ : qs.State), CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat s.w.A b = a) φ →
      CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat s.w.A b = a) (evalL g φ)) :
    Tagged s B (evalL g u) (evalL g v) := by
  obtain ⟨hc, rfl⟩ := h
  unfold Tagged
  induction hc with
  | zero => simp only [QSemantics.eval_zero, MGate.lowGate_evalL_zero_state]; exact ⟨.zero, trivial⟩
  | add _ _ a b =>
    rw [QSemantics.eval_add, evalL_add, evalL_add, QSemantics.eval_add, a.2, b.2]
    exact ⟨.add a.1 b.1, rfl⟩
  | smul c _ a =>
    rw [QSemantics.eval_smul, evalL_smul, evalL_smul, QSemantics.eval_smul, a.2]
    exact ⟨.smul c a.1, rfl⟩
  | ket b hb =>
    let a := RegEncoding.toNat s.w.A b
    have h0 : CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat s.w.A b = a) (qs.ket b) := .ket b ⟨hb, rfl⟩
    have h1 := keep a _ h0
    refine ⟨cc_mono (fun _ hx => hx.1) h1, ?_⟩
    rw [sector m a h0, sector m a h1]
    have comm (l : List ℕ) (hl : l ⊆ s.junkQ) (φ : qs.State) :
        evalL g (qs.eval (Gate.xs l) φ) = qs.eval (Gate.xs l) (evalL g φ) := by
      induction l generalizing φ with
      | nil => simp only [Gate.xs, QSemantics.eval_id]
      | cons q l ih =>
        simp only [Gate.xs, QSemantics.eval_seq]
        rw [ih (fun _ hx => hl (List.mem_cons_of_mem _ hx)), (off _ (hl List.mem_cons_self) φ).2.1]
    exact comm _ (targets m a) _

theorem Tagged.site {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} (h : Tagged (S i) B u v)
    (m : Mask (S i) B) (d : R.PhaseInputs S qs i) (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) :
    Tagged (S i) B (evalL g u) (evalL g v) := by
  refine h.low m (fun q hq => d.off g hg q ?_) (fun _ _ => d.preserves hg)
  unfold Setup.junkQ at hq
  simp [RunLayout.offFrame, hq]

theorem Tagged.off (h : Tagged s B u v) (m : Mask s B) (hg : Compose.SiteOff qs g (protectedBits s)) :
    Tagged s B (evalL g u) (evalL g v) := by
  refine h.low m (fun q hq => hg q (by have hb := List.mem_of_mem_drop hq; simp [protectedBits, hb])) ?_
  intro a φ hφ
  refine GradFrame.low_keep hg ?_ hφ
  intro b c eq hb
  have same (r : Reg) (hr : r.qubits ⊆ protectedBits s) : RegEncoding.toNat r c = RegEncoding.toNat r b :=
    Frame.toNat_congr r fun q hq => eq q (hr hq)
  unfold Setup.sf_P at hb ⊢
  rw [same s.bank (by intro q hq; simp [protectedBits, hq]), same s.w.A (by intro q hq; simp [protectedBits, hq]),
    same s.w.anc (by intro q hq; simp [protectedBits, hq]), eq s.fq List.mem_cons_self]
  exact hb

theorem Tagged.project (h : Tagged s B u v) (m : Mask s B) {t : ℕ} (ht : t ∉ s.bank.qubits) (j : ℕ) :
    Tagged s B (MeasureClass.measProj (qubitReg t) j u) (MeasureClass.measProj (qubitReg t) j v) := by
  obtain ⟨hc, rfl⟩ := h
  unfold Tagged
  induction hc with
  | zero => rw [QSemantics.eval_zero, map_zero, QSemantics.eval_zero]; exact ⟨.zero, rfl⟩
  | add _ _ a b =>
    rw [QSemantics.eval_add, map_add, map_add, QSemantics.eval_add, a.2, b.2]
    exact ⟨.add a.1 b.1, rfl⟩
  | smul c _ a =>
    rw [QSemantics.eval_smul, map_smul, map_smul, QSemantics.eval_smul, a.2]
    exact ⟨.smul c a.1, rfl⟩
  | ket b hb =>
    rw [Readout.measProj_qubitReg_ket, retagKet s B m.fits b hb, Readout.measProj_qubitReg_ket,
      RegEncoding.bit_writeNat_out _ _ _ _ ht]
    by_cases hj : (if RegEncoding.bit t b then 1 else 0 : ℕ) = j
    · simp only [ite_eq_left hj]
      exact ⟨.ket _ hb, (retagKet s B m.fits b hb).symm⟩
    · simp only [ite_eq_right hj, QSemantics.eval_zero]; exact ⟨.zero, trivial⟩

end Shor.VE2.Native.M1
