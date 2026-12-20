import ForShor.Extensions.VE2.IFLookupCosts
import ForShor.Extensions.VE2.PhysicalErase
import ForShor.Extensions.VE2.LoweredWinStatic
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.ParticipantPulseLink

set_option warningAsError true

/-! The lookup cut on arbitrary branching input. No condition on catalyst, data or work. -/

open Shor Shor.W1

namespace Shor.VE2.Native.IFLookup

variable {η : ℝ} {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

def low (R : RunLayout) (i c : ℕ) : NProg :=
  lookup (R.Ahi c) (R.Alo c) R.bank (R.hp.take (c - R.k - 1)) R.W (R.T i)

def mask (R : RunLayout) (i : ℕ) := B R.k R.W (R.T i)

variable (qs) in
def Entry (s : Setup η) (hp : Reg) (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.bank b = 0 ∧ RegEncoding.toNat hp b = 0 ∧ s.sf_Q qs b

variable (qs) in
def Exit (s : Setup η) (hp : Reg) (b : qs.Basis) : Prop :=
  s.sf_P qs b ∧ RegEncoding.toNat hp b = 0

private theorem splitB (s : Setup η) (b : qs.Basis) :
    B s.Alo.width s.Wd s.w.Tj (RegEncoding.toNat s.w.A b) =
      junk s.Alo.width s.Wd s.w.Tj (RegEncoding.toNat s.Ahi b) (RegEncoding.toNat s.Alo b) := by
  have hlo := RegEncoding.toNat_lt_ASize s.Alo b
  simp only [ASize, regSize] at hlo
  rw [B, s.sf_N1_split qs b, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hlo, Nat.mod_eq_of_lt hlo, zero_add]

variable {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

theorem linked_ket_on (h : R.PulseLink S) (hi : i < R.sched.length) (b : qs.Basis)
    (he : Entry qs (S i) R.hp b) :
    let s := S i
    let c := R.sched.getD i 0
    let v := RegEncoding.toNat s.w.A b
    let u := RegEncoding.writeNat s.bank (mask R i v) b
    let r := RegEncoding.writeNat s.bank (s.B v) b
    sf_Ev (low R i c) b u ∧ sf_Ev (R.lookupP i c) b r ∧ Exit qs s R.hp r ∧
      qs.ket u = qs.eval (PhysicalErase.retag s (mask R i)) (qs.ket r) ∧
      RegEncoding.toNat R.hp u = 0 ∧ RegEncoding.toNat s.bank u % 2 ^ s.Wd = s.w.Tj v := by
  let s := S i
  let c := R.sched.getD i 0
  let a := R.hp.take (c - R.k - 1)
  let v := RegEncoding.toNat s.w.A b
  have w := h.link.window i hi
  obtain ⟨high, ha1⟩ := h.lookup_widths hi
  have ha : s.Ahi.width = a.width + 1 := by
    rw [show s.Ahi = R.Ahi c from w.hi.symm]
    exact high
  have sep : (s.w.A.qubits ++ s.bank.qubits).Disjoint R.hp.qubits := by
    intro q hq hp
    apply RunLayout.LinkedOn.separation h.fixed h.link hi (List.mem_append_right _ hp)
    simp only [RunLayout.compactWires, List.mem_append]
    exact Or.inl ((List.mem_append.mp hq).elim Or.inr (fun hb => Or.inl (Or.inr hb)))
  obtain ⟨da, db⟩ := List.disjoint_append_left.mp sep
  have dh : s.Ahi.qubits ⊆ s.w.A.qubits := by rw [s.A_split]; exact List.subset_append_right _ _
  have dl : s.Alo.qubits ⊆ s.w.A.qubits := by rw [s.A_split]; exact List.subset_append_left _ _
  have sub : a.qubits ⊆ R.hp.qubits := fun _ hq => List.mem_of_mem_take hq
  have h0 : RegEncoding.toNat a b = 0 := (sf_toNat_eq_zero_iff a b).mpr fun q hq =>
    (sf_toNat_eq_zero_iff _ b).mp he.2.1 q (sub hq)
  have d2 : s.Ahi.qubits.Disjoint s.bank.qubits := fun _ hq => s.bank_A.symm (dh hq)
  have d3 : s.Ahi.qubits.Disjoint a.qubits := fun _ hq h' => da (dh hq) (sub h')
  have d4 : s.Alo.qubits.Disjoint s.bank.qubits := fun _ hq => s.bank_A.symm (dl hq)
  have d5 : s.Alo.qubits.Disjoint a.qubits := fun _ hq h' => da (dl hq) (sub h')
  have d6 : s.bank.qubits.Disjoint a.qubits := fun _ hq h' => db hq (sub h')
  have hT : ∀ j, s.w.Tj j < 2 ^ s.Wd := fun j => s.w.Tj_ASize j
  have lowEv := lookup_ket qs s.Ahi s.Alo s.bank a s.Wd s.w.Tj s.Alo_Ahi.symm d2 d3 d4 d5 d6
    s.bank_width ha ha1 hT b he.1 h0
  have oldEv := sf_C3 qs s.Ahi s.Alo s.bank a s.Wd s.w.Tj s.Alo_Ahi.symm d2 d3 d4 d5 d6
    s.bank_width ha ha1 hT b he.1 h0
  rw [← splitB s b] at lowEv
  rw [← s.sf_N1_junk qs b] at oldEv
  have hm : mask R i = B s.Alo.width s.Wd s.w.Tj := by rw [mask, w.split, w.word, w.table]
  have fit (x : ℕ) : mask R i x < 2 ^ s.bank.width := by
    rw [hm, s.bank_width]; exact B_lt _ _ _ hT x
  have hf : s.B v < 2 ^ s.bank.width := (h.staticAt hi).eB v
  have hp : s.sf_P qs (RegEncoding.writeNat s.bank (s.B v) b) := by
    unfold Setup.sf_P
    rw [Lookup.toNat_writeNat_disjoint s.bank_A.symm, RegEncoding.toNat_writeNat_of_lt _ _ _ hf,
      Lookup.toNat_writeNat_disjoint s.bank_anc.symm, RegEncoding.bit_writeNat_out _ _ _ _ s.fq_bank]
    exact ⟨rfl, he.2.2⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hp, ?_⟩, ?_, ?_, ?_⟩
  · rw [low, w.hi, w.lo, w.bank, w.word, w.table, hm]; exact lowEv
  · rw [RunLayout.lookupP, w.hi, w.lo, w.bank, w.word, w.table]; exact oldEv
  · rw [Lookup.toNat_writeNat_disjoint db.symm]; exact he.2.1
  · rw [PhysicalErase.retagKet s _ fit _ hp, Lookup.toNat_writeNat_disjoint s.bank_A.symm, writeNat_same qs]
  · rw [Lookup.toNat_writeNat_disjoint db.symm]; exact he.2.1
  · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (fit _), hm]; exact B_word0 _ _ _ hT _

theorem linked_ket (h : R.Linked S) (hi : i < R.sched.length) (b : qs.Basis)
    (he : Entry qs (S i) R.hp b) :
    let s := S i
    let c := R.sched.getD i 0
    let v := RegEncoding.toNat s.w.A b
    let u := RegEncoding.writeNat s.bank (mask R i v) b
    let r := RegEncoding.writeNat s.bank (s.B v) b
    sf_Ev (low R i c) b u ∧ sf_Ev (R.lookupP i c) b r ∧ Exit qs s R.hp r ∧
      qs.ket u = qs.eval (PhysicalErase.retag s (mask R i)) (qs.ket r) ∧
      RegEncoding.toNat R.hp u = 0 ∧ RegEncoding.toNat s.bank u % 2 ^ s.Wd = s.w.Tj v :=
  linked_ket_on h.pulseLink hi b he

/-- Measured lookup on every history, before any uses of the selected word. -/
theorem live_on (h : R.PulseLink S) (hi : i < R.sched.length) (K : ℕ) (ψ : MState qs)
    (hs : ∀ x : Record, x.length ≠ K → ψ x = 0) (hc : ∀ x, CleanClosure (Entry qs (S i) R.hp) (ψ x)) :
    let c := R.sched.getD i 0
    let p := low R i c
    let q := R.lookupP i c
    (∀ x : Record, x.length ≠ K + q.numMeas → p.toX.eval ψ x = 0) ∧
    (∀ x : Record, x.length ≠ K + q.numMeas → q.toX.eval ψ x = 0) ∧
    (∀ x, p.toX.eval ψ x = qs.eval (PhysicalErase.retag (S i) (mask R i)) (q.toX.eval ψ x)) ∧
    (∀ x, CleanClosure (Exit qs (S i) R.hp) (q.toX.eval ψ x)) := by
  let c := R.sched.getD i 0
  let p := low R i c
  let q := R.lookupP i c
  let U := PhysicalErase.retag (S i) (mask R i)
  have hz : Entry qs (S i) R.hp RegEncoding.zero :=
    ⟨toNat_zero' _, toNat_zero' _, toNat_zero' _, RegEncoding.bit_zero _⟩
  have okp (x) : AndOK p (ψ x) := andOK_cc p (fun b hb => (linked_ket_on h hi b hb).1.2) hz (hc x)
  have okq (x) : AndOK q (ψ x) := andOK_cc q (fun b hb => (linked_ket_on h hi b hb).2.1.2) hz (hc x)
  have ev {φ : qs.State} (hφ : CleanClosure (Entry qs (S i) R.hp) φ) :
      LowerGateClass.evalL p.coh φ = qs.eval U (LowerGateClass.evalL q.coh φ) ∧
      CleanClosure (Exit qs (S i) R.hp) (LowerGateClass.evalL q.coh φ) := by
    induction hφ with
    | zero =>
      rw [MGate.lowGate_evalL_zero_state, MGate.lowGate_evalL_zero_state, QSemantics.eval_zero]
      exact ⟨rfl, .zero⟩
    | ket b hb =>
      obtain ⟨hp, hq, hd, ht, _⟩ := linked_ket_on h hi b hb
      rw [hp.1, hq.1]
      exact ⟨ht, .ket _ hd⟩
    | add _ _ hu hv =>
      rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add, QSemantics.eval_add, hu.1, hv.1]
      exact ⟨rfl, .add hu.2 hv.2⟩
    | smul a _ hu =>
      rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, QSemantics.eval_smul, hu.1]
      exact ⟨rfl, .smul a hu.2⟩
  have w := h.link.window i hi
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by
    unfold c; rw [w.bank, w.lo, w.word, (S i).bank_width]
  have he : p.numMeas = q.numMeas := lookup_meas _ _ _ _ _ _ hb
  obtain ⟨ep, sp⟩ := pureAnd (qs := qs) p (lookup_pure _ _ _ _ _ _) K ψ hs okp
  obtain ⟨eq, sq⟩ := pureAnd (qs := qs) q (pure_lookupN _ _ _ _ _ _) K ψ hs okq
  rw [he] at ep sp
  have all (x : Record) : p.toX.eval ψ x = qs.eval U (q.toX.eval ψ x) ∧
      CleanClosure (Exit qs (S i) R.hp) (q.toX.eval ψ x) := by
    by_cases hx : x.length = K + q.numMeas
    · have hr : (x.take K).length = K := by simp; omega
      have hy : (x.drop K).length = q.numMeas := by simp; omega
      have e1 := ep _ _ hr hy
      have e2 := eq _ _ hr hy
      rw [List.take_append_drop] at e1 e2
      have pair := ev (hc (x.take K))
      rw [e1, e2, QSemantics.eval_smul, pair.1]
      exact ⟨rfl, .smul _ pair.2⟩
    · rw [sp x hx, sq x hx, QSemantics.eval_zero]
      exact ⟨rfl, .zero⟩
  exact ⟨sp, sq, fun x => (all x).1, fun x => (all x).2⟩

theorem live (h : R.Linked S) (hi : i < R.sched.length) (K : ℕ) (ψ : MState qs)
    (hs : ∀ x : Record, x.length ≠ K → ψ x = 0) (hc : ∀ x, CleanClosure (Entry qs (S i) R.hp) (ψ x)) :
    let c := R.sched.getD i 0
    let p := low R i c
    let q := R.lookupP i c
    (∀ x : Record, x.length ≠ K + q.numMeas → p.toX.eval ψ x = 0) ∧
    (∀ x : Record, x.length ≠ K + q.numMeas → q.toX.eval ψ x = 0) ∧
    (∀ x, p.toX.eval ψ x = qs.eval (PhysicalErase.retag (S i) (mask R i)) (q.toX.eval ψ x)) ∧
    (∀ x, CleanClosure (Exit qs (S i) R.hp) (q.toX.eval ψ x)) :=
  live_on h.pulseLink hi K ψ hs hc

end Shor.VE2.Native.IFLookup

#print axioms Shor.VE2.Native.IFLookup.linked_ket
#print axioms Shor.VE2.Native.IFLookup.live
