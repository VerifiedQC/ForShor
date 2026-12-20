import ForShor.Extensions.VE2.IFLookupCosts
import ForShor.Extensions.VE2.M1Execution
import ForShor.Extensions.VE2.PulseBody
import ForShor.Extensions.VE2.NativeRaw

/-! Specialize the IF lookup supplier at the synthesized window entrance.
Keep only the idle lease here; reference-junk transport is a separate cut. -/
namespace Shor.VE2.Native.M1
open RunLayout Forward.Pulse

theorem lowLookup_eq (R : RunLayout) (i c : ℕ) :
    lowLookup R i c = IFLookup.lookup (R.Ahi c) (R.Alo c) R.bank
      (R.hp.take (c - R.k - 1)) R.W (R.T i) := rfl

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {b : qs.Basis}

theorem lowLookup_exit_on (h : R.PulseLink S) (hi : i < R.sched.length)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i)) :
    let c := R.sched.getD i 0
    let φ := (lowLookup R i c).toX.eval ((R.window i).pre.toX.eval (incoming R b i))
    Len (afterLookup R i) φ ∧ Z (idle R) φ := by
  let c := R.sched.getD i 0
  let anc := R.hp.take (c - R.k - 1)
  have w := h.link.window i hi
  obtain ⟨ha, ha1⟩ := h.lookup_widths hi
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by rw [w.bank, w.lo, w.word, (S i).bank_width]
  obtain ⟨len, zero⟩ := prelude_on h.fixed i hl hz
  dsimp only
  rw [lowLookup_eq]
  constructor
  · have size := IFLookup.lookup_meas (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) hb
    unfold afterLookup RunLayout.lookupP
    rw [← size]
    exact len_prog len _
  · apply pure_keep (IFLookup.lookup_pure (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i)) len zero
    intro x hx
    have bank := (partitions h.geometry).2.2.2.2.2.2
    have dis : (R.Ahi c).qubits.Disjoint (R.Alo c).qubits := by
      rw [w.hi, w.lo]
      exact (S i).Alo_Ahi.symm
    have table : ∀ v, R.T i v < 2 ^ R.W := by
      rw [w.table, w.word]
      exact fun v => (S i).w.Tj_ASize v
    obtain ⟨ev, ok⟩ := IFLookup.lookup_ket qs (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) dis
      (fun _ a => bank (List.mem_of_mem_take (List.mem_of_mem_drop a)))
      (fun _ a t => offHP h.geometry (R.A_iface c (List.mem_of_mem_drop a)) (List.mem_of_mem_take t))
      (fun _ a => bank (List.mem_of_mem_take (List.mem_of_mem_take a)))
      (fun _ a t => offHP h.geometry (R.A_iface c (List.mem_of_mem_take a)) (List.mem_of_mem_take t))
      (fun _ a t => offHP h.geometry (R.bank_iface a) (List.mem_of_mem_take t)) hb ha ha1 table x
      ((sf_toNat_eq_zero_iff _ _).mpr fun _ t => hx _ (List.mem_append_right _ t))
      ((sf_toNat_eq_zero_iff _ _).mpr fun _ t => hx _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_of_mem_take t))))
    refine ⟨ok, fun t ht => ?_⟩
    rw [ev]
    exact CleanClosure.ket _ ((RegEncoding.bit_writeNat_out _ _ _ _ ((bank_off h.geometry).symm ht)).trans
      (hx t (List.mem_append_left _ ht)))

theorem lowLookup_exit (h : R.Linked S) (hi : i < R.sched.length)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i)) :
    let c := R.sched.getD i 0
    let φ := (lowLookup R i c).toX.eval ((R.window i).pre.toX.eval (incoming R b i))
    Len (afterLookup R i) φ ∧ Z (idle R) φ :=
  lowLookup_exit_on h.pulseLink hi hl hz

end Shor.VE2.Native.M1
