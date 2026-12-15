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

theorem lowLookup_exit (h : R.Linked S) (hi : i < R.sched.length)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i)) :
    let c := R.sched.getD i 0
    let φ := (lowLookup R i c).toX.eval ((R.window i).pre.toX.eval (incoming R b i))
    Len (afterLookup R i) φ ∧ Z (idle R) φ := by
  let c := R.sched.getD i 0
  let anc := R.hp.take (c - R.k - 1)
  have w := h.window i hi
  have hc := Forward.Pulse.width h.shape hi
  have aw : (R.A c).width = c := by
    rw [A, width_take, h.shape.pool, min_eq_left (by unfold c; omega)]
  have hh : (R.Ahi c).width = c - 7 := by rw [Ahi, width_drop, aw, h.shape.k]
  have hn : anc.width = c - 8 := by
    have hp := h.shape.hp
    unfold anc
    rw [width_take, h.shape.k]
    unfold c; omega
  have ha : (R.Ahi c).width = anc.width + 1 := by rw [hh, hn]; unfold c; omega
  have ha1 : 1 ≤ anc.width := by rw [hn]; unfold c; omega
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by rw [w.bank, w.lo, w.word, (S i).bank_width]
  obtain ⟨len, zero⟩ := prelude h.shape i hl hz
  dsimp only
  rw [lowLookup_eq]
  constructor
  · have size := IFLookup.lookup_meas (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) hb
    unfold afterLookup RunLayout.lookupP
    rw [← size]
    exact len_prog len _
  · apply pure_keep (IFLookup.lookup_pure (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i)) len zero
    intro x hx
    have bank := (partitions h.shape).2.2.2.2.2.2
    have dis : (R.Ahi c).qubits.Disjoint (R.Alo c).qubits := by
      rw [w.hi, w.lo]
      exact (S i).Alo_Ahi.symm
    have table : ∀ v, R.T i v < 2 ^ R.W := by
      rw [w.table, w.word]
      exact fun v => (S i).w.Tj_ASize v
    obtain ⟨ev, ok⟩ := IFLookup.lookup_ket qs (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) dis
      (fun _ a => bank (List.mem_of_mem_take (List.mem_of_mem_drop a)))
      (fun _ a t => offHP h.shape (R.A_iface c (List.mem_of_mem_drop a)) (List.mem_of_mem_take t))
      (fun _ a => bank (List.mem_of_mem_take (List.mem_of_mem_take a)))
      (fun _ a t => offHP h.shape (R.A_iface c (List.mem_of_mem_take a)) (List.mem_of_mem_take t))
      (fun _ a t => offHP h.shape (R.bank_iface a) (List.mem_of_mem_take t)) hb ha ha1 table x
      ((sf_toNat_eq_zero_iff _ _).mpr fun _ t => hx _ (List.mem_append_right _ t))
      ((sf_toNat_eq_zero_iff _ _).mpr fun _ t => hx _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_of_mem_take t))))
    refine ⟨ok, fun t ht => ?_⟩
    rw [ev]
    exact CleanClosure.ket _ ((RegEncoding.bit_writeNat_out _ _ _ _ ((bank_off h.shape).symm ht)).trans
      (hx t (List.mem_append_left _ ht)))

end Shor.VE2.Native.M1
