import ForShor.Extensions.VE2.IFLookup
import ForShor.Extensions.VE2.LoweredCountsQ

set_option warningAsError true

open Shor Shor.W1 Shor.VE2.QROAM

namespace Shor.VE2.Native.IFLookup

/-- Any additive tally constant per bit swap, on both actual operation lists. -/
theorem counts (lo bank : Reg) (W t : ℕ) (hb : bank.width = 2 ^ lo.width * W)
    (F : NOp → ℕ) (n : ℕ) (h : ∀ c a b, cnt F (cswapN c a b t) = n) :
    cnt F (swaps lo bank W t) = (2 ^ lo.width - 1) * (W * n) ∧
    cnt F (swapNetN lo bank W t) = (2 ^ lo.width - 1) * (W * n) := by
  have wordCount (c j r : ℕ) (hj : j < 2 ^ lo.width) :
      cnt F (cswapRegN c (word bank W j) (word bank W r) t) = W * n := by
    rw [cswapRegN, cnt_flatMap_const _ _ _ n, List.length_range, sf_word_width bank W _ hb hj]
    exact fun _ _ => h _ _ _
  constructor
  · rw [swaps, cnt_flatMap_const _ _ _ (W * n), schedule_length]
    intro p hp
    obtain ⟨_, hl, hr⟩ := bounds hp
    exact wordCount _ _ _ (hl.trans hr)
  · have hc (i : ℕ) (hi : i ∈ List.range lo.width) :
        cnt F (swapLevelN lo bank W i t) = 2 ^ i * (W * n) := by
      rw [swapLevelN, cnt_flatMap_const _ _ _ (W * n), List.length_range]
      intro j hj
      exact wordCount _ _ _ (lt_of_lt_of_le (List.mem_range.mp hj)
        (Nat.pow_le_pow_right (by decide) (List.mem_range.mp hi).le))
    rw [swapNetN, cnt_flatMap, List.map_reverse, List.sum_reverse, List.map_congr_left hc,
      List.sum_map_mul_right, ← sum_pow_two lo.width, Nat.add_sub_cancel]

theorem swap_costs (lo bank : Reg) (W t : ℕ) (hb : bank.width = 2 ^ lo.width * W) :
    let p := swaps lo bank W t
    p.tcost = 4 * W * (2 ^ lo.width - 1) ∧ p.tcost = (swapNetN lo bank W t).tcost ∧
    cnt NOp.nAnd p = W * (2 ^ lo.width - 1) ∧ cnt NOp.nAdj p = W * (2 ^ lo.width - 1) ∧
    p.numMeas = W * (2 ^ lo.width - 1) := by
  have ht := counts lo bank W t hb NOp.tcost 4 (by intros; rfl)
  have ha := counts lo bank W t hb NOp.nAnd 1 (by intros; rfl)
  have hd := counts lo bank W t hb NOp.nAdj 1 (by intros; rfl)
  have hm := counts lo bank W t hb NOp.numMeas 1 (by intros; rfl)
  exact ⟨ht.1.trans (by ring), ht.1.trans ht.2.symm, ha.1.trans (by ring),
    hd.1.trans (by ring), hm.1.trans (by ring)⟩

theorem lookup_meas (hi lo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) (hb : bank.width = 2 ^ lo.width * W) :
    (lookup hi lo bank anc W T).numMeas = (lookupN hi lo bank anc W T).numMeas := by
  rw [lookup, lookupN, NProg.numMeas_append, NProg.numMeas_append]
  have h := counts lo bank W (Lookup.qAt anc 0) hb NOp.numMeas 1 (by intros; rfl)
  exact congrArg (_ + ·) (h.1.trans h.2.symm)

theorem lookup_T (hi lo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) (hb : bank.width = 2 ^ lo.width * W) :
    (lookup hi lo bank anc W T).tcost = (lookupN hi lo bank anc W T).tcost := by
  rw [lookup, lookupN, NProg.tcost_append, NProg.tcost_append, (swap_costs lo bank W _ hb).2.1]

/-- No new scratch wire: every swap reuses `anc[0]` already touched by SELECT. -/
theorem lookup_helpers (hi lo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ)
    (hb : bank.width = 2 ^ lo.width * W) (hw : hi.width = anc.width + 1) (ha : 1 ≤ anc.width)
    (I : Finset ℕ) (hI : (hi.qubits ++ lo.qubits ++ bank.qubits).toFinset ⊆ I)
    (hd : _root_.Disjoint anc.qubits.toFinset I) :
    (lookup hi lo bank anc W T).helpers I = (lookupN hi lo bank anc W T).helpers I := by
  have old := support_lookupN hi lo bank anc W T (by omega) hw ha hb
  refine Eq.trans (helpers_eq ?_ ?_ hI hd) (helpers_eq old.1 old.2 hI hd).symm
  · have hs := old.1
    rw [lookupN, NProg.support_append] at hs
    rw [lookup, NProg.support_append]
    refine Finset.union_subset (Finset.Subset.trans Finset.subset_union_left hs) ?_
    apply support_subset_of_within
    refine within_flatMap fun p hp => within_flatMap fun x hx => ?_
    obtain ⟨hb', hl, hr⟩ := bounds hp
    have hL := List.mem_range.mp hx
    have hR : x < (word bank W p.right).width := by
      rw [sf_word_width bank W _ hb hr]
      rwa [sf_word_width bank W _ hb (hl.trans hr)] at hL
    have a := sf_word_mem bank W p.left (Lookup.qAt_mem _ hL)
    have b := sf_word_mem bank W p.right (Lookup.qAt_mem _ hR)
    have c := Lookup.qAt_mem lo hb'
    have t := Lookup.qAt_mem anc (show 0 < anc.width from ha)
    intro o ho q hq
    simp only [cswapN, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons,
      List.not_mem_nil, or_false] at hq <;> rcases hq with rfl | rfl | rfl <;> simp [*]
  · intro x hx
    rw [lookup, NProg.support_append]
    exact Finset.mem_union_left _ (covers_unaryIter _ _ _ (by simp [Reg.width] at hw ⊢; omega)
      x (List.mem_toFinset.mp hx))

end Shor.VE2.Native.IFLookup

#print axioms Shor.VE2.Native.IFLookup.swap_costs
#print axioms Shor.VE2.Native.IFLookup.lookup_meas
#print axioms Shor.VE2.Native.IFLookup.lookup_T
#print axioms Shor.VE2.Native.IFLookup.lookup_helpers
