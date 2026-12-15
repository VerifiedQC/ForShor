import ForShor.Extensions.VE2.ForwardBranch
import ForShor.Extensions.VE2.ForwardQFT
import ForShor.Extensions.VE2.ForwardErase
import ForShor.Extensions.VE2.LoweredPeak

open Shor Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout}

theorem Rule.ok {A B : List ℕ} {p : NProg} (h : Rule A B p) {Ψ : MState qs}
    (hc : Clean A.toFinset Ψ) : OK p Ψ := (sound p (h _ (fun _ hx => List.mem_toFinset.mpr hx)).1 hc).1

private theorem groups (h : R.Shape) :
    R.dc.Nodup ∧ R.flag ∉ R.dc ∧ R.dc.Disjoint R.cat.qubits ∧ R.work.qubits.Disjoint R.cat.qubits ∧
    R.pool.qubits.Disjoint R.bank.qubits ∧ (R.dc ++ R.work.qubits).Nodup ∧ R.flag ∉ R.work.qubits := by
  have H := nodup_main h
  change (R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++ R.pool.qubits).Nodup at H
  have pool := List.disjoint_of_nodup_append H
  have H1 := (List.nodup_append.mp H).1
  have cat := List.disjoint_of_nodup_append H1
  have H2 := (List.nodup_append.mp H1).1
  have H3 := (List.nodup_append.mp H2).1
  have fl := List.disjoint_of_nodup_append H3
  have dw := (List.nodup_append.mp H3).1
  exact ⟨(List.nodup_append.mp dw).1, fun hx => fl (by simp [hx]) List.mem_cons_self,
    fun _ hx => cat (by simp [hx]), fun _ hx => cat (by simp [hx]),
    fun _ hx hy => pool (by simp [hy]) hx, dw, fun hx => fl (by simp [hx]) List.mem_cons_self⟩

private theorem hpOff (h : R.Shape) {x : ℕ} (hx : x ∈ R.iface) : x ∉ R.hp.qubits :=
  hp_disj h (List.mem_toFinset.mp (R.iface_sub hx))

theorem lookupP (h : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26) {Ψ : MState qs}
    (hz : Clean (R.hp.qubits.take (c - R.k - 1)).toFinset Ψ) : OK (R.lookupP i c) Ψ := by
  have hw : (R.A c).width = c := by rw [A, width_take, h.pool, min_eq_left (by omega)]
  refine Rule.ok (B := [W1.Lookup.qAt (R.hp.take (c-R.k-1)) 0]) ?_ hz
  unfold RunLayout.lookupP
  refine lookup _ _ _ (R.hp.take (c-R.k-1)) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ ha hm => hpOff h (R.A_iface c (List.mem_of_mem_drop ha)) (List.mem_of_mem_take hm)
  · exact fun _ ha hm => hpOff h (R.A_iface c (List.mem_of_mem_take ha)) (List.mem_of_mem_take hm)
  · exact fun _ ha hm => hpOff h (R.bank_iface ha) (List.mem_of_mem_take hm)
  · exact fun _ ha => (groups h).2.2.2.2.1 (List.mem_of_mem_take (List.mem_of_mem_take ha))
  · rw [Ahi, width_drop, hw, h.k]; omega
  · have := h.hp; rw [width_take,h.k]; omega
  · rw [Alo,width_take,hw,h.k,min_eq_left (by omega),W,h.bank,h.n]

theorem eraseP (h : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26) {Ψ : MState qs}
    (hz : Clean (R.hp.qubits.take (16382 + (c-14))).toFinset Ψ) : OK (R.eraseP i c) Ψ := by
  let k := 2 ^ (c/2+1)-2
  let oh := R.hp.take k
  let anc := (R.hp.drop k).take (c-c/2-1)
  have hw : (R.A c).width = c := by rw [A,width_take,h.pool,min_eq_left (by omega)]
  have hu : c/2 = 13 := by omega
  have hk : k = 16382 := by unfold k; rw [hu]; norm_num
  have ho : oh.qubits ++ anc.qubits = R.hp.qubits.take (16382 + (c-14)) := by
    change R.hp.qubits.take k ++ (R.hp.qubits.drop k).take (c-c/2-1) = _
    rw [← List.take_add,hk,show c-c/2-1 = c-14 by omega]
  have he := erase (R.A c) R.bank oh anc (R.B i) (R.oErase i) (by omega)
    (by have := h.hp; rw [hw,show oh.width = min k R.hp.width from width_take _ _,min_eq_left (by omega)])
    (fun _ a x => hpOff h (R.A_iface c a) (List.mem_of_mem_take x))
    (fun _ a x => hpOff h (R.A_iface c a) (List.mem_of_mem_drop (List.mem_of_mem_take x)))
    (fun _ b x => hpOff h (R.bank_iface b) (List.mem_of_mem_take x))
    (fun _ b x => hpOff h (R.bank_iface b) (List.mem_of_mem_drop (List.mem_of_mem_take x)))
    (List.disjoint_of_nodup_append (by rw [ho]; exact R.hp.nodup.take))
  rw [ho] at he
  exact he.ok hz

theorem qftP (h : R.Shape) (l : List ℕ) (hl : l = R.dcQ ∨ l = R.workQ) :
    Both (R.hp.qubits.take (R.p-2)) (R.hp.qubits.take (R.p-2)) (R.qftP l) := by
  have hd := (groups h).2.2
  have hc : l.Disjoint R.cat.qubits.reverse := by
    rcases hl with rfl | rfl
    · exact fun _ a b => hd.1 (List.mem_reverse.mp a) (List.mem_reverse.mp b)
    · exact fun _ a b => hd.2.1 (List.mem_reverse.mp a) (List.mem_reverse.mp b)
  have hi : ∀ q ∈ l, q ∈ R.iface := hl.elim (fun e => e.symm ▸ R.dcQ_iface) (fun e => e.symm ▸ R.workQ_iface)
  exact qft _ _ _ _ (by rw [h.p]; decide) (by rw [List.length_reverse, len_cat h,h.p]; decide)
    (by have := len_hp h; rw [List.length_take,h.p]; omega) R.hp.nodup.take hc
    (fun _ a b => hpOff h (hi _ a) (List.mem_of_mem_take b))
    (fun _ a b => hpOff h (R.cat_iface (List.mem_reverse.mp a)) (List.mem_of_mem_take b))

private theorem widen (x n : ℕ) (h : x < 2^n) : x < 2^(n+1) :=
  h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

theorem u3P (h : R.Shape) {Ψ : MState qs} {k : ℕ} (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (hz : Clean (R.flag :: R.hp.qubits.take (2*R.n+1)).toFinset Ψ) : OK R.u3P Ψ := by
  let dc : Reg := ⟨R.dc,(groups h).1⟩
  let H := R.hp.take (2*R.n+1)
  have hm : dc.qubits.Disjoint H.qubits := fun _ x y => hpOff h (R.dc_iface x) (List.mem_of_mem_take y)
  have hd : (dc.qubits ++ H.qubits ++ [R.flag]).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨dc.nodup,H.nodup,fun _ a _ b e => hm a (e.symm ▸ b)⟩,
      by simp, ?_⟩
    intro x hx y hy e
    rw [List.mem_singleton.mp hy] at e
    rw [e] at hx
    exact (List.mem_append.mp hx).elim (groups h).2.1 (fun hh => hpOff h R.flag_iface (List.mem_of_mem_take hh))
  exact cleanU3 R.n R.N dc H R.flag (by rw [h.n]; decide) (by change R.dc.length = _; rw [len_dc h,h.n])
    (by have := h.hp; rw [show H.width = _ from width_take _ _,h.n,min_eq_left (by omega)])
    (by rw [h.N,h.n]; exact widen ifN 2048 ifN_bits.2) hd hs hz

theorem u4P [GateSemanticsFacts qs] (spec : NativeU4Spec qs) (h : R.Shape) (i : ℕ) {Ψ : MState qs}
    (hs : ∀ r : Record, r.length ≠ R.oFlag i → Ψ r = 0)
    (hz : Clean (R.hp.qubits.take 8270).toFinset Ψ) : OK (R.u4P i) Ψ := by
  let dc : Reg := ⟨R.dc,(groups h).1⟩
  let acc := R.hp.take R.wc
  let rp := (R.hp.drop R.wc).take (R.wc-R.n-1)
  let gh := (R.hp.drop (2*R.wc-R.n-1)).take (3*R.wc-1)
  have hw := wc_eq h
  have hp := h.hp
  have htotal : acc.qubits ++ rp.qubits ++ gh.qubits = R.hp.qubits.take 8270 := by
    change (R.hp.qubits.take R.wc ++ (R.hp.qubits.drop R.wc).take (R.wc-R.n-1)) ++
      (R.hp.qubits.drop (2*R.wc-R.n-1)).take (3*R.wc-1) = _
    rw [hw,h.n,← List.take_add]
    change R.hp.qubits.take 2079 ++ (R.hp.qubits.drop 2079).take 6191 = _
    rw [← List.take_add]
  have hmain : (R.dc ++ R.work.qubits).Sublist R.mainQubits :=
    (((R.sub_dcw.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _))
  have hall : dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits =
      R.dc ++ R.work.qubits ++ R.hp.qubits.take 8270 := by
    rw [← htotal]; simp only [List.append_assoc]; rfl
  have nd : (dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup := by
    rw [hall]
    exact h.nodup.sublist (hmain.append (List.take_sublist _ _))
  have hf : R.flag ∉ dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits := by
    rw [hall,List.mem_append,List.mem_append]
    exact fun h' => h'.elim (fun a => a.elim (groups h).2.1 (groups h).2.2.2.2.2.2)
      (fun a => hpOff h R.flag_iface (List.mem_of_mem_take a))
  refine cleanU4 spec R.n R.m R.N R.g dc R.work acc rp gh R.flag (R.oFlag i)
    (by rw [h.N,h.n]; exact ifN_bits.2) (by rw [h.n]; decide) (by rw [h.m]; decide)
    (by change R.dc.length = _; rw [len_dc h,h.n]) (h.work.trans h.m.symm)
    (by change R.wc = _; rw [hw,h.n,h.g]) ?_ ?_ ?_ nd hf ?_ hs (by rw [htotal]; exact hz)
  · unfold acc; rw [width_take,hw,h.n,h.g]; omega
  · unfold rp; rw [width_take,width_drop,hw,h.n,h.g]; omega
  · unfold gh; rw [width_take,width_drop,hw,h.n,h.g]; omega
  · rw [h.n,h.m,h.N,h.g,u4Wc_fixture]; exact fun r hr => (u4Rows_fixture r hr).2

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.u3P
#print axioms Shor.VE2.Native.Forward.u4P
