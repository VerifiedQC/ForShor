/-
Provenance (VE-2 Q2b/Q3, lane VE-Q1, D6; by hand). Target: VE-P10's certified allocation DAG (`Proofs/TreePeak`,
`Shor.VE2.Reference.ve_p10_sound`, `ve_p10_certified`, `ve_p10_run`).
-/
import ForShor.Extensions.VE2.LoweredCountsQ
import ForShor.Extensions.VE2.Proofs.TreePeak

/-!
# The lowered run realises IF's certified allocation DAG; peak 887,083 (Q2b, Q3)

From the footprints (`LoweredCountsQ`) and the layout, every window component's derived leaf (inputs, helpers) is
IF's: lookup `c − k − 1`, QFT `p − 2`, U3 `2n + 1`, U4 `5wc − n − 2`, erase `2·2^⌊c/2⌋ − 2 + ⌈c/2⌉ − 1`, the sites'
inputs `n + n + m + B`, `m + (n+1) + B`, `(n+1) + n + m + B` (their summaries are IF's tree, D4). The window live set
is `6,264` and the window bank `522,240`.

* `window_summary`: each window's summary is IF's window node's, `⟨6264, 6264, 887083⟩`.
* **`runRealises`** (`RunRealisesDagClaim`): node by node, the lowered run has IF's certified summaries.
* **`runPeak`** (`RunPeakClaim887`, D6): the lowered run peaks at **887,083** under IF's convention.
-/

open Shor Shor.W1 Shor.VE2.TreePeak

namespace Shor.VE2.Native

theorem card_toFinset_of_nodup {l : List ℕ} (h : l.Nodup) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h

theorem nodup_of_perm_sublist {l l' L : List ℕ} (hp : l.Perm l') (hs : l'.Sublist L) (hL : L.Nodup) : l.Nodup :=
  hp.nodup_iff.2 (hs.nodup hL)

namespace RunLayout

variable {R : RunLayout}

/-- The layout's qubits outside the helper pool. -/
def mainQubits (R : RunLayout) : List ℕ :=
  R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++ R.pool.qubits

theorem allQubits_eq (R : RunLayout) : R.allQubits = R.mainQubits ++ R.hp.qubits := rfl

theorem nodup_main (hS : R.Shape) : R.mainQubits.Nodup := by
  have := hS.nodup; rw [allQubits_eq] at this; exact (List.nodup_append.1 this).1

theorem hp_disj (hS : R.Shape) {x : ℕ} (hx : x ∈ R.mainQubits) (hh : x ∈ R.hp.qubits) : False := by
  have := hS.nodup; rw [allQubits_eq] at this
  exact List.disjoint_of_nodup_append this hx hh

theorem nodup_hp (hS : R.Shape) : R.hp.qubits.Nodup := by
  have := hS.nodup; rw [allQubits_eq] at this; exact (List.nodup_append.1 this).2.1

/-- Membership in the main qubits, by register. -/
theorem mem_main {x : ℕ} :
    x ∈ R.mainQubits ↔ x ∈ R.data.qubits ∨ x = R.carry ∨ x ∈ R.work.qubits ∨ x = R.flag ∨ x ∈ R.bank.qubits ∨
      x ∈ R.cat.qubits ∨ x ∈ R.pool.qubits := by
  simp [mainQubits]

theorem iface_sub (R : RunLayout) : R.iface ⊆ R.mainQubits.toFinset := by
  intro x hx
  simp only [iface, winLive, ports, bankRest, L1, Finset.mem_union, List.mem_toFinset, List.mem_append,
    List.mem_singleton] at hx
  rw [List.mem_toFinset, mem_main]
  rcases hx with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop h)))))

/-- A helper lease inside `hp` misses the window interface. -/
theorem hp_disj_iface (hS : R.Shape) {H : List ℕ} (hH : ∀ x ∈ H, x ∈ R.hp.qubits) :
    _root_.Disjoint H.toFinset R.iface := by
  rw [Finset.disjoint_left]
  intro x hx hi
  exact hp_disj hS (List.mem_toFinset.1 (R.iface_sub hi)) (hH x (List.mem_toFinset.1 hx))

theorem card_hp_take (hS : R.Shape) (k : ℕ) (hk : k ≤ R.hp.width) : (R.hp.qubits.take k).toFinset.card = k := by
  rw [card_toFinset_of_nodup ((nodup_hp hS).sublist (List.take_sublist _ _)), List.length_take]
  simp only [Reg.width] at hk; omega

/-! ### Widths -/

theorem len_data (hS : R.Shape) : R.data.qubits.length = 2048 := hS.data
theorem len_work (hS : R.Shape) : R.work.qubits.length = 2106 := hS.work
theorem len_bank (hS : R.Shape) : R.bank.qubits.length = 524288 := by have := hS.bank; simp [Reg.width] at this; omega
theorem len_cat (hS : R.Shape) : R.cat.qubits.length = 33 := hS.cat
theorem len_pool (hS : R.Shape) : R.pool.qubits.length = 27 := hS.pool
theorem len_hp (hS : R.Shape) : 16395 ≤ R.hp.qubits.length := hS.hp

/-! ### The live set and the bank -/

theorem ports_list_sub (R : RunLayout) :
    (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1 ++ R.cat.qubits ++ R.pool.qubits).Sublist
      R.mainQubits := by
  unfold mainQubits L1
  exact (((List.Sublist.refl _).append (List.take_sublist _ _)).append (List.Sublist.refl _)).append
    (List.Sublist.refl _)

theorem card_winLive (hS : R.Shape) : R.winLive.card = 6264 := by
  have hn : (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1 ++ R.cat.qubits ++ R.pool.qubits).Nodup :=
    (ports_list_sub R).nodup (nodup_main hS)
  have e : R.winLive = (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1 ++ R.cat.qubits ++
      R.pool.qubits).toFinset := by
    simp only [winLive, ports, List.toFinset_append]
  rw [e, card_toFinset_of_nodup hn]
  simp only [List.length_append, List.length_singleton, L1, List.length_take, len_data hS, len_work hS, len_bank hS,
    len_cat hS, len_pool hS, hS.n]
  norm_num

theorem card_ports (hS : R.Shape) : R.ports.card = 6237 := by
  have hn : (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1 ++ R.cat.qubits).Nodup :=
    ((ports_list_sub R).nodup (nodup_main hS)).sublist (List.sublist_append_left _ _)
  rw [ports, card_toFinset_of_nodup hn]
  simp only [List.length_append, List.length_singleton, L1, List.length_take, len_data hS, len_work hS, len_bank hS,
    len_cat hS, hS.n]
  norm_num

theorem card_pool (hS : R.Shape) : R.pool.qubits.toFinset.card = 27 := by
  rw [card_toFinset_of_nodup R.pool.nodup, len_pool hS]

theorem card_bankRest (hS : R.Shape) : R.bankRest.card = 522240 := by
  rw [bankRest, card_toFinset_of_nodup (R.bank.nodup.sublist (List.drop_sublist _ _)), List.length_drop, len_bank hS,
    hS.n]

/-! ### The sites' inputs -/

theorem sub_dcw (R : RunLayout) :
    (R.data.qubits ++ [R.carry] ++ R.work.qubits).Sublist (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag]) :=
  List.sublist_append_left _ _

theorem card_in1 (hS : R.Shape) : (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset.card = 6235 := by
  have hp : (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).Perm
      (R.data.qubits ++ R.work.qubits ++ R.L1 ++ R.cat.qubits) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
  have h1 : (R.data.qubits ++ R.work.qubits).Sublist (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag]) :=
    ((List.sublist_append_left _ _).append (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
  have hs : (R.data.qubits ++ R.work.qubits ++ R.L1 ++ R.cat.qubits).Sublist R.mainQubits :=
    ((h1.append (List.take_sublist _ _)).append (List.Sublist.refl R.cat.qubits)).trans
      (List.sublist_append_left _ R.pool.qubits)
  rw [card_toFinset_of_nodup (nodup_of_perm_sublist hp hs (nodup_main hS))]
  simp only [List.length_append, L1, List.length_take, len_data hS, len_work hS, len_bank hS, len_cat hS, hS.n]
  norm_num

theorem card_in2 (hS : R.Shape) : (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset.card = 4188 := by
  have hp : (R.work.qubits ++ R.dc ++ R.cat.qubits).Perm (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ R.cat.qubits) := by
    rw [List.perm_iff_count]; intro a; simp only [dc, List.count_append]; omega
  have hs : (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ R.cat.qubits).Sublist R.mainQubits :=
    ((((sub_dcw R).trans (List.sublist_append_left _ R.bank.qubits)).append (List.Sublist.refl R.cat.qubits))).trans
      (List.sublist_append_left _ R.pool.qubits)
  rw [card_toFinset_of_nodup (nodup_of_perm_sublist hp hs (nodup_main hS))]
  simp only [dc, List.length_append, List.length_singleton, len_data hS, len_work hS, len_cat hS]

theorem card_in5 (hS : R.Shape) : (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset.card = 6236 := by
  have hp : (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).Perm
      (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ R.L5 ++ R.cat.qubits) := by
    rw [List.perm_iff_count]; intro a; simp only [dc, List.count_append]; omega
  have hs : (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ R.L5 ++ R.cat.qubits).Sublist R.mainQubits :=
    ((((sub_dcw R).append ((List.take_sublist _ _).trans (List.drop_sublist _ _)))).append
      (List.Sublist.refl R.cat.qubits)).trans (List.sublist_append_left _ R.pool.qubits)
  rw [card_toFinset_of_nodup (nodup_of_perm_sublist hp hs (nodup_main hS))]
  simp only [dc, List.length_append, List.length_singleton, L5, List.length_take, List.length_drop, len_data hS,
    len_work hS, len_bank hS, len_cat hS, hS.n]
  norm_num

/-! ### Interface membership -/

theorem bank_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.bank.qubits) : x ∈ R.iface := by
  rw [← List.take_append_drop R.n R.bank.qubits, List.mem_append] at hx
  simp only [iface, winLive, ports, bankRest, L1, Finset.mem_union, List.mem_toFinset, List.mem_append]
  rcases hx with h | h
  · left; left; left; right; exact h
  · right; exact h

theorem pool_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.pool.qubits) : x ∈ R.iface := by
  simp only [iface, winLive, Finset.mem_union, List.mem_toFinset]; left; right; exact hx

theorem ports_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.ports) : x ∈ R.iface := by
  simp only [iface, winLive, Finset.mem_union]; left; left; exact hx

theorem data_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.data.qubits) : x ∈ R.iface :=
  R.ports_iface (by simp [ports, hx])
theorem work_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.work.qubits) : x ∈ R.iface :=
  R.ports_iface (by simp [ports, hx])
theorem cat_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.cat.qubits) : x ∈ R.iface :=
  R.ports_iface (by simp [ports, hx])
theorem carry_iface (R : RunLayout) : R.carry ∈ R.iface := R.ports_iface (by simp [ports])
theorem flag_iface (R : RunLayout) : R.flag ∈ R.iface := R.ports_iface (by simp [ports])
theorem dc_iface (R : RunLayout) {x : ℕ} (hx : x ∈ R.dc) : x ∈ R.iface := by
  simp only [dc, List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact R.data_iface h
  · exact R.carry_iface

theorem A_iface (R : RunLayout) (c : ℕ) {x : ℕ} (hx : x ∈ (R.A c).qubits) : x ∈ R.iface :=
  R.pool_iface (List.mem_of_mem_take hx)

/-! ### Helper counts of the native components -/

theorem hp_take_disj (hS : R.Shape) (k : ℕ) : _root_.Disjoint (R.hp.qubits.take k).toFinset R.iface :=
  hp_disj_iface hS fun _ h => List.mem_of_mem_take h

theorem helpers_lookup_width (hS : R.Shape) (i c : ℕ) (hc : 9 ≤ c) (hc27 : c ≤ 27) :
    NProg.helpers (R.lookupP i c) R.iface = c - 8 := by
  have hp := len_hp hS
  have wA : (R.Ahi c).width = c - 7 := by
    simp only [Ahi, A, RunLayout.width_take, RunLayout.width_drop, hS.pool, hS.k]; rw [min_eq_left hc27]
  have wL : (R.Alo c).width = 7 := by
    simp only [Alo, A, RunLayout.width_take, hS.pool, hS.k]; rw [min_eq_left hc27, min_eq_left (by omega)]
  have wN : (R.hp.take (c - R.k - 1)).width = c - 8 := by
    rw [RunLayout.width_take, hS.k]; simp only [Reg.width] at hp ⊢; omega
  obtain ⟨h1, h2⟩ := support_lookupN (R.Ahi c) (R.Alo c) R.bank (R.hp.take (c - R.k - 1)) R.W (R.T i)
    (by omega) (by omega) (by omega) (by rw [wL, hS.bank, W, hS.n])
  rw [lookupP, helpers_eq h1 h2 ?_ (hp_take_disj hS _)]
  · rw [show (R.hp.take (c - R.k - 1)).qubits = R.hp.qubits.take (c - R.k - 1) from rfl,
      card_hp_take hS _ (by simp only [Reg.width]; rw [hS.k]; omega), hS.k]
    omega
  · intro x hx
    simp only [List.mem_toFinset, List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact R.A_iface c (List.mem_of_mem_drop h)
    · exact R.A_iface c (List.mem_of_mem_take h)
    · exact R.bank_iface h

theorem helpers_lookup (hS : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26) :
    NProg.helpers (R.lookupP i c) R.iface = c - 8 :=
  helpers_lookup_width hS i c (by omega) (by omega)

theorem helpers_qft (hS : R.Shape) (qs : List ℕ) (hq : ∀ x ∈ qs, x ∈ R.iface) (hl : 30 ≤ qs.length) :
    NProg.helpers (R.qftP qs) R.iface = 29 ∧ NProg.helpers (NProg.adj (R.qftP qs)) R.iface = 29 := by
  have hp := len_hp hS
  have hcat : R.p ≤ R.cat.qubits.reverse.length := by rw [List.length_reverse, len_cat hS, hS.p]; norm_num
  have hhel : R.p - 2 ≤ (R.hp.qubits.take (R.p - 2)).length := by rw [List.length_take, hS.p]; omega
  have hW : NProg.support (R.qftP qs) ⊆ (qs ++ R.cat.qubits).toFinset ∪ (R.hp.qubits.take (R.p - 2)).toFinset := by
    apply support_subset_of_within
    exact within_qftN _ _ _ _ (by rw [hS.p]; norm_num) hcat hhel (fun x h => by simp [h])
      (fun x h => by simp [List.mem_reverse.1 h]) (fun x h => by simp [h])
  have hH : (R.hp.qubits.take (R.p - 2)).toFinset ⊆ NProg.support (R.qftP qs) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := covers_qftN qs R.p R.cat.qubits.reverse (R.hp.qubits.take (R.p - 2)) (by rw [hS.p]; norm_num) hcat hhel
      (by rw [hS.p]; omega) x (by rw [List.take_take, min_self]; exact hx)
    exact this
  have hX : (qs ++ R.cat.qubits).toFinset ⊆ R.iface := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_append] at hx
    rcases hx with h | h
    · exact hq x h
    · exact R.cat_iface h
  have e := helpers_eq hW hH hX (hp_take_disj hS _)
  rw [card_hp_take hS _ (by simp only [Reg.width]; rw [hS.p]; omega), hS.p] at e
  refine ⟨e, ?_⟩
  unfold NProg.helpers at e ⊢
  rw [support_adj]; exact e

theorem len_dc (hS : R.Shape) : R.dc.length = 2049 := by simp [dc, len_data hS]

theorem helpers_u3 (hS : R.Shape) : NProg.helpers R.u3P R.iface = 4097 := by
  have hp := len_hp hS
  obtain ⟨h1, h2⟩ := support_u3N R.n R.N R.dc R.flag (R.hp.qubits.take (2 * R.n + 1)) (by rw [len_dc hS, hS.n])
    (by rw [List.length_take, hS.n]; omega)
    (by
      rw [hS.N, hS.n]
      have step (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      exact lt_of_lt_of_le ifN_bits.2 (step 2048))
    (by rw [hS.n]; norm_num)
  rw [u3P, helpers_eq h1 h2 ?_ (hp_take_disj hS _), card_hp_take hS _ (by simp only [Reg.width]; rw [hS.n]; omega),
    hS.n]
  intro x hx
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl
  · exact R.dc_iface h
  · exact R.flag_iface

theorem wc_eq (hS : R.Shape) : R.wc = 2064 := by rw [wc, hS.n, hS.m, hS.N, hS.g, u4Wc_fixture]

theorem helpers_u4 (hS : R.Shape) (i : ℕ) : NProg.helpers (R.u4P i) R.iface = 8270 := by
  have hp := len_hp hS
  have hwc := wc_eq hS
  have hlist : R.hp.qubits.take R.wc ++ (R.hp.qubits.drop R.wc).take (R.wc - R.n - 1) ++
      (R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1) = R.hp.qubits.take 8270 := by
    rw [hwc, hS.n, show 8270 = 2079 + 6191 from rfl, List.take_add, show 2079 = 2064 + 15 from rfl, List.take_add]
  obtain ⟨h1, h2⟩ := support_u4MeasN R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
    ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1)) ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1))
    (R.oFlag i) (by rw [len_dc hS, hS.n]) (by rw [len_work hS, hS.m]) (by rw [← wc, hwc]; norm_num)
    (by rw [List.length_take, ← wc, hwc]; omega)
    (by rw [List.length_take, List.length_drop, ← wc, hwc, hS.n]; omega)
    (by rw [List.length_take, List.length_drop, hwc, hS.n, hS.g]; omega)
    (by rw [List.length_take, List.length_drop, ← wc, hwc, hS.n]; omega)
    (by rw [hS.n, hS.m, hS.N, hS.g, ← hS.n, ← hS.m, ← hS.N, ← hS.g, ← wc, hwc]
        intro r hr; rw [hS.n, hS.m, hS.N, hS.g] at hr; exact u4Rows_fixture r hr)
  rw [u4P, helpers_eq h1 h2 ?_ (by rw [hlist]; exact hp_take_disj hS _), hlist,
    card_hp_take hS _ (by simp only [Reg.width]; omega)]
  intro x hx
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
  rcases hx with (h | h) | rfl
  · exact R.dc_iface h
  · exact R.work_iface h
  · exact R.flag_iface

theorem helpers_erase_width (hS : R.Shape) (i c : ℕ) (hc : 9 ≤ c) (hc27 : c ≤ 27) :
    NProg.helpers (R.eraseP i c) R.iface = 2 ^ (c / 2 + 1) - 2 + (c - c / 2 - 1) := by
  have hp := len_hp hS
  have wA : (R.A c).width = c := by simp only [A, RunLayout.width_take, hS.pool]; rw [min_eq_left hc27]
  have ha : 2 ^ (c / 2 + 1) ≤ 16384 := Nat.pow_le_pow_right (by decide) (show c / 2 + 1 ≤ 14 by omega)
  have hlist : (R.hp.take (2 ^ (c / 2 + 1) - 2)).qubits ++ ((R.hp.drop (2 ^ (c / 2 + 1) - 2)).take (c - c / 2 - 1)).qubits =
      R.hp.qubits.take (2 ^ (c / 2 + 1) - 2 + (c - c / 2 - 1)) := List.take_add.symm
  obtain ⟨h1, h2⟩ := support_eraseN (R.A c) R.bank (R.hp.take (2 ^ (c / 2 + 1) - 2))
    ((R.hp.drop (2 ^ (c / 2 + 1) - 2)).take (c - c / 2 - 1)) (R.B i) (R.oErase i) (by rw [wA]; omega)
    (by rw [wA, RunLayout.width_take]; simp only [Reg.width]; omega)
    (by rw [wA, RunLayout.width_take, RunLayout.width_drop]; simp only [Reg.width]; omega)
  rw [eraseP, helpers_eq h1 h2 ?_ (by rw [hlist]; exact hp_take_disj hS _), hlist,
    card_hp_take hS _ (by simp only [Reg.width]; omega)]
  intro x hx
  simp only [List.mem_toFinset, List.mem_append] at hx
  rcases hx with h | h
  · exact R.A_iface c h
  · exact R.bank_iface h

theorem helpers_erase (hS : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26) :
    NProg.helpers (R.eraseP i c) R.iface = 16382 + (c - 14) := by
  rw [helpers_erase_width hS i c (by omega) (by omega)]
  rcases hc with rfl | rfl <;> rfl

/-! ### Window and run summaries -/

theorem workQ_iface (R : RunLayout) : ∀ x ∈ R.workQ, x ∈ R.iface := fun _ h => R.work_iface (List.mem_reverse.1 h)
theorem dcQ_iface (R : RunLayout) : ∀ x ∈ R.dcQ, x ∈ R.iface := fun _ h => R.dc_iface (List.mem_reverse.1 h)

/-- The selected arithmetic dominates both variable helper leases for every address
supported by the fixed pool. No reference schedule index is used. -/
theorem window_summary_width (hS : R.Shape) (i c : ℕ) (lo : 9 ≤ c) (hi : c ≤ 27)
    (w : NWindow) (hw : w.comps = R.comps i c) (hl : w.live = R.winLive) (hb : w.bank = R.bankRest) :
    w.summary = some ⟨6264, 6264, 887083⟩ := by
  have qw := helpers_qft hS R.workQ R.workQ_iface (by simp [workQ, len_work hS])
  have qd := helpers_qft hS R.dcQ R.dcQ_iface (by simp [dcQ, len_dc hS])
  simp only [NWindow.summary, NWindow.items, hw, hl, hb, comps, List.map_cons, List.map_nil,
    NComp.summ, NWindow.compItems, NComp.hlp, NComp.ins, helpers_lookup_width hS i c lo hi,
    qw.1, qw.2, qd.1, qd.2, helpers_u3 hS, helpers_u4 hS i, helpers_erase_width hS i c lo hi,
    card_winLive hS, card_bankRest hS, card_in1 hS, card_in2 hS, card_in5 hS, siteS1, siteS2, siteS5]
  interval_cases c <;> decide +kernel

/-- **Each window's summary is IF's window node's**: `⟨6264, 6264, 887083⟩`. -/
theorem window_summary (hS : R.Shape) (i : ℕ) (hi : i < R.sched.length) :
    (R.window i).comps.map NComp.summ =
        [⟨0, 0, R.sched.getD i 0 - 8⟩, siteS1, ⟨0, 0, 29⟩, ⟨0, 0, 29⟩, siteS2, ⟨0, 0, 29⟩, ⟨0, 0, 4097⟩,
          ⟨0, 0, 8270⟩, ⟨0, 0, 29⟩, siteS5, ⟨0, 0, 16382 + (R.sched.getD i 0 - 14)⟩] ∧
      (R.window i).summary = some ⟨6264, 6264, 887083⟩ := by
  have hc : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
    rw [hS.sched] at hi ⊢; exact sched31_mem i hi
  obtain ⟨c, hcdef⟩ : ∃ c, R.sched.getD i 0 = c := ⟨_, rfl⟩
  rw [hcdef] at hc ⊢
  have qw := helpers_qft hS R.workQ R.workQ_iface (by simp [workQ, len_work hS])
  have qd := helpers_qft hS R.dcQ R.dcQ_iface (by simp [dcQ, len_dc hS])
  have hL := helpers_lookup hS i c hc
  have hU3 := helpers_u3 hS
  have hU4 := helpers_u4 hS i
  have hE := helpers_erase hS i c hc
  refine ⟨?_, ?_⟩
  · simp only [window, hcdef, comps, List.map_cons, List.map_nil, NComp.summ, hL, qw.1, qw.2, qd.1, qd.2, hU3, hU4,
      hE]
  · simp only [NWindow.summary, window, hcdef, comps, List.map_cons, List.map_nil, NComp.summ, NWindow.items,
      NWindow.compItems, NComp.hlp, NComp.ins, hL, qw.1, qw.2, qd.1, qd.2, hU3, hU4, hE, card_winLive hS,
      card_bankRest hS, card_in1 hS, card_in2 hS, card_in5 hS, siteS1, siteS2, siteS5]
    rcases hc with rfl | rfl <;> decide

theorem allSome_replicate {α : Type*} (n : ℕ) (x : α) :
    (List.replicate n (some x)).allSome = some (List.replicate n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold List.allSome at ih ⊢
    rw [List.replicate_succ, List.mapM_cons, ih]; rfl

end RunLayout

set_option maxRecDepth 100000 in
/-- **Q3 (D6): the lowered run's allocation peak under IF's convention is 887,083.** -/
theorem runPeak : RunPeakClaim887 := by
  intro R hS
  have hlen : R.sched.length = 157 := by rw [hS.sched]; exact sched31_length
  unfold NRun.summary RunLayout.run
  dsimp only
  have hw : (List.map NWindow.summary (List.map R.window (List.range R.sched.length))) =
      List.replicate 157 (some ⟨6264, 6264, 887083⟩) := by
    rw [List.map_map, hlen]
    rw [List.map_congr_left (g := fun _ => some (⟨6264, 6264, 887083⟩ : Summary)) (fun i hi => by
      simp only [Function.comp_apply]
      exact (RunLayout.window_summary hS i (by rw [hlen]; exact List.mem_range.1 hi)).2)]
    simp
  rw [hw, RunLayout.allSome_replicate]
  simp only [NRun.items, List.length_map, List.length_range, hlen, RunLayout.card_ports hS, RunLayout.card_pool hS]
  decide +kernel

set_option maxRecDepth 100000 in
theorem runDag_length : runDag.length = 774 := by decide +kernel

theorem summary_eq_claimed (j : ℕ) (hj : j < 774) : summary runDag j = claimedTable[j]? :=
  Shor.VE2.Reference.ve_p10_sound runDag claimedTable Shor.VE2.Reference.ve_p10_certified j
    (by rw [runDag_length]; exact hj)

set_option maxRecDepth 100000 in
theorem claimed_vals :
    claimedTable[764]? = some ⟨0, 0, 19⟩ ∧ claimedTable[765]? = some ⟨0, 0, 18⟩ ∧
    claimedTable[766]? = some ⟨0, 0, 29⟩ ∧ claimedTable[767]? = some ⟨0, 0, 4097⟩ ∧
    claimedTable[768]? = some ⟨0, 0, 8270⟩ ∧ claimedTable[769]? = some ⟨0, 0, 16395⟩ ∧
    claimedTable[770]? = some ⟨0, 0, 16394⟩ ∧ claimedTable[771]? = some ⟨6264, 6264, 887083⟩ ∧
    claimedTable[772]? = some ⟨6264, 6264, 887083⟩ ∧ claimedTable[260]? = some ⟨6235, 6235, 364814⟩ ∧
    claimedTable[503]? = some ⟨4188, 4188, 101074⟩ ∧ claimedTable[763]? = some ⟨6236, 6236, 364464⟩ := by
  decide +kernel

/-- **Q2b: the lowered run realises IF's certified allocation DAG**, node by node. -/
theorem runRealises : RunRealisesDagClaim := by
  intro R hS
  obtain ⟨v764, v765, v766, v767, v768, v769, v770, v771, v772, v260, v503, v763⟩ := claimed_vals
  refine ⟨fun i hi => ?_, ?_⟩
  · have hc : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
      rw [hS.sched] at hi ⊢; exact sched31_mem i hi
    obtain ⟨h1, h2⟩ := RunLayout.window_summary hS i hi
    refine ⟨?_, ?_⟩
    · rw [← List.map_map, h1]
      simp only [ifWindowCallees, u1Root, u2Root, u5Root, List.map_cons, List.map_nil]
      have e : ∀ j ∈ [764, 765, 766, 767, 768, 769, 770, 260, 503, 763], summary runDag j = claimedTable[j]? :=
        fun j hj => summary_eq_claimed j (by simp at hj; omega)
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at e
      obtain ⟨e764, e765, e766, e767, e768, e769, e770, e260, e503, e763⟩ := e
      rcases hc with h | h <;> rw [h] <;>
        simp only [e764, e766, e767, e768, e769, e260, e503, e763, v764, v766, v767, v768, v769,
          v260, v503, v763, RunLayout.siteS1, RunLayout.siteS2, RunLayout.siteS5, ite_true]
      norm_num
      simp only [e765, e770, v765, v770, and_self]
    · rw [h2]
      rcases hc with h | h <;> rw [h] <;> simp [summary_eq_claimed _ (by norm_num : (771 : ℕ) < 774),
        summary_eq_claimed _ (by norm_num : (772 : ℕ) < 774), v771, v772]
  · rw [runPeak R hS]
    exact Shor.VE2.Reference.ve_p10_run.symm

end Shor.VE2.Native

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.Native.runPeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.runPeak

/-- info: 'Shor.VE2.Native.runRealises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.runRealises
