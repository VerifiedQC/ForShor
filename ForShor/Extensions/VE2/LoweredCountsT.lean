/-
Provenance (VE-2 T2, lane VE-Q1, D7; by hand). IF's T convention and law terms are VE-P17's (`VE2/TCount`): a
computed AND costs 4, a measured AND-adjoint 0, a rotation word `j` costs `wordT j`.
-/
import ForShor.Extensions.VE2.LoweredWindow

/-!
# T counts of the native components (T2)

* Generic counting: `cnt F p` (`F` summed over the primitives), `NOp.nAnd`, `NOp.nAdj`, `NOp.rotT`,
  `tcost = 4·nAnd + rotT`, and the adjoint swaps `nAnd` and `nAdj`.
* `tcost_lookupN`: the native lookup costs `4(2^h − 2) + 4W(2^k − 1)` (IF's `lookupT` at `W = 2n`).
* `tcost_eraseN`: the native erase costs IF's `eraseT c`.
* `tcost_u3N`: `4(2n + 1)` (IF's `u3T`).
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-! ## Generic counting -/

/-- `F` summed over a program. -/
def cnt (F : NOp → ℕ) (p : NProg) : ℕ := (p.map F).sum

@[simp] theorem cnt_nil (F : NOp → ℕ) : cnt F [] = 0 := rfl
@[simp] theorem cnt_cons (F : NOp → ℕ) (o : NOp) (p : NProg) : cnt F (o :: p) = F o + cnt F p := by
  simp [cnt]
@[simp] theorem cnt_append (F : NOp → ℕ) (p q : NProg) : cnt F (p ++ q) = cnt F p + cnt F q := by
  simp [cnt]
@[simp] theorem cnt_reverse (F : NOp → ℕ) (p : NProg) : cnt F p.reverse = cnt F p := by
  simp [cnt, List.map_reverse, List.sum_reverse]

theorem cnt_flatMap {α : Type*} (F : NOp → ℕ) (l : List α) (f : α → NProg) :
    cnt F (l.flatMap f) = (l.map fun a => cnt F (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem cnt_map {α : Type*} (F : NOp → ℕ) (l : List α) (f : α → NOp) :
    cnt F (l.map f) = (l.map fun a => F (f a)).sum := by
  simp [cnt, Function.comp_def]

theorem tcost_eq_cnt (p : NProg) : NProg.tcost p = cnt NOp.tcost p := rfl

def NOp.nAnd : NOp → ℕ
  | .and .. => 1
  | .When _ o => o.nAnd
  | _ => 0

def NOp.nAdj : NOp → ℕ
  | .andAdj .. => 1
  | .When _ o => o.nAdj
  | _ => 0

def NOp.rotT : NOp → ℕ
  | .rot _ j _ => TCount.wordT j
  | .ffrot _ _ j _ => TCount.wordT j
  | .When _ o => o.rotT
  | _ => 0

theorem NOp.tcost_split (o : NOp) : o.tcost = 4 * o.nAnd + o.rotT := by
  induction o with
  | When f o ih => simp only [NOp.tcost, NOp.nAnd, NOp.rotT, ih]
  | _ => simp [NOp.tcost, NOp.nAnd, NOp.rotT]

theorem NOp.nAnd_adjOp (o : NOp) : o.adjOp.nAnd = o.nAdj := by
  induction o with
  | When f o ih => simp only [NOp.adjOp, NOp.nAnd, NOp.nAdj, ih]
  | _ => rfl

theorem NOp.rotT_adjOp (o : NOp) : o.adjOp.rotT = o.rotT := by
  induction o with
  | When f o ih => simp only [NOp.adjOp, NOp.rotT, ih]
  | _ => rfl

theorem tcost_split (p : NProg) : NProg.tcost p = 4 * cnt NOp.nAnd p + cnt NOp.rotT p := by
  induction p with
  | nil => rfl
  | cons o p ih => rw [tcost_eq_cnt, cnt_cons, ← tcost_eq_cnt, ih, NOp.tcost_split]; simp; ring

theorem cnt_adj (F : NOp → ℕ) (p : NProg) : cnt F (NProg.adj p) = cnt (fun o => F o.adjOp) p := by
  simp [NProg.adj, cnt, List.map_reverse, List.sum_reverse, Function.comp_def]

/-- **The adjoint's T**: its computed ANDs are the original's AND-adjoints. -/
theorem tcost_adj (p : NProg) : NProg.tcost (NProg.adj p) = 4 * cnt NOp.nAdj p + cnt NOp.rotT p := by
  rw [tcost_split, cnt_adj, cnt_adj]
  simp only [NOp.nAnd_adjOp, NOp.rotT_adjOp]

theorem sum_range_const (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  simp

theorem sum_pow_two (k : ℕ) : ((List.range k).map (2 ^ ·)).sum + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append]; simp; rw [pow_succ]; omega

/-! ## Unary iteration -/

theorem cnt_segtree (F : NOp → ℕ) (act : ℕ → ℕ → NProg) (hact : ∀ l c, cnt F (act l c) = 0)
    (fA fC fD : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA) (hC : ∀ c t, F (.cx c t) = fC)
    (hD : ∀ c q t v₁ v₂, F (.andAdj c q t v₁ v₂) = fD) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), sel.length ≤ anc.length →
      cnt F (segtree act ctl sel anc l) = (fA + fC + fD) * (2 ^ sel.length - 1) := by
  intro sel
  induction sel with
  | nil => intro anc ctl l _; simp [segtree, hact]
  | cons sq sel ih =>
    intro anc ctl l h
    cases anc with
    | nil => simp at h
    | cons a anc =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [segtree, cnt_append, cnt_cons, cnt_nil, hA, hC, hD, ih anc a l h, ih anc a _ h,
        List.length_cons]
      have h1 : 1 ≤ 2 ^ sel.length := Nat.one_le_two_pow
      rw [pow_succ]
      generalize 2 ^ sel.length = x at h1 ⊢
      rcases x with _ | x
      · omega
      · rw [Nat.add_sub_cancel, show (x + 1) * 2 - 1 = 2 * x + 1 by omega]; ring

theorem tcost_segtree (act : ℕ → ℕ → NProg) (hact : ∀ l c, NProg.tcost (act l c) = 0) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), sel.length ≤ anc.length →
      NProg.tcost (segtree act ctl sel anc l) = 4 * (2 ^ sel.length - 1) := by
  intro sel anc ctl l h
  have := cnt_segtree NOp.tcost act hact 4 0 0 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    sel anc ctl l h
  rw [tcost_eq_cnt]; simpa using this

theorem tcost_unaryIter (act : ℕ → ℕ → NProg) (hact : ∀ l c, NProg.tcost (act l c) = 0)
    (sel anc : List ℕ) (h1 : 1 ≤ sel.length) (h : sel.length ≤ anc.length + 1) :
    NProg.tcost (unaryIter act sel anc) = 4 * (2 ^ sel.length - 2) := by
  cases sel with
  | nil => simp at h1
  | cons s₀ sel =>
    simp only [List.length_cons] at h ⊢
    have hl : sel.length ≤ anc.length := by omega
    rw [unaryIter, tcost_eq_cnt]
    simp only [cnt_append, cnt_cons, cnt_nil]
    rw [← tcost_eq_cnt, ← tcost_eq_cnt, tcost_segtree act hact sel anc s₀ 0 hl,
      tcost_segtree act hact sel anc s₀ _ hl]
    have : 1 ≤ 2 ^ sel.length := Nat.one_le_two_pow
    rw [pow_succ]
    simp only [NOp.tcost]
    omega

theorem tcost_fanout (L : Reg) (T : ℕ → ℕ) (l c : ℕ) : NProg.tcost (fanout L T l c) = 0 := by
  simp [fanout, tcost_eq_cnt, cnt_map, NOp.tcost]

/-! ## The swap network -/

theorem tcost_cswapN (c a b t : ℕ) : NProg.tcost (cswapN c a b t) = 4 := rfl

theorem tcost_cswapRegN (c : ℕ) (R1 R2 : Reg) (t : ℕ) : NProg.tcost (cswapRegN c R1 R2 t) = 4 * R1.width := by
  rw [tcost_eq_cnt, cswapRegN, cnt_flatMap]
  simp only [← tcost_eq_cnt, tcost_cswapN, sum_range_const]
  ring

theorem width_word (bank : Reg) (W j K : ℕ) (hb : bank.width = K * W) (hj : j < K) :
    (QROAM.word bank W j).width = W := by
  simp only [QROAM.word, Reg.width, Reg.take, Reg.drop, List.length_take, List.length_drop]
  have : (j + 1) * W ≤ K * W := Nat.mul_le_mul_right _ hj
  simp only [Reg.width] at hb
  rw [hb]
  rw [Nat.add_mul, one_mul] at this
  omega

theorem tcost_swapLevelN (Alo bank : Reg) (W i t : ℕ) (hb : bank.width = 2 ^ Alo.width * W) (hi : i < Alo.width) :
    NProg.tcost (swapLevelN Alo bank W i t) = 2 ^ i * (4 * W) := by
  rw [tcost_eq_cnt, swapLevelN, cnt_flatMap]
  have : ∀ j ∈ List.range (2 ^ i), cnt NOp.tcost (cswapRegN (Lookup.qAt Alo i) (QROAM.word bank W j)
      (QROAM.word bank W (j + 2 ^ i)) t) = 4 * W := by
    intro j hj
    rw [List.mem_range] at hj
    rw [← tcost_eq_cnt, tcost_cswapRegN, width_word bank W j (2 ^ Alo.width) hb
      (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hi.le))]
  rw [List.map_congr_left this, sum_range_const]

theorem tcost_swapNetN (Alo bank : Reg) (W t : ℕ) (hb : bank.width = 2 ^ Alo.width * W) :
    NProg.tcost (swapNetN Alo bank W t) = 4 * W * (2 ^ Alo.width - 1) := by
  rw [tcost_eq_cnt, swapNetN, cnt_flatMap, List.map_reverse, List.sum_reverse]
  have : ∀ i ∈ List.range Alo.width, cnt NOp.tcost (swapLevelN Alo bank W i t) = 4 * W * 2 ^ i := by
    intro i hi
    rw [List.mem_range] at hi
    rw [← tcost_eq_cnt, tcost_swapLevelN Alo bank W i t hb hi]; ring
  rw [List.map_congr_left this]
  have hs := sum_pow_two Alo.width
  rw [List.sum_map_mul_left] at *
  rw [← hs]
  simp

/-- **T of the native lookup.** -/
theorem tcost_lookupN (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) (h1 : 1 ≤ Ahi.width)
    (h : Ahi.width ≤ anc.width + 1) (hb : bank.width = 2 ^ Alo.width * W) :
    NProg.tcost (lookupN Ahi Alo bank anc W T) = 4 * (2 ^ Ahi.width - 2) + 4 * W * (2 ^ Alo.width - 1) := by
  rw [lookupN, NProg.tcost_append, selectN,
    tcost_unaryIter _ (fun l c => tcost_fanout _ _ l c) _ _ (by simpa [Reg.width] using h1)
      (by simpa [Reg.width] using h),
    tcost_swapNetN Alo bank W _ hb]
  simp [Reg.width]

/-! ## The erase -/

theorem sum_range_two_pow (fA : ℕ) : ∀ L : ℕ,
    ((List.range L).map fun d' => fA * (2 * 2 ^ d')).sum = fA * (2 ^ (L + 1) - 2)
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_two_pow fA L]
    obtain ⟨z, hz⟩ : ∃ z, 2 ^ L = z + 1 := ⟨2 ^ L - 1, by have := @Nat.one_le_two_pow L; omega⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [pow_succ, pow_succ, pow_succ, hz, show (z + 1) * 2 - 2 = 2 * z by omega,
      show (z + 1) * 2 * 2 - 2 = 4 * z + 2 by omega]
    ring

theorem cnt_oneHotOps (F : NOp → ℕ) (fA : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA)
    (hC : ∀ c t, F (.cx c t) = 0) (hX : ∀ q, F (.x q) = 0) (oh : Reg) (bits : List ℕ) (h1 : 1 ≤ bits.length) :
    cnt F (oneHotOps oh bits) = fA * (2 ^ bits.length - 2) := by
  cases bits with
  | nil => simp at h1
  | cons b₀ rest =>
    have e3 : cnt F [NOp.cx b₀ (ohQ oh 1 0), NOp.x (ohQ oh 1 0), NOp.cx b₀ (ohQ oh 1 1)] = 0 := by
      simp [hC, hX]
    have inner : ∀ d', cnt F ((List.range (2 ^ (d' + 1))).flatMap fun i =>
        [NOp.and (ohQ oh (d' + 1) i) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * i + 1)) true true,
          NOp.cx (ohQ oh (d' + 1) i) (ohQ oh (d' + 2) (2 * i)),
          NOp.cx (ohQ oh (d' + 2) (2 * i + 1)) (ohQ oh (d' + 2) (2 * i))]) = fA * (2 * 2 ^ d') := by
      intro d'
      rw [cnt_flatMap]
      simp only [cnt_cons, cnt_nil, hA, hC, add_zero, sum_range_const, pow_succ]
      ring
    rw [oneHotOps, cnt_append, e3, cnt_flatMap, List.map_congr_left (fun d' _ => inner d'), List.length_cons,
      sum_range_two_pow, zero_add]

theorem tcost_oneHotUndo (oh : Reg) (bits : List ℕ) : NProg.tcost (oneHotUndo oh bits) = 0 := by
  cases bits with
  | nil => rfl
  | cons b₀ rest =>
    rw [tcost_eq_cnt, oneHotUndo, cnt_map, List.map_reverse, List.sum_reverse, ← cnt_map]
    simp only [oneHotOps, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, cnt_append, cnt_cons,
      cnt_nil, cnt_flatMap, NOp.inv, NOp.tcost]
    simp

theorem tcost_eraseLeaf (oh : Reg) (u o ℓ : ℕ) (B : ℕ → ℕ) (h c : ℕ) :
    NProg.tcost (eraseLeaf oh u o ℓ B h c) = 0 := by
  simp [eraseLeaf, tcost_eq_cnt, cnt_map, NOp.tcost]

/-- **T of the native erase** = IF's `eraseT`. -/
theorem tcost_eraseN (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (hc : 2 ≤ A.width)
    (hanc : A.width - A.width / 2 ≤ anc.width + 1) :
    NProg.tcost (eraseN A bank oh anc B o) = TCount.eraseT A.width := by
  have hlo : (loBits A).length = A.width / 2 := by
    simp [loBits, Reg.width]; omega
  have hhi : (hiBits A).length = A.width - A.width / 2 := by simp [hiBits, Reg.width]
  rw [eraseN, NProg.tcost_append, NProg.tcost_append, NProg.tcost_append, NProg.tcost_append,
    tcost_oneHotUndo,
    tcost_unaryIter _ (fun l c => tcost_eraseLeaf _ _ _ _ _ l c) _ _ (by rw [hhi]; omega)
      (by rw [hhi]; simpa [Reg.width] using hanc)]
  have e1 : NProg.tcost (oneHotOps oh (loBits A)) = 4 * (2 ^ (A.width / 2) - 2) := by
    rw [tcost_eq_cnt, cnt_oneHotOps NOp.tcost 4 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) oh
      (loBits A) (by rw [hlo]; omega), hlo]
  rw [e1, hhi]
  have e0 : NProg.tcost (bank.qubits.map NOp.h) = 0 := by simp [tcost_eq_cnt, cnt_map, NOp.tcost]
  have e0' : NProg.tcost (bank.qubits.map NOp.meas) = 0 := by simp [tcost_eq_cnt, cnt_map, NOp.tcost]
  rw [e0, e0', TCount.eraseT, show (A.width + 1) / 2 = A.width - A.width / 2 by omega]
  have : 2 ≤ 2 ^ (A.width / 2) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (A.width / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ≤ 2 ^ (A.width - A.width / 2) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (A.width - A.width / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## Arithmetic -/

theorem cnt_addN (F : NOp → ℕ) (fA fD : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA)
    (hD : ∀ c q t v₁ v₂, F (.andAdj c q t v₁ v₂) = fD) (hC : ∀ c t, F (.cx c t) = 0) (a b c : List ℕ) :
    cnt F (addN a b c) = (fA + fD) * (b.length - 1) := by
  unfold addN
  dsimp only
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1, hC]
  · simp only [cnt_append, cnt_cons, cnt_nil, cnt_flatMap, hA, hD, hC, List.map_reverse, List.sum_reverse,
      add_zero, zero_add, sum_range_const]
    have : 2 ≤ b.length := by omega
    obtain ⟨w, hw⟩ : ∃ w, b.length = w + 2 := ⟨b.length - 2, by omega⟩
    rw [hw]; simp only [Nat.add_sub_cancel, show w + 2 - 1 = w + 1 by omega]; ring

theorem tcost_addN (a b c : List ℕ) : NProg.tcost (addN a b c) = 4 * (b.length - 1) := by
  rw [tcost_eq_cnt, cnt_addN NOp.tcost 4 0 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)]

theorem tcost_adj_addN (a b c : List ℕ) : NProg.tcost (NProg.adj (addN a b c)) = 4 * (b.length - 1) := by
  rw [tcost_adj, cnt_addN NOp.nAdj 0 1 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl),
    cnt_addN NOp.rotT 0 0 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)]
  ring

theorem tcost_ltConstN (xs : List ℕ) (N tgt eq : ℕ) (an : List ℕ) (hN : N < 2 ^ xs.length) :
    NProg.tcost (ltConstN xs N tgt eq an) = 4 * xs.length := by
  unfold ltConstN
  rw [ite_eq_right (by omega)]
  simp only [tcost_eq_cnt, cnt_append, cnt_cons, cnt_nil, cnt_flatMap, cnt_reverse]
  have hf : ∀ (q a : ℕ) (bit : Bool), cnt NOp.tcost (ltFwd tgt eq q a bit) = 4 := by
    intro q a bit; cases bit <;> rfl
  have hd : ∀ (q a : ℕ) (bit : Bool), cnt NOp.tcost (ltAdj eq q a bit) = 0 := by
    intro q a bit; cases bit <;> rfl
  simp only [hf, hd, sum_range_const, NOp.tcost]
  ring

theorem tcost_loadK (c : ℕ) (R : List ℕ) (k : ℕ) : NProg.tcost (loadK c R k) = 0 := by
  simp [loadK, tcost_eq_cnt, cnt_map, NOp.tcost]

/-- **T of IF's native U3** = `u3T n` (`4(2n + 1)`). -/
theorem tcost_u3N (n N : ℕ) (dc : List ℕ) (flag : ℕ) (H : List ℕ) (hdc : dc.length = n + 1)
    (hN : N < 2 ^ (n + 1)) : NProg.tcost (u3N n N dc flag H) = TCount.u3T n := by
  unfold u3N
  simp only [NProg.tcost_append, tcost_ltConstN dc N flag _ _ (by rw [hdc]; exact hN), tcost_loadK,
    tcost_addN, hdc, TCount.u3T]
  simp [NProg.tcost, NOp.tcost]
  ring

end Shor.VE2.Native
