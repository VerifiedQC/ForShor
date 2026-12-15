import ForShor.Extensions.VE2.NativeLookup
import ForShor.Extensions.VE2.LoweredCountsT
import ForShor.Extensions.VE2.LoweredPureOps

set_option warningAsError true

/-!
# Low-bit-first select-swap lookup

`blocked_lookup.2026-10-09T092000Z.py:22–26,41–48,68–92`. Word numbers are IF's;
within a word, `qAt` numbers from the LSB. Pack the bank for Lean's register and
erase conventions, so word zero occupies the least significant W bits.
-/

open Shor Shor.W1 Shor.VE2.QROAM

namespace Shor.VE2.Native.IFLookup

structure Pair where
  bit : ℕ
  left : ℕ

def Pair.right (p : Pair) := p.left + 2 ^ p.bit

/-- The first `n` pairs at bit `i`, with step twice the swap distance. -/
def level (i n : ℕ) : List Pair :=
  (List.range n).map fun j => ⟨i, j * 2 ^ (i + 1)⟩

def schedule (k : ℕ) : List Pair :=
  (List.range k).flatMap fun i => level i (2 ^ (k - (i + 1)))

def step (vl : ℕ) (c : ℕ → ℕ) (p : Pair) (x : ℕ) : ℕ :=
  if vl.testBit p.bit then
    if x = p.left then c p.right else if x = p.right then c p.left else c x
  else c x

def perm (k vl : ℕ) : ℕ → ℕ := (schedule k).foldl (step vl) id

def junk (k W : ℕ) (T : ℕ → ℕ) (vh vl : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 ^ k), T (vh * 2 ^ k + perm k vl j) * 2 ^ (j * W)

def B (k W : ℕ) (T : ℕ → ℕ) (v : ℕ) := junk k W T (v / 2 ^ k) (v % 2 ^ k)

theorem bounds {k : ℕ} {p : Pair} (h : p ∈ schedule k) :
    p.bit < k ∧ p.left < p.right ∧ p.right < 2 ^ k := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hi hj
  have e := Nat.mul_le_mul_right (2 ^ (i + 1)) hj
  rw [← pow_add, Nat.sub_add_cancel hi, Nat.succ_mul, pow_succ] at e
  simp only [Pair.right]
  have : 0 < 2 ^ i := by positivity
  rw [pow_succ]
  exact ⟨hi, by omega, by omega⟩

private theorem level_succ (i n : ℕ) :
    level i (n + 1) = level i n ++ [⟨i, n * 2 ^ (i + 1)⟩] := by
  simp [level, List.range_succ]

private theorem untouched (vl i n : ℕ) (c : ℕ → ℕ) (x : ℕ) (hx : n * 2 ^ (i + 1) ≤ x) :
    (level i n).foldl (step vl) c x = c x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [level_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Nat.succ_mul, pow_succ] at hx
    have : 0 < 2 ^ i := by positivity
    have h : n * 2 ^ (i + 1) + 2 ^ i < x := by rw [pow_succ]; omega
    simp [step, Pair.right, show x ≠ n * 2 ^ (i + 1) by omega,
      show x ≠ n * 2 ^ (i + 1) + 2 ^ i by omega, ih (by omega)]

/-- Every pair reads the original two words, independently of the other pairs. -/
theorem pair_action (vl i n : ℕ) (c : ℕ → ℕ) (j : ℕ) (hj : j < n) :
    let x := j * 2 ^ (i + 1)
    let y := x + 2 ^ i
    let d := (level i n).foldl (step vl) c
    d x = (if vl.testBit i then c y else c x) ∧ d y = (if vl.testBit i then c x else c y) := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    rw [level_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have : 0 < 2 ^ i := by positivity
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · simp [step, Pair.right, untouched vl i j c _ le_rfl,
        untouched vl i j c _ (Nat.le_add_right _ (2 ^ i))]
    · have hlt : j * 2 ^ (i + 1) + 2 ^ i < n * 2 ^ (i + 1) := by
        have hmul := Nat.mul_le_mul_right (2 ^ (i + 1)) h
        rw [Nat.succ_mul, pow_succ] at hmul
        rw [pow_succ]; omega
      obtain ⟨hl, hr⟩ := ih h
      simp only [step, Pair.right]
      constructor <;> split_ifs <;> first | omega | grind

/-- At depth m the first slot in each block of size 2^m holds the selected suffix. -/
private theorem front (k vl m : ℕ) (hm : m ≤ k) (j : ℕ) (hj : j < 2 ^ (k - m)) :
    ((List.range m).flatMap fun i => level i (2 ^ (k - (i + 1)))).foldl (step vl) id
      (j * 2 ^ m) = j * 2 ^ m + vl % 2 ^ m := by
  induction m generalizing j with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
      (pair_action vl m _ _ j hj).1, Nat.mod_pow_succ]
    have bound : j * 2 + 1 < 2 ^ (k - m) := by
      rw [show k - m = k - (m + 1) + 1 by omega, pow_succ]; omega
    rw [pow_succ, show j * (2 ^ m * 2) = j * 2 * 2 ^ m by ring,
      ← Nat.succ_mul, ih (by omega) _ bound, ih (by omega) _ (by omega), Nat.succ_mul]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · next h => simp at h; rw [h]; ring
    · next h => simp at h; rw [show vl / 2 ^ m % 2 = 0 by omega]; ring

theorem perm_zero (k vl : ℕ) : perm k vl 0 = vl % 2 ^ k := by
  simpa [perm, schedule] using front k vl k le_rfl 0 (by simp)

theorem B_lt (k W : ℕ) (T : ℕ → ℕ) (hT : ∀ v, T v < 2 ^ W) (v : ℕ) :
    B k W T v < 2 ^ (2 ^ k * W) :=
  sf_digit_lt W (fun j => T (v / 2 ^ k * 2 ^ k + perm k (v % 2 ^ k) j)) _ (fun _ _ => hT _)

theorem B_word0 (k W : ℕ) (T : ℕ → ℕ) (hT : ∀ v, T v < 2 ^ W) (v : ℕ) :
    B k W T v % 2 ^ W = T v := by
  let f := fun j => T (v / 2 ^ k * 2 ^ k + perm k (v % 2 ^ k) j) * 2 ^ (j * W)
  have h0 : f 0 = T v := by simp [f, perm_zero, Nat.div_add_mod, Nat.mul_comm (v / 2 ^ k)]
  change (∑ j ∈ Finset.range (2 ^ k), f j) % 2 ^ W = _
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [hn, Finset.sum_range_succ', h0, Nat.add_mod]
  have hd : 2 ^ W ∣ ∑ j ∈ Finset.range n, f (j + 1) := by
    apply Finset.dvd_sum
    intro j _
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (show W ≤ (j + 1) * W by nlinarith)) _
  rw [Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hT v)]

theorem same_word0 (k W : ℕ) (T : ℕ → ℕ) (hT : ∀ v, T v < 2 ^ W) (v : ℕ) :
    B k W T v % 2 ^ W = bankJunk k W T v % 2 ^ W := by
  rw [B_word0 k W T hT, bankJunk, sf_qroamWord0 _ _ _ _ _ (Nat.mod_lt _ (by positivity)) hT,
    Nat.mul_comm, Nat.div_add_mod]

/-! ## Address 1: all adjacent pairs versus just the first pair -/

private theorem one_off (i : ℕ) (hi : 0 < i) : (1 : ℕ).testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hi.ne')

private theorem one_prefix (k m : ℕ) :
    ((List.range (m + 1)).flatMap fun i => level i (2 ^ (k - (i + 1)))).foldl (step 1) id =
      (level 0 (2 ^ (k - 1))).foldl (step 1) id := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append, ih]
    generalize 2 ^ (k - (m + 1 + 1)) = n
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [level_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hn]
      funext x
      simp [step, one_off _ (Nat.succ_pos m)]

theorem address_one (k j : ℕ) (hk : 0 < k) (hj : j < 2 ^ (k - 1)) :
    perm k 1 (j * 2) = j * 2 + 1 ∧ perm k 1 (j * 2 + 1) = j * 2 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold perm schedule
    rw [one_prefix]
    simpa using pair_action 1 0 _ id j hj

private theorem old_one (m : ℕ) : permOf (m + 1) 1 = swapContent 0 true id := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold permOf at *
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, one_off _ (Nat.succ_pos m)]
    rw [show swapContent (m + 1) false id = id by funext p; simp [swapContent]]
    exact ih

theorem different_sources (k : ℕ) (hk : 2 ≤ k) : perm k 1 2 = 3 ∧ permOf k 1 2 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [old_one]
  exact ⟨(address_one _ 1 (by omega) (Nat.one_lt_two_pow (by omega))).1, rfl⟩

/-- Word 2 distinguishes the raw bank whenever the two source words differ. -/
theorem different_junk (k W : ℕ) (T : ℕ → ℕ) (hk : 2 ≤ k) (hT : ∀ v, T v < 2 ^ W)
    (hne : T 3 ≠ T 2) : B k W T 1 ≠ bankJunk k W T 1 := by
  have hs : 2 < 2 ^ k := lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  intro h
  unfold B bankJunk junk qroamJunk at h
  rw [Nat.div_eq_of_lt (show 1 < 2 ^ k by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega),
    zero_mul] at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · have he := congrArg (fun x : ℕ => x.testBit (2 * W + i)) h
    rw [sf_digit_testBit W _ _ (fun _ _ => hT _) 2 hs i hi,
      sf_digit_testBit W _ _ (fun _ _ => hT _) 2 hs i hi] at he
    simpa [different_sources k hk] using he
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hT _) hb),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hT _) hb)]

theorem schedule_length (k : ℕ) : (schedule k).length = 2 ^ k - 1 := by
  have aux : ∀ m ≤ k, ((List.range m).flatMap fun i => level i (2 ^ (k - (i + 1)))).length +
      2 ^ (k - m) = 2 ^ k := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih (by omega)
      rw [show k - m = k - (m + 1) + 1 by omega, pow_succ] at h
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      simp only [level, List.length_map, List.length_range] at h ⊢
      omega
  have h := aux k le_rfl
  rw [Nat.sub_self, pow_zero] at h
  unfold schedule
  omega

/-! ## Native execution on the supplied registers -/

def swaps (lo bank : Reg) (W t : ℕ) : NProg :=
  (schedule lo.width).flatMap fun p =>
    cswapRegN (Lookup.qAt lo p.bit) (word bank W p.left) (word bank W p.right) t

def lookup (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) : NProg :=
  selectN Ahi bank anc (2 ^ Alo.width) W T ++ swaps Alo bank W (Lookup.qAt anc 0)

theorem lookup_pure (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) :
    NProg.Pure (lookup Ahi Alo bank anc W T) := by
  unfold lookup selectN swaps cswapRegN cswapN
  refine pure_append (pure_unaryIter (fanout bank (bankTable (2 ^ Alo.width) W T))
    (fun l c => by unfold fanout; exact pure_map fun _ _ => trivial) _ _) ?_
  exact pure_flatMap fun _ _ => pure_flatMap fun _ _ => pure_list (by simp [NOp.Pure])

section Basis
variable {Basis : Type} [RegEncoding Basis]

def doPair (lo bank : Reg) (W : ℕ) (s : Basis) (p : Pair) : Basis :=
  sf_cswapB (Lookup.qAt lo p.bit) (word bank W p.left) (word bank W p.right) s

def net (lo bank : Reg) (W : ℕ) (s : Basis) :=
  (schedule lo.width).foldl (doPair lo bank W) s

theorem net_inv (lo bank : Reg) (W : ℕ) (hw : bank.width = 2 ^ lo.width * W)
    (hd : lo.qubits.Disjoint bank.qubits) (f : ℕ → ℕ) (b s : Basis)
    (hf : sf_Frame bank b s) (hi : sf_BankInv bank W (2 ^ lo.width) f s id) :
    sf_BankInv bank W (2 ^ lo.width) f (net lo bank W s) (perm lo.width (RegEncoding.toNat lo b)) ∧
      sf_Frame bank b (net lo bank W s) := by
  have run (l : List Pair) (hl : l ⊆ schedule lo.width) (u : Basis) (c : ℕ → ℕ)
      (hF : sf_Frame bank b u) (hI : sf_BankInv bank W (2 ^ lo.width) f u c) :
      sf_BankInv bank W (2 ^ lo.width) f (l.foldl (doPair lo bank W) u)
        (l.foldl (step (RegEncoding.toNat lo b)) c) ∧ sf_Frame bank b (l.foldl (doPair lo bank W) u) := by
    induction l generalizing u c with
    | nil => exact ⟨hI, hF⟩
    | cons p l ih =>
      obtain ⟨hb, hlr, hr⟩ := bounds (hl List.mem_cons_self)
      have hc : Lookup.qAt lo p.bit ∉ bank.qubits := fun h => hd (Lookup.qAt_mem lo hb) h
      obtain ⟨hi', hf'⟩ := sf_wordSwap bank W _ hw f b u c (hlr.trans hr) hr hlr.ne hc hF hI
      rw [Lookup.bit_qAt lo b hb] at hi'
      exact ih (fun _ h => hl (List.mem_cons_of_mem _ h)) _ _ hf' hi'
  exact run _ (List.Subset.refl _) s id hf hi

end Basis

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem swaps_ev (lo bank : Reg) (W t : ℕ) (hd : lo.qubits.Disjoint bank.qubits)
    (hA : t ∉ lo.qubits) (hB : t ∉ bank.qubits) (hbw : bank.width = 2 ^ lo.width * W)
    (s : qs.Basis) (ht : RegEncoding.bit t s = false) :
    sf_Ev (swaps lo bank W t) s (net lo bank W s) := by
  unfold swaps net
  refine sf_Ev_flatMap_foldl (inv := fun s => RegEncoding.bit t s = false) _ _
    (fun p s => doPair lo bank W s p) s ?_ ht
  intro p hp u hu
  obtain ⟨hi, hl, hr⟩ := bounds hp
  let a := word bank W p.left
  let b := word bank W p.right
  let c := Lookup.qAt lo p.bit
  have hc : c ∈ lo.qubits := Lookup.qAt_mem lo hi
  have hcb : c ∉ bank.qubits := fun h => hd hc h
  have hct : c ≠ t := fun h => hA (h ▸ hc)
  have hab := sf_word_disjoint bank W _ hbw (hl.trans hr) hr hl.ne
  have hw : a.width = b.width := (sf_word_width bank W _ hbw (hl.trans hr)).trans
    (sf_word_width bank W _ hbw hr).symm
  let act := fun x (v : qs.Basis) => sf_fredB c (Lookup.qAt a x) (Lookup.qAt b x) v
  have one (x : ℕ) (hx : x ∈ List.range a.width) (v : qs.Basis) (hv : RegEncoding.bit t v = false) :
      sf_Ev (cswapN c (Lookup.qAt a x) (Lookup.qAt b x) t) v (act x v) ∧ RegEncoding.bit t (act x v) = false := by
    have ha := Lookup.qAt_mem a (List.mem_range.mp hx)
    have hb := Lookup.qAt_mem b (hw ▸ List.mem_range.mp hx)
    have ma := sf_word_mem bank W p.left ha
    have mb := sf_word_mem bank W p.right hb
    exact sf_cswapN_ev c (Lookup.qAt a x) (Lookup.qAt b x) t
      (fun h => hcb (by rw [h]; exact ma)) (fun h => hcb (by rw [h]; exact mb)) hct
      (fun h => hab ha (by rw [h]; exact hb)) (fun h => hB (h ▸ ma)) (fun h => hB (h ▸ mb)) v hv
  exact ⟨sf_Ev_flatMap_foldl (List.range a.width) (fun x => cswapN c (Lookup.qAt a x) (Lookup.qAt b x) t)
    act (fun v => RegEncoding.bit t v = false) u one hu,
    sf_foldl_inv (List.range a.width) act (fun v => RegEncoding.bit t v = false)
      (fun x hx v hv => (one x hx v hv).2) u hu⟩

/-- The full bank is written, so all wires outside it, in particular the helper, are restored.
`sf_Ev` pairs the equality of kets with `AndOK` for this exact native program. -/
theorem lookup_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ)
    (_hAA : Ahi.qubits.Disjoint Alo.qubits) (hAB : Ahi.qubits.Disjoint bank.qubits)
    (hAanc : Ahi.qubits.Disjoint anc.qubits) (hAloB : Alo.qubits.Disjoint bank.qubits)
    (hAloanc : Alo.qubits.Disjoint anc.qubits) (hBanc : bank.qubits.Disjoint anc.qubits)
    (hbw : bank.width = 2 ^ Alo.width * W) (hw : Ahi.width = anc.width + 1) (hanc1 : 1 ≤ anc.width)
    (hT : ∀ v, T v < 2 ^ W) (b : qs.Basis) (hbank : RegEncoding.toNat bank b = 0)
    (hanc : RegEncoding.toNat anc b = 0) :
    sf_Ev (lookup Ahi Alo bank anc W T) b (RegEncoding.writeNat bank
      (junk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)) b) := by
  let k := Alo.width
  let vh := RegEncoding.toNat Ahi b
  let vl := RegEncoding.toNat Alo b
  let f := fun j => T (vh * 2 ^ k + j)
  have hlt (a : ℕ) : bankTable (2 ^ k) W T a < ASize bank := by
    rw [ASize, regSize, hbw]
    exact sf_digit_lt W (fun j => T (a * 2 ^ k + j)) _ (fun _ _ => hT _)
  let u := Lookup.xorWrite bank (bankTable (2 ^ k) W T vh) b
  have hsel : sf_Ev (selectN Ahi bank anc (2 ^ k) W T) b u :=
    sf_C1 qs Ahi bank anc _ hAB hAanc hBanc hw (fun a _ => hlt a) b hanc
  have hf : sf_Frame bank b u := fun _ hp => Lookup.bit_xorWrite_out bank _ b hp
  have hi : sf_BankInv bank W (2 ^ k) f u id := by
    intro j hj x hx
    rw [Lookup.bit_qAt bank _ (sf_bank_qAt_lt bank W _ hbw hj hx)]
    unfold u
    rw [Lookup.toNat_xorWrite_of_zero bank (hlt _) hbank]
    exact sf_digit_testBit W f _ (fun _ _ => hT _) j hj x hx
  have ha := Lookup.qAt_mem anc (show 0 < anc.width from hanc1)
  have ht : Lookup.qAt anc 0 ∉ bank.qubits := fun h => hBanc h ha
  have ht0 : RegEncoding.bit (Lookup.qAt anc 0) u = false := by
    rw [hf _ ht, Lookup.bit_qAt anc b hanc1, hanc]; simp
  have ev := sf_Ev_append hsel (swaps_ev Alo bank W _ hAloB (fun h => hAloanc h ha) ht hbw u ht0)
  obtain ⟨hI, hF⟩ := net_inv Alo bank W hbw hAloB f b u hf hi
  let g := fun j => f (perm k vl j)
  have hJ : junk k W T vh vl < ASize bank := by
    rw [ASize, regSize, hbw]
    exact sf_digit_lt W g _ (fun _ _ => hT _)
  have he : net Alo bank W u = RegEncoding.writeNat bank (junk k W T vh vl) b := by
    apply RegEncoding.basis_ext
    intro x
    by_cases h : x ∈ bank.qubits
    · obtain ⟨j, hj, i, hi, rfl⟩ := (sf_bank_mem_iff bank W _ hbw _).mp h
      rw [hI j hj i hi, Lookup.bit_qAt bank _ (sf_bank_qAt_lt bank W _ hbw hj hi),
        RegEncoding.toNat_writeNat_of_lt _ _ _ hJ]
      exact (sf_digit_testBit W g _ (fun _ _ => hT _) j hj i hi).symm
    · rw [hF x h, RegEncoding.bit_writeNat_out _ _ _ _ h]
  rw [he] at ev
  exact ev

end Shor.VE2.Native.IFLookup

#print axioms Shor.VE2.Native.IFLookup.same_word0
#print axioms Shor.VE2.Native.IFLookup.different_junk
#print axioms Shor.VE2.Native.IFLookup.lookup_ket
