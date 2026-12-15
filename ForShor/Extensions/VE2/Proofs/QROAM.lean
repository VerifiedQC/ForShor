/-
Provenance (VE-P5 promotion). `sf_runs/VE-P5/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2a`
at 5be614020; check-final PASS, every target kernel-checked, axioms [propext, Classical.choice, Quot.sound]; sf-judge
and the sonnet/opus reference judges faithful; transcript clean). Claims: QroamKet ket law, PermZero, QroamWord0. Verbatim except: reference-name
aliases in `Shor.VE2.Reference` (`packages/VE-P5/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks
appended.
-/
import ForShor.Extensions.VE2.QROAM

open Shor Shor.W1

namespace Shor.VE2.QROAM

/-! ### Auxiliary basis-level definitions (N6, N9) -/

section Aux
variable {Basis : Type} [RegEncoding Basis]

/-- Basis action of `fredkin c a b`. -/
def sf_fredB (c a b : ℕ) (s : Basis) : Basis :=
  cnotBasis b a (toffoliBasis c a b (cnotBasis b a s))

def sf_cswapB (c : ℕ) (R1 R2 : Reg) (s : Basis) : Basis :=
  (List.range R1.width).foldl (fun s t => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s) s

def sf_levelB (Alo bank : Reg) (W i : ℕ) (s : Basis) : Basis :=
  (List.range (2 ^ i)).foldl
    (fun s j => sf_cswapB (Lookup.qAt Alo i) (word bank W j) (word bank W (j + 2 ^ i)) s) s

def sf_netB (Alo bank : Reg) (W : ℕ) (s : Basis) : Basis :=
  (List.range Alo.width).reverse.foldl (fun s i => sf_levelB Alo bank W i s) s

/-- Bit-level description of the bank: word `j` holds content index `c j` of table `f`. -/
def sf_BankInv (bank : Reg) (W K : ℕ) (f : ℕ → ℕ) (s : Basis) (c : ℕ → ℕ) : Prop :=
  ∀ j < K, ∀ t < W, RegEncoding.bit (Lookup.qAt bank (j * W + t)) s = (f (c j)).testBit t

/-- Frame: all non-bank qubits agree with the initial state `b`. -/
def sf_Frame (bank : Reg) (b s : Basis) : Prop :=
  ∀ p, p ∉ bank.qubits → RegEncoding.bit p s = RegEncoding.bit p b

end Aux

/-! ### N1-N3 : C1, C3 -/

theorem sf_foldl_zero (vl : ℕ) :
    ∀ (m : ℕ) (c : ℕ → ℕ),
      ((List.range m).reverse).foldl (fun c i => swapContent i (vl.testBit i) c) c 0
        = c (vl % 2 ^ m) := by
  intro m
  induction m with
  | zero => intro c; simp [Nat.mod_one]
  | succ m ih =>
    intro c
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih]
    have hlt : vl % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hmod : vl % 2 ^ (m + 1) = vl % 2 ^ m + 2 ^ m * (vl / 2 ^ m % 2) := by
      rw [Nat.mod_pow_succ]
    unfold swapContent
    by_cases hb : vl.testBit m = true
    · have h1 : vl / 2 ^ m % 2 = 1 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hb
        simpa using hb
      have hp : vl % 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
      rw [hmod, h1]
      simp [hb, hlt, hp, add_comm]
    · have h1 : vl / 2 ^ m % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hb
        simp at hb
        omega
      rw [hmod, h1]
      simp [hb]


theorem sf_permOf_zero_gen (n : ℕ) (c : ℕ → ℕ) (vl : ℕ) :
    ((List.range n).reverse.foldl (fun c i => swapContent i (vl.testBit i) c) c) 0 = c (vl % 2 ^ n) :=
  sf_foldl_zero vl n c

theorem sf_permZero : PermZero := by
  intro k vl h
  unfold permOf
  rw [sf_foldl_zero]
  simp [Nat.mod_eq_of_lt h]


theorem sf_qroamWord0 : QroamWord0 := by
  intro k W T vh vl hvl hT
  unfold qroamJunk
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [hn]
  rw [Finset.sum_range_succ', Nat.add_mod]
  have hdiv : (∑ j ∈ Finset.range n, T (vh * (n + 1) + permOf k vl (j + 1)) * 2 ^ ((j + 1) * W)) % 2 ^ W = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro j _
    apply Dvd.dvd.mul_left
    exact pow_dvd_pow 2 (by nlinarith)
  rw [hdiv, sf_permZero k vl hvl]
  simp only [zero_mul, pow_zero, mul_one, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (hT _)


/-! ### N4 digit sums -/

theorem sf_digit_lt (W : ℕ) (x : ℕ → ℕ) (K : ℕ) (hx : ∀ j < K, x j < 2 ^ W) :
    ∑ j ∈ Finset.range K, x j * 2 ^ (j * W) < 2 ^ (K * W) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := ih (fun j hj => hx j (by omega))
    have h2 := hx K (by omega)
    rw [Finset.sum_range_succ]
    have e : 2 ^ ((K+1) * W) = 2 ^ (K * W) * 2 ^ W := by rw [← pow_add]; congr 1; ring
    rw [e]
    have h3 : x K + 1 ≤ 2 ^ W := h2
    have h4 : 2 ^ (K*W) * (x K + 1) ≤ 2 ^ (K*W) * 2 ^ W := Nat.mul_le_mul_left _ h3
    nlinarith


theorem sf_digit_testBit (W : ℕ) (x : ℕ → ℕ) (K : ℕ) (hx : ∀ j < K, x j < 2 ^ W)
    (j : ℕ) (hj : j < K) (t : ℕ) (ht : t < W) :
    (∑ j' ∈ Finset.range K, x j' * 2 ^ (j' * W)).testBit (j * W + t) = (x j).testBit t := by
  induction K with
  | zero => omega
  | succ K ih =>
    have h1 := sf_digit_lt W x K (fun j hj => hx j (by omega))
    rw [Finset.sum_range_succ, add_comm, mul_comm (x K)]
    rw [Nat.testBit_two_pow_mul_add _ h1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · have : j * W + t < K * W := by
        have : (j+1) * W ≤ K * W := Nat.mul_le_mul_right _ h
        nlinarith
      rw [ite_eq_left this]
      exact ih (fun j hj => hx j (by omega)) h
    · subst h
      have : ¬ (j * W + t < j * W) := by omega
      rw [ite_eq_right this]
      congr 1
      omega


/-! ### N5 word geometry (`hbw : bank.width = K * W`) -/

theorem sf_word_width (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) {j : ℕ} (hj : j < K) :
    (word bank W j).width = W := by
  have : (j+1) * W ≤ K * W := Nat.mul_le_mul_right _ hj
  simp only [word, Reg.width, Reg.take, Reg.drop, List.length_take, List.length_drop] 
  simp only [Reg.width] at hbw
  rw [hbw]
  have e := Nat.succ_mul j W
  apply Nat.min_eq_left
  apply Nat.le_sub_of_add_le
  rw [Nat.add_comm]
  nlinarith


theorem sf_word_qAt (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) {j : ℕ} (hj : j < K)
    {t : ℕ} (ht : t < W) : Lookup.qAt (word bank W j) t = Lookup.qAt bank (j * W + t) := by
  have : (j+1) * W ≤ K * W := Nat.mul_le_mul_right _ hj
  have hl : j * W + t < bank.qubits.length := by
    simp only [Reg.width] at hbw
    rw [hbw]; nlinarith [Nat.succ_mul j W]
  simp only [Lookup.qAt, word, Reg.take, Reg.drop, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt ht, List.getElem?_drop, List.getElem?_eq_getElem hl]


theorem sf_word_mem (bank : Reg) (W j : ℕ) {p : ℕ} (hp : p ∈ (word bank W j).qubits) :
    p ∈ bank.qubits := by
  simp only [word, Reg.take, Reg.drop] at hp
  exact List.mem_of_mem_drop (List.mem_of_mem_take hp)


theorem sf_word_disjoint (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) {j j' : ℕ}
    (hj : j < K) (hj' : j' < K) (hne : j ≠ j') :
    (word bank W j).qubits.Disjoint (word bank W j').qubits := by
  intro p hp hp'
  obtain ⟨t, ht, rfl⟩ := (Lookup.mem_iff_qAt _).1 hp
  obtain ⟨t', ht', h⟩ := (Lookup.mem_iff_qAt _).1 hp'
  rw [sf_word_width bank W K hbw hj] at ht
  rw [sf_word_width bank W K hbw hj'] at ht'
  rw [sf_word_qAt bank W K hbw hj ht, sf_word_qAt bank W K hbw hj' ht'] at h
  have hb : ∀ {m : ℕ} {t : ℕ}, m < K → t < W → m * W + t < bank.width := by
    intro m t hm ht
    rw [hbw]
    have : (m+1) * W ≤ K * W := Nat.mul_le_mul_right _ hm
    nlinarith [Nat.succ_mul m W]
  have := Lookup.qAt_inj bank (hb hj' ht') (hb hj ht) h
  apply hne
  have hW : 0 < W := by omega
  have e1 : (j * W + t) / W = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ht]; simp
  have e2 : (j' * W + t') / W = j' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ht']; simp
  rw [← e1, ← e2, this]


theorem sf_bank_mem_iff (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) (p : ℕ) :
    p ∈ bank.qubits ↔ ∃ j < K, ∃ t < W, p = Lookup.qAt bank (j * W + t) := by
  rw [Lookup.mem_iff_qAt]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [hbw] at hm
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; simp at hm
      · exact h
    refine ⟨m / W, (Nat.div_lt_iff_lt_mul hW).2 hm, m % W, Nat.mod_lt _ hW, ?_⟩
    rw [Nat.div_add_mod' m W]
  · rintro ⟨j, hj, t, ht, rfl⟩
    refine ⟨j * W + t, ?_, rfl⟩
    rw [hbw]
    have : (j+1) * W ≤ K * W := Nat.mul_le_mul_right _ hj
    nlinarith [Nat.succ_mul j W]


/-! ### N6 evaluation of nested seqLists on kets -/

theorem sf_eval_seqList_map_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    {ι : Type} (l : List ι) (G : ι → Gate) (φ : ι → qs.Basis → qs.Basis)
    (h : ∀ x ∈ l, ∀ s, qs.eval (G x) (qs.ket s) = qs.ket (φ x s)) (s : qs.Basis) :
    qs.eval (Lookup.seqList (l.map G)) (qs.ket s) = qs.ket (l.foldl (fun s x => φ x s) s) := by
  induction l generalizing s with
  | nil => exact QSemantics.eval_id qs _
  | cons x l ih =>
    rw [List.map_cons, Lookup.seqList, QSemantics.eval_seq, h x (by simp) s,
      ih (fun y hy => h y (by simp [hy]))]
    rfl


theorem sf_eval_fredkin_ket (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] (c a b : ℕ) (s : qs.Basis) :
    qs.eval (fredkin c a b) (qs.ket s) = qs.ket (sf_fredB c a b s) := by
  unfold fredkin sf_fredB
  rw [QSemantics.eval_seq, QSemantics.eval_seq,
    ClassicalReversibleSemantics.eval_CNOT_ket, ClassicalReversibleSemantics.eval_Toffoli_ket,
    ClassicalReversibleSemantics.eval_CNOT_ket]


theorem sf_eval_cswapReg_ket (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] (c : ℕ) (R1 R2 : Reg) (s : qs.Basis) :
    qs.eval (cswapReg c R1 R2) (qs.ket s) = qs.ket (sf_cswapB c R1 R2 s) := by
  unfold cswapReg sf_cswapB
  rw [sf_eval_seqList_map_ket qs _ _ (fun t s => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s)
    (fun x _ s => sf_eval_fredkin_ket qs _ _ _ s)]


theorem sf_eval_swapLevel_ket (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] (Alo bank : Reg) (W i : ℕ) (s : qs.Basis) :
    qs.eval (swapLevel Alo bank W i) (qs.ket s) = qs.ket (sf_levelB Alo bank W i s) := by
  unfold swapLevel sf_levelB
  rw [sf_eval_seqList_map_ket qs _ _
    (fun j s => sf_cswapB (Lookup.qAt Alo i) (word bank W j) (word bank W (j + 2 ^ i)) s)
    (fun x _ s => sf_eval_cswapReg_ket qs _ _ _ s)]


theorem sf_eval_swapNet_ket (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] (Alo bank : Reg) (W : ℕ) (s : qs.Basis) :
    qs.eval (swapNet Alo bank W) (qs.ket s) = qs.ket (sf_netB Alo bank W s) := by
  unfold swapNet sf_netB
  rw [sf_eval_seqList_map_ket qs _ _ (fun i s => sf_levelB Alo bank W i s)
    (fun x _ s => sf_eval_swapLevel_ket qs _ _ _ _ s)]


/-! ### N7 Fredkin on a basis state -/

section Bits
variable {Basis : Type} [RegEncoding Basis]

theorem sf_bit_cnotBasis {c t : ℕ} (hct : c ≠ t) (p : ℕ) (s : Basis) :
    RegEncoding.bit p (cnotBasis c t s) =
      if p = t then (RegEncoding.bit t s ^^ RegEncoding.bit c s) else RegEncoding.bit p s := by
  rw [Lookup.cnotBasis_eq, ite_eq_right hct]
  by_cases h : RegEncoding.bit c s = true
  · rw [ite_eq_left h, Lookup.bit_xB]
    by_cases hp : p = t <;> simp [hp, h]
  · rw [ite_eq_right h]
    have h' : RegEncoding.bit c s = false := by simpa using h
    by_cases hp : p = t <;> simp [hp, h']


theorem sf_bit_fredB {c a b : ℕ} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (s : Basis) (p : ℕ) :
    RegEncoding.bit p (sf_fredB c a b s) =
      if p = a then (if RegEncoding.bit c s then RegEncoding.bit b s else RegEncoding.bit a s)
      else if p = b then (if RegEncoding.bit c s then RegEncoding.bit a s else RegEncoding.bit b s)
      else RegEncoding.bit p s := by
  unfold sf_fredB
  have hba : b ≠ a := Ne.symm hab
  simp only [sf_bit_cnotBasis hba, Lookup.bit_toffoliBasis hca hcb hab]
  by_cases hpa : p = a
  · subst hpa
    simp [hba, hca, hab]
    cases RegEncoding.bit p s <;> cases RegEncoding.bit b s <;> cases RegEncoding.bit c s <;> simp
  · by_cases hpb : p = b
    · subst hpb
      simp [hpa, hca]
      cases RegEncoding.bit p s <;> cases RegEncoding.bit a s <;> cases RegEncoding.bit c s <;> simp
    · simp [hpa, hpb]


/-! ### N8 register-wide controlled swap -/

theorem sf_cswapB_prefix {c : ℕ} {R1 R2 : Reg} (hd : R1.qubits.Disjoint R2.qubits)
    (hc1 : c ∉ R1.qubits) (hc2 : c ∉ R2.qubits) (hw : R1.width = R2.width)
    (s : Basis) (n : ℕ) (hn : n ≤ R1.width) :
    (∀ t < n, RegEncoding.bit (Lookup.qAt R1 t)
        ((List.range n).foldl (fun s t => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s) s) =
      if RegEncoding.bit c s then RegEncoding.bit (Lookup.qAt R2 t) s
      else RegEncoding.bit (Lookup.qAt R1 t) s) ∧
    (∀ t < n, RegEncoding.bit (Lookup.qAt R2 t)
        ((List.range n).foldl (fun s t => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s) s) =
      if RegEncoding.bit c s then RegEncoding.bit (Lookup.qAt R1 t) s
      else RegEncoding.bit (Lookup.qAt R2 t) s) ∧
    (∀ p, (∀ t < n, p ≠ Lookup.qAt R1 t ∧ p ≠ Lookup.qAt R2 t) →
      RegEncoding.bit p
        ((List.range n).foldl (fun s t => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s) s) =
        RegEncoding.bit p s) := by
  have hw2 : ∀ t, t < R1.width → t < R2.width := fun t ht => hw ▸ ht
  have h11 : ∀ {t t'}, t < R1.width → t' < R1.width → t ≠ t' →
      Lookup.qAt R1 t ≠ Lookup.qAt R1 t' := fun ht ht' hne h =>
    hne (Lookup.qAt_inj R1 ht ht' h)
  have h22 : ∀ {t t'}, t < R1.width → t' < R1.width → t ≠ t' →
      Lookup.qAt R2 t ≠ Lookup.qAt R2 t' := fun ht ht' hne h =>
    hne (Lookup.qAt_inj R2 (hw2 _ ht) (hw2 _ ht') h)
  have h12 : ∀ {t t'}, t < R1.width → t' < R1.width →
      Lookup.qAt R1 t ≠ Lookup.qAt R2 t' := fun ht ht' h =>
    hd (Lookup.qAt_mem R1 ht) (h ▸ Lookup.qAt_mem R2 (hw2 _ ht'))
  have hc1' : ∀ {t}, t < R1.width → c ≠ Lookup.qAt R1 t := fun ht h =>
    hc1 (h ▸ Lookup.qAt_mem R1 ht)
  have hc2' : ∀ {t}, t < R1.width → c ≠ Lookup.qAt R2 t := fun ht h =>
    hc2 (h ▸ Lookup.qAt_mem R2 (hw2 _ ht))
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hA, hB, hC⟩ := ih (by omega)
    have hn' : n < R1.width := by omega
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set u := (List.range n).foldl
      (fun s t => sf_fredB c (Lookup.qAt R1 t) (Lookup.qAt R2 t) s) s with hu
    have hcu : RegEncoding.bit c u = RegEncoding.bit c s :=
      hC c (fun t ht => ⟨hc1' (by omega), hc2' (by omega)⟩)
    have hbn : RegEncoding.bit (Lookup.qAt R2 n) u = RegEncoding.bit (Lookup.qAt R2 n) s :=
      hC _ (fun t ht => ⟨(h12 (by omega) hn').symm, h22 hn' (by omega) (by omega)⟩)
    have han : RegEncoding.bit (Lookup.qAt R1 n) u = RegEncoding.bit (Lookup.qAt R1 n) s :=
      hC _ (fun t ht => ⟨h11 hn' (by omega) (by omega), h12 hn' (by omega)⟩)
    have hab : Lookup.qAt R1 n ≠ Lookup.qAt R2 n := h12 hn' hn'
    have key := fun p => sf_bit_fredB (hc1' hn') (hc2' hn') hab u p
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [key]
      by_cases htn : t = n
      · subst htn
        simp [hcu, hbn, han]
      · have ht' : t < n := by omega
        rw [ite_eq_right (h11 (by omega) hn' htn), ite_eq_right (h12 (by omega) hn')]
        exact hA t ht'
    · intro t ht
      rw [key]
      by_cases htn : t = n
      · subst htn
        simp [hcu, hbn, han, (h12 hn' hn').symm]
      · have ht' : t < n := by omega
        rw [ite_eq_right (fun h => h12 hn' (by omega) h.symm),
          ite_eq_right (h22 (by omega) hn' htn)]
        exact hB t ht'
    · intro p hp
      rw [key]
      have hpa : p ≠ Lookup.qAt R1 n := (hp n (by omega)).1
      have hpb : p ≠ Lookup.qAt R2 n := (hp n (by omega)).2
      rw [ite_eq_right hpa, ite_eq_right hpb]
      exact hC p (fun t ht => hp t (by omega))


theorem sf_cswapB_R1 {c : ℕ} {R1 R2 : Reg} (hd : R1.qubits.Disjoint R2.qubits)
    (hc1 : c ∉ R1.qubits) (hc2 : c ∉ R2.qubits) (hw : R1.width = R2.width)
    (s : Basis) {t : ℕ} (ht : t < R1.width) :
    RegEncoding.bit (Lookup.qAt R1 t) (sf_cswapB c R1 R2 s) =
      if RegEncoding.bit c s then RegEncoding.bit (Lookup.qAt R2 t) s
      else RegEncoding.bit (Lookup.qAt R1 t) s :=
  (sf_cswapB_prefix hd hc1 hc2 hw s R1.width le_rfl).1 t ht


theorem sf_cswapB_R2 {c : ℕ} {R1 R2 : Reg} (hd : R1.qubits.Disjoint R2.qubits)
    (hc1 : c ∉ R1.qubits) (hc2 : c ∉ R2.qubits) (hw : R1.width = R2.width)
    (s : Basis) {t : ℕ} (ht : t < R1.width) :
    RegEncoding.bit (Lookup.qAt R2 t) (sf_cswapB c R1 R2 s) =
      if RegEncoding.bit c s then RegEncoding.bit (Lookup.qAt R1 t) s
      else RegEncoding.bit (Lookup.qAt R2 t) s :=
  (sf_cswapB_prefix hd hc1 hc2 hw s R1.width le_rfl).2.1 t ht


theorem sf_cswapB_out {c : ℕ} {R1 R2 : Reg} (hd : R1.qubits.Disjoint R2.qubits)
    (hc1 : c ∉ R1.qubits) (hc2 : c ∉ R2.qubits) (hw : R1.width = R2.width)
    (s : Basis) {p : ℕ} (hp1 : p ∉ R1.qubits) (hp2 : p ∉ R2.qubits) :
    RegEncoding.bit p (sf_cswapB c R1 R2 s) = RegEncoding.bit p s :=
  (sf_cswapB_prefix hd hc1 hc2 hw s R1.width le_rfl).2.2 p (fun _ ht =>
    ⟨fun h => hp1 (h ▸ Lookup.qAt_mem R1 ht), fun h => hp2 (h ▸ Lookup.qAt_mem R2 (hw ▸ ht))⟩)


/-! ### N9 one word swap, N10 one level, N11 whole network -/

theorem sf_bank_qAt_lt (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) {m t : ℕ}
    (hm : m < K) (ht : t < W) : m * W + t < bank.width := by
  rw [hbw]
  have : (m + 1) * W ≤ K * W := Nat.mul_le_mul_right W hm
  nlinarith


theorem sf_idx_eq {m j t t' W : ℕ} (ht : t < W) (ht' : t' < W) (h : m * W + t = j * W + t') :
    m = j := by
  have hW : 0 < W := by omega
  have h1 : (m * W + t) / W = m := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt ht]; simp
  have h2 : (j * W + t') / W = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt ht']; simp
  rw [← h1, ← h2, h]


theorem sf_notin_word (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) {m t j : ℕ}
    (hm : m < K) (hj : j < K) (ht : t < W) (hmj : m ≠ j) :
    Lookup.qAt bank (m * W + t) ∉ (word bank W j).qubits := by
  intro hmem
  obtain ⟨t', ht', heq⟩ := (Lookup.mem_iff_qAt _).1 hmem
  rw [sf_word_width bank W K hbw hj] at ht'
  rw [sf_word_qAt bank W K hbw hj ht'] at heq
  have := Lookup.qAt_inj bank (sf_bank_qAt_lt bank W K hbw hj ht') (sf_bank_qAt_lt bank W K hbw hm ht) heq
  exact hmj (sf_idx_eq ht ht' this.symm)


theorem sf_wordSwap (bank : Reg) (W K : ℕ) (hbw : bank.width = K * W) (f : ℕ → ℕ) (b s : Basis)
    (c : ℕ → ℕ) {j j' : ℕ} (hj : j < K) (hj' : j' < K) (hne : j ≠ j') {ctl : ℕ}
    (hctl : ctl ∉ bank.qubits) (hF : sf_Frame bank b s) (hI : sf_BankInv bank W K f s c) :
    sf_BankInv bank W K f (sf_cswapB ctl (word bank W j) (word bank W j') s)
        (fun p => if RegEncoding.bit ctl b then
            (if p = j then c j' else if p = j' then c j else c p) else c p) ∧
      sf_Frame bank b (sf_cswapB ctl (word bank W j) (word bank W j') s) := by
  have hd := sf_word_disjoint bank W K hbw hj hj' hne
  have hc1 : ctl ∉ (word bank W j).qubits := fun h => hctl (sf_word_mem bank W j h)
  have hc2 : ctl ∉ (word bank W j').qubits := fun h => hctl (sf_word_mem bank W j' h)
  have hw : (word bank W j).width = (word bank W j').width := by
    rw [sf_word_width bank W K hbw hj, sf_word_width bank W K hbw hj']
  have hwj := sf_word_width bank W K hbw hj
  have hctlb : RegEncoding.bit ctl s = RegEncoding.bit ctl b := hF ctl hctl
  refine ⟨?_, ?_⟩
  · intro m hm t ht
    by_cases hmj : m = j
    · subst hmj
      have h1 := sf_cswapB_R1 hd hc1 hc2 hw s (t := t) (by rw [hwj]; exact ht)
      rw [sf_word_qAt bank W K hbw hm ht] at h1
      rw [sf_word_qAt bank W K hbw hj' ht] at h1
      rw [h1, hctlb, hI j' hj' t ht]
      cases RegEncoding.bit ctl b
      · simp [hI m hm t ht]
      · simp
    · by_cases hmj' : m = j'
      · subst hmj'
        have h1 := sf_cswapB_R2 hd hc1 hc2 hw s (t := t) (by rw [hwj]; exact ht)
        rw [sf_word_qAt bank W K hbw hj ht] at h1
        rw [sf_word_qAt bank W K hbw hm ht] at h1
        rw [h1, hctlb, hI j hj t ht]
        cases RegEncoding.bit ctl b
        · simp [hI m hm t ht]
        · simp [hne.symm]
      · have h1 := sf_notin_word bank W K hbw hm hj ht hmj
        have h2 := sf_notin_word bank W K hbw hm hj' ht hmj'
        rw [sf_cswapB_out hd hc1 hc2 hw s h1 h2, hI m hm t ht]
        cases RegEncoding.bit ctl b <;> simp [hmj, hmj']
  · intro p hp
    rw [sf_cswapB_out hd hc1 hc2 hw s (fun h => hp (sf_word_mem bank W j h))
      (fun h => hp (sf_word_mem bank W j' h))]
    exact hF p hp


theorem sf_level (Alo bank : Reg) (W : ℕ) (hbw : bank.width = 2 ^ Alo.width * W)
    (hAb : Alo.qubits.Disjoint bank.qubits) (f : ℕ → ℕ) (b s : Basis) (c : ℕ → ℕ)
    {i : ℕ} (hi : i < Alo.width) (hF : sf_Frame bank b s)
    (hI : sf_BankInv bank W (2 ^ Alo.width) f s c) :
    sf_BankInv bank W (2 ^ Alo.width) f (sf_levelB Alo bank W i s)
        (swapContent i (RegEncoding.bit (Lookup.qAt Alo i) b) c) ∧
      sf_Frame bank b (sf_levelB Alo bank W i s) := by
  have hctl : Lookup.qAt Alo i ∉ bank.qubits := fun h => hAb (Lookup.qAt_mem Alo hi) h
  have hpow : 2 ^ (i + 1) ≤ 2 ^ Alo.width := Nat.pow_le_pow_right (by norm_num) hi
  rw [pow_succ] at hpow
  have key : ∀ m, m ≤ 2 ^ i →
      sf_BankInv bank W (2 ^ Alo.width) f
        ((List.range m).foldl (fun s j => sf_cswapB (Lookup.qAt Alo i) (word bank W j)
          (word bank W (j + 2 ^ i)) s) s)
        (fun p => if RegEncoding.bit (Lookup.qAt Alo i) b = true then
          (if p < m then c (p + 2 ^ i) else if 2 ^ i ≤ p ∧ p < 2 ^ i + m then c (p - 2 ^ i) else c p)
          else c p) ∧
      sf_Frame bank b
        ((List.range m).foldl (fun s j => sf_cswapB (Lookup.qAt Alo i) (word bank W j)
          (word bank W (j + 2 ^ i)) s) s) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, hF⟩
      have : (fun p => if RegEncoding.bit (Lookup.qAt Alo i) b = true then
          (if p < 0 then c (p + 2 ^ i) else if 2 ^ i ≤ p ∧ p < 2 ^ i + 0 then c (p - 2 ^ i) else c p)
          else c p) = c := by
        funext p
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [this]
      exact hI
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmK : m < 2 ^ Alo.width := by omega
      have hmK' : m + 2 ^ i < 2 ^ Alo.width := by omega
      obtain ⟨h1, h2⟩ := sf_wordSwap bank W (2 ^ Alo.width) hbw f b _ _ hmK hmK' (by omega) hctl ih2 ih1
      refine ⟨?_, h2⟩
      convert h1 using 2 with p
      generalize 2 ^ i = P at *
      by_cases hon : RegEncoding.bit (Lookup.qAt Alo i) b = true
      · simp only [hon, ite_true]
        split_ifs <;> first | rfl | (congr 1; omega) | (exfalso; omega)
      · simp [hon]
  obtain ⟨k1, k2⟩ := key (2 ^ i) le_rfl
  refine ⟨?_, k2⟩
  have hfun : swapContent i (RegEncoding.bit (Lookup.qAt Alo i) b) c =
      (fun p => if RegEncoding.bit (Lookup.qAt Alo i) b = true then
          (if p < 2 ^ i then c (p + 2 ^ i) else if 2 ^ i ≤ p ∧ p < 2 ^ i + 2 ^ i then c (p - 2 ^ i)
            else c p) else c p) := by
    funext p
    simp only [swapContent, pow_succ]
    generalize 2 ^ i = P at *
    by_cases hon : RegEncoding.bit (Lookup.qAt Alo i) b = true
    · simp only [hon, true_and, ite_true]
      split_ifs <;> first | rfl | (congr 1; omega)
    · simp [hon]
  rw [hfun]
  exact k1


theorem sf_net (Alo bank : Reg) (W : ℕ) (hbw : bank.width = 2 ^ Alo.width * W)
    (hAb : Alo.qubits.Disjoint bank.qubits) (f : ℕ → ℕ) (b s : Basis) (c : ℕ → ℕ)
    (hF : sf_Frame bank b s) (hI : sf_BankInv bank W (2 ^ Alo.width) f s c) :
    sf_BankInv bank W (2 ^ Alo.width) f (sf_netB Alo bank W s)
        ((List.range Alo.width).reverse.foldl
          (fun c i => swapContent i ((RegEncoding.toNat Alo b).testBit i) c) c) ∧
      sf_Frame bank b (sf_netB Alo bank W s) := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < Alo.width) → ∀ (s : Basis) (c : ℕ → ℕ),
      sf_Frame bank b s → sf_BankInv bank W (2 ^ Alo.width) f s c →
      sf_BankInv bank W (2 ^ Alo.width) f (l.foldl (fun s i => sf_levelB Alo bank W i s) s)
        (l.foldl (fun c i => swapContent i ((RegEncoding.toNat Alo b).testBit i) c) c) ∧
      sf_Frame bank b (l.foldl (fun s i => sf_levelB Alo bank W i s) s) := by
    intro l
    induction l with
    | nil => intro _ s c hF hI; exact ⟨hI, hF⟩
    | cons i l ih =>
      intro hl s c hF hI
      have hi : i < Alo.width := hl i (by simp)
      obtain ⟨h1, h2⟩ := sf_level Alo bank W hbw hAb f b s c hi hF hI
      rw [Lookup.bit_qAt Alo b hi] at h1
      exact ih (fun x hx => hl x (by simp [hx])) _ _ h2 h1
  exact key _ (fun i hi => by simpa using hi) s c hF hI


end Bits

/-! ### N12 lookup step -/

theorem sf_lookup_step (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ)
    (hAB : Ahi.qubits.Disjoint bank.qubits) (hAanc : Ahi.qubits.Disjoint anc.qubits)
    (hBanc : bank.qubits.Disjoint anc.qubits)
    (hbw : bank.width = 2 ^ Alo.width * W) (hw : Ahi.width ≤ anc.width + 1) (hT : ∀ v, T v < 2 ^ W)
    (b : qs.Basis) (hbank : RegEncoding.toNat bank b = 0) (hanc : RegEncoding.toNat anc b = 0) :
    ∃ s1 : qs.Basis,
      qs.eval (Lookup.lookupGate Ahi bank anc (bankTable (2 ^ Alo.width) W T)) (qs.ket b) = qs.ket s1 ∧
      sf_Frame bank b s1 ∧
      sf_BankInv bank W (2 ^ Alo.width)
        (fun x => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + x)) s1 id := by
  have hlt : ∀ a, bankTable (2 ^ Alo.width) W T a < ASize bank := by
    intro a
    have h := sf_digit_lt W (fun j => T (a * 2 ^ Alo.width + j)) (2 ^ Alo.width) (fun j _ => hT _)
    simp only [ASize, regSize, hbw]
    exact h
  have hx : ∀ j < 2 ^ Alo.width,
      (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + j)) j < 2 ^ W := fun j _ => hT _
  refine ⟨Lookup.xorWrite bank (bankTable (2 ^ Alo.width) W T (RegEncoding.toNat Ahi b)) b, ?_, ?_, ?_⟩
  · exact Lookup.eval_lookupGate_ket Ahi bank anc _ hAB hAanc hBanc hw (fun a _ => hlt a) b hanc
  · intro p hp
    exact Lookup.bit_xorWrite_out bank _ b hp
  · intro j hj t ht
    have hjt : j * W + t < bank.width := by
      rw [hbw]
      have : (j + 1) * W ≤ 2 ^ Alo.width * W := Nat.mul_le_mul_right _ hj
      nlinarith
    rw [Lookup.bit_qAt bank _ hjt, Lookup.toNat_xorWrite_of_zero bank (hlt _) hbank]
    unfold bankTable
    exact sf_digit_testBit W (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + j))
      (2 ^ Alo.width) hx j hj t ht


/-! ### N13 final claims -/

theorem sf_qroamKet (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] : QroamKet qs := by
  intro Ahi Alo bank anc W T _ hAB hAanc hAloB _ hBanc hbw hw hT b hbank hanc
  obtain ⟨s1, he, hF, hI⟩ :=
    sf_lookup_step qs Ahi Alo bank anc W T hAB hAanc hBanc hbw hw hT b hbank hanc
  have hn := sf_net Alo bank W hbw hAloB
    (fun x => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + x)) b s1 id hF hI
  unfold qroam
  rw [QSemantics.eval_seq, he, sf_eval_swapNet_ket]
  congr 1
  have hx : ∀ j < 2 ^ Alo.width,
      (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width +
        permOf Alo.width (RegEncoding.toNat Alo b) j)) j < 2 ^ W := fun j _ => hT _
  have hJ : qroamJunk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)
      < ASize bank := by
    have h := sf_digit_lt W (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width +
        permOf Alo.width (RegEncoding.toNat Alo b) j)) (2 ^ Alo.width) hx
    simp only [ASize, regSize, hbw]
    exact h
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p ∈ bank.qubits
  · obtain ⟨j, hj, t, ht, rfl⟩ := (sf_bank_mem_iff bank W (2 ^ Alo.width) hbw _).1 hp
    have hjt : j * W + t < bank.width := by
      rw [hbw]
      have : (j + 1) * W ≤ 2 ^ Alo.width * W := Nat.mul_le_mul_right _ hj
      nlinarith
    rw [hn.1 j hj t ht, Lookup.bit_qAt bank _ hjt,
      RegEncoding.toNat_writeNat_of_lt _ _ _ hJ]
    unfold qroamJunk
    rw [sf_digit_testBit W _ (2 ^ Alo.width) hx j hj t ht]
    rfl
  · rw [hn.2 p hp, RegEncoding.bit_writeNat_out _ _ _ _ hp]


end Shor.VE2.QROAM


namespace Shor.VE2.Reference
open Shor Shor.VE2.QROAM

/-- Reference-name alias (`packages/VE-P5/_judge/Reference.lean`). -/
theorem ve_p5_perm : PermZero :=
  Shor.VE2.QROAM.sf_permZero

/-- Reference-name alias (`packages/VE-P5/_judge/Reference.lean`). -/
theorem ve_p5_main (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : QroamKet qs :=
  Shor.VE2.QROAM.sf_qroamKet qs

/-- Reference-name alias (`packages/VE-P5/_judge/Reference.lean`). -/
theorem ve_p5_word0 : QroamWord0 :=
  Shor.VE2.QROAM.sf_qroamWord0

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p5_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p5_perm

/-- info: 'Shor.VE2.Reference.ve_p5_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p5_main

/-- info: 'Shor.VE2.Reference.ve_p5_word0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p5_word0
