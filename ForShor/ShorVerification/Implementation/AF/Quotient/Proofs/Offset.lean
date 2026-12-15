import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Arith

/-!
# P-Q1b: W1's constant adder (lane Q; promoted from `sf_runs/P-Q1b-dl13/run1`, 2/2 on wb-frozen-DL13)

The run proved `offsetStmt_of`: P-Q1a's six Props imply `OffsetStmt` (it uses `CarryStmt` and `IncrementStmt`; the other
four hypotheses are kept as the source states them, named `_h…`). Its declarations are here verbatim, in namespace
`Shor.AF.Quotient.PQ1b` (helpers `sf_*`). **The chain is closed** below: P-Q1a's theorems (`Proofs/Arith.lean`)
discharge the hypotheses, so `Shor.AF.Quotient.offsetStmt : OffsetStmt` is unconditional. sf-judge and both refjudges
rated it faithful; axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Shor.AF.Quotient.PQ1b
open Model

/-! ## N1 run algebra -/

theorem sf_run_append (l1 l2 : List QOp) (b : ModelBasis) :
    run (l1 ++ l2) b = run l2 (run l1 b) := by
  simp [run, List.foldl_append]

/-! ## N2 inverse -/

theorem sf_apply_apply (o : QOp) (b : ModelBasis) : o.apply (o.apply b) = b := by
  cases o with
  | x q =>
    simp only [QOp.apply]
    funext r
    by_cases h : r = q
    · subst h; simp
    · simp [Function.update_of_ne h]
  | cnot c t =>
    by_cases h : c = t
    · simp [QOp.apply, h]
    · simp only [QOp.apply, h, ite_false]
      funext r
      by_cases hr : r = t
      · subst hr; simp [Function.update_of_ne h]
      · simp [Function.update_of_ne hr]
  | tof a c t =>
    by_cases h : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, h]
    · have h1 : a ≠ t := fun e => h (Or.inr (Or.inl e))
      have h2 : c ≠ t := fun e => h (Or.inr (Or.inr e))
      simp only [QOp.apply, h, ite_false]
      funext r
      by_cases hr : r = t
      · subst hr; simp [Function.update_of_ne h1, Function.update_of_ne h2]
      · simp [Function.update_of_ne hr]

theorem sf_run_inv_aux (ops : List QOp) (b : ModelBasis) :
    run (inv ops) (run ops b) = b := by
  induction ops generalizing b with
  | nil => simp [run, inv]
  | cons o os ih =>
    have e : run (o :: os) b = run os (o.apply b) := rfl
    rw [e, inv, List.reverse_cons, sf_run_append]
    have := ih (o.apply b)
    simp only [inv] at this
    rw [this]
    show o.apply (o.apply b) = b
    exact sf_apply_apply o b

theorem sf_run_inv_of (ops : List QOp) (b b' : ModelBasis) (h : run ops b = b') :
    run (inv ops) b' = b := by
  subst h; exact sf_run_inv_aux ops b

theorem sf_run_inv_run' (ops : List QOp) (b : ModelBasis) :
    run ops (run (inv ops) b) = b := by
  have := sf_run_inv_aux (inv ops) b
  simpa [inv] using this

/-! ## N3 writeList kit -/

theorem sf_wl_not_mem {q : ℕ} {l : List ℕ} (h : q ∉ l) (v : ℕ) (b : ModelBasis) :
    writeList l v b q = b q := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [writeList]
    rw [Function.update_of_ne h.1]
    exact ih h.2 _

theorem sf_wl_congr_mem {q : ℕ} {l : List ℕ} (h : q ∈ l) (v : ℕ) (b b' : ModelBasis) :
    writeList l v b q = writeList l v b' q := by
  induction l generalizing v with
  | nil => simp at h
  | cons a l ih =>
    simp only [writeList]
    by_cases hq : q = a
    · subst hq; simp
    · have : q ∈ l := by simpa [hq] using h
      rw [Function.update_of_ne hq, Function.update_of_ne hq]
      exact ih this _

theorem sf_wl_self (l : List ℕ) (b : ModelBasis) : writeList l (toNatList l b) b = b := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [toNatList_cons, writeList]
    simp only [Nat.bit_div_two, Nat.bit_mod_two, ih]
    funext r
    by_cases hr : r = q
    · subst hr; cases h : b r <;> simp
    · simp [Function.update_of_ne hr]

theorem sf_wl_mod (l : List ℕ) (v : ℕ) (b : ModelBasis) :
    writeList l (v % 2 ^ l.length) b = writeList l v b := by
  induction l generalizing v with
  | nil => rfl
  | cons q qs ih =>
    simp only [writeList, List.length_cons]
    have h1 : v % 2 ^ (qs.length + 1) / 2 = v / 2 % 2 ^ qs.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h2 : v % 2 ^ (qs.length + 1) % 2 = v % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero _))
    simp only [h1, h2, ih]

theorem sf_eq_wl (l : List ℕ) (b b' : ModelBasis) (h : ∀ q, q ∉ l → b' q = b q) :
    b' = writeList l (toNatList l b') b := by
  funext q
  by_cases hq : q ∈ l
  · rw [sf_wl_congr_mem hq _ b b', sf_wl_self]
  · rw [sf_wl_not_mem hq, h q hq]

theorem sf_wl_wl (l : List ℕ) (v w : ℕ) (b : ModelBasis) :
    writeList l v (writeList l w b) = writeList l v b := by
  funext q
  by_cases hq : q ∈ l
  · exact sf_wl_congr_mem hq _ _ _
  · rw [sf_wl_not_mem hq, sf_wl_not_mem hq, sf_wl_not_mem hq]


theorem sf_wl_comm (l1 l2 : List ℕ) (hd : List.Disjoint l1 l2) (v w : ℕ) (b : ModelBasis) :
    writeList l1 v (writeList l2 w b) = writeList l2 w (writeList l1 v b) := by
  ext q
  by_cases h1 : q ∈ l1
  · have h2 : q ∉ l2 := fun h => hd h1 h
    rw [sf_wl_congr_mem h1 v (writeList l2 w b) b, sf_wl_not_mem h2]
  · by_cases h2 : q ∈ l2
    · rw [sf_wl_not_mem h1, sf_wl_congr_mem h2 w (writeList l1 v b) b]
    · rw [sf_wl_not_mem h1, sf_wl_not_mem h2, sf_wl_not_mem h2, sf_wl_not_mem h1]

theorem sf_wl_append (l1 l2 : List ℕ) (v : ℕ) (b : ModelBasis) :
    writeList (l1 ++ l2) v b =
      writeList l1 (v % 2 ^ l1.length) (writeList l2 (v / 2 ^ l1.length) b) := by
  induction l1 generalizing v with
  | nil => simp [writeList]
  | cons q qs ih =>
    simp only [List.cons_append, writeList, ih, List.length_cons]
    have e1 : v % 2 ^ (qs.length + 1) / 2 = v / 2 % 2 ^ qs.length := by
      rw [pow_succ', Nat.mod_mul]
      generalize v / 2 % 2 ^ qs.length = r
      omega
    have e2 : v / 2 / 2 ^ qs.length = v / 2 ^ (qs.length + 1) := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have e3 : v % 2 ^ (qs.length + 1) % 2 = v % 2 := by
      rw [pow_succ', Nat.mod_mul]
      generalize v / 2 % 2 ^ qs.length = r
      omega
    simp only [e1, e2, e3]

theorem sf_toNat_wl (l : List ℕ) (hl : l.Nodup) (v : ℕ) (b : ModelBasis) :
    toNatList l (writeList l v b) = v % 2 ^ l.length := by
  induction l generalizing v with
  | nil => simp [Nat.mod_one]
  | cons q qs ih =>
    rw [List.nodup_cons] at hl
    simp only [writeList, toNatList_cons, List.length_cons, Function.update_self]
    rw [toNatList_congr (b' := writeList qs (v / 2) b) (fun q' hq' => by
      have hne : q' ≠ q := fun h => hl.1 (by rw [← h]; exact hq')
      rw [Function.update_of_ne hne]), ih hl.2]
    have h : v % 2 ^ (qs.length + 1) = v % 2 + 2 * (v / 2 % 2 ^ qs.length) := by
      rw [pow_succ', Nat.mod_mul]
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h0 <;> simp [h0, Nat.bit]; omega

theorem sf_toNat_wl_disj (l l' : List ℕ) (hd : List.Disjoint l l') (v : ℕ) (b : ModelBasis) :
    toNatList l (writeList l' v b) = toNatList l b := by
  apply toNatList_congr
  intro q hq
  exact sf_wl_not_mem (fun h => hd hq h) v b

theorem sf_wl_update (l : List ℕ) (q : ℕ) (hq : q ∉ l) (v : ℕ) (b : ModelBasis) (c : Bool) :
    writeList l v (Function.update b q c) = Function.update (writeList l v b) q c := by
  induction l generalizing v with
  | nil => rfl
  | cons a as ih =>
    have ha : a ≠ q := fun h => hq (h ▸ List.mem_cons_self ..)
    have has : q ∉ as := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [writeList, ih has]
    exact Function.update_comm ha.symm _ _ _

/-! ## N4 nodup bookkeeping -/

theorem sf_nodup_split (xL xH dirty : List ℕ) (g : ℕ) (ctrl : Option ℕ)
    (h : (xL ++ xH ++ g :: dirty ++ ctrl.toList).Nodup) :
    (xL ++ g :: (xH ++ dirty) ++ ctrl.toList).Nodup ∧
    (xH ++ g :: (xL ++ dirty) ++ ctrl.toList).Nodup ∧
    (g :: xH ++ (xL ++ dirty)).Nodup ∧
    (xL.Nodup ∧ xH.Nodup ∧ List.Disjoint xL xH ∧ g ∉ xL ∧ g ∉ xH ∧
      (∀ k ∈ ctrl.toList, k ∉ xL ∧ k ∉ xH ∧ k ≠ g)) := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at h ⊢
  have key : ∀ a b : ℕ, a ≠ b → b ≠ a := fun _ _ h => h.symm
  unfold List.Disjoint
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind



/-! ## N5 incG action -/

theorem sf_run_cons (o : QOp) (os : List QOp) (b : ModelBasis) :
    run (o :: os) b = run os (o.apply b) := rfl

theorem sf_run_nil (b : ModelBasis) : run ([] : List QOp) b = b := rfl

theorem sf_run_x (q : ℕ) (b : ModelBasis) : run [QOp.x q] b = Function.update b q (!b q) := rfl

theorem sf_bit_val (c : Bool) (n : ℕ) : Nat.bit c n = 2 * n + c.toNat := by
  cases c <;> simp [Nat.bit]

theorem sf_wl_cons (q : ℕ) (qs : List ℕ) (v : ℕ) (b : ModelBasis) :
    writeList (q :: qs) v b = Function.update (writeList qs (v / 2) b) q (v % 2 = 1) := rfl

theorem sf_inc_arith (P H γ : ℕ) (hH : H < P) (hγ : γ ≤ 1) :
    ((H + P - γ) % P + γ) % P = H := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hγ with h | h
  · subst h
    simp only [Nat.sub_zero, Nat.add_zero]
    rw [Nat.mod_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hH]
  · subst h
    by_cases h0 : H = 0
    · subst h0
      have e : (0 + P - 1) % P = P - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, show P - 1 + 1 = P by omega, Nat.mod_self]
    · have e : (H + P - 1) % P = H - 1 := by
        rw [show H + P - 1 = (H - 1) + P by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, show H - 1 + 1 = H by omega]
      exact Nat.mod_eq_of_lt hH

theorem sf_incG (hInc : IncrementStmt) (xH pool : List ℕ) (g : ℕ) (b : ModelBasis)
    (hnd : (g :: xH ++ pool).Nodup) (hlen : xH.length + 1 ≤ pool.length) :
    run (increment (g :: xH) pool ++ [QOp.x g]) b =
      writeList xH ((toNatList xH b + (if b g then 1 else 0)) % 2 ^ xH.length) b := by
  have hgx : (g :: xH).Nodup := (List.nodup_append.mp hnd).1
  have hg : g ∉ xH := (List.nodup_cons.mp hgx).1
  have h1 := hInc (g :: xH) pool b (by simpa using hnd) (by simpa using hlen)
  rw [sf_run_append, h1, sf_run_x, sf_wl_cons, Function.update_self, Function.update_idem]
  have hH := toNatList_lt xH b
  have hself := sf_wl_self xH b
  simp only [List.length_cons, toNatList_cons, sf_bit_val]
  have hpow : 2 ^ (xH.length + 1) = 2 * 2 ^ xH.length := by rw [pow_succ]; ring
  rw [hpow]
  generalize toNatList xH b = H at *
  generalize 2 ^ xH.length = P at *
  cases hbg : b g
  · have e1 : (2 * H + Bool.toNat false + 1) % (2 * P) = 2 * H + 1 := by
      apply Nat.mod_eq_of_lt; simp; omega
    have e2 : (2 * H + 1) / 2 = H := by omega
    have e4 : (H + 0) % P = H := Nat.mod_eq_of_lt hH
    rw [e1, e2]
    simp only [e4, Bool.false_eq_true, ite_false, hself]
    have : (2 * H + 1) % 2 = 1 := by omega
    rw [this]
    simp only [decide_true, Bool.not_true]
    rw [← hbg, Function.update_eq_self]
  · have e1 : (2 * H + Bool.toNat true + 1) % (2 * P) = 2 * ((H + 1) % P) := by
      simp only [Bool.toNat_true]
      rw [show 2 * H + 1 + 1 = 2 * (H + 1) by ring, Nat.mul_mod_mul_left]
    have e2 : (2 * ((H + 1) % P)) / 2 = (H + 1) % P := by omega
    have e3 : (2 * ((H + 1) % P)) % 2 = 0 := by omega
    rw [e1, e2, e3]
    simp only [ite_true]
    simp only [show (0 = 1) = False by simp, decide_false, Bool.not_false]
    have : writeList xH ((H + 1) % P) b g = true := by rw [sf_wl_not_mem hg]; exact hbg
    rw [← this, Function.update_eq_self]

theorem sf_incG_inv (hInc : IncrementStmt) (xH pool : List ℕ) (g : ℕ) (b : ModelBasis)
    (hnd : (g :: xH ++ pool).Nodup) (hlen : xH.length + 1 ≤ pool.length) :
    run (inv (increment (g :: xH) pool ++ [QOp.x g])) b =
      writeList xH ((toNatList xH b + 2 ^ xH.length - (if b g then 1 else 0)) % 2 ^ xH.length) b := by
  have hgx : (g :: xH).Nodup := (List.nodup_append.mp hnd).1
  have hg : g ∉ xH := (List.nodup_cons.mp hgx).1
  have hxH : xH.Nodup := (List.nodup_cons.mp hgx).2
  apply sf_run_inv_of
  rw [sf_incG hInc xH pool g _ hnd hlen, sf_wl_not_mem hg, sf_toNat_wl xH hxH, sf_wl_wl]
  have hH := toNatList_lt xH b
  have hself := sf_wl_self xH b
  have hγ : (if b g = true then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if b g = true then 1 else 0) = γ at *
  generalize toNatList xH b = H at *
  generalize 2 ^ xH.length = P at *
  rw [Nat.mod_mod, sf_inc_arith P H γ hH hγ, hself]
/-! ## N6a the `cc` layer -/

/-! ## N6a the `cc` layer -/

theorem sf_cc_run (xH : List ℕ) (g : ℕ) (hnd : xH.Nodup) (hg : g ∉ xH) (b : ModelBasis) :
    run (xH.map fun q => QOp.cnot g q) b = fun q => if q ∈ xH then xor (b q) (b g) else b q := by
  induction xH generalizing b with
  | nil => simp [sf_run_nil]
  | cons q qs ih =>
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hqs : qs.Nodup := (List.nodup_cons.mp hnd).2
    have hgq : g ≠ q := fun h => hg (h ▸ List.mem_cons_self ..)
    have hgqs : g ∉ qs := fun h => hg (List.mem_cons_of_mem _ h)
    rw [List.map_cons, sf_run_cons, ih hqs hgqs]
    have : (QOp.cnot g q).apply b = Function.update b q (xor (b q) (b g)) := by
      simp [QOp.apply, hgq]
    rw [this]
    funext q'
    by_cases h1 : q' = q
    · subst h1
      simp [hq, Function.update_self]
    · simp only [Function.update_of_ne h1, List.mem_cons, h1, false_or]
      by_cases h2 : q' ∈ qs
      · simp [h2, Function.update_of_ne hgq]
      · simp [h2]

theorem sf_toNat_xor (l : List ℕ) (b : ModelBasis) (c : Bool) :
    toNatList l (fun q => xor (b q) c) = if c then 2 ^ l.length - 1 - toNatList l b else toNatList l b := by
  induction l with
  | nil => cases c <;> simp
  | cons q qs ih =>
    have hT := toNatList_lt qs b
    simp only [toNatList_cons, List.length_cons, ih]
    cases c
    · simp
    · simp only [ite_true, Bool.xor_true, sf_bit_val, pow_succ]
      generalize toNatList qs b = T at *
      generalize 2 ^ qs.length = P at *
      cases b q <;> simp <;> omega

theorem sf_cc_toNat (xH : List ℕ) (g : ℕ) (hnd : xH.Nodup) (hg : g ∉ xH) (b : ModelBasis) :
    toNatList xH (run (xH.map fun q => QOp.cnot g q) b) =
      if b g then 2 ^ xH.length - 1 - toNatList xH b else toNatList xH b := by
  rw [sf_cc_run xH g hnd hg b, ← sf_toNat_xor xH b (b g)]
  apply toNatList_congr
  intro q hq
  simp [hq]

theorem sf_cc_eq (xH : List ℕ) (g : ℕ) (hnd : xH.Nodup) (hg : g ∉ xH) (b : ModelBasis) :
    run (xH.map fun q => QOp.cnot g q) b =
      writeList xH (if b g then 2 ^ xH.length - 1 - toNatList xH b else toNatList xH b) b := by
  have h := sf_eq_wl xH b (run (xH.map fun q => QOp.cnot g q) b)
    (fun q hq => by rw [sf_cc_run xH g hnd hg b]; simp [hq])
  rw [sf_cc_toNat xH g hnd hg b] at h
  exact h
/-! ## N6 addCarryBit spec -/

/-! ## N6 addCarryBit spec -/

theorem sf_acb_arith (P T : ℕ) (hT : T < P) (β : Bool) :
    P - 1 - (((((P - 1 - T) + P - 1) % P) + (!β).toNat) % P) = (T + β.toNat) % P := by
  rcases Nat.lt_or_ge (T + 1) P with h | h
  · have e1 : ((P - 1 - T) + P - 1) % P = P - 2 - T := by
      have : (P - 1 - T) + P - 1 = (P - 2 - T) + P := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    cases β
    · have e2 : (P - 2 - T + (!false).toNat) % P = P - 1 - T := by
        simp only [Bool.not_false, Bool.toNat_true]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e3 : (T + (false).toNat) % P = T := by
        simp only [Bool.toNat_false]; rw [Nat.add_zero, Nat.mod_eq_of_lt hT]
      rw [e2, e3]; omega
    · have e2 : (P - 2 - T + (!true).toNat) % P = P - 2 - T := by
        simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
      have e3 : (T + (true).toNat) % P = T + 1 := by
        simp only [Bool.toNat_true]; rw [Nat.mod_eq_of_lt h]
      rw [e2, e3]; omega
  · have hTP : T + 1 = P := by omega
    have e1 : ((P - 1 - T) + P - 1) % P = P - 1 := by
      have : (P - 1 - T) + P - 1 = P - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    cases β
    · have e2 : (P - 1 + (!false).toNat) % P = 0 := by
        simp only [Bool.not_false, Bool.toNat_true]
        have : P - 1 + 1 = P := by omega
        rw [this, Nat.mod_self]
      have e3 : (T + (false).toNat) % P = T := by
        simp only [Bool.toNat_false]; rw [Nat.add_zero, Nat.mod_eq_of_lt hT]
      rw [e2, e3]; omega
    · have e2 : (P - 1 + (!true).toNat) % P = P - 1 := by
        simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
      have e3 : (T + (true).toNat) % P = 0 := by
        simp only [Bool.toNat_true]; rw [hTP, Nat.mod_self]
      rw [e2, e3]; omega

def sf_st (xH : List ℕ) (g : ℕ) (b : ModelBasis) (γ : Bool) (H : ℕ) : ModelBasis :=
  writeList xH H (Function.update b g γ)

theorem sf_st_g {xH : List ℕ} {g : ℕ} (hg : g ∉ xH) (b : ModelBasis) (γ : Bool) (H : ℕ) :
    sf_st xH g b γ H g = γ := by
  unfold sf_st; rw [sf_wl_not_mem hg, Function.update_self]

theorem sf_st_off {xH : List ℕ} {g : ℕ} (b : ModelBasis) (γ : Bool) (H : ℕ) {q : ℕ}
    (h1 : q ≠ g) (h2 : q ∉ xH) : sf_st xH g b γ H q = b q := by
  unfold sf_st; rw [sf_wl_not_mem h2, Function.update_of_ne h1]

theorem sf_st_toNat {xH : List ℕ} (hxH : xH.Nodup) (g : ℕ) (b : ModelBasis) (γ : Bool) (H : ℕ) :
    toNatList xH (sf_st xH g b γ H) = H % 2 ^ xH.length := by
  unfold sf_st; rw [sf_toNat_wl xH hxH]

theorem sf_st_mod (xH : List ℕ) (g : ℕ) (b : ModelBasis) (γ : Bool) (H : ℕ) :
    sf_st xH g b γ (H % 2 ^ xH.length) = sf_st xH g b γ H := by
  unfold sf_st; rw [sf_wl_mod]

theorem sf_st_self (xH : List ℕ) (g : ℕ) (b : ModelBasis) (H : ℕ) :
    sf_st xH g b (b g) H = writeList xH H b := by
  unfold sf_st; rw [Function.update_eq_self]

theorem sf_st_wl (xH : List ℕ) (g : ℕ) (b : ModelBasis) (γ : Bool) (H v : ℕ) :
    writeList xH v (sf_st xH g b γ H) = sf_st xH g b γ v := by
  unfold sf_st; rw [sf_wl_wl]

theorem sf_st_upd {xH : List ℕ} {g : ℕ} (hg : g ∉ xH) (b : ModelBasis) (γ δ : Bool) (H : ℕ) :
    Function.update (sf_st xH g b γ H) g δ = sf_st xH g b δ H := by
  unfold sf_st; rw [← sf_wl_update xH g hg, Function.update_idem]

theorem sf_B_cc {xH : List ℕ} {g : ℕ} (hxH : xH.Nodup) (hg : g ∉ xH) (b : ModelBasis)
    (γ : Bool) (H : ℕ) :
    run (xH.map fun q => QOp.cnot g q) (sf_st xH g b γ H) =
      sf_st xH g b γ (if γ then 2 ^ xH.length - 1 - H % 2 ^ xH.length else H % 2 ^ xH.length) := by
  rw [sf_cc_eq xH g hxH hg, sf_st_g hg, sf_st_toNat hxH, sf_st_wl]

theorem sf_B_inc (hInc : IncrementStmt) {xH pool : List ℕ} {g : ℕ} (hxH : xH.Nodup)
    (hg : g ∉ xH) (hnd : (g :: xH ++ pool).Nodup) (hlen : xH.length + 1 ≤ pool.length)
    (b : ModelBasis) (γ : Bool) (H : ℕ) :
    run (increment (g :: xH) pool ++ [QOp.x g]) (sf_st xH g b γ H) =
      sf_st xH g b γ ((H + γ.toNat) % 2 ^ xH.length) := by
  rw [sf_incG hInc xH pool g _ hnd hlen, sf_st_g hg, sf_st_toNat hxH, sf_st_wl]
  congr 1
  cases γ <;> simp [Nat.mod_add_mod]

theorem sf_B_inv (hInc : IncrementStmt) {xH pool : List ℕ} {g : ℕ} (hxH : xH.Nodup)
    (hg : g ∉ xH) (hnd : (g :: xH ++ pool).Nodup) (hlen : xH.length + 1 ≤ pool.length)
    (b : ModelBasis) (γ : Bool) (H : ℕ) :
    run (inv (increment (g :: xH) pool ++ [QOp.x g])) (sf_st xH g b γ H) =
      sf_st xH g b γ ((H % 2 ^ xH.length + 2 ^ xH.length - γ.toNat) % 2 ^ xH.length) := by
  rw [sf_incG_inv hInc xH pool g _ hnd hlen, sf_st_g hg, sf_st_toNat hxH, sf_st_wl]
  cases γ <;> simp

theorem sf_run6 (A B C D E F : List QOp) (b : ModelBasis) :
    run (A ++ B ++ C ++ D ++ E ++ F) b = run F (run E (run D (run C (run B (run A b))))) := by
  simp only [sf_run_append]

theorem sf_addCarryBit (hInc : IncrementStmt) (xH : List ℕ) (g : ℕ) (toggle : List QOp)
    (pool : List ℕ) (b : ModelBasis) (β : Bool)
    (hnd : (g :: xH ++ pool).Nodup) (hlen : xH.length + 1 ≤ pool.length)
    (hT : ∀ b' : ModelBasis, (∀ q, q ≠ g → q ∉ xH → b' q = b q) →
      run toggle b' = Function.update b' g (xor (b' g) β)) :
    run (addCarryBit xH g toggle pool) b =
      writeList xH ((toNatList xH b + β.toNat) % 2 ^ xH.length) b := by
  have hg : g ∉ xH := by
    intro h; simp [List.nodup_cons, List.nodup_append] at hnd; exact hnd.1.1 h
  have hxH : xH.Nodup := by
    simp [List.nodup_cons, List.nodup_append] at hnd; exact hnd.2.1
  have hB : ∀ γ H, run toggle (sf_st xH g b γ H) = sf_st xH g b (xor γ β) H := by
    intro γ H
    rw [hT _ (fun q h1 h2 => sf_st_off b γ H h1 h2), sf_st_g hg, sf_st_upd hg]
  have hP : 0 < 2 ^ xH.length := Nat.two_pow_pos _
  have hTlt : toNatList xH b < 2 ^ xH.length := toNatList_lt _ _
  unfold addCarryBit
  rw [sf_run6]
  obtain ⟨γ, hγ⟩ : ∃ γ, b g = γ := ⟨_, rfl⟩
  have h0 : run (xH.map fun q => QOp.cnot g q) b = sf_st xH g b γ
      (if γ then 2 ^ xH.length - 1 - toNatList xH b else toNatList xH b) := by
    rw [sf_cc_eq xH g hxH hg, ← sf_st_self xH g b, hγ]
  have hR : writeList xH ((toNatList xH b + β.toNat) % 2 ^ xH.length) b =
      sf_st xH g b γ ((toNatList xH b + β.toNat) % 2 ^ xH.length) := by
    rw [← sf_st_self xH g b, hγ]
  rw [hR, h0]
  have hcc := sf_B_cc hxH hg b
  have hinc := sf_B_inc hInc hxH hg hnd hlen b
  have hinv := sf_B_inv hInc hxH hg hnd hlen b
  cases γ
  · simp only [Bool.false_eq_true, ite_false] at h0 hcc hinv ⊢
    rw [hinv, hB, hinc, hB, hcc]
    have e : (toNatList xH b % 2 ^ xH.length + 2 ^ xH.length - Bool.toNat false) % 2 ^ xH.length
        = toNatList xH b := by
      simp [Nat.mod_eq_of_lt hTlt]
    rw [e]
    simp only [Bool.false_xor, Bool.xor_self, Bool.false_eq_true, ite_false, Nat.mod_mod]
  · simp only [ite_true] at h0 hcc hinv ⊢
    rw [hinv, hB, hinc, hB, hcc]
    simp only [Bool.true_xor, Bool.not_xor_self, ite_true, Nat.mod_mod, Bool.toNat_true]
    congr 1
    rw [Nat.mod_eq_of_lt (show 2 ^ xH.length - 1 - toNatList xH b < 2 ^ xH.length by omega)]
    exact sf_acb_arith _ _ hTlt β

/-! ## N7 carryPart -/

theorem sf_carryPart (hCarry : CarryStmt) (hInc : IncrementStmt)
    (xL xH dirty : List ℕ) (g cL : ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hcL : cL < 2 ^ xL.length)
    (hnd : (xL ++ xH ++ g :: dirty ++ ctrl.toList).Nodup) (hd : 1 ≤ dirty.length)
    (hLm : xL.length ≤ xH.length + 1) (hmL : xH.length ≤ xL.length) :
    run (if cL = 0 then [] else
        addCarryBit xH g (carry xL cL g (xH ++ dirty) ctrl) (xL ++ dirty)) b =
      writeList xH ((toNatList xH b +
        (if ctrl.all b && decide (2 ^ xL.length ≤ toNatList xL b + cL) then 1 else 0)) % 2 ^ xH.length) b := by
  obtain ⟨h1, _h2, h3, hxL, hxH, hdisj, hgL, hgH, hk⟩ := sf_nodup_split xL xH dirty g ctrl hnd
  by_cases h0 : cL = 0
  · subst h0
    rw [ite_eq_left rfl]
    have hlt := toNatList_lt xL b
    have : ¬ (2 ^ xL.length ≤ toNatList xL b + 0) := by omega
    have e : decide (2 ^ xL.length ≤ toNatList xL b + 0) = false := decide_eq_false this
    rw [e, Bool.and_false]
    simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [Nat.mod_eq_of_lt (toNatList_lt xH b), sf_wl_self]
    rfl
  · rw [ite_eq_right h0]
    have hT : ∀ b' : ModelBasis, (∀ q, q ≠ g → q ∉ xH → b' q = b q) →
        run (carry xL cL g (xH ++ dirty) ctrl) b' = Function.update b' g
          (xor (b' g) (ctrl.all b && decide (2 ^ xL.length ≤ toNatList xL b + cL))) := by
      intro b' hb'
      have hlen : xL.length - 2 + (if ctrl.isSome then 1 else 0) ≤ (xH ++ dirty).length := by
        rw [List.length_append]
        cases ctrl <;> simp <;> omega
      rw [hCarry xL cL g (xH ++ dirty) ctrl b' h1 hlen]
      have hall : ctrl.all b' = ctrl.all b := by
        cases ctrl with
        | none => rfl
        | some k =>
          have := hk k (by simp)
          simp only [Option.all_some]
          exact congrArg id (hb' k this.2.2 this.2.1)
      have hnat : toNatList xL b' = toNatList xL b :=
        toNatList_congr (fun q hq => hb' q (fun h => hgL (h ▸ hq)) (fun h => List.disjoint_left.1 hdisj hq h))
      rw [hall, hnat, Nat.mod_eq_of_lt hcL]
    have hlen : xH.length + 1 ≤ (xL ++ dirty).length := by
      rw [List.length_append]; omega
    rw [sf_addCarryBit hInc xH g _ (xL ++ dirty) b _ h3 hlen hT]
    cases (ctrl.all b && decide (2 ^ xL.length ≤ toNatList xL b + cL)) <;> rfl

/-! ## N8 split arithmetic -/

theorem sf_split_arith (L m XL H cL cH : ℕ) (e : Bool)
    (hXL : XL < 2 ^ L) (hH : H < 2 ^ m) (hcL : cL < 2 ^ L) (_hcH : cH < 2 ^ m) :
    (XL + 2 ^ L * H + (if e then cL + 2 ^ L * cH else 0)) % 2 ^ (L + m) =
      (XL + (if e then cL else 0)) % 2 ^ L +
        2 ^ L * ((H + (if e && decide (2 ^ L ≤ XL + cL) then 1 else 0) + (if e then cH else 0)) % 2 ^ m) := by
  rw [pow_add]
  generalize hP : 2 ^ L = P at *
  generalize hQ : 2 ^ m = Q at *
  have hP0 : 0 < P := by rw [← hP]; exact Nat.two_pow_pos _
  have hQ0 : 0 < Q := by rw [← hQ]; exact Nat.two_pow_pos _
  have K : ∀ a z : ℕ, a < P → (a + P * z) % (P * Q) = a + P * (z % Q) := by
    intro a z ha
    have h1 : z % Q < Q := Nat.mod_lt z hQ0
    have h2 : P * (z % Q).succ ≤ P * Q := Nat.mul_le_mul_left P (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at h2
    have hlt : a + P * (z % Q) < P * Q := by omega
    have e1 : a + P * z = (a + P * (z % Q)) + (P * Q) * (z / Q) := by
      conv_lhs => rw [← Nat.mod_add_div z Q]
      ring
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  cases e
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, add_zero]
    have := K XL H hXL
    rw [this, Nat.mod_eq_of_lt hH, Nat.mod_eq_of_lt hXL]
  · simp only [Bool.true_and, decide_eq_true_eq, ite_true]
    obtain ⟨a, y, hsa, ha, hy⟩ : ∃ a y, XL + cL = a + P * y ∧ a < P ∧
        y = (if P ≤ XL + cL then 1 else 0) := by
      refine ⟨(XL + cL) % P, (XL + cL) / P, (Nat.mod_add_div _ _).symm, Nat.mod_lt _ hP0, ?_⟩
      by_cases hle : P ≤ XL + cL
      · rw [ite_eq_left hle]
        have h1 : 1 ≤ (XL + cL) / P := (Nat.le_div_iff_mul_le hP0).2 (by omega)
        have h2 : (XL + cL) / P < 2 := (Nat.div_lt_iff_lt_mul hP0).2 (by omega)
        omega
      · rw [ite_eq_right hle]
        exact Nat.div_eq_of_lt (by omega)
    rw [← hy]
    have e2 : XL + P * H + (cL + P * cH) = a + P * (y + H + cH) := by
      calc _ = (XL + cL) + P * (H + cH) := by ring
        _ = (a + P * y) + P * (H + cH) := by rw [hsa]
        _ = _ := by ring
    rw [e2, K a _ ha, hsa, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    congr 3
    omega

/-! ## N9 base cases -/

theorem sf_base_zero (x : List ℕ) (c : ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hc : c % 2 ^ x.length = 0) :
    run ([] : List QOp) b =
      writeList x ((toNatList x b + (if ctrl.all b then c else 0)) % 2 ^ x.length) b := by
  have hT : toNatList x b < 2 ^ x.length := toNatList_lt _ _
  have : (toNatList x b + (if ctrl.all b then c else 0)) % 2 ^ x.length = toNatList x b := by
    split
    · rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hT]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hT]
  rw [this, sf_wl_self]; rfl

theorem sf_base_one (q : ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hc : c % 2 ^ [q].length ≠ 0) (hnd : ([q] ++ g :: dirty ++ ctrl.toList).Nodup) :
    run (match ctrl with | some k => [QOp.cnot k q] | none => [QOp.x q]) b =
      writeList [q] ((toNatList [q] b + (if ctrl.all b then c else 0)) % 2 ^ [q].length) b := by
  have hc2 : c % 2 = 1 := by
    simp only [List.length_singleton, pow_one] at hc
    omega
  cases ctrl with
  | none =>
    simp only [Option.all_none, ite_true, run, List.foldl, QOp.apply, writeList, toNatList]
    funext r
    by_cases hr : r = q
    · subst hr
      cases h : b r <;> simp [Nat.bit] <;> omega
    · simp [Function.update_of_ne hr]
  | some k =>
    have hkq : k ≠ q := by
      intro hkq
      subst hkq
      simp at hnd
    simp only [Option.all_some, run, List.foldl, QOp.apply, writeList, toNatList, ite_eq_right hkq]
    funext r
    by_cases hr : r = q
    · subst hr
      simp only [Function.update_self, List.length_singleton, pow_one]
      cases h : b r <;> by_cases h2 : b k = true <;> simp [Nat.bit, h2] <;> omega
    · simp [Function.update_of_ne hr]

/-! ## N10 offsetAux main induction -/

theorem sf_ctrl_all_wl (ctrl : Option ℕ) (l : List ℕ) (h : ∀ k ∈ ctrl.toList, k ∉ l) (v : ℕ)
    (b : ModelBasis) : ctrl.all (writeList l v b) = ctrl.all b := by
  cases ctrl with
  | none => rfl
  | some k =>
    simp only [Option.all_some]
    exact sf_wl_not_mem (h k (by simp)) v b

theorem sf_norm_c (T c n : ℕ) (e : Bool) :
    (T + if e then c else 0) % 2 ^ n = (T + if e then c % 2 ^ n else 0) % 2 ^ n := by
  cases e
  · rfl
  · simp only [ite_true]; exact (Nat.add_mod_mod T c (2 ^ n)).symm

theorem sf_offsetAux (hCarry : CarryStmt) (hInc : IncrementStmt) :
    ∀ (fuel : ℕ) (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis),
      x.length ≤ fuel → (x ++ g :: dirty ++ ctrl.toList).Nodup → 1 ≤ dirty.length →
      run (offsetAux fuel x c g dirty ctrl) b =
        writeList x ((toNatList x b + (if ctrl.all b then c else 0)) % 2 ^ x.length) b := by
  intro fuel
  induction fuel with
  | zero =>
    intro x c g dirty ctrl b hlen _ _
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | succ fuel ih =>
    intro x c g dirty ctrl b hlen hnd hd
    simp only [offsetAux]
    by_cases h0 : c % 2 ^ x.length = 0
    · rw [ite_eq_left h0]; exact sf_base_zero x c ctrl b h0
    rw [ite_eq_right h0]
    by_cases h1 : x.length = 1
    · rw [ite_eq_left h1]
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 h1
      cases ctrl with
      | none => exact sf_base_one q c g dirty none b h0 hnd
      | some k => exact sf_base_one q c g dirty (some k) b h0 hnd
    rw [ite_eq_right h1]
    have hn2 : 2 ≤ x.length := by
      by_contra hcon
      have : x.length = 0 := by omega
      apply h0
      rw [this, pow_zero, Nat.mod_one]
    rw [sf_norm_c (toNatList x b) c x.length (ctrl.all b)]
    generalize hc' : c % 2 ^ x.length = c' at h0 ⊢
    have hc'lt : c' < 2 ^ x.length := hc' ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    generalize hL : (x.length + 1) / 2 = L
    generalize hxL : x.take L = xL
    generalize hxH : x.drop L = xH
    have hLn : L ≤ x.length := by omega
    have hlenL : xL.length = L := by rw [← hxL, List.length_take]; omega
    have hlenH : xH.length = x.length - L := by rw [← hxH, List.length_drop]
    have hxe : x = xL ++ xH := by rw [← hxL, ← hxH, List.take_append_drop]
    generalize hcL : c' % 2 ^ L = cL
    generalize hcH : c' / 2 ^ L = cH
    have hcLlt : cL < 2 ^ L := hcL ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    have hc'e : c' = cL + 2 ^ L * cH := by
      rw [← hcL, ← hcH]; exact (Nat.mod_add_div _ _).symm
    have hcHlt : cH < 2 ^ (x.length - L) := by
      rw [← hcH]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add]
      have : L + (x.length - L) = x.length := by omega
      rw [this]; exact hc'lt
    have hLm : L ≤ (x.length - L) + 1 := by omega
    have hmL : x.length - L ≤ L := by omega
    have hLfuel : L ≤ fuel := by omega
    have hmfuel : x.length - L ≤ fuel := by omega
    clear hxL hxH
    subst hxe
    subst hlenL
    have hxLfuel : xL.length ≤ fuel := by omega
    have hxHfuel : xH.length ≤ fuel := by omega
    have hLm' : xL.length ≤ xH.length + 1 := by omega
    have hmL' : xH.length ≤ xL.length := by omega
    have hcHlt' : cH < 2 ^ xH.length := by
      rw [hlenH]; exact hcHlt
    have hcLlt' : cL < 2 ^ xL.length := hcLlt
    obtain ⟨hn1, hn2', hn3, hxLnd, hxHnd, hdisj, hgL, hgH, hk⟩ := sf_nodup_split xL xH dirty g ctrl hnd
    have hd1 : 1 ≤ (xH ++ dirty).length := by rw [List.length_append]; omega
    have hd2 : 1 ≤ (xL ++ dirty).length := by rw [List.length_append]; omega
    rw [sf_run_append, sf_run_append]
    have hP : 0 < 2 ^ xL.length := Nat.two_pow_pos _
    have hs0 : run (if cL = 0 then [] else
        addCarryBit xH g (carry xL cL g (xH ++ dirty) ctrl) (xL ++ dirty)) b =
        writeList xH ((toNatList xH b +
          (if ctrl.all b && decide (2 ^ xL.length ≤ toNatList xL b + cL) then 1 else 0)) % 2 ^ xH.length) b :=
      sf_carryPart hCarry hInc xL xH dirty g cL ctrl b hcLlt' hnd hd hLm' hmL'
    obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = (if ctrl.all b && decide (2 ^ xL.length ≤ toNatList xL b + cL)
        then 1 else 0) := ⟨_, rfl⟩
    rw [← hβ] at hs0
    obtain ⟨V0, hV0⟩ : ∃ V0 : ℕ, V0 = (toNatList xH b + β) % 2 ^ xH.length := ⟨_, rfl⟩
    rw [← hV0] at hs0
    obtain ⟨V1, hV1⟩ : ∃ V1 : ℕ, V1 = (toNatList xL b + (if ctrl.all b then cL else 0)) % 2 ^ xL.length :=
      ⟨_, rfl⟩
    have hs1 : run (offsetAux fuel xL cL g (xH ++ dirty) ctrl) (writeList xH V0 b) =
        writeList xL V1 (writeList xH V0 b) := by
      rw [ih xL cL g (xH ++ dirty) ctrl _ hxLfuel hn1 hd1]
      rw [sf_toNat_wl_disj xL xH hdisj _ b, sf_ctrl_all_wl ctrl xH (fun k hk' => (hk k hk').2.1) _ b, hV1]
    obtain ⟨V2, hV2⟩ : ∃ V2 : ℕ, V2 = (toNatList xH b + β + (if ctrl.all b then cH else 0)) % 2 ^ xH.length :=
      ⟨_, rfl⟩
    have hs2 : run (offsetAux fuel xH cH g (xL ++ dirty) ctrl) (writeList xL V1 (writeList xH V0 b)) =
        writeList xH V2 (writeList xL V1 (writeList xH V0 b)) := by
      rw [ih xH cH g (xL ++ dirty) ctrl _ hxHfuel hn2' hd2]
      rw [sf_toNat_wl_disj xH xL hdisj.symm _ _, sf_toNat_wl xH hxHnd V0 b,
        sf_ctrl_all_wl ctrl xL (fun k hk' => (hk k hk').1) _ _,
        sf_ctrl_all_wl ctrl xH (fun k hk' => (hk k hk').2.1) _ b, hV0, hV2, Nat.mod_mod,
        Nat.mod_add_mod]
    rw [hs0, hs1, hs2]
    rw [sf_wl_comm xL xH hdisj V1 V0 b, sf_wl_wl xH V2 V0 (writeList xL V1 b),
      sf_wl_comm xH xL (List.disjoint_symm hdisj) V2 V1 b]
    rw [List.length_append, toNatList_append, hc'e]
    have hN8 := sf_split_arith xL.length xH.length (toNatList xL b) (toNatList xH b) cL cH (ctrl.all b)
      (toNatList_lt _ _) (toNatList_lt _ _) hcLlt' hcHlt'
    rw [← hβ] at hN8
    rw [hN8, ← hV1, ← hV2, sf_wl_append]
    have hV1lt : V1 < 2 ^ xL.length := by rw [hV1]; exact Nat.mod_lt _ hP
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hV1lt, Nat.add_mul_div_left _ _ hP,
      Nat.div_eq_of_lt hV1lt, Nat.zero_add]

/-! ## N11 -/

theorem offsetStmt_of (_hLow : LowStmt) (_hMcx : McxStmt) (hCarry : CarryStmt) (_hGe : GeConstStmt)
    (_hTak : TakahashiStmt) (hInc : IncrementStmt) : OffsetStmt := by
  intro x c g dirty ctrl b hnd hd
  unfold offset
  exact sf_offsetAux hCarry hInc x.length x c g dirty ctrl b le_rfl hnd hd

/-- lem:nv -/
theorem sf_nonvac :
    ([0, 1, 2, 3, 4] ++ 5 :: [6] ++ (some 7).toList).Nodup ∧ 1 ≤ ([6] : List ℕ).length := by
  decide

end Shor.AF.Quotient.PQ1b

namespace Shor.AF.Quotient

/-- `thm:offset` (P-Q1b), conditional form as the run proved it. -/
theorem offsetStmt_of : LowStmt → McxStmt → CarryStmt → GeConstStmt → TakahashiStmt → IncrementStmt → OffsetStmt :=
  PQ1b.offsetStmt_of

/-- `thm:offset` (P-Q1b), closed with P-Q1a's theorems. -/
theorem offsetStmt : OffsetStmt :=
  PQ1b.offsetStmt_of lowStmt mcxStmt carryStmt geConstStmt takahashiStmt incrementStmt

/-- `lem:nv` (P-Q1b). -/
theorem pQ1b_nonvacuous : ([0, 1, 2, 3, 4] ++ 5 :: [6] ++ (some 7).toList).Nodup ∧ 1 ≤ ([6] : List ℕ).length :=
  PQ1b.sf_nonvac

end Shor.AF.Quotient
