import ForShor.Lowering.Construct.GidneyIncrement
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Arith

/-!
# Correctness of Gidney's one-borrowed-ancilla increment
-/

namespace ForShor.Lowering.Construct.GidneyIncrement

open Shor Shor.AF.Quotient

/-! ## Statements -/

/-- **The increment is `x ↦ x + 1 (mod 2 ^ n)`**, for a register of any width whose qubits and
ancilla are distinct, from any state of the ancilla and of the register. -/
def IncrementCorrectStmt : Prop :=
  ∀ (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis), (v ++ [anc]).Nodup → 1 ≤ v.length →
    run (increment v anc) b = writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b

/-- **The negation is `x ↦ -x (mod 2 ^ n)`**, under the same hypotheses. -/
def NegateCorrectStmt : Prop :=
  ∀ (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis), (v ++ [anc]).Nodup → 1 ≤ v.length →
    run (negate v anc) b =
      writeList v ((2 ^ v.length - Model.toNatList v b % 2 ^ v.length) % 2 ^ v.length) b

/-- The multi-controlled NOT of the construction is correct for any number of borrowed bits: with
at least `ctrls.length - 2` of them it is the library's `mcx`, and the split branch agrees. -/
def McxGCorrectStmt : Prop :=
  ∀ (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (b : Model.ModelBasis),
    (ctrls ++ t :: borrow).Nodup → 1 ≤ borrow.length →
    run (mcxG ctrls t borrow) b = Function.update b t (xor (b t) (ctrls.all b))

/-- The ripple adder of the construction adds: `b ← b + a + c (mod 2 ^ b.length)`, with the carry
chain `c :: a` returned unchanged. -/
def CuccaroAddCorrectStmt : Prop :=
  ∀ (c : ℕ) (a bw : List ℕ) (b : Model.ModelBasis), (c :: a ++ bw).Nodup →
    1 ≤ a.length → a.length + 1 = bw.length →
    run (cuccaroAdd c a bw) b =
      writeList bw ((Model.toNatList bw b + Model.toNatList a b +
        (if b c then 1 else 0)) % 2 ^ bw.length) b

/-- The borrowed-bit increment increments, for any values of the borrowed garbage and carry. -/
def IncBorrowedCorrectStmt : Prop :=
  ∀ (v borrow : List ℕ) (b : Model.ModelBasis), (v ++ borrow).Nodup → 2 ≤ v.length →
    v.length ≤ borrow.length →
    run (incBorrowed v borrow) b = writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b

open Shor.AF.Quotient.PQ1a

/-! ## toolkit -/

theorem sf_gi_cpl_writeList (g l : List ℕ) (hl : l.Nodup) (h : ∀ q ∈ l, q ∉ g) (y : ℕ)
    (b : Model.ModelBasis) :
    sf_cpl g (writeList l y b) = writeList l y (sf_cpl g b) := by
  apply sf_writeList_unique l hl y (sf_cpl g b)
  · intro q hq
    have hq' := sf_writeList_of_not_mem l y b q hq
    have hq'' := sf_writeList_of_not_mem l y (sf_cpl g b) q hq
    simp only [sf_cpl] at *
    rw [hq']
  · rw [Model.toNatList_congr (b' := writeList l y b) (fun q hq => by simp [sf_cpl, h q hq]),
      sf_toNatList_writeList l hl y b]

theorem sf_gi_run_map_cnot (c : ℕ) (v : List ℕ) (hv : v.Nodup) (hc : c ∉ v)
    (b : Model.ModelBasis) :
    run (v.map (fun t => QOp.cnot c t)) b = if b c then sf_cpl v b else b := by
  induction v generalizing b with
  | nil => cases h : b c <;> simp [sf_run_nil] <;> (funext q; simp [sf_cpl])
  | cons t ts ih =>
    rw [List.nodup_cons] at hv
    have hct : c ≠ t := fun e => hc (e ▸ List.mem_cons_self ..)
    have hcs : c ∉ ts := fun e => hc (List.mem_cons_of_mem _ e)
    rw [List.map_cons, sf_run_cons, ih hv.2 hcs, sf_apply_cnot_of_ne c t hct]
    have hbc : Function.update b t (xor (b t) (b c)) c = b c := Function.update_of_ne hct _ _
    rw [hbc]
    cases hb : b c
    · simp
    · simp only [if_true, Bool.xor_true]
      funext q
      by_cases hq : q = t
      · subst hq; simp [sf_cpl, hv.1]
      · by_cases hqs : q ∈ ts <;> simp [sf_cpl, hq, hqs, Function.update_of_ne hq]

theorem sf_gi_mod_cases (N k : ℕ) (h : k < 2 * N) : k % N = if k < N then k else k - N := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem sf_gi_flip_top (v : List ℕ) (hv : v.Nodup) (hn : 1 ≤ v.length) (b : Model.ModelBasis) :
    Model.toNatList v ((QOp.x (v.getD (v.length - 1) 0)).apply b) =
      (Model.toNatList v b + 2 ^ (v.length - 1)) % 2 ^ v.length := by
  obtain ⟨w, t, rfl⟩ : ∃ w t, v = w ++ [t] := by
    rcases List.eq_nil_or_concat v with h | ⟨w, t, h⟩
    · subst h; simp at hn
    · exact ⟨w, t, by simpa using h⟩
  have hl : (w ++ [t]).length - 1 = w.length := by simp
  have hg : (w ++ [t]).getD (w ++ [t]).length.pred 0 = t := by simp
  have hg' : (w ++ [t]).getD ((w ++ [t]).length - 1) 0 = t := by simp
  rw [hg', hl]
  have htw : t ∉ w := by
    intro h; rw [List.nodup_append] at hv; exact hv.2.2 t h t (by simp) rfl
  rw [sf_apply_x, Model.toNatList_append, Model.toNatList_append]
  have e : Model.toNatList w (Function.update b t (!b t)) = Model.toNatList w b :=
    Model.toNatList_congr (fun q hq => Function.update_of_ne (by rintro rfl; exact htw hq) _ _)
  rw [e]
  have hlt := Model.toNatList_lt w b
  simp only [List.length_append, List.length_singleton, Model.toNatList_cons,
    Model.toNatList_nil, Function.update_self, pow_succ]
  generalize 2 ^ w.length = p at hlt ⊢
  cases b t <;> simp [Nat.bit] <;> (rw [sf_gi_mod_cases (p * 2) _ (by omega)]; split_ifs <;> omega)

theorem sf_gi_mod_two_mul (r z P : ℕ) (hr : r < 2) : (r + 2 * z) % (2 * P) = r + 2 * (z % P) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · have h := Nat.div_add_mod z P
    have hs := Nat.mod_lt z hP
    generalize z / P = q at h
    generalize z % P = s at h hs ⊢
    subst h
    rw [show r + 2 * (P * q + s) = (r + 2 * s) + 2 * P * q by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

theorem sf_gi_toNatList_update_of_not_mem (l : List ℕ) (q : ℕ) (h : q ∉ l) (x : Bool)
    (b : Model.ModelBasis) :
    Model.toNatList l (Function.update b q x) = Model.toNatList l b :=
  Model.toNatList_congr (fun r hr => Function.update_of_ne (by rintro rfl; exact h hr) _ _)

theorem sf_gi_toNatList_append (l₁ l₂ : List ℕ) (b : Model.ModelBasis) :
    Model.toNatList (l₁ ++ l₂) b =
      Model.toNatList l₁ b + 2 ^ l₁.length * Model.toNatList l₂ b :=
  Model.toNatList_append l₁ l₂ b

theorem sf_gi_all_iff_toNatList (l : List ℕ) (b : Model.ModelBasis) :
    l.all b = true ↔ Model.toNatList l b = 2 ^ l.length - 1 := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have hp : 0 < 2 ^ qs.length := Nat.two_pow_pos _
    simp only [List.all_cons, Model.toNatList_cons, List.length_cons, pow_succ]
    rw [Bool.and_eq_true, ih]
    cases b q <;> simp [Nat.bit] <;> omega

theorem sf_gi_writeList_congr (l : List ℕ) (hl : l.Nodup) (y : ℕ) (b b' : Model.ModelBasis)
    (h : ∀ q ∉ l, b q = b' q) : writeList l y b = writeList l y b' := by
  symm
  apply sf_writeList_unique l hl y b
  · intro q hq
    rw [sf_writeList_of_not_mem l y b' q hq, h q hq]
  · exact sf_toNatList_writeList l hl y b'

/-! ## multi-controlled NOT, any fuel -/

theorem sf_gi_all_update_of_not_mem (l : List ℕ) (a : ℕ) (x : Bool) (b : Model.ModelBasis)
    (h : a ∉ l) : l.all (Function.update b a x) = l.all b := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    have hq : q ≠ a := fun e => h (e ▸ List.mem_cons_self ..)
    have hs : a ∉ qs := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.all_cons, Function.update_of_ne hq, ih hs]

theorem sf_gi_mcxF_step (f : ℕ) (c1 c2 : List ℕ) (a t : ℕ) (r : List ℕ) (b : Model.ModelBasis)
    (ih : ∀ (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (b : Model.ModelBasis),
      ctrls.length < f → (ctrls ++ t :: borrow).Nodup → 1 ≤ borrow.length →
      run (mcxF f ctrls t borrow) b = Function.update b t (xor (b t) (ctrls.all b)))
    (hl1 : c1.length < f) (hl2 : c2.length + 1 < f) (h1 : 1 ≤ c1.length)
    (hnd : (c1 ++ c2 ++ t :: a :: r).Nodup) :
    run ((mcxF f c1 a (c2 ++ t :: r) ++ mcxF f (c2 ++ [a]) t (c1 ++ r)) ++
        (mcxF f c1 a (c2 ++ t :: r) ++ mcxF f (c2 ++ [a]) t (c1 ++ r))) b =
      Function.update b t (xor (b t) ((c1 ++ c2).all b)) := by
  have hp1 : (c1 ++ a :: (c2 ++ t :: r)).Nodup :=
    (List.perm_iff_count.2 (fun x => by simp [List.count_cons, List.count_append]; omega)).nodup_iff.2 hnd
  have hp2 : ((c2 ++ [a]) ++ t :: (c1 ++ r)).Nodup :=
    (List.perm_iff_count.2 (fun x => by simp [List.count_cons, List.count_append]; omega)).nodup_iff.2 hnd
  have hat : a ≠ t := by
    intro e; subst e
    have := List.nodup_cons.1 (List.nodup_append.1 hnd).2.1
    exact this.1 (by simp)
  have hac1 : a ∉ c1 := by
    intro h; rw [List.nodup_append] at hp1; exact hp1.2.2 a h a (by simp) rfl
  have hac2 : a ∉ c2 := by
    intro h; exact (List.nodup_cons.1 (List.nodup_append.1 hp1).2.1).1 (by simp [h])
  have htc1 : t ∉ c1 := by
    intro h; rw [List.nodup_append] at hp1; exact hp1.2.2 t h t (by simp) rfl
  have htc2 : t ∉ c2 := by
    intro h; rw [List.nodup_append] at hp2; exact hp2.2.2 t (by simp [h]) t (by simp) rfl
  have half : ∀ b : Model.ModelBasis,
      run (mcxF f c1 a (c2 ++ t :: r) ++ mcxF f (c2 ++ [a]) t (c1 ++ r)) b =
        Function.update (Function.update b a (xor (b a) (c1.all b))) t
          (xor (b t) (c2.all b && xor (b a) (c1.all b))) := by
    intro b
    rw [sf_run_append, ih c1 a _ b hl1 hp1 (by simp; omega),
      ih (c2 ++ [a]) t _ _ (by simpa using hl2) hp2 (by simp; omega)]
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Function.update_self, Function.update_of_ne hat.symm,
      sf_gi_all_update_of_not_mem c2 a _ b hac2]
  rw [sf_run_append, half, half]
  have e1 : c1.all (Function.update (Function.update b a (xor (b a) (c1.all b))) t
      (xor (b t) (c2.all b && xor (b a) (c1.all b)))) = c1.all b := by
    rw [sf_gi_all_update_of_not_mem _ _ _ _ htc1, sf_gi_all_update_of_not_mem _ _ _ _ hac1]
  have e2 : c2.all (Function.update (Function.update b a (xor (b a) (c1.all b))) t
      (xor (b t) (c2.all b && xor (b a) (c1.all b)))) = c2.all b := by
    rw [sf_gi_all_update_of_not_mem _ _ _ _ htc2, sf_gi_all_update_of_not_mem _ _ _ _ hac2]
  rw [e1, e2, List.all_append]
  simp only [Function.update_self, Function.update_of_ne hat, Function.update_of_ne hat.symm]
  funext q
  by_cases hqt : q = t
  · subst hqt
    simp only [Function.update_self]
    cases b a <;> cases c1.all b <;> cases c2.all b <;> cases b q <;> rfl
  · by_cases hqa : q = a
    · subst hqa
      simp only [Function.update_of_ne hqt, Function.update_self]
      cases b q <;> cases c1.all b <;> rfl
    · simp [Function.update_of_ne hqt, Function.update_of_ne hqa]

theorem sf_gi_mcxF (f : ℕ) (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (b : Model.ModelBasis)
    (hf : ctrls.length < f) (hnd : (ctrls ++ t :: borrow).Nodup) (hb : 1 ≤ borrow.length) :
    run (mcxF f ctrls t borrow) b = Function.update b t (xor (b t) (ctrls.all b)) := by
  induction f generalizing ctrls t borrow b with
  | zero => omega
  | succ f ih =>
    by_cases hk : ctrls.length ≤ borrow.length + 2
    · simp only [mcxF, if_pos hk]
      exact PQ1a.mcxStmt ctrls t borrow b hnd (by omega)
    · cases borrow with
      | nil => simp at hb
      | cons a r =>
        simp only [mcxF, if_neg hk, List.headD_cons, List.tail_cons]
        simp only [List.length_cons] at hk hb
        have hn := hnd
        have hlen1 : (ctrls.take ((ctrls.length + 1) / 2)).length = (ctrls.length + 1) / 2 := by
          simp; omega
        have hlen2 : (ctrls.drop ((ctrls.length + 1) / 2)).length =
            ctrls.length - (ctrls.length + 1) / 2 := by simp
        have := sf_gi_mcxF_step (f := f) (ctrls.take ((ctrls.length + 1) / 2))
          (ctrls.drop ((ctrls.length + 1) / 2)) a t r b ih (by omega) (by omega) (by omega)
          (by rwa [List.take_append_drop])
        rwa [List.take_append_drop] at this

/-- C3. -/
theorem mcxG_correct : McxGCorrectStmt := by
  intro ctrls t borrow b hnd hb
  exact sf_gi_mcxF _ ctrls t borrow b (Nat.lt_succ_self _) hnd hb

/-! ## ripple adder and subtractor -/
set_option linter.unusedSimpArgs false


theorem sf_gi_a_maj_succ (c a0 b0 : ℕ) (as bs : List ℕ) (i : ℕ) :
    majGates c (a0 :: as) (b0 :: bs) (i + 1) = majGates a0 as bs i := by
  simp [majGates]

theorem sf_gi_a_uma_succ (c a0 b0 : ℕ) (as bs : List ℕ) (i : ℕ) :
    umaGates c (a0 :: as) (b0 :: bs) (i + 1) = umaGates a0 as bs i := by
  simp [umaGates]

theorem sf_gi_add_cons (c a0 b0 : ℕ) (as bs : List ℕ) (h : as ≠ []) :
    cuccaroAdd c (a0 :: as) (b0 :: bs) =
      majGates c (a0 :: as) (b0 :: bs) 0 ++ cuccaroAdd a0 as bs ++
        umaGates c (a0 :: as) (b0 :: bs) 0 := by
  obtain ⟨a1, as', rfl⟩ := List.exists_cons_of_ne_nil h
  unfold cuccaroAdd
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.reverse_cons, List.flatMap_append, ← List.map_reverse, List.flatMap_map]
  simp only [Function.comp_def, sf_gi_a_maj_succ, sf_gi_a_uma_succ,
    List.flatMap_singleton, List.length_cons, List.getD_cons_succ, List.append_assoc,
    List.cons_append, Nat.add_sub_cancel]

theorem sf_gi_a_maj0 (c a0 b0 : ℕ) (as bs : List ℕ) (h1 : c ≠ a0) (h2 : b0 ≠ a0) (h3 : c ≠ b0)
    (s : Model.ModelBasis) :
    run (majGates c (a0 :: as) (b0 :: bs) 0) s =
      Function.update (Function.update (Function.update s b0 (xor (s b0) (s a0))) c
        (xor (s c) (s a0))) a0 (xor (s a0) ((xor (s c) (s a0)) && (xor (s b0) (s a0)))) := by
  simp only [majGates, run, List.foldl_cons, List.foldl_nil, List.getD_cons_zero]
  rw [sf_apply_cnot_of_ne _ _ h2.symm, sf_apply_cnot_of_ne _ _ h1.symm,
    sf_apply_tof_of_ne _ _ _ h3 h1 h2]
  simp [Function.update_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem sf_gi_a_uma0 (c a0 b0 : ℕ) (as bs : List ℕ) (h1 : c ≠ a0) (h2 : b0 ≠ a0) (h3 : c ≠ b0)
    (s : Model.ModelBasis) :
    run (umaGates c (a0 :: as) (b0 :: bs) 0) s =
      Function.update (Function.update (Function.update s a0
        (xor (s a0) (s c && s b0))) c
        (xor (s c) (xor (s a0) (s c && s b0)))) b0
        (xor (s b0) (xor (s c) (xor (s a0) (s c && s b0)))) := by
  simp only [umaGates, run, List.foldl_cons, List.foldl_nil, List.getD_cons_zero]
  rw [sf_apply_tof_of_ne _ _ _ h3 h1 h2, sf_apply_cnot_of_ne _ _ h1.symm,
    sf_apply_cnot_of_ne _ _ h3]
  simp [Function.update_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem sf_gi_a_bool (B A C : Bool) :
    (if B then 1 else 0) + (if A then 1 else 0) + (if C then 1 else 0) =
      (if xor (xor B A) C then 1 else 0) +
        2 * (if (xor A ((xor C A) && (xor B A))) then 1 else 0) := by
  cases B <;> cases A <;> cases C <;> rfl

theorem sf_gi_a_step (c a0 b0 : ℕ) (as bs : List ℕ) (b s2 : Model.ModelBasis)
    (hnd : (c :: a0 :: as ++ b0 :: bs).Nodup)
    (hs2 : s2 = writeList bs
      ((Model.toNatList bs (run (majGates c (a0 :: as) (b0 :: bs) 0) b) +
        Model.toNatList as (run (majGates c (a0 :: as) (b0 :: bs) 0) b) +
        (if (run (majGates c (a0 :: as) (b0 :: bs) 0) b) a0 then 1 else 0)) % 2 ^ bs.length)
      (run (majGates c (a0 :: as) (b0 :: bs) 0) b)) :
    run (umaGates c (a0 :: as) (b0 :: bs) 0) s2 =
      writeList (b0 :: bs) ((Model.toNatList (b0 :: bs) b + Model.toNatList (a0 :: as) b +
        (if b c then 1 else 0)) % 2 ^ (b0 :: bs).length) b := by
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
    not_or] at hnd
  obtain ⟨⟨h1, hcas, h3, hcbs⟩, ⟨ha0as, h2', ha0bs⟩, has, ⟨hb0bs, hbs⟩, hdisj⟩ := hnd
  have h2 : b0 ≠ a0 := fun e => h2' e.symm
  have h1' : a0 ≠ c := fun e => h1 e.symm
  have h3' : b0 ≠ c := fun e => h3 e.symm
  have hmaj := sf_gi_a_maj0 c a0 b0 as bs h1 h2 h3 b
  set s1 := run (majGates c (a0 :: as) (b0 :: bs) 0) b with hs1
  have hb0as : b0 ∉ as := fun hm => hdisj b0 hm b0 (Or.inl rfl) rfl |>.elim
  have hs1c : s1 c = xor (b c) (b a0) := by
    rw [hmaj]; simp [Function.update_of_ne, h1, h3, h2, h1', h2', h3']
  have hs1b : s1 b0 = xor (b b0) (b a0) := by
    rw [hmaj]; simp [Function.update_of_ne, h1, h3, h2, h1', h2', h3']
  have hs1a : s1 a0 = xor (b a0) ((xor (b c) (b a0)) && (xor (b b0) (b a0))) := by
    rw [hmaj]; simp
  have hs1q : ∀ q, q ≠ a0 → q ≠ c → q ≠ b0 → s1 q = b q := by
    intro q hq1 hq2 hq3
    rw [hmaj]; simp [Function.update_of_ne, hq1, hq2, hq3]
  have hnd0 : (b0 :: bs).Nodup := List.nodup_cons.2 ⟨hb0bs, hbs⟩
  have e2c : s2 c = xor (b c) (b a0) := by
    rw [hs2, sf_writeList_of_not_mem _ _ _ _ hcbs, hs1c]
  have e2b : s2 b0 = xor (b b0) (b a0) := by
    rw [hs2, sf_writeList_of_not_mem _ _ _ _ hb0bs, hs1b]
  have e2a : s2 a0 = xor (b a0) ((xor (b c) (b a0)) && (xor (b b0) (b a0))) := by
    rw [hs2, sf_writeList_of_not_mem _ _ _ _ ha0bs, hs1a]
  have e2q : ∀ q, q ∉ bs → q ≠ a0 → q ≠ c → q ≠ b0 → s2 q = b q := by
    intro q h0 h1' h2' h3'
    rw [hs2, sf_writeList_of_not_mem _ _ _ _ h0, hs1q q h1' h2' h3']
  rw [sf_gi_a_uma0 c a0 b0 as bs h1 h2 h3]
  apply sf_writeList_unique (b0 :: bs) hnd0 _ b
  · intro q hq
    simp only [List.mem_cons, not_or] at hq
    by_cases hqc : q = c
    · subst hqc
      simp [Function.update_of_ne, h1, h3, h1', h3', h2, h2', hq.1, e2c, e2b, e2a]
    · by_cases hqa : q = a0
      · subst hqa
        simp [Function.update_of_ne, h1, h3, h1', h3', h2, h2', hq.1, e2c, e2b, e2a]
      · simp [Function.update_of_ne, hqc, hqa, hq.1]
        exact e2q q hq.2 hqa hqc hq.1
  · have hcg : Model.toNatList bs (Function.update (Function.update (Function.update s2 a0
        (xor (s2 a0) (s2 c && s2 b0))) c
        (xor (s2 c) (xor (s2 a0) (s2 c && s2 b0)))) b0
        (xor (s2 b0) (xor (s2 c) (xor (s2 a0) (s2 c && s2 b0))))) = Model.toNatList bs s2 := by
      apply Model.toNatList_congr
      intro q hq
      have q1 : q ≠ a0 := fun e => ha0bs (e ▸ hq)
      have q2 : q ≠ c := fun e => hcbs (e ▸ hq)
      have q3 : q ≠ b0 := fun e => hb0bs (e ▸ hq)
      simp [Function.update_of_ne, q1, q2, q3]
    have w1 : Model.toNatList bs s1 = Model.toNatList bs b := by
      apply Model.toNatList_congr
      intro q hq
      exact hs1q q (fun e => ha0bs (e ▸ hq)) (fun e => hcbs (e ▸ hq)) (fun e => hb0bs (e ▸ hq))
    have w2 : Model.toNatList as s1 = Model.toNatList as b := by
      apply Model.toNatList_congr
      intro q hq
      exact hs1q q (fun e => ha0as (e ▸ hq)) (fun e => hcas (e ▸ hq)) (fun e => hb0as (e ▸ hq))
    have hY : Model.toNatList bs s2 = (Model.toNatList bs b + Model.toNatList as b +
        (if (xor (b a0) ((xor (b c) (b a0)) && (xor (b b0) (b a0)))) then 1 else 0)) %
          2 ^ bs.length := by
      rw [hs2, sf_toNatList_writeList bs hbs, w1, w2, hs1a, Nat.mod_mod]
    rw [Model.toNatList_cons, hcg, hY]
    simp only [Function.update_self, e2c, e2b, e2a, List.length_cons, Model.toNatList_cons]
    have hbit : ∀ (x : Bool) (n : ℕ), Nat.bit x n = (if x then 1 else 0) + 2 * n := by
      intro x n; cases x <;> simp [Nat.bit] <;> omega
    have hB := sf_gi_a_bool (b b0) (b a0) (b c)
    rw [hbit, hbit, hbit, pow_succ, mul_comm (2 ^ bs.length) 2]
    have hZ : ∀ B A C : Bool, xor (xor B A) (xor (xor C A) (xor (xor A ((xor C A) && (xor B A)))
        ((xor C A) && (xor B A)))) = xor (xor B A) C := by decide
    rw [hZ]
    have hr : (if (xor (xor (b b0) (b a0)) (b c)) = true then 1 else 0) < 2 := by
      split_ifs <;> omega
    generalize (if (xor (xor (b b0) (b a0)) (b c)) = true then 1 else 0) = r at hB hr ⊢
    generalize (if (xor (b a0) ((xor (b c) (b a0)) && (xor (b b0) (b a0)))) = true then 1 else 0)
      = mn at hB ⊢
    generalize (if b b0 = true then 1 else 0) = Bn at hB ⊢
    generalize (if b a0 = true then 1 else 0) = An at hB ⊢
    generalize (if b c = true then 1 else 0) = Cn at hB ⊢
    generalize Model.toNatList bs b = Y
    generalize Model.toNatList as b = X
    have e : Bn + 2 * Y + (An + 2 * X) + Cn = r + 2 * (Y + X + mn) := by omega
    rw [e, sf_gi_mod_two_mul r _ _ hr]
    have hp : 0 < 2 ^ bs.length := by positivity
    have := Nat.mod_lt (Y + X + mn) hp
    symm
    apply Nat.mod_eq_of_lt
    omega

theorem sf_gi_add_one (c a0 b0 b1 : ℕ) :
    cuccaroAdd c [a0] [b0, b1] =
      majGates c [a0] [b0, b1] 0 ++ [QOp.cnot a0 b1] ++ umaGates c [a0] [b0, b1] 0 := by
  simp [cuccaroAdd, majGates, umaGates]

/-- C4. -/
theorem cuccaroAdd_correct : CuccaroAddCorrectStmt := by
  intro c a bw b hnd ha hlen
  induction a generalizing c bw b with
  | nil => simp at ha
  | cons a0 as ih =>
    cases bw with
    | nil => simp at hlen
    | cons b0 bs =>
      by_cases has : as = []
      · subst has
        obtain ⟨b1, rfl⟩ : ∃ b1, bs = [b1] := by
          match bs, hlen with
          | [b1], _ => exact ⟨b1, rfl⟩
        rw [sf_gi_add_one, sf_run_append, sf_run_append]
        apply sf_gi_a_step c a0 b0 [] [b1] b _ hnd
        simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_cons,
          List.mem_append, not_or] at hnd
        have hne : a0 ≠ b1 := by simp_all
        rw [run, List.foldl_cons, List.foldl_nil, sf_apply_cnot_of_ne _ _ hne]
        simp only [writeList, Model.toNatList_cons, Model.toNatList_nil, List.length_cons,
          List.length_nil]
        funext q
        by_cases hq : q = b1
        · subst hq
          simp
          cases (run (majGates c [a0] [b0, q] 0) b) q <;>
            cases (run (majGates c [a0] [b0, q] 0) b) a0 <;> simp [Nat.bit]
        · simp [Function.update_of_ne hq]
      · rw [sf_gi_add_cons c a0 b0 as bs has, sf_run_append, sf_run_append]
        apply sf_gi_a_step c a0 b0 as bs b _ hnd
        apply ih
        · exact List.Nodup.sublist (List.Sublist.append (List.sublist_cons_self c _)
            (List.sublist_cons_self b0 bs)) hnd
        · exact List.length_pos_iff.2 has
        · simpa using hlen

theorem sf_gi_cuccaroSub (c : ℕ) (a bw : List ℕ) (b : Model.ModelBasis)
    (hnd : (c :: a ++ bw).Nodup) (ha : 1 ≤ a.length) (hlen : a.length + 1 = bw.length) :
    run (cuccaroSub c a bw) b =
      writeList bw ((Model.toNatList bw b + 2 ^ bw.length -
        (Model.toNatList a b + (if b c then 1 else 0))) % 2 ^ bw.length) b := by
  have hnd' := hnd
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hnd'
  obtain ⟨⟨hca, hcbw⟩, hanod, hbwnod, hdisj⟩ := hnd'
  have hadd := cuccaroAdd_correct
  unfold CuccaroAddCorrectStmt at hadd
  set cb : ℕ := if b c = true then 1 else 0 with hcb
  set X := Model.toNatList a b with hX
  set Y := Model.toNatList bw b with hY
  set N := 2 ^ bw.length with hN
  have hXlt : X < 2 ^ a.length := Model.toNatList_lt a b
  have hNP : N = 2 * 2 ^ a.length := by rw [hN, ← hlen, pow_succ]; ring
  have hYlt : Y < N := Model.toNatList_lt bw b
  have hcb2 : cb ≤ 1 := by rw [hcb]; split_ifs <;> omega
  have hPpos : 0 < 2 ^ a.length := by positivity
  set y := (Y + N - (X + cb)) % N with hy
  have hylt : y < N := Nat.mod_lt _ (by omega)
  set b' := writeList bw y b with hb'
  have hb'c : b' c = b c := sf_writeList_of_not_mem _ _ _ _ hcbw
  have hb'a : Model.toNatList a b' = X :=
    sf_toNatList_writeList_of_disjoint bw a (fun q hq hqb => hdisj q hq q hqb rfl) y b
  have hb'w : Model.toNatList bw b' = y := by
    rw [hb', sf_toNatList_writeList bw hbwnod, ← hN, Nat.mod_eq_of_lt hylt]
  have hnd2 : (c :: a ++ bw).Nodup := hnd
  have h1 := hadd c a bw b' hnd2 ha hlen
  rw [hb'c, hb'a, hb'w, ← hcb] at h1
  have harith : (y + X + cb) % N = Y := by
    have hk := sf_gi_mod_cases N (Y + N - (X + cb)) (by omega)
    rw [← hy] at hk
    by_cases hk1 : Y + N - (X + cb) < N
    · rw [if_pos hk1] at hk
      have : y + X + cb = Y + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hYlt]
    · rw [if_neg hk1] at hk
      have : y + X + cb = Y := by omega
      rw [this, Nat.mod_eq_of_lt hYlt]
  rw [← hN] at h1
  rw [harith, hb', sf_writeList_writeList, hY, sf_writeList_toNatList bw hbwnod] at h1
  have key : run (cuccaroSub c a bw) b = b' := by
    have := sf_run_inv_run (cuccaroAdd c a bw) b'
    rw [h1] at this
    exact this
  rw [key]

/-! ## increment with `n` borrowed bits -/

theorem sf_gi_a_arith (N P x G cb y1 y2 y4 y6 z : ℕ) (hN : N = 2 * P) (hP : 2 ≤ P) (hx : x < N)
    (hG : G < P) (hcb : cb ≤ 1)
    (h1 : y1 = if cb = 1 then N - 1 - x else x)
    (h2 : y2 = (y1 + N - (G + cb)) % N)
    (h4 : y4 = (y2 + N - ((P - 1 - G) + cb)) % N)
    (h6 : y6 = (y4 + P) % N)
    (hz : z = if cb = 1 then N - 1 - y6 else y6) : z = (x + 1) % N := by
  have l2 : y2 < N := by rw [h2]; exact Nat.mod_lt _ (by omega)
  have l4 : y4 < N := by rw [h4]; exact Nat.mod_lt _ (by omega)
  have l6 : y6 < N := by rw [h6]; exact Nat.mod_lt _ (by omega)
  have e2 := sf_gi_mod_cases N (y1 + N - (G + cb)) (by split_ifs at h1 <;> omega)
  have e4 := sf_gi_mod_cases N (y2 + N - ((P - 1 - G) + cb)) (by omega)
  have e6 := sf_gi_mod_cases N (y4 + P) (by omega)
  have e7 := sf_gi_mod_cases N (x + 1) (by omega)
  rw [← h2] at e2
  rw [← h4] at e4
  rw [← h6] at e6
  split_ifs at h1 hz e2 e4 e6 e7 <;> omega

theorem sf_gi_a_K (v : List ℕ) (c : ℕ) (hv : v.Nodup) (hc : c ∉ v) (s : Model.ModelBasis) :
    run (v.map (fun t => QOp.cnot c t)) s =
      writeList v (if s c then 2 ^ v.length - 1 - Model.toNatList v s else Model.toNatList v s) s := by
  rw [sf_gi_run_map_cnot c v hv hc]
  have hlt := Model.toNatList_lt v s
  have hpos : 0 < 2 ^ v.length := by positivity
  by_cases h : s c = true
  · simp only [h, if_true]
    apply sf_writeList_unique v hv _ s _
    · intro q hq; simp [sf_cpl, hq]
    · rw [sf_toNatList_cpl v hv s, Nat.mod_eq_of_lt (by omega)]
  · have h' : s c = false := by simpa using h
    simp only [h', Bool.false_eq_true, if_false]
    apply sf_writeList_unique v hv _ s _
    · intro q hq; rfl
    · rw [Nat.mod_eq_of_lt hlt]

theorem sf_gi_a_sub (v g : List ℕ) (c : ℕ) (hnd : (c :: g ++ v).Nodup)
    (hlen : g.length + 1 = v.length) (hg : 1 ≤ g.length) (D : Model.ModelBasis) (y : ℕ)
    (hy : y < 2 ^ v.length) :
    run (cuccaroSub c g v) (writeList v y D) =
      writeList v ((y + 2 ^ v.length -
        (Model.toNatList g D + (if D c then 1 else 0))) % 2 ^ v.length) D := by
  have hnd' := hnd
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hnd'
  obtain ⟨⟨hca, hcv⟩, hgn, hvn, hdisj⟩ := hnd'
  have h := sf_gi_cuccaroSub c g v (writeList v y D) hnd hg hlen
  rw [sf_toNatList_writeList v hvn, Nat.mod_eq_of_lt hy,
    sf_toNatList_writeList_of_disjoint v g (fun q hq hqv => hdisj q hq q hqv rfl),
    sf_writeList_of_not_mem v y D c hcv, sf_writeList_writeList] at h
  exact h

theorem sf_gi_a_arith' (N P x G y1 y2 y4 y6 z : ℕ) (β : Bool) (hN : N = 2 * P) (hP : 2 ≤ P)
    (hx : x < N) (hG : G < P)
    (h1 : y1 = if β = true then N - 1 - x else x)
    (h2 : y2 = (y1 + N - (G + (if β = true then 1 else 0))) % N)
    (h4 : y4 = (y2 + N - ((P - 1 - G) + (if β = true then 1 else 0))) % N)
    (h6 : y6 = (y4 + P) % N)
    (hz : z = if β = true then N - 1 - y6 else y6) : z = (x + 1) % N :=
  sf_gi_a_arith N P x G (if β = true then 1 else 0) y1 y2 y4 y6 z hN hP hx hG
    (by split_ifs <;> omega) (by rw [h1]; cases β <;> simp) h2 h4 h6
    (by rw [hz]; cases β <;> simp)

theorem sf_gi_a_inc (v g : List ℕ) (c : ℕ) (hnd : (c :: g ++ v).Nodup)
    (hlen : g.length + 1 = v.length) (hg : 1 ≤ g.length) (b : Model.ModelBasis) :
    run (v.map (fun t => QOp.cnot c t) ++ cuccaroSub c g v ++ g.map QOp.x ++ cuccaroSub c g v ++
      g.map QOp.x ++ [QOp.x (v.getD (v.length - 1) 0)] ++ v.map (fun t => QOp.cnot c t)) b =
      writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b := by
  have hnd' := hnd
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    not_or] at hnd'
  obtain ⟨⟨hcg, hcv⟩, hgn, hvn, hdisj⟩ := hnd'
  have hgv : ∀ q ∈ v, q ∉ g := fun q hq hqg => hdisj q hqg q hq rfl
  have hN : 2 ^ v.length = 2 * 2 ^ g.length := by rw [← hlen, pow_succ]; ring
  have hP : 2 ≤ 2 ^ g.length := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g.length := Nat.pow_le_pow_right (by norm_num) hg
  have hx := Model.toNatList_lt v b
  have hG := Model.toNatList_lt g b
  have hvlen : 1 ≤ v.length := by omega
  have htmem : v.getD (v.length - 1) 0 ∈ v := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  simp only [sf_run_append]
  rw [sf_gi_a_K v c hvn hcv b]
  set N := 2 ^ v.length with hNdef
  set P := 2 ^ g.length with hPdef
  set x := Model.toNatList v b with hxdef
  set G := Model.toNatList g b with hGdef
  set y1 := (if b c then N - 1 - x else x) with hy1def
  have hy1 : y1 < N := by rw [hy1def]; split_ifs <;> omega
  rw [sf_gi_a_sub v g c hnd hlen hg b y1 hy1]
  set y2 := (y1 + N - (G + if b c then 1 else 0)) % N with hy2def
  have hy2 : y2 < N := Nat.mod_lt _ (by omega)
  rw [sf_run_map_x g hgn (writeList v y2 b), sf_gi_cpl_writeList g v hvn hgv]
  rw [sf_gi_a_sub v g c hnd hlen hg _ y2 hy2]
  rw [sf_toNatList_cpl g hgn b]
  have hcc : sf_cpl g b c = b c := by simp [sf_cpl, hcg]
  rw [hcc]
  set y4 := (y2 + N - (P - 1 - G + if b c then 1 else 0)) % N with hy4def
  have hy4 : y4 < N := Nat.mod_lt _ (by omega)
  rw [sf_run_map_x g hgn (writeList v y4 (sf_cpl g b)), sf_gi_cpl_writeList g v hvn hgv,
    sf_cpl_cpl]
  set y6 := (y4 + P) % N with hy6def
  have hy6 : y6 < N := Nat.mod_lt _ (by omega)
  have hn1 : v.length - 1 = g.length := by omega
  have h6 : (QOp.x (v.getD (v.length - 1) 0)).apply (writeList v y4 b) = writeList v y6 b := by
    apply sf_writeList_unique v hvn _ b
    · intro q hq
      have hqt : q ≠ v.getD (v.length - 1) 0 := fun e => hq (e ▸ htmem)
      rw [sf_apply_x, Function.update_of_ne hqt]
      exact sf_writeList_of_not_mem v y4 b q hq
    · rw [sf_gi_flip_top v hvn hvlen, sf_toNatList_writeList v hvn, hn1, ← hNdef, ← hPdef,
        Nat.mod_eq_of_lt hy4, Nat.mod_eq_of_lt hy6]
  rw [sf_run_cons, sf_run_nil, h6, sf_gi_a_K v c hvn hcv, sf_writeList_of_not_mem v _ b c hcv,
    sf_toNatList_writeList v hvn, ← hNdef, Nat.mod_eq_of_lt hy6, sf_writeList_writeList]
  congr 1
  exact sf_gi_a_arith' N P x G y1 y2 y4 y6 _ (b c) hN hP hx hG hy1def hy2def hy4def hy6def rfl

/-- C5. -/
theorem incBorrowed_correct : IncBorrowedCorrectStmt := by
  intro v borrow b hnd h2 hb
  unfold incBorrowed
  have hlt : v.length - 1 < borrow.length := by omega
  have hdrop := List.drop_eq_getElem_cons hlt
  have hc : borrow.getD (v.length - 1) 0 = borrow[v.length - 1] :=
    List.getD_eq_getElem _ _ hlt
  have hsplit := List.take_append_drop (v.length - 1) borrow
  rw [hdrop] at hsplit
  have hnd' : (v ++ (borrow.take (v.length - 1) ++
      borrow[v.length - 1] :: borrow.drop (v.length - 1 + 1))).Nodup := by
    rw [hsplit]; exact hnd
  have hnd2 : (borrow.getD (v.length - 1) 0 :: borrow.take (v.length - 1) ++ v).Nodup := by
    rw [hc]
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      not_or] at hnd' ⊢
    obtain ⟨hv, ⟨hg, -, hgc⟩, hd⟩ := hnd'
    refine ⟨⟨fun hm => hgc _ hm _ (Or.inl rfl) rfl, fun hm => hd _ hm _ (Or.inr (Or.inl rfl)) rfl⟩,
      hg, hv, fun a ha w hw => fun e => hd w hw a (Or.inl ha) e.symm⟩
  exact sf_gi_a_inc v (borrow.take (v.length - 1)) (borrow.getD (v.length - 1) 0) hnd2
    (by simp; omega) (by simp; omega) b

/-! ## at most three bits -/

theorem sf_gi_incF_small (f : ℕ) (v borrow : List ℕ) (b : Model.ModelBasis)
    (h1 : 1 ≤ v.length) (h3 : v.length ≤ 3) (hb : 1 ≤ borrow.length)
    (hnd : (v ++ borrow).Nodup) :
    run (incF (f + 1) v borrow) b =
      writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b := by
  have hvnd : v.Nodup := hnd.of_append_left
  have hdisj : ∀ q ∈ v, q ∉ borrow := fun q hq hq' => (List.nodup_append.1 hnd).2.2 q hq q hq' rfl
  have hmx : ∀ (c : List ℕ) (t : ℕ) (b' : Model.ModelBasis), (c ++ t :: borrow).Nodup →
      run (mcxG c t borrow) b' = Function.update b' t (xor (b' t) (c.all b')) :=
    fun c t b' h => mcxG_correct c t borrow b' h hb
  simp only [incF, if_pos h3]
  have hlen : v.length = 1 ∨ v.length = 2 ∨ v.length = 3 := by omega
  rcases hlen with hl | hl | hl
  · obtain ⟨x0, rfl⟩ := List.length_eq_one_iff.1 hl
    simp only [List.length_singleton, List.range_one, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_zero,
      List.getD_cons_zero]
    rw [hmx [] x0 b (by simpa using hnd)]
    apply sf_writeList_unique _ hvnd
    · intro q hq
      simp at hq
      exact Function.update_of_ne hq _ _
    · simp [Model.toNatList]
      cases b x0 <;> simp [Nat.bit]
  · obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.1 hl
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    have e : (List.range [x0, x1].length).reverse.flatMap (fun i => mcxG (([x0, x1] : List ℕ).take i) (([x0,x1] : List ℕ).getD i 0) borrow) = mcxG [x0] x1 borrow ++ mcxG [] x0 borrow := by
      simp [List.range_succ]
    rw [e, sf_run_append, hmx [x0] x1 _ (by simp; tauto), hmx [] x0 _ (by simp; tauto)]
    apply sf_writeList_unique _ hvnd
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [Function.update_of_ne hq.1, Function.update_of_ne hq.2]
    · have h01 : x1 ≠ x0 := fun h => hnd.1.1 h.symm
      simp [Model.toNatList, Function.update_of_ne h01, hnd.1.1]
      cases b x0 <;> cases b x1 <;> simp [Nat.bit]
  · obtain ⟨x0, x1, x2, rfl⟩ := List.length_eq_three.1 hl
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    have e : (List.range [x0, x1, x2].length).reverse.flatMap (fun i => mcxG (([x0, x1, x2] : List ℕ).take i) (([x0,x1,x2] : List ℕ).getD i 0) borrow) = mcxG [x0, x1] x2 borrow ++ mcxG [x0] x1 borrow ++ mcxG [] x0 borrow := by
      simp [List.range_succ]
    rw [e, sf_run_append, sf_run_append, hmx [x0, x1] x2 _ (by simp; tauto), hmx [x0] x1 _ (by simp; tauto), hmx [] x0 _ (by simp; tauto)]
    apply sf_writeList_unique _ hvnd
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      simp [Function.update_of_ne hq.1, Function.update_of_ne hq.2.1, Function.update_of_ne hq.2.2]
    · have h10 : x1 ≠ x0 := fun h => hnd.1.1 h.symm
      have h20 : x2 ≠ x0 := fun h => hnd.1.2.1 h.symm
      have h21 : x2 ≠ x1 := fun h => hnd.2.1.1 h.symm
      simp [Model.toNatList, Function.update_of_ne h10, Function.update_of_ne h20,
        Function.update_of_ne h21, hnd.1.1, hnd.1.2.1, hnd.2.1.1]
      cases b x0 <;> cases b x1 <;> cases b x2 <;> simp [Nat.bit]

/-! ## at least `n - 1` borrowed bits -/

theorem sf_gi_incF_near (F : ℕ) (v borrow : List ℕ) (b : Model.ModelBasis)
    (h1 : 1 ≤ v.length) (hb : 1 ≤ borrow.length) (hnd : (v ++ borrow).Nodup)
    (hnear : v.length ≤ borrow.length + 1) (hF : v.length < F) :
    run (incF F v borrow) b = writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b := by
  induction F generalizing v borrow b with
  | zero => omega
  | succ f ih =>
    by_cases hn3 : v.length ≤ 3
    · exact sf_gi_incF_small f v borrow b h1 hn3 hb hnd
    by_cases hbor : v.length ≤ borrow.length
    · rw [incF_bor f v borrow hn3 hbor]
      exact incBorrowed_correct v borrow b hnd (by omega) hbor
    have hb1 : v.length - 1 ≤ borrow.length := by omega
    rw [incF_peel f v borrow hn3 hbor hb1]
    obtain ⟨u, top, rfl⟩ : ∃ u top, v = u ++ [top] := by
      rcases List.eq_nil_or_concat v with h | ⟨u, top, h⟩
      · subst h; simp at h1
      · exact ⟨u, top, by simpa using h⟩
    have hlen : (u ++ [top]).length = u.length + 1 := by simp
    have htake : (u ++ [top]).take ((u ++ [top]).length - 1) = u := by simp
    have hget : (u ++ [top]).getD ((u ++ [top]).length - 1) 0 = top := by simp
    rw [htake, hget, sf_run_append]
    have hnd' : (u ++ top :: borrow).Nodup := by simpa using hnd
    have hnd'' : (u ++ (borrow ++ [top])).Nodup :=
      (List.Perm.append_left u (List.perm_append_comm (l₁ := [top]) (l₂ := borrow))).nodup_iff.1
        (by simpa using hnd')
    have hu : u.Nodup := hnd'.of_append_left
    have htop : top ∉ u := by
      intro h
      exact (List.nodup_append.1 hnd').2.2 top h top (by simp) rfl
    rw [mcxG_correct u top borrow b hnd' hb]
    set b1 := Function.update b top (xor (b top) (u.all b)) with hb1def
    have hlu : 1 ≤ u.length := by omega
    rw [ih u (borrow ++ [top]) b1 hlu (by simp) hnd'' (by simp; omega) (by omega)]
    have hnd3 : (u ++ [top]).Nodup := hnd.of_append_left
    apply sf_writeList_unique _ hnd3
    · intro q hq
      simp only [List.mem_append, List.mem_singleton, not_or] at hq
      rw [sf_writeList_of_not_mem _ _ _ _ hq.1, hb1def, Function.update_of_ne hq.2]
    · have hq : (writeList u ((Model.toNatList u b1 + 1) % 2 ^ u.length) b1) top = b1 top :=
        sf_writeList_of_not_mem _ _ _ _ htop
      rw [sf_gi_toNatList_append, sf_toNatList_writeList u hu, Model.toNatList_cons,
        Model.toNatList_nil, hq, hb1def, sf_gi_toNatList_update_of_not_mem u top htop,
        Function.update_self, sf_gi_toNatList_append, Model.toNatList_cons, Model.toNatList_nil]
      have hlt := Model.toNatList_lt u b
      have hall := sf_gi_all_iff_toNatList u b
      simp only [List.length_append, List.length_singleton, pow_succ]
      rw [Nat.mod_mod, Nat.mod_mod]
      have hm : 0 < 2 ^ u.length := by positivity
      generalize 2 ^ u.length = m at *
      generalize Model.toNatList u b = a at *
      by_cases hA : u.all b = true
      · have ha : a + 1 = m := by have := hall.1 hA; omega
        cases hT : b top <;> simp [Nat.bit, hA, ha, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]
        · rw [show a + m + 1 = m * 2 by omega, Nat.mod_self]
      · have ha : a + 1 < m := by
          have : a ≠ m - 1 := fun h => hA (hall.2 h)
          omega
        simp only [Bool.not_eq_true] at hA
        cases hT : b top <;> simp [Nat.bit, hA, Nat.mod_eq_of_lt ha]
        · rw [Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## the steps of the split branch -/

theorem sf_gi_b_setup (v low high : List ℕ) (anc : ℕ)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2)) :
    low ++ high = v ∧ low.length = v.length - (v.length - 1) / 2 ∧
      high.length = (v.length - 1) / 2 ∧ low.Nodup ∧ high.Nodup ∧ (∀ q ∈ low, q ∉ high) ∧
      anc ∉ low ∧ anc ∉ high := by
  have e : low ++ high = v := by rw [hlow, hhigh, List.take_append_drop]
  have hnd' : (low ++ high ++ [anc]).Nodup := by rw [e]; exact hnd
  simp only [List.nodup_append, List.mem_append, List.mem_singleton, List.nodup_cons,
    List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true, forall_eq] at hnd'
  obtain ⟨⟨h1, h2, h3⟩, -, h5⟩ := hnd'
  refine ⟨e, ?_, ?_, h1, h2, fun q hq hq' => h3 q hq q hq' rfl,
    fun h => h5 anc (Or.inl h) rfl, fun h => h5 anc (Or.inr h) rfl⟩
  · rw [hlow, List.length_take]; omega
  · rw [hhigh, List.length_drop]; omega

/-- Controlled on `anc`, the high half is incremented. -/
theorem sf_gi_split_cinc (v low high : List ℕ) (anc : ℕ) (b : Model.ModelBasis)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2)) :
    run (incF v.length (anc :: high) low ++ [QOp.x anc]) b =
      writeList high
        ((Model.toNatList high b + (if b anc then 1 else 0)) % 2 ^ high.length) b := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  have hP : 0 < 2 ^ high.length := by positivity
  have hHlt := Model.toNatList_lt high b
  have hnd1 : (anc :: high ++ low).Nodup := by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    exact ⟨⟨haH, haL⟩, hhN, hlN, fun q hq q' hq' h => hld q' hq' (h ▸ hq)⟩
  have hN6 := sf_gi_incF_near v.length (anc :: high) low b (by simp) (by omega) hnd1
    (by simp; omega) (by simp; omega)
  rw [sf_run_append, hN6]
  generalize hy : (Model.toNatList (anc :: high) b + 1) % 2 ^ (anc :: high).length = y
  have key : ∀ y, writeList (anc :: high) y b =
      Function.update (writeList high (y / 2) b) anc (decide (y % 2 = 1)) := fun y => rfl
  have hone : run [QOp.x anc] (writeList (anc :: high) y b) =
      Function.update (writeList (anc :: high) y b) anc (!(writeList (anc :: high) y b anc)) := rfl
  rw [hone, key]
  simp only [Function.update_self, Function.update_idem]
  have hP2 : 2 ^ (high.length + 1) = 2 * 2 ^ high.length := by rw [pow_succ]; omega
  simp only [List.length_cons, Model.toNatList_cons, hP2] at hy
  have hfin : ∀ (z : ℕ) (c : Bool), y / 2 = z → y % 2 = (if c then 0 else 1) →
      c = b anc → Function.update (writeList high (y / 2) b) anc (!decide (y % 2 = 1)) =
        writeList high z b := by
    intro z c hz hy2 hc
    rw [hz]
    funext q
    by_cases hq : q = anc
    · subst hq
      rw [sf_writeList_of_not_mem _ _ _ _ haH, Function.update_self]
      cases c <;> simp_all
    · rw [Function.update_of_ne hq]
  cases hA : b anc
  · have hy' : y = 1 + 2 * Model.toNatList high b := by
      rw [← hy, hA, Nat.mod_eq_of_lt] <;> simp [Nat.bit] <;> omega
    have := hfin (Model.toNatList high b) false (by omega) (by simp; omega) hA.symm
    rw [this]
    congr 1
    simp
    exact (Nat.mod_eq_of_lt hHlt).symm
  · have hy' : y = 2 * ((Model.toNatList high b + 1) % 2 ^ high.length) := by
      rw [← hy, hA]
      simp only [Nat.bit, cond_true]
      rw [show 2 * Model.toNatList high b + 1 + 1 = 2 * (Model.toNatList high b + 1) by ring,
        Nat.mul_mod_mul_left]
    have := hfin ((Model.toNatList high b + 1) % 2 ^ high.length) true (by omega) (by simp; omega)
      hA.symm
    rw [this]
    simp

theorem sf_gi_b_all_congr (l : List ℕ) (f g : Model.ModelBasis) (h : ∀ q ∈ l, f q = g q) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [h x (by simp), ih (fun q hq => h q (by simp [hq]))]

/-- `anc` is toggled, and `high` complemented, exactly when `low` is all ones. -/
theorem sf_gi_split_tog (v low high : List ℕ) (anc : ℕ) (b : Model.ModelBasis)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2)) :
    run (high.map (fun t => QOp.cnot anc t) ++ mcxG low anc high ++
        high.map (fun t => QOp.cnot anc t)) b =
      Function.update
        (writeList high
          (if low.all b then 2 ^ high.length - 1 - Model.toNatList high b
            else Model.toNatList high b) b)
        anc (xor (b anc) (low.all b)) := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  have hHlt := Model.toNatList_lt high b
  have hW0 : writeList high (Model.toNatList high b) b = b :=
    (sf_writeList_unique high hhN _ b b (fun _ _ => rfl)
      (Nat.mod_eq_of_lt hHlt).symm).symm
  have hW1 : writeList high (2 ^ high.length - 1 - Model.toNatList high b) b = sf_cpl high b :=
    (sf_writeList_unique high hhN _ b (sf_cpl high b)
      (fun q hq => by simp [sf_cpl, hq])
      (by rw [sf_toNatList_cpl high hhN b, Nat.mod_eq_of_lt (by omega)])).symm
  have hnd2 : (low ++ anc :: high).Nodup := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨hlN, ⟨haH, hhN⟩, ?_⟩
    intro q hq q' hq' h
    rcases hq' with rfl | hq'
    · exact haL (h ▸ hq)
    · exact hld q hq (h ▸ hq')
  have hcpl_anc : ∀ g : Model.ModelBasis, sf_cpl high g anc = g anc := fun g => by
    simp [sf_cpl, haH]
  have hcpl_low : low.all (sf_cpl high b) = low.all b :=
    sf_gi_b_all_congr _ _ _ (fun q hq => by simp [sf_cpl, hld q hq])
  rw [sf_run_append, sf_run_append, sf_gi_run_map_cnot anc high hhN haH b]
  generalize hs1 : (if b anc = true then sf_cpl high b else b) = s1
  have hs1a : s1 anc = b anc := by rw [← hs1]; split_ifs <;> simp [hcpl_anc]
  have hs1l : low.all s1 = low.all b := by
    rw [← hs1]; split_ifs
    · exact hcpl_low
    · rfl
  rw [mcxG_correct low anc high s1 hnd2 (by omega), sf_gi_run_map_cnot anc high hhN haH,
    hs1a, hs1l]
  simp only [Function.update_self]
  cases ha : b anc <;> cases hp : low.all b <;> simp only [ha, hp] at hs1 ⊢ <;>
    simp at hs1 <;> subst hs1 <;> simp [hW0, hW1] <;>
    (funext q; by_cases hq : q = anc
     · subst hq; simp [sf_cpl, haH, ha]
     · by_cases hqh : q ∈ high <;> simp [sf_cpl, hq, hqh, Function.update_of_ne hq])

/-- Controlled on `anc`, the high half is decremented. -/
theorem sf_gi_split_cdec (v low high : List ℕ) (anc : ℕ) (b : Model.ModelBasis)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2)) :
    run (high.map QOp.x ++ (incF v.length (anc :: high) low ++ [QOp.x anc]) ++
        high.map QOp.x) b =
      writeList high
        ((Model.toNatList high b + 2 ^ high.length - (if b anc then 1 else 0)) %
          2 ^ high.length) b := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  have hHlt := Model.toNatList_lt high b
  have hcpl_anc : sf_cpl high b anc = b anc := by simp [sf_cpl, haH]
  rw [sf_run_append, sf_run_append, sf_run_map_x high hhN b,
    sf_gi_split_cinc v low high anc _ h4 hnd hlow hhigh, sf_run_map_x high hhN, hcpl_anc]
  apply sf_writeList_unique high hhN _ b
  · intro q hq
    have h1 : ∀ g : Model.ModelBasis, sf_cpl high g q = g q := fun g => by simp [sf_cpl, hq]
    rw [h1, sf_writeList_of_not_mem _ _ _ _ hq, h1]
  · rw [sf_toNatList_cpl high hhN, sf_toNatList_writeList high hhN, sf_toNatList_cpl high hhN]
    rw [Nat.mod_mod, Nat.mod_mod]
    have hP : 0 < 2 ^ high.length := by positivity
    generalize 2 ^ high.length = P at *
    generalize Model.toNatList high b = H at *
    cases hA : b anc
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.sub_zero]
      rw [Nat.mod_eq_of_lt (show P - 1 - H < P by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt hHlt]
      omega
    · simp only [if_true]
      by_cases hH : H = 0
      · subst hH
        rw [show P - 1 - 0 + 1 = P by omega, Nat.mod_self, show 0 + P - 1 = P - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega), show H + P - 1 = (H - 1) + P by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega

/-! ## the claim -/

/-- The state with `high` holding `Y` and `anc` holding `c`, everything else as in `b`. -/
def sf_gi_b_S (high : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    Model.ModelBasis :=
  Function.update (writeList high Y b) anc c

theorem sf_gi_b_S_anc (high : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    sf_gi_b_S high anc b Y c anc = c := by
  simp [sf_gi_b_S]

theorem sf_gi_b_S_of_ne (high : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (Y : ℕ) (c : Bool)
    (q : ℕ) (hq : q ∉ high) (hqa : q ≠ anc) : sf_gi_b_S high anc b Y c q = b q := by
  simp [sf_gi_b_S, Function.update_of_ne hqa, sf_writeList_of_not_mem _ _ _ _ hq]

theorem sf_gi_b_S_toNat (high : List ℕ) (hhN : high.Nodup) (anc : ℕ) (haH : anc ∉ high)
    (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    Model.toNatList high (sf_gi_b_S high anc b Y c) = Y % 2 ^ high.length := by
  rw [← sf_toNatList_writeList high hhN Y b]
  apply Model.toNatList_congr
  intro q hq
  have : q ≠ anc := fun h => haH (h ▸ hq)
  simp [sf_gi_b_S, Function.update_of_ne this]

theorem sf_gi_b_S_other (high : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (Y : ℕ) (c : Bool)
    (l : List ℕ) (hl : ∀ q ∈ l, q ∉ high) (hal : anc ∉ l) :
    Model.toNatList l (sf_gi_b_S high anc b Y c) = Model.toNatList l b := by
  apply Model.toNatList_congr
  intro q hq
  exact sf_gi_b_S_of_ne high anc b Y c q (hl q hq) (fun h => hal (h ▸ hq))

theorem sf_gi_b_S_all (high : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (Y : ℕ) (c : Bool)
    (l : List ℕ) (hl : ∀ q ∈ l, q ∉ high) (hal : anc ∉ l) :
    l.all (sf_gi_b_S high anc b Y c) = l.all b :=
  sf_gi_b_all_congr _ _ _ (fun q hq =>
    sf_gi_b_S_of_ne high anc b Y c q (hl q hq) (fun h => hal (h ▸ hq)))

theorem sf_gi_b_S_wl (high : List ℕ) (hhN : high.Nodup) (anc : ℕ) (haH : anc ∉ high)
    (b : Model.ModelBasis) (Y Y' : ℕ) (c : Bool) :
    writeList high Y' (sf_gi_b_S high anc b Y c) = sf_gi_b_S high anc b Y' c := by
  have h2 : writeList high Y' (writeList high Y b) = writeList high Y' b :=
    sf_gi_writeList_congr high hhN Y' _ _ (fun q hq => sf_writeList_of_not_mem _ _ _ _ hq)
  funext q
  by_cases hq : q = anc
  · subst hq
    rw [sf_gi_b_S_anc, sf_writeList_of_not_mem _ _ _ _ haH, sf_gi_b_S_anc]
  · show writeList high Y' (Function.update (writeList high Y b) anc c) q =
      Function.update (writeList high Y' b) anc c q
    rw [Function.update_of_ne hq, sf_T_wl_update _ _ _ _ _ _ hq, h2]

theorem sf_gi_b_S_self (high : List ℕ) (hhN : high.Nodup) (anc : ℕ) (haH : anc ∉ high)
    (b : Model.ModelBasis) : sf_gi_b_S high anc b (Model.toNatList high b) (b anc) = b := by
  have h0 : writeList high (Model.toNatList high b) b = b :=
    (sf_writeList_unique high hhN _ b b (fun _ _ => rfl)
      (Nat.mod_eq_of_lt (Model.toNatList_lt high b)).symm).symm
  simp [sf_gi_b_S, h0]

theorem sf_gi_b_stage_cinc (v low high : List ℕ) (anc : ℕ)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2))
    (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    run (incF v.length (anc :: high) low ++ [QOp.x anc]) (sf_gi_b_S high anc b Y c) =
      sf_gi_b_S high anc b ((Y % 2 ^ high.length + (if c then 1 else 0)) % 2 ^ high.length) c := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  rw [sf_gi_split_cinc v low high anc _ h4 hnd hlow hhigh, sf_gi_b_S_toNat high hhN anc haH,
    sf_gi_b_S_anc, sf_gi_b_S_wl high hhN anc haH]

theorem sf_gi_b_stage_tog (v low high : List ℕ) (anc : ℕ)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2))
    (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    run (high.map (fun t => QOp.cnot anc t) ++ mcxG low anc high ++
        high.map (fun t => QOp.cnot anc t)) (sf_gi_b_S high anc b Y c) =
      sf_gi_b_S high anc b
        (if low.all b then 2 ^ high.length - 1 - Y % 2 ^ high.length else Y % 2 ^ high.length)
        (xor c (low.all b)) := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  rw [sf_gi_split_tog v low high anc _ h4 hnd hlow hhigh, sf_gi_b_S_toNat high hhN anc haH,
    sf_gi_b_S_anc, sf_gi_b_S_all high anc b Y c low hld haL, sf_gi_b_S_wl high hhN anc haH]
  simp [sf_gi_b_S]

theorem sf_gi_b_stage_cdec (v low high : List ℕ) (anc : ℕ)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2))
    (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    run (high.map QOp.x ++ (incF v.length (anc :: high) low ++ [QOp.x anc]) ++
        high.map QOp.x) (sf_gi_b_S high anc b Y c) =
      sf_gi_b_S high anc b ((Y % 2 ^ high.length + 2 ^ high.length - (if c then 1 else 0)) %
        2 ^ high.length) c := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  rw [sf_gi_split_cdec v low high anc _ h4 hnd hlow hhigh, sf_gi_b_S_toNat high hhN anc haH,
    sf_gi_b_S_anc, sf_gi_b_S_wl high hhN anc haH]

theorem sf_gi_b_stage_last (v low high : List ℕ) (anc : ℕ)
    (h4 : 4 ≤ v.length) (hnd : (v ++ [anc]).Nodup)
    (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2))
    (b : Model.ModelBasis) (Y : ℕ) (c : Bool) :
    run (incF v.length low (high ++ [anc])) (sf_gi_b_S high anc b Y c) =
      writeList low ((Model.toNatList low b + 1) % 2 ^ low.length) (sf_gi_b_S high anc b Y c) := by
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  have hnd1 : (low ++ (high ++ [anc])).Nodup := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨hlN, ⟨hhN, trivial, fun q hq r hr h => haH (hr ▸ h ▸ hq)⟩, ?_⟩
    intro q hq q' hq' h
    rcases hq' with hq' | rfl
    · exact hld q hq (h ▸ hq')
    · exact haL (h ▸ hq)
  rw [sf_gi_incF_near v.length low (high ++ [anc]) _ (by omega) (by simp) hnd1
    (by simp; omega) (by omega), sf_gi_b_S_other high anc b Y c low hld haL]

theorem sf_gi_b_arith (H P : ℕ) (a0 p : Bool) (hP : 0 < P) (hH : H < P) (Y1 Y2 Y3 Y4 : ℕ)
    (h1 : Y1 = (H % P + (if a0 then 1 else 0)) % P)
    (h2 : Y2 = if p then P - 1 - Y1 % P else Y1 % P)
    (h3 : Y3 = (Y2 % P + P - (if xor a0 p then 1 else 0)) % P)
    (h4 : Y4 = if p then P - 1 - Y3 % P else Y3 % P) :
    Y4 % P = if p then (H + 1) % P else H := by
  have hm2 : ∀ k, k < 2 * P → (k < P ∧ k % P = k) ∨ (P ≤ k ∧ k % P = k - P) := fun k hk => by
    rw [sf_gi_mod_cases P k hk]; split_ifs with h <;> simp [h] <;> omega
  rw [Nat.mod_eq_of_lt hH] at h1
  have e1 := hm2 (H + (if a0 then 1 else 0)) (by split_ifs <;> omega)
  rw [← h1] at e1
  have hY1 : Y1 < P := by rw [h1]; exact Nat.mod_lt _ hP
  rw [Nat.mod_eq_of_lt hY1] at h2
  have hY2 : Y2 < P := by split_ifs at h2 <;> omega
  rw [Nat.mod_eq_of_lt hY2] at h3
  have e3 := hm2 (Y2 + P - (if xor a0 p then 1 else 0)) (by split_ifs <;> omega)
  have hY3 : Y3 < P := by rw [h3]; exact Nat.mod_lt _ hP
  rw [← h3] at e3
  rw [Nat.mod_eq_of_lt hY3] at h4
  have hY4 : Y4 < P := by split_ifs at h4 <;> omega
  rw [Nat.mod_eq_of_lt hY4]
  have e5 := hm2 (H + 1) (by omega)
  cases a0 <;> cases p <;> simp at h1 h2 h3 h4 e1 e3 ⊢ <;> omega

/-- C1. -/
theorem increment_correct : IncrementCorrectStmt := by
  intro v anc b hnd h1
  by_cases h3 : v.length ≤ 3
  · rw [increment]
    exact sf_gi_incF_small v.length v [anc] b h1 h3 (by simp) hnd
  have h4 : 4 ≤ v.length := by omega
  obtain ⟨low, hlow⟩ : ∃ low, low = v.take (v.length - (v.length - 1) / 2) := ⟨_, rfl⟩
  obtain ⟨high, hhigh⟩ : ∃ high, high = v.drop (v.length - (v.length - 1) / 2) := ⟨_, rfl⟩
  obtain ⟨e, hl, hh, hlN, hhN, hld, haL, haH⟩ := sf_gi_b_setup v low high anc h4 hnd hlow hhigh
  rw [increment, incF_split_one v.length v anc h4 low high hlow hhigh _ _ rfl rfl]
  rw [show ∀ A B C D E F G : List QOp, A ++ B ++ C ++ D ++ E ++ F ++ G =
    A ++ B ++ (C ++ D ++ E) ++ F ++ G from by intros; simp only [List.append_assoc]]
  rw [show ∀ (A B C D E : List QOp) (s : Model.ModelBasis),
    run (A ++ B ++ C ++ D ++ E) s = run E (run D (run C (run B (run A s)))) from by
      intros; simp only [sf_run_append]]
  have hP : 0 < 2 ^ high.length := by positivity
  have hHlt := Model.toNatList_lt high b
  have hS0 := sf_gi_b_S_self high hhN anc haH b
  have e1 := sf_gi_b_stage_cinc v low high anc h4 hnd hlow hhigh b (Model.toNatList high b) (b anc)
  rw [hS0] at e1
  rw [e1, sf_gi_b_stage_tog v low high anc h4 hnd hlow hhigh b,
    sf_gi_b_stage_cdec v low high anc h4 hnd hlow hhigh b,
    sf_gi_b_stage_tog v low high anc h4 hnd hlow hhigh b,
    sf_gi_b_stage_last v low high anc h4 hnd hlow hhigh b]
  have hvN : v.Nodup := hnd.of_append_left
  have hLlt := Model.toNatList_lt low b
  have hall := sf_gi_all_iff_toNatList low b
  have hfin : ∀ (Y4 : ℕ) (c4 : Bool),
      Y4 % 2 ^ high.length = (if low.all b then (Model.toNatList high b + 1) % 2 ^ high.length
        else Model.toNatList high b) → c4 = b anc →
      writeList low ((Model.toNatList low b + 1) % 2 ^ low.length) (sf_gi_b_S high anc b Y4 c4) =
        writeList v ((Model.toNatList v b + 1) % 2 ^ v.length) b := by
    intro Y4 c4 hY hc
    apply sf_writeList_unique v hvN _ b
    · intro q hq
      have hq' : q ∉ low ++ high := by rw [e]; exact hq
      rw [List.mem_append, not_or] at hq'
      rw [sf_writeList_of_not_mem _ _ _ _ hq'.1]
      by_cases hqa : q = anc
      · subst hqa; rw [sf_gi_b_S_anc, hc]
      · exact sf_gi_b_S_of_ne high anc b Y4 c4 q hq'.2 hqa
    · rw [← e]
      simp only [sf_gi_toNatList_append, List.length_append]
      rw [sf_toNatList_writeList low hlN,
        sf_toNatList_writeList_of_disjoint low high (fun q hq hq' => hld q hq' hq),
        sf_gi_b_S_toNat high hhN anc haH, hY, Nat.mod_mod, pow_add]
      have hlP : 0 < 2 ^ low.length := by positivity
      generalize 2 ^ low.length = A at *
      generalize 2 ^ high.length = P at *
      generalize Model.toNatList low b = L at *
      generalize Model.toNatList high b = H at *
      by_cases hp : low.all b = true
      · have hL : L = A - 1 := hall.1 hp
        rw [if_pos hp, show L + 1 = A by omega, Nat.mod_self, show L + A * H + 1 = A * (H + 1) by
          rw [hL]; rw [Nat.mul_add]; omega, Nat.mod_mod, Nat.mul_mod_mul_left]
        omega
      · have hL : L ≠ A - 1 := fun h => hp (hall.2 h)
        rw [if_neg hp]
        have h5 : A * (H + 1) ≤ A * P := Nat.mul_le_mul_left _ hHlt
        rw [Nat.mul_add] at h5
        rw [Nat.mod_mod, Nat.mod_eq_of_lt (show L + 1 < A by omega),
          Nat.mod_eq_of_lt (show L + A * H + 1 < A * P by omega)]
        omega
  exact hfin _ _ (sf_gi_b_arith _ _ (b anc) (low.all b) hP hHlt _ _ _ _ rfl rfl rfl rfl)
    (by cases b anc <;> cases low.all b <;> rfl)

/-- C2. -/
theorem negate_correct : NegateCorrectStmt := by
  intro v anc b hnd h1
  have hv : v.Nodup := (List.nodup_append.1 hnd).1
  unfold negate
  rw [sf_run_append, sf_run_map_x v hv, increment_correct v anc _ hnd h1]
  have hx := Model.toNatList_lt v b
  have hc := sf_toNatList_cpl v hv b
  rw [hc]
  have hp : 0 < 2 ^ v.length := Nat.two_pow_pos _
  have e : (2 ^ v.length - 1 - Model.toNatList v b + 1) % 2 ^ v.length
      = (2 ^ v.length - Model.toNatList v b % 2 ^ v.length) % 2 ^ v.length := by
    rw [Nat.mod_eq_of_lt hx]; congr 1; omega
  rw [e]
  apply sf_gi_writeList_congr v hv
  intro q hq
  simp [sf_cpl, hq]


/-- C1 at every `QSemantics` with a lowering: kets map to kets, and the bits are incremented. -/
theorem increment_correct_at_qs {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (v : List ℕ) (anc : ℕ) (b : qs.Basis) (hnd : (v ++ [anc]).Nodup) (h1 : 1 ≤ v.length) :
    ∃ b' : qs.Basis,
      LowerGateClass.evalL (toLow (increment v anc)) (qs.ket b) = qs.ket b' ∧
      Construct.bits b' =
        writeList v ((Model.toNatList v (Construct.bits b) + 1) % 2 ^ v.length)
          (Construct.bits b) := by
  refine ⟨Construct.runQ (increment v anc) b, Construct.evalL_toLow_ket _ _, ?_⟩
  rw [Construct.bits_runQ]
  exact increment_correct v anc _ hnd h1


/-! ## negative control -/
/-- With the ancilla aliased onto register qubit 3 the circuit does not increment. -/
theorem increment_not_correct_with_aliased_ancilla :
    ∃ q ∈ List.range 7,
      run (increment (List.range 7) 3) (fun i => decide (i = 0)) q ≠
        writeList (List.range 7) 2 (fun i => decide (i = 0)) q := by
  refine ⟨1, by decide, ?_⟩
  decide +kernel

end ForShor.Lowering.Construct.GidneyIncrement
