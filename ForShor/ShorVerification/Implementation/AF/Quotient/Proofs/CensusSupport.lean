import ForShor.ShorVerification.Implementation.AF.Quotient.Statement
import Batteries.Tactic.OpenPrivate

/-!
# P-Q3: W1's census, modulus-free bounds, 2048-bit numerals and support (lane Q; by hand, 2026-12-12)

Proved by hand (the owner's pre-agreed fallback for P-Q3 once the AF ledger passed $300), in namespace
`Shor.AF.Quotient.PQ3`; the reference names in `Shor.AF.Quotient` below.

* **Census** (`CensusStmt`): the Toffoli count of every construction, bottom up: `T_mcx`, `T_allX`, `T_ctrlGate_*`,
  `T_takahashiAdd`, `T_increment` (pool at least the register), `T_chain`, `T_carry` (no gate but the carry's own targets
  `t`, so the lift adds the control exactly there), `T_carry_none` / `T_geConst_none` (uncontrolled: no hypothesis),
  `T_addCarryBit`, `T_offsetAux` (by induction on the fuel, the invariant `(x ++ g :: dirty ++ ctrl).Nodup`,
  `1 ≤ dirty.length`), `T_firstDiff` (the pivot `lowBit code ≤ log₂ code`), `T_visit`, `T_step3`, `T_step4`.
* **Bounds** (`BoundStmt`): every closed form is monotone in the constant's bits; `carry_le`, `offsetAux_le` (induction).
* **Numerals** (`Numerals2048Stmt`): `indexWidth 2347 = 12` from `Nat.log2_eq_iff`; the rest by `decide`.
* **Support** (`SupportStmt`): `Sup S l` (every wire of every gate in `S`), bottom up through the same constructions;
  every `at!` index is in range under the layouts' pool widths.

`CensusStmt` is used as amended in this patch (`Quotient/Statement.lean`): its Step 3 half takes `2 ≤ work.length`.
Without it the claim is false: at `N = 63`, `data = [1..6]`, `work = [7]`, `flag = 0` the list has 78 Toffolis and
`Census.step3 63 6 = 86` (the offset's incrementer finds its dirty pool one bit short, so its Takahashi adder is one bit
narrower). The counterexample is checked by kernel evaluation (`lanes/Q/cells/pq3/Cex.lean`).
-/

namespace Shor.AF.Quotient.PQ3

open Shor.AF.Quotient
open private at! from ForShor.ShorVerification.Implementation.AF.Quotient.Ops

theorem atb_eq (l : List ℕ) (i : ℕ) : at! l i = l.getD i 0 := rfl

/-- Toffoli count. -/
abbrev T (l : List QOp) : ℕ := l.countP QOp.isTof

@[simp] theorem T_nil : T [] = 0 := rfl
@[simp] theorem T_cons (o : QOp) (l : List QOp) : T (o :: l) = (if o.isTof then 1 else 0) + T l := by
  simp only [T, List.countP_cons]; split <;> omega
@[simp] theorem T_append (l₁ l₂ : List QOp) : T (l₁ ++ l₂) = T l₁ + T l₂ := List.countP_append
@[simp] theorem T_reverse (l : List QOp) : T l.reverse = T l := List.countP_reverse
@[simp] theorem T_inv (l : List QOp) : T (inv l) = T l := List.countP_reverse
@[simp] theorem isTof_x (q : ℕ) : (QOp.x q).isTof = false := rfl
@[simp] theorem isTof_cnot (c t : ℕ) : (QOp.cnot c t).isTof = false := rfl
@[simp] theorem isTof_tof (a b t : ℕ) : (QOp.tof a b t).isTof = true := rfl

theorem T_map_tof {α : Type} (l : List α) (f : α → QOp) (h : ∀ a, (f a).isTof = true) : T (l.map f) = l.length := by
  simp only [T, List.countP_map]; exact List.countP_eq_length.2 fun a _ => h a

theorem T_map_notTof {α : Type} (l : List α) (f : α → QOp) (h : ∀ a, (f a).isTof = false) : T (l.map f) = 0 := by
  simp only [T, List.countP_map]; exact List.countP_eq_zero.2 fun a _ => by simp [Function.comp, h a]

theorem T_flatMap {α : Type} (l : List α) (f : α → List QOp) : T (l.flatMap f) = (l.map fun a => T (f a)).sum := by
  simp only [T, List.countP_flatMap]; rfl

theorem sum_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

/-! ## mcx, allX, ctrlGate -/

theorem T_mcx (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) : T (mcx ctrls t dirty) = Census.mcx ctrls.length := by
  rcases ctrls with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · simp [mcx, Census.mcx]
  · simp [mcx, Census.mcx]
  · simp [mcx, Census.mcx]
  · simp only [mcx, T_append, T_cons, isTof_tof, ↓reduceIte, T_map_tof _ _ (fun _ => isTof_tof _ _ _), List.length_range,
      List.length_cons, Census.mcx]
    simp; omega

theorem T_allX (pattern : List (ℕ × Bool)) (t : ℕ) (dirty : List ℕ) :
    T (allX pattern t dirty) = Census.mcx pattern.length := by
  simp only [allX, T_append, T_mcx, List.length_map]
  rw [T_map_notTof _ _ (fun _ => isTof_x _)]; omega

theorem T_ctrlGate_none (spare : List ℕ) (o : QOp) : T (ctrlGate none spare o) = T [o] := by
  cases o <;> rfl

theorem T_ctrlGate_some (c : ℕ) (spare : List ℕ) (o : QOp) :
    T (ctrlGate (some c) spare o) = match o with | .x _ => 0 | .cnot _ _ => 1 | .tof _ _ _ => 4 := by
  cases o <;> simp [ctrlGate, T_mcx, Census.mcx]

/-! ## Takahashi, increment -/

@[simp] theorem T_map {α : Type} (l : List α) (f : α → QOp) : T (l.map f) = l.countP (fun a => (f a).isTof) := by
  simp only [T, List.countP_map]; rfl

@[simp] theorem countP_const_true {α : Type} (l : List α) : l.countP (fun _ => true) = l.length := congrFun List.countP_true l
@[simp] theorem countP_const_false {α : Type} (l : List α) : l.countP (fun _ => false) = 0 := congrFun List.countP_false l

theorem T_takahashiAdd (a b : List ℕ) : T (takahashiAdd a b) = Census.takahashi a.length := by
  unfold takahashiAdd Census.takahashi
  dsimp only
  by_cases h : a.length ≤ 1
  · simp only [h, ↓reduceIte]; split <;> simp
  · simp only [h, ↓reduceIte]
    simp only [T_append, T_map, isTof_cnot, isTof_tof, countP_const_true, countP_const_false, T_flatMap, T_cons, T_nil,
      Bool.false_eq_true, ↓reduceIte, List.length_range]
    simp; omega

theorem T_increment (x dirty : List ℕ) (h : x.length ≤ dirty.length) :
    T (increment x dirty) = Census.increment x.length := by
  unfold increment Census.increment
  by_cases h1 : x.length ≤ 1
  · simp only [h1, ↓reduceIte]; simp
  · simp only [h1, ↓reduceIte]
    simp only [T_append, T_inv, T_takahashiAdd, List.length_take, T_map, isTof_x, countP_const_false]
    rw [Nat.min_eq_left h]; omega


/-! ## The dirty CARRY -/

/-- The written wire of a gate. -/
def tgt : QOp → ℕ
  | .x q => q
  | .cnot _ t => t
  | .tof _ _ t => t

theorem chain_tgt (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    ∀ o ∈ carryChain a kb g i, ∃ j, 1 ≤ j ∧ j ≤ i ∧ (tgt o = g j ∨ tgt o = a.getD j 0) := by
  intro o ho
  simp only [carryChain, atb_eq, List.mem_append, List.mem_flatMap, List.mem_range] at ho
  rcases ho with (⟨s, hs, ho⟩ | ho) | ⟨s, hs, ho⟩
  · simp only [List.mem_singleton] at ho
    rcases ho with ho | rfl
    · split at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact ⟨i - s, by omega, by omega, Or.inl rfl⟩
        · exact ⟨i - s, by omega, by omega, Or.inr rfl⟩
      · simp at ho
    · exact ⟨i - s, by omega, by omega, Or.inl rfl⟩
  · rcases ho with (ho | ho) | ho
    · split at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact ⟨1, le_rfl, hi, Or.inl rfl⟩
        · exact ⟨1, le_rfl, hi, Or.inr rfl⟩
      · simp at ho
    · split at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact ⟨1, le_rfl, hi, Or.inl rfl⟩
      · simp at ho
    · split at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact ⟨1, le_rfl, hi, Or.inr rfl⟩
      · simp at ho
  · simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨s + 2, by omega, by omega, Or.inl rfl⟩
    · split at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho; exact ⟨s + 2, by omega, by omega, Or.inr rfl⟩
      · simp at ho

@[simp] theorem T_ite (c : Bool) (l₁ l₂ : List QOp) : T (if c then l₁ else l₂) = if c then T l₁ else T l₂ := by
  cases c <;> rfl

theorem T_chain (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) :
    T (carryChain a kb g i) = Census.chain i (kb 0) := by
  simp only [carryChain, Census.chain, T_append, T_flatMap, T_ite, T_cons, T_nil, isTof_cnot, isTof_x, isTof_tof,
    Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero, Nat.zero_add, sum_const, List.length_range]
  cases kb 0 <;> cases kb 1 <;> simp <;> omega

/-- The lifted list of a carry: gates onto `t` take the control. -/
theorem flatMap_self {F : QOp → List QOp} (l : List QOp) (h : ∀ o ∈ l, F o = [o]) : l.flatMap F = l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [List.flatMap_cons, h o (by simp), ih (fun o' ho' => h o' (by simp [ho']))]; rfl


theorem T_ctrlGate_cnot (ctrl : Option ℕ) (spare : List ℕ) (c t : ℕ) :
    T (ctrlGate ctrl spare (QOp.cnot c t)) = if ctrl.isSome then 1 else 0 := by
  cases ctrl <;> simp [ctrlGate]

theorem T_ctrlGate_tof (ctrl : Option ℕ) (spare : List ℕ) (a b t : ℕ) :
    T (ctrlGate ctrl spare (QOp.tof a b t)) = Census.ctrlTof ctrl.isSome := by
  cases ctrl <;> simp [ctrlGate, T_mcx, Census.mcx, Census.ctrlTof]

theorem T_carry (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (ha : ∀ j, j < a.length → a.getD j 0 ≠ t)
    (hd : ∀ j, j + 3 ≤ a.length → dirty.getD j 0 ≠ t) :
    T (carry a k t dirty ctrl) = Census.carry a.length k ctrl.isSome := by
  unfold carry Census.carry
  dsimp only
  simp only [atb_eq]
  have hne : ∀ j, j < a.length → (a.getD j 0 == t) = false := fun j hj => by simpa using ha j hj
  obtain h | h | h | h : a.length = 0 ∨ a.length = 1 ∨ a.length = 2 ∨ 3 ≤ a.length := by omega
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]
    split <;> simp [T_ctrlGate_cnot] <;> cases ctrl <;> simp_all
  · simp only [h, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceSub]
    have hx := hne 1 (by omega)
    split <;> split <;> simp [T_ctrlGate_cnot, T_ctrlGate_tof] <;>
      cases ctrl <;> simp_all
  · have h0 : a.length ≠ 0 := by omega
    have h1 : a.length ≠ 1 := by omega
    have h2 : a.length ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hx := hne (a.length - 1) (by omega)
    generalize k % 2 ^ a.length = K
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append]
    rw [flatMap_self (carryChain a _ _ (a.length - 2))]
    · have hc := T_chain a (fun i => K.testBit i) (fun i => dirty.getD (i - 1) 0) (a.length - 2)
      simp only [T_append, hc]
      have hx' : a[a.length - 1]?.getD 0 ≠ t := by simpa using ha (a.length - 1) (by omega)
      generalize K.testBit 0 = k0
      by_cases hK : K.testBit (a.length - 1) = true <;> cases ctrl <;>
        simp [hK, hx', T_ctrlGate_cnot, T_ctrlGate_tof, List.flatMap_cons, List.flatMap_nil] <;> omega
    · intro o ho
      obtain ⟨j, hj1, hj2, hj⟩ := chain_tgt a _ _ _ (by omega) o ho
      have : tgt o ≠ t := by
        rcases hj with hj | hj
        · rw [hj]; exact hd (j - 1) (by omega)
        · rw [hj]; exact ha j (by omega)
      cases o <;> simp_all [tgt]


theorem ctrlGate_none (spare : List ℕ) (o : QOp) : ctrlGate none spare o = [o] := by cases o <;> rfl

theorem T_carry_none (a : List ℕ) (k t : ℕ) (dirty : List ℕ) :
    T (carry a k t dirty none) = Census.carry a.length k false := by
  unfold carry Census.carry
  dsimp only
  simp only [atb_eq]
  rw [flatMap_self, flatMap_self, flatMap_self] <;> try (intro o _; split <;> simp [ctrlGate_none])
  obtain h | h | h | h : a.length = 0 ∨ a.length = 1 ∨ a.length = 2 ∨ 3 ≤ a.length := by omega
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.one_ne_zero]; split <;> simp
  · simp only [h, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceSub]
    split <;> split <;> simp [Census.ctrlTof]
  · have h0 : a.length ≠ 0 := by omega
    have h1 : a.length ≠ 1 := by omega
    have h2 : a.length ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte, T_append, T_chain]
    generalize (k % 2 ^ a.length).testBit 0 = k0
    by_cases hK : (k % 2 ^ a.length).testBit (a.length - 1) = true <;> simp [hK, Census.ctrlTof] <;> omega

theorem T_geConst_none (x : List ℕ) (C t : ℕ) (dirty : List ℕ) :
    T (geConst x C t dirty none) = Census.geConst x.length C false := by
  unfold geConst Census.geConst
  by_cases h0 : C = 0
  · simp [h0, ctrlGate]
  · by_cases h1 : 2 ^ x.length ≤ C
    · simp [h0, h1]
    · simp [h0, h1, T_carry_none]

theorem T_addCarryBit (xH : List ℕ) (g : ℕ) (toggle : List QOp) (dirty : List ℕ) :
    T (addCarryBit xH g toggle dirty) = 2 * T (increment (g :: xH) dirty) + 2 * T toggle := by
  simp only [addCarryBit, T_append, T_inv, T_map, isTof_cnot, countP_const_false, T_cons, isTof_x, T_nil]
  simp; omega

/-- A permutation keeps `Nodup`; the count form, for the sublists offset reshuffles. -/
theorem nodup_of_count {l l' : List ℕ} (h : l.Nodup) (hc : ∀ a, l'.count a = l.count a) : l'.Nodup :=
  (List.perm_iff_count.2 fun a => (hc a).symm).nodup_iff.1 h

theorem getD_mem (l : List ℕ) (j : ℕ) (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem T_offsetAux (fuel : ℕ) : ∀ (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ),
    (x ++ g :: dirty ++ ctrl.toList).Nodup → 1 ≤ dirty.length →
    T (offsetAux fuel x c g dirty ctrl) = Census.offsetAux fuel x.length c ctrl.isSome := by
  induction fuel with
  | zero => intro x c g dirty ctrl _ _; rfl
  | succ fuel ih =>
    intro x c g dirty ctrl hnd hd
    simp only [offsetAux, Census.offsetAux]
    by_cases hc : c % 2 ^ x.length = 0
    · simp [hc]
    by_cases h1 : x.length ≤ 1
    · have : x.length = 1 := by
        rcases Nat.lt_or_ge x.length 1 with h | h
        · have h0 : x.length = 0 := by omega
          rw [h0, Nat.pow_zero, Nat.mod_one] at hc; exact absurd rfl hc
        · omega
      simp only [↓reduceIte, this, Nat.le_refl, or_true]
      cases ctrl <;> simp
    have hx1 : x.length ≠ 1 := by omega
    simp only [hc, hx1, h1, ↓reduceIte, or_false, T_append]
    -- the pieces
    set L := (x.length + 1) / 2 with hL
    have hLx : L ≤ x.length := by omega
    have hlenL : (x.take L).length = L := by simp [Nat.min_eq_left hLx]
    have hlenH : (x.drop L).length = x.length - L := by simp
    have hsplit : x.take L ++ x.drop L = x := List.take_append_drop L x
    have hndL : (x.take L ++ g :: (x.drop L ++ dirty) ++ ctrl.toList).Nodup :=
      nodup_of_count hnd (fun a => by
        conv_rhs => rw [← hsplit]
        simp only [List.count_append, List.count_cons]; omega)
    have hndH : (x.drop L ++ g :: (x.take L ++ dirty) ++ ctrl.toList).Nodup :=
      nodup_of_count hnd (fun a => by
        conv_rhs => rw [← hsplit]
        simp only [List.count_append, List.count_cons]; omega)
    rw [ih _ _ _ _ _ hndL (by simp; omega), ih _ _ _ _ _ hndH (by simp; omega), hlenL, hlenH]
    congr 1
    split
    · simp
    · rw [T_addCarryBit, T_increment _ _ (by simp [hlenH, hlenL]; omega)]
      have hin := (List.nodup_append.1 hndL).1
      have hgL : g ∉ x.take L := fun hm => (List.nodup_append.1 hin).2.2 g hm g (List.mem_cons_self ..) rfl
      have hgHD : g ∉ x.drop L ++ dirty := (List.nodup_cons.1 (List.nodup_append.1 hin).2.1).1
      rw [T_carry (x.take L) _ g (x.drop L ++ dirty) _
        (fun j hj hje => hgL (by rw [← hje]; exact getD_mem _ j hj))
        (fun j hj hje => hgHD (by rw [← hje]; exact getD_mem _ j (by simp only [List.length_append, hlenH]; omega)))]
      simp [hlenL, hlenH]
      omega

theorem T_offset (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (hnd : (x ++ g :: dirty ++ ctrl.toList).Nodup) (hd : 1 ≤ dirty.length) :
    T (offset x c g dirty ctrl) = Census.offset x.length c ctrl.isSome :=
  T_offsetAux _ _ _ _ _ _ hnd hd


/-! ## The stream -/

theorem countP_ne_of_nodup (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∈ l) :
    l.countP (fun x => decide (x ≠ a)) = l.length - 1 := by
  have h1 := List.length_eq_countP_add_countP (fun x => decide (x ≠ a)) (l := l)
  have h2 : l.countP (fun x => decide ¬(decide (x ≠ a) = true)) = 1 := by
    have e : (fun x => decide ¬(decide (x ≠ a) = true)) = (fun x => x == a) := by
      funext x; by_cases h : x = a <;> simp [h]
    rw [e, ← List.count]; exact List.count_eq_one_of_mem hl ha
  omega

theorem length_filter_ne (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∈ l) :
    (l.filter fun x => decide (x ≠ a)).length = l.length - 1 := by
  rw [← List.countP_eq_length_filter]; exact countP_ne_of_nodup l a hl ha

theorem length_filter_zipIdx (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    (l.zipIdx.filter fun p => decide (p.2 ≠ k)).length = l.length - 1 := by
  rw [← List.countP_eq_length_filter]
  have e : l.zipIdx.countP (fun p => decide (p.2 ≠ k)) = (l.zipIdx.map Prod.snd).countP (fun i => decide (i ≠ k)) := by
    rw [List.countP_map]; rfl
  rw [e, List.zipIdx_map_snd, countP_ne_of_nodup _ _ List.nodup_range' (by simp [List.mem_range']; omega),
    List.length_range']

theorem lowBit_le (code : ℕ) : lowBit code ≤ Nat.log2 code := by
  unfold lowBit
  cases h : (List.range (Nat.log2 code + 1)).find? (fun j => code.testBit j) with
  | none => simp
  | some v =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at this
    simp only [Option.getD_some]; omega

theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

theorem T_firstDiff (idx : List ℕ) (greater wbit qbit code : ℕ) (dirty : List ℕ) (hpiv : lowBit code < idx.length) :
    T (firstDiff idx greater wbit qbit code dirty) = Census.mcx idx.length + Census.mcx (idx.length + 1) := by
  simp only [firstDiff, T_append, T_cons, T_nil, T_allX, T_map, isTof_cnot, countP_const_false, Bool.false_eq_true,
    ↓reduceIte, List.length_cons, List.length_map, List.length_zipIdx]
  rw [length_filter_zipIdx _ _ hpiv]
  have : idx.length - 1 + 1 = idx.length := by omega
  rw [this]; omega

theorem rotated_perm (data : List ℕ) (j : ℕ) : (rotated data j).Perm data := by
  unfold rotated
  dsimp only
  split
  · exact List.Perm.refl _
  · exact List.perm_append_comm.trans (by rw [List.take_append_drop])

theorem rotated_length (data : List ℕ) (j : ℕ) : (rotated data j).length = data.length :=
  (rotated_perm data j).length_eq

theorem one_le_length_filter_ne (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∈ l) (h : 2 ≤ l.length) :
    1 ≤ (l.filter fun x => decide (x ≠ a)).length := by
  rw [length_filter_ne l a hl ha]; omega

theorem one_le_length_drop_filter_ne (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∈ l) (h : 3 ≤ l.length) :
    1 ≤ ((l.filter fun x => decide (x ≠ a)).drop 1).length := by
  rw [List.length_drop, length_filter_ne l a hl ha]; omega

theorem visit_nodup (data work rot pool : List ℕ) (hnd : (data ++ work).Nodup) (hp : rot.Perm data)
    (hpool : pool.Sublist work) (hr : 1 ≤ rot.length) (hpl : 1 ≤ pool.length) :
    (rot.drop 1 ++ pool.getD 0 0 :: pool.drop 1 ++ (some (rot.getD 0 0)).toList).Nodup := by
  have hdp : (data ++ pool).Nodup := hnd.sublist (List.Sublist.append_left hpool data)
  obtain ⟨q, hi, rfl⟩ : ∃ q hi, rot = q :: hi := by
    rcases rot with _ | ⟨q, hi⟩
    · simp at hr
    · exact ⟨q, hi, rfl⟩
  obtain ⟨p0, pt, rfl⟩ : ∃ p0 pt, pool = p0 :: pt := by
    rcases pool with _ | ⟨p0, pt⟩
    · simp at hpl
    · exact ⟨p0, pt, rfl⟩
  apply nodup_of_count hdp
  intro a
  have := hp.count_eq a
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, Option.toList_some, List.count_append,
    List.count_cons, List.count_nil] at this ⊢
  omega

theorem T_visit (N : ℕ) (data work idx : List ℕ) (greater j : ℕ) (hnd : (data ++ work).Nodup)
    (hw : 3 ≤ work.length) (hd : 1 ≤ data.length) (hj : j < work.length) (hidx : idx.length = indexWidth work.length) :
    T (visit N data work idx greater j) = Census.visit N data.length work.length := by
  have hwm : work.getD (work.length - 1 - j) 0 ∈ work := getD_mem _ _ (by omega)
  have hwn := (List.nodup_append.1 hnd).2.1
  unfold visit Census.visit
  dsimp only
  simp only [atb_eq, T_append]
  rw [T_geConst_none, T_offset, T_firstDiff]
  · simp only [List.length_drop, rotated_length, hidx, Option.isSome_some, Census.offset, Census.negMod]; omega
  · have := lowBit_le (j + 1)
    have := log2_mono (show j + 1 ≤ work.length by omega)
    rw [hidx, indexWidth]; omega
  · exact visit_nodup data work _ _ hnd (rotated_perm data j) List.filter_sublist
      (by rw [rotated_length]; omega) (one_le_length_filter_ne work _ hwn hwm (by omega))
  · exact one_le_length_drop_filter_ne work _ hwn hwm hw


theorem T_step3 (N : ℕ) (data work : List ℕ) (flag : ℕ) (hnd : (data ++ work ++ [flag]).Nodup)
    (hw : 2 ≤ work.length) : T (step3 N data work flag) = Census.step3 N data.length := by
  obtain ⟨w0, ws, rfl⟩ : ∃ w0 ws, work = w0 :: ws := by
    rcases work with _ | ⟨w0, ws⟩
    · simp at hw
    · exact ⟨w0, ws, rfl⟩
  unfold step3 Census.step3
  dsimp only
  simp only [atb_eq, T_append, T_geConst_none]
  rw [T_offset]
  · simp [Census.offset, Census.negMod]
  · simpa using hnd
  · simp at hw ⊢; omega

theorem T_flatten (l : List (List QOp)) : T l.flatten = (l.map T).sum := List.countP_flatten

theorem T_step4 (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ)
    (h : Step4Layout N data work flag valid greater idx) :
    T (step4 N data work flag valid greater idx) = Census.step4 N data.length work.length := by
  have hdw : (data ++ work).Nodup :=
    h.nodup.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hv : ∀ j ∈ List.range work.length,
      T (visit N data work idx greater j) = Census.visit N data.length work.length := fun j hj =>
    T_visit N data work idx greater j hdw h.workWide (by have := h.dataWide; omega) (List.mem_range.1 hj) h.idxWidth
  unfold step4 Census.step4
  dsimp only
  simp only [T_append, T_inv, T_cons, T_nil, isTof_tof, isTof_x, T_geConst_none, T_flatten, List.map_map,
    List.map_reverse, List.sum_reverse, Bool.false_eq_true, ↓reduceIte]
  have e1 : ((List.range work.length).map (T ∘ fun j => visit N data work idx greater j)).sum =
      work.length * Census.visit N data.length work.length := by
    have e : (List.range work.length).map (T ∘ fun j => visit N data work idx greater j) =
        (List.range work.length).map (fun _ => Census.visit N data.length work.length) :=
      List.map_congr_left (fun j hj => hv j hj)
    rw [e, sum_const, List.length_range]
  have e2 : ((List.range work.length).map (T ∘ inv ∘ fun j => visit N data work idx greater j)).sum =
      work.length * Census.visit N data.length work.length := by
    rw [← e1]; congr 1; apply List.map_congr_left; intro j _; simp [Function.comp]
  rw [e1, e2]; ring


/-! ## Modulus-free bounds -/

theorem chain_le (i : ℕ) (k0 : Bool) : Census.chain i k0 ≤ Census.chain i true := by
  cases k0 <;> simp [Census.chain]

theorem carry_le (n k : ℕ) (c : Bool) : Census.carry n k c ≤ Census.carryUB n c := by
  unfold Census.carry Census.carryUB
  dsimp only
  have := chain_le (n - 2) ((k % 2 ^ n).testBit 0)
  generalize (k % 2 ^ n).testBit 0 = k0 at this ⊢
  generalize (k % 2 ^ n).testBit (n - 1) = kt
  obtain h | h | h | h : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · simp [h]
  · subst h; cases c <;> cases k0 <;> simp
  · subst h; cases c <;> cases k0 <;> cases kt <;> simp [Census.ctrlTof, Census.mcx]
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    cases c <;> cases kt <;> simp <;> omega

theorem geConst_le (n C : ℕ) (c : Bool) : Census.geConst n C c ≤ Census.carryUB n c := by
  unfold Census.geConst; split
  · exact Nat.zero_le _
  · exact carry_le _ _ _

theorem offsetAux_le (fuel : ℕ) : ∀ (n c : ℕ) (ctrl : Bool), Census.offsetAux fuel n c ctrl ≤ Census.offsetUBAux fuel n ctrl := by
  induction fuel with
  | zero => intro n c ctrl; exact le_refl _
  | succ fuel ih =>
    intro n c ctrl
    simp only [Census.offsetAux, Census.offsetUBAux]
    by_cases h : c % 2 ^ n = 0 ∨ n ≤ 1
    · simp only [h, ↓reduceIte]; exact Nat.zero_le _
    · have hn : ¬ n ≤ 1 := fun hn => h (Or.inr hn)
      simp only [hn, ↓reduceIte]
      have e1 := ih ((n + 1) / 2) (c % 2 ^ n % 2 ^ ((n + 1) / 2)) ctrl
      have e2 := ih (n - (n + 1) / 2) (c % 2 ^ n / 2 ^ ((n + 1) / 2)) ctrl
      have e3 := carry_le ((n + 1) / 2) (c % 2 ^ n % 2 ^ ((n + 1) / 2)) ctrl
      split_ifs <;> omega

theorem offset_le (n c : ℕ) (ctrl : Bool) : Census.offset n c ctrl ≤ Census.offsetUB n ctrl :=
  offsetAux_le n n c ctrl

theorem visit_le (N d m : ℕ) : Census.visit N d m ≤ Census.visitUB d m := by
  unfold Census.visit Census.visitUB
  have := geConst_le (d - 1) ((N + 1) / 2) false
  have := offset_le (d - 1) (Census.negMod (d - 1) ((N + 1) / 2)) true
  dsimp only; omega

theorem boundStmt' : BoundStmt := by
  intro N d m
  refine ⟨?_, ?_⟩
  · unfold Census.step3 Census.step3UB
    have := geConst_le d N false
    have := offset_le d (Census.negMod d N) true
    omega
  · unfold Census.step4 Census.step4UB
    have := geConst_le d N false
    have := Nat.mul_le_mul_left (2 * m) (visit_le N d m)
    omega

/-! ## The 2048-bit numerals -/

theorem indexWidth_2347 : indexWidth 2347 = 12 := by
  unfold indexWidth
  have : Nat.log2 2347 = 11 := (Nat.log2_eq_iff (by decide)).2 ⟨by decide, by decide⟩
  rw [this]

theorem numerals2048Stmt' : Numerals2048Stmt := by
  refine ⟨by decide, ?_, indexWidth_2347⟩
  unfold Census.step4UB Census.visitUB
  rw [indexWidth_2347]
  decide

theorem pQ3_nonvacuous' : Census.step4 5 4 4 ≤ Census.step4UB 4 4 ∧ 0 < Census.step4 5 4 4 :=
  ⟨(boundStmt' 5 4 4).2, by unfold Census.step4; omega⟩


/-! ## Support -/

/-- Every wire of every gate of `l` is in `S`. -/
def Sup (S : List ℕ) (l : List QOp) : Prop := ∀ o ∈ l, ∀ q ∈ o.wires, q ∈ S

theorem Sup_nil (S : List ℕ) : Sup S [] := fun _ h => absurd h List.not_mem_nil

theorem Sup_append {S : List ℕ} {l₁ l₂ : List QOp} : Sup S (l₁ ++ l₂) ↔ Sup S l₁ ∧ Sup S l₂ := by
  simp only [Sup, List.mem_append]
  exact ⟨fun h => ⟨fun o ho => h o (Or.inl ho), fun o ho => h o (Or.inr ho)⟩,
    fun h o ho => ho.elim (h.1 o) (h.2 o)⟩

theorem Sup_cons {S : List ℕ} {o : QOp} {l : List QOp} : Sup S (o :: l) ↔ (∀ q ∈ o.wires, q ∈ S) ∧ Sup S l := by
  simp only [Sup, List.mem_cons]
  exact ⟨fun h => ⟨h o (Or.inl rfl), fun o' ho' => h o' (Or.inr ho')⟩,
    fun h o' ho' => ho'.elim (fun e => e ▸ h.1) (h.2 o')⟩

theorem Sup_flatMap {α : Type} {S : List ℕ} {l : List α} {f : α → List QOp} :
    Sup S (l.flatMap f) ↔ ∀ a ∈ l, Sup S (f a) := by
  simp only [Sup, List.mem_flatMap]
  exact ⟨fun h a ha o ho => h o ⟨a, ha, ho⟩, fun h o ⟨a, ha, ho⟩ => h a ha o ho⟩

theorem Sup_map {α : Type} {S : List ℕ} {l : List α} {f : α → QOp} :
    Sup S (l.map f) ↔ ∀ a ∈ l, ∀ q ∈ (f a).wires, q ∈ S := by
  simp only [Sup, List.mem_map]
  exact ⟨fun h a ha => h (f a) ⟨a, ha, rfl⟩, fun h o ⟨a, ha, e⟩ => e ▸ h a ha⟩

theorem Sup_inv {S : List ℕ} {l : List QOp} : Sup S (inv l) ↔ Sup S l := by
  simp only [Sup, inv, List.mem_reverse]

theorem Sup_mono {S S' : List ℕ} {l : List QOp} (h : ∀ q ∈ S, q ∈ S') : Sup S l → Sup S' l :=
  fun hs o ho q hq => h q (hs o ho q hq)

theorem Sup_ite {S : List ℕ} (c : Bool) {l₁ l₂ : List QOp} (h₁ : Sup S l₁) (h₂ : Sup S l₂) :
    Sup S (if c then l₁ else l₂) := by cases c <;> assumption

theorem wires3 {S : List ℕ} {a b t : ℕ} (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S) : ∀ q ∈ (QOp.tof a b t).wires, q ∈ S := by
  intro q hq; simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

theorem wires2 {S : List ℕ} {c t : ℕ} (hc : c ∈ S) (ht : t ∈ S) : ∀ q ∈ (QOp.cnot c t).wires, q ∈ S := by
  intro q hq; simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem wires1 {S : List ℕ} {q0 : ℕ} (h : q0 ∈ S) : ∀ q ∈ (QOp.x q0).wires, q ∈ S := by
  intro q hq; simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  exact hq ▸ h

theorem getD_mem_of {l S : List ℕ} {j : ℕ} (hj : j < l.length) (h : ∀ x ∈ l, x ∈ S) : l.getD j 0 ∈ S :=
  h _ (getD_mem l j hj)

theorem Sup_mcx (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (h : ctrls.length - 2 ≤ dirty.length) :
    Sup (ctrls ++ t :: dirty) (mcx ctrls t dirty) := by
  have hc : ∀ i, i < ctrls.length → ctrls.getD i 0 ∈ ctrls ++ t :: dirty :=
    fun i hi => getD_mem_of hi (fun x hx => List.mem_append_left _ hx)
  have hd : ∀ i, i + 2 < ctrls.length → dirty.getD i 0 ∈ ctrls ++ t :: dirty :=
    fun i hi => getD_mem_of (by omega) (fun x hx => List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have ht : t ∈ ctrls ++ t :: dirty := List.mem_append_right _ (List.mem_cons_self ..)
  rcases hk : ctrls with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · simp only [mcx]; exact Sup_cons.2 ⟨wires1 (hk ▸ ht), Sup_nil _⟩
  · simp only [mcx]
    exact Sup_cons.2 ⟨wires2 (by simp) (hk ▸ ht), Sup_nil _⟩
  · simp only [mcx]
    exact Sup_cons.2 ⟨wires3 (by simp) (by simp) (hk ▸ ht), Sup_nil _⟩
  · rw [← hk]
    have hk3 : 3 ≤ ctrls.length := by simp [hk]
    have e : mcx ctrls t dirty =
        let k := ctrls.length
        let c := fun i => ctrls.getD i 0
        let a := fun i => dirty.getD i 0
        let top := QOp.tof (c (k - 1)) (a (k - 3)) t
        let down := (List.range (k - 3)).map fun s => let i := k - 2 - s; QOp.tof (c i) (a (i - 2)) (a (i - 1))
        let bottom := QOp.tof (c 0) (c 1) (a 0)
        let up := (List.range (k - 3)).map fun s => let i := s + 2; QOp.tof (c i) (a (i - 2)) (a (i - 1))
        (top :: down ++ bottom :: up) ++ (top :: down ++ bottom :: up) := by
      rw [hk]; rfl
    rw [e]; dsimp only
    have half : Sup (ctrls ++ t :: dirty) (QOp.tof (ctrls.getD (ctrls.length - 1) 0) (dirty.getD (ctrls.length - 3) 0) t ::
        ((List.range (ctrls.length - 3)).map fun s => QOp.tof (ctrls.getD (ctrls.length - 2 - s) 0)
          (dirty.getD (ctrls.length - 2 - s - 2) 0) (dirty.getD (ctrls.length - 2 - s - 1) 0)) ++
        QOp.tof (ctrls.getD 0 0) (ctrls.getD 1 0) (dirty.getD 0 0) ::
        ((List.range (ctrls.length - 3)).map fun s => QOp.tof (ctrls.getD (s + 2) 0) (dirty.getD (s + 2 - 2) 0)
          (dirty.getD (s + 2 - 1) 0))) := by
      refine Sup_append.2 ⟨Sup_cons.2 ⟨wires3 (hc _ (by omega)) (hd _ (by omega)) ht, Sup_map.2 ?_⟩,
        Sup_cons.2 ⟨wires3 (hc _ (by omega)) (hc _ (by omega)) (hd _ (by omega)), Sup_map.2 ?_⟩⟩
      · intro s hs; rw [List.mem_range] at hs
        exact wires3 (hc _ (by omega)) (hd _ (by omega)) (hd _ (by omega))
      · intro s hs; rw [List.mem_range] at hs
        exact wires3 (hc _ (by omega)) (hd _ (by omega)) (hd _ (by omega))
    exact Sup_append.2 ⟨half, half⟩


theorem sub_app_l {l₁ l₂ S : List ℕ} (h : ∀ q ∈ l₁ ++ l₂, q ∈ S) : ∀ q ∈ l₁, q ∈ S := fun q hq => h q (List.mem_append_left _ hq)
theorem sub_app_r {l₁ l₂ S : List ℕ} (h : ∀ q ∈ l₁ ++ l₂, q ∈ S) : ∀ q ∈ l₂, q ∈ S := fun q hq => h q (List.mem_append_right _ hq)

theorem Sup_allX (pattern : List (ℕ × Bool)) (t : ℕ) (dirty : List ℕ) (h : pattern.length - 2 ≤ dirty.length) :
    Sup (pattern.map Prod.fst ++ t :: dirty) (allX pattern t dirty) := by
  have hm := Sup_mcx (pattern.map Prod.fst) t dirty (by simpa using h)
  have hf : Sup (pattern.map Prod.fst ++ t :: dirty) ((pattern.filter fun p => !p.2).map fun p => QOp.x p.1) := by
    refine Sup_map.2 fun p hp => wires1 (List.mem_append_left _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩))
  unfold allX; dsimp only
  exact Sup_append.2 ⟨Sup_append.2 ⟨hf, hm⟩, hf⟩

theorem Sup_ctrlGate {S : List ℕ} (ctrl : Option ℕ) (spare : List ℕ) (o : QOp) (ho : ∀ q ∈ o.wires, q ∈ S)
    (hc : ∀ c ∈ ctrl.toList, c ∈ S) (hs : ∀ q ∈ spare, q ∈ S) (hsp : ctrl.isSome → 1 ≤ spare.length) :
    Sup S (ctrlGate ctrl spare o) := by
  cases ctrl with
  | none => rw [ctrlGate_none]; exact Sup_cons.2 ⟨ho, Sup_nil _⟩
  | some c =>
    have hcS : c ∈ S := hc c (by simp)
    cases o with
    | x q => exact Sup_cons.2 ⟨wires2 hcS (ho q (by simp [QOp.wires])), Sup_nil _⟩
    | cnot a t => exact Sup_cons.2 ⟨wires3 hcS (ho a (by simp [QOp.wires])) (ho t (by simp [QOp.wires])), Sup_nil _⟩
    | tof a b t =>
      refine Sup_mono ?_ (Sup_mcx [c, a, b] t spare (by simpa using hsp rfl))
      intro q hq
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq
      · exact hcS
      · exact ho _ (by simp [QOp.wires])
      · exact ho _ (by simp [QOp.wires])
      · exact ho _ (by simp [QOp.wires])
      · exact hs q hq

theorem Sup_lift {S : List ℕ} (ctrl : Option ℕ) (spare : List ℕ) (P : QOp → Bool) (os : List QOp) (h : Sup S os)
    (hc : ∀ c ∈ ctrl.toList, c ∈ S) (hs : ∀ q ∈ spare, q ∈ S) (hsp : ctrl.isSome → 1 ≤ spare.length) :
    Sup S (os.flatMap fun o => if P o then ctrlGate ctrl spare o else [o]) := by
  refine Sup_flatMap.2 fun o ho => ?_
  split
  · exact Sup_ctrlGate ctrl spare o (h o ho) hc hs hsp
  · exact Sup_cons.2 ⟨h o ho, Sup_nil _⟩

theorem Sup_chain {S : List ℕ} (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i)
    (ha : ∀ j, j ≤ i → a.getD j 0 ∈ S) (hg : ∀ j, 1 ≤ j → j ≤ i → g j ∈ S) : Sup S (carryChain a kb g i) := by
  unfold carryChain
  simp only [atb_eq]
  refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_flatMap.2 fun s hs => ?_, ?_⟩, Sup_flatMap.2 fun s hs => ?_⟩
  · rw [List.mem_range] at hs
    refine Sup_append.2 ⟨Sup_ite _ ?_ (Sup_nil _), Sup_cons.2 ⟨wires3 (hg _ (by omega) (by omega)) (ha _ (by omega))
      (hg _ (by omega) (by omega)), Sup_nil _⟩⟩
    exact Sup_cons.2 ⟨wires2 (ha _ (by omega)) (hg _ (by omega) (by omega)),
      Sup_cons.2 ⟨wires1 (ha _ (by omega)), Sup_nil _⟩⟩
  · refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_ite _ ?_ (Sup_nil _), Sup_ite _ ?_ (Sup_nil _)⟩, Sup_ite _ ?_ (Sup_nil _)⟩
    · exact Sup_cons.2 ⟨wires2 (ha 1 hi) (hg 1 le_rfl hi), Sup_cons.2 ⟨wires1 (ha 1 hi), Sup_nil _⟩⟩
    · exact Sup_cons.2 ⟨wires3 (ha 0 (by omega)) (ha 1 hi) (hg 1 le_rfl hi), Sup_nil _⟩
    · exact Sup_cons.2 ⟨wires1 (ha 1 hi), Sup_nil _⟩
  · rw [List.mem_range] at hs
    refine Sup_cons.2 ⟨wires3 (hg _ (by omega) (by omega)) (ha _ (by omega)) (hg _ (by omega) (by omega)),
      Sup_ite _ (Sup_cons.2 ⟨wires1 (ha _ (by omega)), Sup_nil _⟩) (Sup_nil _)⟩

theorem Sup_carry (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (h : a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) :
    Sup (a ++ t :: dirty ++ ctrl.toList) (carry a k t dirty ctrl) := by
  set S := a ++ t :: dirty ++ ctrl.toList with hS
  have hA : ∀ j, j < a.length → a.getD j 0 ∈ S := fun j hj => getD_mem_of hj (fun q hq => by simp [hS, hq])
  have hD : ∀ j, j < dirty.length → dirty.getD j 0 ∈ S := fun j hj => getD_mem_of hj (fun q hq => by simp [hS, hq])
  have hT : t ∈ S := by simp [hS]
  have hc : ∀ c ∈ ctrl.toList, c ∈ S := fun c hc => by simp [hS, hc]
  have hs : ∀ q ∈ dirty.drop (a.length - 2), q ∈ S := fun q hq => by simp [hS, List.mem_of_mem_drop hq]
  have hsp : ctrl.isSome → 1 ≤ (dirty.drop (a.length - 2)).length := by
    intro hc'; simp only [hc', ↓reduceIte] at h; simp; omega
  unfold carry
  dsimp only
  simp only [atb_eq]
  obtain h0 | h1 | h2 | h3 : a.length = 0 ∨ a.length = 1 ∨ a.length = 2 ∨ 3 ≤ a.length := by omega
  · simp only [h0, ↓reduceIte]; exact Sup_nil _
  · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
    refine Sup_lift _ _ _ _ (Sup_ite _ (Sup_cons.2 ⟨wires2 (hA 0 (by omega)) hT, Sup_nil _⟩) (Sup_nil _)) hc
      (by rw [h1] at hs; exact hs) (by rw [h1] at hsp; exact hsp)
  · simp only [h2, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    refine Sup_lift _ _ _ _ ?_ hc (by rw [h2] at hs; exact hs) (by rw [h2] at hsp; exact hsp)
    refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_ite _ ?_ (Sup_nil _), Sup_ite _ ?_ (Sup_nil _)⟩, Sup_ite _ ?_ (Sup_nil _)⟩
    · exact Sup_cons.2 ⟨wires2 (hA _ (by omega)) hT, Sup_cons.2 ⟨wires1 (hA _ (by omega)), Sup_nil _⟩⟩
    · exact Sup_cons.2 ⟨wires3 (hA 0 (by omega)) (hA 1 (by omega)) hT, Sup_nil _⟩
    · exact Sup_cons.2 ⟨wires1 (hA _ (by omega)), Sup_nil _⟩
  · have h0 : a.length ≠ 0 := by omega
    have h1 : a.length ≠ 1 := by omega
    have h2 : a.length ≠ 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hch := Sup_chain (S := S) a (fun i => (k % 2 ^ a.length).testBit i) (fun i => dirty.getD (i - 1) 0)
      (a.length - 2) (by omega) (fun j hj => hA j (by omega)) (fun j hj1 hj2 => hD _ (by
        have : a.length - 2 ≤ dirty.length := by split at h <;> omega
        omega))
    have hg : dirty.getD (a.length - 2 - 1) 0 ∈ S := hD _ (by
        have : a.length - 2 ≤ dirty.length := by split at h <;> omega
        omega)
    refine Sup_append.2 ⟨Sup_lift _ _ _ _ ?_ hc hs hsp, hch⟩
    refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_ite _ ?_ (Sup_nil _), ?_⟩, hch⟩, ?_⟩,
      Sup_ite _ ?_ (Sup_nil _)⟩
    · exact Sup_cons.2 ⟨wires2 (hA _ (by omega)) hT, Sup_cons.2 ⟨wires1 (hA _ (by omega)), Sup_nil _⟩⟩
    · exact Sup_cons.2 ⟨wires3 hg (hA _ (by omega)) hT, Sup_nil _⟩
    · exact Sup_cons.2 ⟨wires3 hg (hA _ (by omega)) hT, Sup_nil _⟩
    · exact Sup_cons.2 ⟨wires1 (hA _ (by omega)), Sup_nil _⟩


theorem Sup_geConst (x : List ℕ) (C t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (h : x.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) :
    Sup (x ++ t :: dirty ++ ctrl.toList) (geConst x C t dirty ctrl) := by
  unfold geConst
  split
  · cases ctrl with
    | none => exact Sup_cons.2 ⟨wires1 (by simp), Sup_nil _⟩
    | some c => exact Sup_cons.2 ⟨wires2 (by simp) (by simp), Sup_nil _⟩
  · split
    · exact Sup_nil _
    · exact Sup_carry x _ t dirty ctrl h

theorem Sup_takahashiAdd (a b : List ℕ) (h : a.length ≤ b.length) : Sup (a ++ b) (takahashiAdd a b) := by
  have hA : ∀ j, j < a.length → a.getD j 0 ∈ a ++ b := fun j hj => getD_mem_of hj (fun q hq => by simp [hq])
  have hB : ∀ j, j < a.length → b.getD j 0 ∈ a ++ b := fun j hj => getD_mem_of (by omega) (fun q hq => by simp [hq])
  unfold takahashiAdd
  dsimp only
  simp only [atb_eq]
  split
  · split
    · exact Sup_cons.2 ⟨wires2 (hA 0 (by omega)) (hB 0 (by omega)), Sup_nil _⟩
    · exact Sup_nil _
  · refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact Sup_map.2 fun s hs => by rw [List.mem_range] at hs; exact wires2 (hA _ (by omega)) (hB _ (by omega))
    · exact Sup_map.2 fun s hs => by rw [List.mem_range] at hs; exact wires2 (hA _ (by omega)) (hA _ (by omega))
    · exact Sup_map.2 fun s hs => by
        rw [List.mem_range] at hs; exact wires3 (hA _ (by omega)) (hB _ (by omega)) (hA _ (by omega))
    · exact Sup_flatMap.2 fun s hs => by
        rw [List.mem_range] at hs
        exact Sup_cons.2 ⟨wires2 (hA _ (by omega)) (hB _ (by omega)),
          Sup_cons.2 ⟨wires3 (hA _ (by omega)) (hB _ (by omega)) (hA _ (by omega)), Sup_nil _⟩⟩
    · exact Sup_map.2 fun s hs => by rw [List.mem_range] at hs; exact wires2 (hA _ (by omega)) (hA _ (by omega))
    · exact Sup_map.2 fun s hs => by rw [List.mem_range] at hs; exact wires2 (hA _ (by omega)) (hB _ (by omega))

theorem Sup_increment (x dirty : List ℕ) : Sup (x ++ dirty) (increment x dirty) := by
  unfold increment
  split
  · exact Sup_map.2 fun q hq => wires1 (by simp [hq])
  · dsimp only
    have ht := Sup_takahashiAdd (dirty.take x.length) x (by simp)
    have hsub : ∀ q ∈ dirty.take x.length ++ x, q ∈ x ++ dirty := fun q hq => by
      simp only [List.mem_append] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inr (List.mem_of_mem_take hq)
      · exact Or.inl hq
    have hs := Sup_mono hsub (Sup_inv.2 ht)
    have hf : Sup (x ++ dirty) ((dirty.take x.length).map QOp.x) :=
      Sup_map.2 fun q hq => wires1 (by simp [List.mem_of_mem_take hq])
    exact Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨hs, hf⟩, hs⟩, hf⟩

theorem Sup_addCarryBit {S : List ℕ} (xH : List ℕ) (g : ℕ) (toggle : List QOp) (dirty : List ℕ)
    (hxH : ∀ q ∈ xH, q ∈ S) (hg : g ∈ S) (hd : ∀ q ∈ dirty, q ∈ S) (ht : Sup S toggle) :
    Sup S (addCarryBit xH g toggle dirty) := by
  have hinc : Sup S (increment (g :: xH) dirty ++ [QOp.x g]) := by
    refine Sup_append.2 ⟨Sup_mono ?_ (Sup_increment (g :: xH) dirty), Sup_cons.2 ⟨wires1 hg, Sup_nil _⟩⟩
    intro q hq; simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact hg
    · exact hxH q hq
    · exact hd q hq
  have hcc : Sup S (xH.map fun q => QOp.cnot g q) := Sup_map.2 fun q hq => wires2 hg (hxH q hq)
  unfold addCarryBit; dsimp only
  exact Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨hcc, Sup_inv.2 hinc⟩, ht⟩, hinc⟩, ht⟩, hcc⟩

theorem Sup_offsetAux (fuel : ℕ) : ∀ (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ),
    Sup (x ++ g :: dirty ++ ctrl.toList) (offsetAux fuel x c g dirty ctrl) := by
  induction fuel with
  | zero => intro x c g dirty ctrl; exact Sup_nil _
  | succ fuel ih =>
    intro x c g dirty ctrl
    simp only [offsetAux]
    simp only [atb_eq]
    split
    · exact Sup_nil _
    split
    · rename_i _ h1
      cases ctrl with
      | some k => exact Sup_cons.2 ⟨wires2 (List.mem_append_right _ (by simp))
          (List.mem_append_left _ (List.mem_append_left _ (getD_mem x 0 (by omega)))), Sup_nil _⟩
      | none => exact Sup_cons.2 ⟨wires1 (List.mem_append_left _ (List.mem_append_left _ (getD_mem x 0 (by omega)))),
          Sup_nil _⟩
    · rename_i hc0 _
      have hn0 : x.length ≠ 0 := by
        intro h0; rw [h0, Nat.pow_zero, Nat.mod_one] at hc0; exact hc0 rfl
      set L := (x.length + 1) / 2 with hL
      have hsplit : x.take L ++ x.drop L = x := List.take_append_drop L x
      have hmem : ∀ q, q ∈ x.take L ∨ q ∈ x.drop L → q ∈ x := fun q hq => by
        rw [← hsplit]; exact List.mem_append.2 hq
      refine Sup_append.2 ⟨Sup_append.2 ⟨?_, Sup_mono ?_ (ih _ _ _ _ _)⟩, Sup_mono ?_ (ih _ _ _ _ _)⟩
      · split
        · exact Sup_nil _
        · refine Sup_addCarryBit _ _ _ _ (fun q hq => by simp [hmem q (Or.inr hq)]) (by simp)
            (fun q hq => by
              simp only [List.mem_append] at hq
              rcases hq with hq | hq
              · simp [hmem q (Or.inl hq)]
              · simp [hq]) ?_
          refine Sup_mono ?_ (Sup_carry _ _ _ _ _ ?_)
          · intro q hq
            simp only [List.mem_append, List.mem_cons] at hq
            rcases hq with ((hq | rfl | hq | hq) | hq)
            · simp [hmem q (Or.inl hq)]
            · simp
            · simp [hmem q (Or.inr hq)]
            · simp [hq]
            · simp [hq]
          · rcases ctrl with _ | k <;>
              simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.length_take,
                List.length_append, List.length_drop] <;> omega
      · intro q hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with ((hq | rfl | hq | hq) | hq)
        · simp [hmem q (Or.inl hq)]
        · simp
        · simp [hmem q (Or.inr hq)]
        · simp [hq]
        · simp [hq]
      · intro q hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with ((hq | rfl | hq | hq) | hq)
        · simp [hmem q (Or.inr hq)]
        · simp
        · simp [hmem q (Or.inl hq)]
        · simp [hq]
        · simp [hq]

theorem Sup_offset (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) :
    Sup (x ++ g :: dirty ++ ctrl.toList) (offset x c g dirty ctrl) := Sup_offsetAux _ _ _ _ _ _

theorem fst_mem_zipIdx {l : List ℕ} {p : ℕ × ℕ} (h : p ∈ l.zipIdx) : p.1 ∈ l := by
  have : p.1 ∈ l.zipIdx.map Prod.fst := List.mem_map.2 ⟨p, h, rfl⟩
  rwa [List.zipIdx_map_fst] at this

theorem Sup_firstDiff (idx : List ℕ) (greater wbit qbit code : ℕ) (dirty : List ℕ) (hp : lowBit code < idx.length)
    (hd : idx.length - 1 ≤ dirty.length) :
    Sup (wbit :: qbit :: greater :: idx ++ dirty) (firstDiff idx greater wbit qbit code dirty) := by
  set S := wbit :: qbit :: greater :: idx ++ dirty with hS
  have hI : ∀ q ∈ idx, q ∈ S := fun q hq => by simp [hS, hq]
  have hD : ∀ q ∈ dirty, q ∈ S := fun q hq => by simp [hS, hq]
  have hpiv : idx.getD (lowBit code) 0 ∈ S := hI _ (getD_mem _ _ hp)
  have hw : wbit ∈ S := by simp [hS]
  have hq : qbit ∈ S := by simp [hS]
  have hg : greater ∈ S := by simp [hS]
  unfold firstDiff
  dsimp only
  simp only [atb_eq]
  have hturn : Sup S (((idx.zipIdx).filter fun p => p.2 ≠ lowBit code && code.testBit p.2).map
      fun p => QOp.cnot (idx.getD (lowBit code) 0) p.1) :=
    Sup_map.2 fun p hp' => wires2 hpiv (hI _ (fst_mem_zipIdx (List.mem_filter.1 hp').1))
  have hins : Sup S (allX ((wbit, true) :: ((idx.zipIdx).filter fun p => p.2 ≠ lowBit code).map fun p => (p.1, false))
      (idx.getD (lowBit code) 0) dirty) := by
    refine Sup_mono ?_ (Sup_allX _ _ _ (by
      simp only [List.length_cons, List.length_map]; rw [length_filter_zipIdx _ _ hp]; omega))
    intro q hq'
    simp only [List.map_cons, List.map_map, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      Function.comp] at hq'
    rcases hq' with rfl | ⟨p, hp', rfl⟩ | rfl | hq'
    · exact hw
    · exact hI _ (fst_mem_zipIdx (List.mem_filter.1 hp').1)
    · exact hpiv
    · exact hD _ hq'
  have hmark : Sup S (allX ((wbit, true) :: (idx.zipIdx).map fun p => (p.1, code.testBit p.2)) greater dirty) := by
    refine Sup_mono ?_ (Sup_allX _ _ _ (by simp; omega))
    intro q hq'
    simp only [List.map_cons, List.map_map, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      Function.comp] at hq'
    rcases hq' with rfl | ⟨p, hp', rfl⟩ | rfl | hq'
    · exact hw
    · exact hI _ (fst_mem_zipIdx hp')
    · exact hg
    · exact hD _ hq'
  exact Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_cons.2 ⟨wires2 hq hw, Sup_nil _⟩,
    hturn⟩, hins⟩, hturn⟩, Sup_cons.2 ⟨wires2 hq hw, Sup_nil _⟩⟩, hmark⟩


theorem log2_lt_self (n : ℕ) (h : 1 ≤ n) : Nat.log2 n < n := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_lt_self 2 (by omega)

theorem le_length_filter_ne (l : List ℕ) (a : ℕ) (hl : l.Nodup) (ha : a ∈ l) (n : ℕ) (h : n ≤ l.length - 1) :
    n ≤ (l.filter fun x => decide (x ≠ a)).length := by
  rw [length_filter_ne l a hl ha]; exact h

theorem Sup_visit (N : ℕ) (data work idx : List ℕ) (greater j : ℕ) (hnd : (data ++ work).Nodup)
    (hw : 3 ≤ work.length) (hd : 1 ≤ data.length) (hj : j < work.length)
    (hidx : idx.length = indexWidth work.length) (hpool : data.length ≤ work.length + 2) :
    Sup (data ++ work ++ [greater] ++ idx) (visit N data work idx greater j) := by
  set S := data ++ work ++ [greater] ++ idx with hS
  have hwn := (List.nodup_append.1 hnd).2.1
  have hwm : work.getD (work.length - 1 - j) 0 ∈ work := getD_mem _ _ (by omega)
  have hD : ∀ q ∈ data, q ∈ S := fun q hq => by simp [hS, hq]
  have hW : ∀ q ∈ work, q ∈ S := fun q hq => by simp [hS, hq]
  have hR : ∀ q ∈ rotated data j, q ∈ S := fun q hq => hD q ((rotated_perm data j).mem_iff.1 hq)
  have hP : ∀ q ∈ work.filter (fun x => decide (x ≠ work.getD (work.length - 1 - j) 0)), q ∈ S :=
    fun q hq => hW q (List.mem_filter.1 hq).1
  have hrl := rotated_length data j
  have hq0 : (rotated data j).getD 0 0 ∈ S := hR _ (getD_mem _ _ (by omega))
  have hge : (List.drop 1 (rotated data j)).length - 2 + (if (none : Option ℕ).isSome then 1 else 0) ≤
      (work.filter fun x => decide (x ≠ work.getD (work.length - 1 - j) 0)).length := by
    simp only [List.length_drop, hrl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact le_length_filter_ne work _ hwn hwm _ (by omega)
  have hfd : idx.length - 1 ≤ (work.filter fun x => decide (x ≠ work.getD (work.length - 1 - j) 0)).length := by
    have := log2_lt_self work.length (by omega)
    exact le_length_filter_ne work _ hwn hwm _ (by rw [hidx, indexWidth]; omega)
  have hpiv : lowBit (j + 1) < idx.length := by
    have := lowBit_le (j + 1)
    have := log2_mono (show j + 1 ≤ work.length by omega)
    rw [hidx, indexWidth]; omega
  have hp0 : 1 ≤ (work.filter fun x => decide (x ≠ work.getD (work.length - 1 - j) 0)).length :=
    le_length_filter_ne work _ hwn hwm _ (by omega)
  unfold visit
  dsimp only
  simp only [atb_eq]
  refine Sup_append.2 ⟨Sup_append.2 ⟨?_, ?_⟩, ?_⟩
  · refine Sup_mono ?_ (Sup_geConst _ _ _ _ none hge)
    intro q hq
    simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hR q (List.mem_of_mem_drop hq)
    · exact hq0
    · exact hP q hq
  · refine Sup_mono ?_ (Sup_offset _ _ _ _ _)
    intro q hq
    simp only [Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((hq | rfl | hq) | rfl)
    · exact hR q (List.mem_of_mem_drop hq)
    · exact hP _ (getD_mem _ _ hp0)
    · exact hP q (List.mem_of_mem_drop hq)
    · exact hq0
  · refine Sup_mono ?_ (Sup_firstDiff _ _ _ _ _ _ hpiv hfd)
    intro q hq
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | rfl | hq | hq
    · exact hW _ hwm
    · exact hq0
    · simp [hS]
    · simp [hS, hq]
    · exact hP q hq

theorem Sup_step3 (N : ℕ) (data work : List ℕ) (flag : ℕ) (hw : 2 ≤ work.length)
    (hd : data.length ≤ work.length + 2) : Sup (data ++ work ++ [flag]) (step3 N data work flag) := by
  obtain ⟨w0, ws, rfl⟩ : ∃ w0 ws, work = w0 :: ws := by
    rcases work with _ | ⟨w0, ws⟩
    · simp at hw
    · exact ⟨w0, ws, rfl⟩
  unfold step3
  dsimp only
  simp only [atb_eq]
  refine Sup_append.2 ⟨Sup_mono ?_ (Sup_geConst _ _ _ _ none (by simp at hd ⊢; omega)), Sup_mono ?_ (Sup_offset _ _ _ _ _)⟩
  · intro q hq; simp only [Option.toList_none, List.append_nil, List.mem_append, List.mem_cons] at hq ⊢; tauto
  · intro q hq; simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, Option.toList_some,
      List.mem_append, List.mem_cons] at hq ⊢; tauto

theorem Sup_flatten {S : List ℕ} {l : List (List QOp)} : Sup S l.flatten ↔ ∀ x ∈ l, Sup S x := by
  simp only [Sup, List.mem_flatten]
  exact ⟨fun h x hx o ho => h o ⟨x, hx, ho⟩, fun h o ⟨x, hx, ho⟩ => h x hx o ho⟩

theorem Sup_step4 (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ)
    (h : Step4Layout N data work flag valid greater idx) :
    Sup (data ++ work ++ [flag, valid, greater] ++ idx) (step4 N data work flag valid greater idx) := by
  set S := data ++ work ++ [flag, valid, greater] ++ idx with hS
  have hdw : (data ++ work).Nodup :=
    h.nodup.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hv : ∀ j ∈ List.range work.length, Sup S (visit N data work idx greater j) := by
    intro j hj
    refine Sup_mono ?_ (Sup_visit N data work idx greater j hdw h.workWide (by have := h.dataWide; omega)
      (List.mem_range.1 hj) h.idxWidth h.pools)
    intro q hq
    simp only [hS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    tauto
  have hvops : Sup S (geConst data N valid work none ++ [QOp.x valid]) := by
    refine Sup_append.2 ⟨Sup_mono ?_ (Sup_geConst _ _ _ _ none (by have := h.pools; simp; omega)),
      Sup_cons.2 ⟨wires1 (by simp [hS]), Sup_nil _⟩⟩
    intro q hq
    simp only [hS, Option.toList_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq ⊢
    tauto
  unfold step4
  dsimp only
  refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨hvops, ?_⟩, ?_⟩, ?_⟩, Sup_inv.2 hvops⟩
  · exact Sup_flatten.2 fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; exact hv j hj
  · exact Sup_cons.2 ⟨wires3 (by simp [hS]) (by simp [hS]) (by simp [hS]), Sup_nil _⟩
  · exact Sup_flatten.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
      exact Sup_inv.2 (hv j hj)

theorem supportStmt' : SupportStmt :=
  ⟨fun N data work flag _ hw hd => Sup_step3 N data work flag hw hd,
   fun N data work flag valid greater idx h => Sup_step4 N data work flag valid greater idx h⟩

end Shor.AF.Quotient.PQ3

namespace Shor.AF.Quotient

/-- `thm:census` (P-Q3). -/
theorem censusStmt : CensusStmt :=
  ⟨fun N data work flag hnd hw => PQ3.T_step3 N data work flag hnd hw,
   fun N data work flag valid greater idx h => PQ3.T_step4 N data work flag valid greater idx h⟩

/-- `thm:bound` (P-Q3). -/
theorem boundStmt : BoundStmt := PQ3.boundStmt'

/-- `lem:num` (P-Q3). -/
theorem numerals2048Stmt : Numerals2048Stmt := PQ3.numerals2048Stmt'

/-- `thm:support` (P-Q3). -/
theorem supportStmt : SupportStmt := PQ3.supportStmt'

/-- `lem:nv` (P-Q3). -/
theorem pQ3_nonvacuous : Census.step4 5 4 4 ≤ Census.step4UB 4 4 ∧ 0 < Census.step4 5 4 4 := PQ3.pQ3_nonvacuous'

end Shor.AF.Quotient
