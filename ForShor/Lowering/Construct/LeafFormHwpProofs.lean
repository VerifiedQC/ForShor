import ForShor.Lowering.Construct.LeafFormStatements

namespace ForShor.Lowering.Construct.LeafForm

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open Shor ForShor.Lowering.Tree Shor.AF Shor.AF.KickForm
open Shor.AF.Quotient (QOp toLow inv)
open ForShor.Lowering.Construct ForShor.Lowering.Construct.X

-- ============================================================================
-- Node 1: `hwp_weight_tree` (`HwpWeightTreeStmt`)
-- ============================================================================

theorem popCount_le (n : ℕ) : popCount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [popCount]
    split_ifs with h0
    · omega
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have := ih (n / 2) hlt
      omega

theorem hwpChunkToffoli_rec (m : ℕ) :
    hwpChunkToffoli m = m / 2 + hwpChunkToffoli (m / 2) := by
  unfold hwpChunkToffoli
  by_cases hm : m = 0
  · subst hm; simp
  · rw [popCount, ite_eq_right hm]
    have hle := popCount_le (m / 2)
    omega

theorem hwpChunkRot_pos_rec {m : ℕ} (hm : 0 < m) :
    hwpChunkRot m = 1 + hwpChunkRot (m / 2) := by
  unfold hwpChunkRot Nat.size
  conv_lhs => rw [Nat.binaryRec]
  rw [dite_eq_right (by omega)]
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  omega

theorem qop_apply_apply (o : QOp) (s : ℕ → Bool) : o.apply (o.apply s) = s := by
  cases o with
  | x q => simp [QOp.apply]
  | cnot c t => by_cases h : c = t <;> simp [QOp.apply, h]
  | tof a c t =>
    by_cases h : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, h]
    · have h0 : a ≠ c := fun e => h (Or.inl e)
      have h1 : a ≠ t := fun e => h (Or.inr (Or.inl e))
      have h2 : c ≠ t := fun e => h (Or.inr (Or.inr e))
      simp [QOp.apply, h0, h1, h2]

theorem qrun_cons (o : QOp) (os : List QOp) (s : ℕ → Bool) :
    Quotient.run (o :: os) s = Quotient.run os (o.apply s) := rfl

theorem qrun_append (l1 l2 : List QOp) (s : ℕ → Bool) :
    Quotient.run (l1 ++ l2) s = Quotient.run l2 (Quotient.run l1 s) := by
  simp [Quotient.run, List.foldl_append]

theorem qrun_inv_run (ops : List QOp) (s : ℕ → Bool) :
    Quotient.run (inv ops) (Quotient.run ops s) = s := by
  induction ops generalizing s with
  | nil => rfl
  | cons o os ih =>
    simp only [inv, List.reverse_cons] at ih ⊢
    have e : Quotient.run (o :: os) s = Quotient.run os (o.apply s) := rfl
    rw [qrun_append, e, ih]
    exact qop_apply_apply o s

/-- Full adder on `(p, u, v)` with fresh ancilla `a = false`:
leaves `(p + u + v) % 2` on `p` and `(p + u + v) / 2` on `a`, 1 Toffoli. -/
def faOps (p u v a : ℕ) : List QOp :=
  [.cnot p u, .cnot p v, .tof u v a, .cnot p a, .cnot u v, .cnot v p]

/-- Half adder on `(p, u)` with fresh ancilla `a = false`:
leaves `(p + u) % 2` on `p` and `(p + u) / 2` on `a`, 1 Toffoli. -/
def haOps (p u a : ℕ) : List QOp :=
  [.tof p u a, .cnot u p]

/-- One carry-save pass: reduces `p :: qs` with `A₁` ancillas to LSB `p` and carry wires `A₁`. -/
def passOps (p : ℕ) : List ℕ → List ℕ → List QOp
  | [], _ => []
  | [u], a :: _ => haOps p u a
  | [u], [] => []
  | u :: v :: rest, a :: as => faOps p u v a ++ passOps p rest as
  | _ :: _ :: _, [] => []

/-- The destructive weight tree of `Q` using ancillas `A`. -/
def hwpTree (Q A : List ℕ) : List QOp :=
  match Q with
  | [] => []
  | [_] => []
  | p :: u :: rest =>
    let k := (p :: u :: rest).length / 2
    passOps p (u :: rest) (A.take k) ++ hwpTree (A.take k) (A.drop k)
termination_by Q.length
decreasing_by
  simp only [List.length_take, List.length_cons]
  omega

/-- The `Nat.size |Q|` output weight wires (LSB first). -/
def hwpWout (Q A : List ℕ) : List ℕ :=
  match Q with
  | [] => []
  | [p] => [p]
  | p :: u :: rest =>
    let k := (p :: u :: rest).length / 2
    p :: hwpWout (A.take k) (A.drop k)
termination_by Q.length
decreasing_by
  simp only [List.length_take, List.length_cons]
  omega

theorem wiresOf_append (l₁ l₂ : List QOp) :
    wiresOf (l₁ ++ l₂) = wiresOf l₁ ∪ wiresOf l₂ := by
  ext q
  simp [wiresOf]

theorem tofDistinct_nil : TofDistinct [] := fun _ _ _ h => nomatch h

theorem tofDistinct_append {l₁ l₂ : List QOp} (h₁ : TofDistinct l₁) (h₂ : TofDistinct l₂) :
    TofDistinct (l₁ ++ l₂) := by
  intro a b t h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact h₁ a b t h
  · exact h₂ a b t h

theorem apply_eq_of_not_mem_wires {o : QOp} {q : ℕ} (hq : q ∉ o.wires) (s : ℕ → Bool) :
    o.apply s q = s q := by
  cases o with
  | x w =>
    simp only [QOp.wires, List.mem_singleton] at hq
    simp [QOp.apply, Function.update_of_ne hq]
  | cnot c t =>
    simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    by_cases hct : c = t <;> simp [QOp.apply, hct, Function.update_of_ne hq.2]
  | tof a b t =>
    simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    by_cases hbad : a = b ∨ a = t ∨ b = t <;> simp [QOp.apply, hbad, Function.update_of_ne hq.2.2]

theorem run_eq_of_not_mem_wiresOf {ops : List QOp} {q : ℕ} (hq : q ∉ wiresOf ops) (s : ℕ → Bool) :
    Quotient.run ops s q = s q := by
  induction ops generalizing s with
  | nil => rfl
  | cons o os ih =>
    rw [wiresOf_cons, Finset.mem_union, not_or] at hq
    have hq1 : q ∉ o.wires := by simpa using hq.1
    rw [qrun_cons, ih hq.2, apply_eq_of_not_mem_wires hq1]

theorem hammingWeight_congr {Q : List ℕ} {s₁ s₂ : ℕ → Bool} (h : ∀ q ∈ Q, s₁ q = s₂ q) :
    hammingWeight Q s₁ = hammingWeight Q s₂ := by
  induction Q with
  | nil => rfl
  | cons q qs ih =>
    unfold hammingWeight at ih ⊢
    rw [List.countP_cons, List.countP_cons, h q List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem regValue_congr {W : List ℕ} {s₁ s₂ : ℕ → Bool} (h : ∀ w ∈ W, s₁ w = s₂ w) :
    regValue W s₁ = regValue W s₂ := by
  unfold regValue
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hmem : W.getD j 0 ∈ W := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  rw [h _ hmem]

theorem regValue_cons (p : ℕ) (W : List ℕ) (s : ℕ → Bool) :
    regValue (p :: W) s = (if s p then 1 else 0) + 2 * regValue W s := by
  unfold regValue
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [List.getD_cons_zero, pow_zero]
  congr 1
  have hmap : List.map ((fun j => if s ((p :: W).getD j 0) then 2 ^ j else 0) ∘ Nat.succ) (List.range W.length) =
      List.map (fun j => 2 * (if s (W.getD j 0) then 2 ^ j else 0)) (List.range W.length) := by
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, List.getD_cons_succ, pow_succ']
    split_ifs <;> ring
  rw [hmap, List.sum_map_mul_left]

private theorem eval_update_at (f : ℕ → Bool) (w x : ℕ) (val : Bool) :
    Function.update f w val x = if x = w then val else f x := by
  by_cases h : x = w
  · subst h; simp
  · rw [Function.update_of_ne h, ite_eq_right h]

private theorem faOps_spec {p u v a : ℕ}
    (hpu : p ≠ u) (hpv : p ≠ v) (hpa : p ≠ a) (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a)
    (s : ℕ → Bool) (ha : s a = false) :
    (if Quotient.run (faOps p u v a) s p then 1 else 0) +
      2 * (if Quotient.run (faOps p u v a) s a then 1 else 0) =
      (if s p then 1 else 0) + (if s u then 1 else 0) + (if s v then 1 else 0) := by
  dsimp only [faOps, Quotient.run, List.foldl]
  simp only [QOp.apply, eval_update_at, or_self,
    hpu, hpu.symm, hpv, hpv.symm, hpa, hpa.symm,
    huv, huv.symm, hua, hua.symm, hva, hva.symm,
    ha, ite_true, ite_false]
  cases s p <;> cases s u <;> cases s v <;> rfl

private theorem haOps_spec {p u a : ℕ}
    (hpu : p ≠ u) (hpa : p ≠ a) (hua : u ≠ a)
    (s : ℕ → Bool) (ha : s a = false) :
    (if Quotient.run (haOps p u a) s p = true then 1 else 0) +
      2 * (if Quotient.run (haOps p u a) s a = true then 1 else 0) =
      (if s p = true then 1 else 0) + (if s u = true then 1 else 0) := by
  dsimp only [haOps, Quotient.run, List.foldl]
  simp only [QOp.apply, eval_update_at, or_self,
    hpu, hpu.symm, hpa, hpa.symm, hua, hua.symm,
    ha, ite_true, ite_false]
  cases s p <;> cases s u <;> rfl

private theorem passOps_spec (p : ℕ) (qs A₁ : List ℕ)
    (hpq : p ∉ qs) (hq_nodup : qs.Nodup) (ha_nodup : A₁.Nodup)
    (hpa : p ∉ A₁) (hqa : ∀ q ∈ qs, q ∉ A₁)
    (hlen : A₁.length = (qs.length + 1) / 2) :
    (passOps p qs A₁).countP QOp.isTof = A₁.length ∧
    wiresOf (passOps p qs A₁) ⊆ ((p :: qs) ++ A₁).toFinset ∧
    TofDistinct (passOps p qs A₁) ∧
    ∀ s : ℕ → Bool, (∀ a ∈ A₁, s a = false) →
      (if Quotient.run (passOps p qs A₁) s p then 1 else 0) +
        2 * hammingWeight A₁ (Quotient.run (passOps p qs A₁) s) = hammingWeight (p :: qs) s := by
  match qs, A₁ with
  | [], [] =>
    dsimp only [passOps]
    refine ⟨rfl, by simp [wiresOf], tofDistinct_nil, fun s _ => ?_⟩
    dsimp only [Quotient.run, List.foldl, hammingWeight, List.countP, List.countP.go]
    rcases Bool.dichotomy (s p) with h | h <;> simp [h]
  | [], _ :: _ =>
    simp at hlen
  | [u], [] =>
    simp at hlen
  | [u], a :: as =>
    have has_nil : as = [] := by
      simp only [List.length_cons, List.length_nil] at hlen
      cases as <;> simp at hlen ⊢
    subst has_nil
    have hpu : p ≠ u := by simpa using hpq
    have hpa' : p ≠ a := by simpa using hpa
    have hua : u ≠ a := by simpa using hqa u (List.mem_singleton_self u)
    dsimp only [passOps]
    refine ⟨rfl, ?_, ?_, fun s hs => ?_⟩
    · intro w hw
      simp only [haOps, wiresOf, QOp.wires, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    · intro x y z h
      simp only [haOps, List.mem_cons, List.not_mem_nil, or_false, QOp.tof.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact ⟨hpu, hpa', hua⟩
      · nomatch h
    · have ha0 : s a = false := hs a (List.mem_singleton_self a)
      simp only [hammingWeight, List.countP_cons, List.countP_nil]
      dsimp only [haOps, Quotient.run, List.foldl]
      simp only [QOp.apply, eval_update_at, or_self,
        hpu, hpu.symm, hpa', hpa'.symm, hua, hua.symm,
        ha0, ite_true, ite_false]
      cases s p <;> cases s u <;> rfl
  | u :: v :: rest, [] =>
    exfalso
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | u :: v :: rest, a :: as =>
    simp only [List.mem_cons, not_or] at hpq hpa
    rcases hpq with ⟨hpu, hpv, hprest⟩
    rcases hpa with ⟨hpa', hpas⟩
    rw [List.nodup_cons] at hq_nodup
    rcases hq_nodup with ⟨hu_mem, hq_nodup'⟩
    simp only [List.mem_cons, not_or] at hu_mem
    rcases hu_mem with ⟨huv, hurest⟩
    rw [List.nodup_cons] at hq_nodup'
    rcases hq_nodup' with ⟨hvrest, hrest_nodup⟩
    rw [List.nodup_cons] at ha_nodup
    rcases ha_nodup with ⟨ha_as, has_nodup⟩
    have hua : u ≠ a := fun h => hqa u (by simp) (by simp [h])
    have hva : v ≠ a := fun h => hqa v (by simp) (by simp [h])
    have hu_as : u ∉ as := fun h => hqa u (by simp) (by simp [h])
    have hv_as : v ∉ as := fun h => hqa v (by simp) (by simp [h])
    have ha_rest : a ∉ rest := fun h => hqa a (by simp [h]) (by simp)
    have hrest_as : ∀ q ∈ rest, q ∉ as := fun q hq h => hqa q (by simp [hq]) (by simp [h])
    have hlen' : as.length = (rest.length + 1) / 2 := by
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨hcnt, hwires, htof, hrun⟩ :=
      passOps_spec p rest as hprest hrest_nodup has_nodup hpas hrest_as hlen'
    have hfa_wires : wiresOf (faOps p u v a) = {p, u, v, a} := by
      ext w
      simp only [faOps, wiresOf, QOp.wires, List.flatMap_cons, List.flatMap_nil,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
    · simp only [passOps, List.countP_append, hcnt, List.length_cons]
      have hfa_cnt : (faOps p u v a).countP QOp.isTof = 1 := rfl
      omega
    · rw [passOps, wiresOf_append, hfa_wires]
      intro w hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl | rfl | rfl) | hw
      · simp
      · simp
      · simp
      · simp
      · have hw' := hwires hw
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hw' ⊢
        tauto
    · rw [passOps]
      refine tofDistinct_append ?_ htof
      intro x y z h
      simp only [faOps, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h
      · nomatch h
      · nomatch h
      · injection h with hx hy hz; subst hx; subst hy; subst hz; exact ⟨huv, hua, hva⟩
      · nomatch h
      · nomatch h
      · nomatch h
    · rw [passOps, qrun_append]
      set s₁ := Quotient.run (faOps p u v a) s
      have ha0 : s a = false := hs a List.mem_cons_self
      have hfa := faOps_spec hpu hpv hpa' huv hua hva s ha0
      change (if s₁ p then 1 else 0) + 2 * (if s₁ a then 1 else 0) =
        (if s p then 1 else 0) + (if s u then 1 else 0) + (if s v then 1 else 0) at hfa
      have hs₁_as : ∀ x ∈ as, s₁ x = false := by
        intro x hx
        have hnot : x ∉ wiresOf (faOps p u v a) := by
          rw [hfa_wires]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hpas (h ▸ hx), fun h => hu_as (h ▸ hx),
                 fun h => hv_as (h ▸ hx), fun h => ha_as (h.symm ▸ hx)⟩
        change Quotient.run (faOps p u v a) s x = false
        rw [run_eq_of_not_mem_wiresOf hnot, hs x (List.mem_cons_of_mem _ hx)]
      have hs₁_rest : hammingWeight rest s₁ = hammingWeight rest s := by
        apply hammingWeight_congr
        intro x hx
        have hnot : x ∉ wiresOf (faOps p u v a) := by
          rw [hfa_wires]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hprest (h ▸ hx), fun h => hurest (h ▸ hx),
                 fun h => hvrest (h ▸ hx), fun h => ha_rest (h.symm ▸ hx)⟩
        exact run_eq_of_not_mem_wiresOf hnot s
      have hih := hrun s₁ hs₁_as
      have hs'_a : Quotient.run (passOps p rest as) s₁ a = s₁ a := by
        apply run_eq_of_not_mem_wiresOf
        intro hmem
        have hmem' := hwires hmem
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hmem'
        rcases hmem' with (h | h) | h
        · exact hpa' h.symm
        · exact ha_rest h
        · exact ha_as h
      simp only [hammingWeight, List.countP_cons] at hs₁_rest hih ⊢
      rw [hs'_a]
      omega

theorem hwpTree_spec (Q A : List ℕ) (hQ : Q.Nodup) (hA : A.Nodup)
    (hdisj : ∀ q ∈ Q, q ∉ A) (hAlen : A.length = hwpChunkToffoli Q.length) :
    WeightTree (hwpTree Q A) Q A (hwpWout Q A) := by
  match Q with
  | [] =>
    have hA0 : A = [] := by
      simp [hwpChunkToffoli] at hAlen
      exact hAlen
    subst hA0
    have ht : hwpTree [] [] = [] := by unfold hwpTree; rfl
    have hw : hwpWout [] [] = [] := by unfold hwpWout; rfl
    rw [ht, hw]
    exact ⟨by simp [hwpChunkToffoli], rfl, List.nodup_nil, by simp, by simp [hwpChunkToffoli],
      by simp [wiresOf], tofDistinct_nil, fun _ _ => rfl⟩
  | [p] =>
    have h1 := hwpChunk_one
    have hA0 : A = [] := by
      rw [List.length_singleton, h1.1, List.length_eq_zero_iff] at hAlen
      exact hAlen
    subst hA0
    have ht : hwpTree [p] [] = [] := by unfold hwpTree; rfl
    have hw : hwpWout [p] [] = [p] := by unfold hwpWout; rfl
    rw [ht, hw]
    refine ⟨by simp [h1.1], by simp [h1.2.1], List.nodup_singleton p, by simp,
      by simp [h1.1], by simp [wiresOf], tofDistinct_nil, fun s _ => ?_⟩
    simp [Quotient.run, regValue, hammingWeight]
  | p :: u :: rest =>
    set m := (p :: u :: rest).length with hm_def
    set k := m / 2 with hk_def
    have hm_ge2 : 2 ≤ m := by simp [m]
    have hk_pos : 0 < k := by omega
    have hk_lt : k < m := Nat.div_lt_self (by omega) (by decide)
    have htof_rec : hwpChunkToffoli m = k + hwpChunkToffoli k := hwpChunkToffoli_rec m
    have hk_le_A : k ≤ A.length := by omega
    set A₁ := A.take k
    set A₂ := A.drop k
    have hA_split : A₁ ++ A₂ = A := List.take_append_drop k A
    have hA₁_len : A₁.length = k := List.length_take_of_le hk_le_A
    have hA₂_len : A₂.length = hwpChunkToffoli A₁.length := by
      rw [hA₁_len]
      have : A₂.length = A.length - k := List.length_drop
      omega
    have hA_nodup_split := List.nodup_append.mp (hA_split.symm ▸ hA)
    rcases hA_nodup_split with ⟨hA₁_nodup, hA₂_nodup, hA₁₂_disj⟩
    have hdec : A₁.length < (p :: u :: rest).length := by rw [hA₁_len]; exact hk_lt
    obtain ⟨_, hW_len, hW_nodup, hW_sub, hT_cnt, hT_wires, hT_tof, hT_run⟩ :=
      hwpTree_spec A₁ A₂ hA₁_nodup hA₂_nodup (fun q hq hq2 => hA₁₂_disj q hq q hq2 rfl) hA₂_len
    rw [List.nodup_cons] at hQ
    rcases hQ with ⟨hp_qs, hqs_nodup⟩
    have hp_A₁ : p ∉ A₁ := fun h => hdisj p List.mem_cons_self (List.mem_of_mem_take h)
    have hqs_A₁ : ∀ q ∈ u :: rest, q ∉ A₁ :=
      fun q hq h => hdisj q (List.mem_cons_of_mem _ hq) (List.mem_of_mem_take h)
    have hA₁_len' : A₁.length = ((u :: rest).length + 1) / 2 := by
      rw [hA₁_len]; rfl
    obtain ⟨hP_cnt, hP_wires, hP_tof, hP_run⟩ :=
      passOps_spec p (u :: rest) A₁ hp_qs hqs_nodup hA₁_nodup hp_A₁ hqs_A₁ hA₁_len'
    have htree_eq : hwpTree (p :: u :: rest) A = passOps p (u :: rest) A₁ ++ hwpTree A₁ A₂ := by
      rw [hwpTree]
    have hwout_eq : hwpWout (p :: u :: rest) A = p :: hwpWout A₁ A₂ := by
      rw [hwpWout]
    rw [htree_eq, hwout_eq]
    refine ⟨hAlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, hW_len, hA₁_len, ← hm_def]
      have hrot_m := hwpChunkRot_pos_rec (m := m) (by omega)
      change hwpChunkRot m = 1 + hwpChunkRot k at hrot_m
      omega
    · rw [List.nodup_cons]
      refine ⟨fun hp_mem => ?_, hW_nodup⟩
      have hp_in_A : p ∈ A := by
        have := hW_sub p hp_mem
        rwa [hA_split] at this
      exact hdisj p List.mem_cons_self hp_in_A
    · intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact List.mem_append_left _ List.mem_cons_self
      · have hwA := hW_sub w hw
        rw [hA_split] at hwA
        exact List.mem_append_right _ hwA
    · rw [List.countP_append, hP_cnt, hT_cnt, hA₁_len, htof_rec]
    · rw [wiresOf_append, Finset.union_subset_iff]
      refine ⟨hP_wires.trans ?_, hT_wires.trans ?_⟩
      · intro x hx
        simp only [List.mem_toFinset, List.mem_append] at hx ⊢
        rcases hx with hx | hx
        · left; exact hx
        · right; exact List.mem_of_mem_take hx
      · rw [hA_split]
        intro x hx
        simp only [List.mem_toFinset, List.mem_append] at hx ⊢
        right; exact hx
    · exact tofDistinct_append hP_tof hT_tof
    · intro s hs
      rw [qrun_append, regValue_cons]
      set s₁ := Quotient.run (passOps p (u :: rest) A₁) s
      have hs_A₁ : ∀ a ∈ A₁, s a = false := fun a ha => hs a (List.mem_of_mem_take ha)
      have hpass := hP_run s hs_A₁
      have hs₁_A₂ : ∀ a ∈ A₂, s₁ a = false := by
        intro a ha
        have hnot : a ∉ wiresOf (passOps p (u :: rest) A₁) := by
          intro hmem
          have hmem' := hP_wires hmem
          simp only [List.mem_toFinset, List.mem_append] at hmem'
          rcases hmem' with hQ_mem | hA₁_mem
          · exact hdisj a hQ_mem (List.mem_of_mem_drop ha)
          · exact hA₁₂_disj a hA₁_mem a ha rfl
        change Quotient.run (passOps p (u :: rest) A₁) s a = false
        rw [run_eq_of_not_mem_wiresOf hnot, hs a (List.mem_of_mem_drop ha)]
      have hrec := hT_run s₁ hs₁_A₂
      have hp_unchanged : Quotient.run (hwpTree A₁ A₂) s₁ p = s₁ p := by
        apply run_eq_of_not_mem_wiresOf
        intro hmem
        have hmem' := hT_wires hmem
        rw [hA_split, List.mem_toFinset] at hmem'
        exact hdisj p List.mem_cons_self hmem'
      rw [hp_unchanged, hrec]
      exact hpass
termination_by Q.length

theorem hwp_weight_tree : HwpWeightTreeStmt := by
  refine ⟨hwpTree, hwpWout, fun Q A hQ hA hdisj hAlen => ⟨hwpTree_spec Q A hQ hA hdisj hAlen, ?_⟩⟩
  intro hpos
  have hnodup : (Q ++ A).Nodup := List.nodup_append.mpr ⟨hQ, hA, fun q hq a ha hqa => hdisj q hq (hqa ▸ ha)⟩
  rw [List.toFinset_card_of_nodup hnodup, List.length_append, hAlen]
  unfold hwpChunkScratch
  by_cases h1 : Q.length ≤ 1
  · have heq1 : Q.length = 1 := by omega
    rw [ite_eq_left h1, heq1, hwpChunk_one.1]
  · rw [ite_eq_right h1]

-- ============================================================================
-- Node 2: `hwp_restoring_price` (`HwpRestoringPriceStmt`)
-- ============================================================================

theorem measCount_uncomputeStep (o : QOp) :
    measCount (uncomputeStep o) = if o.isTof then 1 else 0 := by
  cases o <;> rfl

theorem measCount_measuredUncompute (ops : List QOp) :
    measCount (measuredUncompute ops) = ops.countP QOp.isTof := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    simp only [measuredUncompute, measCount, ih, measCount_uncomputeStep, List.countP_cons]

theorem toffoliCountX_uncomputeStep (nm : NegationMethod) (o : QOp) :
    toffoliCountX nm (uncomputeStep o) = 0 := by
  cases o with
  | x q => rfl
  | cnot c t => rfl
  | tof a b t =>
    unfold uncomputeStep andUncompute
    simp only [toffoliCountX, resourcesX, GateResources.seq, condOnLast, List.getLastD_cons,
      List.getLastD_nil, ite_true]
    unfold LowGate.CPhase
    split_ifs <;> rfl

theorem toffoliCountX_measuredUncompute (nm : NegationMethod) (ops : List QOp) :
    toffoliCountX nm (measuredUncompute ops) = 0 := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    have hstep := toffoliCountX_uncomputeStep nm o
    simp only [measuredUncompute, toffoliCountX, resourcesX, GateResources.seq] at ih hstep ⊢
    omega

theorem hwp_restoring_price : HwpRestoringPriceStmt := by
  intro nm ops Q A Wout hwt
  refine ⟨?_, ?_, toffoliCountX_measuredUncompute nm ops⟩
  · rw [List.countP_append, Shor.AF.Quotient.inv, List.countP_reverse, hwt.2.2.2.2.1]
    omega
  · rw [measCount_measuredUncompute, hwt.2.2.2.2.1]

-- ============================================================================
-- Node 3: `node_sound_hwp_chunk_coherent` (`NodeSoundHwpChunkCoherentStmt`)
-- ============================================================================

theorem wiresOf_inv (ops : List QOp) : wiresOf (inv ops) = wiresOf ops := by
  ext q
  simp [wiresOf, inv]

theorem rowWires_hwpWeightRow_subset {Wout : List ℕ} {L : Finset ℕ}
    (h : ∀ w ∈ Wout, w ∈ L) (θ : ℚ) :
    rowWires (hwpWeightRow Wout θ) ⊆ L := by
  intro q hq
  simp only [rowWires, hwpWeightRow, List.map_map, List.mem_toFinset, List.mem_map,
    List.mem_range, Function.comp_apply] at hq
  rcases hq with ⟨j, hj, rfl⟩
  apply h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem toffoliCount_seq_unitary (m : NegationMethod) (a b : LowGate) :
    toffoliCount m (.unitary (a ;; b)) = toffoliCount m (.unitary a) + toffoliCount m (.unitary b) := rfl

theorem node_sound_hwp_chunk_coherent : NodeSoundHwpChunkCoherentStmt := by
  intro E ops Q A Wout θ L hwt hL herr
  have hw_ops : wiresOf ops ⊆ L := hwt.2.2.2.2.2.1.trans hL
  have hw_inv : wiresOf (inv ops) ⊆ L := by rw [wiresOf_inv]; exact hw_ops
  have hw_row : rowWires (hwpWeightRow Wout θ) ⊆ L := by
    apply rowWires_hwpWeightRow_subset _ θ
    intro w hw
    exact hL (List.mem_toFinset.mpr (hwt.2.2.2.1 w hw))
  have htof_eq : toffoliCount E.negation (hwpChunkDen ops Wout θ) =
      2 * ops.countP QOp.isTof := by
    unfold hwpChunkDen hwpChunkLow
    rw [toffoliCount_seq_unitary, toffoliCount_seq_unitary,
        toffoliCount_toLow, toffoliCount_phaseRow, toffoliCount_toLow,
        inv, List.countP_reverse]
    omega
  have hrot_eq : rotationAnglesM (hwpChunkDen ops Wout θ) = hwpRowAngles Wout θ := by
    unfold hwpChunkDen hwpChunkLow hwpRowAngles
    show rotationAngles (toLow ops) + (rotationAngles (phaseRow (hwpWeightRow Wout θ)) +
      rotationAngles (toLow (inv ops))) = _
    rw [rotationAngles_toLow, rotationAngles_toLow, rotationAngles_phaseRow, zero_add, add_zero]
  have hafter_eq : MLowGate.after (hwpChunkDen ops Wout θ) L = L := by
    show QubitCount.after (toLow (inv ops)) true
      (QubitCount.after (phaseRow (hwpWeightRow Wout θ)) true
        (QubitCount.after (toLow ops) true L)) = L
    rw [after_toLow_of_subset _ L hw_ops,
        after_phaseRow_of_subset _ L hw_row,
        after_toLow_of_subset _ L hw_inv]
  have hpeak_eq : MLowGate.peakQubitsFor E.negation (hwpChunkDen ops Wout θ) L = L.card := by
    show max (LowGate.peakQubitsFor E.negation (toLow ops) L)
      (max (LowGate.peakQubitsFor E.negation (phaseRow (hwpWeightRow Wout θ))
          (QubitCount.after (toLow ops) true L))
        (LowGate.peakQubitsFor E.negation (toLow (inv ops))
          (QubitCount.after (phaseRow (hwpWeightRow Wout θ)) true
            (QubitCount.after (toLow ops) true L)))) = L.card
    rw [after_toLow_of_subset _ L hw_ops,
        after_phaseRow_of_subset _ L hw_row,
        peakQubitsFor_toLow_of_subset _ _ L hw_ops,
        peakQubitsFor_phaseRow_of_subset _ _ L hw_row,
        peakQubitsFor_toLow_of_subset _ _ L hw_inv,
        max_self, max_self]
  have hwf : wfM (hwpChunkDen ops Wout θ) L := by
    show QubitCount.WellFormed (toLow ops) true L ∧
      QubitCount.WellFormed (phaseRow (hwpWeightRow Wout θ)) true (QubitCount.after (toLow ops) true L) ∧
      QubitCount.WellFormed (toLow (inv ops)) true
        (QubitCount.after (phaseRow (hwpWeightRow Wout θ)) true (QubitCount.after (toLow ops) true L))
    rw [after_toLow_of_subset _ L hw_ops, after_phaseRow_of_subset _ L hw_row]
    exact ⟨wellFormed_toLow _ L hw_ops, wellFormed_phaseRow _ L hw_row, wellFormed_toLow _ L hw_inv⟩
  have hhon : Honours E (hwpChunkContract E ops A Wout θ L) :=
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := htof_eq.symm
          texact_eq := by simp [hwpChunkContract, CoreContract.cost, hrot_eq]
          err_sound := herr }
      peak_def := fun _ => rfl
      live_out := hafter_eq
      coherent_spec := fun _ => rfl
      adjointable_spec := fun _ => ⟨rfl, rfl⟩
      clean_spec := fun _ => rfl
      wf_den := hwf }
  refine ⟨hhon, ?_, hrot_eq.symm, ?_, hpeak_eq, rfl, rfl⟩
  · simp [hwpChunkContract, hwt.2.2.2.2.1]
  · simp [hwpChunkContract, hwpRowAngles, hwpWeightRow, hwt.2.1]

-- ============================================================================
-- Node 4: `node_sound_hwp_chunk_measured` (`NodeSoundHwpChunkMeasuredStmt`)
-- ============================================================================

private theorem usedQubits_CPhase_sub (a b : ℕ) (θ : Angle) :
    LowGate.usedQubits (LowGate.CPhase a b θ) ⊆ {a, b} := by
  intro q hq
  unfold LowGate.CPhase at hq
  split_ifs at hq <;> simp [LowGate.usedQubits] at hq ⊢ <;> tauto

private theorem cliffordLow_CPhase_one (a b : ℕ) :
    CliffordLow (LowGate.CPhase a b 1) := by
  unfold LowGate.CPhase
  split_ifs
  · exact ⟨2, by norm_num⟩
  · refine ⟨⟨1, by ring⟩, ⟨1, by ring⟩, trivial, ⟨-1, by ring⟩, trivial⟩

private theorem tOfAngle_uncomputeStep (E : CostEnv) {o : QOp}
    (htof : ∀ a b t, o = .tof a b t → a ≠ b) :
    ((rotationAnglesX (uncomputeStep o)).map E.tOfAngle).sum =
      (if o.isTof then 1 else 0 : ℚ) * (3 * E.tOfAngle (1 / 2)) := by
  cases o with
  | x q => simp [uncomputeStep, rotationAnglesX, QOp.low, rotationAngles, QOp.isTof]
  | cnot c t => simp [uncomputeStep, rotationAnglesX, QOp.low, rotationAngles, QOp.isTof]
  | tof a b t =>
    have hab : a ≠ b := htof a b t rfl
    simp only [uncomputeStep, andUncompute, rotationAnglesX, rotationAnglesX_condOnLast,
      rotationAngles, zero_add, QOp.isTof, ite_true, one_mul]
    unfold LowGate.CPhase
    rw [ite_eq_right hab]
    simp only [rotationAngles, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, add_zero, neg_div, E.tOfAngle_neg]
    ring

private theorem tOfAngle_measuredUncompute (E : CostEnv) (ops : List QOp) (hd : TofDistinct ops) :
    ((rotationAnglesX (measuredUncompute ops)).map E.tOfAngle).sum =
      ((ops.countP QOp.isTof : ℕ) : ℚ) * (3 * E.tOfAngle (1 / 2)) := by
  induction ops with
  | nil => simp [measuredUncompute, rotationAnglesX, rotationAngles]
  | cons o os ih =>
    have hd_os : TofDistinct os := fun a b t h => hd a b t (List.mem_cons_of_mem _ h)
    have htofo : ∀ a b t, o = .tof a b t → a ≠ b :=
      fun a b t h => (hd a b t (h ▸ List.mem_cons_self)).1
    simp only [measuredUncompute, rotationAnglesX, Multiset.map_add, Multiset.sum_add,
      ih hd_os, tOfAngle_uncomputeStep E htofo, List.countP_cons]
    cases o.isTof <;> simp <;> ring

private theorem after_peak_wf_shaped_uncomputeStep (nm : NegationMethod) (o : QOp) (L : Finset ℕ)
    (hw : o.wires.toFinset ⊆ L) :
    afterX (uncomputeStep o) L = L ∧
    peakX nm (uncomputeStep o) L = L.card ∧
    wfX (uncomputeStep o) L ∧
    ShapedX (uncomputeStep o) := by
  cases o with
  | x q =>
    have h1 := after_low (QOp.x q) true L
    have h2 := peak_low nm (QOp.x q) true L
    have h3 := wellFormed_toLow [QOp.x q] L (by simpa [wiresOf] using hw)
    refine ⟨?_, ?_, h3.1, trivial⟩
    · show QubitCount.after (QOp.x q).low true L = L
      rw [h1, Finset.union_eq_left.mpr hw]
    · show QubitCount.peak (QubitCount.scratchFor nm) (QOp.x q).low true L = L.card
      rw [h2, Finset.union_eq_left.mpr hw]
  | cnot c t =>
    have h1 := after_low (QOp.cnot c t) true L
    have h2 := peak_low nm (QOp.cnot c t) true L
    have h3 := wellFormed_toLow [QOp.cnot c t] L (by simpa [wiresOf] using hw)
    refine ⟨?_, ?_, h3.1, trivial⟩
    · show QubitCount.after (QOp.cnot c t).low true L = L
      rw [h1, Finset.union_eq_left.mpr hw]
    · show QubitCount.peak (QubitCount.scratchFor nm) (QOp.cnot c t).low true L = L.card
      rw [h2, Finset.union_eq_left.mpr hw]
  | tof a b t =>
    have ht : t ∈ L := hw (by simp [QOp.wires])
    have htsub : ({t} : Finset ℕ) ⊆ L := Finset.singleton_subset_iff.mpr ht
    have hab : ({a, b} : Finset ℕ) ⊆ L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hw (by simp [QOp.wires])
    have hcp_sub : LowGate.usedQubits (LowGate.CPhase a b 1) ⊆ L :=
      (usedQubits_CPhase_sub a b 1).trans hab
    have hcl := cliffordLow_CPhase_one a b
    have hafter_H : (MLowGate.unitary (.H t)).after L = L := by
      show L ∪ {t} = L; exact Finset.union_eq_left.mpr htsub
    have hafter_M : (MLowGate.measureReset t).after L = L := by
      show insert t L = L; exact Finset.insert_eq_of_mem ht
    have hafter_C : afterX (condOnLast (LowGate.CPhase a b 1)) L = L := by
      rw [afterX_condOnLast, after_of_cliffordLow hcl, Finset.union_eq_left.mpr hcp_sub]
    have hpeak_H : MLowGate.peakQubitsFor nm (.unitary (.H t)) L = L.card := by
      show (L ∪ {t}).card = L.card; rw [Finset.union_eq_left.mpr htsub]
    have hpeak_M : MLowGate.peakQubitsFor nm (.measureReset t) L = L.card := by
      show (insert t L).card = L.card; rw [Finset.insert_eq_of_mem ht]
    have hpeak_C : peakX nm (condOnLast (LowGate.CPhase a b 1)) L = L.card := by
      rw [peakX_condOnLast]
      unfold LowGate.peakQubitsFor
      rw [peak_of_cliffordLow nm hcl, Finset.union_eq_left.mpr hcp_sub]
    have hwf_C : QubitCount.WellFormed (LowGate.CPhase a b 1) true L := by
      unfold LowGate.CPhase
      have haL : ({a} : Finset ℕ) ⊆ L := Finset.singleton_subset_iff.mpr (hab (by simp))
      have hbL : ({b} : Finset ℕ) ⊆ L := Finset.singleton_subset_iff.mpr (hab (by simp))
      split_ifs
      · exact haL
      · simp only [QubitCount.WellFormed, QubitCount.after, LowGate.usedQubits,
          Finset.union_eq_left.mpr haL, Finset.union_eq_left.mpr hbL,
          Finset.union_eq_left.mpr hab]
        exact ⟨haL, hbL, hab, hbL, hab⟩
    unfold uncomputeStep andUncompute
    refine ⟨?_, ?_, ?_, ⟨trivial, trivial, shapedX_condOnLast _⟩⟩
    · show afterX (condOnLast (LowGate.CPhase a b 1))
        ((MLowGate.measureReset t).after ((MLowGate.unitary (.H t)).after L)) = L
      rw [hafter_H, hafter_M, hafter_C]
    · show max (MLowGate.peakQubitsFor nm (.unitary (.H t)) L)
        (max (MLowGate.peakQubitsFor nm (.measureReset t) ((MLowGate.unitary (.H t)).after L))
          (peakX nm (condOnLast (LowGate.CPhase a b 1))
            ((MLowGate.measureReset t).after ((MLowGate.unitary (.H t)).after L)))) = L.card
      rw [hafter_H, hafter_M, hpeak_H, hpeak_M, hpeak_C, max_self, max_self]
    · simp only [wfX, afterX, hafter_H, hafter_M, condOnLast, List.getLastD_cons,
        List.getLastD_nil, ite_true]
      exact ⟨htsub, trivial, hwf_C⟩

private theorem after_peak_wf_shaped_measuredUncompute (nm : NegationMethod) (ops : List QOp)
    (L : Finset ℕ) (hw : wiresOf ops ⊆ L) :
    afterX (measuredUncompute ops) L = L ∧
    peakX nm (measuredUncompute ops) L = L.card ∧
    wfX (measuredUncompute ops) L ∧
    ShapedX (measuredUncompute ops) := by
  induction ops with
  | nil =>
    exact ⟨rfl, rfl, trivial, trivial⟩
  | cons o os ih =>
    rw [wiresOf_cons, Finset.union_subset_iff] at hw
    obtain ⟨ha1, hp1, hwf1, hs1⟩ := ih hw.2
    obtain ⟨ha2, hp2, hwf2, hs2⟩ := after_peak_wf_shaped_uncomputeStep nm o L hw.1
    refine ⟨?_, ?_, ?_, ⟨hs1, hs2⟩⟩
    · show afterX (uncomputeStep o) (afterX (measuredUncompute os) L) = L
      rw [ha1, ha2]
    · show max (peakX nm (measuredUncompute os) L)
        (peakX nm (uncomputeStep o) (afterX (measuredUncompute os) L)) = L.card
      rw [ha1, hp1, hp2, max_self]
    · show wfX (measuredUncompute os) L ∧ wfX (uncomputeStep o) (afterX (measuredUncompute os) L)
      rw [ha1]
      exact ⟨hwf1, hwf2⟩

theorem node_sound_hwp_chunk_measured : NodeSoundHwpChunkMeasuredStmt := by
  intro E ops Q A Wout θ L hwt hL herr
  have hw_ops : wiresOf ops ⊆ L := hwt.2.2.2.2.2.1.trans hL
  have hw_row : rowWires (hwpWeightRow Wout θ) ⊆ L := by
    apply rowWires_hwpWeightRow_subset _ θ
    intro w hw
    exact hL (List.mem_toFinset.mpr (hwt.2.2.2.1 w hw))
  obtain ⟨ha_u, hp_u, hwf_u, hs_u⟩ :=
    after_peak_wf_shaped_measuredUncompute E.negation ops L hw_ops
  have ha_fst : (MLowGate.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))).after L = L := by
    show QubitCount.after (phaseRow (hwpWeightRow Wout θ)) true
      (QubitCount.after (toLow ops) true L) = L
    rw [after_toLow_of_subset _ L hw_ops, after_phaseRow_of_subset _ L hw_row]
  have hp_fst : MLowGate.peakQubitsFor E.negation (.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))) L = L.card := by
    show max (LowGate.peakQubitsFor E.negation (toLow ops) L)
      (LowGate.peakQubitsFor E.negation (phaseRow (hwpWeightRow Wout θ))
        (QubitCount.after (toLow ops) true L)) = L.card
    rw [after_toLow_of_subset _ L hw_ops,
        peakQubitsFor_toLow_of_subset _ _ L hw_ops,
        peakQubitsFor_phaseRow_of_subset _ _ L hw_row, max_self]
  have hwf_fst : wfX (.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))) L := by
    show QubitCount.WellFormed (toLow ops) true L ∧
      QubitCount.WellFormed (phaseRow (hwpWeightRow Wout θ)) true (QubitCount.after (toLow ops) true L)
    rw [after_toLow_of_subset _ L hw_ops]
    exact ⟨wellFormed_toLow _ L hw_ops, wellFormed_phaseRow _ L hw_row⟩
  have hpeak_all : peakX E.negation (hwpChunkDenX ops Wout θ) L = L.card := by
    show max (MLowGate.peakQubitsFor E.negation (.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))) L)
      (peakX E.negation (measuredUncompute ops)
        ((MLowGate.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))).after L)) = L.card
    rw [ha_fst, hp_fst, hp_u, max_self]
  have htof_all : toffoliCountX E.negation (hwpChunkDenX ops Wout θ) = ops.countP QOp.isTof := by
    have h1 : toffoliCountX E.negation (.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))) =
        ops.countP QOp.isTof := by
      show toffoliCount E.negation (.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))) = _
      rw [toffoliCount_seq_unitary, toffoliCount_toLow, toffoliCount_phaseRow, add_zero]
    have h2 := toffoliCountX_measuredUncompute E.negation ops
    simp only [hwpChunkDenX, toffoliCountX, resourcesX, GateResources.seq] at h1 h2 ⊢
    omega
  have htexact_all :
      (hwpChunkContractX E ops Wout θ L).tExact =
        E.tOfToffoli * ((ops.countP QOp.isTof : ℕ) : ℚ) +
          ((rotationAnglesX (hwpChunkDenX ops Wout θ)).map E.tOfAngle).sum := by
    have hrot_fst : rotationAngles (toLow ops ;; phaseRow (hwpWeightRow Wout θ)) =
        hwpRowAngles Wout θ := by
      show rotationAngles (toLow ops) + rotationAngles (phaseRow (hwpWeightRow Wout θ)) = _
      rw [rotationAngles_toLow, rotationAngles_phaseRow, zero_add]
      rfl
    simp only [hwpChunkContractX, hwpChunkDenX, rotationAnglesX, hrot_fst,
      Multiset.map_add, Multiset.sum_add, tOfAngle_measuredUncompute E.toCostEnv ops hwt.2.2.2.2.2.2.1]
    ring
  have hhon : HonoursX E (hwpChunkContractX E ops Wout θ L) :=
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := htof_all.symm
          texact_eq := htexact_all
          err_sound := herr }
      peak_def := fun _ => rfl
      meas_eq := by
        show ops.countP QOp.isTof = 0 + measCount (measuredUncompute ops)
        rw [zero_add, measCount_measuredUncompute]
      live_out := by
        show afterX (measuredUncompute ops)
          ((MLowGate.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))).after L) = L
        rw [ha_fst, ha_u]
      coherent_spec := fun hc => nomatch hc
      clean_spec := fun _ => rfl
      wf_den := ⟨hwf_fst, by
        show wfX (measuredUncompute ops)
          ((MLowGate.unitary (toLow ops ;; phaseRow (hwpWeightRow Wout θ))).after L)
        rw [ha_fst]; exact hwf_u⟩
      shaped := ⟨trivial, hs_u⟩ }
  exact ⟨hhon, hwt.2.2.2.2.1, hwt.2.2.2.2.1, rfl, hpeak_all⟩

-- ============================================================================
-- Node 5: `hwp_chunk_phase` and `hwp_measured_not_coherent`
-- ============================================================================

theorem hwp_chunk_phase (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    HwpChunkPhaseStmt qs := by
  intro ops Q A Wout θ b hwt hbA
  unfold hwpChunkLow
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      evalL_toLow_ket, evalL_phaseRow_ket, LowerGateClass.evalL_smul,
      evalL_toLow_ket, evalL_phaseRow_ket]
  have hbits_run : bits (runQ ops b) = Quotient.run ops (bits b) := bits_runQ ops b
  have hreg : regValue Wout (fun q => RegEncoding.bit q (runQ ops b)) =
      hammingWeight Q (fun q => RegEncoding.bit q b) := by
    change regValue Wout (bits (runQ ops b)) = hammingWeight Q (bits b)
    rw [hbits_run]
    exact hwt.2.2.2.2.2.2.2 (bits b) hbA
  have hphase : rowPhase (hwpWeightRow Wout θ) (fun q => RegEncoding.bit q (runQ ops b)) =
      rowPhase (hwpRow Q θ) (fun q => RegEncoding.bit q b) := by
    rw [hwp_graded_sum, hwp_measured_sum, hreg]
  have hinv_b : runQ (inv ops) (runQ ops b) = b := by
    apply eq_of_bits_eq
    rw [bits_runQ, bits_runQ, qrun_inv_run]
  rw [hphase, hinv_b]

private theorem coherentX_measuredUncompute_of_pos {ops : List QOp}
    (hpos : 0 < ops.countP QOp.isTof) :
    coherentX (measuredUncompute ops) = false := by
  induction ops with
  | nil => simp at hpos
  | cons o os ih =>
    simp only [measuredUncompute, coherentX]
    cases ho : o with
    | tof a b t =>
      simp [uncomputeStep, andUncompute, coherentX]
    | x q =>
      simp only [ho, QOp.isTof, List.countP_cons, Bool.false_eq_true, ite_false, add_zero] at hpos
      rw [ih hpos, Bool.false_and]
    | cnot c t =>
      simp only [ho, QOp.isTof, List.countP_cons, Bool.false_eq_true, ite_false, add_zero] at hpos
      rw [ih hpos, Bool.false_and]

theorem hwp_measured_not_coherent : HwpMeasuredNotCoherentStmt := by
  intro ops Q A Wout θ hwt hpos
  have hcnt : 0 < ops.countP QOp.isTof := by rwa [hwt.2.2.2.2.1]
  have hcoh : coherentX (hwpChunkDenX ops Wout θ) = false := by
    simp only [hwpChunkDenX, coherentX, coherentX_measuredUncompute_of_pos hcnt, Bool.and_false]
  have hmeas : measCount (hwpChunkDenX ops Wout θ) = hwpChunkToffoli Q.length := by
    show 0 + measCount (measuredUncompute ops) = _
    rw [zero_add, measCount_measuredUncompute, hwt.2.2.2.2.1]
  refine ⟨hcoh, hmeas, fun E c hden hhon => ?_⟩
  cases hc : c.coherent with
  | false => rfl
  | true =>
    have := hhon.coherent_spec hc
    rw [hden, hcoh] at this
    cases this


end ForShor.Lowering.Construct.LeafForm
