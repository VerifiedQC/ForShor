import ForShor.ShorVerification.Implementation.AF.Proofs.Kick
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport

/-!
# P-AF11b proof: the register kick (`thm:reg`, corrected statement)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF11b/run1` (`lean/Final.lean`; kernel-checked,
sf-judge and reference judges faithful, $5.12). Beside `AF/Proofs/Kick.lean` (P-AF11), which it imports; run declarations
verbatim (`sfr_*` in `Shor.AF11.SFS`, none colliding). Proves `Kick.RegKickStmt` as corrected after
`build_scope/packages/P-AF11/REFUTE_reg.md` (`signed = true → 0 < V.width`). The last section gives the reference name of
`build_scope/packages/P-AF11b/_judge/Reference.lean` in `Shor.AF`.
-/

open Shor Shor.AF Shor.AF.Kick

namespace Shor.AF11.SFS

theorem sfr_val_split (a b : ℕ) (f : ℕ → Bool) :
    sf_val (a + b) f = sf_val a f + 2 ^ a * sf_val b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sf_val]
  | succ b ih =>
    rw [← add_assoc, sf_val_succ, ih, sf_val_succ, pow_add]
    ring

theorem sfr_flip_sim (W n : ℕ) (x : ℕ → ℕ) (hx : ∀ i < n, ∀ j < n, x i = x j → i = j)
    (s : ℕ → Bool) :
    sf_simK W ((List.range n).map fun i => KG.x (x i)) s =
      (fun w => if ∃ i, i < n ∧ x i = w then !s w else s w, 0) := by
  induction n with
  | zero => simp [sf_simK_nil]
  | succ n ih =>
    have ih' := ih (fun i hi j hj h => hx i (by omega) j (by omega) h)
    rw [List.range_succ, List.map_append, sf_simK_append, ih']
    have hn : ¬ ∃ i, i < n ∧ x i = x n := by
      rintro ⟨i, hi, h⟩
      have := hx i (by omega) n (by omega) h
      omega
    simp only [List.map_cons, List.map_nil]
    have e : sf_simK W [KG.x (x n)] (fun w => if ∃ i, i < n ∧ x i = w then !s w else s w) =
        (Function.update (fun w => if ∃ i, i < n ∧ x i = w then !s w else s w) (x n)
          (!(if ∃ i, i < n ∧ x i = x n then !s (x n) else s (x n))), 0) := by
      simp [sf_simK, sf_step]
    rw [e]
    refine Prod.ext ?_ (by simp)
    funext w
    simp only [Function.update_apply]
    by_cases hw : w = x n
    · subst hw
      simp only [hn, ite_false, ite_true]
      rw [ite_eq_left ⟨n, by omega, rfl⟩]
    · simp only [hw, ite_false]
      have : (∃ i, i < n + 1 ∧ x i = w) ↔ ∃ i, i < n ∧ x i = w := by
        constructor
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact h1
          · subst h1; exact absurd h.symm hw
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
      simp only [this]

theorem sfr_val_compl (n : ℕ) (f : ℕ → Bool) :
    sf_val n (fun i => !f i) = 2 ^ n - 1 - sf_val n f := by
  induction n with
  | zero => simp [sf_val]
  | succ n ih =>
    rw [sf_val_succ, sf_val_succ, ih]
    have h1 := sf_val_lt n f
    have h2 : 0 < 2 ^ n := by positivity
    cases hf : f n <;> simp [pow_succ] <;> omega

theorem sfr_rowOps_unfold (a : ℕ → Option ℕ) (L : ℕ) (hL : L ≠ 1) (d : ℤ) (x c : ℕ → ℕ) :
    rowOps a L d x c =
      (if d < 0 then (List.range (L - 1)).map fun i => KG.x (x i) else []) ++
      (sf_chainF a x c (L - 2) ++ sf_rowMid a L x c ++ sf_chainB a x c (L - 2)) ++
      (if d < 0 then (List.range (L - 1)).map fun i => KG.x (x i) else []) := by
  unfold rowOps sf_chainF sf_chainB sf_rowMid
  simp only [hL, ite_false]
  have hs : ∀ i, (match a i with
      | some ai =>
          if i = 0 then ([KG.tof ai (x 0) (c 1)], [KG.tof ai (x 0) (c 1), KG.cnot ai (x 0)])
          else
            ([KG.cnot (c i) ai, KG.cnot (c i) (x i), KG.tof ai (x i) (c (i + 1)), KG.cnot (c i) (c (i + 1)),
                KG.cnot (c i) ai],
              [KG.cnot (c i) ai, KG.cnot (c i) (c (i + 1)), KG.tof ai (x i) (c (i + 1)), KG.cnot (c i) ai,
                KG.cnot ai (x i)])
      | none =>
          if i = 0 then ([], [])
          else ([KG.tof (x i) (c i) (c (i + 1))], [KG.tof (x i) (c i) (c (i + 1)), KG.cnot (c i) (x i)])) =
      sf_rstep (a i) i (x i) (c i) (c (i + 1)) := by
    intro i
    rcases h : a i with _ | q <;> by_cases hi : i = 0 <;> simp [sf_rstep, hi]
  have hm : (List.range (L - 2)).map (fun i => sf_rstep (a i) i (x i) (c i) (c (i + 1))) =
      (List.range (L - 2)).map (fun i => (match a i with
      | some ai =>
          if i = 0 then ([KG.tof ai (x 0) (c 1)], [KG.tof ai (x 0) (c 1), KG.cnot ai (x 0)])
          else
            ([KG.cnot (c i) ai, KG.cnot (c i) (x i), KG.tof ai (x i) (c (i + 1)), KG.cnot (c i) (c (i + 1)),
                KG.cnot (c i) ai],
              [KG.cnot (c i) ai, KG.cnot (c i) (c (i + 1)), KG.tof ai (x i) (c (i + 1)), KG.cnot (c i) ai,
                KG.cnot ai (x i)])
      | none =>
          if i = 0 then ([], [])
          else ([KG.tof (x i) (c i) (c (i + 1))], [KG.tof (x i) (c i) (c (i + 1)), KG.cnot (c i) (x i)]))) :=
    List.map_congr_left (fun i _ => (hs i).symm)
  rw [hm]
  rfl

theorem sfr_rowMid_aux (W q : ℕ) (a : ℕ → Option ℕ) (x c : ℕ → ℕ)
    (t : ℕ → Bool) (γ : Bool)
    (hγ0 : q = 0 → γ = false) (hγc : q ≠ 0 → t (c q) = γ)
    (hxc : q ≠ 0 → x q ≠ c q)
    (hw : ∀ w, a q = some w → w ≠ x q ∧ (q ≠ 0 → w ≠ c q))
    (hwt : ∀ w, a (q + 1) = some w → w ≠ x q) :
    ∃ n : ℕ, sf_simK W (sf_rowMid a (q + 2) x c) t =
        (Function.update t (x q)
          (xor (xor (t (x q)) γ) (sf_alpha t (a q))), (n : ℚ)) ∧
      n % 2 = ((sf_maj (sf_alpha t (a q)) (t (x q)) γ).toNat +
        (sf_alpha t (a (q + 1))).toNat) % 2 := by
  have e1 : q + 2 - 2 = q := rfl
  have e2 : q + 2 - 1 = q + 1 := rfl
  by_cases hq : q = 0
  · subst hq
    have hγ : γ = false := hγ0 rfl
    subst hγ
    cases ha : a 0 with
    | none =>
      cases hb : a 1 with
      | none =>
        refine ⟨0, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_alpha]
        · simp [sf_alpha, sf_maj]
      | some u =>
        have hu := hwt u hb
        refine ⟨(t u).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha]
          cases t u <;> simp
        · simp [sf_alpha, sf_maj]
    | some w =>
      have hw1 := (hw w ha).1
      cases hb : a 1 with
      | none =>
        refine ⟨(t w && t (x 0)).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hw1]
          cases t w <;> cases t (x 0) <;> simp
        · simp [sf_alpha, sf_maj]
      | some u =>
        have hu := hwt u hb
        refine ⟨(t w && t (x 0)).toNat + (t u).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hw1, hu]
          cases t w <;> cases t (x 0) <;> cases t u <;> simp
        · simp [sf_alpha, sf_maj]
  · have hγ := hγc hq
    have hxq := hxc hq
    subst hγ
    cases ha : a q with
    | none =>
      cases hb : a (q + 1) with
      | none =>
        refine ⟨(t (x q) && t (c q)).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hq, hxq.symm]
          cases t (x q) <;> cases t (c q) <;> simp
        · simp [sf_alpha, sf_maj]
          cases t (x q) <;> cases t (c q) <;> simp
      | some u =>
        have hu := hwt u hb
        refine ⟨(t (x q) && t (c q)).toNat + (t u).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hq, hxq.symm, hu]
          cases t (x q) <;> cases t (c q) <;> cases t u <;> simp
        · simp [sf_alpha, sf_maj]
          cases t (x q) <;> cases t (c q) <;> cases t u <;> simp
    | some w =>
      obtain ⟨hw1, hw2⟩ := hw w ha
      have hw2 := hw2 hq
      cases hb : a (q + 1) with
      | none =>
        refine ⟨((xor (t w) (t (c q))) && (xor (t (x q)) (t (c q)))).toNat + (t (c q)).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hq, hxq.symm, hw1, hw2.symm, hw1.symm]
          cases h1 : t w <;> cases h2 : t (x q) <;> cases h3 : t (c q) <;> simp <;> (try funext v) <;> (try simp only [Function.update_apply]) <;> (try split_ifs) <;> simp_all
        · simp [sf_alpha, sf_maj]
          cases t w <;> cases t (x q) <;> cases t (c q) <;> simp
      | some u =>
        have hu := hwt u hb
        refine ⟨((xor (t w) (t (c q))) && (xor (t (x q)) (t (c q)))).toNat + (t (c q)).toNat + (t u).toNat, ?_, ?_⟩
        · simp [sf_rowMid, ha, hb, sf_simK, sf_step, sf_alpha, hq, hxq.symm, hw1, hw2.symm, hw1.symm, hu]
          cases h1 : t w <;> cases h2 : t (x q) <;> cases h3 : t (c q) <;> cases h4 : t u <;> by_cases huw : u = w <;> simp [Function.update_apply, h4, huw] <;> (try refine ⟨?_, ?_⟩) <;> (try funext v) <;> (try simp only [Function.update_apply]) <;> (try split_ifs) <;> simp_all
        · simp [sf_alpha, sf_maj]
          cases t w <;> cases t (x q) <;> cases t (c q) <;> cases t u <;> simp

theorem sfr_rowMid_action (W L : ℕ) (hL : 2 ≤ L) (a : ℕ → Option ℕ) (x c : ℕ → ℕ)
    (t : ℕ → Bool) (γ : Bool)
    (hγ0 : L - 2 = 0 → γ = false) (hγc : L - 2 ≠ 0 → t (c (L - 2)) = γ)
    (hxc : L - 2 ≠ 0 → x (L - 2) ≠ c (L - 2))
    (hw : ∀ w, a (L - 2) = some w → w ≠ x (L - 2) ∧ (L - 2 ≠ 0 → w ≠ c (L - 2)))
    (hwt : ∀ w, a (L - 1) = some w → w ≠ x (L - 2)) :
    ∃ n : ℕ, sf_simK W (sf_rowMid a L x c) t =
        (Function.update t (x (L - 2))
          (xor (xor (t (x (L - 2))) γ) (sf_alpha t (a (L - 2)))), (n : ℚ)) ∧
      n % 2 = ((sf_maj (sf_alpha t (a (L - 2))) (t (x (L - 2))) γ).toNat +
        (sf_alpha t (a (L - 1))).toNat) % 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 2 := ⟨L - 2, by omega⟩
  exact sfr_rowMid_aux W q a x c t γ hγ0 hγc hxc hw hwt

theorem sfr_row_core_aux (W q : ℕ) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (s : ℕ → Bool)
    (hx : ∀ i < q + 1, ∀ j < q + 1, x i = x j → i = j)
    (hc : ∀ i j, 1 ≤ i → i ≤ q → 1 ≤ j → j ≤ q → c i = c j → i = j)
    (hxc : ∀ i < q + 1, ∀ j, 1 ≤ j → j ≤ q → x i ≠ c j)
    (ha : ∀ i < q + 2, ∀ w, a i = some w →
      (∀ j < q + 1, w ≠ x j) ∧ (∀ j, 1 ≤ j → j ≤ q → w ≠ c j))
    (hs : ∀ j, 1 ≤ j → j ≤ q → s (c j) = false) :
    ∃ (t : ℕ → Bool) (n : ℕ),
      sf_simK W (sf_chainF a x c q ++ sf_rowMid a (q + 2) x c ++ sf_chainB a x c q) s
          = (t, (n : ℚ)) ∧
      (∀ w, (∀ i < q + 1, w ≠ x i) → t w = s w) ∧
      ((sf_val (q + 1) (fun i => t (x i)) : ℤ) + 2 ^ (q + 1) * n ≡
         (sf_val (q + 1) (fun i => s (x i)) : ℤ) + (sf_val (q + 2) (fun i => sf_alpha s (a i)) : ℤ)
           [ZMOD 2 ^ (q + 2)]) := by
  have hok : sf_ChainOK a x c q s :=
    ⟨fun i hi j hj h => hx i (by omega) j (by omega) h,
     fun i j h1 h2 h3 h4 h => hc i j h1 h2 h3 h4 h,
     fun i hi j h1 h2 => hxc i (by omega) j h1 h2,
     fun i hi w hw => ⟨fun j hj => (ha i (by omega) w hw).1 j (by omega), (ha i (by omega) w hw).2⟩,
     hs⟩
  obtain ⟨t1, ht1, hct1, hxt1, hft1⟩ := sf_A4_fwd W a x c q s hok
  have hxq_ne : ∀ i < q, x q ≠ x i := fun i hi h => by
    have := hx q (by omega) i (by omega) h; omega
  have hxq : t1 (x q) = s (x q) :=
    hft1 _ (fun i hi => hxq_ne i hi) (fun j h1 h2 => hxc q (by omega) j h1 h2)
  have hαw : ∀ k < q + 2, ∀ w, a k = some w → t1 w = s w := fun k hk w h =>
    hft1 w (fun i hi => (ha k hk w h).1 i (by omega)) (ha k hk w h).2
  have hα : ∀ k < q + 2, sf_alpha t1 (a k) = sf_alpha s (a k) := by
    intro k hk
    cases h : a k with
    | none => rfl
    | some w => simp [sf_alpha, hαw k hk w h]
  have hmid : ∃ n : ℕ, sf_simK W (sf_rowMid a (q + 2) x c) t1 =
        (Function.update t1 (x q)
          (xor (xor (t1 (x q)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) q))
            (sf_alpha t1 (a q))), (n : ℚ)) ∧
      n % 2 = ((sf_maj (sf_alpha t1 (a q)) (t1 (x q))
          (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) q)).toNat +
        (sf_alpha t1 (a (q + 1))).toNat) % 2 :=
    sfr_rowMid_action W (q + 2) (by omega) a x c t1
      (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) q)
      (fun h => by subst h; rfl)
      (fun h => hct1 q (by omega) le_rfl)
      (fun h => hxc q (by omega) q (by omega) le_rfl)
      (fun w h => ⟨(ha q (by omega) w h).1 q (by omega),
        fun h' => (ha q (by omega) w h).2 q (by omega) le_rfl⟩)
      (fun w h => (ha (q + 1) (by omega) w h).1 q (by omega))
  obtain ⟨n, hn, hpar⟩ := hmid
  set t2 := Function.update t1 (x q)
    (xor (xor (t1 (x q)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) q))
      (sf_alpha t1 (a q))) with ht2
  have hc2 : ∀ j, 1 ≤ j → j ≤ q → t2 (c j) = t1 (c j) := fun j h1 h2 =>
    Function.update_of_ne (hxc q (by omega) j h1 h2).symm _ _
  have hx2 : ∀ i < q, t2 (x i) = t1 (x i) := fun i hi =>
    Function.update_of_ne (hxq_ne i hi).symm _ _
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := sf_A4_bwd_aux W a x c q s t2 hok
    (fun j h1 h2 => by rw [hc2 j h1 h2]; exact hct1 j h1 h2)
    (fun i hi => by rw [hx2 i hi]; exact hxt1 i hi)
    (fun i hi w hw => by
      rw [ht2, Function.update_of_ne ((ha i (by omega) w hw).1 q (by omega))]
      exact hαw i (by omega) w hw)
  refine ⟨u, n, ?_, ?_, ?_⟩
  · simp only [sf_simK_append, ht1, hn, hu]
    simp
  · intro w hw
    by_cases hcw : ∃ j, 1 ≤ j ∧ j ≤ q ∧ w = c j
    · obtain ⟨j, h1, h2, rfl⟩ := hcw
      rw [hu2 j h1 h2]; exact (hs j h1 h2).symm
    · rw [hu3 w (fun i hi => hw i (by omega)) (fun j h1 h2 h => hcw ⟨j, h1, h2, h⟩), ht2,
        Function.update_of_ne (hw q (by omega))]
      exact hft1 w (fun i hi => hw i (by omega)) (fun j h1 h2 h => hcw ⟨j, h1, h2, h⟩)
  · have hux : ∀ i < q + 1, u (x i) = xor (xor (s (x i))
        (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)) (sf_alpha s (a i)) := by
      intro i hi
      by_cases hiq : i < q
      · exact hu1 i hiq
      · have : i = q := by omega
        subst this
        rw [hu3 (x i) (fun j hj => hxq_ne j hj) (fun j h1 h2 => hxc i (by omega) j h1 h2), ht2,
          Function.update_self, hxq, hα i (by omega)]
    have hsum : sf_val (q + 1) (fun i => u (x i)) = sf_val (q + 1) (fun i => xor (xor (s (x i))
        (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)) (sf_alpha s (a i))) := by
      unfold sf_val
      exact Finset.sum_congr rfl (fun i hi => by simp only [hux i (Finset.mem_range.1 hi)])
    have hcl := sf_A4_closed (q + 1) (fun i => sf_alpha s (a i)) (fun i => s (x i))
    have hcy : sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) (q + 1) =
        sf_maj (sf_alpha s (a q)) (s (x q))
          (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) q) := rfl
    rw [hα q (by omega), hxq, hα (q + 1) (by omega)] at hpar
    rw [← hcy] at hpar
    rw [← hsum] at hcl
    have hv : sf_val (q + 2) (fun i => sf_alpha s (a i)) =
        sf_val (q + 1) (fun i => sf_alpha s (a i)) +
          2 ^ (q + 1) * (sf_alpha s (a (q + 1))).toNat := sf_val_succ _ _
    rw [hv]
    generalize sf_val (q + 1) (fun i => u (x i)) = Y at hcl ⊢
    generalize sf_val (q + 1) (fun i => s (x i)) = X at hcl ⊢
    generalize sf_val (q + 1) (fun i => sf_alpha s (a i)) = A at hcl hv ⊢
    generalize (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) (q + 1)).toNat = m at hcl hpar
    generalize (sf_alpha s (a (q + 1))).toNat = tp at hpar ⊢
    have hcl' : (Y : ℤ) + 2 ^ (q + 1) * (m : ℤ) = X + A := by exact_mod_cast hcl
    rw [Int.modEq_iff_dvd]
    have h2 : (2 : ℤ) ∣ (m : ℤ) + tp - n := by omega
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    have : (2 : ℤ) ^ (q + 2) = 2 ^ (q + 1) * 2 := by ring
    rw [this]
    push_cast
    linear_combination (-1 : ℤ) * hcl' + 2 ^ (q + 1) * hk

theorem sfr_row_core (W L : ℕ) (hL : 2 ≤ L) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (s : ℕ → Bool)
    (hx : ∀ i < L - 1, ∀ j < L - 1, x i = x j → i = j)
    (hc : ∀ i j, 1 ≤ i → i ≤ L - 2 → 1 ≤ j → j ≤ L - 2 → c i = c j → i = j)
    (hxc : ∀ i < L - 1, ∀ j, 1 ≤ j → j ≤ L - 2 → x i ≠ c j)
    (ha : ∀ i < L, ∀ w, a i = some w →
      (∀ j < L - 1, w ≠ x j) ∧ (∀ j, 1 ≤ j → j ≤ L - 2 → w ≠ c j))
    (hs : ∀ j, 1 ≤ j → j ≤ L - 2 → s (c j) = false) :
    ∃ (t : ℕ → Bool) (n : ℕ),
      sf_simK W (sf_chainF a x c (L - 2) ++ sf_rowMid a L x c ++ sf_chainB a x c (L - 2)) s
          = (t, (n : ℚ)) ∧
      (∀ w, (∀ i < L - 1, w ≠ x i) → t w = s w) ∧
      ((sf_val (L - 1) (fun i => t (x i)) : ℤ) + 2 ^ (L - 1) * n ≡
         (sf_val (L - 1) (fun i => s (x i)) : ℤ) + (sf_val L (fun i => sf_alpha s (a i)) : ℤ)
           [ZMOD 2 ^ L]) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 2 := ⟨L - 2, by omega⟩
  exact sfr_row_core_aux W q a x c s hx hc hxc ha hs

theorem sfr_row_action (W L : ℕ) (hL : 1 ≤ L) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (d : ℤ)
    (hd : d = 1 ∨ d = -1) (s : ℕ → Bool)
    (hx : ∀ i < L - 1, ∀ j < L - 1, x i = x j → i = j)
    (hc : ∀ i j, 1 ≤ i → i ≤ L - 2 → 1 ≤ j → j ≤ L - 2 → c i = c j → i = j)
    (hxc : ∀ i < L - 1, ∀ j, 1 ≤ j → j ≤ L - 2 → x i ≠ c j)
    (ha : ∀ i < L, ∀ w, a i = some w →
      (∀ j < L - 1, w ≠ x j) ∧ (∀ j, 1 ≤ j → j ≤ L - 2 → w ≠ c j))
    (hs : ∀ j, 1 ≤ j → j ≤ L - 2 → s (c j) = false) :
    ∃ (t : ℕ → Bool) (n : ℕ), sf_simK W (rowOps a L d x c) s = (t, (n : ℚ)) ∧
      (∀ w, (∀ i < L - 1, w ≠ x i) → t w = s w) ∧
      ((sf_val (L - 1) (fun i => t (x i)) : ℤ) + 2 ^ (L - 1) * n ≡
         (sf_val (L - 1) (fun i => s (x i)) : ℤ) +
           d * (sf_val L (fun i => sf_alpha s (a i)) : ℤ) [ZMOD 2 ^ L]) := by
  by_cases hL1 : L = 1
  · subst hL1
    have hv : sf_val 0 (fun i => s (x i)) = 0 := by simp [sf_val]
    rcases h : a 0 with _ | q
    · refine ⟨s, 0, ?_, fun w _ => rfl, ?_⟩
      · simp [rowOps, h, sf_simK_nil]
      · simp [sf_val, sf_alpha, h]
    · refine ⟨s, (s q).toNat, ?_, fun w _ => rfl, ?_⟩
      · cases hq : s q <;> simp [rowOps, h, sf_simK, sf_step, hq]
      · have : (sf_val 1 (fun i => sf_alpha s (a i)) : ℤ) = ((s q).toNat : ℤ) := by
          simp [sf_val, sf_alpha, h]
        rw [this]
        simp only [sf_val]
        rcases hd with rfl | rfl
        · simp
        · rw [Int.modEq_iff_dvd]
          cases s q <;> simp
  · have hL2 : 2 ≤ L := by omega
    rw [sfr_rowOps_unfold a L hL1 d x c]
    rcases hd with rfl | rfl
    · simp only [show ¬ ((1:ℤ) < 0) by norm_num, ite_false, List.nil_append, List.append_nil, one_mul]
      exact sfr_row_core W L hL2 a x c s hx hc hxc ha hs
    · simp only [show ((-1:ℤ) < 0) by norm_num, ite_true]
      set F : List KG := (List.range (L - 1)).map fun i => KG.x (x i) with hF
      have hflip := sfr_flip_sim W (L - 1) x hx
      set s' : ℕ → Bool := fun w => if ∃ i, i < L - 1 ∧ x i = w then !s w else s w with hs'
      have hs'c : ∀ j, 1 ≤ j → j ≤ L - 2 → s' (c j) = false := by
        intro j h1 h2
        have : ¬ ∃ i, i < L - 1 ∧ x i = c j := by
          rintro ⟨i, hi, h⟩
          exact hxc i hi j h1 h2 h
        simp only [hs', this, ite_false]
        exact hs j h1 h2
      have halpha : ∀ i, i < L → sf_alpha s' (a i) = sf_alpha s (a i) := by
        intro i hi
        rcases h : a i with _ | w
        · simp [sf_alpha]
        · have hw := (ha i hi w h).1
          have : ¬ ∃ j, j < L - 1 ∧ x j = w := by
            rintro ⟨j, hj, h'⟩
            exact hw j hj h'.symm
          simp [sf_alpha, hs', this]
      obtain ⟨t, n, hrun, hframe, hcong⟩ := sfr_row_core W L hL2 a x c s' hx hc hxc ha hs'c
      have h1 : sf_simK W F s = (s', 0) := hflip s
      have hx' : ∀ i < L - 1, ∃ i', i' < L - 1 ∧ x i' = x i := fun i hi => ⟨i, hi, rfl⟩
      refine ⟨fun w => if ∃ i, i < L - 1 ∧ x i = w then !t w else t w, n, ?_, ?_, ?_⟩
      · rw [sf_simK_append, sf_simK_append, h1]
        simp only [zero_add]
        rw [hrun]
        have h2 : sf_simK W F t = (fun w => if ∃ i, i < L - 1 ∧ x i = w then !t w else t w, 0) := hflip t
        rw [h2]
        simp
      · intro w hw
        have : ¬ ∃ i, i < L - 1 ∧ x i = w := by
          rintro ⟨i, hi, h⟩
          exact hw i hi h.symm
        simp only [this, ite_false]
        rw [hframe w hw]
        simp [hs', this]
      · have e1 : sf_val (L - 1) (fun i => if ∃ i', i' < L - 1 ∧ x i' = x i then !t (x i) else t (x i))
            = sf_val (L - 1) (fun i => !t (x i)) := by
          unfold sf_val
          refine Finset.sum_congr rfl fun i hi => ?_
          beta_reduce
          rw [ite_eq_left (hx' i (Finset.mem_range.mp hi))]
        have e2 : sf_val (L - 1) (fun i => s' (x i)) = sf_val (L - 1) (fun i => !s (x i)) := by
          unfold sf_val
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [hs']
          rw [ite_eq_left (hx' i (Finset.mem_range.mp hi))]
        have e3 : sf_val L (fun i => sf_alpha s' (a i)) = sf_val L (fun i => sf_alpha s (a i)) := by
          unfold sf_val
          refine Finset.sum_congr rfl fun i hi => ?_
          beta_reduce
          rw [halpha i (Finset.mem_range.mp hi)]
        rw [e2, e3] at hcong
        rw [e1, sfr_val_compl] at *
        have hY := sf_val_lt (L - 1) (fun i => t (x i))
        have hX := sf_val_lt (L - 1) (fun i => s (x i))
        have hp : (2:ℤ) ^ L = 2 * 2 ^ (L - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hle : sf_val (L - 1) (fun i => t (x i)) ≤ 2 ^ (L - 1) - 1 := by omega
        have hle2 : sf_val (L - 1) (fun i => s (x i)) ≤ 2 ^ (L - 1) - 1 := by omega
        rw [Int.modEq_iff_dvd] at hcong ⊢
        obtain ⟨k, hk⟩ := hcong
        refine ⟨-k - n, ?_⟩
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ (L-1)), Nat.cast_sub (by omega : sf_val (L - 1) (fun i => t (x i)) ≤ 2 ^ (L - 1) - 1), Nat.cast_sub (by omega : sf_val (L - 1) (fun i => s (x i)) ≤ 2 ^ (L - 1) - 1)] at hk ⊢
        rw [hp] at hk ⊢
        linear_combination (-1 : ℤ) * hk

theorem sfr_addend_alpha (V : List ℕ) (signed : Bool) (s : ℕ → Bool) (t i : ℕ) :
    sf_alpha s (sf_addend V signed t i) =
      (if i + t < V.length then s (V.getD (i + t) 0)
       else if signed then s (V.getD (V.length - 1) 0) else false) := by
  unfold sf_addend
  by_cases h1 : i + t < V.length
  · simp [h1, sf_alpha]
  · by_cases h2 : signed <;> simp [h1, h2, sf_alpha]

theorem sfr_uvalAux_congr (s s' : ℕ → Bool) (i : ℕ) (l : List ℕ) (h : ∀ q ∈ l, s' q = s q) :
    AF.uvalAux s' i l = AF.uvalAux s i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [AF.uvalAux]
    rw [h a (by simp), ih (i+1) (fun q hq => h q (by simp [hq]))]

theorem sfr_svalAux_congr (s s' : ℕ → Bool) (w i : ℕ) (l : List ℕ) (h : ∀ q ∈ l, s' q = s q) :
    AF.svalAux s' w i l = AF.svalAux s w i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [AF.svalAux]
    rw [h a (by simp), ih (i+1) (fun q hq => h q (by simp [hq]))]

theorem sfr_vOf_congr (V : Reg) (signed : Bool) (s s' : ℕ → Bool)
    (h : ∀ q ∈ V.qubits, s' q = s q) : sf_vOf V signed s' = sf_vOf V signed s := by
  unfold sf_vOf
  split_ifs
  · exact sfr_svalAux_congr s s' _ _ _ h
  · exact sfr_uvalAux_congr s s' _ _ h

theorem sfr_vOf_bits {Basis : Type*} [RegEncoding Basis] (V : Reg) (signed : Bool) (b : Basis) :
    sf_vOf V signed (sf_bits b) =
      (if signed then extToInt (ExtReg.ofReg V) b else (RegEncoding.toNat V b : ℤ)) := by
  unfold sf_vOf
  split_ifs
  · exact AF.sval_bits_eq_extToInt (ExtReg.ofReg V) b
  · exact AF.uval_bits_eq_toNat V b

theorem sfr_val_cons (n : ℕ) (f : ℕ → Bool) :
    sf_val (n + 1) f = (f 0).toNat + 2 * sf_val n (fun i => f (i + 1)) := by
  unfold sf_val
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sfr_uvalAux_eq (s : ℕ → Bool) (l : List ℕ) (i : ℕ) :
    AF.uvalAux s i l = (2 : ℤ) ^ i * (sf_val l.length (fun k => s (l.getD k 0)) : ℤ) := by
  induction l generalizing i with
  | nil => simp [AF.uvalAux, sf_val]
  | cons a l ih =>
    simp only [AF.uvalAux, List.length_cons]
    rw [ih (i+1), sfr_val_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    cases h : s a <;> simp [pow_succ] <;> ring

theorem sfr_svalAux_eq (s : ℕ → Bool) (w : ℕ) (l : List ℕ) (i : ℕ)
    (hw : i + l.length = w) (hl : l ≠ []) :
    AF.svalAux s w i l = AF.uvalAux s i l - 2 ^ w * ((s (l.getD (l.length - 1) 0)).toNat : ℤ) := by
  induction l generalizing i with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases hl' : l = []
    · subst hl'
      simp only [List.length_singleton] at hw
      subst hw
      cases h : s a <;> simp [AF.svalAux, AF.uvalAux, AF.bitWeight, pow_succ, h]; ring
    · simp only [List.length_cons] at hw
      have hne : l.length ≠ 0 := by simpa using hl'
      have h1 : AF.bitWeight w i = 2 ^ i := by
        unfold AF.bitWeight; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      have := ih (i+1) (by omega) hl'
      simp only [AF.svalAux, AF.uvalAux, h1, this]
      have e : (a :: l).length - 1 = (l.length - 1) + 1 := by simp; omega
      rw [e, List.getD_cons_succ]
      ring

theorem sfr_vOf_formula (V : Reg) (signed : Bool) (hV : signed = true → 0 < V.width)
    (s : ℕ → Bool) :
    sf_vOf V signed s =
      (sf_val V.width (fun i => s (V.qubits.getD i 0)) : ℤ) -
        (if signed then (2 : ℤ) ^ V.width * ((s (V.qubits.getD (V.width - 1) 0)).toNat : ℤ)
         else 0) := by
  have hw : V.width = V.qubits.length := rfl
  unfold sf_vOf
  by_cases hs : signed
  · have hpos := hV hs
    have hne : V.qubits ≠ [] := by
      intro h; rw [hw, h] at hpos; simp at hpos
    simp only [hs, ite_true]
    have : AF.sval (ExtReg.ofReg V) s = AF.svalAux s V.qubits.length 0 V.qubits := rfl
    rw [this, sfr_svalAux_eq s _ V.qubits 0 (by simp) hne, sfr_uvalAux_eq]
    simp [hw]
  · simp only [hs]
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    have : AF.uval V s = AF.uvalAux s 0 V.qubits := rfl
    rw [this, sfr_uvalAux_eq]; simp [hw]

theorem sfr_val_const (k : ℕ) (b : Bool) :
    (sf_val k (fun _ => b) : ℤ) = (b.toNat : ℤ) * (2 ^ k - 1) := by
  induction k with
  | zero => simp [sf_val]
  | succ k ih =>
    rw [sf_val_succ]; push_cast; rw [ih]; ring

theorem sfr_val_split' (a b : ℕ) (f : ℕ → Bool) :
    sf_val (a + b) f = sf_val a f + 2 ^ a * sf_val b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sf_val]
  | succ b ih =>
    rw [← add_assoc, sf_val_succ, ih, sf_val_succ]; ring

/-- extension of `V` -/
theorem sfr_ext_E (V : Reg) (signed : Bool) (hV : signed = true → 0 < V.width)
    (s : ℕ → Bool) (N : ℕ) (hN : V.width ≤ N) :
    (sf_val N (fun j => if j < V.qubits.length then s (V.qubits.getD j 0)
        else if signed then s (V.qubits.getD (V.qubits.length - 1) 0) else false) : ℤ) =
      sf_vOf V signed s +
        (if signed then (2 : ℤ) ^ N * ((s (V.qubits.getD (V.width - 1) 0)).toNat : ℤ) else 0) := by
  have hw : V.width = V.qubits.length := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sfr_val_split', sfr_vOf_formula V signed hV s]
  have h1 : sf_val V.width (fun j => if j < V.qubits.length then s (V.qubits.getD j 0)
        else if signed then s (V.qubits.getD (V.qubits.length - 1) 0) else false)
      = sf_val V.width (fun i => s (V.qubits.getD i 0)) := by
    apply sf_val_congr
    intro i hi
    rw [ite_eq_left (by omega)]
  have h2 : sf_val k (fun i => (fun j => if j < V.qubits.length then s (V.qubits.getD j 0)
        else if signed then s (V.qubits.getD (V.qubits.length - 1) 0) else false) (V.width + i))
      = sf_val k (fun _ => if signed then s (V.qubits.getD (V.qubits.length - 1) 0) else false) := by
    apply sf_val_congr
    intro i hi
    simp only
    rw [ite_eq_right (by omega)]
  rw [h1, h2]
  by_cases hs : signed
  · simp only [hs, ite_true]
    push_cast
    rw [sfr_val_const, ← hw]
    ring
  · simp only [hs]
    simp [sf_val]

theorem sfr_addend_val (V : Reg) (signed : Bool) (hV : signed = true → 0 < V.width)
    (s : ℕ → Bool) (t L : ℕ) :
    (sf_val L (fun i => sf_alpha s (sf_addend V.qubits signed t i)) : ℤ) ≡
      sf_vOf V signed s / 2 ^ t [ZMOD 2 ^ L] := by
  set ext : ℕ → Bool := fun j => if j < V.qubits.length then s (V.qubits.getD j 0)
        else if signed then s (V.qubits.getD (V.qubits.length - 1) 0) else false with hext
  set N := max V.width (L + t) with hNdef
  have hN1 : V.width ≤ N := le_max_left _ _
  have hN2 : L + t ≤ N := le_max_right _ _
  have hE := sfr_ext_E V signed hV s N hN1
  set E := sf_val N ext with hEdef
  set c : ℤ := (if signed then ((s (V.qubits.getD (V.width - 1) 0)).toNat : ℤ) else 0) with hc
  have hE' : (E : ℤ) = sf_vOf V signed s + 2 ^ N * c := by
    rw [hE, hc]; split_ifs <;> simp
  have hv : sf_vOf V signed s = (E : ℤ) - 2 ^ N * c := by linarith
  -- bits of E >>> t
  have hsh : sf_val L (fun i => sf_alpha s (sf_addend V.qubits signed t i)) = (E >>> t) % 2 ^ L := by
    rw [← sf_val_testBit_self]
    apply sf_val_congr
    intro i hi
    rw [sfr_addend_alpha, Nat.testBit_shiftRight]
    have : (E.testBit (t + i)) = ext (t + i) := by
      rw [hEdef]; exact sf_val_testBit N ext (t + i) (by omega)
    rw [this, hext, add_comm t i]
  rw [hsh]
  have ht : (2 : ℤ) ^ N = 2 ^ t * 2 ^ (N - t) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : sf_vOf V signed s / 2 ^ t = ((E >>> t : ℕ) : ℤ) - 2 ^ (N - t) * c := by
    rw [hv, ht, Nat.shiftRight_eq_div_pow]
    have h2t : (2 : ℤ) ^ t ≠ 0 := by positivity
    have : (E : ℤ) - 2 ^ t * 2 ^ (N - t) * c = E + 2 ^ t * (-(2 ^ (N - t) * c)) := by ring
    rw [this, Int.add_mul_ediv_left _ _ h2t]
    push_cast
    ring
  rw [hdiv]
  have hdvd : (2 : ℤ) ^ L ∣ 2 ^ (N - t) * c := by
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) c
  have h3 : (((E >>> t) % 2 ^ L : ℕ) : ℤ) ≡ ((E >>> t : ℕ) : ℤ) [ZMOD 2 ^ L] := by
    push_cast
    exact Int.mod_modEq _ _
  refine h3.trans ?_
  rw [Int.modEq_iff_dvd]
  have : (((E >>> t : ℕ) : ℤ) - 2 ^ (N - t) * c) - ((E >>> t : ℕ) : ℤ) = -(2 ^ (N - t) * c) := by ring
  rw [this]
  exact (dvd_neg).2 hdvd

theorem sfr_row_scale (v : ℤ) (G j W : ℕ) (hj : j < W + G) (aval : ℕ)
    (h : (aval : ℤ) ≡ v / 2 ^ (-((j : ℤ) - G)).toNat
      [ZMOD 2 ^ (W - ((j : ℤ) - G).toNat)]) :
    (2 : ℤ) ^ ((j : ℤ) - G).toNat * aval ≡ sf_rowTerm v G j [ZMOD 2 ^ W] := by
  unfold sf_rowTerm
  simp only
  by_cases hs : 0 ≤ (j : ℤ) - G
  · rw [ite_eq_left hs]
    have h0 : (-((j : ℤ) - G)).toNat = 0 := by omega
    rw [h0] at h
    simp only [pow_zero, Int.ediv_one] at h
    have hle : ((j : ℤ) - G).toNat ≤ W := by omega
    have := h.mul_left' (c := (2 : ℤ) ^ ((j : ℤ) - G).toNat)
    rw [← pow_add, Nat.add_sub_cancel' hle] at this
    rw [mul_comm v]
    exact this
  · rw [ite_eq_right hs]
    have h0 : ((j : ℤ) - G).toNat = 0 := by omega
    rw [h0] at h ⊢
    simpa using h

theorem sfr_regRow_action (W G : ℕ) (hW : 3 ≤ W) (V : Reg) (signed : Bool)
    (hV : signed = true → 0 < V.width) (g c : ℕ → ℕ) (hok : sf_RegOK W V.qubits g c)
    (r : ℕ × ℤ) (hr : r.1 < W + G) (hd : r.2 = 1 ∨ r.2 = -1) (s : ℕ → Bool)
    (hs : ∀ j, 1 ≤ j → j ≤ W - 2 → s (c j) = false) :
    ∃ (t : ℕ → Bool) (n : ℕ), sf_simK W (sf_regRow V.qubits signed W G g c r) s = (t, (n : ℚ)) ∧
      (∀ w, (∀ i < W - 1, w ≠ g i) → t w = s w) ∧
      ((sf_val (W - 1) (fun i => t (g i)) : ℤ) + 2 ^ (W - 1) * n ≡
         (sf_val (W - 1) (fun i => s (g i)) : ℤ) +
           r.2 * sf_rowTerm (sf_vOf V signed s) G r.1 [ZMOD 2 ^ W]) := by
  obtain ⟨hg, hcc, hgc, hVq⟩ := hok
  have hlo : ((r.1 : ℤ) - G).toNat < W := by omega
  obtain ⟨lo, hlodef⟩ : ∃ lo, lo = ((r.1 : ℤ) - G).toNat := ⟨_, rfl⟩
  obtain ⟨tt, ttdef⟩ : ∃ tt, tt = (-((r.1 : ℤ) - G)).toNat := ⟨_, rfl⟩
  rw [← hlodef] at hlo
  have hreg : sf_regRow V.qubits signed W G g c r =
      rowOps (sf_addend V.qubits signed tt) (W - lo) r.2 (fun i => g (lo + i)) c := by
    unfold sf_regRow
    simp only [← hlodef, ← ttdef]
  have hmem : ∀ i w, sf_addend V.qubits signed tt i = some w → w ∈ V.qubits := by
    intro i w h
    unfold sf_addend at h
    split_ifs at h with h1 h2
    · injection h with h; subst h
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
    · injection h with h; subst h
      have hp : 0 < V.qubits.length := by
        have := hV h2
        have hl : V.qubits.length = V.width := by
          simp [Reg.width]
        omega
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨t, n, hsim, hfr, hcong⟩ := sfr_row_action W (W - lo) (by omega)
    (sf_addend V.qubits signed tt) (fun i => g (lo + i)) c r.2 hd s
    (fun i hi j hj hij => by have := hg _ (by omega) _ (by omega) hij; omega)
    (fun i j h1 h2 h3 h4 h5 => hcc i j h1 (by omega) h3 (by omega) h5)
    (fun i hi j h1 h2 => hgc _ (by omega) j h1 (by omega))
    (fun i hi w hw => by
      have := hVq w (hmem i w hw)
      exact ⟨fun j hj => this.1 (lo + j) (by omega), fun j h1 h2 => this.2 j h1 (by omega)⟩)
    (fun j h1 h2 => hs j h1 (by omega))
  refine ⟨t, n, ?_, ?_, ?_⟩
  · rw [hreg]; exact hsim
  · intro w hw
    apply hfr
    intro i hi
    exact hw (lo + i) (by omega)
  · have hfrg : ∀ i < lo, t (g i) = s (g i) := by
      intro i hi
      apply hfr
      intro j hj hij
      have := hg i (by omega) (lo + j) (by omega) hij
      omega
    have hW1 : W - 1 = lo + (W - lo - 1) := by omega
    have hsplit : ∀ f : ℕ → Bool, sf_val (W - 1) f =
        sf_val lo f + 2 ^ lo * sf_val (W - lo - 1) (fun i => f (lo + i)) := by
      intro f
      rw [hW1]; exact sfr_val_split lo (W - lo - 1) f
    have hv : sf_val lo (fun i => t (g i)) = sf_val lo (fun i => s (g i)) :=
      sf_val_congr lo (fun i hi => hfrg i hi)
    have hA := sfr_addend_val V signed hV s tt (W - lo)
    have hscale := sfr_row_scale (sf_vOf V signed s) G r.1 W hr
      (sf_val (W - lo) (fun i => sf_alpha s (sf_addend V.qubits signed tt i)))
      (by rw [← hlodef, ← ttdef]; exact hA)
    rw [← hlodef] at hscale
    have h1 := hcong.mul_left' (c := (2 : ℤ) ^ lo)
    have e1 : (2 : ℤ) ^ lo * 2 ^ (W - lo) = 2 ^ W := by
      rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℤ) ^ lo * 2 ^ (W - lo - 1) = 2 ^ (W - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e1] at h1
    rw [hsplit (fun i => t (g i)), hsplit (fun i => s (g i)), hv]
    push_cast
    have hL : (2 : ℤ) ^ (W - 1) = 2 ^ lo * 2 ^ (W - lo - 1) := e2.symm
    calc ((sf_val lo fun i => s (g i) : ℕ) : ℤ) + 2 ^ lo * (sf_val (W - lo - 1) fun i => t (g (lo + i)) : ℕ)
          + 2 ^ (W - 1) * n
        = ((sf_val lo fun i => s (g i) : ℕ) : ℤ) +
          2 ^ lo * ((sf_val (W - lo - 1) fun i => t (g (lo + i)) : ℕ) + 2 ^ (W - lo - 1) * (n : ℤ)) := by
          rw [hL]; ring
      _ ≡ ((sf_val lo fun i => s (g i) : ℕ) : ℤ) +
          2 ^ lo * (((sf_val (W - lo - 1) fun i => s (g (lo + i)) : ℕ) : ℤ) +
            r.2 * (sf_val (W - lo) fun i => sf_alpha s (sf_addend V.qubits signed tt i) : ℕ)) [ZMOD 2 ^ W] :=
          (Int.ModEq.refl _).add h1
      _ ≡ ((sf_val lo fun i => s (g i) : ℕ) : ℤ) +
          2 ^ lo * ((sf_val (W - lo - 1) fun i => s (g (lo + i)) : ℕ) : ℤ) +
            r.2 * sf_rowTerm (sf_vOf V signed s) G r.1 [ZMOD 2 ^ W] := by
          have : ((sf_val lo fun i => s (g i) : ℕ) : ℤ) +
            2 ^ lo * (((sf_val (W - lo - 1) fun i => s (g (lo + i)) : ℕ) : ℤ) +
            r.2 * (sf_val (W - lo) fun i => sf_alpha s (sf_addend V.qubits signed tt i) : ℕ)) =
            (((sf_val lo fun i => s (g i) : ℕ) : ℤ) +
            2 ^ lo * ((sf_val (W - lo - 1) fun i => s (g (lo + i)) : ℕ) : ℤ)) +
            r.2 * (2 ^ lo * (sf_val (W - lo) fun i => sf_alpha s (sf_addend V.qubits signed tt i) : ℕ)) := by ring
          rw [this, add_assoc, add_assoc]
          exact (Int.ModEq.refl _).add ((Int.ModEq.refl _).add (hscale.mul_left r.2))

theorem sfr_rows_action (W G : ℕ) (hW : 3 ≤ W) (V : Reg) (signed : Bool)
    (hV : signed = true → 0 < V.width) (g c : ℕ → ℕ) (hok : sf_RegOK W V.qubits g c)
    (rows : List (ℕ × ℤ))
    (hrows : ∀ r ∈ rows, r.1 < W + G ∧ (r.2 = 1 ∨ r.2 = -1)) (s : ℕ → Bool)
    (hs : ∀ j, 1 ≤ j → j ≤ W - 2 → s (c j) = false) :
    ∃ (t : ℕ → Bool) (n : ℕ),
      sf_simK W (rows.flatMap (sf_regRow V.qubits signed W G g c)) s = (t, (n : ℚ)) ∧
      (∀ w, (∀ i < W - 1, w ≠ g i) → t w = s w) ∧
      ((sf_val (W - 1) (fun i => t (g i)) : ℤ) + 2 ^ (W - 1) * n ≡
         (sf_val (W - 1) (fun i => s (g i)) : ℤ) +
           (rows.map fun r => r.2 * sf_rowTerm (sf_vOf V signed s) G r.1).sum
           [ZMOD 2 ^ W]) := by
  induction rows generalizing s with
  | nil =>
    refine ⟨s, 0, ?_, fun w _ => rfl, ?_⟩
    · simp [sf_simK_nil]
    · simp [Int.ModEq.refl]
  | cons r rows ih =>
    obtain ⟨hr1, hr2⟩ := hrows r (by simp)
    obtain ⟨t1, n1, e1, f1, c1⟩ := sfr_regRow_action W G hW V signed hV g c hok r hr1 hr2 s hs
    have hs1 : ∀ j, 1 ≤ j → j ≤ W - 2 → t1 (c j) = false := by
      intro j h1 h2
      rw [f1 (c j) (fun i hi => fun h => hok.2.2.1 i (by omega) j h1 h2 h.symm)]
      exact hs j h1 h2
    obtain ⟨t2, n2, e2, f2, c2⟩ := ih (fun r' hr' => hrows r' (by simp [hr'])) t1 hs1
    have hv : sf_vOf V signed t1 = sf_vOf V signed s :=
      sfr_vOf_congr V signed s t1 (fun q hq => f1 q (fun i hi => (hok.2.2.2 q hq).1 i (by omega)))
    rw [hv] at c2
    refine ⟨t2, n1 + n2, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, sf_simK_append, e1]
      simp only
      rw [e2]
      simp
    · intro w hw
      rw [f2 w hw, f1 w hw]
    · have := c1.add c2
      rw [List.map_cons, List.sum_cons]
      rw [Int.modEq_iff_dvd] at this ⊢
      push_cast
      convert this using 1
      ring

theorem sfr_sigmaReg_bij (W N : ℕ) (hW : 2 ≤ W) :
    (∀ k < 2 ^ W, sf_sigmaReg W N k < 2 ^ W) ∧
    (∀ k < 2 ^ W, ∀ k' < 2 ^ W, sf_sigmaReg W N k = sf_sigmaReg W N k' → k = k') := by
  have hW' : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hM : 0 < 2 ^ (W - 1) := by positivity
  unfold sf_sigmaReg
  generalize 2 ^ (W - 1) = M at hW' hM ⊢
  rw [hW']
  constructor
  · intro k hk
    have h1 : (k % M + N) % M < M := Nat.mod_lt _ hM
    have h2 : k / M < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM]; omega
    have h3 : M * (k / M) ≤ M * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro k hk k' hk' h
    have h2 : k / M < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM]; omega
    have h2' : k' / M < 2 := by
      rw [Nat.div_lt_iff_lt_mul hM]; omega
    have h1 : (k % M + N) % M < M := Nat.mod_lt _ hM
    have h1' : (k' % M + N) % M < M := Nat.mod_lt _ hM
    have hm := congrArg (· % M) h
    have hd := congrArg (· / M) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at hm
    simp only [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] at hd
    have hr : k % M = k' % M := by
      have : (k % M + N) % M = (k' % M + N) % M := hm
      have h3 : k % M ≡ k' % M [MOD M] := Nat.ModEq.add_right_cancel' N this
      have a1 := Nat.mod_lt k hM
      have a2 := Nat.mod_lt k' hM
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h3
    have := Nat.div_add_mod k M
    have := Nat.div_add_mod k' M
    simp only [zero_add] at hd
    rw [← Nat.div_add_mod k M, ← Nat.div_add_mod k' M, hr, hd]

theorem sfr_reg_phase (W n : ℕ) (hW : 2 ≤ W) (k : ℕ) (hk : k < 2 ^ W) (tot : ℤ) (Pf : ℕ)
    (hPf : Pf < 2 ^ (W - 1))
    (hcong : (Pf : ℤ) + 2 ^ (W - 1) * n ≡ ((k % 2 ^ (W - 1) : ℕ) : ℤ) + tot [ZMOD 2 ^ W]) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
        Complex.exp (Real.pi * Complex.I * (((n : ℚ) : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W : ℚ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (sf_sigmaReg W (tot % 2 ^ W).toNat k : ℂ) / 2 ^ W) := by
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hPf hcong
  have hD : (2 : ℤ) ^ (V + 1) = 2 * 2 ^ V := by ring
  set M : ℕ := 2 ^ V with hM
  have hMpos : 0 < M := by positivity
  have hDz : (2 : ℤ) ^ (V + 1) = 2 * (M : ℤ) := by rw [hD]; rfl
  have hDn : 2 ^ (V + 1) = 2 * M := by rw [pow_succ]; ring
  have hMz : ((2 ^ V : ℕ) : ℤ) = (M : ℤ) := rfl
  have hc2 : (Pf : ℤ) + M * n ≡ ((k % M : ℕ) : ℤ) + tot [ZMOD 2 * M] := by
    rw [← hDz]; exact_mod_cast hcong
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.1 hc2.symm)
  -- hm : (Pf + M n) - (k%M + tot) = 2*M*m
  set N : ℕ := (tot % 2 ^ (V + 1)).toNat with hN
  have hNnn : 0 ≤ tot % 2 ^ (V + 1) := Int.emod_nonneg _ (by positivity)
  have hNz : (N : ℤ) = tot % (2 * M : ℤ) := by
    rw [hN, Int.toNat_of_nonneg hNnn, hDz]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, tot % (2 * M : ℤ) = tot - 2 * M * q :=
    ⟨tot / (2 * M : ℤ), by have := Int.emod_def tot (2 * M : ℤ); linarith⟩
  have hkdm := Nat.div_add_mod k M
  have hmodlt := Nat.mod_lt k hMpos
  -- Pf = (k%M + N) % M
  have hPf' : Pf = (k % M + N) % M := by
    have h1 : ((Pf : ℤ)) % M = ((k % M : ℕ) + N : ℤ) % M := by
      have : (Pf : ℤ) = (k % M : ℕ) + (N : ℤ) + M * (2 * q - n + 2 * m) := by
        rw [hNz, hq]; nlinarith [hm]
      rw [this]
      simp [Int.add_mul_emod_self_left]
    have h2 : (Pf : ℤ) % M = (Pf % M : ℕ) := by push_cast; rfl
    have h3 : (((k % M : ℕ) + N : ℤ) % M) = (((k % M + N) % M : ℕ) : ℤ) := by push_cast; rfl
    rw [Nat.mod_eq_of_lt hPf] at h2
    omega
  have hsig : (sf_sigmaReg (V + 1) N k : ℤ) = k + tot - M * n + 2 * M * m := by
    unfold sf_sigmaReg
    simp only [Nat.add_sub_cancel]
    rw [← hPf']
    have h6 : ((k / M : ℕ) : ℤ) * M + ((k % M : ℕ) : ℤ) = k := by exact_mod_cast (by rw [mul_comm]; exact hkdm : (k / M) * M + k % M = k)
    show ((Pf + M * (k / M) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_mul]
    linarith [hm, h6]
  have hT : tot % 2 ^ (V + 1) = tot - 2 * M * q := by rw [hDz]; exact hq
  have hsigC := congrArg (Int.cast : ℤ → ℂ) hsig
  push_cast at hsigC
  have hDC : (2 : ℂ) ^ (V + 1) = 2 * (M : ℂ) := by rw [hM]; push_cast; ring
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  rw [← Complex.exp_add, ← Complex.exp_add]
  rw [hT]
  have hrel : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 2 ^ (V + 1) +
      Real.pi * Complex.I * (((n : ℚ) : ℚ) : ℂ) =
      (2 * Real.pi * Complex.I * (((((tot - 2 * M * q : ℤ) : ℚ) / 2 ^ (V + 1) : ℚ)) : ℂ) +
        -2 * Real.pi * Complex.I * (sf_sigmaReg (V + 1) N k : ℂ) / 2 ^ (V + 1)) +
      ((q + m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hsigC]
    push_cast
    rw [hDC]
    field_simp
    ring
  rw [hrel, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sfr_regOK (W : ℕ) (V g car : Reg) (hgw : g.width = W) (hcar : W - 1 ≤ car.width)
    (hVg : Disjoint V g) (hVc : Disjoint V car) (hgc : Disjoint g car) :
    sf_RegOK W V.qubits (qAt g.qubits) (fun i => qAt car.qubits (i - 1)) := by
  have hgl : g.qubits.length = W := hgw
  have hcl : W - 1 ≤ car.qubits.length := hcar
  have hgspec : ∀ i < W, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 2 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have a1 := (hgspec i hi).2
    have a2 := (hgspec j hj).2
    rw [h] at a1
    omega
  · intro i j hi1 hi2 hj1 hj2 h
    have a1 := (hcspec i hi1 hi2).2
    have a2 := (hcspec j hj1 hj2).2
    have h' : qAt car.qubits (i - 1) = qAt car.qubits (j - 1) := h
    rw [h'] at a1
    omega
  · intro i hi j hj1 hj2 h
    have h' : qAt g.qubits i = qAt car.qubits (j - 1) := h
    exact hgc (hgspec i hi).1 (by rw [h']; exact (hcspec j hj1 hj2).1)
  · intro p hp
    refine ⟨fun i hi h => hVg hp (by rw [h]; exact (hgspec i hi).1), fun j hj1 hj2 h => ?_⟩
    have h' : p = qAt car.qubits (j - 1) := h
    exact hVc hp (by rw [h']; exact (hcspec j hj1 hj2).1)

theorem sfr_Pf_eq (V n : ℕ) (k : ℕ) (tot : ℤ) (Pf : ℕ)
    (hPf : Pf < 2 ^ V)
    (hcong : (Pf : ℤ) + 2 ^ V * n ≡ ((k % 2 ^ V : ℕ) : ℤ) + tot [ZMOD 2 ^ (V + 1)]) :
    Pf = (k % 2 ^ V + (tot % 2 ^ (V + 1)).toNat) % 2 ^ V := by
  have hMpos : 0 < 2 ^ V := by positivity
  have hDz : (2 : ℤ) ^ (V + 1) = 2 * (2 ^ V : ℤ) := by ring
  rw [hDz] at hcong ⊢
  have h1 : (Pf : ℤ) + 2 ^ V * n ≡ ((k % 2 ^ V : ℕ) : ℤ) + tot [ZMOD 2 ^ V] :=
    Int.ModEq.of_mul_left 2 hcong
  have h2 : tot % (2 * 2 ^ V) ≡ tot [ZMOD 2 ^ V] := by
    unfold Int.ModEq
    exact Int.emod_emod_of_dvd tot ⟨2, by ring⟩
  have hN : (((tot % (2 * 2 ^ V : ℤ)).toNat : ℕ) : ℤ) = tot % (2 * 2 ^ V : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have h3 : (Pf : ℤ) ≡ ((k % 2 ^ V + (tot % (2 * 2 ^ V : ℤ)).toNat : ℕ) : ℤ) [ZMOD 2 ^ V] := by
    push_cast
    rw [hN]
    have h4 : (Pf : ℤ) ≡ (Pf : ℤ) + 2 ^ V * n [ZMOD 2 ^ V] := by
      unfold Int.ModEq
      rw [Int.add_mul_emod_self_left]
    exact h4.trans (h1.trans ((Int.ModEq.add_left _ h2).symm))
  have h5 : (Pf : ℤ) % 2 ^ V = Pf := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hPf)
  have h6 : ((Pf : ℕ) : ℤ) = (((k % 2 ^ V + (tot % (2 * 2 ^ V : ℤ)).toNat) % 2 ^ V : ℕ) : ℤ) := by
    rw [← h5]
    have := h3
    unfold Int.ModEq at this
    rw [this]
    push_cast
    rfl
  exact_mod_cast h6

theorem sfr_regKick (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.RegKickStmt qs := by
  intro W G V signed K g car b hW hgw hV hVg hVc hgc hcar hclean
  have hgl : g.qubits.length = W := hgw
  have hcl : W - 1 ≤ car.qubits.length := hcar
  have hk2 : ∀ k < 2 ^ W, k < 2 ^ g.width := fun k hk => by rw [hgw]; exact hk
  have hgspec : ∀ i < W, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 2 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  have hok := sfr_regOK W V g car hgw hcar hVg hVc hgc
  obtain ⟨-, hrows⟩ := SFA.sf_A9_rows K W G
  rw [← sfr_vOf_bits V signed b]
  obtain ⟨v, hvdef⟩ : ∃ v, sf_vOf V signed (sf_bits b) = v := ⟨_, rfl⟩
  rw [hvdef]
  obtain ⟨tot, htot⟩ : ∃ tot : ℤ,
      ((rowsOfK K W G).map fun r => r.2 * sf_rowTerm v G r.1).sum = tot := ⟨_, rfl⟩
  have hreal : realisedTurns v (rowsOfK K W G) W G = ((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W := by
    rw [SF.sf_realised_eq, ← htot]
    rfl
  have key : ∀ k < 2 ^ W, ∃ (n : ℕ) (Pf : ℕ),
      (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).1 =
        sf_bits (RegEncoding.writeNat g (sf_sigmaReg W (tot % 2 ^ W).toNat k) b) ∧
      (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).2 = (n : ℚ) ∧
      Pf < 2 ^ (W - 1) ∧
      ((Pf : ℤ) + 2 ^ (W - 1) * n ≡ ((k % 2 ^ (W - 1) : ℕ) : ℤ) + tot [ZMOD 2 ^ W]) := by
    intro k hk
    have hsg : ∀ i < W, sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i) = k.testBit i := by
      intro i hi
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left (hgspec i hi).1, (hgspec i hi).2]
    have hsc : ∀ j, 1 ≤ j → j ≤ W - 2 →
        sf_bits (RegEncoding.writeNat g k b) (qAt car.qubits (j - 1)) = false := by
      intro j hj1 hj2
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hgc hm (hcspec j hj1 hj2).1)]
      exact hclean _ (hcspec j hj1 hj2).1
    have hval : sf_val (W - 1) (fun i => sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i)) =
        k % 2 ^ (W - 1) := by
      rw [sf_val_congr (W - 1) (f' := fun i => k.testBit i) (fun i hi => hsg i (by omega)),
        sf_val_testBit_self]
    have hVk : ∀ q ∈ V.qubits, sf_bits (RegEncoding.writeNat g k b) q = sf_bits b q := by
      intro q hq
      show RegEncoding.bit _ _ = RegEncoding.bit _ _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hVg hq hm)]
    obtain ⟨t, n, hsim, hfr, hcg⟩ := sfr_rows_action W G hW V signed hV (qAt g.qubits)
      (fun i => qAt car.qubits (i - 1)) hok (rowsOfK K W G) hrows
      (sf_bits (RegEncoding.writeNat g k b)) hsc
    rw [sfr_vOf_congr V signed (sf_bits b) _ hVk, hvdef, htot, hval] at hcg
    have hsim' : sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b)) = (t, (n : ℚ)) :=
      hsim
    have hPf := sf_val_lt (W - 1) (fun i => t (qAt g.qubits i))
    obtain ⟨V', hV'⟩ : ∃ V', W = V' + 1 := ⟨W - 1, by omega⟩
    have hcg' : ((sf_val (W - 1) (fun i => t (qAt g.qubits i)) : ℕ) : ℤ) + 2 ^ (W - 1) * n ≡
        ((k % 2 ^ (W - 1) : ℕ) : ℤ) + tot [ZMOD 2 ^ W] := hcg
    have hPfeq : sf_val (W - 1) (fun i => t (qAt g.qubits i)) =
        (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) := by
      subst hV'
      simp only [Nat.add_sub_cancel] at hPf hcg' ⊢
      exact sfr_Pf_eq V' n k tot _ hPf hcg'
    refine ⟨n, sf_val (W - 1) (fun i => t (qAt g.qubits i)), ?_, by rw [hsim'], hPf, hcg'⟩
    rw [hsim']
    show t = _
    funext p
    show t p = RegEncoding.bit p (RegEncoding.writeNat g (sf_sigmaReg W (tot % 2 ^ W).toNat k) b)
    have hP : 0 < 2 ^ (W - 1) := by positivity
    have hr : (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) < 2 ^ (W - 1) :=
      Nat.mod_lt _ hP
    have hσ : sf_sigmaReg W (tot % 2 ^ W).toNat k = 2 ^ (W - 1) * (k / 2 ^ (W - 1)) +
        (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) := by
      unfold sf_sigmaReg
      omega
    have hσlt : sf_sigmaReg W (tot % 2 ^ W).toNat k < 2 ^ W :=
      (sfr_sigmaReg_bij W (tot % 2 ^ W).toNat (by omega)).1 k hk
    rw [sf_A2a_bit_writeNat g _ b (hk2 _ hσlt) p]
    by_cases hp : p ∈ g.qubits
    · rw [ite_eq_left hp]
      have hidx : g.qubits.idxOf p < W := hgl ▸ List.idxOf_lt_length_iff.2 hp
      have hpg := sf_qAt_idxOf g.qubits p hp
      by_cases hlt : g.qubits.idxOf p < W - 1
      · have := sf_val_testBit (W - 1) (fun i => t (qAt g.qubits i)) _ hlt
        rw [hpg] at this
        rw [← this, hPfeq, hσ, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left hlt]
      · rw [hfr p (fun i hi h => by
            have := (hgspec i (by omega)).2
            rw [← h] at this
            omega)]
        show RegEncoding.bit p _ = _
        rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left hp, hσ,
          Nat.testBit_two_pow_mul_add _ hr, ite_eq_right hlt, Nat.testBit_div_two_pow]
        congr 1
        omega
    · rw [ite_eq_right hp]
      rw [hfr p (fun i hi h => hp (by rw [h]; exact (hgspec i (by omega)).1))]
      show RegEncoding.bit p _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hp]
  have hbij := sfr_sigmaReg_bij W (tot % 2 ^ W).toNat (by omega)
  have main := sf_A2_transport qs W g hgw b
    (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
    (sf_sigmaReg W (tot % 2 ^ W).toNat)
    (fun k => (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).2)
    (((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W)
    (fun k hk => by
      obtain ⟨n, Pf, h1, -, -, -⟩ := key k hk
      exact ⟨h1, rfl⟩)
    hbij.1 hbij.2 ?_
  · rw [hreal]
    exact main
  · intro k hk
    obtain ⟨n, Pf, -, h2, h3, h4⟩ := key k hk
    rw [h2]
    exact sfr_reg_phase W n (by omega) k hk tot Pf h3 h4

end Shor.AF11.SFS


/-! ## Reference-name alias (P-AF11b `_judge/Reference.lean`) -/

namespace Shor
namespace AF

/-- `thm:reg` (corrected: `signed = true → 0 < V.width`). -/
theorem regKick_gradient (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.RegKickStmt qs :=
  AF11.SFS.sfr_regKick qs

end AF
end Shor
