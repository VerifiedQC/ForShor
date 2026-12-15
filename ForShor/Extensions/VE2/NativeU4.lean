import ForShor.Extensions.VE2.LoweredU4
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.LoweredCountsQ

set_option warningAsError true

/-!
# Native comparator and signed-row U4 (VE-Q1e)

Adapted from `sf_runs/VE-Q1e/run1/lean/Final.lean`. The row proof uses the
`NativeU3` adder and tracks fresh AND targets for the reverse computation.
-/

open Shor Shor.W1

namespace Shor.VE2.Native
namespace U4Proof

/-! ## Auxiliary definitions (Bool-level), built on the workbench `NProg`, `sf_runF`, `sf_AndF`, `gq`. -/

/-- Fresh: every `and` op meets a zero target at its turn (the AND-adjoint precondition of the reverse). -/
private def sf_FreshF : NProg → (ℕ → Bool) → Prop
  | [], _ => True
  | o :: p, s =>
      (match o with
        | .and _ _ t _ _ => s t = false
        | _ => True) ∧ sf_FreshF p (sf_stepF o s)

/-- Little-endian value of a list of qubits under a bit function (matches `RegEncoding.toNat` on registers). -/
private def sf_lv (s : ℕ → Bool) (l : List ℕ) : ℕ := l.foldr (fun q acc => (s q).toNat + 2 * acc) 0

/-- Big-endian value. -/
private def sf_bv (s : ℕ → Bool) (X : List ℕ) : ℕ := sf_lv s X.reverse

/-- A pair of bits `(x, y)` encodes a comparison outcome: GT = `(1,0)`, LT = `(0,1)`, EQ = `x = y`. -/
private def sf_cmpEnc (x y : Bool) : Ordering → Prop
  | .gt => x = true ∧ y = false
  | .lt => x = false ∧ y = true
  | .eq => x = y

/-- Accumulator holds `v` in its low `w` bits and is zero in `[w, |acc|)`. -/
private def sf_AccIs (s : ℕ → Bool) (acc : List ℕ) (w v : ℕ) : Prop :=
  (∀ i < w, s (gq acc i) = v.testBit i) ∧ ∀ i, w ≤ i → i < acc.length → s (gq acc i) = false

/-- Partial sum `S_k` of the first `k` rows of the plan (`+`/`-` by digit sign). -/
private def sf_Sk (m g t : ℕ) (rows : List U4Row) (k : ℕ) : ℤ :=
  ((rows.take k).map fun r => (if r.pos then (1 : ℤ) else -1) * (((t * 2 ^ (r.i + g)) / 2 ^ m : ℕ) : ℤ)).sum

/-- Hypotheses of the U4 body claim, on raw qubit lists. -/
private def sf_U4Hyp (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ) : Prop :=
  N < 2 ^ n ∧ 1 ≤ n ∧ 1 ≤ m ∧ dc.length = n + 1 ∧ work.length = m ∧ u4Wc n m N g = n + g + 2 ∧
    acc.length = n + g + 2 ∧ rp.length = g + 1 ∧ gh.length = 3 * (n + g + 2) - 1 ∧
    (dc ++ work ++ acc ++ rp ++ gh).Nodup ∧ flag ∉ dc ++ work ++ acc ++ rp ++ gh

/-- The forward row phase of `u4BodyN` (same `let`s, named segment). -/
private def sf_fwdRows (n m N g : ℕ) (work acc gh : List ℕ) : NProg :=
  let pd := gh.take (u4Wc n m N g)
  let car := (gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)
  let rows := u4RowPlan n m N g
  let ws := rows.map U4Row.w
  (List.range rows.length).flatMap fun ix =>
    extendN acc (if ix = 0 then 0 else ws.getD (ix - 1) 0) (ws.getD ix 0) ++
      applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) false

/-- The backward row phase of `u4BodyN`. -/
private def sf_revRows (n m N g : ℕ) (work acc gh : List ℕ) : NProg :=
  let pd := gh.take (u4Wc n m N g)
  let car := (gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)
  let rows := u4RowPlan n m N g
  let ws := rows.map U4Row.w
  (List.range rows.length).reverse.flatMap fun ix =>
    applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) true ++
      shrinkN acc (if ix = 0 then 0 else ws.getD (ix - 1) 0) (ws.getD ix 0)

/-- Last row width (`0` for the empty plan). -/
private def sf_wl (n m N g : ℕ) : ℕ := ((u4RowPlan n m N g).map U4Row.w).getLastD 0

/-! ## N1, N2: adjoint calculus (Bool) -/

private theorem sf_adjOp_adjOp (o : NOp) : o.adjOp.adjOp = o := by
  induction o with
  | When f o ih => simp [NOp.adjOp, ih]
  | rot q j ng => simp [NOp.adjOp]
  | _ => rfl

private theorem sf_adj_adj (p : NProg) : NProg.adj (NProg.adj p) = p := by
  simp [NProg.adj, List.map_reverse, List.map_map, Function.comp_def, sf_adjOp_adjOp]

private theorem sf_adj_cons (o : NOp) (p : NProg) : NProg.adj (o :: p) = NProg.adj p ++ [o.adjOp] := by
  simp [NProg.adj]

private theorem sf_stepF_adjOp (o : NOp) (ho : sf_Cl o) (s : ℕ → Bool) : sf_stepF o.adjOp s = sf_stepF o s := by
  cases o <;> simp_all [NOp.adjOp, sf_Cl, sf_stepF]

private theorem sf_step_inv (o : NOp) (ho : sf_Cl o) (s : ℕ → Bool) : sf_stepF o (sf_stepF o s) = s := by
  cases o with
  | x q => funext r; by_cases h : r = q <;> simp [sf_stepF, Function.update, h]
  | cx c t =>
    simp only [sf_Cl] at ho
    funext r; by_cases h : r = t <;> simp [sf_stepF, Function.update, h, ho]
  | and c₁ c₂ t v₁ v₂ =>
    obtain ⟨h1, h2, h3⟩ := ho
    funext r; by_cases h : r = t <;> simp [sf_stepF, Function.update, h, h2, h3]
  | andAdj c₁ c₂ t v₁ v₂ =>
    obtain ⟨h1, h2, h3⟩ := ho
    funext r; by_cases h : r = t <;> simp [sf_stepF, Function.update, h, h2, h3]
  | _ => exact absurd ho id

private theorem sf_adj_Cl (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) : ∀ o ∈ NProg.adj p, sf_Cl o := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨o', h', rfl⟩ := ho
  have := hp o' h'
  cases o' <;> simp_all [NOp.adjOp, sf_Cl]

private theorem sf_adj_runF_aux (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (s : ℕ → Bool) :
    sf_runF (NProg.adj p) (sf_runF p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    have ho := hp o List.mem_cons_self
    rw [sf_adj_cons, sf_runF_cons, sf_runF_append, ih (fun o' h => hp o' (List.mem_cons_of_mem _ h))]
    simp [sf_runF, sf_stepF_adjOp o ho, sf_step_inv o ho]

private theorem sf_adj_runF (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (s : ℕ → Bool) :
    sf_runF (NProg.adj p) (sf_runF p s) = s ∧ sf_runF p (sf_runF (NProg.adj p) s) = s := by
  refine ⟨sf_adj_runF_aux p hp s, ?_⟩
  have := sf_adj_runF_aux (NProg.adj p) (sf_adj_Cl p hp) s
  rwa [sf_adj_adj] at this

private theorem sf_AndF_adj_iff (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (s : ℕ → Bool) :
    sf_AndF (NProg.adj p) (sf_runF p s) ↔ sf_FreshF p s := by
  induction p generalizing s with
  | nil => simp [NProg.adj, sf_FreshF]
  | cons o p ih =>
    have hp' : ∀ o' ∈ p, sf_Cl o' := fun o' h => hp o' (List.mem_cons_of_mem _ h)
    have ho := hp o List.mem_cons_self
    rw [sf_adj_cons, sf_runF_cons, sf_AndF_append, ih hp', sf_adj_runF_aux p hp']
    cases o with
    | and c₁ c₂ t v₁ v₂ =>
      obtain ⟨h1, h2, h3⟩ := ho
      simp only [sf_FreshF, sf_AndF, NOp.adjOp, sf_stepF, and_true]
      rw [and_comm]
      apply and_congr_left
      intro _
      simp only [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h3]
      generalize (decide (s c₁ = v₁) && decide (s c₂ = v₂)) = b
      cases hs : s t <;> cases b <;> simp
    | andAdj c₁ c₂ t v₁ v₂ => simp [sf_AndF, NOp.adjOp, sf_FreshF]
    | x q => simp [sf_AndF, NOp.adjOp, sf_FreshF]
    | cx c t => simp [sf_AndF, NOp.adjOp, sf_FreshF]
    | _ => exact absurd ho id

/-! ## N3: all ops classical-distinct -/

private theorem sf_gq_ne {X Y : List ℕ} (h : ∀ q ∈ X, q ∉ Y) (i j : ℕ) (hi : i < X.length) (hj : j < Y.length) :
    gq X i ≠ gq Y j := fun e => h _ (sf_gq_mem X i hi) (e ▸ sf_gq_mem Y j hj)

private theorem sf_addN_Cl (a b c : List ℕ) (w : ℕ) (ha : a.length = w) (hb : b.length = w)
    (hc : w - 1 ≤ c.length) (hA : a.Nodup) (hB : b.Nodup) (hC : c.Nodup)
    (hAB : ∀ q ∈ a, q ∉ b) (hAC : ∀ q ∈ a, q ∉ c) (hBC : ∀ q ∈ b, q ∉ c) :
    ∀ o ∈ addN a b c, sf_Cl o := by
  have eA := fun i j (hi : i < a.length) (hj : j < a.length) => sf_gq_inj a hA i j hi hj
  have eB := fun i j (hi : i < b.length) (hj : j < b.length) => sf_gq_inj b hB i j hi hj
  have eC := fun i j (hi : i < c.length) (hj : j < c.length) => sf_gq_inj c hC i j hi hj
  have nAB := sf_gq_ne hAB
  have nAC := sf_gq_ne hAC
  have nBC := sf_gq_ne hBC
  have nCA := sf_gq_ne (fun q hq h => hAC q h hq)
  have nCB := sf_gq_ne (fun q hq h => hBC q h hq)
  intro o ho
  unfold addN at ho
  simp only [hb] at ho
  split_ifs at ho with h0 h1
  · simp at ho
  · simp only [List.mem_singleton] at ho; subst ho
    simp only [sf_Cl]; exact nAB 0 0 (by omega) (by omega)
  · simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at ho
    rcases ho with ((((h | ⟨d, hd, h⟩) | h | h) | ⟨d, hd, h⟩) | h | h)
    all_goals first
      | (subst h; simp only [sf_Cl]) | (rcases h with h | h | h | h <;> subst h <;> simp only [sf_Cl])
    all_goals (try refine ⟨?_, ?_, ?_⟩)
    all_goals first
      | exact nAB _ _ (by omega) (by omega) | exact nAC _ _ (by omega) (by omega)
      | exact nBC _ _ (by omega) (by omega)
      | exact nCA _ _ (by omega) (by omega) | exact nCB _ _ (by omega) (by omega)
      | exact fun e => by have := (eC _ _ (by omega) (by omega)).1 e; omega

private theorem sf_gq_ne' {X Y : List ℕ} (h : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b) (i j : ℕ) (hi : i < X.length)
    (hj : j < Y.length) : gq X i ≠ gq Y j := h _ (sf_gq_mem X i hi) _ (sf_gq_mem Y j hj)

private theorem sf_mixer_Cl_gq (X Y gh : List ℕ) (hXY : X.length = Y.length) (hnd : (X ++ Y ++ gh).Nodup)
    (i j : ℕ) (hij : i ≠ j) (hi : i < X.length) (hj : j < X.length) (p : ℕ) (hp : p + 2 < gh.length) :
    ∀ o ∈ mixerN (gq X i) (gq X j) (gq Y i) (gq Y j) (gq gh p) (gq gh (p + 1)) (gq gh (p + 2)),
      sf_Cl o := by
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨hX, hY, hXY'⟩, hG, hXYG⟩ := hnd
  have eX := fun i j (hi : i < X.length) (hj : j < X.length) => sf_gq_inj X hX i j hi hj
  have eY := fun i j (hi : i < Y.length) (hj : j < Y.length) => sf_gq_inj Y hY i j hi hj
  have eG := fun i j (hi : i < gh.length) (hj : j < gh.length) => sf_gq_inj gh hG i j hi hj
  have nXY := sf_gq_ne' hXY'
  have nXG := sf_gq_ne' (fun a ha b hb => hXYG a (List.mem_append_left _ ha) b hb)
  have nYG := sf_gq_ne' (fun a ha b hb => hXYG a (List.mem_append_right _ ha) b hb)
  have hnd7 : [gq X i, gq X j, gq Y i, gq Y j, gq gh p, gq gh (p + 1), gq gh (p + 2)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals first
      | exact nXY _ _ (by omega) (by omega)
      | exact nXG _ _ (by omega) (by omega)
      | exact nYG _ _ (by omega) (by omega)
      | exact fun e => by have := (eX _ _ (by omega) (by omega)).1 e; omega
      | exact fun e => by have := (eY _ _ (by omega) (by omega)).1 e; omega
      | exact fun e => by have := (eG _ _ (by omega) (by omega)).1 e; omega
  intro o ho
  simp only [mixerN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true] at hnd7
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b2, b3, b4, b5, b6⟩, ⟨c3, c4, c5, c6⟩, ⟨d4, d5, d6⟩, ⟨e5, e6⟩, f6⟩ := hnd7
  simp only [or_assoc] at ho
  rcases ho with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only [sf_Cl]; try refine ⟨?_, ?_, ?_⟩) <;>
    first | assumption | exact Ne.symm ‹_›

private theorem sf_treeN_Cl (gh : List ℕ) (f : ℕ) : ∀ (X Y : List ℕ) (off : ℕ), X.length = Y.length →
    (X ++ Y ++ gh).Nodup → off + 3 * (X.length - 1) ≤ gh.length →
    ∀ o ∈ treeN gh f X Y off, sf_Cl o := by
  induction f with
  | zero => intro X Y off _ _ _ o ho; simp [treeN] at ho
  | succ f ih =>
    intro X Y off hXY hnd hoff o ho
    unfold treeN at ho
    split_ifs at ho with h1 h2
    · simp at ho
    · have := sf_mixer_Cl_gq X Y gh hXY hnd 0 1 (by omega) (by omega) (by omega) off (by omega)
      exact this o ho
    · simp only [List.mem_append] at ho
      have hlt : X.length / 2 < X.length := by omega
      have hk : 1 ≤ X.length / 2 := by omega
      rcases ho with (ho | ho) | ho
      · refine ih _ _ _ (by simp [hXY]) ?_ ?_ o ho
        · exact (hnd.sublist (((List.take_sublist _ _).append (List.take_sublist _ _)).append
            (List.Sublist.refl _)))
        · simp only [List.length_take]; omega
      · refine ih _ _ _ (by simp [hXY]) ?_ ?_ o ho
        · exact (hnd.sublist (((List.drop_sublist _ _).append (List.drop_sublist _ _)).append
            (List.Sublist.refl _)))
        · simp only [List.length_drop]; omega
      · rw [← hXY] at ho
        have := sf_mixer_Cl_gq X Y gh hXY hnd (X.length / 2 - 1) (X.length - 1) (by omega) (by omega)
          (by omega) (off + 3 * (X.length - 2)) (by omega)
        exact this o ho

private theorem sf_sqcN_Cl (a b l g : ℕ) (hnd : [a, b, l, g].Nodup) : ∀ o ∈ sqcN a b l g, sf_Cl o := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3⟩, ⟨b2, b3⟩, c3⟩ := hnd
  intro o ho
  simp only [sqcN, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h | h | h | h <;> subst h <;> simp only [sf_Cl] <;>
    trivial

private theorem sf_sqc_Cl_gq (X Y gh : List ℕ) (hnd : (X ++ Y ++ gh).Nodup)
    (i : ℕ) (hi : i < X.length) (hiY : i < Y.length) (p : ℕ) (hp : p + 1 < gh.length) :
    ∀ o ∈ sqcN (gq X i) (gq Y i) (gq gh p) (gq gh (p + 1)), sf_Cl o := by
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨hX, hY, hXY'⟩, hG, hXYG⟩ := hnd
  have eG := fun i j (hi : i < gh.length) (hj : j < gh.length) => sf_gq_inj gh hG i j hi hj
  have nXY := sf_gq_ne' hXY'
  have nXG := sf_gq_ne' (fun a ha b hb => hXYG a (List.mem_append_left _ ha) b hb)
  have nYG := sf_gq_ne' (fun a ha b hb => hXYG a (List.mem_append_right _ ha) b hb)
  apply sf_sqcN_Cl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals first
    | exact nXY _ _ (by omega) (by omega) | exact nXG _ _ (by omega) (by omega)
    | exact nYG _ _ (by omega) (by omega)
    | exact fun e => by have := (eG _ _ (by omega) (by omega)).1 e; omega

private theorem sf_greaterN_Cl (a b gh : List ℕ) (tgt : ℕ) (hab : a.length = b.length) (h1 : 1 ≤ a.length)
    (hgh : gh.length = 3 * a.length - 1) (hnd : (a ++ b ++ gh ++ [tgt]).Nodup) :
    ∀ o ∈ greaterN a b tgt gh, sf_Cl o := by
  have hnd0 : (a ++ b ++ gh).Nodup := hnd.sublist (List.sublist_append_left _ _)
  have hnd' : (a.reverse ++ b.reverse ++ gh).Nodup :=
    (((List.reverse_perm a).append (List.reverse_perm b)).append (List.Perm.refl gh)).nodup_iff.2 hnd0
  have htg : ∀ q ∈ gh, q ≠ tgt := by
    intro q hq e
    rw [List.nodup_append] at hnd
    exact hnd.2.2 q (by simp [hq]) tgt (by simp) e
  have hfwd : ∀ o ∈ treeN gh a.length a.reverse b.reverse 0 ++
      sqcN (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1)) (gq gh (3 * (a.length - 1)))
        (gq gh (3 * (a.length - 1) + 1)), sf_Cl o := by
    intro o ho
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · exact sf_treeN_Cl gh _ _ _ 0 (by simp [hab]) hnd' (by simp; omega) o ho
    · refine sf_sqc_Cl_gq a.reverse b.reverse gh hnd' _ (by simp; omega) (by simp [← hab]; omega) _
        (by omega) o ho
  intro o ho
  unfold greaterN at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  simp only [or_assoc] at ho
  rcases ho with ho | ho | ho | ho | ho | ho
  · exact hfwd o (List.mem_append.2 (Or.inl ho))
  · exact hfwd o (List.mem_append.2 (Or.inr ho))
  · subst ho; trivial
  · subst ho; exact htg _ (sf_gq_mem gh _ (by omega))
  · exact sf_adj_Cl _ hfwd o ho
  · subst ho; trivial

/-! ## Freshness and little-endian values -/

private theorem sf_FreshF_append (p q : NProg) (s : ℕ → Bool) :
    sf_FreshF (p ++ q) s ↔ sf_FreshF p s ∧ sf_FreshF q (sf_runF p s) := by
  induction p generalizing s with
  | nil => simp [sf_FreshF]
  | cons o p ih =>
    simp only [List.cons_append, sf_FreshF, ih, sf_runF_cons]
    tauto

private theorem sf_FreshF_noAnd (p : NProg) (s : ℕ → Bool)
    (h : ∀ o ∈ p, ∀ c₁ c₂ t v₁ v₂, o ≠ .and c₁ c₂ t v₁ v₂) : sf_FreshF p s := by
  induction p generalizing s with
  | nil => trivial
  | cons o p ih =>
    refine ⟨?_, ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))⟩
    cases o with
    | and c₁ c₂ t v₁ v₂ => exact absurd rfl (h _ List.mem_cons_self c₁ c₂ t v₁ v₂)
    | _ => trivial

private theorem sf_gq_take (c : List ℕ) (k i : ℕ) (h : i < k) : gq (c.take k) i = gq c i := by
  simp [gq, List.getD_eq_getElem?_getD, h]

private theorem sf_lv_cons (s : ℕ → Bool) (q : ℕ) (l : List ℕ) :
    sf_lv s (q :: l) = (s q).toNat + 2 * sf_lv s l := rfl

private theorem sf_lv_lt (s : ℕ → Bool) (l : List ℕ) : sf_lv s l < 2 ^ l.length := by
  induction l with
  | nil => simp [sf_lv]
  | cons q l ih =>
    rw [sf_lv_cons, List.length_cons, Nat.pow_succ]
    cases s q <;> simp <;> omega

private theorem sf_lv_testBit (s : ℕ → Bool) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    (sf_lv s l).testBit i = s (gq l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons q l ih =>
    rw [sf_lv_cons]
    cases i with
    | zero => cases h : s q <;> simp [h, Nat.testBit_zero, gq]
    | succ i =>
      rw [Nat.testBit_succ]
      have : ((s q).toNat + 2 * sf_lv s l) / 2 = sf_lv s l := by
        cases s q <;> simp
        omega
      rw [this, ih i (by simpa using hi)]
      simp [gq]

private theorem sf_lv_congr (s s' : ℕ → Bool) (l : List ℕ) (h : ∀ q ∈ l, s q = s' q) : sf_lv s l = sf_lv s' l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [sf_lv_cons, sf_lv_cons, h q List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sf_lv_ext (s : ℕ → Bool) (l : List ℕ) (v : ℕ) (hv : v < 2 ^ l.length)
    (h : ∀ i < l.length, s (gq l i) = v.testBit i) : sf_lv s l = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < l.length
  · rw [sf_lv_testBit s l i hi, h i hi]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (sf_lv_lt s l) (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## N8, N9 -/

private theorem sf_addN_take (a b c : List ℕ) : addN a b c = addN a b (c.take (b.length - 1)) := by
  unfold addN
  by_cases h0 : b.length = 0
  · simp [h0]
  by_cases h1 : b.length = 1
  · simp [h1]
  simp only [h0, h1, ite_false]
  have e : ∀ i, i + 1 < b.length → gq (c.take (b.length - 1)) i = gq c i := fun i hi => sf_gq_take c _ i (by omega)
  have e' : ∀ i, i + 2 < b.length + 1 → i < b.length - 1 := fun i hi => by omega
  rw [e 0 (by omega), e (b.length - 2) (by omega)]
  have hF : ∀ (f g : ℕ → NProg), (∀ d ∈ List.range (b.length - 2), f d = g d) →
      (List.range (b.length - 2)).flatMap f = (List.range (b.length - 2)).flatMap g :=
    fun f g h => List.flatMap_congr h
  have hG : ∀ (f g : ℕ → NProg), (∀ d ∈ (List.range (b.length - 2)).reverse, f d = g d) →
      (List.range (b.length - 2)).reverse.flatMap f = (List.range (b.length - 2)).reverse.flatMap g :=
    fun f g h => List.flatMap_congr h
  rw [hF (fun d' => [NOp.cx (gq (c.take (b.length - 1)) (d' + 1 - 1)) (gq a (d' + 1)),
            NOp.cx (gq (c.take (b.length - 1)) (d' + 1 - 1)) (gq b (d' + 1)),
            NOp.and (gq a (d' + 1)) (gq b (d' + 1)) (gq (c.take (b.length - 1)) (d' + 1)) true true,
            NOp.cx (gq (c.take (b.length - 1)) (d' + 1 - 1)) (gq (c.take (b.length - 1)) (d' + 1))])
        (fun d' => [NOp.cx (gq c (d' + 1 - 1)) (gq a (d' + 1)), NOp.cx (gq c (d' + 1 - 1)) (gq b (d' + 1)),
            NOp.and (gq a (d' + 1)) (gq b (d' + 1)) (gq c (d' + 1)) true true,
            NOp.cx (gq c (d' + 1 - 1)) (gq c (d' + 1))]) ?_]
  · rw [hG (fun d' => [NOp.cx (gq (c.take (b.length - 1)) (d' + 1 - 1)) (gq (c.take (b.length - 1)) (d' + 1)),
          NOp.andAdj (gq a (d' + 1)) (gq b (d' + 1)) (gq (c.take (b.length - 1)) (d' + 1)) true true,
          NOp.cx (gq (c.take (b.length - 1)) (d' + 1 - 1)) (gq a (d' + 1)), NOp.cx (gq a (d' + 1)) (gq b (d' + 1))])
        (fun d' => [NOp.cx (gq c (d' + 1 - 1)) (gq c (d' + 1)), NOp.andAdj (gq a (d' + 1)) (gq b (d' + 1)) (gq c (d' + 1)) true true,
        NOp.cx (gq c (d' + 1 - 1)) (gq a (d' + 1)), NOp.cx (gq a (d' + 1)) (gq b (d' + 1))]) ?_]
    intro d hd
    have := List.mem_range.1 (List.mem_reverse.1 hd)
    rw [e (d + 1) (by omega), e (d + 1 - 1) (by omega)]
  · intro d hd
    have := List.mem_range.1 hd
    rw [e (d + 1) (by omega), e (d + 1 - 1) (by omega)]

private theorem sf_FreshF_flatMap_range_succ (f : ℕ → NProg) (n : ℕ) (s : ℕ → Bool) :
    sf_FreshF ((List.range (n + 1)).flatMap f) s ↔
      sf_FreshF ((List.range n).flatMap f) s ∧ sf_FreshF (f n) (sf_runF ((List.range n).flatMap f) s) := by
  rw [List.range_succ, List.flatMap_append, sf_FreshF_append]; simp

section AddFresh

variable {A B C : ℕ → ℕ} (hA : Function.Injective A) (hB : Function.Injective B)
  (hC : Function.Injective C) (hAB : ∀ i j, A i ≠ B j) (hAC : ∀ i j, A i ≠ C j) (hBC : ∀ i j, B i ≠ C j)
include hA hB hC hAB hAC hBC

private theorem sf_add_fresh (s : ℕ → Bool) (m : ℕ) (hs : ∀ d ≤ m, s (C d) = false) :
    sf_FreshF (sf_add_P A B C m) s := by
  have hfl : ∀ k ≤ m, sf_FreshF ((List.range k).flatMap (sf_add_fwd A B C))
      (sf_runF [NOp.and (A 0) (B 0) (C 0) true true] s) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ih =>
      intro hk
      rw [sf_FreshF_flatMap_range_succ]
      refine ⟨ih (by omega), ?_⟩
      have h := (sf_add_fwd_loop hA hB hC hAB hAC hBC s m hs k (by omega)).2.2.1 (k + 1)
      rw [ite_eq_right (by omega), hs (k + 1) hk] at h
      generalize sf_runF ((List.range k).flatMap (sf_add_fwd A B C)) _ = t at h ⊢
      have h1 : C (k + 1) ≠ B (k + 1) := fun e => hBC _ _ e.symm
      have h2 : C (k + 1) ≠ A (k + 1) := fun e => hAC _ _ e.symm
      simp [sf_FreshF, sf_add_fwd, Function.update_apply, h1, h2, h]
  unfold sf_add_P
  simp only [sf_FreshF_append]
  refine ⟨⟨⟨⟨?_, hfl m le_rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [sf_FreshF, hs 0 (Nat.zero_le _)]
  · apply sf_FreshF_noAnd; intro o ho; simp at ho; rcases ho with h | h <;> subst h <;> simp
  · apply sf_FreshF_noAnd
    intro o ho
    simp only [List.mem_flatMap, sf_add_bwd, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨_, _, h | h | h | h⟩ := ho <;> subst h <;> simp
  · apply sf_FreshF_noAnd; intro o ho; simp at ho; rcases ho with h | h <;> subst h <;> simp

end AddFresh

private theorem sf_addN_core (a b c : List ℕ) (w : ℕ) (hw : 1 ≤ w) (ha : a.length = w) (hb : b.length = w)
    (hc : w - 1 ≤ c.length) (hnd : (a ++ b ++ c).Nodup) (s : ℕ → Bool)
    (hclean : ∀ i < w - 1, s (gq c i) = false) :
    sf_lv (sf_runF (addN a b c) s) b = (sf_lv s a + sf_lv s b) % 2 ^ w ∧
      (∀ q, q ∉ b → sf_runF (addN a b c) s q = s q) ∧ sf_AndF (addN a b c) s ∧
      sf_FreshF (addN a b c) s ∧ (∀ o ∈ addN a b c, sf_Cl o) := by
  rcases Nat.lt_or_ge w 2 with hw2 | hw2
  · have hw1 : w = 1 := by omega
    subst hw1
    obtain ⟨a0, rfl⟩ := List.length_eq_one_iff.1 ha
    obtain ⟨b0, rfl⟩ := List.length_eq_one_iff.1 hb
    have hne : a0 ≠ b0 := by
      rw [List.nodup_append, List.nodup_append] at hnd
      exact hnd.1.2.2 a0 (by simp) b0 (by simp)
    have hadd : addN [a0] [b0] c = [NOp.cx a0 b0] := by simp [addN, gq]
    rw [hadd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_lv]
      simp [Function.update_apply]
      cases s a0 <;> cases s b0 <;> simp
    · intro q hq
      simp at hq
      simp [hq]
    · simp [sf_AndF]
    · simp [sf_FreshF]
    · intro o ho; simp at ho; subst ho; exact hne
  · obtain ⟨m, rfl⟩ : ∃ m, w = m + 2 := ⟨w - 2, by omega⟩
    have e : addN a b c = addN a b (c.take (m + 1)) := by
      rw [sf_addN_take a b c, hb]; rfl
    rw [e]
    set c' := c.take (m + 1) with hc'
    have hcl : c'.length = m + 1 := by simp [hc']; omega
    have hnd' : (a ++ b ++ c').Nodup :=
      hnd.sublist (List.Sublist.append (List.Sublist.refl _) (List.take_sublist _ _))
    have hcc : ∀ i < m + 1, gq c' i = gq c i := fun i hi => sf_gq_take c _ i hi
    have main : ∀ F, (∀ q ∈ a ++ b ++ c', q < F) →
        sf_lv (sf_runF (addN a b c') s) b = (sf_lv s a + sf_lv s b) % 2 ^ (m + 2) ∧
        (∀ q, q < F → q ∉ b → sf_runF (addN a b c') s q = s q) ∧ sf_AndF (addN a b c') s ∧
        sf_FreshF (addN a b c') s ∧ (∀ o ∈ addN a b c', sf_Cl o) := by
      intro F hF
      have hFa : ∀ q ∈ a, q < F := fun q hq => hF q (by simp [hq])
      have hFb : ∀ q ∈ b, q < F := fun q hq => hF q (by simp [hq])
      have hFc : ∀ q ∈ c', q < F := fun q hq => hF q (by simp [hq])
      have hnd2 := hnd'
      rw [List.nodup_append, List.nodup_append] at hnd2
      obtain ⟨⟨hna, hnb, hdab⟩, hnc, hdabc⟩ := hnd2
      have hdac : ∀ u ∈ a, ∀ v ∈ c', u ≠ v := fun u hu v hv => hdabc u (List.mem_append_left _ hu) v hv
      have hdbc : ∀ u ∈ b, ∀ v ∈ c', u ≠ v := fun u hu v hv => hdabc u (List.mem_append_right _ hu) v hv
      have iA := sf_add_ext_inj a hna F 0 hFa
      have iB := sf_add_ext_inj b hnb F 1 hFb
      have iC := sf_add_ext_inj c' hnc F 2 hFc
      have dAB := sf_add_ext_ne a b F 0 1 (by decide) (by decide) (by decide) hFa hFb hdab
      have dAC := sf_add_ext_ne a c' F 0 2 (by decide) (by decide) (by decide) hFa hFc hdac
      have dBC := sf_add_ext_ne b c' F 1 2 (by decide) (by decide) (by decide) hFb hFc hdbc
      rw [sf_add_addN_eq a b c' m F ha hb hcl]
      have hs : ∀ d ≤ m, s (sf_add_ext c' F 2 d) = false := fun d hd => by
        rw [sf_add_ext_of_lt _ _ _ _ (by omega), hcc d (by omega)]
        exact hclean d (by omega)
      obtain ⟨hmain, hand⟩ := sf_add_main iA iB iC dAB dAC dBC s m hs
      obtain ⟨mA, mB, mC, mO⟩ := hmain
      refine ⟨?_, ?_, hand, sf_add_fresh iA iB iC dAB dAC dBC s m hs,
        sf_add_Cl iA iB iC dAB dAC dBC m⟩
      · apply sf_lv_ext _ _ _ (by rw [hb]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
        intro i hi
        rw [hb] at hi
        have hcr := sf_add_cr_eq s (sf_add_ext a F 0) (sf_add_ext b F 1) (sf_lv s a) (sf_lv s b) (m + 2)
          (fun i hi => by
            rw [sf_add_ext_of_lt _ _ _ _ (by omega), sf_lv_testBit _ _ _ (by omega)])
          (fun i hi => by
            rw [sf_add_ext_of_lt _ _ _ _ (by omega), sf_lv_testBit _ _ _ (by omega)])
        have := mB i
        rw [sf_add_ext_of_lt b F 1 i (by omega)] at this
        rw [this, ite_eq_left (by omega), Nat.testBit_mod_two_pow, sf_add_testBit, hcr _ (by omega),
          sf_lv_testBit _ _ _ (by omega), sf_lv_testBit _ _ _ (by omega)]
        rw [sf_add_ext_of_lt a F 0 i (by omega)]
        simp [hi]
      · intro q hqF hqb
        by_cases hqa : q ∈ a
        · have : q = sf_add_ext a F 0 (a.idxOf q) := by
            rw [sf_add_ext_of_lt _ _ _ _ (by rw [ha]; have := List.idxOf_lt_length_of_mem hqa; omega),
              sf_gq_idxOf _ _ hqa]
          rw [this]; exact mA _
        by_cases hqc : q ∈ c'
        · have : q = sf_add_ext c' F 2 (c'.idxOf q) := by
            rw [sf_add_ext_of_lt _ _ _ _ (List.idxOf_lt_length_of_mem hqc), sf_gq_idxOf _ _ hqc]
          rw [this]; exact mC _
        apply mO
        · intro i hi; unfold sf_add_ext at hi
          split_ifs at hi with h1
          · exact hqa (hi ▸ sf_gq_mem _ _ h1)
          · omega
        · intro i hi; unfold sf_add_ext at hi
          split_ifs at hi with h1
          · exact hqb (hi ▸ sf_gq_mem _ _ h1)
          · omega
        · intro i hi; unfold sf_add_ext at hi
          split_ifs at hi with h1
          · exact hqc (hi ▸ sf_gq_mem _ _ h1)
          · omega
    obtain ⟨F0, hF0⟩ : ∃ F, ∀ q ∈ a ++ b ++ c', q < F :=
      ⟨_, fun q hq => Nat.lt_succ_of_le (List.le_sum_of_mem hq)⟩
    obtain ⟨h1, -, h3, h4, h5⟩ := main F0 hF0
    refine ⟨h1, fun q hq => ?_, h3, h4, h5⟩
    have := (main (max F0 (q + 1)) (fun x hx => lt_of_lt_of_le (hF0 x hx) (le_max_left _ _))).2.1 q
      (lt_of_lt_of_le (Nat.lt_succ_self q) (le_max_right _ _)) hq
    exact this

private theorem sf_addN_runF (a b c : List ℕ) (w : ℕ) (hw : 1 ≤ w) (ha : a.length = w) (hb : b.length = w)
    (hc : w - 1 ≤ c.length) (hnd : (a ++ b ++ c).Nodup) (s : ℕ → Bool)
    (hclean : ∀ i < w - 1, s (gq c i) = false) :
    sf_lv (sf_runF (addN a b c) s) b = (sf_lv s a + sf_lv s b) % 2 ^ w ∧
      (∀ q, q ∉ b → sf_runF (addN a b c) s q = s q) ∧ sf_AndF (addN a b c) s := by
  obtain ⟨h1, h2, h3, -⟩ := sf_addN_core a b c w hw ha hb hc hnd s hclean
  exact ⟨h1, h2, h3⟩

private theorem sf_modarith (x y N : ℕ) (hx : x < N) (hy : y < N) : (x + (y + N - x) % N) % N = y := by
  rcases le_or_gt x y with h | h
  · have : (y + N - x) % N = y - x := by
      rw [show y + N - x = (y - x) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, show x + (y - x) = y by omega, Nat.mod_eq_of_lt hy]
  · have : (y + N - x) % N = y + N - x := Nat.mod_eq_of_lt (by omega)
    rw [this, show x + (y + N - x) = y + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private theorem sf_subN_runF (a b c : List ℕ) (w : ℕ) (hw : 1 ≤ w) (ha : a.length = w) (hb : b.length = w)
    (hc : w - 1 ≤ c.length) (hnd : (a ++ b ++ c).Nodup) (s : ℕ → Bool)
    (hclean : ∀ i < w - 1, s (gq c i) = false) :
    ((sf_lv (sf_runF (NProg.adj (addN a b c)) s) b : ℕ) : ℤ) =
        ((sf_lv s b : ℤ) - (sf_lv s a : ℤ)) % 2 ^ w ∧
      (∀ q, q ∉ b → sf_runF (NProg.adj (addN a b c)) s q = s q) ∧
      sf_AndF (NProg.adj (addN a b c)) s := by
  have hnd2 := hnd
  rw [List.nodup_append, List.nodup_append] at hnd2
  obtain ⟨⟨hna, hnb, hdab⟩, hnc, hdabc⟩ := hnd2
  have hlb : sf_lv s b < 2 ^ w := hb ▸ sf_lv_lt s b
  have hla : sf_lv s a < 2 ^ w := ha ▸ sf_lv_lt s a
  set v := (sf_lv s b + 2 ^ w - sf_lv s a) % 2 ^ w with hv
  have hvlt : v < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  set s' : ℕ → Bool := fun q => if q ∈ b then v.testBit (b.idxOf q) else s q with hs'
  have hs'b : ∀ i < w, s' (gq b i) = v.testBit i := by
    intro i hi
    have hm : gq b i ∈ b := sf_gq_mem b i (by omega)
    have : b.idxOf (gq b i) = i := by
      have h1 := sf_gq_idxOf b _ hm
      exact (sf_gq_inj b hnb _ _ (List.idxOf_lt_length_of_mem hm) (by omega)).1 h1
    show (if gq b i ∈ b then v.testBit (b.idxOf (gq b i)) else s (gq b i)) = _
    rw [ite_eq_left hm, this]
  have hs'o : ∀ q, q ∉ b → s' q = s q := fun q hq => by simp [hs', hq]
  have hlvb : sf_lv s' b = v := sf_lv_ext s' b v (by rw [hb]; exact hvlt) (fun i hi => hs'b i (by omega))
  have hlva : sf_lv s' a = sf_lv s a := sf_lv_congr _ _ _ (fun q hq => hs'o q (fun h => hdab q hq q h rfl))
  have hcl' : ∀ i < w - 1, s' (gq c i) = false := fun i hi => by
    have hm : gq c i ∈ c := sf_gq_mem c i (by omega)
    rw [hs'o _ (fun h => hdabc _ (List.mem_append_right _ h) _ hm rfl)]
    exact hclean i hi
  obtain ⟨c1, c2, c3, c4, c5⟩ := sf_addN_core a b c w hw ha hb hc hnd s' hcl'
  have hlv : sf_lv (sf_runF (addN a b c) s') b = sf_lv s b := by
    rw [c1, hlva, hlvb, hv]; exact sf_modarith _ _ _ hla hlb
  have hP : sf_runF (addN a b c) s' = s := by
    funext q
    by_cases hq : q ∈ b
    · have hi := List.idxOf_lt_length_of_mem hq
      have key : sf_runF (addN a b c) s' (gq b (b.idxOf q)) = s (gq b (b.idxOf q)) := by
        rw [← sf_lv_testBit (sf_runF (addN a b c) s') b _ hi, hlv, sf_lv_testBit s b _ hi]
      rwa [sf_gq_idxOf b q hq] at key
    · rw [c2 q hq, hs'o q hq]
  have hadj := sf_adj_runF (addN a b c) c5 s'
  have hA : sf_runF (NProg.adj (addN a b c)) s = s' := by
    conv_lhs => rw [← hP]
    exact hadj.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, hlvb, hv]
    have hN : (0 : ℤ) < 2 ^ w := by positivity
    push_cast [Nat.cast_sub (show sf_lv s a ≤ sf_lv s b + 2 ^ w by omega)]
    rw [show ((sf_lv s b : ℤ) + 2 ^ w - sf_lv s a) = ((sf_lv s b : ℤ) - sf_lv s a) + 2 ^ w * 1 by ring,
      Int.add_mul_emod_self_left]
  · intro q hq; rw [hA, hs'o q hq]
  · have := (sf_AndF_adj_iff (addN a b c) c5 s').2 c4
    rwa [hP] at this

/-! ## N10 -/

private theorem sf_operandN_aux (m e w : ℕ) (work pd : List ℕ) (hw : work.length = m)
    (hpd : w ≤ pd.length) (hig : e ≤ w) (hnd : (work ++ pd).Nodup) (s : ℕ → Bool)
    (hclean : ∀ q ∈ pd, s q = false) :
    let L := (List.range w).map fun j =>
      if e - m ≤ j ∧ j < e - m + min m e then gq work (m - min m e + (j - (e - m))) else gq pd j
    L.length = w ∧ L.Nodup ∧ (∀ q ∈ L, q ∈ work ++ pd) ∧
      sf_lv s L = sf_lv s work * 2 ^ e / 2 ^ m ∧
      sf_lv s L ≤ (if m ≤ e then (2 ^ m - 1) * 2 ^ (e - m) else (2 ^ m - 1) / 2 ^ (m - e)) := by
  intro L
  have hnd2 := hnd
  rw [List.nodup_append] at hnd2
  obtain ⟨hnw, hnp, hdis⟩ := hnd2
  have htlt : sf_lv s work < 2 ^ m := hw ▸ sf_lv_lt s work
  generalize ht : sf_lv s work = t at htlt
  have hlen : L.length = w := by simp [L]
  have hgq : ∀ j < w, gq L j =
      if e - m ≤ j ∧ j < e - m + min m e then gq work (m - min m e + (j - (e - m))) else gq pd j := by
    intro j hj
    simp [L, gq, hj]
  have hwin : ∀ j, (e - m ≤ j ∧ j < e - m + min m e) → m - min m e + (j - (e - m)) < m := by
    intro j hj; omega
  have hvlt : t * 2 ^ e / 2 ^ m < 2 ^ e := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc t * 2 ^ e < 2 ^ m * 2 ^ e := Nat.mul_lt_mul_of_pos_right htlt (Nat.two_pow_pos _)
      _ = 2 ^ e * 2 ^ m := Nat.mul_comm _ _
  have hge : e ≥ m → t * 2 ^ e / 2 ^ m = t * 2 ^ (e - m) := fun hem => by
    rw [show 2 ^ e = 2 ^ m * 2 ^ (e - m) by rw [← Nat.pow_add]; congr 1; omega,
      ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hlt : e < m → t * 2 ^ e / 2 ^ m = t / 2 ^ (m - e) := fun hem => by
    rw [show 2 ^ m = 2 ^ e * 2 ^ (m - e) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_comm t, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  have hv : sf_lv s L = t * 2 ^ e / 2 ^ m := by
    apply sf_lv_ext _ _ _ (by rw [hlen]; exact lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by norm_num) hig))
    intro j hj
    rw [hlen] at hj
    rw [hgq j hj]
    have hzero : ∀ j, j ≥ e → (t * 2 ^ e / 2 ^ m).testBit j = false := fun j hj =>
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by norm_num) hj))
    by_cases hc : e - m ≤ j ∧ j < e - m + min m e
    · rw [ite_eq_left hc]
      have hb := sf_lv_testBit s work (m - min m e + (j - (e - m))) (by rw [hw]; exact hwin j hc)
      rw [← hb, ht]
      rcases lt_or_ge e m with hem | hem
      · rw [hlt hem, Nat.testBit_div_two_pow]
        congr 1; omega
      · rw [hge hem, Nat.testBit_mul_two_pow]
        have : (e - m ≤ j) := hc.1
        simp only [this, decide_true, Bool.true_and]
        congr 1; omega
    · rw [ite_eq_right hc, hclean _ (sf_gq_mem _ _ (by omega))]
      symm
      rcases lt_or_ge j e with hje | hje
      · rcases lt_or_ge e m with hem | hem
        · exfalso; apply hc; omega
        · rw [hge hem, Nat.testBit_mul_two_pow]
          have : ¬ (e - m ≤ j) := fun h => hc ⟨h, by omega⟩
          simp [this]
      · exact hzero j hje
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range)
    intro j1 h1 j2 h2 h
    have h1' := List.mem_range.1 h1
    have h2' := List.mem_range.1 h2
    split_ifs at h with c1 c2 c2
    · have := (sf_gq_inj work hnw _ _ (by rw [hw]; exact hwin j1 c1) (by rw [hw]; exact hwin j2 c2)).1 h
      omega
    · exact absurd h (hdis _ (sf_gq_mem _ _ (by rw [hw]; exact hwin j1 c1)) _ (sf_gq_mem _ _ (by omega)))
    · exact absurd h.symm (hdis _ (sf_gq_mem _ _ (by rw [hw]; exact hwin j2 c2)) _ (sf_gq_mem _ _ (by omega)))
    · exact (sf_gq_inj pd hnp _ _ (by omega) (by omega)).1 h
  · intro q hq
    rw [List.mem_map] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hj' := List.mem_range.1 hj
    split_ifs with c1
    · exact List.mem_append_left _ (sf_gq_mem _ _ (by rw [hw]; exact hwin j c1))
    · exact List.mem_append_right _ (sf_gq_mem _ _ (by omega))
  · exact hv
  · rw [hv]
    have htle : t ≤ 2 ^ m - 1 := by omega
    split_ifs with hme
    · rw [hge hme]; exact Nat.mul_le_mul_right _ htle
    · rw [hlt (by omega)]; exact Nat.div_le_div_right htle

private theorem sf_operandN (m g : ℕ) (work pd : List ℕ) (r : U4Row) (hw : work.length = m)
    (hpd : r.w ≤ pd.length) (hig : r.i + g ≤ r.w) (hnd : (work ++ pd).Nodup) (s : ℕ → Bool)
    (hclean : ∀ q ∈ pd, s q = false) :
    (operandN m g work pd r).length = r.w ∧ (operandN m g work pd r).Nodup ∧
      (∀ q ∈ operandN m g work pd r, q ∈ work ++ pd) ∧
      sf_lv s (operandN m g work pd r) = sf_lv s work * 2 ^ (r.i + g) / 2 ^ m ∧
      sf_lv s (operandN m g work pd r) ≤ rowBound m g r.i := by
  have := sf_operandN_aux m (r.i + g) r.w work pd hw hpd hig hnd s hclean
  simpa only [operandN, rowBound] using this

/-! ## Sign extension -/

private theorem sf_lv_nil (s : ℕ → Bool) : sf_lv s [] = 0 := rfl

private theorem sf_lv_zero (s : ℕ → Bool) (l : List ℕ) (h : ∀ q ∈ l, s q = false) : sf_lv s l = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [sf_lv_cons, h q List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

private theorem sf_ext_run (acc : List ℕ) (hnd : acc.Nodup) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ acc.length) (s : ℕ → Bool) (q : ℕ) :
    sf_runF (extendN acc a b) s q =
      (s q ^^ (s (gq acc (a - 1)) && decide (q ∈ (List.range (b - a)).map (fun t => gq acc (a + t))))) := by
  have h0 : a ≠ 0 := by omega
  unfold extendN
  rw [ite_eq_right h0]
  have := sf_u3_runF_mapcx (gq acc (a - 1)) (fun t => gq acc (a + t)) (List.range (b - a)) ?_ ?_ s q
  · simpa using this
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro x y hx hy hxy
    rw [List.mem_range] at hx hy
    simp only [ne_eq]
    rw [sf_gq_inj acc hnd _ _ (by omega) (by omega)]; omega
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro t ht h
    rw [sf_gq_inj acc hnd _ _ (by omega) (by omega)] at h; omega

private theorem sf_ext_mem (acc : List ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ acc.length) (ha : 1 ≤ a) :
    ∀ q ∈ (extendN acc a b).flatMap NOp.qubits, q ∈ acc := by
  intro q hq
  unfold extendN at hq
  rw [ite_eq_right (by omega)] at hq
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hq
  obtain ⟨o, ⟨t, ht, rfl⟩, hq⟩ := hq
  simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact sf_gq_mem _ _ (by omega)
  · exact sf_gq_mem _ _ (by omega)

private theorem sf_ext_ext (acc : List ℕ) (hnd : acc.Nodup) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ acc.length) (s : ℕ → Bool) :
    sf_runF (extendN acc a b) (sf_runF (extendN acc a b) s) = s := by
  funext q
  rw [sf_ext_run acc hnd a b ha hab hb, sf_ext_run acc hnd a b ha hab hb]
  have hc : gq acc (a - 1) ∉ (List.range (b - a)).map (fun t => gq acc (a + t)) := by
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro t ht h
    rw [sf_gq_inj acc hnd _ _ (by omega) (by omega)] at h; omega
  rw [sf_ext_run acc hnd a b ha hab hb s (gq acc (a - 1))]
  simp only [hc, decide_false, Bool.and_false, Bool.xor_false]
  cases s q <;> cases (s (gq acc (a - 1))) <;> simp

private theorem sf_mod_toNat_neg (w x : ℕ) (hx : x + 1 ≤ 2 ^ w) :
    ((-((x : ℤ) + 1)) % 2 ^ w).toNat = 2 ^ w - (x + 1) := by
  have h1 : ((x : ℤ) + 1) ≤ 2 ^ w := by exact_mod_cast hx
  have h2 : (-((x : ℤ) + 1)) % 2 ^ w = (-((x : ℤ) + 1) + 2 ^ w) := by
    rw [← Int.add_emod_right]
    apply Int.emod_eq_of_lt <;> omega
  rw [h2]
  have : ((2 : ℤ) ^ w) = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
  rw [this]; omega

private theorem sf_mod_toNat_nonneg (w x : ℕ) (hx : x < 2 ^ w) : (((x : ℤ)) % 2 ^ w).toNat = x := by
  have h1 : (x : ℤ) < 2 ^ w := by exact_mod_cast hx
  rw [Int.emod_eq_of_lt (by omega) h1]; simp

private theorem sf_signext (wl wc : ℕ) (S : ℤ) (hl : 1 ≤ wl) (hlc : wl ≤ wc)
    (hlo : -(2 : ℤ) ^ (wl - 1) ≤ S) (hhi : S < 2 ^ (wl - 1)) (i : ℕ) (hi : i < wc) :
    ((S % 2 ^ wc).toNat).testBit i =
      (if i < wl then ((S % 2 ^ wl).toNat).testBit i else ((S % 2 ^ wl).toNat).testBit (wl - 1)) := by
  have hp : 2 ^ (wl - 1) ≤ 2 ^ wl := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2 ^ wl ≤ 2 ^ wc := Nat.pow_le_pow_right (by norm_num) hlc
  have hp3 : (2 : ℤ) ^ (wl - 1) = ((2 ^ (wl - 1) : ℕ) : ℤ) := by push_cast; rfl
  rcases le_or_gt 0 S with h0 | h0
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hx : x < 2 ^ (wl - 1) := by rw [hp3] at hhi; exact_mod_cast hhi
    rw [sf_mod_toNat_nonneg _ _ (by omega), sf_mod_toNat_nonneg _ _ (by omega)]
    have hx1 : x.testBit (wl - 1) = false := Nat.testBit_lt_two_pow hx
    split_ifs with h
    · rfl
    · rw [hx1]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · obtain ⟨x, hxS⟩ : ∃ x : ℕ, S = -((x : ℤ) + 1) := ⟨(-S - 1).toNat, by omega⟩
    subst hxS
    have hx : x + 1 ≤ 2 ^ (wl - 1) := by
      rw [hp3] at hlo
      have : ((x : ℤ) + 1) ≤ ((2 ^ (wl - 1) : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hx' : x < 2 ^ wl := by omega
    rw [sf_mod_toNat_neg _ _ (by omega), sf_mod_toNat_neg _ _ (by omega)]
    rw [Nat.testBit_two_pow_sub_succ hx', Nat.testBit_two_pow_sub_succ (by omega : x < 2 ^ wc)]
    have hxb : ∀ j, wl - 1 ≤ j → x.testBit j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hj))
    split_ifs with h
    · simp [hi, h]
    · rw [hxb i (by omega), Nat.testBit_two_pow_sub_succ hx', hxb (wl - 1) le_rfl]
      have : wl - 1 < wl := by omega
      simp [hi, this]

/-! ## row plan helpers -/

private theorem sf_blen_spec : ∀ (f x : ℕ), x < 2 ^ f → x < 2 ^ blen f x := by
  intro f
  induction f with
  | zero => intro x hx; simp at hx; subst hx; simp [blen]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [blen]
    · have h1 : x / 2 < 2 ^ f := by rw [pow_succ] at hx; omega
      have h2 := ih (x / 2) h1
      simp only [blen, h0, ite_false]
      rw [pow_add, pow_one]
      omega

private theorem sf_blen_ge (f x k : ℕ) (hx : x < 2 ^ f) (hk : 2 ^ k ≤ x) : k + 1 ≤ blen f x := by
  have h := sf_blen_spec f x hx
  have : 2 ^ k < 2 ^ blen f x := lt_of_le_of_lt hk h
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

private theorem sf_rb_ne (m g i : ℕ) (hv : rowBound m g i ≠ 0) : 1 ≤ i + g ∧ 2 ^ (i + g - 1) ≤ rowBound m g i := by
  unfold rowBound at hv ⊢
  split_ifs at hv ⊢ with h
  · have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hv
      · exact hm
    refine ⟨by omega, ?_⟩
    have h1 : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have : 0 < 2 ^ (m - 1) := by positivity
      omega
    calc 2 ^ (i + g - 1) = 2 ^ (m - 1) * 2 ^ (i + g - m) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  · have ha : 1 ≤ i + g := by
      by_contra hc
      have : i + g = 0 := by omega
      rw [this] at hv
      simp at hv
    refine ⟨ha, ?_⟩
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have : 0 < 2 ^ (m - 1) := by positivity
    have e : i + g - 1 + (m - (i + g)) = m - 1 := by omega
    rw [e]; omega

private theorem sf_rb_lt (m g i : ℕ) : rowBound m g i < 2 ^ (i + g) := by
  unfold rowBound
  split_ifs with h
  · have : 2 ^ (i + g) = 2 ^ m * 2 ^ (i + g - m) := by rw [← pow_add]; congr 1; omega
    rw [this]
    have hp2 : 0 < 2 ^ m := by positivity
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have e : i + g + (m - (i + g)) = m := by omega
    rw [e]; have : 0 < 2 ^ m := by positivity
    omega

private theorem sf_term_le (m g i t : ℕ) (ht : t < 2 ^ m) : t * 2 ^ (i + g) / 2 ^ m ≤ rowBound m g i := by
  unfold rowBound
  split_ifs with h
  · have : 2 ^ (i + g) = 2 ^ m * 2 ^ (i + g - m) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, mul_comm t, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    exact Nat.mul_le_mul_right _ (by omega)
  · have e1 : 2 ^ m = 2 ^ (i + g) * 2 ^ (m - (i + g)) := by rw [← pow_add]; congr 1; omega
    have : t * 2 ^ (i + g) / 2 ^ m = t / 2 ^ (m - (i + g)) := by
      conv_lhs => rw [e1]
      rw [mul_comm t, Nat.mul_div_mul_left _ _ (by positivity)]
    rw [this]
    exact Nat.div_le_div_right (by omega)

private theorem sf_naf_digits : ∀ (k j : ℕ), ∀ p ∈ Shor.Cma.nafFrom j k, p.2 = 1 ∨ p.2 = -1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j p hp
    rw [Shor.Cma.nafFrom] at hp
    split_ifs at hp with h0 h1 h2
    · simp at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · exact ih (k / 2) (by omega) (j + 1) p hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · exact ih ((k + 1) / 2) (by omega) (j + 1) p hp
    · exact ih (k / 2) (by omega) (j + 1) p hp

private theorem sf_naf_sum : ∀ (k j n : ℕ), k ≤ 2 ^ n →
    ((Shor.Cma.nafFrom j k).map (fun p => 2 ^ p.1)).sum + 2 ^ j ≤ 2 ^ (j + n + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j n hk
    rw [Shor.Cma.nafFrom]
    have hj : 2 ^ j ≤ 2 ^ (j + n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    split_ifs with h0 h1 h2
    · simpa using hj
    · rcases n with _ | n
      · have hk1 : k = 1 := by simp at hk; omega
        subst hk1
        simp [Shor.Cma.nafFrom, pow_succ]
        omega
      · have hk' : k / 2 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
        have := ih (k / 2) (by omega) (j + 1) n hk'
        have e : j + 1 + n + 1 = j + (n + 1) + 1 := by omega
        rw [e, pow_succ 2 j] at this
        simp only [List.map_cons, List.sum_cons]
        omega
    · rcases n with _ | n
      · simp at hk; omega
      · have hk' : (k + 1) / 2 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
        have := ih ((k + 1) / 2) (by omega) (j + 1) n hk'
        have e : j + 1 + n + 1 = j + (n + 1) + 1 := by omega
        rw [e, pow_succ 2 j] at this
        simp only [List.map_cons, List.sum_cons]
        omega
    · rcases n with _ | n
      · simp at hk; omega
      · have hk' : k / 2 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
        have := ih (k / 2) (by omega) (j + 1) n hk'
        have e : j + 1 + n + 1 = j + (n + 1) + 1 := by omega
        rw [e, pow_succ 2 j] at this
        omega

private theorem sf_w_step (m g F nlo hi w i : ℕ) (d : ℤ) (hv : rowBound m g i ≠ 0) (hd : d = 1 ∨ d = -1)
    (hfuel : nlo + hi + rowBound m g i < 2 ^ F) :
    let v := rowBound m g i
    let nlo' := if d < 0 then nlo + v else nlo
    let hi' := if 0 < d then hi + v else hi
    let w' := max w (max (1 + blen F hi') (if nlo' = 0 then 1 else 1 + blen F (nlo' - 1)))
    nlo' ≤ 2 ^ (w' - 1) ∧ hi' < 2 ^ (w' - 1) ∧ i + g ≤ w' ∧ 1 ≤ w' ∧ w ≤ w' := by
  intro v nlo' hi' w'
  obtain ⟨hg1, hvlow⟩ := sf_rb_ne m g i hv
  have hnlo : nlo' ≤ nlo + v := by simp only [nlo']; split_ifs <;> omega
  have hhi : hi' ≤ hi + v := by simp only [hi']; split_ifs <;> omega
  have hA : 1 + blen F hi' ≤ w' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB : (if nlo' = 0 then 1 else 1 + blen F (nlo' - 1)) ≤ w' :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hw : w ≤ w' := le_max_left _ _
  have h1 : 1 ≤ w' := by omega
  refine ⟨?_, ?_, ?_, h1, hw⟩
  · by_cases h0 : nlo' = 0
    · rw [h0]; exact Nat.zero_le _
    · rw [ite_eq_right h0] at hB
      have := sf_blen_spec F (nlo' - 1) (by omega)
      have h2 : 2 ^ blen F (nlo' - 1) ≤ 2 ^ (w' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · have := sf_blen_spec F hi' (by omega)
    have h2 : 2 ^ blen F hi' ≤ 2 ^ (w' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rcases hd with rfl | rfl
    · have e : hi' = hi + v := by simp only [hi']; simp
      have := sf_blen_ge F hi' (i + g - 1) (by omega) (by omega)
      omega
    · have e : nlo' = nlo + v := by simp only [nlo']; simp
      have hne : nlo' ≠ 0 := by omega
      rw [ite_eq_right hne] at hB
      by_cases hig : i + g = 1
      · omega
      · have e2 : 2 ^ (i + g - 1) = 2 * 2 ^ (i + g - 2) := by rw [← pow_succ']; congr 1; omega
        have hp : 0 < 2 ^ (i + g - 2) := by positivity
        have := sf_blen_ge F (nlo' - 1) (i + g - 2) (by omega) (by omega)
        omega

private theorem sf_Sk_cons (m g t : ℕ) (r : U4Row) (rs : List U4Row) (k : ℕ) :
    sf_Sk m g t (r :: rs) (k + 1) =
      (if r.pos then (1 : ℤ) else -1) * (((t * 2 ^ (r.i + g)) / 2 ^ m : ℕ) : ℤ) + sf_Sk m g t rs k := by
  simp [sf_Sk]

private theorem sf_plan_inv (m g t F : ℕ) (ht : t < 2 ^ m) : ∀ (ds : List (ℕ × ℤ)) (nlo hi w : ℕ) (S0 : ℤ),
    (∀ p ∈ ds, p.2 = 1 ∨ p.2 = -1) →
    nlo + hi + (ds.map (fun p => rowBound m g p.1)).sum < 2 ^ F →
    nlo ≤ 2 ^ (w - 1) → hi < 2 ^ (w - 1) → -(nlo : ℤ) ≤ S0 → S0 ≤ hi →
    let rows := u4RowPlanFrom m g F ds nlo hi w
    (∀ r ∈ rows, w ≤ r.w ∧ 1 ≤ r.w ∧ r.i + g ≤ r.w) ∧
    (rows.map U4Row.w).Pairwise (· ≤ ·) ∧
    (∀ k < rows.length, -(2 : ℤ) ^ ((rows.getD k ⟨0, true, 0⟩).w - 1) ≤ S0 + sf_Sk m g t rows (k + 1) ∧
        S0 + sf_Sk m g t rows (k + 1) < 2 ^ ((rows.getD k ⟨0, true, 0⟩).w - 1)) ∧
    S0 + sf_Sk m g t rows rows.length =
      S0 + (ds.map fun p => p.2 * (((t * 2 ^ (p.1 + g)) / 2 ^ m : ℕ) : ℤ)).sum := by
  intro ds
  induction ds with
  | nil =>
    intro nlo hi w S0 _ _ _ _ _ _
    simp [u4RowPlanFrom, sf_Sk]
  | cons p ds ih =>
    intro nlo hi w S0 hd hfuel hn hh hlo hhi
    obtain ⟨i, d⟩ := p
    have hd0 : d = 1 ∨ d = -1 := hd (i, d) List.mem_cons_self
    have hdds : ∀ p ∈ ds, p.2 = 1 ∨ p.2 = -1 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons] at hfuel
    have hterm := sf_term_le m g i t ht
    by_cases hv : rowBound m g i = 0
    · have := ih nlo hi w S0 hdds (by rw [hv] at hfuel; omega) hn hh hlo hhi
      have e : u4RowPlanFrom m g F ((i, d) :: ds) nlo hi w = u4RowPlanFrom m g F ds nlo hi w := by
        simp [u4RowPlanFrom, hv]
      simp only [e]
      have ht0 : t * 2 ^ (i + g) / 2 ^ m = 0 := by
        have := hterm; rw [hv] at this; exact Nat.le_zero.1 this
      refine ⟨this.1, this.2.1, this.2.2.1, ?_⟩
      rw [this.2.2.2]
      simp only [List.map_cons, List.sum_cons, ht0, Nat.cast_zero, mul_zero, zero_add]
    · have hws := sf_w_step m g F nlo hi w i d hv hd0 (by omega)
      set nlo' := (if d < 0 then nlo + rowBound m g i else nlo) with hnlo'
      set hi' := (if 0 < d then hi + rowBound m g i else hi) with hhi'
      set w' := max w (max (1 + blen F hi') (if nlo' = 0 then 1 else 1 + blen F (nlo' - 1))) with hw'
      obtain ⟨hn', hh', hig, h1, hw⟩ := hws
      set τ : ℕ := t * 2 ^ (i + g) / 2 ^ m with hτ
      set S1 : ℤ := S0 + d * (τ : ℤ) with hS1
      have hτv : (τ : ℤ) ≤ (rowBound m g i : ℤ) := by exact_mod_cast hterm
      have hτ0 : (0 : ℤ) ≤ τ := by positivity
      have hlo1 : -(nlo' : ℤ) ≤ S1 := by
        rcases hd0 with rfl | rfl
        · have e1 : nlo' = nlo := by simp [hnlo']
          have e2 : S1 = S0 + τ := by simp [hS1]
          rw [e1, e2]; linarith
        · have e1 : nlo' = nlo + rowBound m g i := by simp [hnlo']
          have e2 : S1 = S0 - τ := by simp [hS1]; ring
          rw [e1, e2]; push_cast; linarith
      have hhi1 : S1 ≤ hi' := by
        rcases hd0 with rfl | rfl
        · have e1 : hi' = hi + rowBound m g i := by simp [hhi']
          have e2 : S1 = S0 + τ := by simp [hS1]
          rw [e1, e2]; push_cast; linarith
        · have e1 : hi' = hi := by simp [hhi']
          have e2 : S1 = S0 - τ := by simp [hS1]; ring
          rw [e1, e2]; linarith
      have IH := ih nlo' hi' w' S1 hdds (by
          have : nlo' + hi' ≤ nlo + hi + rowBound m g i := by
            simp only [hnlo', hhi']; split_ifs <;> omega
          omega) hn' hh' hlo1 hhi1
      have e : u4RowPlanFrom m g F ((i, d) :: ds) nlo hi w =
          ⟨i, decide (0 < d), w'⟩ :: u4RowPlanFrom m g F ds nlo' hi' w' := by
        simp [u4RowPlanFrom, hv]
        exact ⟨rfl, rfl⟩
      simp only [e]
      obtain ⟨I1, I2, I3, I4⟩ := IH
      have hsign : (if decide (0 < d) = true then (1 : ℤ) else -1) = d := by
        rcases hd0 with rfl | rfl <;> simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hw, h1, hig⟩
        · obtain ⟨a, b, c⟩ := I1 r hr
          exact ⟨le_trans hw a, b, c⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, I2⟩
        intro b hb
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
        exact (I1 r hr).1
      · intro k hk
        cases k with
        | zero =>
          rw [sf_Sk_cons]
          simp only [List.getD_cons_zero, sf_Sk, List.take_zero, List.map_nil, List.sum_nil, add_zero, hsign]
          have e1 : (nlo' : ℤ) ≤ 2 ^ (w' - 1) := by exact_mod_cast hn'
          have e2 : (hi' : ℤ) < 2 ^ (w' - 1) := by exact_mod_cast hh'
          constructor <;> linarith
        | succ k =>
          have := I3 k (by simpa using hk)
          rw [sf_Sk_cons, List.getD_cons_succ]
          simp only [hsign]
          rw [← add_assoc]
          exact this
      · rw [List.length_cons, sf_Sk_cons, List.map_cons, List.sum_cons]
        simp only [hsign]
        rw [← add_assoc]
        rw [I4]; ring

private theorem sf_rb_sum_le (m g : ℕ) : ∀ (L : List (ℕ × ℤ)),
    (L.map (fun p => rowBound m g p.1)).sum ≤ 2 ^ g * (L.map (fun p => 2 ^ p.1)).sum := by
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := sf_rb_lt m g p.1
    rw [pow_add] at h1
    have : 2 ^ g * (2 ^ p.1 + (L.map (fun p => 2 ^ p.1)).sum) = 2 ^ p.1 * 2 ^ g + 2 ^ g * (L.map (fun p => 2 ^ p.1)).sum := by ring
    rw [this]; omega

private theorem sf_rowplan (n m N g t : ℕ) (hN : N < 2 ^ n) (ht : t < 2 ^ m)
    (hwc : u4Wc n m N g = n + g + 2) :
    let rows := u4RowPlan n m N g
    (∀ j < rows.length, 1 ≤ (rows.getD j ⟨0, true, 0⟩).w ∧
        (rows.getD j ⟨0, true, 0⟩).i + g ≤ (rows.getD j ⟨0, true, 0⟩).w ∧
        (rows.getD j ⟨0, true, 0⟩).w ≤ n + g + 2) ∧
      (∀ j, j + 1 < rows.length → (rows.getD j ⟨0, true, 0⟩).w ≤ (rows.getD (j + 1) ⟨0, true, 0⟩).w) ∧
      (∀ k, 1 ≤ k → k ≤ rows.length →
        -(2 : ℤ) ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1) ≤ sf_Sk m g t rows k ∧
          sf_Sk m g t rows k < 2 ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1)) ∧
      sf_Sk m g t rows rows.length = U4.Bg N m g t := by
  intro rows
  have hsum := sf_naf_sum N 0 n hN.le
  have hrb := sf_rb_sum_le m g (Shor.Cma.naf N)
  have hfuel : 0 + 0 + ((Shor.Cma.naf N).map (fun p => rowBound m g p.1)).sum < 2 ^ (n + m + g + 4) := by
    have h1 : ((Shor.Cma.naf N).map (fun p => 2 ^ p.1)).sum < 2 ^ (n + 1) := by
      unfold Shor.Cma.naf; simp at hsum ⊢; have : 0 < 2 ^ 0 := by norm_num
      omega
    have h2 : 2 ^ g * ((Shor.Cma.naf N).map (fun p => 2 ^ p.1)).sum < 2 ^ g * 2 ^ (n + 1) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : 2 ^ g * 2 ^ (n + 1) ≤ 2 ^ (n + m + g + 4) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key := sf_plan_inv m g t (n + m + g + 4) ht (Shor.Cma.naf N) 0 0 0 0
    (sf_naf_digits N 0) hfuel (by simp) (by simp) (by simp) (by simp)
  obtain ⟨K1, K2, K3, K4⟩ := key
  have hwlast : ∀ hne : rows ≠ [], (rows.getLast hne).w ≤ n + g + 2 := by
    intro hne
    have heq : max (n + g + 2) (((u4RowPlan n m N g).getLast?.map U4Row.w).getD 1) = n + g + 2 := by
      have h0 : u4Wc n m N g = max (n + g + 2) (((u4RowPlan n m N g).getLast?.map U4Row.w).getD 1) := rfl
      rw [hwc] at h0; exact h0.symm
    have h4 : (u4RowPlan n m N g).getLast? = some (rows.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [h4] at heq
    simp only [Option.map_some, Option.getD_some] at heq
    omega
  have K1' : ∀ r ∈ rows, 1 ≤ r.w ∧ r.i + g ≤ r.w := fun r hr => ⟨(K1 r hr).2.1, (K1 r hr).2.2⟩
  have K2' : (rows.map U4Row.w).Pairwise (· ≤ ·) := K2
  have K3' : ∀ k < rows.length, -(2 : ℤ) ^ ((rows.getD k ⟨0, true, 0⟩).w - 1) ≤ 0 + sf_Sk m g t rows (k + 1) ∧
      0 + sf_Sk m g t rows (k + 1) < 2 ^ ((rows.getD k ⟨0, true, 0⟩).w - 1) := K3
  have K4' : 0 + sf_Sk m g t rows rows.length = 0 + ((Shor.Cma.naf N).map fun p => p.2 * (((t * 2 ^ (p.1 + g)) / 2 ^ m : ℕ) : ℤ)).sum := K4
  clear K1 K2 K3 K4 hfuel hrb hsum
  clear_value rows
  have hpw : ∀ a b (ha : a < rows.length) (hb : b < rows.length), a < b → rows[a].w ≤ rows[b].w := by
    intro a b ha hb hab
    have := List.pairwise_iff_getElem.1 K2' a b (by simpa using ha) (by simpa using hb) hab
    simpa using this
  have hlast : ∀ j (hj : j < rows.length), rows[j].w ≤ n + g + 2 := by
    intro j hj
    have hne : rows ≠ [] := by intro h; rw [h] at hj; simp at hj
    have hl := hwlast hne
    rw [List.getLast_eq_getElem] at hl
    rcases Nat.lt_or_ge j (rows.length - 1) with hjl | hjl
    · exact le_trans (hpw j (rows.length - 1) hj (by omega) hjl) hl
    · have : j = rows.length - 1 := by omega
      subst this; exact hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨a, b⟩ := K1' _ (List.getElem_mem hj)
    exact ⟨a, b, hlast j hj⟩
  · intro j hj
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    exact hpw j (j + 1) (by omega) hj (by omega)
  · intro k hk1 hk2
    have := K3' (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    simpa using this
  · simpa [U4.Bg] using K4'

private theorem sf_extendN_Cl (acc : List ℕ) (hA : acc.Nodup) (a b : ℕ) (hb : b ≤ acc.length) :
    ∀ o ∈ extendN acc a b, sf_Cl o := by
  intro o ho
  unfold extendN at ho
  split_ifs at ho with h0
  · simp at ho
  · simp only [List.mem_map, List.mem_range] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    simp only [sf_Cl]
    intro e
    have := (sf_gq_inj acc hA _ _ (by omega) (by omega)).1 e
    omega

private theorem sf_applyRowN_Cl (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool)
    (hlen : (operandN m g work pd r).length = r.w) (hr : r.w ≤ acc.length) (hcar : r.w - 1 ≤ car.length)
    (hnd : (operandN m g work pd r ++ acc.take r.w ++ car).Nodup) :
    ∀ o ∈ applyRowN m g work acc pd car r rev, sf_Cl o := by
  have hAdd : ∀ o ∈ addN (operandN m g work pd r) (acc.take r.w) car, sf_Cl o := by
    simp only [List.nodup_append, List.mem_append] at hnd
    refine sf_addN_Cl _ _ _ r.w hlen (by simp; omega) hcar hnd.1.1 hnd.1.2.1 hnd.2.1 ?_ ?_ ?_
    · grind
    · grind
    · grind
  intro o ho
  unfold applyRowN at ho
  simp only at ho
  split_ifs at ho
  · exact sf_adj_Cl _ hAdd o ho
  · exact hAdd o ho

private theorem sf_u4BodyN_Cl (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) :
    ∀ o ∈ u4BodyN n m N g dc work flag acc rp gh, sf_Cl o := by
  obtain ⟨hN, hn1, -, hdc, hwk, hwc, hacc, hrp, hgh, hnd, hfl⟩ := h
  have hplan := sf_rowplan n m N g 0 hN (by positivity) hwc
  have hrow := hplan.1
  simp only [List.nodup_append, List.mem_append] at hnd
  have hflag : ∀ q ∈ dc ++ work ++ acc ++ rp ++ gh, q ≠ flag := fun q hq e => hfl (e ▸ hq)
  have hAn : acc.Nodup := by grind
  have hGn : gh.Nodup := by grind
  have hWn : work.Nodup := by grind
  have hdisjGT : ∀ q ∈ gh.take (u4Wc n m N g), q ∉ gh.drop (u4Wc n m N g) := by
    have := hGn
    rw [← List.take_append_drop (u4Wc n m N g) gh] at this
    exact fun q hq hq' => (List.nodup_append.1 this).2.2 q hq q hq' rfl
  have hgl : (gh.take (u4Wc n m N g)).length = u4Wc n m N g := by simp; omega
  have hcl : ((gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)).length = u4Wc n m N g - 1 := by
    simp; omega
  have hApply : ∀ ix, ix < (u4RowPlan n m N g).length → ∀ rev : Bool,
      ∀ o ∈ applyRowN m g work acc (gh.take (u4Wc n m N g))
        ((gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)) ((u4RowPlan n m N g).getD ix ⟨0, true, 0⟩) rev,
        sf_Cl o := by
    intro ix hix rev
    obtain ⟨h1, h2, h3⟩ := hrow ix hix
    generalize (u4RowPlan n m N g).getD ix ⟨0, true, 0⟩ = r at h1 h2 h3 ⊢
    have hWG : ∀ q ∈ work, q ∉ gh := by grind
    have hAG : ∀ q ∈ acc, q ∉ gh := by grind
    have hWA : ∀ q ∈ work, q ∉ acc := by grind
    have hwp : (work ++ gh.take (u4Wc n m N g)).Nodup := by
      rw [List.nodup_append]
      exact ⟨hWn, List.Nodup.sublist (List.take_sublist _ _) hGn, fun a ha b hb e =>
        hWG a ha (e ▸ List.mem_of_mem_take hb)⟩
    obtain ⟨o1, o2, o3, -, -⟩ := sf_operandN m g work (gh.take (u4Wc n m N g)) r hwk
      (by omega) h2 hwp (fun _ => false) (by simp)
    refine sf_applyRowN_Cl m g work acc _ _ r rev o1 (by omega) (by omega) ?_
    have hcsub : ∀ q ∈ (gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1), q ∈ gh.drop (u4Wc n m N g) :=
      fun q hq => List.mem_of_mem_take hq
    have hcn : ((gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)).Nodup :=
      List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hGn)
    have han : (acc.take r.w).Nodup := List.Nodup.sublist (List.take_sublist _ _) hAn
    have hat : ∀ q ∈ acc.take r.w, q ∈ acc := fun q hq => List.mem_of_mem_take hq
    have hpt : ∀ q ∈ gh.take (u4Wc n m N g), q ∈ gh := fun q hq => List.mem_of_mem_take hq
    have hdt : ∀ q ∈ gh.drop (u4Wc n m N g), q ∈ gh := fun q hq => List.mem_of_mem_drop hq
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨o2, han, ?_⟩, hcn, ?_⟩
    · intro a ha b hb e
      have := o3 a ha
      rw [List.mem_append] at this
      rcases this with h | h
      · exact hWA a h (e ▸ hat b hb)
      · exact hAG _ (e ▸ hat b hb) (hpt _ h)
    · intro a ha b hb e
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · have := o3 a ha
        rw [List.mem_append] at this
        rcases this with h | h
        · exact hWG a h (e ▸ hdt _ (hcsub _ hb))
        · exact hdisjGT a h (e ▸ hcsub _ hb)
      · exact hAG _ (hat a ha) (e ▸ hdt _ (hcsub _ hb))
  have hws : ∀ ix, ix < (u4RowPlan n m N g).length →
      ((u4RowPlan n m N g).map U4Row.w).getD ix 0 = ((u4RowPlan n m N g).getD ix ⟨0, true, 0⟩).w := by
    intro ix hix
    simp [hix]
  have hwle : ∀ ix, ix < (u4RowPlan n m N g).length → ((u4RowPlan n m N g).map U4Row.w).getD ix 0 ≤ n + g + 2 := by
    intro ix hix
    rw [hws ix hix]; exact (hrow ix hix).2.2
  have hExt : ∀ a b, b ≤ u4Wc n m N g → ∀ o ∈ extendN acc a b, sf_Cl o :=
    fun a b hb => sf_extendN_Cl acc hAn a b (by omega)
  intro o ho
  unfold u4BodyN at ho
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at ho
  rcases ho with ⟨ix, hix, ho | ho⟩ | ho | ho | ho | ho | ho | ho | ho | ⟨ix, hix, ho | ho⟩
  · exact hExt _ _ (by have := hwle ix hix; omega) o ho
  · exact hApply ix hix _ o ho
  · exact hExt _ _ (by omega) o ho
  · subst ho; trivial
  · subst ho; trivial
  · have hrl : (rp.take g ++ dc ++ rp.drop g).length = u4Wc n m N g := by
      simp; omega
    have hperm : (rp.take g ++ dc ++ rp.drop g).Perm (dc ++ rp) := by
      rw [List.perm_iff_count]
      intro a
      have := congrArg (List.count a) (List.take_append_drop g rp)
      simp only [List.count_append] at this ⊢
      omega
    refine sf_greaterN_Cl _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) ?_ o ho
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have h5 : (acc ++ (dc ++ rp) ++ gh ++ [flag]).Nodup := by
      clear hplan hrow hApply hws hwle hExt ho hperm
      rw [List.nodup_append]
      refine ⟨?_, by simp, ?_⟩
      · simp only [List.nodup_append, List.mem_append]
        grind
      · intro a ha b hb e
        simp only [List.mem_singleton] at hb
        subst hb
        exact hfl (by simp only [List.mem_append] at ha ⊢; grind)
    exact ((((List.Perm.refl acc).append hperm).append (List.Perm.refl gh)).append
      (List.Perm.refl _)).nodup_iff.2 h5
  · subst ho; trivial
  · subst ho; trivial
  · exact hExt _ _ (by omega) o ho
  · exact hApply ix hix _ o ho
  · exact hExt _ _ (by have := hwle ix hix; omega) o ho

private theorem sf_mixerN (xm xl ym yl a₀ a₁ a₂ : ℕ) (hnd : [xm, xl, ym, yl, a₀, a₁, a₂].Nodup)
    (s : ℕ → Bool) (h0 : s a₀ = false) (h1 : s a₁ = false) (h2 : s a₂ = false)
    (cM cL : Ordering) (hM : sf_cmpEnc (s xm) (s ym) cM) (hL : sf_cmpEnc (s xl) (s yl) cL) :
    sf_cmpEnc (sf_runF (mixerN xm xl ym yl a₀ a₁ a₂) s xl) (sf_runF (mixerN xm xl ym yl a₀ a₁ a₂) s yl)
        (if cM ≠ Ordering.eq then cM else cL) ∧
      sf_AndF (mixerN xm xl ym yl a₀ a₁ a₂) s ∧ sf_FreshF (mixerN xm xl ym yl a₀ a₁ a₂) s := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, ⟨n7, n8, n9, n10, n11⟩, ⟨n12, n13, n14, n15⟩, ⟨n16, n17, n18⟩,
    ⟨n19, n20⟩, n21, -⟩ := hnd
  refine ⟨?_, ?_, ?_⟩
  · simp only [mixerN, List.cons_append, List.nil_append, sf_runF_cons, sf_runF_nil, sf_stepF_x,
      sf_stepF_cx, sf_stepF_and, Function.update_apply, n1, n3, n4, n5, n7, n8, n9, n10, n11, n12,
      n13, n14, n15, n16, n17, n18, n19, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5,
      Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11, Ne.symm n12, Ne.symm n18, Ne.symm n19, Ne.symm n20,
      Ne.symm n21, ite_true, ite_false, h0, h1, h2]
    revert hM hL
    cases s xm <;> cases s xl <;> cases s ym <;> cases s yl <;> cases cM <;> cases cL <;> simp [sf_cmpEnc]
  · exact sf_AndF_of_noAdj _ _ (by simp [mixerN])
  · simp only [mixerN, List.cons_append, List.nil_append, sf_FreshF, sf_stepF_x,
      sf_stepF_cx, sf_stepF_and, Function.update_apply, n1, n4, n9, n10, n13, n14, n16, n17, n19,
      Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5,
      Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11, Ne.symm n18, Ne.symm n19, Ne.symm n20,
      Ne.symm n21, ite_true, ite_false, h0, h1, h2, and_true]

private theorem sf_sqcN (a b less greater : ℕ) (hnd : [a, b, less, greater].Nodup) (s : ℕ → Bool)
    (hl : s less = false) (o : Ordering) (h : sf_cmpEnc (s a) (s b) o) :
    sf_runF (sqcN a b less greater) s greater = (s greater ^^ decide (o = Ordering.gt)) ∧
      sf_AndF (sqcN a b less greater) s ∧ sf_FreshF (sqcN a b less greater) s := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hnd
  refine ⟨?_, ?_, ?_⟩
  · simp only [sqcN, sf_runF_cons, sf_runF_nil, sf_stepF_x,
      sf_stepF_cx, sf_stepF_and, Function.update_apply, n1, n2, n3, n4, n5, Ne.symm n5, Ne.symm n6, ite_true, ite_false, hl]
    revert h
    cases s a <;> cases s b <;> cases s greater <;> cases o <;> simp [sf_cmpEnc]
  · exact sf_AndF_of_noAdj _ _ (by simp [sqcN])
  · simp [sqcN, sf_FreshF, hl]

/-! ## Tree helpers -/
private theorem sf_gq_drop' (l : List ℕ) (n i : ℕ) : gq (l.drop n) i = gq l (n + i) := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem sf_lv_append (s : ℕ → Bool) (l₁ l₂ : List ℕ) :
    sf_lv s (l₁ ++ l₂) = sf_lv s l₁ + 2 ^ l₁.length * sf_lv s l₂ := by
  induction l₁ with
  | nil => simp [sf_lv]
  | cons a l ih =>
    simp only [sf_lv, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ]; ring

private theorem sf_bv_congr (s s' : ℕ → Bool) (l : List ℕ) (h : ∀ q ∈ l, s q = s' q) : sf_bv s l = sf_bv s' l :=
  sf_lv_congr s s' _ (fun q hq => h q (List.mem_reverse.1 hq))

private theorem sf_bv_split (s : ℕ → Bool) (X : List ℕ) (k : ℕ) :
    sf_bv s X = sf_bv s (X.take k) * 2 ^ (X.length - k) + sf_bv s (X.drop k) := by
  conv_lhs => rw [← List.take_append_drop k X]
  simp only [sf_bv, List.reverse_append, sf_lv_append, List.length_reverse, List.length_drop]
  ring

private theorem sf_bv_lt (s : ℕ → Bool) (X : List ℕ) : sf_bv s X < 2 ^ X.length := by
  have := sf_lv_lt s X.reverse; simpa [sf_bv] using this

private theorem sf_compare_split (A B a b M : ℕ) (ha : a < M) (hb : b < M) :
    compare (A * M + a) (B * M + b) = if compare A B ≠ Ordering.eq then compare A B else compare a b := by
  rcases lt_trichotomy A B with h | h | h
  · have h1 : A * M + a < B * M + b := by
      have : (A + 1) * M ≤ B * M := Nat.mul_le_mul_right _ h
      nlinarith
    simp [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 h1]
  · subst h; simp
    rcases lt_trichotomy a b with h' | h' | h'
    · simp [compare_lt_iff_lt.2 h', compare_lt_iff_lt.2 (by omega : A * M + a < A * M + b)]
    · subst h'; simp
    · simp [compare_gt_iff_gt.2 h', compare_gt_iff_gt.2 (by omega : A * M + a > A * M + b)]
  · have h1 : A * M + a > B * M + b := by
      have : (B + 1) * M ≤ A * M := Nat.mul_le_mul_right _ h
      nlinarith
    simp [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 h1]

private theorem sf_mem_take_drop (gh : List ℕ) (off L i : ℕ) (hi : i < L) (hl : off + i < gh.length) :
    gq gh (off + i) ∈ (gh.drop off).take L := by
  rw [← sf_gq_drop', ← sf_gq_take _ L i hi]
  exact sf_gq_mem _ _ (by simp; omega)

/-- Block specification of a comparator (sub)tree. -/
private def sf_TSpec (P : NProg) (gh X Y : List ℕ) (off : ℕ) : Prop :=
  ∀ s : ℕ → Bool, (∀ i < 3 * (X.length - 1), s (gq gh (off + i)) = false) →
    (∀ q, q ∉ X → q ∉ Y → (∀ i < 3 * (X.length - 1), q ≠ gq gh (off + i)) → sf_runF P s q = s q) ∧
    sf_cmpEnc (sf_runF P s (gq X (X.length - 1))) (sf_runF P s (gq Y (X.length - 1)))
      (compare (sf_bv s X) (sf_bv s Y)) ∧
    sf_AndF P s ∧ sf_FreshF P s

private theorem sf_TSpec_base (gh X Y : List ℕ) (off : ℕ) (hX : X.length = 1) (hY : Y.length = 1) :
    sf_TSpec [] gh X Y off := by
  intro s _
  obtain ⟨x, rfl⟩ : ∃ x, X = [x] := List.length_eq_one_iff.1 hX
  obtain ⟨y, rfl⟩ : ∃ y, Y = [y] := List.length_eq_one_iff.1 hY
  refine ⟨fun q _ _ _ => rfl, ?_, trivial, trivial⟩
  simp only [sf_runF_nil, List.length_singleton, Nat.sub_self, sf_bv, List.reverse_singleton, sf_lv,
    List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  simp only [gq, List.getD_cons_zero]
  have e1 : compare (0:ℕ) 1 = .lt := compare_lt_iff_lt.2 (by norm_num)
  have e2 : compare (1:ℕ) 0 = .gt := compare_gt_iff_gt.2 (by norm_num)
  cases s x <;> cases s y <;> simp [sf_cmpEnc, e1, e2]

private theorem sf_gq_append_left (l₁ l₂ : List ℕ) (i : ℕ) (h : i < l₁.length) : gq (l₁ ++ l₂) i = gq l₁ i := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem sf_gq_append_right (l₁ l₂ : List ℕ) (i : ℕ) : gq (l₁ ++ l₂) (l₁.length + i) = gq l₂ i := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem sf_tree_combine (gh X Y : List ℕ) (off k n : ℕ) (PL PR : NProg) (hX : X.length = n) (hk1 : 1 ≤ k)
    (hkn : k < n) (hY : Y.length = n) (hgh : off + 3 * (n - 1) ≤ gh.length) (hnd : (X ++ Y ++ gh).Nodup)
    (hL : sf_TSpec PL gh (X.take k) (Y.take k) off) (hR : sf_TSpec PR gh (X.drop k) (Y.drop k) (off + 3 * (k - 1))) :
    sf_TSpec (PL ++ PR ++ mixerN (gq X (k - 1)) (gq X (n - 1)) (gq Y (k - 1)) (gq Y (n - 1))
      (gq gh (off + 3 * (n - 2))) (gq gh (off + 3 * (n - 2) + 1))
      (gq gh (off + 3 * (n - 2) + 2))) gh X Y off := by
  -- list facts
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_append] at hnd'
  obtain ⟨⟨hXn, hYn, hXY⟩, hghn, hXYg⟩ := hnd'
  have hXg : ∀ q ∈ X, q ∉ gh := fun q hq hq' => hXYg q (List.mem_append_left _ hq) q hq' rfl
  have hYg : ∀ q ∈ Y, q ∉ gh := fun q hq hq' => hXYg q (List.mem_append_right _ hq) q hq' rfl
  have hXY' : ∀ q ∈ X, q ∉ Y := fun q hq hq' => hXY q hq q hq' rfl
  have hXtd : ∀ q ∈ X.take k, q ∉ X.drop k := fun q h1 h2 => List.disjoint_take_drop hXn le_rfl h1 h2
  have hYtd : ∀ q ∈ Y.take k, q ∉ Y.drop k := fun q h1 h2 => List.disjoint_take_drop hYn le_rfl h1 h2
  have ghm : ∀ i, i < 3 * (n - 1) → gq gh (off + i) ∈ gh := fun i hi => sf_gq_mem _ _ (by omega)
  have ghne : ∀ i j, i < 3 * (n - 1) → j < 3 * (n - 1) → i ≠ j → gq gh (off + i) ≠ gq gh (off + j) :=
    fun i j hi hj hij h => hij (by have := (sf_gq_inj gh hghn _ _ (by omega) (by omega)).1 h; omega)
  have lXt : (X.take k).length = k := by simp; omega
  have lXd : (X.drop k).length = n - k := by simp; omega
  have lYt : (Y.take k).length = k := by simp; omega
  have lYd : (Y.drop k).length = n - k := by simp; omega
  have hxk : gq X (k - 1) ∈ X.take k := by
    rw [← sf_gq_take X k (k - 1) (by omega)]; exact sf_gq_mem _ _ (by omega)
  have hyk : gq Y (k - 1) ∈ Y.take k := by
    rw [← sf_gq_take Y k (k - 1) (by omega)]; exact sf_gq_mem _ _ (by omega)
  have exn : gq (X.drop k) (n - k - 1) = gq X (n - 1) := by rw [sf_gq_drop']; congr 1; omega
  have eyn : gq (Y.drop k) (n - k - 1) = gq Y (n - 1) := by rw [sf_gq_drop']; congr 1; omega
  have hxn : gq X (n - 1) ∈ X.drop k := by rw [← exn]; exact sf_gq_mem _ _ (by omega)
  have hyn : gq Y (n - 1) ∈ Y.drop k := by rw [← eyn]; exact sf_gq_mem _ _ (by omega)
  intro s hcl
  rw [hX] at hcl ⊢
  -- left block
  obtain ⟨fL, cL, aL, frL⟩ := hL s (fun i hi => hcl i (by omega))
  rw [lXt] at fL cL
  set s1 := sf_runF PL s with hs1
  have hcl1 : ∀ i < 3 * ((X.drop k).length - 1), s1 (gq gh (off + 3 * (k - 1) + i)) = false := by
    intro i hi
    rw [lXd] at hi
    have hidx : 3 * (k - 1) + i < 3 * (n - 1) := by omega
    rw [Nat.add_assoc, fL _ (fun h => hXg _ (List.mem_of_mem_take h) (ghm _ hidx))
      (fun h => hYg _ (List.mem_of_mem_take h) (ghm _ hidx))
      (fun j hj => ghne _ _ hidx (by omega) (by omega)), hcl _ hidx]
  obtain ⟨fR, cR, aR, frR⟩ := hR s1 hcl1
  rw [lXd] at fR cR
  set s2 := sf_runF PR s1 with hs2
  -- frame of both blocks on a qubit outside X, Y and the low ghost range
  have fLR : ∀ q, q ∉ X → q ∉ Y → (∀ i < 3 * (n - 1), q ≠ gq gh (off + i)) → s2 q = s q := by
    intro q hqX hqY hqg
    rw [fR q (fun h => hqX (List.mem_of_mem_drop h)) (fun h => hqY (List.mem_of_mem_drop h))
      (fun i hi => by rw [Nat.add_assoc]; exact hqg _ (by omega)),
      fL q (fun h => hqX (List.mem_of_mem_take h)) (fun h => hqY (List.mem_of_mem_take h))
      (fun i hi => hqg _ (by omega))]
  -- ancillas of the mixer
  have hanc : ∀ j < 3, s2 (gq gh (off + 3 * (n - 2) + j)) = false := by
    intro j hj
    have hidx : 3 * (n - 2) + j < 3 * (n - 1) := by omega
    rw [Nat.add_assoc, fR _ (fun h => hXg _ (List.mem_of_mem_drop h) (ghm _ hidx))
      (fun h => hYg _ (List.mem_of_mem_drop h) (ghm _ hidx))
      (fun i hi => by rw [Nat.add_assoc]; exact ghne _ _ hidx (by omega) (by omega)),
      fL _ (fun h => hXg _ (List.mem_of_mem_take h) (ghm _ hidx))
      (fun h => hYg _ (List.mem_of_mem_take h) (ghm _ hidx))
      (fun i hi => ghne _ _ hidx (by omega) (by omega)), hcl _ hidx]
  -- msb pair of the left block survives the right block
  have hM : sf_cmpEnc (s2 (gq X (k - 1))) (s2 (gq Y (k - 1)))
      (compare (sf_bv s (X.take k)) (sf_bv s (Y.take k))) := by
    have e : ∀ q ∈ X ++ Y, q ∈ X.take k ∨ q ∈ Y.take k → s2 q = s1 q := by
      intro q hq hq'
      rcases hq' with hq' | hq'
      · exact fR q (hXtd q hq') (fun h => hXY' q (List.mem_of_mem_take hq') (List.mem_of_mem_drop h))
          (fun i hi h => hXg q (List.mem_of_mem_take hq') (h ▸ sf_gq_mem _ _ (by omega)))
      · exact fR q (fun h => hXY' q (List.mem_of_mem_drop h) (List.mem_of_mem_take hq')) (hYtd q hq')
          (fun i hi h => hYg q (List.mem_of_mem_take hq') (h ▸ sf_gq_mem _ _ (by omega)))
    rw [e _ (List.mem_append_left _ (List.mem_of_mem_take hxk)) (Or.inl hxk),
      e _ (List.mem_append_right _ (List.mem_of_mem_take hyk)) (Or.inr hyk)]
    rw [sf_gq_take X k (k - 1) (by omega), sf_gq_take Y k (k - 1) (by omega)] at cL
    exact cL
  have hLs : sf_cmpEnc (s2 (gq X (n - 1))) (s2 (gq Y (n - 1)))
      (compare (sf_bv s (X.drop k)) (sf_bv s (Y.drop k))) := by
    rw [exn, eyn] at cR
    have e1 : sf_bv s1 (X.drop k) = sf_bv s (X.drop k) := sf_bv_congr _ _ _ (fun q hq =>
      fL q (fun h => hXtd q h hq) (fun h => hXY' q (List.mem_of_mem_drop hq) (List.mem_of_mem_take h))
        (fun i hi h => hXg q (List.mem_of_mem_drop hq) (h ▸ sf_gq_mem _ _ (by omega))))
    have e2 : sf_bv s1 (Y.drop k) = sf_bv s (Y.drop k) := sf_bv_congr _ _ _ (fun q hq =>
      fL q (fun h => hXY' q (List.mem_of_mem_take h) (List.mem_of_mem_drop hq)) (fun h => hYtd q h hq)
        (fun i hi h => hYg q (List.mem_of_mem_drop hq) (h ▸ sf_gq_mem _ _ (by omega))))
    rw [e1, e2] at cR
    exact cR
  -- mixer qubits distinct
  have hmnd : [gq X (k - 1), gq X (n - 1), gq Y (k - 1), gq Y (n - 1), gq gh (off + 3 * (n - 2)),
      gq gh (off + 3 * (n - 2) + 1), gq gh (off + 3 * (n - 2) + 2)].Nodup := by
    have hLl : (X ++ Y ++ gh).length = 2 * n + gh.length := by simp; omega
    have gX : ∀ i < n, gq X i = gq (X ++ Y ++ gh) i := fun i hi => by
      rw [List.append_assoc, sf_gq_append_left _ _ _ (by omega)]
    have gY : ∀ i < n, gq Y i = gq (X ++ Y ++ gh) (n + i) := fun i hi => by
      rw [List.append_assoc, ← hX, sf_gq_append_right, sf_gq_append_left _ _ _ (by omega)]
    have gG : ∀ i, gq gh i = gq (X ++ Y ++ gh) (2 * n + i) := fun i => by
      have : (X ++ Y).length = 2 * n := by simp; omega
      rw [← this, sf_gq_append_right]
    rw [gX _ (by omega), gX _ (by omega), gY _ (by omega), gY _ (by omega), gG, gG, gG]
    have e : ∀ a b c d e f g : ℕ, [gq (X ++ Y ++ gh) a, gq (X ++ Y ++ gh) b, gq (X ++ Y ++ gh) c,
        gq (X ++ Y ++ gh) d, gq (X ++ Y ++ gh) e, gq (X ++ Y ++ gh) f, gq (X ++ Y ++ gh) g] =
        [a, b, c, d, e, f, g].map (gq (X ++ Y ++ gh)) := fun _ _ _ _ _ _ _ => rfl
    rw [e]
    apply List.Nodup.map_on
    · intro x hx y hy hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      exact (sf_gq_inj _ hnd x y (by omega) (by omega)).1 hxy
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hqX hqY hqg
    rw [sf_runF_append, sf_runF_append, sf_runF_of_not_mem _ _ _ ?_, ← hs1, ← hs2, fLR q hqX hqY hqg]
    simp only [mixerN, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, NOp.qubits,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    have g0 := hqg (3 * (n - 2)) (by omega)
    have g1 := hqg (3 * (n - 2) + 1) (by omega)
    have g2 := hqg (3 * (n - 2) + 2) (by omega)
    simp only [← Nat.add_assoc] at g1 g2
    have x1 : q ≠ gq X (k - 1) := fun h => hqX (h ▸ List.mem_of_mem_take hxk)
    have x2 : q ≠ gq X (n - 1) := fun h => hqX (h ▸ List.mem_of_mem_drop hxn)
    have y1 : q ≠ gq Y (k - 1) := fun h => hqY (h ▸ List.mem_of_mem_take hyk)
    have y2 : q ≠ gq Y (n - 1) := fun h => hqY (h ▸ List.mem_of_mem_drop hyn)
    tauto
  · rw [sf_runF_append, sf_runF_append, ← hs1, ← hs2]
    have hm := (sf_mixerN _ _ _ _ _ _ _ hmnd s2 (hanc 0 (by omega)) (hanc 1 (by omega)) (hanc 2 (by omega))
      _ _ hM hLs).1
    rw [sf_bv_split s X k, sf_bv_split s Y k, hX, hY,
      sf_compare_split _ _ _ _ _ (by have := sf_bv_lt s (X.drop k); rw [lXd] at this; exact this)
        (by have := sf_bv_lt s (Y.drop k); rw [lYd] at this; exact this)]
    exact hm
  · rw [sf_AndF_append, sf_AndF_append, sf_runF_append]
    have hm := (sf_mixerN _ _ _ _ _ _ _ hmnd s2 (hanc 0 (by omega)) (hanc 1 (by omega)) (hanc 2 (by omega))
      _ _ hM hLs).2.1
    exact ⟨⟨aL, aR⟩, hm⟩
  · rw [sf_FreshF_append, sf_FreshF_append, sf_runF_append]
    have hm := (sf_mixerN _ _ _ _ _ _ _ hmnd s2 (hanc 0 (by omega)) (hanc 1 (by omega)) (hanc 2 (by omega))
      _ _ hM hLs).2.2
    exact ⟨⟨frL, frR⟩, hm⟩

private theorem sf_treeN_TSpec (gh : List ℕ) : ∀ (f : ℕ) (X Y : List ℕ) (off : ℕ), 1 ≤ X.length →
    Y.length = X.length → X.length ≤ f → off + 3 * (X.length - 1) ≤ gh.length → (X ++ Y ++ gh).Nodup →
    sf_TSpec (treeN gh f X Y off) gh X Y off := by
  intro f
  induction f with
  | zero => intro X Y off h1 _ hf; omega
  | succ f ih =>
    intro X Y off h1 hY hf hgh hnd
    unfold treeN
    split_ifs with ha hb
    · exact sf_TSpec_base gh X Y off (by omega) (by omega)
    · have := sf_tree_combine gh X Y off 1 2 [] [] hb le_rfl (by omega) (by omega) (by omega) hnd
        (sf_TSpec_base gh _ _ off (by simp; omega) (by simp; omega))
        (sf_TSpec_base gh _ _ _ (by simp; omega) (by simp; omega))
      simpa using this
    · have hsub1 : (X.take (X.length / 2) ++ Y.take (X.length / 2) ++ gh).Sublist (X ++ Y ++ gh) :=
        ((List.take_sublist _ _).append (List.take_sublist _ _)).append (List.Sublist.refl _)
      have hsub2 : (X.drop (X.length / 2) ++ Y.drop (X.length / 2) ++ gh).Sublist (X ++ Y ++ gh) :=
        ((List.drop_sublist _ _).append (List.drop_sublist _ _)).append (List.Sublist.refl _)
      have := sf_tree_combine gh X Y off (X.length / 2) X.length _ _ rfl (by omega) (by omega) hY hgh hnd
        (ih _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (hnd.sublist hsub1))
        (ih _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (hnd.sublist hsub2))
      rw [hY]
      exact this

private theorem sf_treeN_block (gh X Y : List ℕ) (f off n : ℕ) (hn : 1 ≤ n) (hX : X.length = n) (hY : Y.length = n)
    (hf : n ≤ f) (hgh : off + 3 * (n - 1) ≤ gh.length) (hnd : (X ++ Y ++ gh).Nodup) (s : ℕ → Bool)
    (hclean : ∀ i < 3 * (n - 1), s (gq gh (off + i)) = false) :
    (∀ q, q ∉ X ++ Y ++ (gh.drop off).take (3 * (n - 1)) → sf_runF (treeN gh f X Y off) s q = s q) ∧
    sf_cmpEnc (sf_runF (treeN gh f X Y off) s (gq X (n - 1))) (sf_runF (treeN gh f X Y off) s (gq Y (n - 1)))
        (compare (sf_bv s X) (sf_bv s Y)) ∧
    sf_AndF (treeN gh f X Y off) s ∧ sf_FreshF (treeN gh f X Y off) s := by
  subst hX
  obtain ⟨fr, c, a, fresh⟩ := sf_treeN_TSpec gh f X Y off hn hY hf hgh hnd s hclean
  refine ⟨?_, c, a, fresh⟩
  intro q hq
  simp only [List.mem_append, not_or] at hq
  exact fr q hq.1.1 hq.1.2 (fun i hi h => hq.2 (h ▸ sf_mem_take_drop gh off _ i hi (by omega)))

private theorem sf_greater_fwd (a b gh : List ℕ) (hab : a.length = b.length) (h1 : 1 ≤ a.length)
    (hgh : gh.length = 3 * a.length - 1) (hnd : (a ++ b ++ gh).Nodup) (s : ℕ → Bool)
    (hclean : ∀ q ∈ gh, s q = false) :
    let w := a.length
    let fwd := treeN gh w a.reverse b.reverse 0 ++
      sqcN (gq a.reverse (w - 1)) (gq b.reverse (w - 1)) (gq gh (3 * (w - 1))) (gq gh (3 * (w - 1) + 1))
    sf_runF fwd s (gq gh (3 * (w - 1) + 1)) = (s (gq gh (3 * (w - 1) + 1)) ^^ decide (sf_lv s b < sf_lv s a)) ∧
      (∀ q, q ∉ a ++ b ++ gh → sf_runF fwd s q = s q) ∧ sf_AndF fwd s ∧ sf_FreshF fwd s := by
  intro w fwd
  have hndR : (a.reverse ++ b.reverse ++ gh).Nodup :=
    (((List.reverse_perm a).append (List.reverse_perm b)).append (List.Perm.refl gh)).nodup_iff.2 hnd
  have hnd' := hnd
  rw [List.nodup_append, List.nodup_append] at hnd'
  obtain ⟨⟨_, _, hXY⟩, hghn, hXYg⟩ := hnd'
  have hlX : a.reverse.length = w := by simp [w]
  have hlY : b.reverse.length = w := by simp [w]; omega
  have ghm : ∀ i, i < 3 * w - 1 → gq gh i ∈ gh := fun i hi => sf_gq_mem _ _ (by omega)
  obtain ⟨fr, c, an, fresh⟩ := sf_treeN_block gh a.reverse b.reverse w 0 w h1 hlX hlY le_rfl
    (by omega) hndR s (fun i hi => hclean _ (ghm _ (by omega)))
  set s1 := sf_runF (treeN gh w a.reverse b.reverse 0) s with hs1
  have hxa : gq a.reverse (w - 1) ∈ a := List.mem_reverse.1 (sf_gq_mem _ _ (by omega))
  have hyb : gq b.reverse (w - 1) ∈ b := List.mem_reverse.1 (sf_gq_mem _ _ (by omega))
  have hless := ghm (3 * (w - 1)) (by omega)
  have hgr := ghm (3 * (w - 1) + 1) (by omega)
  have hne : gq gh (3 * (w - 1)) ≠ gq gh (3 * (w - 1) + 1) := fun h =>
    absurd ((sf_gq_inj gh hghn _ _ (by omega) (by omega)).1 h) (by omega)
  -- ghosts at indices ≥ 3(w-1) are untouched by the tree
  have hgf : ∀ j, 3 * (w - 1) ≤ j → j < 3 * w - 1 → s1 (gq gh j) = s (gq gh j) := by
    intro j hj1 hj2
    apply fr
    simp only [List.mem_append, List.mem_reverse, not_or]
    refine ⟨⟨fun h => hXYg _ (List.mem_append_left _ h) _ (ghm j hj2) rfl,
      fun h => hXYg _ (List.mem_append_right _ h) _ (ghm j hj2) rfl⟩, ?_⟩
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
    simp only [List.getElem_take, List.getElem_drop, Nat.zero_add, List.length_take, List.length_drop] at he hi
    rw [← sf_gq_eq gh i (by omega)] at he
    have := (sf_gq_inj gh hghn _ _ (by omega) (by omega)).1 he
    omega
  have hsqnd : [gq a.reverse (w - 1), gq b.reverse (w - 1), gq gh (3 * (w - 1)), gq gh (3 * (w - 1) + 1)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨fun h => hXY _ hxa _ hyb h, fun h => hXYg _ (List.mem_append_left _ hxa) _ hless h,
      fun h => hXYg _ (List.mem_append_left _ hxa) _ hgr h⟩,
      ⟨fun h => hXYg _ (List.mem_append_right _ hyb) _ hless h,
      fun h => hXYg _ (List.mem_append_right _ hyb) _ hgr h⟩, hne, fun h => h⟩
  have hl1 : s1 (gq gh (3 * (w - 1))) = false := by
    rw [hgf _ le_rfl (by omega)]; exact hclean _ hless
  simp only [sf_bv, List.reverse_reverse] at c
  obtain ⟨sq1, sq2, sq3⟩ := sf_sqcN _ _ _ _ hsqnd s1 hl1 _ c
  have ec : decide (compare (sf_lv s a) (sf_lv s b) = Ordering.gt) = decide (sf_lv s b < sf_lv s a) := by
    simp [compare_gt_iff_gt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fwd, sf_runF_append]
    rw [← hs1, sq1, hgf _ (by omega) (by omega), ec]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    simp only [fwd, sf_runF_append]
    rw [← hs1, sf_runF_of_not_mem _ _ _ ?_]
    · apply fr
      simp only [List.mem_append, List.mem_reverse, not_or]
      exact ⟨⟨hq.1.1, hq.1.2⟩, fun h => hq.2 (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
    · simp only [sqcN, List.flatMap_cons, List.flatMap_nil, NOp.qubits, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      have a1 : q ≠ gq a.reverse (w - 1) := fun h => hq.1.1 (h ▸ hxa)
      have a2 : q ≠ gq b.reverse (w - 1) := fun h => hq.1.2 (h ▸ hyb)
      have a3 : q ≠ gq gh (3 * (w - 1)) := fun h => hq.2 (h ▸ hless)
      have a4 : q ≠ gq gh (3 * (w - 1) + 1) := fun h => hq.2 (h ▸ hgr)
      tauto
  · simp only [fwd]
    rw [sf_AndF_append]
    exact ⟨an, sq2⟩
  · simp only [fwd]
    rw [sf_FreshF_append]
    exact ⟨fresh, sq3⟩

/-! ## N7: greaterN (Bool law) and C1 -/

private theorem sf_stepF_update (o : NOp) (s : ℕ → Bool) (t : ℕ) (v : Bool) (h : t ∉ o.qubits) :
    sf_stepF o (Function.update s t v) = Function.update (sf_stepF o s) t v := by
  cases o <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false, not_or] at h <;>
    simp only [sf_stepF] <;> funext q <;> simp only [Function.update_apply] <;>
    split_ifs <;> simp_all

private theorem sf_runF_update (p : NProg) (s : ℕ → Bool) (t : ℕ) (v : Bool) (h : t ∉ p.flatMap NOp.qubits) :
    sf_runF p (Function.update s t v) = Function.update (sf_runF p s) t v := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    rw [sf_runF_cons, sf_runF_cons, sf_stepF_update _ _ _ _ h.1, ih _ h.2]

private theorem sf_AndF_update (p : NProg) (s : ℕ → Bool) (t : ℕ) (v : Bool) (h : t ∉ p.flatMap NOp.qubits) :
    sf_AndF p (Function.update s t v) ↔ sf_AndF p s := by
  induction p generalizing s with
  | nil => simp [sf_AndF]
  | cons o p ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    have e := ih (sf_stepF o s) h.2
    simp only [sf_AndF, sf_stepF_update _ _ _ _ h.1, e]
    cases o with
    | andAdj c₁ c₂ t' v₁ v₂ =>
      simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false, not_or] at h
      simp only [Function.update_apply, ite_eq_right (Ne.symm h.1.1), ite_eq_right (Ne.symm h.1.2.1),
        ite_eq_right (Ne.symm h.1.2.2)]
    | _ => simp

private theorem sf_fwd_within (a b gh : List ℕ) (hab : a.length = b.length) (h1 : 1 ≤ a.length)
    (hgh : gh.length = 3 * a.length - 1) :
    Within (fun x => x ∈ a ++ b ++ gh)
      (treeN gh a.length a.reverse b.reverse 0 ++
        sqcN (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1))
          (gq gh (3 * (a.length - 1))) (gq gh (3 * (a.length - 1) + 1))) := by
  have GX : ∀ i < a.length, gq a.reverse i ∈ a ++ b ++ gh := fun i h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.1 (gq_mem (by simpa using h))))
  have GY : ∀ i < a.length, gq b.reverse i ∈ a ++ b ++ gh := fun i h =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.1 (gq_mem (by simp; omega))))
  have GG : ∀ i < gh.length, gq gh i ∈ a ++ b ++ gh := fun i h =>
    List.mem_append_right _ (gq_mem h)
  refine within_append (within_treeN gh (fun x hx => List.mem_append_right _ hx) _ _ _ _ (by simp)
    (by simp; omega) (by simp; omega)
    (fun x h => List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.1 h)))
    (fun x h => List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.1 h)))) ?_
  intro o ho q hq
  simp only [sqcN, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl <;> first | exact GX _ (by omega) | exact GY _ (by omega) | exact GG _ (by omega)

private theorem sf_greaterN_runF (a b gh : List ℕ) (tgt : ℕ) (hab : a.length = b.length) (h1 : 1 ≤ a.length)
    (hgh : gh.length = 3 * a.length - 1) (hnd : (a ++ b ++ gh ++ [tgt]).Nodup) (s : ℕ → Bool)
    (hclean : ∀ q ∈ gh, s q = false) :
    sf_runF (greaterN a b tgt gh) s =
        Function.update s tgt (s tgt ^^ decide (sf_lv s b < sf_lv s a)) ∧
      sf_AndF (greaterN a b tgt gh) s := by
  have hnd' : (a ++ b ++ gh).Nodup := (List.nodup_append.1 hnd).1
  have htg : tgt ∉ a ++ b ++ gh := by
    intro h
    have := (List.nodup_append.1 hnd).2.2 _ h tgt (by simp) 
    exact this rfl
  obtain ⟨hg, hout, hAnd, hFresh⟩ := sf_greater_fwd a b gh hab h1 hgh hnd' s hclean
  set fwd := treeN gh a.length a.reverse b.reverse 0 ++
        sqcN (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1))
          (gq gh (3 * (a.length - 1))) (gq gh (3 * (a.length - 1) + 1)) with hfwd
  have hW := sf_fwd_within a b gh hab h1 hgh
  have htf : tgt ∉ fwd.flatMap NOp.qubits := by
    intro h
    obtain ⟨o, ho, hq⟩ := List.mem_flatMap.1 h
    exact htg (hW o ho tgt hq)
  have htf' : tgt ∉ (NProg.adj fwd).flatMap NOp.qubits := by
    intro h
    obtain ⟨o, ho, hq⟩ := List.mem_flatMap.1 h
    exact htg (within_adj hW o ho tgt hq)
  have hcl : ∀ o ∈ fwd, sf_Cl o := by
    have := sf_greaterN_Cl a b gh tgt hab h1 hgh hnd
    intro o ho
    exact this o (by
      simp only [greaterN, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (List.mem_append.1 (hfwd ▸ ho)))))
  set g := gq gh (3 * (a.length - 1) + 1) with hgdef
  have hgm : g ∈ gh := gq_mem (by omega)
  have hsg : s g = false := hclean g hgm
  have hgt : g ≠ tgt := fun h => htg (h ▸ List.mem_append_right _ hgm)
  have hsT : sf_runF fwd s tgt = s tgt := hout tgt htg
  have hc : decide (sf_lv s b < sf_lv s a) = sf_runF fwd s g := by rw [hg, hsg]; simp
  set sF := sf_runF fwd s with hsF
  set v : Bool := s tgt ^^ decide (sf_lv s b < sf_lv s a) with hv
  have hmid : sf_runF [NOp.x tgt, NOp.cx g tgt] sF = Function.update sF tgt (!(s tgt) ^^ sF g) := by
    simp only [sf_runF_cons, sf_runF_nil, sf_stepF_x, sf_stepF_cx, Function.update_self,
      Function.update_of_ne hgt, hsT]
    simp
  have hmid' : sf_runF [NOp.x tgt, NOp.cx g tgt] sF = Function.update sF tgt (!v) := by
    rw [hmid, hv, hc]; congr 1; cases s tgt <;> cases sF g <;> rfl
  have hback : sf_runF (NProg.adj fwd) (Function.update sF tgt (!v)) = Function.update s tgt (!v) := by
    rw [sf_runF_update _ _ _ _ htf', (sf_adj_runF fwd hcl s).1]
  have hgr : sf_runF (greaterN a b tgt gh) s = Function.update s tgt (!(!v)) := by
    have : greaterN a b tgt gh = fwd ++ [NOp.x tgt, NOp.cx g tgt] ++ NProg.adj fwd ++ [NOp.x tgt] := rfl
    rw [this]
    simp only [sf_runF_append, ← hsF, hmid', hback]
    simp [sf_stepF_x]
  refine ⟨by rw [hgr]; simp, ?_⟩
  have : greaterN a b tgt gh = fwd ++ [NOp.x tgt, NOp.cx g tgt] ++ NProg.adj fwd ++ [NOp.x tgt] := rfl
  rw [this]
  simp only [sf_AndF_append, sf_runF_append, ← hsF, hmid']
  refine ⟨⟨⟨hAnd, ?_⟩, ?_⟩, ?_⟩
  · simp [sf_AndF]
  · rw [sf_AndF_update _ _ _ _ htf']
    exact (sf_AndF_adj_iff fwd hcl s).2 hFresh
  · simp [sf_AndF]

end U4Proof

open U4Proof in
/-- **C1.** -/
theorem sf_GreaterKet (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : GreaterKet qs := by
  intro a b gh tgt hab h1 hgh hnd x hg0
  have hab' : a.qubits.length = b.qubits.length := hab
  have h1' : 1 ≤ a.qubits.length := h1
  have hgh' : gh.qubits.length = 3 * a.qubits.length - 1 := hgh
  have hlv : ∀ r : Reg, sf_lv (sf_bits x) r.qubits = RegEncoding.toNat r x := by
    intro r
    refine sf_lv_ext _ _ _ (sf_toNat_lt r x) (fun i hi => ?_)
    rw [sf_bits_apply]
    exact sf_bit_gq_toNat r x i hi
  have hclean : ∀ q ∈ gh.qubits, sf_bits x q = false := fun q hq => by
    rw [sf_bits_apply]; exact (sf_toNat_eq_zero_iff gh x).1 hg0 q hq
  obtain ⟨hr, hand⟩ := sf_greaterN_runF a.qubits b.qubits gh.qubits tgt hab' h1' hgh' hnd (sf_bits x) hclean
  have hcl := sf_greaterN_Cl a.qubits b.qubits gh.qubits tgt hab' h1' hgh' hnd
  obtain ⟨k1, k2⟩ := sf_ket_and (qs := qs) _ hcl x hand
  refine ⟨?_, k2⟩
  rw [k1]; congr 1
  apply sf_runB_eq_of_bits
  intro q
  rw [hr, hlv, hlv, sf_bit_wq]
  by_cases h : q = tgt
  · subst h
    simp only [Function.update_self, ite_true, sf_bits_apply]
  · simp [h]

namespace U4Proof

private theorem sf_wl_facts (n m N g t : ℕ) (hN : N < 2 ^ n) (ht : t < 2 ^ m)
    (hwc : u4Wc n m N g = n + g + 2) :
    sf_wl n m N g ≤ n + g + 2 ∧
      ((sf_wl n m N g = 0 ∧ U4.Bg N m g t = 0) ∨
        (1 ≤ sf_wl n m N g ∧ -(2 : ℤ) ^ (sf_wl n m N g - 1) ≤ U4.Bg N m g t ∧
          U4.Bg N m g t < 2 ^ (sf_wl n m N g - 1))) := by
  obtain ⟨h1, -, h3, h4⟩ := sf_rowplan n m N g t hN ht hwc
  unfold sf_wl
  rcases hr : u4RowPlan n m N g with _ | ⟨r0, rs⟩
  · simp only [hr] at h4
    refine ⟨by simp, Or.inl ⟨by simp, ?_⟩⟩
    rw [← h4]; simp [sf_Sk]
  · simp only [hr] at h1 h3 h4
    set rows := r0 :: rs with hrows
    have hlen : 0 < rows.length := by simp [hrows]
    have hlast : (rows.map U4Row.w).getLastD 0 = (rows.getD (rows.length - 1) ⟨0, true, 0⟩).w := by
      have e1 : rows.getD (rows.length - 1) ⟨0, true, 0⟩ = rows.getLast (by simp [hrows]) := by
        rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by simp [hrows])]
      rw [e1, List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast (by simp [hrows])]
      rfl
    rw [hlast]
    obtain ⟨a1, -, a3⟩ := h1 (rows.length - 1) (by omega)
    obtain ⟨b1, b2⟩ := h3 rows.length hlen le_rfl
    rw [h4] at b1 b2
    exact ⟨a3, Or.inr ⟨a1, b1, b2⟩⟩

private theorem sf_lv_top (s : ℕ → Bool) (l : List ℕ) (k : ℕ) (hl : l.length = k + 1) :
    sf_lv s l = sf_lv s (l.take k) + 2 ^ k * (s (gq l k)).toNat := by
  have : l = l.take k ++ [gq l k] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp only [List.length_append, List.length_take, List.length_singleton, hl] at h2
      rw [List.getElem_append]
      by_cases hik : i < k
      · simp [hik]
        intro h; omega
      · have : i = k := by omega
        subst this
        simp [hl, gq, List.getD_eq_getElem?_getD]
  conv_lhs => rw [this]
  rw [sf_lv_append]
  simp [sf_lv_cons, sf_lv_nil, hl]

private theorem sf_xx_xx (a b : ℕ) (s : ℕ → Bool) :
    sf_runF [NOp.x b, NOp.x a] (sf_runF [NOp.x a, NOp.x b] s) = s := by
  funext q
  simp only [sf_runF_cons, sf_runF_nil, sf_stepF_x, Function.update_apply]
  by_cases h1 : q = a <;> by_cases h2 : q = b <;> simp [h1, h2] <;> subst_vars <;> simp_all

private theorem sf_ext_ext' (acc : List ℕ) (hnd : acc.Nodup) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ acc.length) (s : ℕ → Bool) :
    sf_runF (extendN acc a b) (sf_runF (extendN acc a b) s) = s := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [extendN]
  · exact sf_ext_ext acc hnd a b ha hab hb s

private theorem sf_ext_mem' (acc : List ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ acc.length) :
    ∀ q ∈ (extendN acc a b).flatMap NOp.qubits, q ∈ acc := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [extendN]
  · exact sf_ext_mem acc a b hab hb ha

private theorem sf_ext_noAdj (acc : List ℕ) (a b : ℕ) :
    ∀ o ∈ extendN acc a b, ∀ c₁ c₂ t v₁ v₂, o ≠ NOp.andAdj c₁ c₂ t v₁ v₂ := by
  intro o ho
  unfold extendN at ho
  split_ifs at ho
  · simp at ho
  · simp only [List.mem_map] at ho
    obtain ⟨t, -, rfl⟩ := ho
    intros; simp

private theorem sf_gq_rhs (rp dc : List ℕ) (g n : ℕ) (hrp : rp.length = g + 1) (hdc : dc.length = n + 1) :
    gq (rp.take g ++ dc ++ rp.drop g) (n + g + 1) = gq rp g := by
  have h1 : (rp.take g ++ dc).length = n + g + 1 := by simp [hrp, hdc]; omega
  simp only [gq, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), h1, Nat.sub_self, List.getElem?_drop, Nat.add_zero]

private theorem sf_top_arith (k U : ℕ) (hU : U < 2 * 2 ^ k) :
    U % 2 ^ k + 2 ^ k * (!U.testBit k).toNat = if U < 2 ^ k then U + 2 ^ k else U - 2 ^ k := by
  have hP : 0 < 2 ^ k := by positivity
  by_cases h : U < 2 ^ k
  · rw [ite_eq_left h, Nat.testBit_lt_two_pow h, Nat.mod_eq_of_lt h]; simp
  · rw [ite_eq_right h]
    have hd : U / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have ht : U.testBit k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hd]; simp
    have := Nat.div_add_mod U (2 ^ k)
    rw [hd] at this
    rw [ht]; simp; omega

private theorem sf_u4BodyN_decomp (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ) :
    u4BodyN n m N g dc work flag acc rp gh =
      sf_fwdRows n m N g work acc gh ++ extendN acc (sf_wl n m N g) (u4Wc n m N g) ++
        [NOp.x (gq acc (u4Wc n m N g - 1)), NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1))] ++
        greaterN (acc.take (u4Wc n m N g)) ((rp.take g ++ dc ++ rp.drop g).take (u4Wc n m N g)) flag gh ++
        [NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1)), NOp.x (gq acc (u4Wc n m N g - 1))] ++
        shrinkN acc (sf_wl n m N g) (u4Wc n m N g) ++ sf_revRows n m N g work acc gh := by
  rfl

private theorem sf_biased (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool)
    (hacc : sf_AccIs s acc (sf_wl n m N g) (((U4.Bg N m g (sf_lv s work)) % 2 ^ (sf_wl n m N g)).toNat))
    (hrp : ∀ q ∈ rp, s q = false) :
    let wc := u4Wc n m N g
    let rhs := rp.take g ++ dc ++ rp.drop g
    let s1 := sf_runF (extendN acc (sf_wl n m N g) wc ++
      [NOp.x (gq acc (wc - 1)), NOp.x (gq rhs (wc - 1))]) s
    ((sf_lv s1 (rhs.take wc) < sf_lv s1 (acc.take wc)) ↔
        ((sf_lv s dc : ℤ) * 2 ^ g < U4.Bg N m g (sf_lv s work))) ∧
      (∀ q, q ∉ acc ++ rp → s1 q = s q) ∧
      (∀ s2 : ℕ → Bool, (∀ q ∈ acc ++ rp, s2 q = s1 q) →
        (∀ q ∈ acc ++ rp, sf_runF ([NOp.x (gq rhs (wc - 1)), NOp.x (gq acc (wc - 1))] ++
            shrinkN acc (sf_wl n m N g) wc) s2 q = s q) ∧
        sf_AndF ([NOp.x (gq rhs (wc - 1)), NOp.x (gq acc (wc - 1))] ++
            shrinkN acc (sf_wl n m N g) wc) s2) ∧
      sf_AndF (extendN acc (sf_wl n m N g) wc ++
        [NOp.x (gq acc (wc - 1)), NOp.x (gq rhs (wc - 1))]) s := by
  intro wc rhs s1
  obtain ⟨hN, hn, hm, hdc, hwk, hwc, hacl, hrpl, hghl, hnd, hfl⟩ := h
  have hlt : sf_lv s work < 2 ^ m := hwk ▸ sf_lv_lt s work
  obtain ⟨hwl, hS⟩ := sf_wl_facts n m N g (sf_lv s work) hN hlt hwc
  have hwcv : wc = n + g + 2 := hwc
  have hrhsl : rhs.length = wc := by simp [rhs, hrpl, hdc, hwcv]; omega
  have hrt : rhs.take wc = rhs := List.take_of_length_le (by omega)
  have hat : acc.take wc = acc := List.take_of_length_le (by omega)
  have hy : gq rhs (wc - 1) = gq rp g := by
    have := sf_gq_rhs rp dc g n hrpl hdc
    rw [show wc - 1 = n + g + 1 by omega]; exact this
  have hacc_nd : acc.Nodup := by
    simp only [List.nodup_append] at hnd; tauto
  have hrp_nd : rp.Nodup := by
    simp only [List.nodup_append] at hnd; tauto
  have hs1def : s1 = sf_runF (extendN acc (sf_wl n m N g) wc ++
      [NOp.x (gq acc (wc - 1)), NOp.x (gq rhs (wc - 1))]) s := rfl
  have hnd' := hnd
  simp only [List.nodup_append] at hnd'
  have hdisj1 : ∀ q ∈ acc, q ∉ rp := by
    intro q hq hq'
    exact hnd'.1.2.2 q (by simp [hq]) q hq' rfl
  have hdisj2 : ∀ q ∈ dc, q ∉ acc ∧ q ∉ rp := by
    intro q hq
    exact ⟨fun h => hnd'.1.1.2.2 q (by simp [hq]) q h rfl, fun h => hnd'.1.2.2 q (by simp [hq]) q h rfl⟩
  have hwlc : sf_wl n m N g ≤ wc := by omega
  generalize hwldef : sf_wl n m N g = wl at *
  generalize hSdef : U4.Bg N m g (sf_lv s work) = S at *
  have hzmem : gq acc (wc - 1) ∈ acc := sf_gq_mem _ _ (by omega)
  have hymem : gq rp g ∈ rp := sf_gq_mem _ _ (by omega)
  have hzy : gq acc (wc - 1) ≠ gq rp g := fun e => hdisj1 _ hzmem (e ▸ hymem)
  rw [hy] at hs1def
  obtain ⟨z, hz⟩ : ∃ z, gq acc (wc - 1) = z := ⟨_, rfl⟩
  obtain ⟨y, hyy⟩ : ∃ y, gq rp g = y := ⟨_, rfl⟩
  rw [hz, hyy] at hzy
  rw [hz] at hzmem
  rw [hyy] at hymem
  rw [hz, hyy] at hs1def
  rw [hy, hz, hyy]
  set E := extendN acc wl wc with hE
  have hEq : ∀ q, q ∉ acc → sf_runF E s q = s q := fun q hq =>
    sf_runF_of_not_mem _ _ _ (fun h => hq (sf_ext_mem' acc wl wc hwlc (by omega) q h))
  have hs1 : ∀ q, s1 q = if q = y then !s y else if q = z then
      !(sf_runF E s z) else sf_runF E s q := by
    intro q
    rw [hs1def]
    simp only [sf_runF_append, sf_runF_cons, sf_runF_nil, sf_stepF_x, Function.update_apply]
    by_cases h1 : q = y
    · simp [h1, hzy.symm, hEq _ (fun h => hdisj1 _ h hymem)]
    · by_cases h2 : q = z
      · simp [h2, hzy]
      · simp [h1, h2]
  have hs1o : ∀ q, q ∉ acc → q ≠ y → s1 q = s q := by
    intro q hq hqy
    rw [hs1, ite_eq_right hqy, ite_eq_right (fun e => hq (by rw [e]; exact hzmem)), hEq q hq]
  have hs1y : s1 y = true := by
    rw [hs1, ite_eq_left rfl, hrp _ hymem]; rfl
  have hwc2 : 2 ≤ wc := by omega
  have hPS : -(2 : ℤ) ^ (wc - 1) ≤ S ∧ S < 2 ^ (wc - 1) := by
    rcases hS with ⟨_, h0⟩ | ⟨h1, h2, h3⟩
    · rw [h0]; have : (0 : ℤ) < 2 ^ (wc - 1) := by positivity
      constructor <;> linarith
    · have : (2 : ℤ) ^ (wl - 1) ≤ 2 ^ (wc - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      constructor <;> linarith
  have hbitsE : ∀ i < wc, sf_runF E s (gq acc i) = ((S % 2 ^ wc).toNat).testBit i := by
    intro i hi
    rcases hS with ⟨hw0, h0⟩ | ⟨h1, h2, h3⟩
    · have : E = [] := by rw [hE, hw0]; simp [extendN]
      rw [this, h0]
      simp only [sf_runF_nil, Int.zero_emod, Int.toNat_zero, Nat.zero_testBit]
      exact hacc.2 i (by omega) (by omega)
    · rw [hE, sf_ext_run acc hacc_nd wl wc h1 hwlc (by omega) s (gq acc i),
        sf_signext wl wc S h1 hwlc h2 h3 i hi]
      by_cases hiw : i < wl
      · have hnm : ¬ (gq acc i ∈ (List.range (wc - wl)).map (fun t => gq acc (wl + t))) := by
          simp only [List.mem_map, List.mem_range, not_exists, not_and]
          intro t ht e
          rw [sf_gq_inj acc hacc_nd _ _ (by omega) (by omega)] at e; omega
        rw [decide_eq_false hnm, Bool.and_false, Bool.xor_false, hacc.1 i hiw, ite_eq_left hiw]
      · have hm : gq acc i ∈ (List.range (wc - wl)).map (fun t => gq acc (wl + t)) := by
          simp only [List.mem_map, List.mem_range]
          exact ⟨i - wl, by omega, by congr 1; omega⟩
        rw [decide_eq_true hm, Bool.and_true, hacc.2 i (by omega) (by omega), hacc.1 (wl - 1) (by omega),
          ite_eq_right hiw, Bool.false_xor]
  have hs1b : ∀ i < wc, s1 (gq acc i) = (((S % 2 ^ wc).toNat).testBit i ^^ decide (i = wc - 1)) := by
    intro i hi
    have hmem : gq acc i ∈ acc := sf_gq_mem _ _ (by omega)
    rw [hs1, ite_eq_right (fun e => hdisj1 _ hmem (by rw [e]; exact hymem))]
    by_cases hiz : i = wc - 1
    · subst hiz
      rw [ite_eq_left (by rw [hz])]
      have := hbitsE (wc - 1) (by omega)
      rw [hz] at this
      rw [this]; simp
    · have : gq acc i ≠ z := by
        rw [← hz]; intro e
        exact hiz ((sf_gq_inj acc hacc_nd _ _ (by omega) (by omega)).1 e)
      rw [ite_eq_right this, hbitsE i hi]; simp [hiz]
  have hUlt : ((S % 2 ^ wc).toNat) < 2 * 2 ^ (wc - 1) := by
    have h1 : S % 2 ^ wc < 2 ^ wc := Int.emod_lt_of_pos _ (by positivity)
    have h2 : (2 : ℤ) ^ wc = 2 * 2 ^ (wc - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : (2 : ℤ) * 2 ^ (wc - 1) = ((2 * 2 ^ (wc - 1) : ℕ) : ℤ) := by push_cast; rfl
    have h4 := Int.emod_nonneg S (show (2 : ℤ) ^ wc ≠ 0 by positivity)
    omega
  have hUint : (((S % 2 ^ wc).toNat : ℕ) : ℤ) = if 0 ≤ S then S else S + 2 * 2 ^ (wc - 1) := by
    have h2 : (2 : ℤ) ^ wc = 2 * 2 ^ (wc - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 := Int.emod_nonneg S (show (2 : ℤ) ^ wc ≠ 0 by positivity)
    rw [Int.toNat_of_nonneg h4]
    split_ifs with h0
    · exact Int.emod_eq_of_lt h0 (by rw [h2]; linarith [hPS.2])
    · rw [← h2, ← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by rw [h2]; linarith [hPS.1]) (by rw [h2]; linarith [hPS.1])
  obtain ⟨Pn, hPn⟩ : ∃ Pn : ℕ, Pn = 2 ^ (wc - 1) := ⟨_, rfl⟩
  have hPnZ : ((Pn : ℕ) : ℤ) = 2 ^ (wc - 1) := by rw [hPn]; push_cast; rfl
  have hlvacc : sf_lv s1 (acc.take wc) = (S + Pn).toNat := by
    rw [hat]
    have hlen : acc.length = (wc - 1) + 1 := by omega
    rw [sf_lv_top s1 acc (wc - 1) hlen]
    have hl : (acc.take (wc - 1)).length = wc - 1 := by simp; omega
    have h1 : sf_lv s1 (acc.take (wc - 1)) = ((S % 2 ^ wc).toNat) % 2 ^ (wc - 1) := by
      apply sf_lv_ext
      · rw [hl]; exact Nat.mod_lt _ (by positivity)
      · intro i hi
        rw [hl] at hi
        rw [sf_gq_take _ _ _ hi, hs1b i (by omega), Nat.testBit_mod_two_pow]
        simp [show i ≠ wc - 1 by omega, hi]
    have h2 : s1 (gq acc (wc - 1)) = !((S % 2 ^ wc).toNat).testBit (wc - 1) := by
      rw [hs1b (wc - 1) (by omega)]; simp
    rw [h1, h2, sf_top_arith (wc - 1) _ hUlt, ← hPn]
    have hPpos : 0 < Pn := by rw [hPn]; positivity
    rw [← hPn] at hUlt
    split_ifs at hUint with h0
    · rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega)]; omega
  have hdrop : rp.drop g = [y] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    have : rp.drop (g + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, ← hyy, gq, List.getD_eq_getElem _ _ (by omega)]
  have hytake : y ∉ rp.take g := by
    intro hy'
    have hnd2 := hrp_nd
    rw [← List.take_append_drop g rp, List.nodup_append] at hnd2
    exact hnd2.2.2 y hy' y (by rw [hdrop]; simp) rfl
  have hlvrhs : sf_lv s1 (rhs.take wc) = sf_lv s dc * 2 ^ g + Pn := by
    rw [hrt]
    show sf_lv s1 (rp.take g ++ dc ++ rp.drop g) = _
    rw [sf_lv_append, sf_lv_append, hdrop]
    have h0 : sf_lv s1 (rp.take g) = 0 := by
      apply sf_lv_zero
      intro q hq
      have hqr : q ∈ rp := List.mem_of_mem_take hq
      rw [hs1o q (fun h => hdisj1 _ h hqr) (fun e => hytake (e ▸ hq)), hrp q hqr]
    have h1 : sf_lv s1 dc = sf_lv s dc := by
      apply sf_lv_congr
      intro q hq
      exact hs1o q (hdisj2 q hq).1 (fun e => (hdisj2 q hq).2 (by rw [e]; exact hymem))
    have h2 : sf_lv s1 [y] = 1 := by
      rw [sf_lv_cons, sf_lv_nil, hs1y]; rfl
    have hl1 : (rp.take g).length = g := by simp; omega
    rw [h0, h1, h2, hl1]
    simp only [List.length_append, hl1, hdc]
    rw [hPn, show wc - 1 = g + (n + 1) by omega, pow_add]
    ring
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = sf_lv s dc * 2 ^ g := ⟨_, rfl⟩
  have hRZ : ((sf_lv s dc : ℤ)) * 2 ^ g = (R : ℤ) := by rw [hR]; push_cast; rfl
  have hQ : ∀ q ∈ ([NOp.x y, NOp.x z] ++ extendN acc wl wc).flatMap NOp.qubits, q ∈ acc ++ rp := by
    intro q hq
    simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil, NOp.qubits,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact List.mem_append_right _ hymem
    · exact List.mem_append_left _ hzmem
    · exact List.mem_append_left _ (sf_ext_mem' acc wl wc hwlc (by omega) q hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlvrhs, hlvacc, hRZ, ← hR]
    omega
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    exact hs1o q hq.1 (fun e => hq.2 (by rw [e]; exact hymem))
  · intro s2 hs2
    have hrun : sf_runF ([NOp.x y, NOp.x z] ++ extendN acc wl wc) s1 = s := by
      rw [hs1def, sf_runF_append, sf_runF_append, sf_xx_xx z y]
      exact sf_ext_ext' acc hacc_nd wl wc hwlc (by omega) s
    refine ⟨?_, ?_⟩
    · intro q hq
      have : sf_runF ([NOp.x y, NOp.x z] ++ extendN acc wl wc) s2 q =
          sf_runF ([NOp.x y, NOp.x z] ++ extendN acc wl wc) s1 q := by
        by_cases hqQ : q ∈ ([NOp.x y, NOp.x z] ++ extendN acc wl wc).flatMap NOp.qubits
        · exact sf_runF_congr _ s2 s1 (fun q hq => hs2 q (hQ q hq)) q hqQ
        · rw [sf_runF_of_not_mem _ _ _ hqQ, sf_runF_of_not_mem _ _ _ hqQ]; exact hs2 q hq
      rw [show shrinkN acc wl wc = extendN acc wl wc from rfl, this, hrun]
    · apply sf_AndF_of_noAdj
      intro o ho
      rw [show shrinkN acc wl wc = extendN acc wl wc from rfl] at ho
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (rfl | rfl) | ho
      · intros; simp
      · intros; simp
      · exact sf_ext_noAdj acc wl wc o ho
  · apply sf_AndF_of_noAdj
    intro o ho
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ho | rfl | rfl
    · exact sf_ext_noAdj acc wl wc o ho
    · intros; simp
    · intros; simp
/-! ## N12: rows forward and backward -/

/-! ## N12 helpers: sign extension arithmetic -/

private theorem sf_hb (S : ℤ) (a b j : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b) (hlo : -(2:ℤ) ^ (a - 1) ≤ S)
    (hhi : S < 2 ^ (a - 1)) (hj1 : a - 1 ≤ j) (hj2 : j < b) :
    (S % 2 ^ b).toNat.testBit j = decide (S < 0) := by
  have hP : (2:ℕ) ^ (a - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have hB : (2:ℕ) ^ b = 2 ^ j * 2 ^ (b - j) := by rw [← pow_add]; congr 1; omega
  have hbj : 2 ≤ (2:ℕ) ^ (b - j) := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPz : ((2:ℕ) ^ (a - 1) : ℤ) ≤ ((2:ℕ) ^ j : ℤ) := by exact_mod_cast hP
  have hBz : ((2:ℕ) ^ b : ℤ) = ((2:ℕ) ^ j : ℤ) * ((2:ℕ) ^ (b - j) : ℤ) := by exact_mod_cast hB
  push_cast at hPz hBz
  rcases lt_or_ge S 0 with hS | hS
  · have hm : S % 2 ^ b = S + 2 ^ b := by
      rw [← Int.add_mul_emod_self_left S (2 ^ b) 1, mul_one]
      apply Int.emod_eq_of_lt
      · nlinarith
      · linarith
    rw [hm, decide_eq_true hS, Nat.testBit_eq_decide_div_mod_eq]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, S + 2 ^ b = (x : ℤ) := ⟨(S + 2 ^ b).toNat, by
      rw [Int.toNat_of_nonneg]; nlinarith⟩
    rw [hx, Int.toNat_natCast]
    have hx1 : x < 2 ^ b := by
      have : (x:ℤ) < 2 ^ b := by linarith
      exact_mod_cast this
    have hx2 : 2 ^ b - 2 ^ j ≤ x := by
      have h4 : ((2 ^ b : ℕ) : ℤ) ≤ ((x + 2 ^ j : ℕ) : ℤ) := by push_cast; linarith
      have h4' := Int.ofNat_le.mp h4
      have h3 : 2 ^ j ≤ 2 ^ b := by rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hq : x / 2 ^ j = 2 ^ (b - j) - 1 := by
      rw [Nat.div_eq_iff (by positivity)]
      constructor
      · rw [Nat.sub_mul, one_mul, mul_comm, ← hB]; omega
      · rw [Nat.sub_mul, one_mul, mul_comm, ← hB, Nat.sub_add_cancel]; omega
        rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [hq]
    have : 2 ^ (b - j) % 2 = 0 := by
      rw [show b - j = (b - j - 1) + 1 by omega, pow_succ]; simp
    simp; omega
  · have hm : S % 2 ^ b = S := by
      apply Int.emod_eq_of_lt hS
      have : (2:ℤ) ^ j < 2 ^ b := by
        rw [hBz]; have : (2:ℤ) ≤ 2 ^ (b - j) := by exact_mod_cast hbj
        nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) j]
      linarith
    rw [hm, decide_eq_false (by omega)]
    apply Nat.testBit_eq_false_of_lt
    have : S < 2 ^ j := by linarith
    have : (S.toNat : ℤ) < ((2 ^ j : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hS]; push_cast; exact this
    exact_mod_cast this

private theorem sf_lowbits (S : ℤ) (a b j : ℕ) (hab : a ≤ b) (hj : j < a) :
    (S % 2 ^ b).toNat.testBit j = (S % 2 ^ a).toNat.testBit j := by
  have h : (S % 2 ^ b).toNat % 2 ^ a = (S % 2 ^ a).toNat := by
    have h0 : (0:ℤ) ≤ S % 2 ^ b := Int.emod_nonneg _ (by positivity)
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hab)
  rw [← h, Nat.testBit_mod_two_pow]; simp [hj]

/-- Fit of a signed value in `a` bits (`a = 0` only for `0`). -/
private def sf_fits (S : ℤ) (a : ℕ) : Prop := (a = 0 → S = 0) ∧ (1 ≤ a → -(2:ℤ) ^ (a - 1) ≤ S ∧ S < 2 ^ (a - 1))

private theorem sf_E_ext_run (acc : List ℕ) (hacc : acc.Nodup) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ acc.length) (s : ℕ → Bool) :
    (∀ q, q ∉ acc → sf_runF (extendN acc a b) s q = s q) ∧
      ∀ i < acc.length, sf_runF (extendN acc a b) s (gq acc i) =
        (s (gq acc i) ^^ (s (gq acc (a - 1)) && decide (a ≤ i ∧ i < b))) := by
  have hE : extendN acc a b = (List.range (b - a)).map fun t => NOp.cx (gq acc (a - 1)) (gq acc (a + t)) := by
    simp [extendN, show a ≠ 0 by omega]
  have hnd : ((List.range (b - a)).map fun t => gq acc (a + t)).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range)
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    have := (sf_gq_inj acc hacc (a + x) (a + y) (by omega) (by omega)).mp hxy
    omega
  have hc : gq acc (a - 1) ∉ (List.range (b - a)).map fun t => gq acc (a + t) := by
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro t ht h
    have := (sf_gq_inj acc hacc (a + t) (a - 1) (by omega) (by omega)).mp h
    omega
  rw [hE]
  refine ⟨fun q hq => ?_, fun i hi => ?_⟩
  · have : q ∉ (List.range (b - a)).map fun t => gq acc (a + t) := by
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro t ht h; exact hq (h ▸ sf_gq_mem acc _ (by omega))
    rw [sf_u3_runF_mapcx _ _ _ hnd hc, decide_eq_false this, Bool.and_false, Bool.xor_false]
  · rw [sf_u3_runF_mapcx _ _ _ hnd hc]
    congr 2
    apply decide_eq_decide.mpr
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, h⟩
      have := (sf_gq_inj acc hacc (a + t) i (by omega) hi).mp h
      omega
    · rintro ⟨h1, h2⟩; exact ⟨i - a, by omega, by congr 1; omega⟩

private theorem sf_E_ext_noAdj (acc : List ℕ) (a b : ℕ) (s : ℕ → Bool) : sf_AndF (extendN acc a b) s := by
  apply sf_AndF_of_noAdj
  intro o ho c₁ c₂ t v₁ v₂ h
  unfold extendN at ho
  split_ifs at ho
  · simp at ho
  · simp only [List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho; cases h

private theorem sf_ext_frame (acc : List ℕ) (hacc : acc.Nodup) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ acc.length) (s : ℕ → Bool) (q : ℕ) (hq : q ∉ acc) :
    sf_runF (extendN acc a b) s q = s q := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp [extendN]
  · exact (sf_E_ext_run acc hacc a b h0 hab hb s).1 q hq

/-- Sign-extend from `a` to `b` bits. -/
private theorem sf_ext_up (acc : List ℕ) (hacc : acc.Nodup) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ acc.length) (S : ℤ) (hS : sf_fits S a) (s : ℕ → Bool)
    (hs : sf_AccIs s acc a (S % 2 ^ a).toNat) :
    sf_AccIs (sf_runF (extendN acc a b) s) acc b (S % 2 ^ b).toNat := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have hS0 := hS.1 rfl; subst hS0
    simp only [extendN, ite_true, sf_runF_nil]
    refine ⟨fun i hi => ?_, fun i _ hi => hs.2 i (Nat.zero_le _) hi⟩
    rw [hs.2 i (Nat.zero_le _) (by omega)]; simp
  · obtain ⟨hlo, hhi⟩ := hS.2 h0
    have hr := (sf_E_ext_run acc hacc a b h0 hab hb s).2
    refine ⟨fun i hi => ?_, fun i hi hi2 => ?_⟩
    · rw [hr i (by omega)]
      by_cases hia : i < a
      · rw [hs.1 i hia, sf_lowbits S a b i hab hia]; simp [show ¬ a ≤ i by omega]
      · rw [hs.2 i (by omega) (by omega), hs.1 (a - 1) (by omega), sf_hb S a b i h0 hab hlo hhi (by omega) hi,
          sf_hb S a a (a - 1) h0 le_rfl hlo hhi le_rfl (by omega)]
        simp [show a ≤ i by omega, hi]
    · rw [hr i hi2, hs.2 i (by omega) hi2]; simp [show ¬ i < b by omega]

/-- Undo a sign extension from `a` to `b` bits. -/
private theorem sf_ext_down (acc : List ℕ) (hacc : acc.Nodup) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ acc.length) (S : ℤ) (hS : sf_fits S a) (s : ℕ → Bool)
    (hs : sf_AccIs s acc b (S % 2 ^ b).toNat) :
    sf_AccIs (sf_runF (extendN acc a b) s) acc a (S % 2 ^ a).toNat := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have hS0 := hS.1 rfl; subst hS0
    simp only [extendN, ite_true, sf_runF_nil]
    refine ⟨fun i hi => absurd hi (by omega), fun i _ hi => ?_⟩
    by_cases hib : i < b
    · rw [hs.1 i hib]; simp
    · exact hs.2 i (by omega) hi
  · obtain ⟨hlo, hhi⟩ := hS.2 h0
    have hr := (sf_E_ext_run acc hacc a b h0 hab hb s).2
    refine ⟨fun i hi => ?_, fun i hi hi2 => ?_⟩
    · rw [hr i (by omega), hs.1 i (by omega), sf_lowbits S a b i hab hi]; simp [show ¬ a ≤ i by omega]
    · rw [hr i hi2]
      by_cases hib : i < b
      · rw [hs.1 i hib, hs.1 (a - 1) (by omega), sf_hb S a b i h0 hab hlo hhi (by omega) hib,
          sf_hb S a b (a - 1) h0 hab hlo hhi le_rfl (by omega)]
        simp [hi, hib]
      · rw [hs.2 i (by omega) hi2]; simp [hib]

private theorem sf_not_mem_take (acc : List ℕ) (hacc : acc.Nodup) (w i : ℕ) (hi : w ≤ i) (hi2 : i < acc.length) :
    gq acc i ∉ acc.take w := by
  intro h
  obtain ⟨j, hj, hj2⟩ := List.mem_iff_getElem.mp h
  have hjw : j < w := by simp at hj; omega
  rw [← sf_gq_eq _ _ hj, sf_gq_take _ _ _ hjw] at hj2
  have := (sf_gq_inj acc hacc j i (by simp at hj; omega) hi2).mp hj2
  omega

/-- One row (add or subtract of the operand into `acc.take w`). -/
private theorem sf_row (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool) (w : ℕ)
    (hwl : work.length = m) (hrw : r.w = w) (hw1 : 1 ≤ w) (hwa : w ≤ acc.length)
    (hwp : w ≤ pd.length) (hwc : w - 1 ≤ car.length) (hig : r.i + g ≤ w)
    (hnd : (work ++ acc ++ pd ++ car).Nodup) (s : ℕ → Bool) (hpd : ∀ q ∈ pd, s q = false)
    (hcar : ∀ q ∈ car, s q = false) (X : ℕ) (hs : sf_AccIs s acc w X) (hX : X < 2 ^ w) :
    sf_AccIs (sf_runF (applyRowN m g work acc pd car r rev) s) acc w
        ((((X : ℤ) + (if (!r.pos) != rev then -1 else 1) *
          ((sf_lv s work * 2 ^ (r.i + g) / 2 ^ m : ℕ) : ℤ)) % 2 ^ w).toNat) ∧
      (∀ q, q ∉ acc → sf_runF (applyRowN m g work acc pd car r rev) s q = s q) ∧
      sf_AndF (applyRowN m g work acc pd car r rev) s := by
  simp only [List.nodup_append, List.mem_append] at hnd
  obtain ⟨⟨⟨hnw, hna, hwa'⟩, hnp, hwp'⟩, hnc, hwc'⟩ := hnd
  have hwpd : (work ++ pd).Nodup := by
    rw [List.nodup_append]; exact ⟨hnw, hnp, fun a ha b hb => hwp' a (Or.inl ha) b hb⟩
  obtain ⟨hAl, hAn, hAm, hAv, -⟩ := sf_operandN m g work pd r hwl (by omega) (by omega) hwpd s hpd
  set A := operandN m g work pd r
  set B := acc.take w
  have hBl : B.length = w := by simp [B]; omega
  have hBm : ∀ q ∈ B, q ∈ acc := fun q hq => List.mem_of_mem_take hq
  have hABC : (A ++ B ++ car).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨hAn, (List.take_sublist _ _).nodup hna, ?_⟩, hnc, ?_⟩
    · intro a ha b hb hab; subst hab
      rcases List.mem_append.mp (hAm a ha) with h | h
      · exact hwa' a h a (hBm a hb) rfl
      · exact hwp' a (Or.inr (hBm a hb)) a h rfl
    · intro a ha b hb hab; subst hab
      rcases ha with ha | ha
      · rcases List.mem_append.mp (hAm a ha) with h | h
        · exact hwc' a (Or.inl (Or.inl h)) a hb rfl
        · exact hwc' a (Or.inr h) a hb rfl
      · exact hwc' a (Or.inl (Or.inr (hBm a ha))) a hb rfl
  have hBv : sf_lv s B = X := by
    apply sf_lv_ext s B X (by rw [hBl]; exact hX)
    intro i hi; rw [hBl] at hi; rw [sf_gq_take _ _ _ hi]; exact hs.1 i hi
  have hcl : ∀ i < w - 1, s (gq car i) = false := fun i hi => hcar _ (sf_gq_mem _ _ (by omega))
  -- final assembly given the value on B
  have fin : ∀ (s' : ℕ → Bool) (Y : ℕ), sf_lv s' B = Y → (∀ q, q ∉ B → s' q = s q) →
      sf_AccIs s' acc w Y ∧ (∀ q, q ∉ acc → s' q = s q) := by
    intro s' Y hY hfr
    refine ⟨⟨fun i hi => ?_, fun i hi hi2 => ?_⟩, fun q hq => hfr q (fun h => hq (hBm q h))⟩
    · rw [← hY, sf_lv_testBit s' B i (by omega), sf_gq_take _ _ _ hi]
    · rw [hfr _ (sf_not_mem_take acc hna w i hi hi2)]; exact hs.2 i hi hi2
  rw [hrw] at hAl
  simp only [applyRowN, hrw]
  by_cases hc : ((!r.pos) != rev) = true
  · simp only [hc, ite_eq_left]
    obtain ⟨h1, h2, h3⟩ := sf_subN_runF A B car w hw1 hAl hBl hwc hABC s hcl
    rw [hAv, hBv] at h1
    have := fin _ _ rfl h2
    refine ⟨?_, this.2, h3⟩
    convert this.1 using 2
    rw [show (X : ℤ) + -1 * ((sf_lv s work * 2 ^ (r.i + g) / 2 ^ m : ℕ) : ℤ) =
      X - ((sf_lv s work * 2 ^ (r.i + g) / 2 ^ m : ℕ) : ℤ) by ring, ← h1, Int.toNat_natCast]
  · simp only [ite_eq_right hc]
    obtain ⟨h1, h2, h3⟩ := sf_addN_runF A B car w hw1 hAl hBl hwc hABC s hcl
    rw [hAv, hBv] at h1
    have := fin _ _ rfl h2
    refine ⟨?_, this.2, h3⟩
    convert this.1 using 2
    rw [h1]
    have : (((sf_lv s work * 2 ^ (r.i + g) / 2 ^ m + X) % 2 ^ w : ℕ) : ℤ) =
        ((X : ℤ) + 1 * ((sf_lv s work * 2 ^ (r.i + g) / 2 ^ m : ℕ) : ℤ)) % 2 ^ w := by
      push_cast; ring_nf
    rw [← this, Int.toNat_natCast]

/-! ## N12: plan bookkeeping -/

private theorem sf_ws_getD (rows : List U4Row) (j : ℕ) :
    (rows.map U4Row.w).getD j 0 = (rows.getD j ⟨0, true, 0⟩).w := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rows[j]? <;> rfl

private theorem sf_getLastD_ws (rows : List U4Row) :
    (rows.map U4Row.w).getLastD 0 =
      if rows.length = 0 then 0 else (rows.getD (rows.length - 1) ⟨0, true, 0⟩).w := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, sf_ws_getD]
  split_ifs with h
  · rw [List.length_eq_zero_iff.mp h]; rfl
  · simp

private theorem sf_Sk_zero (m g t : ℕ) (rows : List U4Row) : sf_Sk m g t rows 0 = 0 := by
  simp [sf_Sk]

private theorem sf_Sk_succ (m g t : ℕ) (rows : List U4Row) (k : ℕ) (hk : k < rows.length) :
    sf_Sk m g t rows (k + 1) = sf_Sk m g t rows k +
      (if (rows.getD k ⟨0, true, 0⟩).pos then (1 : ℤ) else -1) *
        (((t * 2 ^ ((rows.getD k ⟨0, true, 0⟩).i + g)) / 2 ^ m : ℕ) : ℤ) := by
  unfold sf_Sk
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk,
    List.map_append, List.sum_append]
  by_cases h : rows[k].pos <;> simp [h]

/-- Width before row `k`. -/
private def sf_Wp (rows : List U4Row) (k : ℕ) : ℕ := if k = 0 then 0 else (rows.getD (k - 1) ⟨0, true, 0⟩).w

private theorem sf_fits_Sk (m g t : ℕ) (rows : List U4Row)
    (hW : ∀ j < rows.length, 1 ≤ (rows.getD j ⟨0, true, 0⟩).w)
    (hfit : ∀ k, 1 ≤ k → k ≤ rows.length →
        -(2 : ℤ) ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1) ≤ sf_Sk m g t rows k ∧
          sf_Sk m g t rows k < 2 ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1))
    (k : ℕ) (hk : k ≤ rows.length) : sf_fits (sf_Sk m g t rows k) (sf_Wp rows k) := by
  unfold sf_Wp
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; exact ⟨fun _ => sf_Sk_zero m g t rows, fun h => absurd h (by simp)⟩
  · simp only [show k ≠ 0 by omega, ite_false]
    have := hW (k - 1) (by omega)
    exact ⟨fun h => absurd h (by omega), fun _ => hfit k h0 hk⟩

private theorem sf_Wp_le (rows : List U4Row)
    (hmono : ∀ j, j + 1 < rows.length → (rows.getD j ⟨0, true, 0⟩).w ≤ (rows.getD (j + 1) ⟨0, true, 0⟩).w)
    (k : ℕ) (hk : k < rows.length) : sf_Wp rows k ≤ (rows.getD k ⟨0, true, 0⟩).w := by
  unfold sf_Wp
  split_ifs with h
  · omega
  · have := hmono (k - 1) (by omega); rwa [show k - 1 + 1 = k by omega] at this

private theorem sf_val_step (S : ℤ) (w : ℕ) (σ v : ℤ) :
    ((((S % 2 ^ w).toNat : ℕ) : ℤ) + σ * v) % 2 ^ w = (S + σ * v) % 2 ^ w := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_add_emod]

private theorem sf_toNat_emod_lt (S : ℤ) (w : ℕ) : (S % 2 ^ w).toNat < 2 ^ w := by
  have h0 := Int.emod_nonneg S (by positivity : (2:ℤ) ^ w ≠ 0)
  have h1 := Int.emod_lt_of_pos S (by positivity : (0:ℤ) < 2 ^ w)
  have : ((S % 2 ^ w).toNat : ℤ) < ((2 ^ w : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
  exact_mod_cast this

/-- Hypotheses shared by the forward and backward row phases. -/
private structure sf_RowsHyp (m g : ℕ) (work acc pd car gh : List ℕ) (rows : List U4Row) (t : ℕ) : Prop where
  hwl : work.length = m
  hnd : (work ++ acc ++ pd ++ car).Nodup
  hnd2 : (work ++ acc ++ gh).Nodup
  hpd : ∀ q ∈ pd, q ∈ gh
  hcar : ∀ q ∈ car, q ∈ gh
  hW : ∀ j < rows.length, 1 ≤ (rows.getD j ⟨0, true, 0⟩).w ∧
    (rows.getD j ⟨0, true, 0⟩).i + g ≤ (rows.getD j ⟨0, true, 0⟩).w ∧
    (rows.getD j ⟨0, true, 0⟩).w ≤ acc.length ∧ (rows.getD j ⟨0, true, 0⟩).w ≤ pd.length ∧
    (rows.getD j ⟨0, true, 0⟩).w - 1 ≤ car.length
  hmono : ∀ j, j + 1 < rows.length → (rows.getD j ⟨0, true, 0⟩).w ≤ (rows.getD (j + 1) ⟨0, true, 0⟩).w
  hfit : ∀ k, 1 ≤ k → k ≤ rows.length →
    -(2 : ℤ) ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1) ≤ sf_Sk m g t rows k ∧
      sf_Sk m g t rows k < 2 ^ ((rows.getD (k - 1) ⟨0, true, 0⟩).w - 1)

private theorem sf_RowsHyp.acc_nd {m g work acc pd car gh rows t} (H : sf_RowsHyp m g work acc pd car gh rows t) :
    acc.Nodup := by
  have := H.hnd2; simp only [List.nodup_append] at this; exact this.1.2.1

private theorem sf_RowsHyp.gh_acc {m g work acc pd car gh rows t} (H : sf_RowsHyp m g work acc pd car gh rows t)
    (q : ℕ) (hq : q ∈ gh) : q ∉ acc := by
  have := H.hnd2; simp only [List.nodup_append, List.mem_append] at this
  exact fun h => this.2.2 q (Or.inr h) q hq rfl

private theorem sf_RowsHyp.work_out {m g work acc pd car gh rows t} (H : sf_RowsHyp m g work acc pd car gh rows t)
    (q : ℕ) (hq : q ∈ work) : q ∉ acc ++ gh := by
  have := H.hnd2; simp only [List.nodup_append, List.mem_append] at this
  intro h
  rcases List.mem_append.mp h with h | h
  · exact this.1.2.2 q hq q h rfl
  · exact this.2.2 q (Or.inl hq) q h rfl

private theorem sf_fwd_gen (m g : ℕ) (work acc pd car gh : List ℕ) (rows : List U4Row) (s : ℕ → Bool)
    (H : sf_RowsHyp m g work acc pd car gh rows (sf_lv s work))
    (hacc : ∀ q ∈ acc, s q = false) (hgh : ∀ q ∈ gh, s q = false) (k : ℕ) (hk : k ≤ rows.length) :
    let F := (List.range k).flatMap fun ix =>
      extendN acc (if ix = 0 then 0 else (rows.map U4Row.w).getD (ix - 1) 0) ((rows.map U4Row.w).getD ix 0) ++
        applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) false
    sf_AccIs (sf_runF F s) acc (sf_Wp rows k)
        ((sf_Sk m g (sf_lv s work) rows k % 2 ^ (sf_Wp rows k)).toNat) ∧
      (∀ q, q ∉ acc ++ gh → sf_runF F s q = s q) ∧ (∀ q ∈ gh, sf_runF F s q = false) ∧ sf_AndF F s := by
  intro F
  induction k with
  | zero =>
    refine ⟨⟨fun i hi => absurd hi (by simp [sf_Wp]), fun i _ hi => hacc _ (sf_gq_mem _ _ hi)⟩,
      fun q _ => rfl, hgh, trivial⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hF : F = (List.range k).flatMap (fun ix =>
      extendN acc (if ix = 0 then 0 else (rows.map U4Row.w).getD (ix - 1) 0) ((rows.map U4Row.w).getD ix 0) ++
        applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) false) ++
        (extendN acc (sf_Wp rows k) (rows.getD k ⟨0, true, 0⟩).w ++
          applyRowN m g work acc pd car (rows.getD k ⟨0, true, 0⟩) false) := by
      simp only [F, List.range_succ, List.flatMap_append, List.flatMap_singleton, sf_ws_getD, sf_Wp]
    rw [hF]
    set s0 := sf_runF ((List.range k).flatMap (fun ix =>
      extendN acc (if ix = 0 then 0 else (rows.map U4Row.w).getD (ix - 1) 0) ((rows.map U4Row.w).getD ix 0) ++
        applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) false)) s with hs0
    set r := rows.getD k ⟨0, true, 0⟩ with hr
    obtain ⟨hW1, hig, hwa, hwp, hwc⟩ := H.hW k (by omega)
    have hnda := H.acc_nd
    have hle := sf_Wp_le rows H.hmono k (by omega)
    have hfits := sf_fits_Sk m g (sf_lv s work) rows (fun j hj => (H.hW j hj).1) H.hfit k (by omega)
    have e1 := sf_ext_up acc hnda _ _ hle hwa _ hfits s0 h1
    set s1 := sf_runF (extendN acc (sf_Wp rows k) r.w) s0 with hs1
    have fr1 : ∀ q, q ∉ acc → s1 q = s0 q := sf_ext_frame acc hnda _ _ hle hwa s0
    have hwork : sf_lv s1 work = sf_lv s work := by
      apply sf_lv_congr; intro q hq
      have := H.work_out q hq
      rw [fr1 q (fun h => this (List.mem_append_left _ h)), h2 q this]
    have ghc : ∀ q ∈ gh, s1 q = false := fun q hq => by rw [fr1 q (H.gh_acc q hq)]; exact h3 q hq
    obtain ⟨e2, fr2, a2⟩ := sf_row m g work acc pd car r false r.w H.hwl rfl hW1 hwa hwp hwc hig H.hnd s1
      (fun q hq => ghc q (H.hpd q hq)) (fun q hq => ghc q (H.hcar q hq)) _ e1
      (sf_toNat_emod_lt _ _)
    have hWp : sf_Wp rows (k + 1) = r.w := by simp [sf_Wp, hr]
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · rw [hWp, sf_runF_append, sf_runF_append, ← hs0, ← hs1]
      convert e2 using 2
      rw [sf_val_step, sf_Sk_succ _ _ _ _ _ (by omega), hwork, ← hr]
      rcases Bool.eq_false_or_eq_true r.pos with h | h <;> simp [h]
    · simp only [sf_runF_append, ← hs0, ← hs1]
      have hq' : q ∉ acc := fun h => hq (List.mem_append_left _ h)
      rw [fr2 q hq', fr1 q hq', h2 q hq]
    · simp only [sf_runF_append, ← hs0, ← hs1]
      rw [fr2 q (H.gh_acc q hq)]; exact ghc q hq
    · rw [sf_AndF_append, sf_AndF_append, ← hs0]
      exact ⟨h4, sf_E_ext_noAdj _ _ _ _, a2⟩

private theorem sf_rev_gen (m g : ℕ) (work acc pd car gh : List ℕ) (rows : List U4Row) (t : ℕ)
    (H : sf_RowsHyp m g work acc pd car gh rows t) (k : ℕ) (hk : k ≤ rows.length) (s : ℕ → Bool)
    (hwork : sf_lv s work = t)
    (hacc : sf_AccIs s acc (sf_Wp rows k) ((sf_Sk m g t rows k % 2 ^ (sf_Wp rows k)).toNat))
    (hgh : ∀ q ∈ gh, s q = false) :
    let G := (List.range k).reverse.flatMap fun ix =>
      applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) true ++
        shrinkN acc (if ix = 0 then 0 else (rows.map U4Row.w).getD (ix - 1) 0) ((rows.map U4Row.w).getD ix 0)
    (∀ q ∈ acc, sf_runF G s q = false) ∧ (∀ q, q ∉ acc ++ gh → sf_runF G s q = s q) ∧
      (∀ q ∈ gh, sf_runF G s q = false) ∧ sf_AndF G s := by
  intro G
  induction k generalizing s with
  | zero =>
    refine ⟨fun q hq => ?_, fun q _ => rfl, hgh, trivial⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [← sf_gq_eq _ _ hi]; exact hacc.2 i (by simp [sf_Wp]) hi
  | succ k ih =>
    have hG : G = (applyRowN m g work acc pd car (rows.getD k ⟨0, true, 0⟩) true ++
          extendN acc (sf_Wp rows k) (rows.getD k ⟨0, true, 0⟩).w) ++
        (List.range k).reverse.flatMap (fun ix =>
          applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) true ++
            shrinkN acc (if ix = 0 then 0 else (rows.map U4Row.w).getD (ix - 1) 0)
              ((rows.map U4Row.w).getD ix 0)) := by
      simp only [G, List.range_succ, List.reverse_append, List.reverse_singleton,
        sf_ws_getD, sf_Wp, shrinkN, List.cons_append,
        List.nil_append, List.flatMap_cons]
    rw [hG]
    set r := rows.getD k ⟨0, true, 0⟩ with hr
    obtain ⟨hW1, hig, hwa, hwp, hwc⟩ := H.hW k (by omega)
    have hnda := H.acc_nd
    have hle := sf_Wp_le rows H.hmono k (by omega)
    have hfits := sf_fits_Sk m g t rows (fun j hj => (H.hW j hj).1) H.hfit k (by omega)
    have hWp : sf_Wp rows (k + 1) = r.w := by simp [sf_Wp, hr]
    rw [hWp] at hacc
    obtain ⟨e1, fr1, a1⟩ := sf_row m g work acc pd car r true r.w H.hwl rfl hW1 hwa hwp hwc hig H.hnd s
      (fun q hq => hgh q (H.hpd q hq)) (fun q hq => hgh q (H.hcar q hq)) _ hacc (sf_toNat_emod_lt _ _)
    set s1 := sf_runF (applyRowN m g work acc pd car r true) s with hs1
    have e1' : sf_AccIs s1 acc r.w ((sf_Sk m g t rows k % 2 ^ r.w).toNat) := by
      convert e1 using 2
      rw [sf_val_step, sf_Sk_succ _ _ _ _ _ (by omega), hwork, ← hr]
      rcases Bool.eq_false_or_eq_true r.pos with h | h <;> simp [h]
    have e2 := sf_ext_down acc hnda _ _ hle hwa _ hfits s1 e1'
    set s2 := sf_runF (extendN acc (sf_Wp rows k) r.w) s1 with hs2
    have fr2 : ∀ q, q ∉ acc → s2 q = s1 q := sf_ext_frame acc hnda _ _ hle hwa s1
    have fr : ∀ q, q ∉ acc → s2 q = s q := fun q hq => by rw [fr2 q hq, fr1 q hq]
    have hwork2 : sf_lv s2 work = t := by
      rw [← hwork]; apply sf_lv_congr; intro q hq
      exact fr q (fun h => H.work_out q hq (List.mem_append_left _ h))
    have ghc : ∀ q ∈ gh, s2 q = false := fun q hq => by rw [fr q (H.gh_acc q hq)]; exact hgh q hq
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) s2 hwork2 e2 ghc
    simp only [sf_runF_append, sf_AndF_append, ← hs1, ← hs2]
    refine ⟨i1, fun q hq => ?_, i3, ⟨a1, sf_E_ext_noAdj _ _ _ _⟩, i4⟩
    rw [i2 q hq, fr q (fun h => hq (List.mem_append_left _ h))]

private theorem sf_wl_eq (n m N g : ℕ) : sf_wl n m N g = sf_Wp (u4RowPlan n m N g) (u4RowPlan n m N g).length := by
  rw [sf_wl, sf_getLastD_ws, sf_Wp]

private theorem sf_rowsHyp_of (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool) :
    sf_RowsHyp m g work acc (gh.take (u4Wc n m N g)) ((gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)) gh
        (u4RowPlan n m N g) (sf_lv s work) ∧
      sf_Sk m g (sf_lv s work) (u4RowPlan n m N g) (u4RowPlan n m N g).length = U4.Bg N m g (sf_lv s work) := by
  obtain ⟨hN, hn, -, hdc, hwl, hwc, hal, hrp, hgl, hnd, hfl⟩ := h
  have ht : sf_lv s work < 2 ^ m := hwl ▸ sf_lv_lt s work
  obtain ⟨hW, hmono, hfit, hlast⟩ := sf_rowplan n m N g (sf_lv s work) hN ht hwc
  have hnd2 : (work ++ acc ++ gh).Nodup := by
    refine List.Nodup.sublist ?_ hnd
    have h1 : work ++ acc <+ dc ++ work ++ acc ++ rp := by
      rw [List.append_assoc dc]
      exact (List.sublist_append_right dc (work ++ acc)).trans (List.sublist_append_left _ rp)
    exact h1.append (List.Sublist.refl gh)
  refine ⟨⟨hwl, ?_, hnd2, fun q hq => List.mem_of_mem_take hq,
    fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq), fun j hj => ?_, hmono, hfit⟩, hlast⟩
  · refine List.Nodup.sublist ?_ hnd2
    rw [List.append_assoc (work ++ acc)]
    refine (List.Sublist.refl _).append ?_
    conv_rhs => rw [← List.take_append_drop (u4Wc n m N g) gh]
    exact (List.Sublist.refl _).append (List.take_sublist _ _)
  · obtain ⟨h1, h2, h3⟩ := hW j hj
    refine ⟨h1, h2, by omega, ?_, ?_⟩
    · simp only [List.length_take]; omega
    · simp only [List.length_take, List.length_drop]; omega

private theorem sf_fwdRows_spec (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool)
    (hacc : ∀ q ∈ acc, s q = false) (hgh : ∀ q ∈ gh, s q = false) :
    let s' := sf_runF (sf_fwdRows n m N g work acc gh) s
    sf_AccIs s' acc (sf_wl n m N g)
        (((U4.Bg N m g (sf_lv s work)) % 2 ^ (sf_wl n m N g)).toNat) ∧
      (∀ q, q ∉ acc ++ gh → s' q = s q) ∧ (∀ q ∈ gh, s' q = false) ∧
      sf_AndF (sf_fwdRows n m N g work acc gh) s := by
  obtain ⟨H, hlast⟩ := sf_rowsHyp_of n m N g dc work acc rp gh flag h s
  have := sf_fwd_gen m g work acc _ _ gh (u4RowPlan n m N g) s H hacc hgh _ le_rfl
  rw [hlast, ← sf_wl_eq] at this
  exact this

private theorem sf_revRows_spec (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool)
    (hacc : sf_AccIs s acc (sf_wl n m N g) (((U4.Bg N m g (sf_lv s work)) % 2 ^ (sf_wl n m N g)).toNat))
    (hgh : ∀ q ∈ gh, s q = false) :
    let s' := sf_runF (sf_revRows n m N g work acc gh) s
    (∀ q ∈ acc, s' q = false) ∧ (∀ q, q ∉ acc ++ gh → s' q = s q) ∧ (∀ q ∈ gh, s' q = false) ∧
      sf_AndF (sf_revRows n m N g work acc gh) s := by
  obtain ⟨H, hlast⟩ := sf_rowsHyp_of n m N g dc work acc rp gh flag h s
  rw [← hlast, sf_wl_eq] at hacc
  exact sf_rev_gen m g work acc _ _ gh (u4RowPlan n m N g) _ H _ le_rfl s rfl hacc hgh

/-! ## N14: comparator segment -/

private theorem sf_comparator_segment (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool) (hgh : ∀ q ∈ gh, s q = false) :
    let wc := u4Wc n m N g
    let rhs := rp.take g ++ dc ++ rp.drop g
    sf_runF (greaterN (acc.take wc) (rhs.take wc) flag gh) s =
        Function.update s flag (s flag ^^ decide (sf_lv s (rhs.take wc) < sf_lv s (acc.take wc))) ∧
      sf_AndF (greaterN (acc.take wc) (rhs.take wc) flag gh) s := by
  intro wc rhs
  obtain ⟨hN, hn, hm, hdc, hwk, hwc, hacc, hrp, hgh', hnd, hfl⟩ := h
  have hacc' : acc.take wc = acc := List.take_of_length_le (by omega)
  have hrl : rhs.length = wc := by simp [rhs, hdc, hrp]; omega
  have hrhs : rhs.take wc = rhs := List.take_of_length_le (by omega)
  have hperm : rhs.Perm (dc ++ rp) := by
    have h1 : (rp.take g ++ dc).Perm (dc ++ rp.take g) := List.perm_append_comm
    have h2 := h1.append_right (rp.drop g)
    have h4 : dc ++ rp.take g ++ rp.drop g = dc ++ rp := by rw [List.append_assoc, List.take_append_drop]
    rw [← h4]; exact h2
  have hL : (work ++ (dc ++ acc ++ rp ++ gh)).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hnd
    exact List.perm_iff_count.2 (fun a => by simp only [List.count_append]; omega)
  have hL' : (dc ++ acc ++ rp ++ gh).Nodup := (List.nodup_append.1 hL).2.1
  have hflag : flag ∉ dc ++ acc ++ rp ++ gh := fun hm' => hfl (by
    simp only [List.mem_append] at hm' ⊢; tauto)
  have hnd2 : (acc ++ rhs ++ gh ++ [flag]).Nodup := by
    refine (List.Perm.nodup_iff ?_).2 (List.nodup_cons.2 ⟨hflag, hL'⟩)
    have h3 : (acc ++ rhs ++ gh ++ [flag]).Perm (acc ++ (dc ++ rp) ++ gh ++ [flag]) :=
      ((List.Perm.append_left acc hperm).append_right gh).append_right _
    refine h3.trans ?_
    exact List.perm_iff_count.2 (fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
  rw [hacc', hrhs]
  have := sf_greaterN_runF acc rhs gh flag (by omega) (by omega) (by omega) hnd2 s hgh
  exact this

/-! ## N15: assembly -/

private theorem sf_gq_mem' (l : List ℕ) (i : ℕ) (h : i < l.length) : gq l i ∈ l := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem sf_u4BodyN_runF (n m N g : ℕ) (dc work acc rp gh : List ℕ) (flag : ℕ)
    (h : sf_U4Hyp n m N g dc work acc rp gh flag) (s : ℕ → Bool)
    (hacc : ∀ q ∈ acc, s q = false) (hrp : ∀ q ∈ rp, s q = false) (hgh : ∀ q ∈ gh, s q = false) :
    sf_runF (u4BodyN n m N g dc work flag acc rp gh) s =
        Function.update s flag
          (s flag ^^ U4.u4Pred N m g (sf_lv s dc) (sf_lv s work)) ∧
      sf_AndF (u4BodyN n m N g dc work flag acc rp gh) s := by
  have hh := h
  obtain ⟨hN, hn, hm, hdc, hwk, hwc, hacl, hrpl, hghl, hnd, hfl⟩ := hh
  have hc := List.nodup_iff_count_le_one.1 hnd
  have D : ∀ q, dc.count q + work.count q + acc.count q + rp.count q + gh.count q ≤ 1 := fun q => by
    have := hc q; simpa only [List.count_append] using this
  have P : ∀ (l : List ℕ) q, q ∈ l → 1 ≤ l.count q := fun l q hq => List.count_pos_iff.2 hq
  simp only [List.mem_append, not_or] at hfl
  obtain ⟨⟨⟨⟨fdc, fwk⟩, facc⟩, frp⟩, fgh⟩ := hfl
  have haccnd : acc.Nodup := List.nodup_iff_count_le_one.2 (fun q => by have := D q; omega)
  have hwl : sf_wl n m N g ≤ u4Wc n m N g := by
    have := (sf_wl_facts n m N g 0 hN (by positivity) hwc).1; omega
  have hdec : u4BodyN n m N g dc work flag acc rp gh = sf_fwdRows n m N g work acc gh ++
      ((extendN acc (sf_wl n m N g) (u4Wc n m N g) ++ [NOp.x (gq acc (u4Wc n m N g - 1)),
        NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1))]) ++
      (greaterN (acc.take (u4Wc n m N g)) ((rp.take g ++ dc ++ rp.drop g).take (u4Wc n m N g)) flag gh ++
      (([NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1)), NOp.x (gq acc (u4Wc n m N g - 1))] ++
        shrinkN acc (sf_wl n m N g) (u4Wc n m N g)) ++ sf_revRows n m N g work acc gh))) := by
    rw [sf_u4BodyN_decomp]; simp only [List.append_assoc]
  have hbm : gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1) ∈ rp := by
    have e : u4Wc n m N g - 1 = (rp.take g ++ dc).length + 0 := by
      simp only [List.length_append, List.length_take, hdc, hrpl]; omega
    rw [e, sf_gq_append_right, sf_gq_drop']
    exact sf_gq_mem' rp _ (by omega)
  have ham : gq acc (u4Wc n m N g - 1) ∈ acc := sf_gq_mem' acc _ (by omega)
  obtain ⟨F1, F2, F3, F4⟩ := sf_fwdRows_spec n m N g dc work acc rp gh flag h s hacc hgh
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = sf_runF (sf_fwdRows n m N g work acc gh) s := ⟨_, rfl⟩
  rw [← hs1] at F1 F2 F3
  have hrp1 : ∀ q ∈ rp, s1 q = false := fun q hq => by
    rw [F2 q (by simp only [List.mem_append, not_or]; have := D q; have := P _ _ hq; constructor <;> intro h' <;> have := P _ _ h' <;> omega)]
    exact hrp q hq
  have hdc1 : sf_lv s1 dc = sf_lv s dc := sf_lv_congr s1 s dc (fun q hq => F2 q (by
      simp only [List.mem_append, not_or]; have := D q; have := P _ _ hq
      constructor <;> intro h' <;> have := P _ _ h' <;> omega))
  have hwork1 : sf_lv s1 work = sf_lv s work := sf_lv_congr s1 s work (fun q hq => F2 q (by
      simp only [List.mem_append, not_or]; have := D q; have := P _ _ hq
      constructor <;> intro h' <;> have := P _ _ h' <;> omega))
  rw [← hwork1] at F1
  obtain ⟨B1, B2, B3, B4⟩ := sf_biased n m N g dc work acc rp gh flag h s1 F1 hrp1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = sf_runF (extendN acc (sf_wl n m N g) (u4Wc n m N g) ++
      [NOp.x (gq acc (u4Wc n m N g - 1)), NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1))]) s1 :=
    ⟨_, rfl⟩
  simp only [← hs2] at B1 B2 B3
  have hgh2 : ∀ q ∈ gh, s2 q = false := fun q hq => by
    rw [B2 q (by simp only [List.mem_append, not_or]; have := D q; have := P _ _ hq; constructor <;> intro h' <;> have := P _ _ h' <;> omega)]
    exact F3 q hq
  obtain ⟨C1, C2⟩ := sf_comparator_segment n m N g dc work acc rp gh flag h s2 hgh2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = sf_runF (greaterN (acc.take (u4Wc n m N g))
      ((rp.take g ++ dc ++ rp.drop g).take (u4Wc n m N g)) flag gh) s2 := ⟨_, rfl⟩
  rw [← hs3] at C1
  have h32 : ∀ q, q ≠ flag → s3 q = s2 q := fun q hq => by rw [C1, Function.update_of_ne hq]
  obtain ⟨R1, R2⟩ := B3 s3 (fun q hq => h32 q (by rintro rfl; simp only [List.mem_append] at hq; tauto))
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = sf_runF ([NOp.x (gq (rp.take g ++ dc ++ rp.drop g) (u4Wc n m N g - 1)),
      NOp.x (gq acc (u4Wc n m N g - 1))] ++ shrinkN acc (sf_wl n m N g) (u4Wc n m N g)) s3 := ⟨_, rfl⟩
  rw [← hs4] at R1
  have fr4 : ∀ q, q ∉ acc → q ∉ rp → s4 q = s3 q := fun q hqa hqr => by
    rw [hs4, sf_runF_append, shrinkN, sf_ext_frame acc haccnd _ _ hwl (by omega) _ q hqa]
    simp only [sf_runF_cons, sf_runF_nil, sf_stepF_x]
    rw [Function.update_of_ne (by rintro rfl; exact hqa ham), Function.update_of_ne (by rintro rfl; exact hqr hbm)]
  have nAR : ∀ q ∈ dc ++ work ++ gh, q ∉ acc ∧ q ∉ rp := fun q hq => by
    simp only [List.mem_append] at hq
    have := D q
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> have := P _ _ h' <;>
      rcases hq with (hq | hq) | hq <;> have := P _ _ hq <;> omega
  have s41 : ∀ q ∈ dc ++ work ++ gh, s4 q = s1 q := fun q hq => by
    obtain ⟨a1, a2⟩ := nAR q hq
    rw [fr4 q a1 a2, h32 q (by rintro rfl; simp only [List.mem_append] at hq; tauto),
      B2 q (by simp only [List.mem_append, not_or]; exact ⟨a1, a2⟩)]
  have hwork4 : sf_lv s4 work = sf_lv s work := by
    rw [sf_lv_congr s4 s1 work (fun q hq => s41 q (by simp [hq]))]; exact hwork1
  have hacc4 : sf_AccIs s4 acc (sf_wl n m N g)
      (((U4.Bg N m g (sf_lv s4 work)) % 2 ^ (sf_wl n m N g)).toNat) := by
    rw [hwork4, ← hwork1]
    obtain ⟨A1, A2⟩ := id F1
    refine ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [R1 _ (List.mem_append_left _ (sf_gq_mem' acc i (by omega)))]; exact A1 i hi
    · rw [R1 _ (List.mem_append_left _ (sf_gq_mem' acc i h2))]; exact A2 i h1 h2
  have hgh4 : ∀ q ∈ gh, s4 q = false := fun q hq => by
    rw [s41 q (by simp [hq])]; exact F3 q hq
  obtain ⟨V1, V2, V3, V4⟩ := sf_revRows_spec n m N g dc work acc rp gh flag h s4 hacc4 hgh4
  have hrun : sf_runF (u4BodyN n m N g dc work flag acc rp gh) s =
      sf_runF (sf_revRows n m N g work acc gh) s4 := by
    rw [hdec, sf_runF_append, ← hs1, sf_runF_append, ← hs2, sf_runF_append, ← hs3, sf_runF_append, ← hs4]
  refine ⟨?_, ?_⟩
  · rw [hrun]
    funext q
    by_cases hqf : q = flag
    · subst hqf
      rw [Function.update_self, V2 _ (by simp only [List.mem_append, not_or]; exact ⟨facc, fgh⟩),
        fr4 _ facc frp, C1, Function.update_self,
        B2 _ (by simp only [List.mem_append, not_or]; exact ⟨facc, frp⟩),
        F2 _ (by simp only [List.mem_append, not_or]; exact ⟨facc, fgh⟩)]
      congr 1
      unfold U4.u4Pred
      rw [← hdc1, ← hwork1]
      exact decide_eq_decide.2 B1
    · rw [Function.update_of_ne hqf]
      by_cases hqa : q ∈ acc
      · exact (V1 q hqa).trans (hacc q hqa).symm
      by_cases hqg : q ∈ gh
      · exact (V3 q hqg).trans (hgh q hqg).symm
      rw [V2 q (by simp only [List.mem_append, not_or]; exact ⟨hqa, hqg⟩)]
      by_cases hqr : q ∈ rp
      · exact (R1 q (by simp [hqr])).trans ((hrp1 q hqr).trans (hrp q hqr).symm)
      rw [fr4 q hqa hqr, h32 q hqf, B2 q (by simp only [List.mem_append, not_or]; exact ⟨hqa, hqr⟩),
        F2 q (by simp only [List.mem_append, not_or]; exact ⟨hqa, hqg⟩)]
  · rw [hdec, sf_AndF_append, ← hs1, sf_AndF_append, ← hs2, sf_AndF_append (greaterN _ _ _ _) _ s2, ← hs3,
      sf_AndF_append (_ ++ shrinkN _ _ _) (sf_revRows _ _ _ _ _ _ _) s3, ← hs4]
    exact ⟨F4, B4, C2, R2, V4⟩

end U4Proof

open U4Proof in
/-- **C2.** -/
theorem sf_NativeU4Spec (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    NativeU4Spec qs := by
  intro n m N g dc work acc rp gh flag hN hn hm hdc hwk hwc hacc hrp hgh hnd hfl x ha0 hr0 hg0
  have h : sf_U4Hyp n m N g dc.qubits work.qubits acc.qubits rp.qubits gh.qubits flag :=
    ⟨hN, hn, hm, hdc, hwk, hwc, hacc, hrp, hgh, hnd, hfl⟩
  have hlv : ∀ r : Reg, sf_lv (sf_bits x) r.qubits = RegEncoding.toNat r x := by
    intro r
    refine sf_lv_ext _ _ _ (sf_toNat_lt r x) (fun i hi => ?_)
    rw [sf_bits_apply]
    exact sf_bit_gq_toNat r x i hi
  have cl : ∀ r : Reg, RegEncoding.toNat r x = 0 → ∀ q ∈ r.qubits, sf_bits x q = false :=
    fun r h0 q hq => by rw [sf_bits_apply]; exact (sf_toNat_eq_zero_iff r x).1 h0 q hq
  obtain ⟨hr, hand⟩ := sf_u4BodyN_runF _ _ _ _ _ _ _ _ _ _ h (sf_bits x) (cl acc ha0) (cl rp hr0) (cl gh hg0)
  obtain ⟨k1, k2⟩ := sf_ket_and (qs := qs) _ (sf_u4BodyN_Cl _ _ _ _ _ _ _ _ _ _ h) x hand
  refine ⟨?_, k2⟩
  rw [k1]; congr 1
  apply sf_runB_eq_of_bits
  intro q
  rw [hr, hlv, hlv, sf_bit_wq]
  by_cases hq : q = flag
  · subst hq
    simp only [Function.update_self, ite_true, sf_bits_apply]
  · simp [hq]

end Shor.VE2.Native
