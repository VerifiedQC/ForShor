/-
Provenance (VE-2 T2, lane VE-Q1, D7; by hand). Targets: VE-P17's certified T DAG (`Proofs/TCount`,
`Shor.VE2.Reference.ve_p17_windows`, `ve_p17_run`).
-/
import ForShor.Extensions.VE2.LoweredCountsT
import ForShor.Extensions.VE2.Proofs.TCount

/-!
# T of the signed U4, the QFTs, the readout and the run (T2)

* `tcost_greaterN`: Qualtran's `GreaterThan(w, w)` costs `4(2w − 1)`.
* `tcost_u4MeasN`: IF's measured signed U4 costs IF's formula `u4TFormula` (`= 5,748,596` at the fixture).
* `tcost_qftN`, `tcost_adj_qftN`: IF's gradient QFT and its adjoint cost `qftTF`; at `(2106, 31)` and
  `(2049, 31)` that is IF's `qftT`.
* **`runT`**: the lowered run's T count is `7,949,344,108` = the T of IF's certified T DAG (`RunTClaim`).
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-! ## Comparator and U4 -/

theorem cnt_mixerN (F : NOp → ℕ) (fA : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA)
    (hC : ∀ c t, F (.cx c t) = 0) (hX : ∀ q, F (.x q) = 0) (xm xl ym yl a₀ a₁ a₂ : ℕ) :
    cnt F (mixerN xm xl ym yl a₀ a₁ a₂) = 2 * fA := by
  simp [mixerN, hA, hC, hX]; ring

theorem cnt_treeN (F : NOp → ℕ) (fA : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA)
    (hC : ∀ c t, F (.cx c t) = 0) (hX : ∀ q, F (.x q) = 0) (gh : List ℕ) :
    ∀ (f : ℕ) (X Y : List ℕ) (off : ℕ), X.length ≤ f → cnt F (treeN gh f X Y off) = 2 * fA * (X.length - 1) := by
  intro f
  induction f with
  | zero => intro X Y off h; have : X.length = 0 := by omega
            simp [treeN, this]
  | succ f ih =>
    intro X Y off h
    unfold treeN
    split_ifs with h1 h2
    · rw [show X.length - 1 = 0 by omega]; simp [cnt]
    · rw [cnt_mixerN F fA hA hC hX, h2]; ring
    · dsimp only
      rw [cnt_append, cnt_append, ih _ _ _ (by simp; omega), ih _ _ _ (by simp; omega), cnt_mixerN F fA hA hC hX]
      simp only [List.length_take, List.length_drop]
      have hk : 1 ≤ X.length / 2 := by omega
      rw [min_eq_left (by omega)]
      rw [show X.length - X.length / 2 - 1 = X.length - 1 - X.length / 2 by omega,
        show X.length / 2 - 1 = X.length / 2 - 1 from rfl]
      obtain ⟨u, hu⟩ : ∃ u, X.length / 2 = u + 1 := ⟨X.length / 2 - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, X.length - 1 = u + 1 + v + 1 := ⟨X.length - 1 - (u + 1) - 1, by omega⟩
      rw [hu, hv]
      simp only [Nat.add_sub_cancel, show u + 1 + v + 1 - (u + 1) = v + 1 by omega]
      ring

/-- **Qualtran's `GreaterThan(w, w)`**: `4(2w − 1)` T. -/
theorem tcost_greaterN (a b : List ℕ) (tgt : ℕ) (gh : List ℕ) (h : 1 ≤ a.length) :
    NProg.tcost (greaterN a b tgt gh) = 4 * (2 * a.length - 1) := by
  unfold greaterN
  dsimp only
  rw [NProg.tcost_append, NProg.tcost_append, NProg.tcost_append, tcost_adj, tcost_split, tcost_split]
  simp only [cnt_append, cnt_treeN NOp.nAnd 1 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
    cnt_treeN NOp.nAdj 0 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
    cnt_treeN NOp.rotT 0 (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl), List.length_reverse, le_refl]
  simp [sqcN, NOp.nAnd, NOp.nAdj, NOp.rotT, NProg.tcost, NOp.tcost]
  omega

theorem tcost_extendN (acc : List ℕ) (a b : ℕ) : NProg.tcost (extendN acc a b) = 0 := by
  unfold extendN; split_ifs
  · rfl
  · simp [tcost_eq_cnt, cnt_map, NOp.tcost]

theorem tcost_applyRowN (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool) (h : r.w ≤ acc.length) :
    NProg.tcost (applyRowN m g work acc pd car r rev) = 4 * (r.w - 1) := by
  unfold applyRowN
  dsimp only
  split_ifs
  · rw [tcost_adj_addN, List.length_take, min_eq_left h]
  · rw [tcost_addN, List.length_take, min_eq_left h]

theorem map_range_getD {α β : Type*} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

theorem cnt_flatMap_range_getD {α : Type*} (F : NOp → ℕ) (l : List α) (d : α) (f : ℕ → NProg) (g : α → ℕ)
    (h : ∀ ix < l.length, cnt F (f ix) = g (l.getD ix d)) :
    cnt F ((List.range l.length).flatMap f) = (l.map g).sum := by
  rw [cnt_flatMap, ← map_range_getD l d g]
  congr 1
  apply List.map_congr_left
  intro ix hix
  exact h ix (List.mem_range.1 hix)

theorem cnt_flatMap_range_getD_rev {α : Type*} (F : NOp → ℕ) (l : List α) (d : α) (f : ℕ → NProg) (g : α → ℕ)
    (h : ∀ ix < l.length, cnt F (f ix) = g (l.getD ix d)) :
    cnt F ((List.range l.length).reverse.flatMap f) = (l.map g).sum := by
  rw [cnt_flatMap, List.map_reverse, List.sum_reverse, ← cnt_flatMap]
  exact cnt_flatMap_range_getD F l d f g h

/-- **T of IF's measured signed U4** = IF's formula. -/
theorem tcost_u4MeasN (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) (o : ℕ)
    (hrows : ∀ r ∈ u4RowPlan n m N g, r.w ≤ acc.length) (hwc : u4Wc n m N g ≤ acc.length)
    (hwc1 : 1 ≤ u4Wc n m N g) :
    NProg.tcost (u4MeasN n m N g dc work flag acc rp gh o) = u4TFormula n m N g := by
  unfold u4MeasN
  rw [NProg.tcost_append, NProg.tcost_when, NProg.tcost_append, NProg.tcost_append,
    show NProg.tcost [NOp.h flag, NOp.meas flag] = 0 from rfl,
    show NProg.tcost [NOp.x flag, NOp.h flag] = 0 from rfl, show NProg.tcost [NOp.h flag, NOp.x flag] = 0 from rfl,
    zero_add, zero_add, add_zero]
  unfold u4BodyN
  dsimp only
  have hmem : ∀ ix < (u4RowPlan n m N g).length, ((u4RowPlan n m N g).getD ix ⟨0, true, 0⟩).w ≤ acc.length :=
    fun ix hix => hrows _ (by rw [List.getD_eq_getElem _ _ hix]; exact List.getElem_mem hix)
  rw [tcost_eq_cnt]
  simp only [cnt_append]
  rw [cnt_flatMap_range_getD NOp.tcost _ ⟨0, true, 0⟩ _ (fun r => 4 * (r.w - 1)),
    cnt_flatMap_range_getD_rev NOp.tcost _ ⟨0, true, 0⟩ _ (fun r => 4 * (r.w - 1))]
  · simp only [← tcost_eq_cnt, tcost_extendN, shrinkN]
    rw [tcost_greaterN _ _ _ _ (by simp; omega)]
    simp only [List.length_take, min_eq_left hwc, List.sum_map_mul_left]
    rw [show NProg.tcost [NOp.x (gq acc (u4Wc n m N g - 1)),
        NOp.x (gq (List.take g rp ++ dc ++ List.drop g rp) (u4Wc n m N g - 1))] = 0 from rfl,
      show NProg.tcost [NOp.x (gq (List.take g rp ++ dc ++ List.drop g rp) (u4Wc n m N g - 1)),
        NOp.x (gq acc (u4Wc n m N g - 1))] = 0 from rfl]
    unfold u4TFormula
    ring
  · intro ix hix
    rw [cnt_append, ← tcost_eq_cnt, ← tcost_eq_cnt, shrinkN, tcost_extendN,
      tcost_applyRowN _ _ _ _ _ _ _ _ (hmem ix hix), add_zero]
  · intro ix hix
    rw [cnt_append, ← tcost_eq_cnt, ← tcost_eq_cnt, tcost_extendN,
      tcost_applyRowN _ _ _ _ _ _ _ _ (hmem ix hix), zero_add]

/-! ## The gradient QFT -/

/-- T of one negative gradient of `m` wires at position `p`. -/
def gTF (m p : ℕ) : ℕ :=
  if m = 0 then 0
  else if p + m - 1 ≤ 3 then ((List.range m).map fun i => TCount.wordT (p + i)).sum
  else 4 * (p + m - 1 - 2)

/-- T of the parity rows on `l` wires. -/
def rowsTF (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => gTF (min l (b - 2)) 3 + rowsTF b l

/-- T of IF's gradient QFT on `w` wires at precision `b`. -/
def qftTF (w b : ℕ) : ℕ := gTF (min w (b - 1)) 2 + rowsTF b w + gTF (min w (b - 1)) 2

theorem cnt_flatMap_const {α : Type*} (F : NOp → ℕ) (l : List α) (f : α → NProg) (c : ℕ)
    (h : ∀ a ∈ l, cnt F (f a) = c) : cnt F (l.flatMap f) = l.length * c := by
  rw [cnt_flatMap, List.map_congr_left h]; simp

/-- Counts of the gradient adder: `L − 2` computed ANDs, `L − 2` AND-adjoints, no rotation word. -/
theorem cnt_gradAddN (F : NOp → ℕ) (fA fD : ℕ) (hA : ∀ c q t v₁ v₂, F (.and c q t v₁ v₂) = fA)
    (hD : ∀ c q t v₁ v₂, F (.andAdj c q t v₁ v₂) = fD) (hC : ∀ c t, F (.cx c t) = 0)
    (hZ : ∀ a b, F (.cz a b) = 0) (hR : ∀ q ng, F (.rot q 1 ng) = 0) (a b cs : List ℕ) (hL : 4 ≤ b.length) :
    cnt F (gradAddN a b cs) = (fA + fD) * (b.length - 2) := by
  unfold gradAddN gradAddTop
  dsimp only
  simp only [cnt_append]
  rw [cnt_flatMap_const F _ _ fA, cnt_flatMap_const F _ _ fD]
  · simp only [List.length_reverse, List.length_range, cnt_cons, cnt_nil, hA, hD, hC, hZ, hR]
    split_ifs <;> simp [hC] <;> (obtain ⟨u, hu⟩ : ∃ u, b.length = u + 4 := ⟨b.length - 4, by omega⟩) <;>
      rw [hu] <;> simp only [show u + 4 - 3 = u + 1 by omega, show u + 4 - 2 = u + 2 by omega] <;> ring
  · intro d' _
    split_ifs <;> simp [hD, hC]
  · intro d' _
    split_ifs <;> simp [hA, hC]

theorem cnt_gradAddN_nAdj (a b cs : List ℕ) (hL : 4 ≤ b.length) :
    cnt NOp.nAdj (gradAddN a b cs) = b.length - 2 := by
  rw [cnt_gradAddN NOp.nAdj 0 1 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) a b cs hL]; ring

theorem cnt_gradAddN_nAnd (a b cs : List ℕ) (hL : 4 ≤ b.length) :
    cnt NOp.nAnd (gradAddN a b cs) = b.length - 2 := by
  rw [cnt_gradAddN NOp.nAnd 1 0 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) a b cs hL]; ring

theorem cnt_gradAddN_rotT (a b cs : List ℕ) (hL : 4 ≤ b.length) : cnt NOp.rotT (gradAddN a b cs) = 0 := by
  rw [cnt_gradAddN NOp.rotT 0 0 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) a b cs hL]; ring

theorem adjOp_adjOp (o : NOp) : o.adjOp.adjOp = o := by
  induction o with
  | When f o ih => simp only [NOp.adjOp, ih]
  | rot q j ng => simp [NOp.adjOp]
  | _ => rfl

theorem adj_adj (p : NProg) : NProg.adj (NProg.adj p) = p := by
  simp [NProg.adj, List.map_reverse, Function.comp_def, adjOp_adjOp]

theorem cnt_rot_range (F : NOp → ℕ) (xs : List ℕ) (p : ℕ) (ng : Bool) (hF : ∀ q j ng, F (.rot q j ng) = TCount.wordT j) :
    cnt F ((List.range xs.length).map fun i => NOp.rot (gq xs i) (p + i) ng) =
      ((List.range xs.length).map fun i => TCount.wordT (p + i)).sum := by
  rw [cnt_map]; simp only [hF]

theorem tcost_negGradN (xs : List ℕ) (p : ℕ) (cat hel : List ℕ) (hc : p + xs.length - 1 ≤ cat.length) :
    NProg.tcost (negGradN xs p cat hel) = gTF xs.length p ∧
      NProg.tcost (NProg.adj (negGradN xs p cat hel)) = gTF xs.length p := by
  unfold negGradN gTF
  dsimp only
  by_cases h0 : xs = []
  · subst h0; refine ⟨rfl, rfl⟩
  · have hl : xs.length ≠ 0 := by simpa using h0
    rw [ite_eq_right h0, ite_eq_right hl]
    split_ifs with h3
    · refine ⟨?_, ?_⟩
      · rw [tcost_eq_cnt, cnt_rot_range NOp.tcost xs p true (fun _ _ _ => rfl)]
      · rw [tcost_adj, cnt_map, cnt_map]
        simp [NOp.nAdj, NOp.rotT]
    · have hL : (cat.take (p + xs.length - 1)).reverse.length = p + xs.length - 1 := by simp; omega
      refine ⟨?_, ?_⟩
      · rw [tcost_adj, cnt_gradAddN_nAdj _ _ _ (by rw [hL]; omega), cnt_gradAddN_rotT _ _ _ (by rw [hL]; omega),
          hL, add_zero]
      · rw [adj_adj, tcost_split, cnt_gradAddN_nAnd _ _ _ (by rw [hL]; omega),
          cnt_gradAddN_rotT _ _ _ (by rw [hL]; omega), hL, add_zero]

theorem adj_append (p q : NProg) : NProg.adj (p ++ q) = NProg.adj q ++ NProg.adj p := by
  simp [NProg.adj, List.reverse_append]

theorem tcost_adj_append (p q : NProg) :
    NProg.tcost (NProg.adj (p ++ q)) = NProg.tcost (NProg.adj p) + NProg.tcost (NProg.adj q) := by
  rw [adj_append, NProg.tcost_append]; ring

theorem tcost_cxs (q : ℕ) (js : List ℕ) :
    NProg.tcost (js.map (NOp.cx q)) = 0 ∧ NProg.tcost (NProg.adj (js.map (NOp.cx q))) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [tcost_eq_cnt, cnt_map, NOp.tcost]
  · rw [tcost_adj]; simp [cnt_map, NOp.nAdj, NOp.rotT]

theorem tcost_sLayerN (qs : List ℕ) :
    NProg.tcost (sLayerN qs) = 0 ∧ NProg.tcost (NProg.adj (sLayerN qs)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [sLayerN, tcost_eq_cnt, cnt_map, NOp.tcost]; simp [show TCount.wordT 2 = 0 from rfl]
  · rw [tcost_adj]; simp only [sLayerN, cnt_map, NOp.nAdj, NOp.rotT]; simp [show TCount.wordT 2 = 0 from rfl]

theorem tcost_h1 (q : ℕ) : NProg.tcost [NOp.h q] = 0 ∧ NProg.tcost (NProg.adj [NOp.h q]) = 0 := ⟨rfl, rfl⟩

theorem tcost_rowsN (b : ℕ) (cat hel : List ℕ) (hb : 3 ≤ b) (hc : b ≤ cat.length) :
    ∀ qs : List ℕ, NProg.tcost (rowsN b cat hel qs) = rowsTF b qs.length ∧
      NProg.tcost (NProg.adj (rowsN b cat hel qs)) = rowsTF b qs.length := by
  intro qs
  induction qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons q rest ih =>
    have hjs : (rest.take (b - 2)).length = min rest.length (b - 2) := by rw [List.length_take, min_comm]
    have hng := tcost_negGradN (rest.take (b - 2)) 3 cat hel (by rw [hjs]; omega)
    rw [hjs] at hng
    refine ⟨?_, ?_⟩
    · simp only [rowsN, NProg.tcost_append, (tcost_h1 q).1, (tcost_cxs q _).1, hng.1, ih.1,
        List.length_cons, rowsTF]
      ring
    · simp only [rowsN, tcost_adj_append, (tcost_h1 q).2, (tcost_cxs q _).2, hng.2, ih.2,
        List.length_cons, rowsTF]
      ring

/-- **T of IF's gradient QFT and of its adjoint.** -/
theorem tcost_qftN (qs : List ℕ) (b : ℕ) (cat hel : List ℕ) (hb : 3 ≤ b) (hc : b ≤ cat.length) :
    NProg.tcost (qftN qs b cat hel) = qftTF qs.length b ∧
      NProg.tcost (NProg.adj (qftN qs b cat hel)) = qftTF qs.length b := by
  have h1 := tcost_negGradN (qs.take (b - 1)) 2 cat hel (by simp; omega)
  have h2 := tcost_negGradN (qs.reverse.take (b - 1)) 2 cat hel (by simp; omega)
  have l1 : (qs.take (b - 1)).length = min qs.length (b - 1) := by rw [List.length_take, min_comm]
  have l2 : (qs.reverse.take (b - 1)).length = min qs.length (b - 1) := by
    rw [List.length_take, List.length_reverse, min_comm]
  rw [l1] at h1
  rw [l2] at h2
  have hr := tcost_rowsN b cat hel hb hc qs
  refine ⟨?_, ?_⟩
  · simp only [qftN, NProg.tcost_append, (tcost_sLayerN qs).1, h1.1, h2.1, hr.1, qftTF]; ring
  · simp only [qftN, tcost_adj_append, (tcost_sLayerN qs).2, h1.2, h2.2, hr.2, qftTF]; ring

set_option maxRecDepth 100000 in
theorem qftTF_2106 : qftTF 2106 31 = TCount.qftT 2106 31 := by decide +kernel

set_option maxRecDepth 100000 in
theorem qftTF_2049 : qftTF 2049 31 = TCount.qftT 2049 31 := by decide +kernel

/-! ## Readout and catalyst -/

/-- T of one readout round (`c` bits, first chain index `P`). -/
def rdTF (c P : ℕ) : ℕ :=
  ((List.range c).map fun j => ((List.range (min 25 (P + j))).map fun d' => TCount.wordT (d' + 2)).sum).sum

theorem tcost_readoutP (R : RunLayout) (c P : ℕ) : NProg.tcost (R.readoutP c P) = rdTF c P := by
  rw [RunLayout.readoutP, tcost_eq_cnt, cnt_flatMap, rdTF]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [cnt_append, cnt_map, cnt_cons, cnt_nil, NOp.tcost, add_zero, List.map_reverse, cnt_reverse]

/-- T of the catalyst preparation on `w` qubits: words `w, w − 1, …, 1`. -/
def prepTF (w : ℕ) : ℕ := ((List.range w).map fun i => TCount.wordT (w - i)).sum

theorem tcost_prepP (R : RunLayout) :
    NProg.tcost R.prepP = prepTF R.cat.width ∧ NProg.tcost (NProg.adj R.prepP) = prepTF R.cat.width := by
  refine ⟨?_, ?_⟩
  · rw [RunLayout.prepP, tcost_eq_cnt, cnt_flatMap, prepTF]
    congr 1; apply List.map_congr_left; intro i _; simp [NOp.tcost]
  · rw [tcost_adj, RunLayout.prepP, cnt_flatMap, cnt_flatMap, prepTF]
    have : ∀ i ∈ List.range R.cat.width, cnt NOp.nAdj [NOp.h (Lookup.qAt R.cat i),
        NOp.rot (Lookup.qAt R.cat i) (R.cat.width - i) true] = 0 := fun _ _ => rfl
    rw [List.map_congr_left this]
    simp [NOp.rotT]

/-! ## The window and the run -/

/-- The T of a width-`c` selected31 window body: its components in IF's order. -/
def winTF (c : ℕ) : ℕ :=
  TCount.lookupT 2048 7 c + RunLayout.siteT1 + TCount.qftT 2106 31 + TCount.qftT 2049 31 + RunLayout.siteT2 +
    TCount.qftT 2049 31 + TCount.u3T 2048 + TCount.u4NativeT + TCount.qftT 2106 31 + RunLayout.siteT5 +
    TCount.eraseT c

theorem sched31_mem : ∀ i < sched31.length, sched31.getD i 0 = 27 ∨ sched31.getD i 0 = 26 := by
  intro i hi
  have hm : sched31.getD i 0 ∈ sched31 := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  simp only [sched31, List.mem_append, List.mem_replicate] at hm
  rcases hm with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem sched31_length : sched31.length = 157 := by simp [sched31]

namespace RunLayout

variable {R : RunLayout}

theorem width_take (r : Reg) (c : ℕ) : (r.take c).width = min c r.width := by
  simp [Reg.width, Reg.take, List.length_take]

theorem width_drop (r : Reg) (c : ℕ) : (r.drop c).width = r.width - c := by
  simp [Reg.width, Reg.drop, List.length_drop]

/-- Only the hardware fields enter the component costs. The high lookup address must be
nonempty, and the complete address must fit the existing pool. -/
theorem componentT (hS : R.Shape) (i c : ℕ) (hc : 8 ≤ c) (hc27 : c ≤ 27) :
    ((R.comps i c).map NComp.tcost).sum = winTF c := by
  have hp := hS.hp
  -- the components
  have eL : NProg.tcost (R.lookupP i c) = TCount.lookupT 2048 7 c := by
    rw [lookupP, tcost_lookupN]
    · simp only [Ahi, Alo, A, width_take, width_drop, hS.pool, hS.k, W, hS.n]
      rw [min_eq_left hc27, min_eq_left (by omega : 7 ≤ c)]
      unfold TCount.lookupT
      ring
    · simp only [Ahi, A, width_take, width_drop, hS.pool, hS.k]; omega
    · simp only [Ahi, A, width_take, width_drop, hS.pool, hS.k]; omega
    · simp only [Alo, A, width_take, hS.pool, hS.k, hS.bank, W, hS.n]
      rw [min_eq_left hc27, min_eq_left (by omega : 7 ≤ c)]
  have hcat : R.p ≤ R.cat.qubits.reverse.length := by
    rw [List.length_reverse]; have := hS.cat; simp [Reg.width] at this; rw [this, hS.p]; norm_num
  have eQw0 := tcost_qftN R.workQ R.p R.cat.qubits.reverse (R.hp.qubits.take (R.p - 2)) (by rw [hS.p]; norm_num) hcat
  have eQd0 := tcost_qftN R.dcQ R.p R.cat.qubits.reverse (R.hp.qubits.take (R.p - 2)) (by rw [hS.p]; norm_num) hcat
  have lw : R.workQ.length = 2106 := by
    simp only [workQ, List.length_reverse]; have := hS.work; simpa [Reg.width] using this
  have ld : R.dcQ.length = 2049 := by
    simp only [dcQ, dc, List.length_reverse, List.length_append, List.length_singleton]
    have := hS.data; simp only [Reg.width] at this; rw [this]
  have kw : qftTF R.workQ.length R.p = TCount.qftT 2106 31 := by rw [lw, hS.p, qftTF_2106]
  have kd : qftTF R.dcQ.length R.p = TCount.qftT 2049 31 := by rw [ld, hS.p, qftTF_2049]
  have eQw : NProg.tcost (R.qftP R.workQ) = TCount.qftT 2106 31 ∧
      NProg.tcost (NProg.adj (R.qftP R.workQ)) = TCount.qftT 2106 31 := by
    rw [qftP, eQw0.1, eQw0.2, kw]; exact ⟨rfl, rfl⟩
  have eQd : NProg.tcost (R.qftP R.dcQ) = TCount.qftT 2049 31 ∧
      NProg.tcost (NProg.adj (R.qftP R.dcQ)) = TCount.qftT 2049 31 := by
    rw [qftP, eQd0.1, eQd0.2, kd]; exact ⟨rfl, rfl⟩
  have hdcl : R.dc.length = R.n + 1 := by
    simp only [dc, List.length_append, List.length_singleton]
    have := hS.data; simp only [Reg.width] at this; rw [this, hS.n]
  have hNlt : R.N < 2 ^ (R.n + 1) := by
    rw [hS.N, hS.n]
    have step (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    exact lt_of_lt_of_le ifN_bits.2 (step 2048)
  have eU3 : NProg.tcost R.u3P = TCount.u3T 2048 := by
    rw [u3P, tcost_u3N _ _ _ _ _ hdcl hNlt, hS.n]
  have hwc : R.wc = 2064 := by rw [wc, hS.n, hS.m, hS.N, hS.g, u4Wc_fixture]
  have eU4 : NProg.tcost (R.u4P i) = TCount.u4NativeT := by
    have hlen : (R.hp.qubits.take R.wc).length = 2064 := by
      rw [List.length_take, hwc]; simp only [Reg.width] at hp; omega
    rw [u4P, tcost_u4MeasN]
    · rw [hS.n, hS.m, hS.N, hS.g, u4T_fixture]
    · intro r hr; rw [hlen]; rw [hS.n, hS.m, hS.N, hS.g] at hr; exact (u4Rows_fixture r hr).2
    · rw [hlen, ← hwc]; rfl
    · rw [← wc, hwc]; norm_num
  have eE : NProg.tcost (R.eraseP i c) = TCount.eraseT c := by
    rw [eraseP, tcost_eraseN]
    · simp only [A, width_take, hS.pool, min_eq_left hc27]
    · simp only [A, width_take, hS.pool, min_eq_left hc27]; omega
    · simp only [A, width_take, width_drop, hS.pool, min_eq_left hc27]
      have limit : 2 ^ (c / 2 + 1) ≤ 16384 := Nat.pow_le_pow_right (by decide) (show c / 2 + 1 ≤ 14 by omega)
      omega
  simp only [comps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    NComp.tcost, eL, eQw.1, eQw.2, eQd.1, eQd.2, eU3, eU4, eE, winTF]
  ring

/-- Replace only the schedule when checking the fixed hardware fields. Tables, phase
sites and record slots in the priced circuit are those of `R` itself. -/
def FixedHardware (R : RunLayout) : Prop := ({ R with sched := sched31 } : RunLayout).Shape

theorem window_bodyT_for_width (hS : R.FixedHardware) (i : ℕ)
    (hc : 8 ≤ R.sched.getD i 0) (hmax : R.sched.getD i 0 ≤ 27) :
    (R.window i).bodyT = winTF (R.sched.getD i 0) := by
  have eH : ∀ l : List ℕ, NProg.tcost (l.map NOp.h) = 0 := fun l => by
    simp [tcost_eq_cnt, cnt_map, NOp.tcost]
  simp only [window, NWindow.bodyT, eH, zero_add, add_zero]
  exact componentT (R := { R with sched := sched31 }) hS i _ hc hmax

/-- The fixed reference is a specialization of the width-indexed body cost. -/
theorem window_bodyT (hS : R.Shape) (i : ℕ) (hi : i < R.sched.length) :
    (R.window i).bodyT = winTF (R.sched.getD i 0) := by
  have hc : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
    rw [hS.sched] at hi ⊢; exact sched31_mem i hi
  have hw : R.FixedHardware := by
    unfold FixedHardware
    rw [← hS.sched]
    exact hS
  exact window_bodyT_for_width hw i (by omega) (by omega)

end RunLayout

set_option maxRecDepth 100000 in
theorem winTF_27 : winTF 27 = 52495512 := by decide +kernel

set_option maxRecDepth 100000 in
theorem winTF_26 : winTF 26 = 50365592 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem readout_total :
    ((List.range 157).map fun i => rdTF (sched31.getD i 0) ((sched31.take i).sum)).sum =
      TCount.readoutT 4096 26 TCount.wordT := by decide +kernel

set_option maxRecDepth 100000 in
theorem windows_total :
    ((List.range 157).map fun i => winTF (sched31.getD i 0)).sum = 14 * 52495512 + 143 * 50365592 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem prep_total : prepTF 33 = TCount.catalystPrepT 33 TCount.wordT := by decide +kernel

/-- **T2 (D7): the lowered run's T count is IF's published 7,949,344,108**, the T of IF's certified DAG. -/
theorem runT : RunTClaim := by
  intro R hS
  have hlen : R.sched.length = 157 := by rw [hS.sched]; exact sched31_length
  have hcat : R.cat.width = 33 := hS.cat
  have hrun : R.run.tcount = 7949344108 := by
    unfold NRun.tcount RunLayout.run
    dsimp only
    rw [(tcost_prepP R).1, (tcost_prepP R).2, hcat, List.map_map, hlen]
    have : ∀ i ∈ List.range 157, ((fun w : NWindow => w.bodyT + NProg.tcost w.readout) ∘ R.window) i =
        winTF (sched31.getD i 0) + rdTF (sched31.getD i 0) ((sched31.take i).sum) := by
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]
      rw [RunLayout.window_bodyT hS i (by rw [hlen]; exact hi)]
      simp only [RunLayout.window, tcost_readoutP, RunLayout.offset, hS.sched]
    rw [List.map_congr_left this, List.sum_map_add, windows_total, readout_total, prep_total]
    have h1 := Shor.VE2.Reference.ve_p17_windows
    rw [h1.2.2.1, h1.2.2.2]; norm_num
  refine ⟨?_, hrun⟩
  rw [hrun]
  exact Shor.VE2.Reference.ve_p17_run.symm

end Shor.VE2.Native

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.Native.runT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.runT
