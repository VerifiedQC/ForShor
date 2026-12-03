import StaticLayout
import Hybrid.PolicyQFT

/-!
# Static layout at 2048 bits, hybrid and ForShor side by side

Every numeral below is a kernel theorem (`decide +kernel` on fuel recursions, bridged by
`reserveBudgetD_eq`, `qftWorkspaceNeedOf_eq_fast`, `referenceSiteReserve_eq`); the `#eval`s at the
end are labelled cross-checks only.

* `qftWorkspaceNeedOf_eq_fast`: ForShor's QFT reserve recursion equals the maximum over the
  level-by-level split widths (`ctSplitWidthsFast`), which the kernel evaluates in `O(log n)` calls.
* `referenceReserves_eq`: ForShor's four reserve sizes as computable functions of the widths.
  ForShor's site reserve `referenceSiteReserve` includes the balanced split's need
  (`Balanced.siteNeed … defaultRule`); the board's Python formula does not (`boardNeedAt`). The two
  agree for `standardLowerer`; for `P₀Lowerer` ForShor's layout reserves `(2, 301, 2, 297)` /
  `(2, 107, 2, 103)` where the board formula gives `(2, 3, 2, 2)`.
* ForShor's reference totals at every 2048-bit modulus (`referenceStatic_standard_2048`,
  `referenceStatic_P₀_2048`), the hybrid's least static totals at every odd 2048-bit modulus
  (`hybridStatic_standard_2048`, `hybridStatic_P₀_2048`), their minimality at 2048
  (`premises_standard_2048_iff`, `premises_P₀_2048_iff`), the approximate core's combined need
  (`poolNeed_approx_standard_2048`, `approx_premises_standard_2048_iff`, `poolNeed_approx_P₀_2048`),
  the hybrid on ForShor's unmodified layout (`hybridOnReference_standard_2048`), and the table
  `static_side_by_side_2048`.
-/

namespace Hybrid

open Shor ArithmeticAQFT HybridLayout StaticLayout QubitCount

namespace StaticLayout

/-! ## Kernel-computable forms of ForShor's reserve sizes -/

theorem poolNeedOf_le_iff (res : ℕ → ℕ → ℕ × ℕ) (S : List (ℕ × ℕ)) (a b : ℕ) :
    (poolNeedOf res S).1 ≤ a ∧ (poolNeedOf res S).2 ≤ b ↔
      ∀ p ∈ S, 1 + (res (p.1 + 1) (p.2 + 1)).1 ≤ a ∧ 1 + (res (p.1 + 1) (p.2 + 1)).2 ≤ b := by
  induction S with
  | nil => simp [poolNeedOf]
  | cons p S ih =>
    rw [poolNeedOf_cons, List.forall_mem_cons, ← ih]
    simp only [max_le_iff]
    tauto

/-- `poolNeedOf` depends only on the members of the list. -/
theorem poolNeedOf_congr (res : ℕ → ℕ → ℕ × ℕ) {S T : List (ℕ × ℕ)} (h : ∀ p, p ∈ S ↔ p ∈ T) :
    poolNeedOf res S = poolNeedOf res T := by
  have hST := (poolNeedOf_le_iff res S _ _).mpr fun p hp =>
    (poolNeedOf_le_iff res T _ _).mp ⟨le_rfl, le_rfl⟩ p ((h p).mp hp)
  have hTS := (poolNeedOf_le_iff res T _ _).mpr fun p hp =>
    (poolNeedOf_le_iff res S _ _).mp ⟨le_rfl, le_rfl⟩ p ((h p).mpr hp)
  exact Prod.ext (le_antisymm hST.1 hTS.1) (le_antisymm hST.2 hTS.2)

theorem qftWorkspaceNeedOf_eq_fuel (res : ℕ → ℕ → ℕ × ℕ) :
    ∀ f n, n ≤ f → qftWorkspaceNeedOf res n = poolNeedOf res (ctSplitWidthsFuel f n) := by
  intro f
  induction f with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    rw [qftWorkspaceNeedOf_of_lt_two _ (by omega)]
    rfl
  | succ f ih =>
    intro n hn
    by_cases h1 : n ≤ 1
    · rw [qftWorkspaceNeedOf_of_lt_two _ (by omega)]
      simp [ctSplitWidthsFuel, h1, poolNeedOf]
    · rw [qftWorkspaceNeedOf_of_two_le _ (by omega)]
      simp only [ctSplitWidthsFuel, h1, ↓reduceIte, poolNeedOf_cons, poolNeedOf_append,
        ← ih (n / 2) (by omega), ← ih (n - n / 2) (by omega)]
      simp only [max_comm (qftWorkspaceNeedOf res (n - n / 2)).1,
        max_comm (qftWorkspaceNeedOf res (n - n / 2)).2]

/-- **ForShor's QFT reserve recursion, level by level**: the maximum over the split widths, at
most two per level. -/
theorem qftWorkspaceNeedOf_eq_fast (res : ℕ → ℕ → ℕ × ℕ) (n : ℕ) :
    qftWorkspaceNeedOf res n = poolNeedOf res (ctSplitWidthsFast n) := by
  rw [qftWorkspaceNeedOf_eq_fuel res n n le_rfl]
  exact poolNeedOf_congr res fun _ => mem_ctSplitWidthsFast.symm

/-- `Balanced.planNeed` over a reserve model `res`. -/
def planNeedOf (res : ℕ → ℕ → ℕ × ℕ) : List Balanced.Block → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], t, xw, zw => ((t - xw) + (res t t).1, (t - zw) + (res t t).2)
  | b :: bs, t, xw, zw =>
      (max ((b.t - b.w) + (res b.t b.t).1) (planNeedOf res bs t (xw - b.w) zw).1,
       max ((b.t - zw) + (res b.t b.t).2) (planNeedOf res bs t (xw - b.w) zw).2)

theorem planNeedOf_eq (res : ℕ → ℕ → ℕ × ℕ) : Balanced.planNeedOf res = planNeedOf res := by
  funext l
  induction l with
  | nil => funext t xw zw; rfl
  | cons b bs ih =>
    funext t xw zw
    simp only [Balanced.planNeedOf, planNeedOf, ih]

theorem planNeed_eq (P : ShorLoweringPolicy) :
    Balanced.planNeed P = planNeedOf (Policy.reserveNeed P) :=
  planNeedOf_eq _

/-- `Balanced.siteNeed` over a reserve model `res`. -/
def siteNeedOf (res : ℕ → ℕ → ℕ × ℕ) (R : Balanced.Rule) (wx wz : ℕ) : ℕ × ℕ :=
  if wz < wx then
    match R.plan wx wz with
    | some p => planNeedOf res p.lower p.top wx wz
    | none => (0, 0)
  else if wx < wz then
    match R.plan wz wx with
    | some p => ((planNeedOf res p.lower p.top wz wx).2, (planNeedOf res p.lower p.top wz wx).1)
    | none => (0, 0)
  else (0, 0)

theorem siteNeed_eq (P : ShorLoweringPolicy) (R : Balanced.Rule) :
    Balanced.siteNeed P R = siteNeedOf (Policy.reserveNeed P) R := by
  funext wx wz
  simp only [Balanced.siteNeed, Balanced.siteNeedOf, siteNeedOf, planNeedOf_eq]
  split_ifs
  · cases R.plan wx wz <;> rfl
  · cases R.plan wz wx <;> rfl
  · rfl

/-- `Reference.referenceSiteReserve` over a reserve model `res`. -/
def siteReserveOf (res : ℕ → ℕ → ℕ × ℕ) (wx wz : ℕ) : ℕ × ℕ :=
  (max (res wx wz).1 (siteNeedOf res Balanced.defaultRule wx wz).1,
   max (res wx wz).2 (siteNeedOf res Balanced.defaultRule wx wz).2)

theorem referenceSiteReserve_eq (P : ShorLoweringPolicy) :
    Reference.referenceSiteReserve P = siteReserveOf (Policy.reserveNeed P) := by
  funext wx wz
  simp only [Reference.referenceSiteReserve, siteReserveOf, siteNeed_eq]

/-- The QFT reserve `qftReserveNeedOf` over a reserve model, level by level. -/
def qres (res : ℕ → ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  (poolNeedOf res (ctSplitWidthsFast n)).1 + (poolNeedOf res (ctSplitWidthsFast n)).2

theorem qftReserveNeed_eq (P : ShorLoweringPolicy) (n : ℕ) :
    qftReserveNeedOf (Policy.qftWorkspaceNeed P) n = qres (Policy.reserveNeed P) n := by
  rw [qftReserveNeedOf, Policy.qftWorkspaceNeed, qftWorkspaceNeedOf_eq_fast]
  rfl

/-- `shorWorkspaceNeedOf` at widths `(xw, dw, ww, sw)`, with QFT reserve `q` and site reserve `s`:
(exponent, data, auxiliary, scratch). -/
def needAt (q : ℕ → ℕ) (s : ℕ → ℕ → ℕ × ℕ) (xw dw ww sw : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (q xw,
   max (2 + (s (dw + 1) (ww + 1)).1)
     (max (1 + q (dw + 1)) (max (2 + (s (ww + 1) (dw + 2)).2) (2 + (s (dw + 2) (ww + 1)).1))),
   max (q ww) (max (1 + (s (dw + 1) (ww + 1)).2) (max (1 + (s (ww + 1) (dw + 2)).1)
     (max (1 + (s (ww + 1) (sw + 1)).1) (1 + (s (dw + 2) (ww + 1)).2)))),
   max (q sw) (1 + (s (ww + 1) (sw + 1)).2))

/-- The reserve sizes `allocateReferenceLayout` gives (x, data, work, scratch) from a need:
`(exponent, max 2 data, max 1 auxiliary, max 1 scratch)`. -/
def sizesOf (n : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (n.1, max 2 n.2.1, max 1 n.2.2.1, max 1 n.2.2.2)

/-- `Balanced.siteNeed` through a lowerer, over its reserve model. -/
theorem siteNeed_eq_L (L : PhaseProductLowerer) (R : Balanced.Rule) :
    PhaseProductLowerer.Balanced.siteNeed L R = siteNeedOf L.need R := by
  funext wx wz
  simp only [PhaseProductLowerer.Balanced.siteNeed, Balanced.siteNeedOf, siteNeedOf, planNeedOf_eq]
  split_ifs
  · cases R.plan wx wz <;> rfl
  · cases R.plan wz wx <;> rfl
  · rfl

theorem referenceSiteReserve_eq_L (L : PhaseProductLowerer) :
    PhaseProductLowerer.Reference.referenceSiteReserve L = siteReserveOf L.need := by
  funext wx wz
  simp only [PhaseProductLowerer.Reference.referenceSiteReserve, siteReserveOf, siteNeed_eq_L]

theorem qftReserveNeed_eq_L (L : PhaseProductLowerer) (n : ℕ) :
    qftReserveNeedOf L.qftWorkspaceNeed n = qres L.need n := by
  rw [qftReserveNeedOf, PhaseProductLowerer.qftWorkspaceNeed, qftWorkspaceNeedOf_eq_fast]
  rfl

/-- **ForShor's reference reserve sizes, by computable recursions** (`referenceSiteReserve`
includes the balanced split's need `Balanced.siteNeed … defaultRule`). -/
theorem referenceReserves_eq (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    let R := referenceReserves L inst m
    (R.x, R.data, R.work, R.scratch) =
      sizesOf (needAt (qres L.need) (siteReserveOf L.need)
        (Reference.referenceXWidth inst) (Reference.referenceDataWidth inst)
        (Reference.referenceWorkWidth inst m) (Reference.referenceScratchWidth inst m)) := by
  simp only [referenceReserves, PhaseProductLowerer.Reference.referenceXReserveSize,
    PhaseProductLowerer.Reference.referenceDataReserveSize,
    PhaseProductLowerer.Reference.referenceWorkReserveSize,
    PhaseProductLowerer.Reference.referenceScratchReserveSize,
    PhaseProductLowerer.Reference.referenceWorkspaceNeed, shorWorkspaceNeedOf, Reference.width_widthShell,
    qftReserveNeed_eq_L, referenceSiteReserve_eq_L, sizesOf, needAt]

end StaticLayout

namespace StaticLayout

/-! ## Numerals at the 2048-bit widths (kernel) -/

/-- ForShor's fuel recursion for `Policy.reserveNeed standardPolicy2` (`reserveBudgetD_eq`). -/
abbrev rb2 : ℕ → ℕ → ℕ × ℕ := reserveBudgetD standardPolicy2.widthRule (Policy.compile standardPolicy2)

theorem reserveNeed_standard : Policy.reserveNeed standardPolicy2 = rb2 :=
  (reserveBudgetD_eq standardPolicy2).symm

/-- The empty-band policy's reserve model. -/
abbrev rb0 : ℕ → ℕ → ℕ × ℕ := fun _ _ => (0, 0)

theorem reserveNeed_P₀' : Policy.reserveNeed P₀ = rb0 :=
  funext fun a => funext fun b => reserveNeed_P₀ a b

theorem standardLowerer_need : standardLowerer.need = rb2 := reserveNeed_standard

theorem P₀Lowerer_need : P₀Lowerer.need = rb0 := reserveNeed_P₀'

/-- ForShor's need at the `standardPolicy2` widths, `w = 2347` (`scratchW = 4398`). -/
theorem needAt_standard_2347 :
    needAt (qres rb2) (siteReserveOf rb2) 4096 2048 2347 4398 = (40960, 43009, 87765, 85714) ∧
      needAt (qres rb2) (siteReserveOf rb2) 4095 2048 2347 4398 = (40961, 43009, 87765, 85714) := by
  decide +kernel

/-- `w = 2153` (`scratchW = 4204`). -/
theorem needAt_standard_2153 :
    needAt (qres rb2) (siteReserveOf rb2) 4096 2048 2153 4204 = (40960, 43009, 87959, 85908) ∧
      needAt (qres rb2) (siteReserveOf rb2) 4095 2048 2153 4204 = (40961, 43009, 87959, 85908) := by
  decide +kernel

/-- `P₀`: the balanced split's extension bits dominate the data and scratch reserves. -/
theorem needAt_P₀ :
    needAt (qres rb0) (siteReserveOf rb0) 4096 2048 2347 4398 = (2, 301, 2, 297) ∧
      needAt (qres rb0) (siteReserveOf rb0) 4095 2048 2347 4398 = (2, 301, 2, 297) ∧
      needAt (qres rb0) (siteReserveOf rb0) 4096 2048 2153 4204 = (2, 107, 2, 103) ∧
      needAt (qres rb0) (siteReserveOf rb0) 4095 2048 2153 4204 = (2, 107, 2, 103) := by
  decide +kernel

/-- **The board's formula** (`policy_shor_price.layout_need`, plain `reserveNeed` at every site,
no balanced-split need), transcribed: equal to ForShor's for `standardLowerer`; for `P₀Lowerer` it gives
`(2, 3, 2, 2)` where ForShor's layout gives `(2, 301, 2, 297)` / `(2, 107, 2, 103)`. -/
theorem boardNeedAt :
    needAt (qres rb2) rb2 4096 2048 2347 4398 = (40960, 43009, 87765, 85714) ∧
      needAt (qres rb2) rb2 4095 2048 2347 4398 = (40961, 43009, 87765, 85714) ∧
      needAt (qres rb2) rb2 4096 2048 2153 4204 = (40960, 43009, 87959, 85908) ∧
      needAt (qres rb2) rb2 4095 2048 2153 4204 = (40961, 43009, 87959, 85908) ∧
      needAt (qres rb0) rb0 4096 2048 2347 4398 = (2, 3, 2, 2) ∧
      needAt (qres rb0) rb0 4096 2048 2153 4204 = (2, 3, 2, 2) := by
  decide +kernel

/-- The board's `layout_qubits`, transcribed: active widths, `sizesOf need`, and the flag. -/
def boardLayoutQubits (res : ℕ → ℕ → ℕ × ℕ) (xw dw ww sw : ℕ) : ℕ :=
  let r := sizesOf (needAt (qres res) res xw dw ww sw)
  xw + dw + ww + sw + (r.1 + r.2.1 + r.2.2.1 + r.2.2.2) + 1

theorem boardLayoutQubits_2048 :
    boardLayoutQubits rb2 4096 2048 2347 4398 = 270338 ∧
      boardLayoutQubits rb2 4095 2048 2347 4398 = 270338 ∧
      boardLayoutQubits rb2 4096 2048 2153 4204 = 270338 ∧
      boardLayoutQubits rb0 4096 2048 2347 4398 = 12899 ∧
      boardLayoutQubits rb0 4095 2048 2347 4398 = 12898 ∧
      boardLayoutQubits rb0 4096 2048 2153 4204 = 12511 ∧
      boardLayoutQubits rb0 4095 2048 2153 4204 = 12510 := by
  decide +kernel

/-! ## ForShor's reference reserves at every 2048-bit modulus -/

private theorem sizes_eq {R : ReserveSizes} {n : ℕ × ℕ × ℕ × ℕ}
    (h : (R.x, R.data, R.work, R.scratch) = sizesOf n) :
    R.x = n.1 ∧ R.data = max 2 n.2.1 ∧ R.work = max 1 n.2.2.1 ∧ R.scratch = max 1 n.2.2.2 := by
  simp only [sizesOf, Prod.mk.injEq] at h
  exact h

section Reference
variable (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
include hN

theorem referenceWidths_2048 (ℓ : ℕ) :
    Reference.referenceDataWidth inst = 2048 ∧
      Reference.referenceWorkWidth inst ℓ = workWidth inst.N ℓ ∧
      Reference.referenceScratchWidth inst ℓ = 2 + (2049 + workWidth inst.N ℓ) ∧
      (Reference.referenceXWidth inst = 4095 ∨ Reference.referenceXWidth inst = 4096) := by
  have hx := log2_two_mul_sq_bounds hN
  refine ⟨dataWidth_2048 hN, rfl, scratchWidth_2048 hN, ?_⟩
  unfold Reference.referenceXWidth
  omega

/-- **ForShor's reference reserves for `standardPolicy2`**, at both levels, for every 2048-bit
modulus: exponent region `xW + Rx = 45056` (`Rx = 40960` / `40961` at `xW = 4096` / `4095`),
data `43009`, work `87765` / `87959`, scratch `85714` / `85908`. -/
theorem referenceReserves_standard_2048 :
    (xWidth inst.N + (referenceReserves standardLowerer inst Reference.m2048).x = 45056 ∧
      (referenceReserves standardLowerer inst Reference.m2048).data = 43009 ∧
      (referenceReserves standardLowerer inst Reference.m2048).work = 87765 ∧
      (referenceReserves standardLowerer inst Reference.m2048).scratch = 85714) ∧
    (xWidth inst.N + (referenceReserves standardLowerer inst m53).x = 45056 ∧
      (referenceReserves standardLowerer inst m53).data = 43009 ∧
      (referenceReserves standardLowerer inst m53).work = 87959 ∧
      (referenceReserves standardLowerer inst m53).scratch = 85908) := by
  have e2 := referenceReserves_eq standardLowerer inst Reference.m2048
  have e5 := referenceReserves_eq standardLowerer inst m53
  obtain ⟨hd, hw2, hs2, hx⟩ := referenceWidths_2048 inst hN Reference.m2048
  obtain ⟨-, hw5, hs5, -⟩ := referenceWidths_2048 inst hN m53
  rw [workWidth_m2048 hN] at hw2 hs2
  rw [workWidth_m53 hN] at hw5 hs5
  rw [standardLowerer_need, hd, hw2, hs2] at e2
  rw [standardLowerer_need, hd, hw5, hs5] at e5
  have hxw : xWidth inst.N = Reference.referenceXWidth inst := rfl
  rcases hx with hx | hx <;> rw [hx] at e2 e5 <;> rw [hxw, hx]
  · rw [needAt_standard_2347.2] at e2
    rw [needAt_standard_2153.2] at e5
    have a := sizes_eq e2
    have b := sizes_eq e5
    simp only at a b
    omega
  · rw [needAt_standard_2347.1] at e2
    rw [needAt_standard_2153.1] at e5
    have a := sizes_eq e2
    have b := sizes_eq e5
    simp only at a b
    omega

/-- **ForShor's reference reserves for `P₀`**: exponent `2`, data `301` / `107`, work `2`,
scratch `297` / `103`. -/
theorem referenceReserves_P₀_2048 :
    ((referenceReserves P₀Lowerer inst Reference.m2048).x = 2 ∧
      (referenceReserves P₀Lowerer inst Reference.m2048).data = 301 ∧
      (referenceReserves P₀Lowerer inst Reference.m2048).work = 2 ∧
      (referenceReserves P₀Lowerer inst Reference.m2048).scratch = 297) ∧
    ((referenceReserves P₀Lowerer inst m53).x = 2 ∧ (referenceReserves P₀Lowerer inst m53).data = 107 ∧
      (referenceReserves P₀Lowerer inst m53).work = 2 ∧ (referenceReserves P₀Lowerer inst m53).scratch = 103) := by
  have e2 := referenceReserves_eq P₀Lowerer inst Reference.m2048
  have e5 := referenceReserves_eq P₀Lowerer inst m53
  obtain ⟨hd, hw2, hs2, hx⟩ := referenceWidths_2048 inst hN Reference.m2048
  obtain ⟨-, hw5, hs5, -⟩ := referenceWidths_2048 inst hN m53
  rw [workWidth_m2048 hN] at hw2 hs2
  rw [workWidth_m53 hN] at hw5 hs5
  rw [P₀Lowerer_need, hd, hw2, hs2] at e2
  rw [P₀Lowerer_need, hd, hw5, hs5] at e5
  rcases hx with hx | hx <;> rw [hx] at e2 e5
  · rw [needAt_P₀.2.1] at e2
    rw [needAt_P₀.2.2.2] at e5
    have a := sizes_eq e2
    have b := sizes_eq e5
    simp only at a b
    omega
  · rw [needAt_P₀.1] at e2
    rw [needAt_P₀.2.2.1] at e5
    have a := sizes_eq e2
    have b := sizes_eq e5
    simp only at a b
    omega

/-- **ForShor's static totals, `standardPolicy2`**, every 2048-bit modulus, both levels: the
reference layout allocates `270338` qubits (coherent readout, either exponent width) and `225283`
under the measured readout's convention (one recycled control in place of the exponent register). -/
theorem referenceStatic_standard_2048 :
    (referenceAllocation standardLowerer inst Reference.m2048).card = 270338 ∧
      (referenceMeasuredAllocation standardLowerer inst Reference.m2048).card = 225283 ∧
      (referenceAllocation standardLowerer inst m53).card = 270338 ∧
      (referenceMeasuredAllocation standardLowerer inst m53).card = 225283 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := referenceReserves_standard_2048 inst hN
  have h1 := one_lt_of_is2048Bit hN
  rw [referenceAllocation_eq, referenceAllocation_eq, referenceMeasuredAllocation,
    referenceMeasuredAllocation, card_familyAllocation, card_familyAllocation,
    card_familyMeasuredAllocation h1, card_familyMeasuredAllocation h1, flag_succ_eq, flag_succ_eq,
    dataWidth_2048 hN, workWidth_m2048 hN, workWidth_m53 hN, scratchWidth_2048 hN,
    scratchWidth_2048 hN, workWidth_m2048 hN, workWidth_m53 hN]
  omega

/-- **ForShor's static totals, `P₀`**: `xW + 9396` / `9395` (measured) at `w = 2347`,
`xW + 8620` / `8619` at `w = 2153` (`xW ∈ {4095, 4096}`). -/
theorem referenceStatic_P₀_2048 :
    (referenceAllocation P₀Lowerer inst Reference.m2048).card = xWidth inst.N + 9396 ∧
      (referenceMeasuredAllocation P₀Lowerer inst Reference.m2048).card = 9395 ∧
      (referenceAllocation P₀Lowerer inst m53).card = xWidth inst.N + 8620 ∧
      (referenceMeasuredAllocation P₀Lowerer inst m53).card = 8619 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := referenceReserves_P₀_2048 inst hN
  have h1 := one_lt_of_is2048Bit hN
  rw [referenceAllocation_eq, referenceAllocation_eq, referenceMeasuredAllocation,
    referenceMeasuredAllocation, card_familyAllocation, card_familyAllocation,
    card_familyMeasuredAllocation h1, card_familyMeasuredAllocation h1, flag_succ_eq, flag_succ_eq,
    dataWidth_2048 hN, workWidth_m2048 hN, workWidth_m53 hN, scratchWidth_2048 hN,
    scratchWidth_2048 hN, workWidth_m2048 hN, workWidth_m53 hN]
  omega

/-- **The hybrid run on ForShor's unmodified `standardPolicy2` reference layout** (every
premise holds there): the layout still allocates `270338` / `225283`; the registers the hybrid
core uses (scratch excluded) are `180226` (coherent) / `135171` (measured) of them. -/
theorem hybridOnReference_standard_2048 :
    (familyCoreAllocation inst.N Reference.m2048 (referenceReserves standardLowerer inst
        Reference.m2048)).card = 180226 ∧
      (familyCoreMeasuredAllocation inst.N Reference.m2048 (referenceReserves standardLowerer inst
        Reference.m2048)).card = 135171 ∧
      (familyCoreAllocation inst.N m53 (referenceReserves standardLowerer inst m53)).card = 180226 ∧
      (familyCoreMeasuredAllocation inst.N m53 (referenceReserves standardLowerer inst m53)).card =
        135171 := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := referenceReserves_standard_2048 inst hN
  have h1 := one_lt_of_is2048Bit hN
  rw [card_familyCoreAllocation, card_familyCoreAllocation, card_familyCoreMeasuredAllocation h1,
    card_familyCoreMeasuredAllocation h1, dataWidth_2048 hN, workWidth_m2048 hN, workWidth_m53 hN]
  omega

end Reference

/-! ## The hybrid's least static layout at every odd 2048-bit modulus -/

section Hybrid2048
variable {N : ℕ} (hN : Is2048Bit N) (hodd : N % 2 = 1)
include hN

include hodd in
theorem coreWidths_2048 (ℓ : ℕ) : coreWidths N ℓ = coreSiteWidths 2048 (workWidth N ℓ) 0 := by
  rw [coreWidths, dataWidth_2048 hN, nVal_eq_zero_of_odd (one_lt_of_is2048Bit hN) hodd]

theorem approxWidths_2048 (ℓ t1 t2 t5 : ℕ) :
    approxWidths N ℓ t1 t2 t5 = approxSiteWidths 2048 (workWidth N ℓ) t1 t2 t5 := by
  rw [approxWidths, dataWidth_2048 hN]

include hodd

theorem poolNeed_standard_level {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    poolNeed standardLowerer (coreWidths N ℓ) = (43008, 43007) := by
  rw [coreWidths_2048 hN hodd]
  rcases workWidth_level hN hℓ with h | h <;> rw [h]
  · exact poolNeed_standard_2347
  · exact poolNeed_standard_2153

theorem poolNeed_P₀_level {ℓ : ℕ} (hℓ : Level2048 ℓ) : poolNeed P₀Lowerer (coreWidths N ℓ) = (1, 1) := by
  rw [coreWidths_2048 hN hodd]
  rcases workWidth_level hN hℓ with h | h <;> rw [h]
  · exact poolNeed_P₀_2347
  · exact poolNeed_P₀_2153

/-- **The least reserves, `standardPolicy2`**: data `43009` (carry + `43008`), work `43008`
(Step-4 helper + `43007`), both levels. -/
theorem minReserves_standard_2048 {ℓ : ℕ} (hℓ : Level2048 ℓ) (rx : ℕ) :
    minReserves standardLowerer N ℓ rx = ⟨rx, 43009, 43008⟩ := by
  rw [minReserves, poolNeed_standard_level hN hodd hℓ]
  rfl

/-- **The least reserves, `P₀`**: data `3`, work `2` (the leaf-capacity floor, not the pools). -/
theorem minReserves_P₀_2048 {ℓ : ℕ} (hℓ : Level2048 ℓ) (rx : ℕ) :
    minReserves P₀Lowerer N ℓ rx = ⟨rx, 3, 2⟩ := by
  rw [minReserves, poolNeed_P₀_level hN hodd hℓ]
  rfl

omit hodd in
/-- The coherent exponent register with ForShor's QFT reserve under `standardPolicy2`:
`xW + Rx = 45056` (as on ForShor's layout). -/
theorem coherentX_standard : xWidth N + coherentXReserve standardLowerer N = 45056 := by
  have hx := log2_two_mul_sq_bounds hN
  have h2 := congrArg Prod.fst needAt_standard_2347.1
  have h3 := congrArg Prod.fst needAt_standard_2347.2
  simp only [needAt] at h2 h3
  rw [coherentXReserve, qftReserveNeed_eq_L, standardLowerer_need]
  have : xWidth N = 4095 ∨ xWidth N = 4096 := by unfold xWidth; omega
  rcases this with h | h <;> rw [h]
  · rw [h3]
  · rw [h2]

omit hodd in
theorem coherentX_P₀ : coherentXReserve P₀Lowerer N = 2 := by
  have hx := log2_two_mul_sq_bounds hN
  rw [coherentXReserve, qftReserveNeed_eq_L, P₀Lowerer_need]
  have : xWidth N = 4095 ∨ xWidth N = 4096 := by unfold xWidth; omega
  rcases this with h | h <;> rw [h] <;> decide +kernel

/-- **The hybrid's least static totals, `standardPolicy2`**, every odd 2048-bit modulus:
measured readout `90414` (`w = 2347`) / `90220` (`w = 2153`); coherent `135469` / `135275`. -/
theorem hybridStatic_standard_2048 :
    (sfAllocation N Reference.m2048 1 (measuredReserves standardLowerer N Reference.m2048)).card
        = 90414 ∧
      (sfAllocation N m53 1 (measuredReserves standardLowerer N m53)).card = 90220 ∧
      (sfAllocation N Reference.m2048 (xWidth N)
        (minReserves standardLowerer N Reference.m2048 (coherentXReserve standardLowerer N))).card
        = 135469 ∧
      (sfAllocation N m53 (xWidth N)
        (minReserves standardLowerer N m53 (coherentXReserve standardLowerer N))).card = 135275 := by
  have hx := coherentX_standard hN
  rw [measuredReserves, measuredReserves, card_sfAllocation, card_sfAllocation, card_sfAllocation,
    card_sfAllocation, minReserves_standard_2048 hN hodd (Or.inl rfl),
    minReserves_standard_2048 hN hodd (Or.inr rfl), minReserves_standard_2048 hN hodd (Or.inl rfl),
    minReserves_standard_2048 hN hodd (Or.inr rfl), dataWidth_2048 hN, workWidth_m2048 hN,
    workWidth_m53 hN]
  simp only [true_and]
  exact ⟨by omega, by omega⟩

/-- **The hybrid's least static totals, `P₀`**: measured `4402` / `4208`; coherent
`xW + 4403` / `xW + 4209`. -/
theorem hybridStatic_P₀_2048 :
    (sfAllocation N Reference.m2048 1 (measuredReserves P₀Lowerer N Reference.m2048)).card = 4402 ∧
      (sfAllocation N m53 1 (measuredReserves P₀Lowerer N m53)).card = 4208 ∧
      (sfAllocation N Reference.m2048 (xWidth N)
        (minReserves P₀Lowerer N Reference.m2048 (coherentXReserve P₀Lowerer N))).card = xWidth N + 4403 ∧
      (sfAllocation N m53 (xWidth N) (minReserves P₀Lowerer N m53 (coherentXReserve P₀Lowerer N))).card =
        xWidth N + 4209 := by
  have hx := coherentX_P₀ hN
  rw [measuredReserves, measuredReserves, card_sfAllocation, card_sfAllocation, card_sfAllocation,
    card_sfAllocation, minReserves_P₀_2048 hN hodd (Or.inl rfl),
    minReserves_P₀_2048 hN hodd (Or.inr rfl), minReserves_P₀_2048 hN hodd (Or.inl rfl),
    minReserves_P₀_2048 hN hodd (Or.inr rfl), dataWidth_2048 hN, workWidth_m2048 hN,
    workWidth_m53 hN]
  simp only [true_and]
  exact ⟨by omega, by omega⟩

/-! ### Minimality at 2048 -/

/-- **`standardPolicy2`: the reserve premises hold iff `Rdata ≥ 43009` and `Rwork ≥ 43008`**, on
the scratch-free family, at either level, for either readout's exponent region and every control
in it. -/
theorem premises_standard_2048_iff {ℓ : ℕ} (hℓ : Level2048 ℓ) {xw : ℕ} {R : SFReserves}
    (hd : 2 ≤ R.data) (hw : 1 ≤ R.work) {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ}
    (hctrl : ctrl < xw + R.x) :
    ((∃ pl, (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).SitesFit
          standardLowerer pl) ∧
      (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).LeafCapacity) ↔
      43009 ≤ R.data ∧ 43008 ≤ R.work := by
  rw [premises_iff, poolNeed_standard_level hN hodd hℓ]
  simp only
  omega

/-- **`P₀`: iff `Rdata ≥ 3` and `Rwork ≥ 2`.** -/
theorem premises_P₀_2048_iff {ℓ : ℕ} (hℓ : Level2048 ℓ) {xw : ℕ} {R : SFReserves}
    (hd : 2 ≤ R.data) (hw : 1 ≤ R.work) {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ}
    (hctrl : ctrl < xw + R.x) :
    ((∃ pl, (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).SitesFit P₀Lowerer pl) ∧
      (sfConfig N ℓ xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).LeafCapacity) ↔
      3 ≤ R.data ∧ 2 ≤ R.work := by
  rw [premises_iff, poolNeed_P₀_level hN hodd hℓ]
  simp only
  omega

/-! ### The approximate core -/

/-- **Combined pool need of the approximate core, `standardPolicy2`**: the retained terms alone need
`(1335, 1334)` at `t = 85` (`w = 2347`) and `(320, 320)` at `t = 38` (`w = 2153`); with the exact
core's sites (which the approximate core still runs) the need is `(43008, 43007)` at both. -/
theorem poolNeed_approx_standard_2048 :
    poolNeed standardLowerer (approxWidths N Reference.m2048 85 85 85) = (1335, 1334) ∧
      poolNeed standardLowerer (approxWidths N m53 38 38 38) = (320, 320) ∧
      poolNeed standardLowerer (coreWidths N Reference.m2048 ++ approxWidths N Reference.m2048 85 85 85)
        = (43008, 43007) ∧
      poolNeed standardLowerer (coreWidths N m53 ++ approxWidths N m53 38 38 38) = (43008, 43007) := by
  have a2 : poolNeed standardLowerer (approxWidths N Reference.m2048 85 85 85) = (1335, 1334) := by
    rw [approxWidths_2048 hN, workWidth_m2048 hN]
    exact poolNeed_standard_approx_2347
  have a5 : poolNeed standardLowerer (approxWidths N m53 38 38 38) = (320, 320) := by
    rw [approxWidths_2048 hN, workWidth_m53 hN]
    exact poolNeed_standard_approx_2153
  refine ⟨a2, a5, ?_, ?_⟩
  · rw [poolNeed_append, a2, poolNeed_standard_level hN hodd (Or.inl rfl)]
    rfl
  · rw [poolNeed_append, a5, poolNeed_standard_level hN hodd (Or.inr rfl)]
    rfl

omit hN hodd in
theorem poolNeed_P₀_approx_2347 : poolNeed P₀Lowerer (approxSiteWidths 2048 2347 85 85 85) = (1, 1) := by
  rw [poolNeed_eq_budget]
  decide +kernel

omit hN hodd in
theorem poolNeed_P₀_approx_2153 : poolNeed P₀Lowerer (approxSiteWidths 2048 2153 38 38 38) = (1, 1) := by
  rw [poolNeed_eq_budget]
  decide +kernel

/-- **The approximate core's reserve premises, `standardPolicy2`, at the measured cutoffs**: iff
`Rdata ≥ 43009` and `Rwork ≥ 43008`, the same least reserves (and static totals) as the exact
core. -/
theorem approx_premises_standard_2048_iff {xw : ℕ} {R : SFReserves} (hd : 2 ≤ R.data)
    (hw : 1 ≤ R.work) {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ctrl < xw + R.x) :
    (((∃ pl, (sfConfig N Reference.m2048 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).Pools
          pl ∧
        (sfConfig N Reference.m2048 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).SitesFit
          standardLowerer pl ∧
        (sfConfig N Reference.m2048 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).ApproxFit
          standardLowerer pl 85 85 85) ∧
      (sfConfig N Reference.m2048 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).LeafCapacity)
        ↔ 43009 ≤ R.data ∧ 43008 ≤ R.work) ∧
    (((∃ pl, (sfConfig N m53 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).Pools pl ∧
        (sfConfig N m53 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).SitesFit
          standardLowerer pl ∧
        (sfConfig N m53 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).ApproxFit
          standardLowerer pl 38 38 38) ∧
      (sfConfig N m53 xw R (one_lt_of_is2048Bit hN) hd hw c hc ctrl hctrl).LeafCapacity)
        ↔ 43009 ≤ R.data ∧ 43008 ≤ R.work) := by
  obtain ⟨-, -, h2, h5⟩ := poolNeed_approx_standard_2048 hN hodd
  refine ⟨?_, ?_⟩
  · rw [approx_premises_iff, h2]
    simp only
    omega
  · rw [approx_premises_iff, h5]
    simp only
    omega

/-- **`P₀`'s approximate core**: the retained terms need `(1, 1)`, so the least reserves stay
`(3, 2)`. -/
theorem poolNeed_approx_P₀_2048 :
    poolNeed P₀Lowerer (coreWidths N Reference.m2048 ++ approxWidths N Reference.m2048 85 85 85) = (1, 1) ∧
      poolNeed P₀Lowerer (coreWidths N m53 ++ approxWidths N m53 38 38 38) = (1, 1) := by
  refine ⟨?_, ?_⟩
  · rw [poolNeed_append, approxWidths_2048 hN, workWidth_m2048 hN, poolNeed_P₀_approx_2347,
      poolNeed_P₀_level hN hodd (Or.inl rfl)]
    rfl
  · rw [poolNeed_append, approxWidths_2048 hN, workWidth_m53 hN, poolNeed_P₀_approx_2153,
      poolNeed_P₀_level hN hodd (Or.inr rfl)]
    rfl

end Hybrid2048

/-! ## Side by side -/

/-- **Side by side**, for every odd 2048-bit modulus (as a `ShorOrderFindingInstance`), both
levels. Hybrid = least scratch-free layout on which every reserve premise of the core theorems
holds; ForShor = its reference layout `allocateReferenceLayout P inst ℓ` (scratch and its reserve
included).

| policy, readout | `w = 2347` hybrid / ForShor | `w = 2153` hybrid / ForShor |
|---|---|---|
| `standardLowerer`, measured | 90414 / 225283 | 90220 / 225283 |
| `standardLowerer`, coherent | 135469 / 270338 | 135275 / 270338 |
| `P₀Lowerer`, measured | 4402 / 9395 | 4208 / 8619 |
| `P₀Lowerer`, coherent | xW + 4403 / xW + 9396 | xW + 4209 / xW + 8620 | -/
theorem static_side_by_side_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) :
    -- standardPolicy2, measured
    ((sfAllocation inst.N Reference.m2048 1
        (measuredReserves standardLowerer inst.N Reference.m2048)).card = 90414 ∧
      (referenceMeasuredAllocation standardLowerer inst Reference.m2048).card = 225283 ∧
      (sfAllocation inst.N m53 1 (measuredReserves standardLowerer inst.N m53)).card = 90220 ∧
      (referenceMeasuredAllocation standardLowerer inst m53).card = 225283) ∧
    -- standardPolicy2, coherent
    ((sfAllocation inst.N Reference.m2048 (xWidth inst.N) (minReserves standardLowerer inst.N
        Reference.m2048 (coherentXReserve standardLowerer inst.N))).card = 135469 ∧
      (referenceAllocation standardLowerer inst Reference.m2048).card = 270338 ∧
      (sfAllocation inst.N m53 (xWidth inst.N) (minReserves standardLowerer inst.N m53
        (coherentXReserve standardLowerer inst.N))).card = 135275 ∧
      (referenceAllocation standardLowerer inst m53).card = 270338) ∧
    -- P₀, measured
    ((sfAllocation inst.N Reference.m2048 1 (measuredReserves P₀Lowerer inst.N Reference.m2048)).card
        = 4402 ∧
      (referenceMeasuredAllocation P₀Lowerer inst Reference.m2048).card = 9395 ∧
      (sfAllocation inst.N m53 1 (measuredReserves P₀Lowerer inst.N m53)).card = 4208 ∧
      (referenceMeasuredAllocation P₀Lowerer inst m53).card = 8619) ∧
    -- P₀, coherent
    ((sfAllocation inst.N Reference.m2048 (xWidth inst.N)
        (minReserves P₀Lowerer inst.N Reference.m2048 (coherentXReserve P₀Lowerer inst.N))).card =
          xWidth inst.N + 4403 ∧
      (referenceAllocation P₀Lowerer inst Reference.m2048).card = xWidth inst.N + 9396 ∧
      (sfAllocation inst.N m53 (xWidth inst.N)
        (minReserves P₀Lowerer inst.N m53 (coherentXReserve P₀Lowerer inst.N))).card = xWidth inst.N + 4209 ∧
      (referenceAllocation P₀Lowerer inst m53).card = xWidth inst.N + 8620) := by
  obtain ⟨s1, s2, s3, s4⟩ := hybridStatic_standard_2048 hN hodd
  obtain ⟨p1, p2, p3, p4⟩ := hybridStatic_P₀_2048 hN hodd
  obtain ⟨r1, r2, r3, r4⟩ := referenceStatic_standard_2048 inst hN
  obtain ⟨q1, q2, q3, q4⟩ := referenceStatic_P₀_2048 inst hN
  exact ⟨⟨s1, r2, s2, r4⟩, ⟨s3, r1, s4, r3⟩, ⟨p1, q2, p2, q4⟩, ⟨p3, q1, p4, q3⟩⟩

end StaticLayout

/-! ## Cross-checks (`#eval`, compiled code; not proofs)

The board formula at the same widths, through ForShor's compiled `Policy.reserveNeed` (memoised in
compiled code, so these are evaluations, not kernel facts), and ForShor's own `referenceFlag + 1` on
its concrete instance `instance2048`. Independent numerical test (not a proof): the Python board
code `policy_shor_price.layout_need` / `layout_qubits` (forshor-submissions 471ba21), run on
`PhasePolicy.const` of the `standardLoweringSetup 2` table (exported from Lean) and on the
empty-band policy, prints the same reserves and totals: `standardLowerer` 270338 at every
(level, `xW`), reserves (40960 | 40961, 43009, 87765 | 87959, 85714 | 85908); `P₀Lowerer` 12899 / 12898
(`w = 2347`, `xW` 4096 / 4095) and 12511 / 12510 (`w = 2153`), reserves (2, 3, 2, 2). -/

-- cross-check: board formula, standardPolicy2, (xW, w) = (4096, 2347), (4095, 2347), (4096, 2153)
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed standardPolicy2) 4096 2048 2347 4398
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed standardPolicy2) 4095 2048 2347 4398
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed standardPolicy2) 4096 2048 2153 4204
-- cross-check: board formula, P₀ (expected 12899, 12898, 12511, 12510 from the Python run)
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed P₀) 4096 2048 2347 4398
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed P₀) 4095 2048 2347 4398
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed P₀) 4096 2048 2153 4204
#eval StaticLayout.boardLayoutQubits (Policy.reserveNeed P₀) 4095 2048 2153 4204
-- cross-check: ForShor's own layout on the concrete instance `instance2048` (N = 2^2048 - 1)
#eval Reference.referenceFlag standardPolicy2 instance2048 Reference.m2048 + 1
#eval Reference.referenceFlag P₀ instance2048 Reference.m2048 + 1

#print axioms StaticLayout.qftWorkspaceNeedOf_eq_fast
#print axioms StaticLayout.referenceSiteReserve_eq
#print axioms StaticLayout.referenceReserves_eq
#print axioms StaticLayout.needAt_standard_2347
#print axioms StaticLayout.needAt_standard_2153
#print axioms StaticLayout.needAt_P₀
#print axioms StaticLayout.boardNeedAt
#print axioms StaticLayout.boardLayoutQubits_2048
#print axioms StaticLayout.referenceReserves_standard_2048
#print axioms StaticLayout.referenceReserves_P₀_2048
#print axioms StaticLayout.referenceStatic_standard_2048
#print axioms StaticLayout.referenceStatic_P₀_2048
#print axioms StaticLayout.hybridOnReference_standard_2048
#print axioms StaticLayout.minReserves_standard_2048
#print axioms StaticLayout.minReserves_P₀_2048
#print axioms StaticLayout.coherentX_standard
#print axioms StaticLayout.coherentX_P₀
#print axioms StaticLayout.hybridStatic_standard_2048
#print axioms StaticLayout.hybridStatic_P₀_2048
#print axioms StaticLayout.premises_standard_2048_iff
#print axioms StaticLayout.premises_P₀_2048_iff
#print axioms StaticLayout.poolNeed_approx_standard_2048
#print axioms StaticLayout.approx_premises_standard_2048_iff
#print axioms StaticLayout.poolNeed_approx_P₀_2048
#print axioms StaticLayout.static_side_by_side_2048

end Hybrid
