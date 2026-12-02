import AqftDriver
import ApproxQFT.Construction.TableCT

/-!
# The walk of forshor_aqft's `tableCT` (the `arithmeticCT t` choice on the reference core)

`tableCT P t r X Z` is ApproxQFT's leading-bit plan whose retained middle at each split is the
policy's phase product of the high-bit views on the register's own reserve pools `X`, `Z`
(`tableMiddle`, `lowerGateRec (Policy.phaseProdUsingPlan P (tableAngle r t) (tableWorkspace h hn))`).
At a split that product is the hybrid's `policyProduct` on the pools `⟨X, Z⟩` (`tableMiddle_eq`,
by `rfl`: the same workspace, both reserves `X`, `Z`), so the walk is the hybrid's own
`policyProduct_fact` at every node, the same recursion as `leadingCTWith_fact`.

* `tableCT_fact`: with `r` live and the pools not, `tableCT P t r X Z` returns to `L` and peaks at
  `|L| + approxQftPeak P t (regSize r)`, in either direction (ForShor's `reverse`).
* `tableCT_reserve_fact`: on an `ExtReg` with `TableReserveOK` (forshor_aqft's `ReserveFits` of
  `arithmeticCT t`), its pools taken from the register's reserve, as `FourierChoice.circuit` lowers.
* `reserveFits_arith_iff`: that `ReserveFits` is the width-only inequality
  `(aqftTableNeed P t w).1 + (aqftTableNeed P t w).2 ≤ capacity` (`tableWorkspaceNeed_eq`: `aqftTableNeed` is
  `tableWorkspaceNeed` by `rfl`): a predicate of the policy, `t` and the register's width and capacity alone.
  ForShor's acceptance check does not decide it; ForShor states it as an unchecked premise of `arithmeticCT t`.
-/

namespace Hybrid.AqftPeak

open Shor Shor.QubitCount ArithmeticAQFT

variable {P : ShorLoweringPolicy} {t : ℕ}

/-- The register's own pools as the hybrid's `PolicyPools`. -/
def tablePools {r X Z : Reg} (h : TableWorkspaceOK P t r X Z) : PolicyPools := ⟨X, Z, h.work_disjoint⟩

/-- The retained product of a split fits the pools (`PoolFit`): the workspace `tableWorkspace` builds. -/
theorem tableFit {r X Z : Reg} (h : TableWorkspaceOK P t r X Z) (hn : 2 ≤ regSize r) :
    PoolFit P (tablePools h) (highReg (leftReg r) t) (highReg (rightReg r) t) := by
  let ws := tableWorkspace h hn
  have hx : 1 + (Policy.reserveNeed P (min (leftReg r).width t + 1)
      (min (rightReg r).width t + 1)).1 ≤ regSize X := by
    apply le_trans _ h.x_large_enough
    change 1 + (Policy.reserveNeed P (min (regSize (leftReg r)) t + 1)
      (min (regSize (rightReg r)) t + 1)).1 ≤ _
    rw [regSize_leftReg, regSize_rightReg]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    simp [hm, tableWorkspaceNeed, qftWorkspaceNeedOf, retainedSignedNeed]
  have hz : 1 + (Policy.reserveNeed P (min (leftReg r).width t + 1)
      (min (rightReg r).width t + 1)).2 ≤ regSize Z := by
    apply le_trans _ h.z_large_enough
    change 1 + (Policy.reserveNeed P (min (regSize (leftReg r)) t + 1)
      (min (regSize (rightReg r)) t + 1)).2 ≤ _
    rw [regSize_leftReg, regSize_rightReg]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    simp [hm, tableWorkspaceNeed, qftWorkspaceNeedOf, retainedSignedNeed]
  refine ⟨ws.xz_disjoint, ws.x_reserve_disjoint, List.Disjoint.symm ws.zReserve_not_x,
    List.Disjoint.symm ws.xReserve_not_z, ws.z_reserve_disjoint, ?_, ?_⟩
  · change 1 + (Policy.reserveNeed P ((highReg _ t).width + 1) ((highReg _ t).width + 1)).1 ≤ regSize X
    simpa only [highReg_width] using hx
  · change 1 + (Policy.reserveNeed P ((highReg _ t).width + 1) ((highReg _ t).width + 1)).2 ≤ regSize Z
    simpa only [highReg_width] using hz

/-- **The table middle is the hybrid's policy product on the register's pools.** -/
theorem tableMiddle_eq {r X Z : Reg} (h : TableWorkspaceOK P t r X Z) (hn : 2 ≤ regSize r) :
    tableMiddle h hn = policyProduct P (tablePools h) (tableFit h hn) (tableAngle r t) := rfl

theorem tableCT_of_zero (X Z : Reg) {r : Reg} (h0 : regSize r = 0) : tableCT P t r X Z = .id := by
  rw [tableCT, leadingPlan]
  simp [h0, QFTPlan.lowerWith]

theorem tableCT_of_one (X Z : Reg) {r : Reg} (h1 : regSize r = 1) :
    tableCT P t r X Z = .H (r.lowQubit (by omega)) := by
  rw [tableCT, leadingPlan]
  simp [h1, QFTPlan.lowerWith]

/-- **The walk of `tableCT`.** With `r` live and neither pool live it returns to `L` and peaks at
`|L| + approxQftPeak P t (regSize r)`, in either direction. -/
theorem tableCT_fact (hP : P.Admissible) {X Z : Reg} {L : Finset ℕ}
    (hpool : _root_.Disjoint L (regQubitSet X ∪ regQubitSet Z)) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → TableWorkspaceOK P t r X Z → regQubitSet r ⊆ L →
      WalkFact (scratchFor P.negation) L (tableCT P t r X Z) (approxQftPeak P t (regSize r)) := by
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    rw [tableCT_of_zero X Z (by omega), approxQftPeak_lt_two P t (by omega)]
    exact WalkFact.id
  | succ n ih =>
    intro r hr h hL
    by_cases h0 : regSize r = 0
    · rw [tableCT_of_zero X Z h0, approxQftPeak_lt_two P t (by omega)]
      exact WalkFact.id
    by_cases h1 : regSize r = 1
    · rw [tableCT_of_one X Z h1, approxQftPeak_lt_two P t (by omega)]
      apply WalkFact.H
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    rw [tableCT_split h h2, tableMiddle_eq h h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) (h.right h2)
      ((regQubitSet_rightReg r).trans hL)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) (h.left h2)
      ((regQubitSet_leftReg r).trans hL)
    have fM := policyProduct_fact hP (tablePools h) (tableFit h h2) (tableAngle r t)
      (((regQubitSet_highReg _ t).trans (regQubitSet_leftReg r)).trans hL)
      (((regQubitSet_highReg _ t).trans (regQubitSet_rightReg r)).trans hL) hpool
    have fX := WalkFact.RadixReverse P.negation (regSize r / 2) hL
    refine (fR.seq (fM.seq (fL.seq fX))).congr ?_
    rw [approxQftPeak_split P t h2]
    simp only [regSize_leftReg, regSize_rightReg, regSize_highReg']
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-- The pools of a reserve-backed table transform lie in the register's reserve. -/
theorem tablePools_subset (P : ShorLoweringPolicy) (t : ℕ) (r : ExtReg) :
    regQubitSet (qftXWorkOf (tableWorkspaceNeed P t) r) ∪ regQubitSet (qftZWorkOf (tableWorkspaceNeed P t) r) ⊆
      regQubitSet r.reserve := by
  intro q hq
  rw [mem_regQubitSet]
  rcases Finset.mem_union.mp hq with hx | hz
  · rw [mem_regQubitSet] at hx
    exact tableReserve_subset P t r (List.mem_append_left _ hx)
  · rw [mem_regQubitSet] at hz
    exact tableReserve_subset P t r (List.mem_append_right _ hz)

/-- **`arithmeticCT t` as forshor_aqft lowers it** (`FourierChoice.circuit`): on an `ExtReg` whose
reserve fits the table (`TableReserveOK`), with the active register live and the reserve not. -/
theorem tableCT_reserve_fact (hP : P.Admissible) {r : ExtReg} (hfit : TableReserveOK P t r) {L : Finset ℕ}
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    WalkFact (scratchFor P.negation) L
      (tableCT P t r.active (qftXWorkOf (tableWorkspaceNeed P t) r) (qftZWorkOf (tableWorkspaceNeed P t) r))
      (approxQftPeak P t r.width) :=
  tableCT_fact hP (Finset.disjoint_of_subset_right (tablePools_subset P t r) hres) _ _ le_rfl
    hfit.explicitWorkspace hr

/-! ## `ReserveFits` is width-only -/

/-- The table's workspace need at width `w` (`tableWorkspaceNeed`, by `rfl`): a function of the width alone. -/
def aqftTableNeed (P : ShorLoweringPolicy) (t : ℕ) : ℕ → ℕ × ℕ :=
  qftWorkspaceNeedOf fun wx wz => Policy.reserveNeed P (min (wx - 1) t + 1) (min (wz - 1) t + 1)

theorem tableWorkspaceNeed_eq (P : ShorLoweringPolicy) (t : ℕ) : tableWorkspaceNeed P t = aqftTableNeed P t := rfl

/-- **forshor_aqft's `ReserveFits` of `arithmeticCT t` is a width-only inequality**
(an inequality on `r.width` and `r.capacity` alone). -/
theorem reserveFits_arith_iff (P : ShorLoweringPolicy) (t : ℕ) (r : ExtReg) :
    (FourierChoice.arithmeticCT t).ReserveFits P r ↔
      (aqftTableNeed P t r.width).1 + (aqftTableNeed P t r.width).2 ≤ r.capacity :=
  ⟨fun h => h.reserve_large_enough, fun h => ⟨h⟩⟩

/-- The other choices need no reserve. -/
theorem reserveFits_of_ne (P : ShorLoweringPolicy) (r : ExtReg) {c : FourierChoice} (hc : ∀ t, c ≠ .arithmeticCT t) :
    c.ReserveFits P r := by
  cases c with
  | arithmeticCT t => exact absurd rfl (hc t)
  | _ => trivial

#print axioms tableWorkspaceNeed_eq
#print axioms reserveFits_arith_iff
#print axioms reserveFits_of_ne

#print axioms tableFit
#print axioms tableMiddle_eq
#print axioms tableCT_fact
#print axioms tableCT_reserve_fact

end Hybrid.AqftPeak
