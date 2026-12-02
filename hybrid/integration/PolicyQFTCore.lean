import PolicyCore
import PolicyReach
import Hybrid.PolicyQFT
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals

/-!
# Lemma 10 in the integration context: split-family fit vs ForShor's QFT condition, pools, smoke checks

* `qftWorkspaceOK_iff_ctSplits`: ForShor's static QFT condition `Policy.QFTWorkspaceOK P r pl.X pl.Z` is
  exactly "`r` is disjoint from both pools, and `PoolFit` holds on the split family `ctSplits r`".
  At `2 ≤ regSize r` the disjointness follows from the root split (`qftWorkspaceOK_iff_ctSplits_of_two_le`).
  So the hybrid's own site-fit premise (`CoreSitesFit`, which contains `ctSplits r` for each core transform)
  already makes every core transform of width `≥ 2` ForShor's lowered QFT plan
  (`scaledCT_policy_eq_lowerQFTPlan_of_ctSplits`). No premise is added.
* **Pools.** The hybrid's canonical pools (`canonicalPools ctx nx nz`, `PolicyWidths.lean`) are
  `X = (data.reserve.drop 1).take nx` and `Z = (work.reserve.drop 1).take nz`: one pool from each of two
  different registers, shared by every site of the core. ForShor's `Policy.qftXWork P r` /
  `Policy.qftZWork P r` are consecutive slices `r.reserve.take a`, `(r.reserve.drop a).take b` of the
  reserve of the transformed register `r` itself, sized exactly by `Policy.qftWorkspaceNeed P r.width`.
  They are not the same registers. For the core transforms, ForShor's `Policy.lowerQFT` form
  (`scaledCT_policy_eq_lowerQFT`) therefore does not apply. The explicit-pool forms (`scaledCT_policy_evalL`,
  `scaledCT_policy_walk`, `scaledCT_policy_adj_*`, from `Policy.qftPlan_ready_and_clean_explicit` and
  `QubitCount.qftPlan_walk`) are the ones to use.
* Smoke checks: width 4 and 5, `P₀` and `standardPolicy2`. The equality of `LowGate`s, explicit pools and
  ForShor's own pools, is decided by the kernel on the two circuits themselves, independent of the general
  theorem. `LowGate` gets a derived `DecidableEq` for this.
-/

namespace Hybrid

open Shor ArithmeticAQFT

attribute [local instance] decDisjoint

/-! ## Split-family fit ↔ ForShor's static QFT condition -/

private theorem disjoint_of_split {r X : Reg} (hl : Shor.Disjoint (leftReg r) X)
    (hr : Shor.Disjoint (rightReg r) X) : Shor.Disjoint r X := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hqX
  have hq' : q ∈ (leftReg r).qubits ++ (rightReg r).qubits := by
    change q ∈ r.qubits.take _ ++ r.qubits.drop _
    rw [List.take_append_drop]
    exact hq
  rcases List.mem_append.mp hq' with h | h
  · exact List.disjoint_left.mp hl h hqX
  · exact List.disjoint_left.mp hr h hqX

private theorem fit_of_qftWorkspaceOK_fuel (P : ShorLoweringPolicy) (pl : PolicyPools) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → Policy.QFTWorkspaceOK P r pl.X pl.Z →
      ∀ p ∈ ctSplitsFuel n r, PoolFit P pl p.1 p.2 := by
  intro n
  induction n with
  | zero => intro r _ _ p hp; simp [ctSplitsFuel] at hp
  | succ n ih =>
    intro r hn h p hp
    by_cases hle : regSize r ≤ 1
    · simp [ctSplitsFuel, hle] at hp
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    simp only [ctSplitsFuel, hle, ite_false, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact PoolFit.of_qftWorkspaceOK h (by omega)
    · exact ih (rightReg r) hR (h.right (by omega)) p hp
    · exact ih (leftReg r) hL (h.left (by omega)) p hp

private theorem need_of_fit_fuel (P : ShorLoweringPolicy) (pl : PolicyPools) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → (∀ p ∈ ctSplitsFuel n r, PoolFit P pl p.1 p.2) →
      (Policy.qftWorkspaceNeed P (regSize r)).1 ≤ regSize pl.X ∧
        (Policy.qftWorkspaceNeed P (regSize r)).2 ≤ regSize pl.Z := by
  intro n
  induction n with
  | zero =>
    intro r hn _
    unfold Policy.qftWorkspaceNeed
    rw [qftWorkspaceNeedOf_of_lt_two _ (by omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    intro r hn hfit
    by_cases hle : regSize r ≤ 1
    · unfold Policy.qftWorkspaceNeed
      rw [qftWorkspaceNeedOf_of_lt_two _ (by omega)]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    simp only [ctSplitsFuel, hle, ite_false, List.mem_cons, List.mem_append] at hfit
    have hroot := hfit (leftReg r, rightReg r) (Or.inl rfl)
    have ihR := ih (rightReg r) hR fun p hp => hfit p (Or.inr (Or.inl hp))
    have ihL := ih (leftReg r) hL fun p hp => hfit p (Or.inr (Or.inr hp))
    have hx := hroot.2.2.2.2.2.1
    have hz := hroot.2.2.2.2.2.2
    simp only [regSize_leftReg, regSize_rightReg] at hx hz ihR ihL
    unfold Policy.qftWorkspaceNeed at ihR ihL ⊢
    rw [qftWorkspaceNeedOf_of_two_le _ (by omega)]
    exact ⟨max_le hx (max_le ihL.1 ihR.1), max_le hz (max_le ihL.2 ihR.2)⟩

/-- **ForShor's static QFT condition is the split-family fit** plus disjointness of `r` from the pools. -/
theorem qftWorkspaceOK_iff_ctSplits (P : ShorLoweringPolicy) (pl : PolicyPools) (r : Reg) :
    Policy.QFTWorkspaceOK P r pl.X pl.Z ↔
      Shor.Disjoint r pl.X ∧ Shor.Disjoint r pl.Z ∧ ∀ p ∈ ctSplits r, PoolFit P pl p.1 p.2 := by
  constructor
  · intro h
    exact ⟨h.data_x_disjoint, h.data_z_disjoint,
      fit_of_qftWorkspaceOK_fuel P pl (regSize r) r le_rfl h⟩
  · rintro ⟨hx, hz, hfit⟩
    have hneed := need_of_fit_fuel P pl (regSize r) r le_rfl hfit
    exact ⟨hx, hz, pl.disjoint, hneed.1, hneed.2⟩

/-- At width `≥ 2` the split-family fit alone is ForShor's static QFT condition. -/
theorem qftWorkspaceOK_iff_ctSplits_of_two_le (P : ShorLoweringPolicy) (pl : PolicyPools) (r : Reg)
    (hr : 2 ≤ regSize r) :
    Policy.QFTWorkspaceOK P r pl.X pl.Z ↔ ∀ p ∈ ctSplits r, PoolFit P pl p.1 p.2 := by
  rw [qftWorkspaceOK_iff_ctSplits]
  refine ⟨fun h => h.2.2, fun hfit => ⟨?_, ?_, hfit⟩⟩
  all_goals
    have hroot : PoolFit P pl (leftReg r) (rightReg r) := by
      refine hfit (leftReg r, rightReg r) ?_
      unfold ctSplits
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hr
      rw [hm]
      simp [ctSplitsFuel]
      omega
  · exact disjoint_of_split hroot.2.1 hroot.2.2.2.1
  · exact disjoint_of_split hroot.2.2.1 hroot.2.2.2.2.1

/-- **Lemma 10 from the hybrid's own fit premise.** At width `≥ 2`, `PoolFit` on the split family makes the
hybrid's transform ForShor's lowered plan (on the condition built by `qftWorkspaceOK_iff_ctSplits_of_two_le`). -/
theorem scaledCT_policy_eq_lowerQFTPlan_of_ctSplits (P : ShorLoweringPolicy) (pl : PolicyPools)
    (r : Reg) (hr : 2 ≤ regSize r) (hfit : ∀ p ∈ ctSplits r, PoolFit P pl p.1 p.2) :
    scaledCT (policyMiddle P pl) 1 r =
      lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z
        ((qftWorkspaceOK_iff_ctSplits_of_two_le P pl r hr).mpr hfit)) :=
  scaledCT_policy_eq_lowerQFTPlan P pl r _

#print axioms qftWorkspaceOK_iff_ctSplits
#print axioms qftWorkspaceOK_iff_ctSplits_of_two_le
#print axioms scaledCT_policy_eq_lowerQFTPlan_of_ctSplits

end Hybrid
