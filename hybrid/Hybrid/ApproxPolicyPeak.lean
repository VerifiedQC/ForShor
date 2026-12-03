import Hybrid.PolicyPeak
import Hybrid.CoreFrame
import Hybrid.ApproxCT

/-!
# Peak walk of the leading-bit (approximate) Cooley–Tukey transform with the policy middle

The approximate transform of the policy core (`approxCTWith`, `integration/PolicyCore.lean`) is
the leading-bit plan `leadingPlan r t` lowered with one middle call per split node, on the
high-bit views `highReg (leftReg r') t × highReg (rightReg r') t`. This file is its walk in
ForShor's qubit-count model (`QubitCount.after`, `QubitCount.peak`, `QubitCount.WellFormed`), in
the `WalkFact` form of `Hybrid/PolicyPeak.lean`.

* `approxQftPeak F t n`: ForShor's `Rec.qftPeakOf` (the recursion of `Rec.qftPeak`) with the split
  product `pp(min (n/2) t + 1, min (n - n/2) t + 1)` in place of `pp(n/2 + 1, n - n/2 + 1)`
  (`approxQftPeak_split`, `approxQftPeak_lt_two`). With full retention (`n - n/2 ≤ t`) it is
  `qftPeakL F n` (`approxQftPeak_of_le`).
* `leadingCTWith m t r`: the circuit of `approxCTWith` (equal to it by `rfl`), stated here so that
  the `Hybrid` library does not import the integration library.
* `leadingCTWith_fact` (**equality**): with `r` live, the pools not live and the policy fitting at
  every retained term (`CTSplitsFit (LeadingFit Lw pl t)`), the transform with the policy middle
  returns to `L` and peaks at exactly `L.card + approxQftPeak F t (regSize r)`, in either direction
  (hence also its adjoint, `leadingCTWith_adj_fact`), well formed.
* `leadingCTWith_ownedFoot_in`: its `ownedFoot` (hence its walk reach) lies in `r` and the
  middle's fixed wires.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The budget -/

/-- A phase-product peak with both grown operand widths capped at `t + 1`. -/
def truncPeak (pp : ℕ → ℕ → ℕ) (t a b : ℕ) : ℕ := pp (min a (t + 1)) (min b (t + 1))

/-- Peak extra qubits of the leading-bit transform with cutoff `t` on `n` qubits: the recursion of
ForShor's `Rec.qftPeak`, with every split product on the high-bit views. -/
def approxQftPeak {Lw : PhaseProductLowerer} (F : PhaseProductLowerer.Facts Lw) (t n : ℕ) : ℕ :=
  Rec.qftPeakOf (truncPeak (F.peak.need) t) n

theorem approxQftPeak_lt_two {Lw : PhaseProductLowerer} (F : PhaseProductLowerer.Facts Lw) (t : ℕ) {n : ℕ} (h : n < 2) :
    approxQftPeak F t n = 0 := by
  interval_cases n <;> simp [approxQftPeak, Rec.qftPeakOf]

theorem approxQftPeak_split {Lw : PhaseProductLowerer} (F : PhaseProductLowerer.Facts Lw) (t : ℕ) {n : ℕ} (h : 2 ≤ n) :
    approxQftPeak F t n =
      max (2 + F.peak.need (min (n / 2) t + 1) (min (n - n / 2) t + 1))
        (max (approxQftPeak F t (n / 2)) (approxQftPeak F t (n - n / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have e : ∀ a, min (a + 1) (t + 1) = min a t + 1 := fun a => by omega
  simp only [approxQftPeak]
  rw [Rec.qftPeakOf]
  simp only [truncPeak, e]

/-- **Full retention.** When the cutoff covers the larger half, the leading-bit budget is
ForShor's QFT budget. -/
theorem approxQftPeak_of_le {Lw : PhaseProductLowerer} (F : PhaseProductLowerer.Facts Lw) {t : ℕ} :
    ∀ n, n - n / 2 ≤ t → approxQftPeak F t n = qftPeakL F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ht
    by_cases h2 : 2 ≤ n
    · rw [approxQftPeak_split F t h2, qftPeakL_split F h2,
        ih (n / 2) (by omega) (by omega), ih (n - n / 2) (by omega) (by omega)]
      rw [min_eq_left (show n / 2 ≤ t by omega), min_eq_left ht]
    · rw [approxQftPeak_lt_two F t (by omega), qftPeakL_lt_two F (by omega)]

/-! ## The circuit -/

/-- The retained middle call at a split node: the middle on the high-bit views of both halves. -/
def leadingMiddleCall (m : Middle) (t : ℕ) (r : Reg) : LowGate :=
  m (highReg (leftReg r) t) (highReg (rightReg r) t)
    (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t)))

/-- The leading-bit transform with middle `m` and cutoff `t` (the circuit of `approxCTWith`). -/
def leadingCTWith (m : Middle) (t : ℕ) (r : Reg) : LowGate :=
  (leadingPlan r t).lowerWith (fun r _ => leadingMiddleCall m t r) .RadixReverse

section Equations

variable (m : Middle) (t : ℕ)

theorem leadingCTWith_of_zero {r : Reg} (h : regSize r = 0) : leadingCTWith m t r = .id := by
  rw [leadingCTWith, leadingPlan]
  simp [h, QFTPlan.lowerWith]

theorem leadingCTWith_of_one {r : Reg} (h : regSize r = 1) :
    leadingCTWith m t r = .H (r.lowQubit (by omega)) := by
  rw [leadingCTWith, leadingPlan]
  simp [h, QFTPlan.lowerWith]

theorem leadingCTWith_of_two {r : Reg} (h : 2 ≤ regSize r) :
    leadingCTWith m t r = (leadingCTWith m t (rightReg r) ;; leadingMiddleCall m t r ;;
      leadingCTWith m t (leftReg r) ;; .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [leadingCTWith, leadingPlan]
  simp [h0, h1, QFTPlan.lowerWith, leadingCTWith]

end Equations

theorem regSize_highReg' (r : Reg) (t : ℕ) : regSize (highReg r t) = min (regSize r) t :=
  highReg_width r t

theorem regQubitSet_highReg (r : Reg) (t : ℕ) : regQubitSet (highReg r t) ⊆ regQubitSet r :=
  QubitCount.regQubitSet_subset_of_sublist (List.drop_sublist _ _)

/-! ## The walk -/

/-- The fit of the policy at the retained term of a split node `(x, z)`. -/
def LeadingFit (Lw : PhaseProductLowerer) (pl : PolicyPools) (t : ℕ) (x z : Reg) : Prop :=
  PoolFit Lw pl (highReg x t) (highReg z t)

/-- **The leading-bit transform with the policy middle.** With `r` live, the pools not live and
every retained term fitting, `leadingCTWith (policyMiddle Lw pl) t r` returns to `L` and peaks
exactly `approxQftPeak F t (regSize r)` above it, in either direction. -/
theorem leadingCTWith_fact {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
    (t : ℕ) {L : Finset ℕ} (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → CTSplitsFit (LeadingFit Lw pl t) n r →
      regQubitSet r ⊆ L →
      WalkFact (scratchFor Lw.policy.negation) L (leadingCTWith (policyMiddle Lw pl) t r)
        (approxQftPeak F t (regSize r)) := by
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    have h0 : regSize r = 0 := by omega
    rw [leadingCTWith_of_zero _ _ h0, approxQftPeak_lt_two F t (by omega)]
    exact WalkFact.id
  | succ n ih =>
    intro r hr hfit hL
    by_cases h0 : regSize r = 0
    · rw [leadingCTWith_of_zero _ _ h0, approxQftPeak_lt_two F t (by omega)]
      exact WalkFact.id
    by_cases h1 : regSize r = 1
    · rw [leadingCTWith_of_one _ _ h1, approxQftPeak_lt_two F t (by omega)]
      apply WalkFact.H
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    obtain ⟨hm, hR, hLf⟩ := hfit h2
    rw [leadingCTWith_of_two _ _ h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) hR
      ((regQubitSet_rightReg r).trans hL)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) hLf
      ((regQubitSet_leftReg r).trans hL)
    have fM := policyMiddle_fact hP F pl hm
      (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t)))
      (((regQubitSet_highReg _ t).trans (regQubitSet_leftReg r)).trans hL)
      (((regQubitSet_highReg _ t).trans (regQubitSet_rightReg r)).trans hL) hpool
    have fX := WalkFact.RadixReverse Lw.policy.negation (regSize r / 2) hL
    refine (fR.seq (fM.seq (fL.seq fX))).congr ?_
    rw [approxQftPeak_split F t h2]
    simp only [regSize_leftReg, regSize_rightReg, regSize_highReg']
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-- `leadingCTWith_fact` at the natural fuel. -/
theorem leadingCTWith_fact' {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
    (t : ℕ) {L : Finset ℕ} (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z))
    {r : Reg} (hfit : CTSplitsFit (LeadingFit Lw pl t) (regSize r) r) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (leadingCTWith (policyMiddle Lw pl) t r)
      (approxQftPeak F t (regSize r)) :=
  leadingCTWith_fact hP F pl t hpool _ r le_rfl hfit hr

/-- The adjoint: the same walk fact. -/
theorem leadingCTWith_adj_fact {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
    (t : ℕ) {L : Finset ℕ} (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z))
    {r : Reg} (hfit : CTSplitsFit (LeadingFit Lw pl t) (regSize r) r) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (leadingCTWith (policyMiddle Lw pl) t r).adj
      (approxQftPeak F t (regSize r)) :=
  (leadingCTWith_fact' hP F pl t hpool hfit hr).adj

/-! ## `ownedFoot` -/

/-- The `ownedFoot` of the leading-bit transform lies in `r` and the middle's fixed wires. -/
theorem leadingCTWith_ownedFoot_in {S : Finset ℕ} (m : Middle) (hm : MiddleOwnedFootIn S m)
    (t : ℕ) : ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      (leadingCTWith m t r).ownedFoot ⊆ r.qubits.toFinset ∪ S := by
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [leadingCTWith_of_zero m t (by omega)]
    simp [LowGate.ownedFoot]
  | succ n ih =>
    intro r hr
    by_cases h0 : regSize r = 0
    · rw [leadingCTWith_of_zero m t h0]
      simp [LowGate.ownedFoot]
    by_cases h1 : regSize r = 1
    · rw [leadingCTWith_of_one m t h1]
      simp only [LowGate.ownedFoot, Finset.singleton_subset_iff, Finset.mem_union,
        List.mem_toFinset]
      exact Or.inl (List.get_mem _ _)
    have h2 : 2 ≤ regSize r := by omega
    rw [leadingCTWith_of_two m t h2]
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := fun q hq =>
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hr' : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := fun q hq =>
      List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    have hmid : (leadingMiddleCall m t r).ownedFoot ⊆ r.qubits.toFinset ∪ S := by
      refine (hm _ _ _).trans ?_
      intro q hq
      simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
      rcases hq with (h | h) | h
      · exact Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop h))
      · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_drop h))
      · exact Or.inr h
    simp only [LowGate.ownedFoot, Finset.union_subset_iff]
    exact ⟨(ih (rightReg r) (by rw [regSize_rightReg]; omega)).trans
        (Finset.union_subset_union hr' subset_rfl), hmid,
      (ih (leftReg r) (by rw [regSize_leftReg]; omega)).trans
        (Finset.union_subset_union hl subset_rfl), Finset.subset_union_left⟩

#print axioms approxQftPeak_lt_two
#print axioms approxQftPeak_split
#print axioms approxQftPeak_of_le
#print axioms leadingCTWith_of_two
#print axioms leadingCTWith_fact
#print axioms leadingCTWith_adj_fact
#print axioms leadingCTWith_ownedFoot_in

end Hybrid
