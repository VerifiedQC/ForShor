import ApproxQFT.Construction.CooleyTukey
import ApproxQFT.Proofs.TruncatedCounts

namespace ArithmeticAQFT
open Shor

def ctCPCount (n t : ℕ) : ℕ :=
  if _h : 2 ≤ n then
    ctCPCount (n-n/2) t + min (n/2) t * min (n-n/2) t + ctCPCount (n/2) t
  else 0
termination_by n

theorem ct_logicalCPCount (r : Reg) (t : ℕ) :
    (logicalCPHistogram (leadingPlan r t)).card = ctCPCount (regSize r) t := by
  rw [leadingPlan]
  split
  · rename_i h
    simp [h, logicalCPHistogram, ctCPCount]
  · split
    · rename_i h
      simp [h, logicalCPHistogram, ctCPCount]
    · have h : 2 ≤ regSize r := by omega
      rw [ctCPCount, dite_eq_left h, logicalCPHistogram, Multiset.card_add, Multiset.card_add,
        Multiset.coe_card, List.length_map, leadingPairs_length,
        ct_logicalCPCount (rightReg r) t, ct_logicalCPCount (leftReg r) t]
      simp only [regSize_leftReg, regSize_rightReg,
        show (leftReg r).width = regSize r/2 from regSize_leftReg r,
        show (rightReg r).width = regSize r-regSize r/2 from regSize_rightReg r]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

/-- Support at one node. All high-bit index sums between the two extremes occur. -/
theorem leadingPairs_orders (r : Reg) (t : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ regSize r) :
    ((leadingPairs r t).map CrossPair.order).toFinset =
      Finset.Icc 2 (min (leftReg r).width t + min (rightReg r).width t) := by
  let a := (leftReg r).width
  let b := (rightReg r).width
  let u := min a t
  let v := min b t
  have ha : a = regSize r/2 := regSize_leftReg r
  have hb : b = regSize r-regSize r/2 := regSize_rightReg r
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hab : regSize r = a+b := by omega
  ext k
  simp only [List.mem_toFinset, List.mem_map, leadingPairs, List.mem_flatMap, leadingIndices,
    List.mem_finRange, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨p, ⟨i, ⟨i', rfl⟩, j, ⟨j', rfl⟩, rfl⟩, rfl⟩
    change 2 ≤ regSize r - ((a-u+i'.val)+(b-v+j'.val)) ∧ regSize r - ((a-u+i'.val)+(b-v+j'.val)) ≤ u+v
    have hi : i'.val < u := i'.isLt
    have hj : j'.val < v := j'.isLt
    have hua : u ≤ a := min_le_left ..
    have hvb : v ≤ b := min_le_left ..
    omega
  · rintro ⟨hlo, hhi⟩
    change k ≤ u+v at hhi
    let i : Fin u := ⟨min (u-1) (u+v-k), by omega⟩
    let j : Fin v := ⟨u+v-k-i.val, by dsimp [i]; omega⟩
    refine ⟨(leadingIndex a t i, leadingIndex b t j),
      ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, ?_⟩
    change regSize r - ((a-u+i.val)+(b-v+j.val)) = k
    have hua : u ≤ a := min_le_left ..
    have hvb : v ≤ b := min_le_left ..
    dsimp only [i,j]
    omega

/-- Every descendant's retained order range lies inside its parent's range. -/
def ctAngleSupport (n t : ℕ) : Finset Angle :=
  (Finset.Icc 2 (min (n/2) t + min (n-n/2) t)).image (fun k => 2 / 2^k)

private theorem support_mono {m n : ℕ} (h : m ≤ n) (t : ℕ) :
    ctAngleSupport m t ⊆ ctAngleSupport n t := by
  apply Finset.image_subset_image
  apply Finset.Icc_subset_Icc le_rfl
  exact Nat.add_le_add (min_le_min_right _ (by omega)) (min_le_min_right _ (by omega))

theorem ct_angleSupport (r : Reg) (t : ℕ) (ht : 1 ≤ t) :
    (logicalCPHistogram (leadingPlan r t)).toFinset = ctAngleSupport (regSize r) t := by
  rw [leadingPlan]
  split
  · rename_i h
    simp [logicalCPHistogram, ctAngleSupport, h]
  · split
    · rename_i h
      simp [logicalCPHistogram, ctAngleSupport, h]
    · have hn : 2 ≤ regSize r := by omega
      have hs := child_widths_lt r hn
      have hl := support_mono hs.2.le t
      have hr := support_mono hs.1.le t
      have hm : ((leadingPairs r t).map CrossPair.angle).toFinset = ctAngleSupport (regSize r) t := by
        have orders := leadingPairs_orders r t ht hn
        have eqMap : (leadingPairs r t).map CrossPair.angle =
            ((leadingPairs r t).map CrossPair.order).map (fun k => (2:ℚ)/2^k) := by
          rw [List.map_map]
          exact List.map_congr_left fun p _ => p.angle_order
        have mapped (l : List ℕ) : (l.map (fun k => (2:ℚ)/2^k)).toFinset =
            l.toFinset.image (fun k => (2:ℚ)/2^k) := by ext q; simp
        rw [eqMap, mapped, orders]
        unfold ctAngleSupport
        rw [show (leftReg r).width = regSize r/2 from regSize_leftReg r,
          show (rightReg r).width = regSize r-regSize r/2 from regSize_rightReg r]
      rw [logicalCPHistogram, Multiset.toFinset_add, Multiset.toFinset_add,
        ct_angleSupport (rightReg r) t ht, ct_angleSupport (leftReg r) t ht, List.toFinset_coe, hm]
      rw [Finset.union_eq_right.mpr hr, Finset.union_eq_left.mpr hl]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem ct_phaseHistogram (r : Reg) (t : ℕ) :
    phaseHistogram (lowerPlan (leadingPlan r t)) = (logicalCPHistogram (leadingPlan r t)).bind cpPhaseAngles :=
  plan_phaseHistogram _

theorem ct_phaseOccurrences (r : Reg) (t : ℕ) :
    phaseOccurrences (lowerPlan (leadingPlan r t)) = 3 * ctCPCount (regSize r) t := by
  have card (s : Multiset Angle) : (s.bind cpPhaseAngles).card = 3 * s.card := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons θ s ih =>
      rw [Multiset.cons_bind, Multiset.card_add, ih, Multiset.card_cons]
      change 3 + 3*s.card = 3*(s.card + 1)
      omega
  rw [phaseOccurrences, ct_phaseHistogram, card, ct_logicalCPCount]

def ctSignedSupport (n t : ℕ) : Finset Angle :=
  (ctAngleSupport n t).image (fun θ => θ/2) ∪ (ctAngleSupport n t).image (fun θ => -(θ/2))

theorem ct_signedSupport (r : Reg) (t : ℕ) (ht : 1 ≤ t) :
    (phaseHistogram (lowerPlan (leadingPlan r t))).toFinset = ctSignedSupport (regSize r) t := by
  rw [ct_phaseHistogram, ctSignedSupport, ← ct_angleSupport r t ht]
  ext θ
  simp only [Multiset.mem_toFinset, Multiset.mem_bind, cpPhaseAngles, Finset.mem_union, Finset.mem_image]
  aesop

theorem ct_gateCount (M : LowGateResourceModel) (r : Reg) (t : ℕ) :
    LowGate.gateCount M.toCostModel (lowerPlan (leadingPlan r t)) =
      regSize r + 5 * ctCPCount (regSize r) t + radixCharge M r := by
  rw [plan_gateCount, ct_logicalCPCount]

end ArithmeticAQFT
