import ForShor.ShorVerification.Submission.ShaveQuotientKickCert
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Hand
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMul
import ForShor.ShorVerification.Implementation.AF.Proofs.KickPeakParts
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Arith
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusSupport

/-!
# P-Q5, claim C2: the kick-form quotient board's 2048 peak, `kickQ2048 W` (lane Q)

`sf_runs/P-Q5/run1` left claim C2 as a skeleton of 23 nodes with 19 proved in separate files (`lean/nodes/`). They are
merged here, and the open ones are proved by hand:

* **N5** (the kick-form product through the gadgets walks `W - 2` above its live set): the run's proof, with the
  site-kick case's implicit arguments supplied.
* **`sf_kickExists`** (N6b's core, the lower bound): such a product contains a kick, by lane K's `SF17.sf_N9_prodOps`
  (`KickPeakParts`), so its peak reaches `|L| + (W - 2)`. Lane K's lemma needs a nonzero angle, operands of width at
  least 2 and a transient outside the operands. The QFT's twiddle products meet the first two (angle `qftPhi n`,
  operands `half + 1` wide, so `MidWalkK` now states them), and the transient is free: an uncontrolled stream never
  names it (`sf5_lowKOps_t`).
* **N8 / N8lb** (Steps 1, 2 and 5 walk at most `W` above the live set; Step 1 reaches it): each step is its Hadamard
  layer, its strip site (unkicked: the AF strip, primitive gates on live qubits) and its QFTs, kicked (N6) or plain
  (`qftPeak_claimL`, `+2`). N8 now assumes every scope other than the two QFTs unkicked, as N1 gives.

Declarations are in `Shor.AF.Quotient.PQ5` (the QFT walk in `Shor.QubitCount.PQ5`); the reference names are at the end.
-/

namespace Shor.QubitCount.PQ5
open Shor.AF.KickLower

/-- middle block (the product through the gadgets) for the QFT walk. -/
def MidWalkK (Lw : PhaseProductLowerer)
    (hS : Angle → ExtReg → ExtReg → LowGate) (c : ℕ) (Cs Ks : Finset ℕ) : Prop :=
  Lw.policy.Admissible → ∀ (phi : Angle) (x z : ExtReg), Lw.WorkspaceOK x z → phi ≠ 0 → 2 ≤ x.width → 2 ≤ z.width →
    ∀ Ls : Finset ℕ, regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
      _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) → Cs ⊆ Ls → _root_.Disjoint Ks Ls →
      after (hS phi x z) true Ls = Ls ∧
      peak (scratchFor Lw.policy.negation) (hS phi x z) true Ls = Ls.card + c ∧
      WellFormed (hS phi x z) true Ls

lemma qftPeakOf_const (c n : ℕ) : Rec.qftPeakOf (fun _ _ => c) n = if 2 ≤ n then 2 + c else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : 2 ≤ n
    · rw [ite_eq_left h2, qftPeakOf_split (fun _ _ => c) h2]
      have h1 : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have h3 : n - n / 2 < n := by omega
      rw [ih _ h1, ih _ h3]
      split <;> split <;> omega
    · rw [ite_eq_right h2, qftPeakOf_lt_two (fun _ _ => c) (by omega)]

theorem lowerGateRecK_signedPlanOf (P : ShorLoweringPolicy)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable) (hch : P.choose (phaseInputSize x z) = o) :
    lowerGateRecK (P := P) hS hC (AF.signedPlanOf P phi x z n o hch) = hS phi x z := by
  cases o with
  | none => rw [AF.signedPlanOf]; rfl
  | some T =>
    rw [AF.signedPlanOf]
    split <;> rfl

theorem hmidP (P : ShorLoweringPolicy)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) :
    ∀ phi x z, lowerGateRecK (P := P) hS hC ((PhaseProductLowerer.ofPolicyShaved P).plan phi x z) = hS phi x z := by
  intro phi x z
  exact lowerGateRecK_signedPlanOf P hS hC phi x z _ _ _

theorem qftPlan_walkK (Lw : PhaseProductLowerer)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate)
    (c : ℕ) (Cs Ks : Finset ℕ)
    (hmid : ∀ phi x z, lowerGateRecK (P := Lw.policy) hS hC (Lw.plan phi x z) = hS phi x z)
    (hW : MidWalkK Lw hS c Cs Ks) (hP : Lw.policy.Admissible) (xW zW : Reg) (r : Reg)
    (h : Lw.QFTWorkspaceOK r xW zW) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (hz : _root_.Disjoint L (regQubitSet zW))
    (hx : L ∩ regQubitSet xW ⊆ firstOf xW)
    (hCs : Cs ⊆ L) (hCx : _root_.Disjoint Cs (regQubitSet xW))
    (hKs : _root_.Disjoint Ks (L ∪ regQubitSet xW ∪ regQubitSet zW)) :
    after (lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h)) true L
        = (if 2 ≤ regSize r then L \ firstOf xW else L) ∧
    peak (scratchFor Lw.policy.negation) (lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h)) true L
        = (if 2 ≤ regSize r then (L \ firstOf xW).card + Rec.qftPeakOf (fun _ _ => c) (regSize r)
            else L.card) ∧
    (_root_.Disjoint L (regQubitSet xW) →
      WellFormed (lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h)) true L) := by
  by_cases hzero : regSize r = 0
  · have hp : lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h) = LowGate.id := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, ↓reduceDIte]; rfl
    rw [hp]
    simp [after, peak, WellFormed, hzero]
  by_cases hone : regSize r = 1
  · have hp : lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h)
        = LowGate.H (r.lowQubit (by omega)) := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hone, ↓reduceDIte]; rfl
    have hq : r.lowQubit (by omega) ∈ L := by
      apply hr
      rw [mem_regQubitSet]
      exact List.get_mem _ _
    rw [hp]
    simp [after, peak, WellFormed, hone, LowGate.usedQubits, hq]
  have hlarge : 2 ≤ regSize r := by omega
  set ws : Gate.PhaseProdWorkspace (leftReg r) (rightReg r) := h.phaseWorkspace hlarge with hws
  have hphase : Lw.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := by
    simpa [ws] using QFTWorkspaceOKOf.signedWorkspaceOKOf h hlarge
  have hp : lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h)
      = (lowerQFTPlanK hS hC (Lw.qftPlan (rightReg r) xW zW (h.right hlarge)) ;;
          lowerGateRecK hS hC (Lw.phaseProdUsingPlan (qftPhi (regSize r)) ws) ;;
          lowerQFTPlanK hS hC (Lw.qftPlan (leftReg r) xW zW (h.left hlarge)) ;;
          LowGate.RadixReverse r (regSize r / 2)) := by
    rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
  -- The plan is `zeroExtend ; zeroExtend ; Lw.plan ; zeroDealloc ; zeroDealloc`.
  have hc : lowerGateRecK hS hC (Lw.phaseProdUsingPlan (qftPhi (regSize r)) ws)
      = wrap ws.xExt ws.zExt
          (hS (qftPhi (regSize r)) (ws.xExt.grow 1) (ws.zExt.grow 1)) := by
    rw [← hmid]; rfl
  -- register facts
  have hrx : _root_.Disjoint (regQubitSet r) (regQubitSet xW) := regQubitSet_disjoint h.data_x_disjoint
  have hrz : _root_.Disjoint (regQubitSet r) (regQubitSet zW) := regQubitSet_disjoint h.data_z_disjoint
  have hxzW : _root_.Disjoint (regQubitSet xW) (regQubitSet zW) := regQubitSet_disjoint h.work_disjoint
  have hleft : regQubitSet (leftReg r) ⊆ regQubitSet r :=
    regQubitSet_subset_of_sublist (List.take_sublist _ _)
  have hright : regQubitSet (rightReg r) ⊆ regQubitSet r :=
    regQubitSet_subset_of_sublist (List.drop_sublist _ _)
  set L₀ := L \ firstOf xW with hL₀
  have hL₀x : _root_.Disjoint L₀ (regQubitSet xW) := by
    rw [Finset.disjoint_left]
    intro q hq hqx
    rw [hL₀, Finset.mem_sdiff] at hq
    exact hq.2 (hx (Finset.mem_inter.mpr ⟨hq.1, hqx⟩))
  have hrL₀ : regQubitSet r ⊆ L₀ := by
    intro q hq
    rw [hL₀, Finset.mem_sdiff]
    exact ⟨hr hq, fun h' => Finset.disjoint_left.mp hrx hq (firstOf_subset xW h')⟩
  have hL₀z : _root_.Disjoint L₀ (regQubitSet zW) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset hz
  have hL₀card : L.card ≤ L₀.card + 1 := by
    have := Finset.card_le_card (show L ⊆ L₀ ∪ firstOf xW from by
      intro q hq; by_cases h' : q ∈ firstOf xW
      · exact Finset.mem_union_right _ h'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, h'⟩))
    have := Finset.card_union_le L₀ (firstOf xW)
    have := firstOf_card_le xW
    omega
  -- the two qubits the phase product activates
  have hbx : allocBits ws.xExt 1 = firstOf xW := rfl
  have hbz : allocBits ws.zExt 1 = firstOf zW := rfl
  -- the right half
  obtain ⟨aR, pR, wR⟩ := qftPlan_walkK Lw hS hC c Cs Ks hmid hW hP xW zW (rightReg r) (h.right hlarge) L
    (hright.trans hr) hz hx hCs hCx hKs
  set M := after (lowerQFTPlanK hS hC (Lw.qftPlan (rightReg r) xW zW (h.right hlarge))) true L
    with hM
  have hMsub : M ⊆ L := by rw [aR]; split <;> simp [Finset.sdiff_subset]
  have hMx : M ∪ firstOf xW = L ∪ firstOf xW := by
    rw [aR]; split
    · exact Finset.sdiff_union_self_eq_union
    · rfl
  have hMd : M \ firstOf xW = L₀ := by
    rw [aR]; split
    · exact Finset.sdiff_idem _ _
    · rfl
  -- the middle phase product
  have hxa : regQubitSet (ws.xExt.grow 1).active ⊆ L ∪ firstOf xW ∪ firstOf zW := by
    rw [grow_active, hbx]
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hr (hleft hq)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hza : regQubitSet (ws.zExt.grow 1).active ⊆ L ∪ firstOf xW ∪ firstOf zW := by
    rw [grow_active, hbz]
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hr (hright hq)))
    · exact Finset.mem_union_right _ hq
  have hres2 : _root_.Disjoint (L ∪ firstOf xW ∪ firstOf zW)
      (regQubitSet (ws.xExt.grow 1).reserve ∪ regQubitSet (ws.zExt.grow 1).reserve) := by
    have hxr : regQubitSet (ws.xExt.grow 1).reserve ⊆ regQubitSet xW := grow_reserve_subset _ _
    have hzr : regQubitSet (ws.zExt.grow 1).reserve ⊆ regQubitSet zW := grow_reserve_subset _ _
    have hxb := allocBits_disjoint_grow_reserve ws.xExt 1
    have hzb := allocBits_disjoint_grow_reserve ws.zExt 1
    rw [hbx] at hxb
    rw [hbz] at hzb
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, hxb⟩, ?_⟩
      · rw [Finset.disjoint_right]
        intro q hq hqL
        have hqx : q ∈ regQubitSet xW := hxr hq
        have : q ∈ firstOf xW := hx (Finset.mem_inter.mpr ⟨hqL, hqx⟩)
        exact Finset.disjoint_left.mp hxb this hq
      · exact Finset.disjoint_of_subset_left (firstOf_subset zW)
          (Finset.disjoint_of_subset_right hxr hxzW.symm)
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_of_subset_right hzr hz,
        Finset.disjoint_of_subset_left (firstOf_subset xW)
          (Finset.disjoint_of_subset_right hzr hxzW)⟩, hzb⟩
  have hwxx : (ws.xExt.grow 1).width = regSize (leftReg r) + 1 :=
    ExtReg.width_grow ws.xExt 1 ws.xExt_canGrow
  have hwzz : (ws.zExt.grow 1).width = regSize (rightReg r) + 1 :=
    ExtReg.width_grow ws.zExt 1 ws.zExt_canGrow
  have hCsLs : Cs ⊆ L ∪ firstOf xW ∪ firstOf zW :=
    hCs.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hKsLs : _root_.Disjoint Ks (L ∪ firstOf xW ∪ firstOf zW) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hKs
    exact ⟨⟨hKs.1.1, Finset.disjoint_of_subset_right (firstOf_subset xW) hKs.1.2⟩,
      Finset.disjoint_of_subset_right (firstOf_subset zW) hKs.2⟩
  obtain ⟨aS, pS, wS⟩ := hW hP (qftPhi (regSize r)) (ws.xExt.grow 1) (ws.zExt.grow 1) hphase
    (by unfold qftPhi; positivity) (by rw [hwxx, regSize_leftReg]; omega) (by rw [hwzz, regSize_rightReg]; omega)
    (L ∪ firstOf xW ∪ firstOf zW) hxa hza hres2 hCsLs hKsLs
  have hxz' : _root_.Disjoint (allocBits ws.xExt 1) (allocBits ws.zExt 1) := by
    rw [hbx, hbz]
    exact Finset.disjoint_of_subset_left (firstOf_subset xW)
      (Finset.disjoint_of_subset_right (firstOf_subset zW) hxzW)
  have hzM : _root_.Disjoint (allocBits ws.zExt 1) M := by
    rw [hbz]
    exact Finset.disjoint_of_subset_right hMsub
      (Finset.disjoint_of_subset_left (firstOf_subset zW) hz.symm)
  set cc := hS (qftPhi (regSize r)) (ws.xExt.grow 1) (ws.zExt.grow 1) with hcdef
  have hSa : after cc true (M ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1)
      = M ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1 := by
    rw [hbx, hbz, hMx]; exact aS
  have hSp : peak (scratchFor Lw.policy.negation) cc true (M ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1)
      = (M ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1).card
        + c := by
    rw [hbx, hbz, hMx]; exact pS
  have hW' := wrap_walk ws.xExt_canGrow ws.zExt_canGrow hxz' hzM hSa hSp
  rw [hbx, hMd] at hW'
  obtain ⟨aP, pP, wP⟩ := hW'
  -- the left half
  have hCs₀ : Cs ⊆ L₀ := Finset.subset_sdiff.mpr ⟨hCs, Finset.disjoint_of_subset_right (firstOf_subset xW) hCx⟩
  obtain ⟨aL, pL, wL⟩ := qftPlan_walkK Lw hS hC c Cs Ks hmid hW hP xW zW (leftReg r) (h.left hlarge) L₀
    (hleft.trans hrL₀) hL₀z (by rw [Finset.disjoint_iff_inter_eq_empty.mp hL₀x]; simp)
    hCs₀ hCx (Finset.disjoint_of_subset_right (by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.sdiff_subset hq))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
      · exact Finset.mem_union_right _ hq) hKs)
  have hL₀d : L₀ \ firstOf xW = L₀ :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_right (firstOf_subset xW) hL₀x)
  rw [hL₀d] at aL pL
  have aL' : after (lowerQFTPlanK hS hC (Lw.qftPlan (leftReg r) xW zW (h.left hlarge))) true L₀ = L₀ := by
    rw [aL]; split <;> rfl
  have pL' : peak (scratchFor Lw.policy.negation)
      (lowerQFTPlanK hS hC (Lw.qftPlan (leftReg r) xW zW (h.left hlarge))) true L₀
        = L₀.card + Rec.qftPeakOf (fun _ _ => c) (regSize (leftReg r)) := by
    rw [pL]; split
    · rfl
    · rw [qftPeakOf_lt_two (fun _ _ => c) (by omega)]; rfl
  have hrad : L₀ ∪ LowGate.usedQubits (LowGate.RadixReverse r (regSize r / 2)) = L₀ :=
    Finset.union_eq_left.mpr hrL₀
  -- assemble
  rw [hp, hc]
  simp only [after, peak, WellFormed, scratchFor_RadixReverse]
  rw [← hM, aP, aL', hrad, ite_eq_left hlarge, ite_eq_left hlarge]
  rw [pP, pL', qftPeakOf_split (fun _ _ => c) hlarge, regSize_leftReg]
  rw [regSize_leftReg] at pL'
  refine ⟨rfl, ?_, ?_⟩
  · rw [pR, ← hL₀]
    split
    · next hR =>
        rw [regSize_rightReg] at hR ⊢
        simp only [← max_add_add_left]
        apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
    · next hR =>
        rw [regSize_rightReg] at hR
        rw [qftPeakOf_lt_two (fun _ _ => c) (n := regSize r - regSize r / 2) (by omega)]
        simp only [← max_add_add_left]
        apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  · intro hLx
    have hL₀L : L₀ = L := Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_right (firstOf_subset xW) hLx)
    refine ⟨wR hLx, ?_, ?_, ?_⟩
    · have hMeq : M = L := by
        rw [aR]; split
        · rw [← hL₀, hL₀L]
        · rfl
      have hw1 : _root_.Disjoint (firstOf xW) M := by
        rw [hMeq]; exact Finset.disjoint_of_subset_left (firstOf_subset xW) hLx.symm
      have hw2 : WellFormed cc true (M ∪ firstOf xW ∪ allocBits ws.zExt 1) := by
        rw [hbz, hMx]; exact wS
      exact wP hw1 hw2
    · exact wL hL₀x
    · exact hrL₀
termination_by regSize r
decreasing_by
  · have hhalfPos : 0 < regSize r / 2 := Nat.div_pos (by omega) (by decide)
    have hright : regSize r - regSize r / 2 < regSize r := Nat.sub_lt (by omega) hhalfPos
    simpa [rightReg, halfSplitPoint] using hright
  · have hleft : regSize r / 2 < regSize r := Nat.div_lt_self (by omega) (by decide)
    simpa [leftReg, halfSplitPoint] using hleft

theorem qftPeak_claimK (Lw : PhaseProductLowerer)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate)
    (c : ℕ) (Cs Ks : Finset ℕ)
    (hmid : ∀ phi x z, lowerGateRecK (P := Lw.policy) hS hC (Lw.plan phi x z) = hS phi x z)
    (hW : MidWalkK Lw hS c Cs Ks) (hP : Lw.policy.Admissible) :
    ∀ (r : ExtReg) (hws : Lw.QFTReserveOK r) (L : Finset ℕ),
      regQubitSet r.active ⊆ L → _root_.Disjoint L (regQubitSet r.reserve) → Cs ⊆ L →
      _root_.Disjoint Ks (L ∪ regQubitSet r.reserve) →
      after (lowerQFTPlanK hS hC (Lw.reserveQftPlan r hws)) true L = L ∧
      peak (scratchFor Lw.policy.negation) (lowerQFTPlanK hS hC (Lw.reserveQftPlan r hws)) true L
          = L.card + (if 2 ≤ r.width then 2 + c else 0) ∧
      WellFormed (lowerQFTPlanK hS hC (Lw.reserveQftPlan r hws)) true L := by
  intro r hws L hr hres hCs hKs
  have hpools := qftPools_subsetL Lw r
  have hLx : _root_.Disjoint L (regQubitSet (Lw.qftXWork r)) :=
    Finset.disjoint_of_subset_right hpools.1 hres
  have hLz : _root_.Disjoint L (regQubitSet (Lw.qftZWork r)) :=
    Finset.disjoint_of_subset_right hpools.2 hres
  have hfirst : L \ firstOf (Lw.qftXWork r) = L := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_of_subset_right (firstOf_subset _) hLx)
  have hCx : _root_.Disjoint Cs (regQubitSet (Lw.qftXWork r)) :=
    Finset.disjoint_of_subset_left hCs hLx
  have hKs' : _root_.Disjoint Ks (L ∪ regQubitSet (Lw.qftXWork r) ∪ regQubitSet (Lw.qftZWork r)) := by
    rw [Finset.disjoint_union_right] at hKs
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hKs.1, Finset.disjoint_of_subset_right hpools.1 hKs.2⟩,
      Finset.disjoint_of_subset_right hpools.2 hKs.2⟩
  obtain ⟨a, p, w⟩ := qftPlan_walkK Lw hS hC c Cs Ks hmid hW hP _ _ r.active hws.explicitWorkspace L hr hLz
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hLx]; simp) hCs hCx hKs'
  rw [hfirst] at a p
  refine ⟨?_, ?_, w hLx⟩
  · rw [PhaseProductLowerer.reserveQftPlan, a]; split <;> rfl
  · rw [PhaseProductLowerer.reserveQftPlan, p, qftPeakOf_const]
    have hw : r.width = regSize r.active := rfl
    rw [hw]
    split <;> simp_all

end Shor.QubitCount.PQ5

namespace Shor.AF.Quotient.PQ5

open PhaseProductLowerer

/-! ## Walk-fact predicates and the shape of a lowered readout -/

/-- `g` walked forwards from `L`: well formed, returns `L`, peaks at most `|L| + e`. -/
def sf_LW (m : NegationMethod) (g : LowGate) (L : Finset ℕ) (e : ℕ) : Prop :=
  QubitCount.WellFormed g true L ∧ QubitCount.after g true L = L ∧
    QubitCount.peak (QubitCount.scratchFor m) g true L ≤ L.card + e

/-- The equality form of `sf_LW`. -/
def sf_LWEq (m : NegationMethod) (g : LowGate) (L : Finset ℕ) (e : ℕ) : Prop :=
  QubitCount.WellFormed g true L ∧ QubitCount.after g true L = L ∧
    QubitCount.peak (QubitCount.scratchFor m) g true L = L.card + e

/-- `MLowGate` walked from `L`: returns `L`, peaks at most `|L| + e`. -/
def sf_MW (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) (e : ℕ) : Prop :=
  MLowGate.after g L = L ∧ MLowGate.peak (QubitCount.scratchFor m) g L ≤ L.card + e

/-- `r` lowered readout rounds on the control `c`, with round gate `U j`, Hadamard `H`, empty round `Z`
(the shape of `Readout.readoutRounds` after lowering). -/
def sf_roundsAux (H : LowGate) (U : ℕ → LowGate) (c : ℕ) (Z : LowGate) : ℕ → MLowGate
  | 0 => .unitary Z
  | j + 1 => .seq (sf_roundsAux H U c Z j)
      (.seq (.unitary H) (.seq (.unitary (U j)) (.seq (.ffPhase c j) (.seq (.unitary H) (.measureReset c)))))

/-- The lowered semiclassical circuit's shape: the preparation `I`, then `r` rounds. -/
def sf_rounds (I Z H : LowGate) (U : ℕ → LowGate) (c r : ℕ) : MLowGate :=
  .seq (.unitary I) (sf_roundsAux H U c Z r)

/-- The catalyst/carry layout of a kick run fits the live set `L`: `W ≥ 4`, catalyst width `W` inside `L`, carries
width `W - 2` disjoint from `L` and from `res` (the reserves the kick may extend into). -/
def sf_KFits (p : KickLower.KParams) (lay : KickLower.KLayout) (L res : Finset ℕ) : Prop :=
  4 ≤ p.W ∧ regSize lay.cat = p.W ∧ regSize lay.car = p.W - 2 ∧ regQubitSet lay.cat ⊆ L ∧
    _root_.Disjoint (L ∪ res) (regQubitSet lay.car)

theorem sf_LW_mono {m : NegationMethod} {g : LowGate} {L : Finset ℕ} {e e' : ℕ} (h : sf_LW m g L e)
    (he : e ≤ e') : sf_LW m g L e' :=
  ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩

theorem sf_LWEq.toLW {m : NegationMethod} {g : LowGate} {L : Finset ℕ} {e : ℕ} (h : sf_LWEq m g L e) :
    sf_LW m g L e :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-! ## N1 - N3: scopes, catalyst layout, the 2048-bit setup -/

/-- **C2-N1.** The four kick profiles kick only the work QFT (and possibly the data QFT) in AF-B2r form; no step,
no product and no other QFT is kicked; hence `anyB2r`. -/
theorem sf_C2_N1 (d : _root_.Shor.FullRunDesign) (hd : d ∈ kickProfiles) :
    profileScopes d .qftWork = some (.b2r 0) ∧
    (profileScopes d .qftData = some (.b2r 0) ∨ profileScopes d .qftData = none) ∧
    (∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → profileScopes d s = none) ∧
    (profileScopes d).anyB2r = true := by
  simp only [kickProfiles, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · refine ⟨rfl, Or.inl rfl, ?_, by decide⟩
    intro s h1 h2; cases s <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · refine ⟨rfl, Or.inr rfl, ?_, by decide⟩
    intro s h1 h2; cases s <;> first | rfl | exact absurd rfl h1
  · refine ⟨rfl, Or.inr rfl, ?_, by decide⟩
    intro s h1 h2; cases s <;> first | rfl | exact absurd rfl h1
  · refine ⟨rfl, Or.inl rfl, ?_, by decide⟩
    intro s h1 h2; cases s <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- **C2-N2.** With some AF-B2r scope the run's catalyst is `interval (layoutTop RL) W`, the carries
`interval (layoutTop RL + W) (W-2)`, the transient is hosted on the scratch's first qubit. -/
theorem sf_C2_N2 (σ : KickLower.KScopes) (hσ : σ.anyB2r = true) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (mode : KickLower.KMode) :
    (KickBoards.j5Run σ p RL mode).lay.cat = Reg.interval (KickBoards.layoutTop RL) p.W ∧
    (KickBoards.j5Run σ p RL mode).lay.car = Reg.interval (KickBoards.layoutTop RL + p.W) (p.W - 2) ∧
    (KickBoards.j5Run σ p RL mode).lay.t = KickBoards.scratchHost RL ∧
    (KickBoards.j5Run σ p RL mode).lay.tFresh = false ∧
    regSize (KickBoards.j5Run σ p RL mode).lay.cat = p.W ∧
    regSize (KickBoards.j5Run σ p RL mode).lay.car = p.W - 2 ∧
    (KickBoards.j5Run σ p RL mode).σ = σ ∧ (KickBoards.j5Run σ p RL mode).p = p ∧
    (KickBoards.j5Run σ p RL mode).mode = mode := by
  have hl : KickBoards.runLayout σ p (KickBoards.layoutTop RL) (some (KickBoards.scratchHost RL)) =
      KickLower.KLayout.above (KickBoards.layoutTop RL) p.W (p.W - 2) (some (KickBoards.scratchHost RL)) := by
    unfold KickBoards.runLayout
    dsimp only
    rw [ite_eq_left hσ, ite_eq_left hσ]
    have hb : ¬ ((!KickLower.KScope.all.any fun s =>
          match σ s with
          | some KickForm.Form.b2u => true
          | some (KickForm.Form.b2r mstar) => true
          | x => false) = true) := by
      intro h
      unfold KickLower.KScopes.anyB2r at hσ
      rw [List.any_eq_true] at hσ
      obtain ⟨s, hs, h2⟩ := hσ
      simp only [Bool.not_eq_true', List.any_eq_false] at h
      have := h s hs
      rcases hσs : σ s with _ | f
      · rw [hσs] at h2; simp at h2
      · rw [hσs] at h2 this
        cases f <;> revert this h2 <;> simp
    split_ifs with h1
    · exact absurd h1 hb
    · rfl
  have e : (KickBoards.j5Run σ p RL mode).lay =
      KickLower.KLayout.above (KickBoards.layoutTop RL) p.W (p.W - 2) (some (KickBoards.scratchHost RL)) := hl
  rw [e]
  refine ⟨rfl, rfl, rfl, rfl, regSize_interval _ _, regSize_interval _ _, rfl, rfl, rfl⟩

/-- Every qubit owned by the exponent, data, work register or equal to the flag lies below `layoutTop`. -/
theorem sf_N3_top (RL : _root_.Shor.Reference.ReferenceShorLayout) (q : ℕ)
    (h : q ∈ QubitCount.ownSet RL.x ∨ q ∈ QubitCount.ownSet RL.data ∨
      q ∈ QubitCount.ownSet RL.work ∨ q = RL.flag) : q < KickBoards.layoutTop RL := by
  apply SF16.sf_layoutTop_gt
  simp only [QubitCount.ownSet, Finset.mem_union, QubitCount.mem_regQubitSet, ExtReg.ownedQubits,
    List.mem_append] at h ⊢
  tauto

theorem sf_N3_gen (x y w : ExtReg) (flag c top : ℕ) (cat : Reg)
    (hc : c ∈ regQubitSet x.active) (_hcap : y.CanGrow 1)
    (hxy : _root_.Disjoint (QubitCount.ownSet x) (QubitCount.ownSet y))
    (hxw : _root_.Disjoint (QubitCount.ownSet x) (QubitCount.ownSet w))
    (hyw : _root_.Disjoint (QubitCount.ownSet y) (QubitCount.ownSet w))
    (hfx : flag ∉ QubitCount.ownSet x) (hfy : flag ∉ QubitCount.ownSet y) (hfw : flag ∉ QubitCount.ownSet w)
    (hcat : ∀ q ∈ regQubitSet cat, top ≤ q)
    (htop : ∀ q, (q ∈ QubitCount.ownSet x ∨ q ∈ QubitCount.ownSet y ∨ q ∈ QubitCount.ownSet w ∨ q = flag) →
      q < top) :
    (quotientBaseSet c y w flag ∪ regQubitSet cat).card =
        regSize (y.grow 1).active + regSize w.active + 2 + regSize cat ∧
      QubitCount.MulSpace y w (ExtReg.ofReg Reg.empty) flag c (quotientBaseSet c y w flag ∪ regQubitSet cat) := by
  have hyA := QubitCount.yGrow_active_sub y
  have hyR := QubitCount.yGrow_reserve_sub y
  have hcx : c ∈ QubitCount.ownSet x := QubitCount.active_sub_own x hc
  have hE : regQubitSet (ExtReg.ofReg Reg.empty).active = ∅ := by
    simp [ExtReg.ofReg, regQubitSet, Reg.empty]
  have hE' : regQubitSet (ExtReg.ofReg Reg.empty).reserve = ∅ := by
    simp [ExtReg.ofReg, regQubitSet, Reg.empty]
  -- the base set is disjoint from the catalyst
  have hbc : ∀ q ∈ quotientBaseSet c y w flag, q ∉ regQubitSet cat := by
    intro q hq hqc
    have h1 := hcat q hqc
    have h2 : q < top := by
      apply htop
      simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with ((hq | hq) | hq) | hq
      · exact Or.inl (hq ▸ hcx)
      · exact Or.inr (Or.inl (hyA hq))
      · exact Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own w hq)))
      · exact Or.inr (Or.inr (Or.inr hq))
    omega
  have hdbc : _root_.Disjoint (quotientBaseSet c y w flag) (regQubitSet cat) :=
    Finset.disjoint_left.mpr (fun q hq => hbc q hq)
  -- the five parts are pairwise disjoint
  have d1 : c ∉ regQubitSet (y.grow 1).active := fun h =>
    Finset.disjoint_left.mp hxy hcx (hyA h)
  have d2 : _root_.Disjoint ({c} ∪ regQubitSet (y.grow 1).active) (regQubitSet w.active) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp hxw hcx
        (QubitCount.active_sub_own w h)),
      Finset.disjoint_of_subset_left hyA (Finset.disjoint_of_subset_right (QubitCount.active_sub_own w) hyw)⟩
  have d3 : flag ∉ {c} ∪ regQubitSet (y.grow 1).active ∪ regQubitSet w.active := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨⟨?_, fun h => hfy (hyA h)⟩, fun h => hfw (QubitCount.active_sub_own w h)⟩
    rintro rfl; exact hfx hcx
  refine ⟨?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdbc]
    simp only [quotientBaseSet]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr d3),
      Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr d1),
      QubitCount.card_regQubitSet, QubitCount.card_regQubitSet, QubitCount.card_regQubitSet,
      Finset.card_singleton, Finset.card_singleton]
    omega
  · have hmem : ∀ q, q ∈ quotientBaseSet c y w flag → q ∈ quotientBaseSet c y w flag ∪ regQubitSet cat :=
      fun q h => Finset.mem_union_left _ h
    have hL : ∀ q, q ∈ quotientBaseSet c y w flag ∪ regQubitSet cat →
        q = c ∨ q ∈ regQubitSet (y.grow 1).active ∨ q ∈ regQubitSet w.active ∨ q = flag ∨ q ∈ regQubitSet cat := by
      intro q hq
      simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hq
      tauto
    have hdr : _root_.Disjoint (quotientBaseSet c y w flag ∪ regQubitSet cat) (regQubitSet (y.grow 1).reserve) := by
      rw [Finset.disjoint_left]
      intro q hq hqR
      have hqy : q ∈ QubitCount.ownSet y := hyR hqR
      rcases hL q hq with h | h | h | h | h
      · exact Finset.disjoint_left.mp hxy (h ▸ hcx) hqy
      · exact Finset.disjoint_left.mp (QubitCount.active_reserve_disjoint (y.grow 1)) h hqR
      · exact Finset.disjoint_left.mp hyw hqy (QubitCount.active_sub_own w h)
      · exact hfy (h ▸ hqy)
      · have := hcat q h; have := htop q (Or.inr (Or.inl hqy)); omega
    have hwr : _root_.Disjoint (quotientBaseSet c y w flag ∪ regQubitSet cat) (regQubitSet w.reserve) := by
      rw [Finset.disjoint_left]
      intro q hq hqR
      have hqw : q ∈ QubitCount.ownSet w := QubitCount.reserve_sub_own w hqR
      rcases hL q hq with h | h | h | h | h
      · exact Finset.disjoint_left.mp hxw (h ▸ hcx) hqw
      · exact Finset.disjoint_left.mp hyw (hyA h) hqw
      · exact Finset.disjoint_left.mp (QubitCount.active_reserve_disjoint w) h hqR
      · exact hfw (h ▸ hqw)
      · have := hcat q h; have := htop q (Or.inr (Or.inr (Or.inl hqw))); omega
    exact
      { ctrl_mem := hmem _ (by simp [quotientBaseSet])
        flag_mem := hmem _ (by simp [quotientBaseSet])
        data_live := fun q h => hmem _ (by simp [quotientBaseSet, h])
        work_live := fun q h => hmem _ (by simp [quotientBaseSet, h])
        scratch_live := by rw [hE]; exact Finset.empty_subset _
        data_res := hdr
        work_res := hwr
        scratch_res := by rw [hE']; exact Finset.disjoint_empty_right _
        data_work := Finset.disjoint_of_subset_left hyR
          (Finset.disjoint_of_subset_right (QubitCount.reserve_sub_own w) hyw)
        data_scratch := by rw [hE']; exact Finset.disjoint_empty_right _
        work_scratch := by rw [hE']; exact Finset.disjoint_empty_right _ }

theorem sf_N3_interval_mem {lo n q : ℕ} : q ∈ (Reg.interval lo n).qubits ↔ lo ≤ q ∧ q < lo + n := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - lo, by omega, by omega⟩

theorem sf_N3_own_mem (e : ExtReg) (q : ℕ) : q ∈ QubitCount.ownSet e ↔ q ∈ e.ownedQubits := by
  simp [QubitCount.ownSet, QubitCount.mem_regQubitSet, ExtReg.ownedQubits]

set_option hygiene false in
/-- The reference layout of the policy lowerer at precision level `m2048`. -/
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
/-- The reference layout of the policy lowerer at an arbitrary level `m`. -/
local notation "sfRLm" => PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m

set_option hygiene false in
/-- The control qubit of the 2048-bit layout. -/
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
/-- The kick run of profile `d` on the 2048-bit layout. -/
local notation "sfK" => KickBoards.j5Run (profileScopes d) p sfRL

set_option hygiene false in
/-- The start live set of the C2 statement: base set and catalyst. -/
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

/-- **C2-N3.** The 2048-bit numerals and the live-set facts every later node needs, from the `F` hypothesis:
`|L0| = 4398 + W`; the multiplier space of `L0` (the scratch is idle: an empty scratch register); `m >= 1` rounds;
`work` has 2347 qubits; the catalyst is inside `L0`, the carries are outside `L0` and the reserves; W1's layout
is a `Step4Layout` whose clean qubits `F..F+13` are outside `L0`. -/
theorem sf_C2_N3 (P : ShorLoweringPolicy) (_hAdm : P.Admissible) (d : _root_.Shor.FullRunDesign)
    (hd : d ∈ kickProfiles) (p : KickLower.KParams) (hW4 : 4 ≤ p.W) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    (sfL0).card = 4398 + p.W ∧
    QubitCount.MulSpace (sfRL).data (sfRL).work (ExtReg.ofReg Reg.empty) (sfRL).flag sfC (sfL0) ∧
    0 < regSize (sfRL).x.active ∧
    0 < regSize (sfRL).data.active ∧
    regSize (sfRL).work.active = 2347 ∧
    sf_KFits p (sfK).lay (sfL0)
      (regQubitSet ((sfRL).data.grow 1).reserve ∪ regQubitSet (sfRL).work.reserve) ∧
    Step4Layout inst.N ((sfRL).data.grow 1).active.qubits (sfRL).work.active.qubits (sfRL).flag F (F + 1)
      ((List.range (indexWidth (sfRL).work.active.qubits.length)).map (· + (F + 2))) ∧
    (∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q ∈ sfL0) ∧
    (∀ q, F ≤ q → q < F + 2 + indexWidth (sfRL).work.active.qubits.length → q ∉ sfL0) := by
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hmod := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  obtain ⟨hσw, hσd, hσo, hany⟩ := sf_C2_N1 d hd
  obtain ⟨hcat, hcar, -, -, hcw, hcarw, -, -, -⟩ := sf_C2_N2 (profileScopes d) hany p (sfRL) .gadget
  have hxpos := PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hcx : sfC ∈ regQubitSet (sfRL).x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    rw [this]; exact List.mem_cons_self
  have hdw : regSize (sfRL).data.active = 2048 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdW
  have hww : regSize (sfRL).work.active = 2347 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_work_width]
    have := hwW
    unfold _root_.Shor.Reference.referenceWorkWidth at this
    exact this
  have hcap1 : (sfRL).data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hdg : regSize ((sfRL).data.grow 1).active = 2049 := by
    have := ExtReg.width_grow (sfRL).data 1 hcap1
    show ((sfRL).data.grow 1).width = 2049
    rw [this]; show regSize (sfRL).data.active + 1 = 2049
    omega
  have htop := sf_N3_top (sfRL)
  have hcatq : ∀ q ∈ regQubitSet (sfK).lay.cat, KickBoards.layoutTop (sfRL) ≤ q ∧
      q < KickBoards.layoutTop (sfRL) + p.W := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf_N3_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet (sfK).lay.car, KickBoards.layoutTop (sfRL) + p.W ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, sf_N3_interval_mem] at hq
    exact hq.1
  obtain ⟨hcard, hMul⟩ := sf_N3_gen (sfRL).x (sfRL).data (sfRL).work (sfRL).flag sfC
    (KickBoards.layoutTop (sfRL)) (sfK).lay.cat hcx hcap1 hxy hxw hyw hfx hfy hfw
    (fun q hq => (hcatq q hq).1) htop
  have hLsub : ∀ q ∈ sfL0, q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ++
      (sfK).lay.cat.qubits ++ (sfK).lay.car.qubits := by
    intro q hq
    simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton, QubitCount.mem_regQubitSet] at hq
    have hyA := QubitCount.yGrow_active_sub (sfRL).data
    have hiff : ∀ e : ExtReg, ∀ q, q ∈ QubitCount.ownSet e → q ∈ e.ownedQubits := fun e q h =>
      (sf_N3_own_mem e q).1 h
    simp only [layoutQubits, List.mem_append, List.mem_singleton]
    have hdq : ∀ q, q ∈ regQubitSet ((sfRL).data.grow 1).active → q ∈ (sfRL).data.ownedQubits := fun q h =>
      hiff _ _ (hyA h)
    have hwq : ∀ q, q ∈ regQubitSet (sfRL).work.active → q ∈ (sfRL).work.ownedQubits := fun q h =>
      hiff _ _ (QubitCount.active_sub_own _ h)
    have hxq : ∀ q, q ∈ regQubitSet (sfRL).x.active → q ∈ (sfRL).x.ownedQubits := fun q h =>
      hiff _ _ (QubitCount.active_sub_own _ h)
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hxq q (hq ▸ hcx))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hdq q (QubitCount.mem_regQubitSet.2 hq)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hwq q (QubitCount.mem_regQubitSet.2 hq)))))))
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr hq)
  have hLtop : ∀ q ∈ sfL0, q < KickBoards.layoutTop (sfRL) + p.W := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · have hyA := QubitCount.yGrow_active_sub (sfRL).data
      have := htop q (by
        simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with ((hq | hq) | hq) | hq
        · exact Or.inl (hq ▸ QubitCount.active_sub_own _ hcx)
        · exact Or.inr (Or.inl (hyA hq))
        · exact Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ hq)))
        · exact Or.inr (Or.inr (Or.inr hq)))
      omega
    · exact (hcatq q hq).2
  have hlive : ∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q ∈ sfL0 := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    apply Finset.mem_union_left
    simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton, QubitCount.mem_regQubitSet]
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr hq)
    · exact Or.inr hq
  refine ⟨by have h1 := hcard; rw [hdg, hww, hcw] at h1; omega, hMul, hxpos, by have := hdw; omega, hww, ?_, ?_, ?_, ?_⟩
  · refine ⟨hW4, hcw, hcarw, Finset.subset_union_right, ?_⟩
    rw [Finset.disjoint_left]
    intro q hq hqc
    have h1 := hcarq q hqc
    rcases Finset.mem_union.1 hq with hq | hq
    · have := hLtop q hq; omega
    · have hyR := QubitCount.yGrow_reserve_sub (sfRL).data
      rcases Finset.mem_union.1 hq with hq | hq
      · have := htop q (Or.inr (Or.inl (hyR hq))); omega
      · have := htop q (Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ hq)))); omega
  · have hlt : ∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q < F :=
      fun q hq => hF q (hLsub q (hlive q hq))
    have hnd1 : (((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag]).Nodup := by
      have hyA := QubitCount.yGrow_active_sub (sfRL).data
      rw [List.nodup_append]
      refine ⟨List.nodup_append.2 ⟨((sfRL).data.grow 1).active.nodup, (sfRL).work.active.nodup, ?_⟩,
        List.nodup_singleton _, ?_⟩
      · intro a ha b hb hab
        subst hab
        exact Finset.disjoint_left.mp hyw (hyA (QubitCount.mem_regQubitSet.2 ha))
          (QubitCount.active_sub_own _ (QubitCount.mem_regQubitSet.2 hb))
      · intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        simp only [List.mem_append] at ha
        rcases ha with ha | ha
        · exact hfy (hyA (QubitCount.mem_regQubitSet.2 ha))
        · exact hfw (QubitCount.active_sub_own _ (QubitCount.mem_regQubitSet.2 ha))
    have hnd2 : ([F, F + 1] ++ (List.range (indexWidth (sfRL).work.active.qubits.length)).map (· + (F + 2))).Nodup := by
      rw [List.nodup_append]
      refine ⟨by simp, (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at ha hb
      obtain ⟨i, _, rfl⟩ := hb
      omega
    have hgt1 : 1 < inst.N := lt_of_lt_of_le (Nat.one_lt_two_pow (by norm_num)) hN.1
    have hdl : ((sfRL).data.grow 1).active.qubits.length = 2049 := hdg
    have hwl : (sfRL).work.active.qubits.length = 2347 := hww
    refine ⟨?_, by simp, by rw [hdl]; norm_num, by rw [hwl]; norm_num, by rw [hdl, hwl]; norm_num,
      hOdd, hgt1, by rw [hdl, show 2049 - 1 = 2048 from rfl]; exact hN.2⟩
    have heq : ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag, F, F + 1] ++
        (List.range (indexWidth (sfRL).work.active.qubits.length)).map (· + (F + 2)) =
        (((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag]) ++
        ([F, F + 1] ++ (List.range (indexWidth (sfRL).work.active.qubits.length)).map (· + (F + 2))) := by
      simp
    rw [heq, List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro a ha b hb hab
    have h1 := hlt a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hb
    rcases hb with (rfl | rfl) | ⟨i, _, rfl⟩ <;> omega
  · intro q hq
    exact hlive q hq
  · intro q h1 h2 hq
    have := hF q (hLsub q hq)
    omega

/-! ## N4: the peak calculus -/

theorem sf_wf_primOnly : ∀ (g : LowGate), g.primOnly = true → ∀ (d : Bool) (L : Finset ℕ),
    g.usedQubits ⊆ L → QubitCount.WellFormed g d L
  | .id, _, _, _, _ => by simp [QubitCount.WellFormed]
  | .seq U V, h, d, L, hL => by
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.usedQubits, Finset.union_subset_iff] at hL
      have hU := sf_wf_primOnly U h.1 d L hL.1
      have hV := sf_wf_primOnly V h.2 d L hL.2
      cases d
      · simp only [QubitCount.WellFormed]
        refine ⟨hV, ?_⟩
        rw [QubitCount.after_primOnly V h.2]
        exact sf_wf_primOnly U h.1 _ _ (hL.1.trans Finset.subset_union_left)
      · simp only [QubitCount.WellFormed]
        refine ⟨hU, ?_⟩
        rw [QubitCount.after_primOnly U h.1]
        exact sf_wf_primOnly V h.2 _ _ (hL.2.trans Finset.subset_union_left)
  | .adj U, h, d, L, hL => by
      simp only [LowGate.primOnly] at h
      simp only [LowGate.usedQubits] at hL
      simp only [QubitCount.WellFormed]
      exact sf_wf_primOnly U h _ _ hL
  | .H _, _, _, _, hL => hL
  | .X _, _, _, _, hL => hL
  | .Phase _ _, _, _, _, hL => hL
  | .CNOT _ _, _, _, _, hL => hL
  | .Toffoli _ _ _, _, _, _, hL => hL
  | .RadixReverse _ _, _, _, _, hL => hL
  | .ShiftL _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .Negate _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h

/-- **C2-N4a.** Sequencing: the walk facts combine by `max`. -/
theorem sf_C2_N4a {m : NegationMethod} {a b : LowGate} {L : Finset ℕ} {e₁ e₂ : ℕ}
    (ha : sf_LW m a L e₁) (hb : sf_LW m b L e₂) : sf_LW m (.seq a b) L (max e₁ e₂) := by
  obtain ⟨wa, aa, pa⟩ := ha
  obtain ⟨wb, ab, pb⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [QubitCount.WellFormed, aa]; exact ⟨wa, wb⟩
  · simp only [QubitCount.after, aa, ab]
  · simp only [QubitCount.peak, aa]
    exact max_le (pa.trans (by omega)) (pb.trans (by omega))

theorem sf_allocBits_window (r : Reg) : QubitCount.allocBits (KickLower.windowReg r) r.width = regQubitSet r := by
  have : (KickLower.windowReg r).newBits r.width = r := by
    simp only [KickLower.windowReg, ExtReg.newBits, ExtReg.withReserve, Reg.take, Reg.width]
    cases r with
    | mk qs nd => simp
  unfold QubitCount.allocBits
  rw [this]

theorem sf_inWindow_eval (m : NegationMethod) (r : Reg) (g : LowGate) (L : Finset ℕ)
    (hr : _root_.Disjoint L (regQubitSet r)) (hw : r.width ≠ 0)
    (hwf : QubitCount.WellFormed g true (L ∪ regQubitSet r))
    (ha : QubitCount.after g true (L ∪ regQubitSet r) = L ∪ regQubitSet r) :
    QubitCount.WellFormed (KickLower.inWindow r g) true L ∧
    QubitCount.after (KickLower.inWindow r g) true L = L ∧
    QubitCount.peak (QubitCount.scratchFor m) (KickLower.inWindow r g) true L =
      max (max L.card (L.card + regSize r))
        (max (QubitCount.peak (QubitCount.scratchFor m) g true (L ∪ regQubitSet r)) (max (L.card + regSize r) L.card)) := by
  have hcard : (L ∪ regQubitSet r).card = L.card + regSize r := by
    rw [Finset.card_union_of_disjoint hr, QubitCount.card_regQubitSet]
  have hdiff : (L ∪ regQubitSet r) \ regQubitSet r = L := by
    rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint hr
  simp only [KickLower.inWindow, hw, ite_false]
  simp only [QubitCount.WellFormed, QubitCount.after, QubitCount.peak, sf_allocBits_window, QubitCount.move,
    QubitCount.MoveOK, Bool.not_true]
  simp only [ite_true, ite_false, Bool.false_eq_true, ha, hdiff, hcard]
  refine ⟨⟨hr.symm, hwf, Finset.subset_union_right⟩, ⟨trivial, trivial⟩⟩

/-- **C2-N4b.** A window (`inWindow r g`) over fresh qubits `r` adds `r.width` to the peak of `g` and returns `L`. -/
theorem sf_C2_N4b {m : NegationMethod} (r : Reg) (g : LowGate) (L : Finset ℕ) (e : ℕ)
    (hr : _root_.Disjoint L (regQubitSet r)) (hg : sf_LW m g (L ∪ regQubitSet r) e) :
    sf_LW m (KickLower.inWindow r g) L (regSize r + e) := by
  by_cases hw : r.width = 0
  · have h0 : regQubitSet r = ∅ := by
      rw [← Finset.card_eq_zero, QubitCount.card_regQubitSet]; exact hw
    rw [h0, Finset.union_empty] at hg
    simp only [KickLower.inWindow, hw, ite_true]
    refine ⟨hg.1, hg.2.1, hg.2.2.trans ?_⟩
    have : regSize r = 0 := hw
    omega
  · obtain ⟨hwf, ha, hp⟩ := hg
    obtain ⟨w1, a1, p1⟩ := sf_inWindow_eval m r g L hr hw hwf ha
    refine ⟨w1, a1, ?_⟩
    rw [p1]
    have hcard : (L ∪ regQubitSet r).card = L.card + regSize r := by
      rw [Finset.card_union_of_disjoint hr, QubitCount.card_regQubitSet]
    rw [hcard] at hp
    refine max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_)) <;> omega

/-- **C2-N4b (equality).** -/
theorem sf_C2_N4b_eq {m : NegationMethod} (r : Reg) (g : LowGate) (L : Finset ℕ) (e : ℕ)
    (hr : _root_.Disjoint L (regQubitSet r)) (hg : sf_LWEq m g (L ∪ regQubitSet r) e) :
    sf_LWEq m (KickLower.inWindow r g) L (regSize r + e) := by
  by_cases hw : r.width = 0
  · have h0 : regQubitSet r = ∅ := by
      rw [← Finset.card_eq_zero, QubitCount.card_regQubitSet]; exact hw
    rw [h0, Finset.union_empty] at hg
    simp only [KickLower.inWindow, hw, ite_true]
    refine ⟨hg.1, hg.2.1, hg.2.2.trans ?_⟩
    have : regSize r = 0 := hw
    omega
  · obtain ⟨hwf, ha, hp⟩ := hg
    obtain ⟨w1, a1, p1⟩ := sf_inWindow_eval m r g L hr hw hwf ha
    refine ⟨w1, a1, ?_⟩
    rw [p1]
    have hcard : (L ∪ regQubitSet r).card = L.card + regSize r := by
      rw [Finset.card_union_of_disjoint hr, QubitCount.card_regQubitSet]
    rw [hcard] at hp
    rw [hp]
    omega

/-- **C2-N4c.** A primitive-only gate naming only qubits of `L` is a `+0` block. -/
theorem sf_C2_N4c (m : NegationMethod) (g : LowGate) (hg : g.primOnly = true) (L : Finset ℕ)
    (hL : g.usedQubits ⊆ L) : sf_LWEq m g L 0 := by
  refine ⟨sf_wf_primOnly g hg true L hL, ?_, ?_⟩
  · rw [QubitCount.after_primOnly g hg, Finset.union_eq_left.mpr hL]
  · have := LowGate.peakQubitsFor_primOnly m g hg L
    unfold LowGate.peakQubitsFor at this
    rw [this, Finset.union_eq_left.mpr hL]; rfl

/-- **C2-N4d.** The adjoint walks as the gate (`backward_of_forward`). -/
theorem sf_C2_N4d {m : NegationMethod} {g : LowGate} {L : Finset ℕ} {e : ℕ} (h : sf_LW m g L e) :
    sf_LW m (.adj g) L e := by
  obtain ⟨w, a, p⟩ := h
  obtain ⟨a', p'⟩ := QubitCount.backward_of_forward (anc := QubitCount.scratchFor m) w a
  refine ⟨?_, ?_, ?_⟩
  · have := QubitCount.reverse (QubitCount.scratchFor m) g true L w
    rw [a] at this
    simpa [QubitCount.WellFormed] using this.1
  · simpa [QubitCount.after] using a'
  · simpa [QubitCount.peak, p'] using p

/-- **C2-N4e.** Lower bounds through a `seq`: the peak of either part is below the peak of the sequence. -/
theorem sf_C2_N4e (m : NegationMethod) (a b : LowGate) (L : Finset ℕ) :
    QubitCount.peak (QubitCount.scratchFor m) a true L ≤ QubitCount.peak (QubitCount.scratchFor m) (.seq a b) true L ∧
    QubitCount.peak (QubitCount.scratchFor m) b true (QubitCount.after a true L) ≤
      QubitCount.peak (QubitCount.scratchFor m) (.seq a b) true L := by
  simp only [QubitCount.peak]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-! ## N5, N6: kicked products and kicked QFTs -/

section N5
open KickLower KickForm AF16ra Operations

theorem sf5_pick_sh (P : ShorLoweringPolicy) (t : ShorLoweringTree) (x z : ExtReg)
    (T : ToomCookTable) (ch : ℕ → ShorLoweringTree) (hpick : pick P t x z = some (T, ch)) :
    Shaveable T x.width z.width := by
  cases t with
  | leaf => simp [pick] at hpick
  | bands =>
    simp only [pick] at hpick
    rcases hc : P.choose (phaseInputSize x z) with _ | T'
    · rw [hc] at hpick; simp at hpick
    · rw [hc] at hpick
      simp only at hpick
      split_ifs at hpick with hsh
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpick)
        exact hsh
  | node band arity children =>
    simp only [pick] at hpick
    rcases hc : P.tableAt band with _ | T'
    · rw [hc] at hpick; simp at hpick
    · rw [hc] at hpick
      simp only at hpick
      split_ifs at hpick with hsh
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpick)
        exact hsh.2

theorem sf5_lowKOps_sup (P : ShorLoweringPolicy) (cfg : Cfg) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ lowKOps P cfg fuel t ctrl phi x z, KSup x.active.qubits z.active.qubits ctrl cfg o := by
  have leaf : ∀ (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ leafOps cfg ctrl phi x z, KSup x.active.qubits z.active.qubits ctrl cfg o := by
    intro ctrl phi x z o ho
    have hev := sf_evSup_leaf ctrl phi x.active z.active true true
    have hr := sf_realiseSup cfg ctrl _ _ _ hev o ho
    refine ⟨?_, hr.1, hr.2⟩
    by_contra hch
    have hch' : o.isChild = true := by simpa using hch
    have := AF15.sf_realise_child_src cfg ctrl _ o ho
    cases o <;> simp [KOp.isChild] at hch'
    · obtain ⟨l, hl⟩ := this.1 _ _ _ rfl
      simp [leafK] at hl
    · obtain ⟨l, hl⟩ := this.2 _ _ _ _ rfl
      simp [leafK] at hl
  induction fuel with
  | zero => intro t ctrl phi x z; exact leaf ctrl phi x z
  | succ fuel ih =>
    intro t ctrl phi x z
    rw [lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · exact leaf ctrl phi x z
    · dsimp only
      have hsh := sf5_pick_sh P t x z T ch hpk
      obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
      refine sf_expandRealiseSup cfg ctrl _ _ _ (sf_evSup_node _ _ _ _ _ _ _ _ hk hW hx hz) _ ?_ 0
      intro j c θ X Z hc hch o ho
      by_cases hn : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z
      · rw [ite_eq_left hn] at ho
        exact (ih _ c θ _ _ o ho).mono hc hch
      · rw [ite_eq_right hn] at ho
        exact (leaf c θ _ _ o ho).mono hc hch

theorem sf5_realise_t (cfg : Cfg) (t0 : ℕ) (A B : List ℕ) (evs : List Ev)
    (h : ∀ e ∈ evs, EvSup A B none e) :
    realise { cfg with t := t0 } none evs = realise cfg none evs := by
  unfold realise
  congr 1
  apply List.foldl_ext
  intro st e he
  cases e with
  | op o =>
    cases o with
    | ctap θ c a b => have := h _ he; simp [EvSup, OpSup] at this
    | _ => rfl
  | blk b regs => rfl
  | fl => rfl

theorem sf5_expandAux_congr (lc lc' : ℕ → Option ℕ → Angle → Reg → Reg → List KOp)
    (hlc : ∀ i θ X Z, lc i none θ X Z = lc' i none θ X Z) :
    ∀ (ops : List KOp) (i : ℕ), (∀ o ∈ ops, ∀ c θ X Z, o ≠ KOp.cchild c θ X Z) →
      expandAux lc i ops = expandAux lc' i ops := by
  intro ops
  induction ops with
  | nil => intro i _; rfl
  | cons o os ih =>
    intro i h
    have hos : ∀ o ∈ os, ∀ c θ X Z, o ≠ KOp.cchild c θ X Z := fun o ho => h o (by simp [ho])
    cases o with
    | child θ X Z => simp only [expandAux]; rw [hlc, ih _ hos]
    | cchild c θ X Z => exact absurd rfl (h _ (by simp) c θ X Z)
    | _ => simp only [expandAux]; rw [ih _ hos]

theorem sf5_realise_nocchild (cfg : Cfg) (A B : List ℕ) (evs : List Ev)
    (h : ∀ e ∈ evs, EvSup A B none e) :
    ∀ o ∈ realise cfg none evs, ∀ c θ X Z, o ≠ KOp.cchild c θ X Z := by
  intro o ho c θ X Z he
  obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg none evs o ho).2 c θ X Z he
  have := h _ hl
  simp [EvSup, OpSup] at this

theorem sf5_lowKOps_t (P : ShorLoweringPolicy) (cfg : Cfg) (t0 : ℕ) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg),
      lowKOps P { cfg with t := t0 } fuel t none phi x z = lowKOps P cfg fuel t none phi x z := by
  have leaf : ∀ (phi : Angle) (x z : ExtReg),
      leafOps { cfg with t := t0 } none phi x z = leafOps cfg none phi x z := fun phi x z =>
    sf5_realise_t cfg t0 _ _ _ (sf_evSup_leaf none phi x.active z.active true true)
  induction fuel with
  | zero => intro t phi x z; exact leaf phi x z
  | succ fuel ih =>
    intro t phi x z
    rw [lowKOps, lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · exact leaf phi x z
    · dsimp only
      have hsh := sf5_pick_sh P t x z T ch hpk
      obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
      have hev := sf_evSup_node _ _ T.pts (weight T x z) none phi _ _ hk hW hx hz
      rw [sf5_realise_t cfg t0 _ _ _ hev]
      apply sf5_expandAux_congr
      · intro i θ X Z
        split_ifs
        · exact ih _ _ _ _
        · exact leaf _ _ _
      · exact sf5_realise_nocchild cfg _ _ _ hev

/-- The uncontrolled stream names only operand qubits. -/
theorem sf5_prodOps_supp (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (phi : Angle)
    (x z : ExtReg) : ∀ o ∈ prodOps P t cfg none phi x z,
      o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ x.active.qubits ∨ q ∈ z.active.qubits) ∧
      ∀ Q sg c, o = KOp.kreg Q sg c → Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ x.active.qubits) ∨ (∀ q ∈ Q, q ∈ z.active.qubits)) := by
  intro o ho
  have h1 := sf5_lowKOps_sup P cfg _ t none phi x z o ho
  have ho' : o ∈ prodOps P t { cfg with t := cfg.t + 1 } none phi x z := by
    unfold prodOps at ho ⊢; rwa [sf5_lowKOps_t]
  have h2 := sf5_lowKOps_sup P _ _ t none phi x z o ho'
  refine ⟨h1.1, fun q hq => ?_, fun Q sg c hQ => ?_⟩
  · rcases h1.2.1 q hq with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp at h
    · rcases h2.2.1 q hq with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · simp at h'
      · simp at h'; omega
  · obtain ⟨-, -, a, b⟩ := h1.2.2 Q sg c hQ
    exact ⟨a, b⟩

/-- The wires of a kick gate. -/
def sf5_kgW : Kick.KG → List ℕ
  | .cnot c t => [c, t]
  | .tof a b t => [a, b, t]
  | .x q => [q]
  | .z q => [q]
  | .cz a b => [a, b]
  | .ph q _ => [q]

theorem sf5_used_seq (S : Finset ℕ) : ∀ l : List LowGate,
    (∀ g ∈ l, LowGate.usedQubits g ⊆ S) → LowGate.usedQubits (LowGate.sequence l) ⊆ S
  | [], _ => by simp [LowGate.sequence, LowGate.usedQubits]
  | g :: gs, h => by
    simp only [LowGate.sequence, LowGate.usedQubits]
    exact Finset.union_subset (h g (by simp)) (sf5_used_seq S gs (fun g' hg' => h g' (by simp [hg'])))

theorem sf5_CPhase_used (S : Finset ℕ) (c t : ℕ) (θ : Angle) (hc : c ∈ S) (ht : t ∈ S) :
    LowGate.usedQubits (LowGate.CPhase c t θ) ⊆ S := by
  unfold LowGate.CPhase
  split_ifs <;> simp [LowGate.usedQubits, Finset.insert_subset_iff, hc, ht]

theorem sf5_lower_LW (m : NegationMethod) (W : ℕ) (ops : List Kick.KG) (S : Finset ℕ)
    (h : ∀ o ∈ ops, ∀ w ∈ sf5_kgW o, w ∈ S) : sf_LW m (Kick.lower W ops) S 0 := by
  apply sf_LWEq.toLW
  apply sf_C2_N4c
  · unfold Kick.lower
    apply AFP3.primOnly_sequence
    intro g hg
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
    cases o <;> simp [Kick.KG.low, LowGate.primOnly, AFP3.primOnly_CPhase]
  · unfold Kick.lower
    apply sf5_used_seq
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    have := h o ho
    cases o <;> simp [Kick.KG.low, LowGate.usedQubits, sf5_kgW, Finset.insert_subset_iff] at this ⊢
    all_goals first | exact this | exact sf5_CPhase_used S _ _ _ this.1 this.2

theorem sf5_site_supp (q K W : ℕ) (g c : ℕ → ℕ) (S : Finset ℕ) (hq : q ∈ S)
    (hg : ∀ i, i < W - 3 → g i ∈ S) (hc : ∀ i, 1 ≤ i → i ≤ W - 3 → c i ∈ S) :
    ∀ o ∈ Kick.siteKickOps q K W g c, ∀ w ∈ sf5_kgW o, w ∈ S := by
  intro o ho w hw
  unfold Kick.siteKickOps at ho
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at ho
  rcases ho with (((⟨_, ⟨i, hi, rfl⟩, ho⟩ | ho) | ⟨_, ⟨i, hi, rfl⟩, ho⟩) | ho)
  all_goals
    split_ifs at ho <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho <;>
    (try subst_vars) <;>
    (try rcases ho with rfl | rfl | rfl | rfl | rfl) <;>
    simp only [sf5_kgW, List.mem_cons, List.mem_nil_iff, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;>
    first | exact hq | exact hg _ (by omega) | exact hc _ (by omega) (by omega)

theorem sf5_row_supp (a : ℕ → Option ℕ) (L : ℕ) (d : ℤ) (x c : ℕ → ℕ) (S : Finset ℕ) (hL : 1 ≤ L)
    (hx : ∀ i, i + 1 ≤ L → x i ∈ S) (hc : ∀ i, 1 ≤ i → i ≤ L - 2 → c i ∈ S)
    (ha : ∀ i q, a i = some q → q ∈ S) :
    ∀ o ∈ Kick.rowOps a L d x c, ∀ w ∈ sf5_kgW o, w ∈ S := by
  intro o ho w hw
  unfold Kick.rowOps at ho
  split_ifs at ho
  all_goals (try simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_reverse] at ho)
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals (try subst_vars)
  all_goals (try rename o ∈ _ => ho)
  all_goals repeat' (first | (split_ifs at ho) | (split at ho))
  all_goals (try simp only [List.mem_cons, List.mem_nil_iff, or_false,
    ] at ho)
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals (try subst_vars)
  all_goals simp only [sf5_kgW, List.mem_cons, List.mem_nil_iff, or_false] at hw
  all_goals (try casesm* _ ∨ _)
  all_goals (try subst_vars)
  all_goals first | contradiction | exact hx _ (by omega) | exact hc _ (by omega) (by omega) | (apply ha; assumption)

theorem sf5_reg_supp (V : List ℕ) (signed : Bool) (rows : List (ℕ × ℤ)) (W G : ℕ) (g c : ℕ → ℕ)
    (S : Finset ℕ) (hW : 1 ≤ W) (hV : V ≠ []) (hVS : ∀ v ∈ V, v ∈ S) (hrows : ∀ r ∈ rows, r.1 < W + G)
    (hg : ∀ i, i < W → g i ∈ S) (hc : ∀ i, 1 ≤ i → i ≤ W - 2 → c i ∈ S) :
    ∀ o ∈ Kick.regKickOps V signed rows W G g c, ∀ w ∈ sf5_kgW o, w ∈ S := by
  intro o ho
  unfold Kick.regKickOps at ho
  obtain ⟨r, hr, ho⟩ := List.mem_flatMap.1 ho
  have hlo : ((r.1 : ℤ) - G).toNat < W := by have := hrows r hr; omega
  refine sf5_row_supp _ _ _ _ _ S (by omega) (fun i hi => hg _ (by omega))
    (fun i h1 h2 => hc _ h1 (by omega)) ?_ o ho
  intro i q hq
  have hVl : 0 < V.length := List.length_pos_iff.2 hV
  split_ifs at hq with h1 h2
  · cases hq; rw [List.getD_eq_getElem _ _ h1]; exact hVS _ (List.getElem_mem _)
  · cases hq; rw [List.getD_eq_getElem _ _ (by omega)]; exact hVS _ (List.getElem_mem _)

theorem sf5_prim (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ) (o : KOp)
    (hfit : sf_KFits p lay L ∅)
    (ho : o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ L) ∧ ∀ Q sg c, o = KOp.kreg Q sg c → Q ≠ []) :
    sf_LW m (lowPrim (.gadget p lay) o) L (p.W - 2) := by
  obtain ⟨hW4, hcat, hcar, hcatL, hdis⟩ := hfit
  have hdis' : _root_.Disjoint L (regQubitSet lay.car) := by simpa using hdis
  have hcatl : lay.cat.qubits.length = p.W := hcat
  have hcarl : lay.car.qubits.length = p.W - 2 := hcar
  have hg' : ∀ i, i < p.W → qAt lay.cat.qubits i ∈ L ∪ regQubitSet lay.car := fun i hi =>
    Finset.mem_union_left _ (hcatL (by
      simp only [regQubitSet, List.mem_toFinset]; exact AFP3.qAt_mem _ _ (by omega)))
  have hc' : ∀ i, 1 ≤ i → i ≤ p.W - 2 → qAt lay.car.qubits (i - 1) ∈ L ∪ regQubitSet lay.car :=
    fun i h1 h2 => Finset.mem_union_right _ (by
      simp only [regQubitSet, List.mem_toFinset]; exact AFP3.qAt_mem _ _ (by omega))
  obtain ⟨hch, hq, hQ⟩ := ho
  cases o with
  | cnot c t =>
    refine sf_LW_mono (sf_C2_N4c m _ rfl L ?_).toLW (Nat.zero_le _)
    have hc : c ∈ L := hq c (by simp [KOp.qubits])
    have ht : t ∈ L := hq t (by simp [KOp.qubits])
    simp [lowPrim, LowGate.usedQubits, Finset.insert_subset_iff, hc, ht]
  | tof a b t =>
    refine sf_LW_mono (sf_C2_N4c m _ rfl L ?_).toLW (Nat.zero_le _)
    have ha : a ∈ L := hq a (by simp [KOp.qubits])
    have hb : b ∈ L := hq b (by simp [KOp.qubits])
    have ht : t ∈ L := hq t (by simp [KOp.qubits])
    simp [lowPrim, LowGate.usedQubits, Finset.insert_subset_iff, ha, hb, ht]
  | kick q θ =>
    have hqL : q ∈ L := hq q (by simp [KOp.qubits])
    have h := sf_C2_N4b lay.car _ L 0 hdis' (sf5_lower_LW m p.W _ _ (sf5_site_supp q
      (Kick.kConst (θ / 2) p.W 0) p.W (qAt lay.cat.qubits) (fun i => qAt lay.car.qubits (i - 1)) _
      (Finset.mem_union_left _ hqL) (fun i hi => hg' i (by omega)) (fun i h1 h2 => hc' i h1 (by omega))))
    have hr : regSize lay.car = p.W - 2 := hcar
    rw [hr, Nat.add_zero] at h
    exact h
  | kreg Q sg coef =>
    have hQne := hQ Q sg coef rfl
    have h := sf_C2_N4b lay.car _ L 0 hdis' (sf5_lower_LW m p.W _ _ (sf5_reg_supp Q sg
      (Kick.rowsOfK (Kick.kConst (coef / 2) p.W (p.G Q.length sg)) p.W (p.G Q.length sg)) p.W
      (p.G Q.length sg) _ _ _
      (by omega) hQne (fun v hv => Finset.mem_union_left _ (hq v (by simpa [KOp.qubits] using hv)))
      (fun r hr => by unfold Kick.rowsOfK at hr; simpa using (List.mem_filter.1 hr).2) hg' hc'))
    have hr : regSize lay.car = p.W - 2 := hcar
    rw [hr, Nat.add_zero] at h
    exact h
  | child θ X Z => simp [KOp.isChild] at hch
  | cchild c θ X Z => simp [KOp.isChild] at hch

theorem sf5_opsLow (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (hfit : sf_KFits p lay L ∅) : ∀ ops : List KOp,
    (∀ o ∈ ops, o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ L) ∧ ∀ Q sg c, o = KOp.kreg Q sg c → Q ≠ []) →
    sf_LW m (opsLow (.gadget p lay) ops) L (p.W - 2)
  | [], _ => sf_LW_mono (sf_C2_N4c m LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
  | o :: os, h => by
    have h1 := sf5_prim m p lay L o hfit (h o (by simp))
    have h2 := sf5_opsLow m p lay L hfit os (fun o' ho' => h o' (by simp [ho']))
    have := sf_C2_N4a h1 h2
    rw [max_self] at this
    exact this

theorem sf5_lower_LWEq (m : NegationMethod) (W : ℕ) (ops : List Kick.KG) (S : Finset ℕ)
    (h : ∀ o ∈ ops, ∀ w ∈ sf5_kgW o, w ∈ S) : sf_LWEq m (Kick.lower W ops) S 0 := by
  apply sf_C2_N4c
  · unfold Kick.lower
    apply AFP3.primOnly_sequence
    intro g hg
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
    cases o <;> simp [Kick.KG.low, LowGate.primOnly, AFP3.primOnly_CPhase]
  · unfold Kick.lower
    apply sf5_used_seq
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    have := h o ho
    cases o <;> simp [Kick.KG.low, LowGate.usedQubits, sf5_kgW, Finset.insert_subset_iff] at this ⊢
    all_goals first | exact this | exact sf5_CPhase_used S _ _ _ this.1 this.2

/-- A (site or register) kick through the gadgets walks exactly `W - 2` above `L` (its carries' window). -/
theorem sf5_kick_eq (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ) (o : KOp)
    (hfit : sf_KFits p lay L ∅)
    (ho : o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ L) ∧ ∀ Q sg c, o = KOp.kreg Q sg c → Q ≠ [])
    (hk : SF17.sf_isKick o) : sf_LWEq m (lowPrim (.gadget p lay) o) L (p.W - 2) := by
  obtain ⟨hW4, hcat, hcar, hcatL, hdis⟩ := hfit
  have hdis' : _root_.Disjoint L (regQubitSet lay.car) := by simpa using hdis
  have hcatl : lay.cat.qubits.length = p.W := hcat
  have hcarl : lay.car.qubits.length = p.W - 2 := hcar
  have hg' : ∀ i, i < p.W → qAt lay.cat.qubits i ∈ L ∪ regQubitSet lay.car := fun i hi =>
    Finset.mem_union_left _ (hcatL (by
      simp only [regQubitSet, List.mem_toFinset]; exact AFP3.qAt_mem _ _ (by omega)))
  have hc' : ∀ i, 1 ≤ i → i ≤ p.W - 2 → qAt lay.car.qubits (i - 1) ∈ L ∪ regQubitSet lay.car :=
    fun i h1 h2 => Finset.mem_union_right _ (by
      simp only [regQubitSet, List.mem_toFinset]; exact AFP3.qAt_mem _ _ (by omega))
  obtain ⟨-, hq, hQ⟩ := ho
  cases o with
  | kick q θ =>
    have hqL : q ∈ L := hq q (by simp [KOp.qubits])
    have h := sf_C2_N4b_eq lay.car _ L 0 hdis' (sf5_lower_LWEq m p.W _ _ (sf5_site_supp q
      (Kick.kConst (θ / 2) p.W 0) p.W (qAt lay.cat.qubits) (fun i => qAt lay.car.qubits (i - 1)) _
      (Finset.mem_union_left _ hqL) (fun i hi => hg' i (by omega)) (fun i h1 h2 => hc' i h1 (by omega))))
    have hr : regSize lay.car = p.W - 2 := hcar
    rw [hr, Nat.add_zero] at h
    exact h
  | kreg Q sg coef =>
    have hQne := hQ Q sg coef rfl
    have h := sf_C2_N4b_eq lay.car _ L 0 hdis' (sf5_lower_LWEq m p.W _ _ (sf5_reg_supp Q sg
      (Kick.rowsOfK (Kick.kConst (coef / 2) p.W (p.G Q.length sg)) p.W (p.G Q.length sg)) p.W
      (p.G Q.length sg) _ _ _
      (by omega) hQne (fun v hv => Finset.mem_union_left _ (hq v (by simpa [KOp.qubits] using hv)))
      (fun r hr => by unfold Kick.rowsOfK at hr; simpa using (List.mem_filter.1 hr).2) hg' hc'))
    have hr : regSize lay.car = p.W - 2 := hcar
    rw [hr, Nat.add_zero] at h
    exact h
  | _ => simp [SF17.sf_isKick] at hk

end N5

/-- **C2-N5.** The kick-form product through the gadgets of a layout (`lowerPhaseProductK`, uncontrolled stream,
any tree, AF-B2r threshold `j`, any configuration index `tI`) on operands inside `L`, with the catalyst inside `L`
and the `W-2` carries outside `L`, returns `L` and peaks `W - 2` above it. (Operands non-empty: a register kick
of an empty operand would name qubit `0`.) -/
theorem sf_C2_N5 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (m : NegationMethod) (p : KickLower.KParams)
    (lay : KickLower.KLayout) (tI j : ℕ) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L)
    (_hx0 : 0 < regSize x.active) (_hz0 : 0 < regSize z.active) (hfit : sf_KFits p lay L ∅) :
    sf_LW m (KickLower.lowerPhaseProductK P t (.gadget p lay) ((KickForm.Form.b2r j).config p tI) phi x z) L
      (p.W - 2) := by
  unfold KickLower.lowerPhaseProductK
  apply sf5_opsLow m p lay L hfit
  intro o ho
  obtain ⟨h1, h2, h3⟩ := sf5_prodOps_supp P t _ phi x z o ho
  refine ⟨h1, fun q hq => ?_, fun Q sg c hQ => (h3 Q sg c hQ).1⟩
  rcases h2 q hq with h | h
  · exact hx (by simpa [regQubitSet] using h)
  · exact hz (by simpa [regQubitSet] using h)

/-- **sf_kickExists (N6b core).** A kick-form product of a nonzero angle on two operands of width at least 2
contains a kick (lane K's `SF17.sf_N9_prodOps`, on a fresh transient: an uncontrolled stream never names it), so its
peak reaches `|L| + (W - 2)`: the carries' window opens around that kick. -/
theorem sf_kickExists (P : ShorLoweringPolicy) (hAdm : P.Admissible) (m : NegationMethod) (p : KickLower.KParams)
    (lay : KickLower.KLayout) (tI j : ℕ) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L) (hfit : sf_KFits p lay L ∅)
    (hphi : phi ≠ 0) (hx2 : 2 ≤ x.width) (hz2 : 2 ≤ z.width) (hd : ExtReg.OwnedDisjoint x z) :
    L.card + (p.W - 2) ≤ QubitCount.peak (QubitCount.scratchFor m)
      (KickLower.lowerPhaseProductK P .bands (.gadget p lay) ((KickForm.Form.b2r j).config p tI) phi x z) true L := by
  set cfg := (KickForm.Form.b2r j).config p tI with hcfg
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset (x.ownedQubits ++ z.ownedQubits).toFinset
  have ht0x : t0 ∉ x.ownedQubits := fun h => ht0 (by simp [h])
  have ht0z : t0 ∉ z.ownedQubits := fun h => ht0 (by simp [h])
  have hh : KickLower.ProdHyps { cfg with t := t0 } none x z := ⟨hd, (fun c hc => by cases hc), ht0x, ht0z⟩
  obtain ⟨o, ho, hk⟩ := SF17.sf_N9_prodOps P hAdm .bands { cfg with t := t0 } none phi x z hh hphi
    (by omega) (by omega)
  have ho' : o ∈ KickLower.prodOps P .bands cfg none phi x z := by
    unfold KickLower.prodOps at ho ⊢
    rwa [sf5_lowKOps_t] at ho
  have hsup : ∀ o ∈ KickLower.prodOps P .bands cfg none phi x z, o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ L) ∧
      ∀ Q sg c, o = KickForm.KOp.kreg Q sg c → Q ≠ [] := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := sf5_prodOps_supp P .bands cfg phi x z o ho
    refine ⟨h1, fun q hq => ?_, fun Q sg c hQ => (h3 Q sg c hQ).1⟩
    rcases h2 q hq with h | h
    · exact hx (by simpa [regQubitSet] using h)
    · exact hz (by simpa [regQubitSet] using h)
  have hafter : ∀ g ∈ (KickLower.prodOps P .bands cfg none phi x z).map (KickLower.lowPrim (.gadget p lay)),
      QubitCount.after g true L = L := by
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    exact (sf5_prim m p lay L o hfit (hsup o ho)).2.1
  have hle := SF17.sf_le_peak_seq (QubitCount.scratchFor m) L _ hafter _ (List.mem_map_of_mem ho')
  have hkk := sf5_kick_eq m p lay L o hfit (hsup o ho') hk
  unfold KickLower.lowerPhaseProductK KickLower.opsLow
  rw [← hkk.2.2]
  exact hle

/-- Common core of N6 and N6b: the kicked QFT walk with equality. -/
theorem sf_C2_N6_core (P : ShorLoweringPolicy) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) :
    QubitCount.after (KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L = L ∧
    QubitCount.peak (QubitCount.scratchFor P.negation) (KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L
      = L.card + (if 2 ≤ r.width then 2 + (k.p.W - 2) else 0) ∧
    QubitCount.WellFormed (KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L := by
  have hS_eq : KickLower.prodS P .bands (ofPolicyShaved P) k s
      = fun phi x z => KickLower.lowerPhaseProductK P .bands (.gadget k.p k.lay)
          ((KickForm.Form.b2r j).config k.p k.lay.tIdle) phi x z := by
    unfold KickLower.prodS; rw [hσ]
    simp [KickLower.KRun.real, hmode]
  have hQ : KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h
      = KickLower.lowerQFTPlanK (KickLower.prodS P .bands (ofPolicyShaved P) k s)
          (KickLower.prodC P .bands (ofPolicyShaved P) k s) ((ofPolicyShaved P).reserveQftPlan r h) := by
    unfold KickLower.lowerQFTK; rw [hσ]
  have hmid := QubitCount.PQ5.hmidP P (KickLower.prodS P .bands (ofPolicyShaved P) k s)
    (KickLower.prodC P .bands (ofPolicyShaved P) k s)
  have hW : QubitCount.PQ5.MidWalkK (ofPolicyShaved P) (KickLower.prodS P .bands (ofPolicyShaved P) k s) (k.p.W - 2)
      (regQubitSet k.lay.cat) (regQubitSet k.lay.car) := by
    intro hP phi x z hws hphi h1 h2 Ls hx hz hresL hCs hKs
    rw [hS_eq]
    have hfit' : sf_KFits k.p k.lay Ls ∅ :=
      ⟨hfit.1, hfit.2.1, hfit.2.2.1, hCs, by simpa using hKs.symm⟩
    obtain ⟨hwf, haf, hpk⟩ := sf_C2_N5 P .bands P.negation k.p k.lay k.lay.tIdle j phi x z Ls hx hz
      (lt_of_lt_of_le two_pos h1) (lt_of_lt_of_le two_pos h2) hfit'
    exact ⟨haf, le_antisymm hpk (sf_kickExists P hAdm P.negation k.p k.lay k.lay.tIdle j phi x z Ls hx hz hfit' hphi
      h1 h2 hws.owned_disjoint), hwf⟩
  rw [hQ]
  exact QubitCount.PQ5.qftPeak_claimK (ofPolicyShaved P) _ _ (k.p.W - 2) _ _ hmid hW hAdm r h L hr hres
    hfit.2.2.2.1 hfit.2.2.2.2.symm

/-- **C2-N6.** The kicked QFT of a register whose active part is live and whose reserve is not: returns `L`,
peaks `2 + (W-2) = W` above it (two extension bits plus the carries) once the width is `>= 2`. -/
theorem sf_C2_N6 (P : ShorLoweringPolicy) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h) L
      (if 2 ≤ r.width then k.p.W else 0) := by
  obtain ⟨a, p, w⟩ := sf_C2_N6_core P hAdm k s j hσ hmode r h L hr hres hfit
  refine ⟨w, a, ?_⟩
  rw [p]
  have := hfit.1
  split <;> omega

/-- **C2-N6b.** The lower bound: a kick fires inside the extension window, for every admissible `P`. -/
theorem sf_C2_N6b (P : ShorLoweringPolicy) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) (hw : 2 ≤ r.width) :
    L.card + k.p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L := by
  obtain ⟨_, p, _⟩ := sf_C2_N6_core P hAdm k s j hσ hmode r h L hr hres hfit
  rw [p, ite_eq_left hw]
  have := hfit.1
  omega

/-! ## N7: plain sites and the five-step shape -/

/-- **C2-N7a.** A macro site whose scope is unkicked is the lowering of its strip stream (cf. `sf_N9_printed_site`). -/
theorem sf_C2_N7a (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (k : KickLower.KRun) (rho : ℚ) (cls : KickLower.Classifier) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (G : Gate) (hG : KickLower.macroArgs? G = some (ctrl, phi, x, z)) (hws : Lw.GateWorkspaceOK G)
    (hs : ∀ s, cls.site ctrl x z = some s → k.σ s = none) :
    KickLower.lowerGateK P t Lw k rho cls G hws = lowerOps Lw (stripOps rho ctrl phi x z false false) := by
  cases G with
  | seq U V =>
    simp only [KickLower.lowerGateK, hG]
    cases hc : cls.site ctrl x z with
    | none => rfl
    | some s => simp [KickLower.siteS, hs s hc]
  | _ => simp [KickLower.macroArgs?] at hG

/-- **C2-N7c.** The lowering of the five-step core is the `seq` chain of the lowerings of its five steps. -/
theorem sf_C2_N7c (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (k : KickLower.KRun) (rho : ℚ) (cls : KickLower.Classifier) (a N ctrl : ℕ) (data work scratch : ExtReg)
    (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (hG : Lw.GateWorkspaceOK (CmodMulInPlaceCore a N ctrl data work scratch flag hw hs4)) :
    KickLower.lowerGateK P t Lw k rho cls (CmodMulInPlaceCore a N ctrl data work scratch flag hw hs4) hG =
      LowGate.seq (KickLower.lowerGateK P t Lw k rho cls (_root_.Shor.step1 a N ctrl data work hw) hG.1)
        (.seq (KickLower.lowerGateK P t Lw k rho cls (_root_.Shor.step2 N data work hw) hG.2.1)
          (.seq (KickLower.lowerGateK P t Lw k rho cls (_root_.Shor.step3 N (data.grow 1) scratch flag) hG.2.2.1)
            (.seq (KickLower.lowerGateK P t Lw k rho cls
                (_root_.Shor.step4 N (data.grow 1) work scratch flag hs4) hG.2.2.2.1)
              (KickLower.lowerGateK P t Lw k rho cls
                (_root_.Shor.step5 (_root_.Shor.step5Constant a N) N ctrl data work hw) hG.2.2.2.2)))) := by
  have hn1 : KickLower.macroArgs? (_root_.Shor.step1 a N ctrl data work hw |>.seq
      (Gate.seq (_root_.Shor.step2 N data work hw)
        (Gate.seq (_root_.Shor.step3 N (data.grow 1) scratch flag)
          (Gate.seq (_root_.Shor.step4 N (data.grow 1) work scratch flag hs4)
            (_root_.Shor.step5 (_root_.Shor.step5Constant a N) N ctrl data work hw))))) = none := by
    simp [_root_.Shor.step1, _root_.Shor.H_reg, KickLower.macroArgs?]
  have hn2 : KickLower.macroArgs? (Gate.seq (_root_.Shor.step2 N data work hw)
        (Gate.seq (_root_.Shor.step3 N (data.grow 1) scratch flag)
          (Gate.seq (_root_.Shor.step4 N (data.grow 1) work scratch flag hs4)
            (_root_.Shor.step5 (_root_.Shor.step5Constant a N) N ctrl data work hw)))) = none := by
    simp [_root_.Shor.step2, KickLower.macroArgs?]
  have hn3 : KickLower.macroArgs? (Gate.seq (_root_.Shor.step3 N (data.grow 1) scratch flag)
          (Gate.seq (_root_.Shor.step4 N (data.grow 1) work scratch flag hs4)
            (_root_.Shor.step5 (_root_.Shor.step5Constant a N) N ctrl data work hw))) = none := by
    simp [_root_.Shor.step3, KickLower.macroArgs?]
  have hn4 : KickLower.macroArgs? (Gate.seq (_root_.Shor.step4 N (data.grow 1) work scratch flag hs4)
            (_root_.Shor.step5 (_root_.Shor.step5Constant a N) N ctrl data work hw)) = none := by
    simp [_root_.Shor.step4, _root_.Shor.cmpLtNW, KickLower.macroArgs?]
  unfold _root_.Shor.CmodMulInPlaceCore
  simp only [KickLower.lowerGateK, hn1, hn2, hn3, hn4]

/-! ### N8 helpers (by hand): the pieces of a kick-form Step 1, 2 or 5 -/

theorem sf8_fit_mono {p : KickLower.KParams} {lay : KickLower.KLayout} {L res res' : Finset ℕ}
    (h : sf_KFits p lay L res) (hs : res' ⊆ res) : sf_KFits p lay L res' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    Finset.disjoint_of_subset_left (Finset.union_subset_union (Finset.Subset.refl _) hs) h.2.2.2.2⟩

theorem sf8_scopes (σ : KickLower.KScopes) (hσw : ∃ j, σ .qftWork = some (.b2r j))
    (hσd : (∃ j, σ .qftData = some (.b2r j)) ∨ σ .qftData = none)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none) :
    ∀ s, σ s = none ∨ ∃ j, σ s = some (.b2r j) := by
  intro s
  by_cases h1 : s = .qftWork
  · subst h1; exact Or.inr hσw
  by_cases h2 : s = .qftData
  · subst h2; exact hσd.symm
  exact Or.inl (hσo s h1 h2)

theorem sf8_Hreg_shape (r : Reg) :
    _root_.Shor.H_reg r = Gate.id ∨ ∃ q g, _root_.Shor.H_reg r = Gate.seq (Gate.H q) g := by
  unfold _root_.Shor.H_reg
  have key : ∀ (l : List ℕ) (acc : Gate), (acc = Gate.id ∨ ∃ q g, acc = Gate.seq (Gate.H q) g) →
      (l.foldl (fun acc q => Gate.seq (Gate.H q) acc) acc = Gate.id ∨
        ∃ q g, l.foldl (fun acc q => Gate.seq (Gate.H q) acc) acc = Gate.seq (Gate.H q) g) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q l ih => intro acc _; exact ih _ (Or.inr ⟨q, acc, rfl⟩)
  exact key _ _ (Or.inl rfl)

theorem sf8_macro_Hreg (r : Reg) (G : Gate) :
    KickLower.macroArgs? (Gate.seq (_root_.Shor.H_reg r) G) = none := by
  rcases sf8_Hreg_shape r with e | ⟨q, g, e⟩ <;> rw [e] <;> simp [KickLower.macroArgs?]

theorem sf8_macro_c (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) :
    KickLower.macroArgs? (Gate.CPhaseProdUsing ctrl φ x z ws) = some (some ctrl, φ, x, z) := by
  simp [KickLower.macroArgs?, Gate.CPhaseProdUsing, Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt,
    ExtReg.withReserve]

theorem sf8_macro_u (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) :
    KickLower.macroArgs? (Gate.PhaseProdUsing φ x z ws) = some (none, φ, x, z) := by
  simp [KickLower.macroArgs?, Gate.PhaseProdUsing, Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt,
    ExtReg.withReserve]

theorem sf8_macro_cseq (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) (G : Gate) :
    KickLower.macroArgs? (Gate.seq (Gate.CPhaseProdUsing ctrl φ x z ws) G) = none := by
  simp [KickLower.macroArgs?, Gate.CPhaseProdUsing]

theorem sf8_macro_useq (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) (G : Gate) :
    KickLower.macroArgs? (Gate.seq (Gate.PhaseProdUsing φ x z ws) G) = none := by
  simp [KickLower.macroArgs?, Gate.PhaseProdUsing]

theorem sf8_macro_qft (r : ExtReg) (G : Gate) : KickLower.macroArgs? (Gate.seq (Gate.QFT r) G) = none := by
  simp [KickLower.macroArgs?]

theorem sf8_seq3 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KickLower.KRun)
    (rho : ℚ) (cls : KickLower.Classifier) (A B C : Gate) (h : Lw.GateWorkspaceOK (Gate.seq A (Gate.seq B C)))
    (hn1 : KickLower.macroArgs? (Gate.seq A (Gate.seq B C)) = none)
    (hn2 : KickLower.macroArgs? (Gate.seq B C) = none) :
    KickLower.lowerGateK P t Lw k rho cls (Gate.seq A (Gate.seq B C)) h =
      LowGate.seq (KickLower.lowerGateK P t Lw k rho cls A h.1)
        (LowGate.seq (KickLower.lowerGateK P t Lw k rho cls B h.2.1)
          (KickLower.lowerGateK P t Lw k rho cls C h.2.2)) := by
  simp only [KickLower.lowerGateK, hn1, hn2]

theorem sf8_adj (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KickLower.KRun)
    (rho : ℚ) (cls : KickLower.Classifier) (U : Gate) (h : Lw.GateWorkspaceOK (Gate.adj U)) :
    KickLower.lowerGateK P t Lw k rho cls (Gate.adj U) h = LowGate.adj (KickLower.lowerGateK P t Lw k rho cls U h) := by
  simp only [KickLower.lowerGateK]

theorem sf8_IQFT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KickLower.KRun)
    (rho : ℚ) (cls : KickLower.Classifier) (r : ExtReg) (h : Lw.GateWorkspaceOK (_root_.Shor.IQFT r)) :
    KickLower.lowerGateK P t Lw k rho cls (_root_.Shor.IQFT r) h =
      LowGate.adj (KickLower.lowerGateK P t Lw k rho cls (Gate.QFT r) h) :=
  sf8_adj P t Lw k rho cls (Gate.QFT r) h

theorem sf8_Hreg_LW (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KickLower.KRun)
    (rho : ℚ) (cls : KickLower.Classifier) (m : NegationMethod) (r : Reg) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (h : Lw.GateWorkspaceOK (_root_.Shor.H_reg r)) :
    sf_LW m (KickLower.lowerGateK P t Lw k rho cls (_root_.Shor.H_reg r) h) L 0 := by
  have key : ∀ (l : List ℕ) (acc : Gate), (∀ q ∈ l, q ∈ L) →
      (∀ h' : Lw.GateWorkspaceOK acc, (KickLower.lowerGateK P t Lw k rho cls acc h').primOnly = true ∧
        (KickLower.lowerGateK P t Lw k rho cls acc h').usedQubits ⊆ L) →
      ∀ h' : Lw.GateWorkspaceOK (l.foldl (fun acc q => Gate.seq (Gate.H q) acc) acc),
        (KickLower.lowerGateK P t Lw k rho cls (l.foldl (fun acc q => Gate.seq (Gate.H q) acc) acc) h').primOnly
          = true ∧
        (KickLower.lowerGateK P t Lw k rho cls (l.foldl (fun acc q => Gate.seq (Gate.H q) acc) acc) h').usedQubits
          ⊆ L := by
    intro l
    induction l with
    | nil => intro acc _ hacc h'; exact hacc h'
    | cons q l ih =>
      intro acc hl hacc h'
      refine ih (Gate.seq (Gate.H q) acc) (fun q' hq' => hl q' (by simp [hq'])) ?_ h'
      intro h''
      have hn : KickLower.macroArgs? (Gate.seq (Gate.H q) acc) = none := by simp [KickLower.macroArgs?]
      have e : KickLower.lowerGateK P t Lw k rho cls (Gate.seq (Gate.H q) acc) h'' =
          LowGate.seq (LowGate.H q) (KickLower.lowerGateK P t Lw k rho cls acc h''.2) := by
        simp [KickLower.lowerGateK, hn, PhaseProductLowerer.lowerGate]
      rw [e]
      obtain ⟨p1, u1⟩ := hacc h''.2
      refine ⟨by simp [LowGate.primOnly, p1], ?_⟩
      simp only [LowGate.usedQubits]
      exact Finset.union_subset (by simpa using hl q (by simp)) u1
  have hl : ∀ q ∈ regQubits r, q ∈ L := fun q hq => hr (by simpa [regQubitSet, regQubits] using hq)
  have := key (regQubits r) Gate.id hl (fun h' => ⟨by simp [KickLower.lowerGateK, PhaseProductLowerer.lowerGate,
    LowGate.primOnly], by simp [KickLower.lowerGateK, PhaseProductLowerer.lowerGate, LowGate.usedQubits]⟩) h
  exact (sf_C2_N4c m _ this.1 L this.2).toLW

theorem sf8_opLow_used (P : ShorLoweringPolicy) (L : Finset ℕ) (o : AF.Op) (h : AF.OpLive L o) :
    (AF.opLow (ofPolicyShaved P) o).usedQubits ⊆ L := by
  cases o with
  | cnot c t => exact h.elim
  | tof a b t => exact h.elim
  | tap θ a b =>
    intro q hq
    have := AF7aH.shaved_used P θ (Reg.singleton a) (Reg.singleton b) (by simpa [AF.opLow, AF.bitReg] using hq)
    simp [Reg.singleton] at this
    rcases this with rfl | rfl
    · exact h.1
    · exact h.2
  | ctap θ c a b =>
    intro q hq
    have := AF7aH.shaved_cused P c θ (Reg.singleton a) (Reg.singleton b)
      (by simpa [AF.opLow, AF.bitReg] using hq)
    simp [Reg.singleton] at this
    rcases this with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | child l θ X Z =>
    intro q hq
    have := AF7aH.shaved_used P θ X Z hq
    rw [List.mem_toFinset, List.mem_append] at this
    rcases this with h' | h'
    · exact h.1 (by simpa [regQubitSet] using h')
    · exact h.2 (by simpa [regQubitSet] using h')
  | cchild l c θ X Z =>
    intro q hq
    have := AF7aH.shaved_cused P c θ X Z hq
    rw [List.mem_toFinset, List.mem_cons, List.mem_append] at this
    rcases this with rfl | h' | h'
    · exact h.1
    · exact h.2.1 (by simpa [regQubitSet] using h')
    · exact h.2.2 (by simpa [regQubitSet] using h')

theorem sf8_strip_LW (P : ShorLoweringPolicy) (m : NegationMethod) (ctrl : Option ℕ) (φ : Angle) (X Z : Reg)
    (L : Finset ℕ) (hX : regQubitSet X ⊆ L) (hZ : regQubitSet Z ⊆ L) (hc : ∀ c, ctrl = some c → c ∈ L) :
    sf_LW m (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl φ X Z false false)) L 0 := by
  refine (sf_C2_N4c m _ (_root_.Hybrid.AFP14.sf_prim_lowerOps P _) L ?_).toLW
  unfold lowerOps
  apply sf5_used_seq
  intro g hg
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
  exact sf8_opLow_used P L o ((AF.stripOps_okd 1 ctrl φ X Z false false o ho).live hX hZ hc)

theorem sf8_site_scope (RL : _root_.Shor.Reference.ReferenceShorLayout) (ctrl : Option ℕ) (x z : Reg)
    (s : KickLower.KScope) (h : (KickBoards.j5Classifier RL).site ctrl x z = some s) :
    s ≠ .qftWork ∧ s ≠ .qftData := by
  rcases ctrl with _ | c <;> simp only [KickBoards.j5Classifier] at h <;> split_ifs at h <;>
    simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨by simp, by simp⟩

theorem sf8_site_LW (P : ShorLoweringPolicy) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none) (m : NegationMethod)
    (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate) (hG : KickLower.macroArgs? G = some (ctrl, φ, x, z))
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (L : Finset ℕ) (hX : regQubitSet x ⊆ L)
    (hZ : regQubitSet z ⊆ L) (hc : ∀ c, ctrl = some c → c ∈ L) :
    sf_LW m (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) G hws) L 0 := by
  rw [sf_C2_N7a P .bands (ofPolicyShaved P) _ 1 _ ctrl φ x z G hG hws
    (fun s hs => hσo s (sf8_site_scope RL ctrl x z s hs).1 (sf8_site_scope RL ctrl x z s hs).2)]
  exact sf8_strip_LW P m ctrl φ x z L hX hZ hc

theorem sf8_plainQFT (P : ShorLoweringPolicy) (hAdm : P.Admissible) (r : ExtReg)
    (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ) (hr : regQubitSet r.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    sf_LW P.negation ((ofPolicyShaved P).lowerQFT r h) L 2 := by
  obtain ⟨a, pk, w⟩ := QubitCount.qftPeak_claimL (ofPolicyShaved P) (fun _ _ => 0)
    (AF.ofPolicyShavedOf_walk _ _ _).1 hAdm r h L hr hres
  refine ⟨w, a, ?_⟩
  have e : QubitCount.peak (QubitCount.scratchFor P.negation) ((ofPolicyShaved P).lowerQFT r h) true L =
      L.card + QubitCount.Rec.qftPeakOf (fun _ _ => 0) r.width := pk
  rw [e, QubitCount.PQ5.qftPeakOf_const]
  split <;> omega

theorem sf8_qftK (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (hσ2 : ∀ s, σ s = none ∨ ∃ j, σ s = some (.b2r j))
    (s : KickLower.KScope) (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerQFTK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) s r h) L
      p.W := by
  have hW4 : 4 ≤ p.W := hfit.1
  rcases hσ2 s with hs | ⟨j, hs⟩
  · have e : KickLower.lowerQFTK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) s r h =
        (ofPolicyShaved P).lowerQFT r h := by
      simp only [KickLower.lowerQFTK, KickBoards.j5Run, hs]
    rw [e]
    exact sf_LW_mono (sf8_plainQFT P hAdm r h L hr hres) (by omega)
  · have h6 := sf_C2_N6 P hAdm (KickBoards.j5Run σ p RL .gadget) s j hs rfl r h L hr hres hfit
    refine sf_LW_mono h6 ?_
    show (if 2 ≤ r.width then p.W else 0) ≤ p.W
    split <;> omega

theorem sf8_QFT_LW (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (hσ2 : ∀ s, σ s = none ∨ ∃ j, σ s = some (.b2r j))
    (r : ExtReg) (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r)) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L p.W := by
  have hW4 : 4 ≤ p.W := hfit.1
  cases hc : (KickBoards.j5Classifier RL).qft r with
  | none =>
    simp only [KickLower.lowerGateK, hc]
    exact sf_LW_mono (sf8_plainQFT P hAdm r h L hr hres) (by omega)
  | some s =>
    simp only [KickLower.lowerGateK, hc]
    exact sf8_qftK P hAdm σ p RL hσ2 s r h L hr hres hfit

/-! ## N8: Steps 1, 2, 5 -/

/-- **C2-N8.** Steps 1, 2 and 5 in kick form, from `L` (the base set and the catalyst): each returns `L` and peaks at
most `W` above it. Steps are plain sites; only the work (and possibly data) QFT is kicked. -/
theorem sf_C2_N8 (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (hσw : ∃ j, σ .qftWork = some (.b2r j))
    (hσd : (∃ j, σ .qftData = some (.b2r j)) ∨ σ .qftData = none)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L
      (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve))
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L p.W ∧
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2) L p.W ∧
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L p.W := by
  have hσ2 := sf8_scopes σ hσw hσd hσo
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (_root_.Shor.H_reg RL.work.active)
        (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
          hmod.step1Workspace)
        (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
    have f2 := sf8_site_LW P σ p RL hσo P.negation (some c) _ RL.data.active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h1.2.1 L hMul.data_active_live hMul.work_live hcL
    have f3 := sf8_QFT_LW P hAdm σ p RL hσ2 hmod.step1Workspace.zExt h1.2.2 L hMul.work_live hMul.work_res
      (sf8_fit_mono hfit Finset.subset_union_right)
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := sf8_QFT_LW P hAdm σ p RL hσ2 hmod.step2Workspace.zExt h2.1 L hMul.data_live hMul.data_res
      (sf8_fit_mono hfit Finset.subset_union_left)
    have f2 := sf8_site_LW P σ p RL hσo P.negation none _ RL.work.active (RL.data.grow 1).active _
      (sf8_macro_u _ _ _ _) h2.2.1 L hMul.work_live hMul.data_live (fun c' hc' => by cases hc')
    have f3 := sf8_QFT_LW P hAdm σ p RL hσ2 hmod.step2Workspace.zExt h2.2.2 L hMul.data_live hMul.data_res
      (sf8_fit_mono hfit Finset.subset_union_left)
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5 = _ from
      sf8_adj P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5]
    apply sf_C2_N4d
    rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        _ _ _ h5 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h5.1
    have f2 := sf8_site_LW P σ p RL hσo P.negation (some c) _ (RL.data.grow 1).active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h5.2.1 L hMul.data_live hMul.work_live hcL
    have f3 := sf8_QFT_LW P hAdm σ p RL hσ2 hmod.step5Workspace.zExt h5.2.2 L hMul.work_live hMul.work_res
      (sf8_fit_mono hfit Finset.subset_union_right)
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- **C2-N8lb.** Step 1's peak reaches `|L| + W` (its inverse work QFT is kicked). -/
theorem sf_C2_N8lb (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (hσw : ∃ j, σ .qftWork = some (.b2r j))
    (_hσd : (∃ j, σ .qftData = some (.b2r j)) ∨ σ .qftData = none)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L
      (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve))
    (hwk : 2 ≤ RL.work.width)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  obtain ⟨j, hj⟩ := hσw
  rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
    (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
  have f2 := sf8_site_LW P σ p RL hσo P.negation (some c) _ RL.data.active RL.work.active _
    (sf8_macro_c _ _ _ _ _) h1.2.1 L hMul.data_active_live hMul.work_live hcL
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hq : (KickBoards.j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [KickBoards.j5Classifier, e1]
  have hQ : KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT hmod.step1Workspace.zExt) h1.2.2 =
      KickLower.lowerQFTK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) .qftWork
        hmod.step1Workspace.zExt h1.2.2 := by
    simp only [KickLower.lowerGateK, hq]
  have hfit' := sf8_fit_mono hfit (Finset.subset_union_right (s₁ := regQubitSet (RL.data.grow 1).reserve))
  have hlb := sf_C2_N6b P hAdm (KickBoards.j5Run σ p RL .gadget) .qftWork j hj rfl hmod.step1Workspace.zExt h1.2.2 L
    hMul.work_live hMul.work_res hfit' hwk
  obtain ⟨ha6, -, hw6⟩ := sf_C2_N6_core P hAdm (KickBoards.j5Run σ p RL .gadget) .qftWork j hj rfl
    hmod.step1Workspace.zExt h1.2.2 L hMul.work_live hMul.work_res hfit'
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := QubitCount.scratchFor P.negation) hw6 ha6
  rw [sf8_IQFT, hQ]
  refine le_trans hlb (le_trans ?_ (sf_C2_N4e P.negation _ _ L).2)
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2.2.1]
  simp only [QubitCount.peak, Bool.not_true, hbk]
  rfl

/-! ## N9: the W1 window walk -/

theorem sf_toLow_primOnly : ∀ ops : List QOp, (toLow ops).primOnly = true
  | [] => rfl
  | o :: os => by
      have := sf_toLow_primOnly os
      cases o <;> simp [toLow, QOp.low, LowGate.primOnly, this]

theorem sf_toLow_used (S : List ℕ) : ∀ ops : List QOp, (∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ S) →
    ∀ q ∈ (toLow ops).usedQubits, q ∈ S
  | [], _ => by intro q hq; simp [toLow, LowGate.usedQubits] at hq
  | o :: os, h => by
      have ih := sf_toLow_used S os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
      have ho := h o List.mem_cons_self
      intro q hq
      simp only [toLow, LowGate.usedQubits, Finset.mem_union] at hq
      rcases hq with hq | hq
      · apply ho
        cases o <;> simp [QOp.low, LowGate.usedQubits, QOp.wires] at hq ⊢ <;> tauto
      · exact ih q hq

theorem sf_mem_interval (a n q : ℕ) : q ∈ regQubitSet (Reg.interval a n) ↔ a ≤ q ∧ q < a + n := by
  simp only [regQubitSet, Reg.interval, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - a, by omega, by omega⟩

theorem sf_LWEq_seq {m : NegationMethod} {a b : LowGate} {L : Finset ℕ} {e₁ e₂ : ℕ}
    (ha : sf_LWEq m a L e₁) (hb : sf_LWEq m b L e₂) : sf_LWEq m (.seq a b) L (max e₁ e₂) := by
  refine ⟨⟨ha.1, ?_⟩, ?_, ?_⟩
  · rw [ha.2.1]; exact hb.1
  · simp only [QubitCount.after, ha.2.1, hb.2.1]
  · simp only [QubitCount.peak, ha.2.1, ha.2.2, hb.2.2]; omega

/-- **C2-N9.** `w1Low` from a live set holding `dataCarry`, `work`, `flag` and none of `F, ..., F + 1 + indexWidth`:
returns `L` and peaks exactly `2 + indexWidth work.length` above it (Step 3 is `+0`; Step 4 sits in the windows of
`valid`, `greater` and the index). Uses `SupportStmt` only. -/
theorem sf_C2_N9 (hS : SupportStmt) (m : NegationMethod) (N F : ℕ) (dc wk : List ℕ) (flag : ℕ) (L : Finset ℕ)
    (h4l : Step4Layout N dc wk flag F (F + 1) ((List.range (indexWidth wk.length)).map (· + (F + 2))))
    (hlive : ∀ q ∈ dc ++ wk ++ [flag], q ∈ L)
    (hfresh : ∀ q, F ≤ q → q < F + 2 + indexWidth wk.length → q ∉ L) :
    sf_LWEq m (w1Low N dc wk flag F) L (2 + indexWidth wk.length) := by
  have hnd := h4l.nodup
  have h3nd : (dc ++ wk ++ [flag]).Nodup := by
    refine List.Nodup.sublist ?_ hnd
    simp only [List.append_assoc]
    refine List.Sublist.append (List.Sublist.refl _) (List.Sublist.append (List.Sublist.refl _) ?_)
    simp
  have hw3 : 2 ≤ wk.length := by have := h4l.workWide; omega
  have hS3 := hS.1 N dc wk flag h3nd hw3 h4l.pools
  have hS4 := hS.2 N dc wk flag F (F + 1) _ h4l
  set ib := indexWidth wk.length with hib
  set idx := (List.range ib).map (· + (F + 2)) with hidx
  -- the live parts
  have hdcL : ∀ q ∈ dc ++ wk ++ [flag], q ∈ L := hlive
  have hA : (toLow (step3 N dc wk flag)).usedQubits ⊆ L := by
    intro q hq
    exact hdcL q (sf_toLow_used _ _ hS3 q hq)
  have hAeq := sf_C2_N4c m (toLow (step3 N dc wk flag)) (sf_toLow_primOnly _) L hA
  -- the windows
  have hd1 : _root_.Disjoint L (regQubitSet (Reg.interval F 1)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    rw [sf_mem_interval] at hq'
    exact hfresh q (by omega) (by omega) hq
  have hd2 : _root_.Disjoint (L ∪ regQubitSet (Reg.interval F 1)) (regQubitSet (Reg.interval (F + 1) 1)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    rw [sf_mem_interval] at hq'
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hfresh q (by omega) (by omega) hq
    · rw [sf_mem_interval] at hq; omega
  have hd3 : _root_.Disjoint (L ∪ regQubitSet (Reg.interval F 1) ∪ regQubitSet (Reg.interval (F + 1) 1))
      (regQubitSet (Reg.interval (F + 2) ib)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    rw [sf_mem_interval] at hq'
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hq with hq | hq
      · exact hfresh q (by omega) (by omega) hq
      · rw [sf_mem_interval] at hq; omega
    · rw [sf_mem_interval] at hq; omega
  have hBsub : (toLow (step4 N dc wk flag F (F + 1) idx)).usedQubits ⊆
      L ∪ regQubitSet (Reg.interval F 1) ∪ regQubitSet (Reg.interval (F + 1) 1) ∪
        regQubitSet (Reg.interval (F + 2) ib) := by
    intro q hq
    replace hq := sf_toLow_used _ _ hS4 q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [Finset.mem_union, sf_mem_interval]
    rcases hq with ((hq | hq) | (rfl | rfl | rfl)) | hq
    · left; left; left; exact hdcL q (by simp [hq])
    · left; left; left; exact hdcL q (by simp [hq])
    · left; left; left; exact hdcL q (by simp)
    · left; left; right; omega
    · left; right; omega
    · right
      rw [hidx] at hq
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      omega
  have hBeq := sf_C2_N4c m (toLow (step4 N dc wk flag F (F + 1) idx)) (sf_toLow_primOnly _) _ hBsub
  have h3 := sf_C2_N4b_eq (m := m) (Reg.interval (F + 2) ib) _ _ _ hd3 hBeq
  have h2 := sf_C2_N4b_eq (m := m) (Reg.interval (F + 1) 1) _ _ _ hd2 h3
  have h1 := sf_C2_N4b_eq (m := m) (Reg.interval F 1) _ _ _ hd1 h2
  rw [regSize_interval, regSize_interval, regSize_interval] at h1
  have hs := sf_LWEq_seq hAeq h1
  have e1 : (max 0 (1 + (1 + (ib + 0)))) = 2 + ib := by omega
  rw [e1] at hs
  exact hs

/-! ## N10: one round -/

/-- **C2-N10.** One round `replace34 w (u1 ;; u2 ;; u3 ;; u4 ;; u5) = u1 ;; u2 ;; w ;; u5` from Step facts. -/
theorem sf_C2_N10 {m : NegationMethod} {u1 u2 u3 u4 u5 w : LowGate} {L : Finset ℕ} {e1 e2 ew e5 : ℕ}
    (h1 : sf_LW m u1 L e1) (h2 : sf_LW m u2 L e2) (hw : sf_LW m w L ew) (h5 : sf_LW m u5 L e5) :
    sf_LW m (replace34 w (.seq u1 (.seq u2 (.seq u3 (.seq u4 u5))))) L (max (max e1 e2) (max ew e5)) := by
  have e : replace34 w (.seq u1 (.seq u2 (.seq u3 (.seq u4 u5)))) = .seq u1 (.seq u2 (.seq w u5)) := rfl
  rw [e]
  have := sf_C2_N4a h1 (sf_C2_N4a h2 (sf_C2_N4a hw h5))
  exact sf_LW_mono this (by omega)

/-- **C2-N10lb.** The peaks of the kept Step 1 and of `w` are below the peak of the replaced round. -/
theorem sf_C2_N10lb (m : NegationMethod) (u1 u2 u3 u4 u5 w : LowGate) (L : Finset ℕ)
    (h1 : QubitCount.after u1 true L = L) (h2 : QubitCount.after u2 true L = L)
    (_hw : QubitCount.after w true L = L) :
    QubitCount.peak (QubitCount.scratchFor m) u1 true L ≤
      QubitCount.peak (QubitCount.scratchFor m) (replace34 w (.seq u1 (.seq u2 (.seq u3 (.seq u4 u5))))) true L ∧
    QubitCount.peak (QubitCount.scratchFor m) w true L ≤
      QubitCount.peak (QubitCount.scratchFor m) (replace34 w (.seq u1 (.seq u2 (.seq u3 (.seq u4 u5))))) true L := by
  have e : replace34 w (.seq u1 (.seq u2 (.seq u3 (.seq u4 u5)))) = .seq u1 (.seq u2 (.seq w u5)) := rfl
  rw [e]
  constructor
  · simp only [QubitCount.peak]
    exact le_max_left _ _
  · simp only [QubitCount.peak, h1, h2]
    omega

/-! ## N11: `qSurgery` on the lowered rounds, and the shape of `j5SemiclassicalK` -/

theorem sf_roundsAux_surgery (w I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) :
    ∀ r, qSurgery w (sf_roundsAux H U c Z r) = sf_roundsAux H (fun j => replace34 w (U j)) c Z r
  | 0 => by simp [sf_roundsAux, qSurgery]
  | r + 1 => by
      rw [sf_roundsAux, qSurgery, sf_roundsAux_surgery w I Z H U c r]
      rfl

theorem sf_rounds_root (w I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) (r : ℕ) :
    qSurgery w (.seq (.unitary I) (sf_roundsAux H U c Z r)) =
      .seq (qSurgery w (.unitary I)) (qSurgery w (sf_roundsAux H U c Z r)) := by
  cases r with
  | zero => simp [sf_roundsAux, qSurgery]
  | succ r =>
      cases r with
      | zero => simp [sf_roundsAux, qSurgery]
      | succ r => simp [sf_roundsAux, qSurgery]

/-- **C2-N11a.** `qSurgery` rewrites exactly the round gates of a lowered readout (and does not fire at the root,
also for one round). -/
theorem sf_C2_N11a (w I Z H : LowGate) (U : ℕ → LowGate) (c r : ℕ) :
    qSurgery w (sf_rounds I Z H U c r) = sf_rounds I Z H (fun j => replace34 w (U j)) c r := by
  rw [sf_rounds, sf_rounds_root, sf_roundsAux_surgery w I Z H U c r]
  simp [qSurgery, sf_rounds]

theorem sf_readout_ws (L : PhaseProductLowerer) (Ug : ℕ → Gate) (c : ℕ) :
    ∀ (r : ℕ), PhaseProductLowerer.MWorkspaceOK L (readoutRounds Ug c r) →
      ∀ j, j < r → L.GateWorkspaceOK (Ug j)
  | 0, _, j, hj => by omega
  | r + 1, hws, j, hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact sf_readout_ws L Ug c r hws.1 j h
      · subst h; exact hws.2.2.1

theorem sf_lowerMK_rounds (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer)
    (k : KickLower.KRun) (rho : ℚ) (cls : KickLower.Classifier) (Ug : ℕ → Gate) (c : ℕ)
    (hU : ∀ j, L.GateWorkspaceOK (Ug j)) :
    ∀ (r : ℕ) (hws : PhaseProductLowerer.MWorkspaceOK L (readoutRounds Ug c r)),
      KickLower.lowerMK P t L k rho cls (readoutRounds Ug c r) hws =
        sf_roundsAux (LowGate.H c) (fun j => KickLower.lowerGateK P t L k rho cls (Ug j) (hU j)) c LowGate.id r
  | 0, hws => by
      simp [readoutRounds, KickLower.lowerMK, sf_roundsAux, KickLower.lowerGateK, PhaseProductLowerer.lowerGate]
  | r + 1, hws => by
      simp only [readoutRounds, KickLower.lowerMK, sf_roundsAux]
      rw [sf_lowerMK_rounds P t L k rho cls Ug c hU r hws.1]
      simp [KickLower.lowerGateK, PhaseProductLowerer.lowerGate]

/-- **C2-N11b.** `j5SemiclassicalK` is a lowered readout: `X` on a data qubit, `r = regSize x` rounds of
`H c`, the lowered five-step core of round `j`, `ffPhase`, `H c`, `measureReset c`. -/
theorem sf_C2_N11b (P : ShorLoweringPolicy) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KickLower.KMode)
    (hdata : 0 < regSize (sfRLm).data.active) :
    ∃ (I Z : LowGate) (U : ℕ → LowGate),
      KickBoards.j5SemiclassicalK P σ p inst m mode =
        sf_rounds I Z (LowGate.H (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)) U
          (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) (regSize (sfRLm).x.active) ∧
      Z = LowGate.id ∧ (∃ q ∈ (sfRLm).data.active.qubits, I = LowGate.X q) ∧
      ∀ j, ∃ hj : (ofPolicyShaved P).GateWorkspaceOK
          (semiclassicalMultipliers inst.a inst.N
            (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) (regSize (sfRLm).x.active)
            (sfRLm).data (sfRLm).work (sfRLm).scratch (sfRLm).flag
            (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
            (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) j),
        U j = KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p (sfRLm) mode) 1
          (KickBoards.j5Classifier (sfRLm))
          (semiclassicalMultipliers inst.a inst.N
            (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) (regSize (sfRLm).x.active)
            (sfRLm).data (sfRLm).work (sfRLm).scratch (sfRLm).flag
            (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
            (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) j) hj := by
  classical
  set M := regSize (sfRLm).x.active with hM
  let c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m
  let mult : ℕ → Gate := semiclassicalMultipliers inst.a inst.N c M
    (sfRLm).data (sfRLm).work (sfRLm).scratch (sfRLm).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m)
  have hws0 := PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m (max M 1)
  have hmult : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (mult j) := by
    intro j
    have h1 := sf_readout_ws (ofPolicyShaved P) _ c (max M 1) hws0.2 (min j (max M 1 - 1)) (by omega)
    have e : mult j = semiclassicalMultipliers inst.a inst.N c (max M 1)
        (sfRLm).data (sfRLm).work (sfRLm).scratch (sfRLm).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) (min j (max M 1 - 1)) := by
      simp only [mult, semiclassicalMultipliers]
      have : M - 1 - j = max M 1 - 1 - min j (max M 1 - 1) := by omega
      rw [this]
    rw [e]; exact h1
  obtain ⟨q, qs, hq⟩ : ∃ q qs, (sfRLm).data.active.qubits = q :: qs := by
    have h0 : (sfRLm).data.active.qubits ≠ [] := by
      intro h
      have : regSize (sfRLm).data.active = 0 := by simp [regSize, Reg.width, h]
      omega
    exact List.exists_cons_of_ne_nil h0
  refine ⟨LowGate.X q, LowGate.id, fun j => KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p (sfRLm) mode) 1
    (KickBoards.j5Classifier (sfRLm)) (mult j) (hmult j), ?_, rfl, ⟨q, by rw [hq]; exact List.mem_cons_self, rfl⟩,
    fun j => ⟨hmult j, rfl⟩⟩
  unfold KickBoards.j5SemiclassicalK ReferenceAF.j5SemiclassicalGate orderFindingSemiclassical
  simp only [KickLower.lowerMK, sf_rounds]
  have hI : initY1 (sfRLm).data.active = Gate.X q := by simp [initY1, hq]
  have key : ∀ (G : Gate) (hG : G = Gate.X q) h, KickLower.lowerGateK P .bands (ofPolicyShaved P)
      (KickBoards.j5Run σ p (sfRLm) mode) 1 (KickBoards.j5Classifier (sfRLm)) G h = LowGate.X q := by
    intro G hG; subst hG; intro h; rfl
  refine congrArg₂ MLowGate.seq (congrArg MLowGate.unitary (key _ hI _)) ?_
  exact sf_lowerMK_rounds P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p (sfRLm) mode) 1
    (KickBoards.j5Classifier (sfRLm)) mult c hmult M _

/-! ## N12: the walk of the rounds -/

theorem sf_H_walk (m : NegationMethod) (c : ℕ) (L : Finset ℕ) (hc : c ∈ L) : sf_LWEq m (LowGate.H c) L 0 :=
  sf_C2_N4c m (.H c) rfl L (by simpa [LowGate.usedQubits] using hc)

theorem sf_round_after (m : NegationMethod) (H : LowGate) (U : LowGate) (c j : ℕ) (L : Finset ℕ) (hc : c ∈ L)
    (hH : H = LowGate.H c) (hU : QubitCount.after U true L = L) :
    MLowGate.after (.seq (.unitary H) (.seq (.unitary U) (.seq (.ffPhase c j) (.seq (.unitary H) (.measureReset c))))) L
      = L := by
  have hHa : QubitCount.after H true L = L := by
    subst hH; exact (sf_H_walk m c L hc).2.1
  simp [MLowGate.after, hHa, hU, Finset.insert_eq_of_mem hc]

theorem sf_roundsAux_after (m : NegationMethod) (I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) (L : Finset ℕ) (hc : c ∈ L)
    (hZ : Z = LowGate.id) (hH : H = LowGate.H c) (hU : ∀ j, QubitCount.after (U j) true L = L) :
    ∀ r, MLowGate.after (sf_roundsAux H U c Z r) L = L
  | 0 => by simp [sf_roundsAux, MLowGate.after, hZ, QubitCount.after]
  | r + 1 => by
      simp only [sf_roundsAux, MLowGate.after]
      rw [sf_roundsAux_after m I Z H U c L hc hZ hH hU r]
      exact sf_round_after m H (U r) c r L hc hH (hU r)

/-- **C2-N12.** `r` rounds, each returning `L` and peaking `e` above it, with a live control and a `+0` preparation,
return `L` and peak `e` above it. -/
theorem sf_C2_N12 (m : NegationMethod) (I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) (L : Finset ℕ) (e r : ℕ)
    (hc : c ∈ L) (hZ : Z = LowGate.id) (hH : H = LowGate.H c) (hI : sf_LW m I L 0)
    (hU : ∀ j, sf_LW m (U j) L e) : sf_MW m (sf_rounds I Z H U c r) L e := by
  have hHw : sf_LWEq m H L 0 := by subst hH; exact sf_H_walk m c L hc
  have hUa : ∀ j, QubitCount.after (U j) true L = L := fun j => (hU j).2.1
  have key : ∀ r, MLowGate.peak (QubitCount.scratchFor m) (sf_roundsAux H U c Z r) L ≤ L.card + e := by
    intro r
    induction r with
    | zero =>
        subst hZ
        simp [sf_roundsAux, MLowGate.peak, QubitCount.peak]
    | succ k ih =>
        have hA := sf_roundsAux_after m I Z H U c L hc hZ hH hUa k
        have hp : MLowGate.peak (QubitCount.scratchFor m) (.seq (.unitary H) (.seq (.unitary (U k))
            (.seq (.ffPhase c k) (.seq (.unitary H) (.measureReset c))))) L ≤ L.card + e := by
          have h1 := hHw.2.2
          have h2 := (hU k).2.2
          have hHa := hHw.2.1
          have hmr : (insert c L).card = L.card := by rw [Finset.insert_eq_of_mem hc]
          have hff : QubitCount.peak (QubitCount.scratchFor m) (LowGate.Phase c 0) true L = L.card := by
            simp [QubitCount.peak, LowGate.usedQubits, hc]
          simp only [MLowGate.peak, MLowGate.after, hHa, hff, (hU k).2.1, Finset.insert_eq_of_mem hc]
          simp only [max_le_iff]
          omega
        simp only [sf_roundsAux, MLowGate.peak]
        rw [hA]
        exact max_le ih hp
  refine ⟨?_, ?_⟩
  · simp only [sf_rounds, MLowGate.after]
    rw [hI.2.1]
    exact sf_roundsAux_after m I Z H U c L hc hZ hH hUa r
  · simp only [sf_rounds, MLowGate.peak, MLowGate.after]
    rw [hI.2.1]
    exact max_le (hI.2.2.trans (by omega)) (key r)

/-- **C2-N12lb.** The peak of the circuit is at least the peak of any one round. -/
theorem sf_C2_N12lb (m : NegationMethod) (I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) (L : Finset ℕ) (r : ℕ)
    (hc : c ∈ L) (hZ : Z = LowGate.id) (hH : H = LowGate.H c) (hI : QubitCount.after I true L = L)
    (hU : ∀ j, QubitCount.after (U j) true L = L) (j0 : ℕ) (hj0 : j0 < r) :
    QubitCount.peak (QubitCount.scratchFor m) (U j0) true L ≤
      MLowGate.peak (QubitCount.scratchFor m) (sf_rounds I Z H U c r) L := by
  have hHa : QubitCount.after H true L = L := by
    subst hH; exact (sf_H_walk m c L hc).2.1
  have key : ∀ r, j0 < r → QubitCount.peak (QubitCount.scratchFor m) (U j0) true L ≤
      MLowGate.peak (QubitCount.scratchFor m) (sf_roundsAux H U c Z r) L := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ k ih =>
        intro h
        have hA := sf_roundsAux_after m I Z H U c L hc hZ hH hU k
        simp only [sf_roundsAux, MLowGate.peak]
        rw [hA]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
        · exact (ih h').trans (le_max_left _ _)
        · subst h'
          refine le_trans ?_ (le_max_right _ _)
          simp only [MLowGate.after, hHa]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
  simp only [sf_rounds, MLowGate.peak, MLowGate.after]
  rw [hI]
  exact (key r hj0).trans (le_max_right _ _)

/-! ## N13: the theorem -/

/-- **C2-N13 (the claim).** The kick-form quotient board peaks at `kickQ2048 W`; `LowStmt` is not needed (the peak
sees only wires), `SupportStmt` is used by N9 only. -/
theorem quotientSemiclassicalKickPeak2048_of (P : ShorLoweringPolicy) (_hLow : LowStmt) (hS : SupportStmt) :
    QuotientSemiclassicalKickPeak2048Stmt P := by
  intro hAdm hNeg d hd p hW4 hW64 inst F hN hOdd
  dsimp only
  intro hF
  obtain ⟨hσw, hσd, hσo, hany⟩ := sf_C2_N1 d hd
  obtain ⟨hcard, hMul, hx0, hd0, hwk, hfit, h4l, hlive, hfresh⟩ :=
    sf_C2_N3 P hAdm d hd p hW4 inst F hN hOdd hF
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    sf_C2_N11b P (profileScopes d) p inst _root_.Shor.Reference.m2048 .gadget hd0
  have hσd' : (∃ j, (profileScopes d) .qftData = some (.b2r j)) ∨ (profileScopes d) .qftData = none :=
    hσd.elim (fun h => Or.inl ⟨0, h⟩) Or.inr
  have hcL : sfC ∈ sfL0 := hMul.ctrl_mem
  have hidx : indexWidth 2347 = 12 := by decide
  have hwk' : (sfRL).work.active.qubits.length = 2347 := hwk
  -- W1 as gates (N9)
  have hw : sf_LWEq P.negation (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (sfL0) 14 := by
    have h9 := sf_C2_N9 hS P.negation inst.N F _ _ (sfRL).flag (sfL0) h4l hlive hfresh
    rw [hwk', hidx] at h9
    exact h9
  -- one round (N7c, N8, N10)
  have hrd : ∀ j, sf_LW P.negation (replace34 (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (U j))
        (sfL0) (max 14 p.W) ∧
      QubitCount.after (replace34 (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (U j)) true
        (sfL0) = sfL0 ∧
      (sfL0).card + max 14 p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
        (replace34 (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (U j)) true (sfL0) := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    have e := sf_C2_N7c P .bands (ofPolicyShaved P) (sfK) 1 (KickBoards.j5Classifier (sfRL)) _ _ _ _ _ _ _ _ _ hj
    have e2 := hUj.trans e
    rw [e2]
    obtain ⟨f1, f2, f5⟩ := sf_C2_N8 P hAdm (profileScopes d) p (sfRL) (ExtReg.ofReg Reg.empty) sfC (sfL0)
      ⟨0, hσw⟩ hσd' hσo hMul hfit _ _ _ _ hj.1 hj.2.1 hj.2.2.2.2
    have f1lb := sf_C2_N8lb P hAdm (profileScopes d) p (sfRL) (ExtReg.ofReg Reg.empty) sfC (sfL0)
      ⟨0, hσw⟩ hσd' hσo hMul hfit (by show 2 ≤ regSize (sfRL).work.active; omega) _ _ _ hj.1
    refine ⟨sf_LW_mono (sf_C2_N10 f1 f2 hw.toLW f5) (by omega), (sf_C2_N10 f1 f2 hw.toLW f5).2.1, ?_⟩
    have hwlb := hw.2.2
    rcases le_total 14 p.W with hle | hle
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ (sfL0) f1.2.1 f2.2.1 hw.2.1).1
      rw [max_eq_right hle]; exact f1lb
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ (sfL0) f1.2.1 f2.2.1 hw.2.1).2
      rw [max_eq_left hle]; exact le_of_eq hwlb.symm
  -- the circuit (N11a, N12, N12lb)
  have hqI : sf_LW P.negation I (sfL0) 0 := by
    rw [hI]
    have hqL : q ∈ sfL0 := hMul.data_active_live (by simp [regQubitSet, hq])
    have := sf_C2_N4c P.negation (LowGate.X q) rfl (sfL0) (by simpa [LowGate.usedQubits] using hqL)
    exact this.toLW
  have hup := sf_C2_N12 P.negation I Z _ (fun j => replace34 (w1Ref (ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC (sfL0) (max 14 p.W) (regSize (sfRL).x.active) hcL hZ rfl hqI (fun j => (hrd j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ (fun j => replace34 (w1Ref (ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC (sfL0) (regSize (sfRL).x.active) hcL hZ rfl hqI.2.1
    (fun j => (hrd j).2.1) 0 hx0
  have hkick : kickQ2048 p.W = (sfL0).card + max 14 p.W := by
    rw [hcard]; unfold kickQ2048; rw [hidx]; omega
  unfold quotientSemiclassicalK
  rw [hM, sf_C2_N11a, hkick]
  exact le_antisymm hup.2 (le_trans (hrd 0).2.2 hdn)

end Shor.AF.Quotient.PQ5

namespace Shor.AF.Quotient

/-- `thm:peak` (P-Q5, claim C2), conditional form as the run stated it. -/
theorem quotientSemiclassicalKickPeak2048_of (P : ShorLoweringPolicy) (hLow : LowStmt) (hS : SupportStmt) :
    QuotientSemiclassicalKickPeak2048Stmt P :=
  PQ5.quotientSemiclassicalKickPeak2048_of P hLow hS

/-- **The kick-form quotient board's peak at n = 2048 is `kickQ2048 W`** (P-Q5 C2, closed with P-Q1a and P-Q3). -/
theorem quotientSemiclassicalKickPeak2048 (P : ShorLoweringPolicy) : QuotientSemiclassicalKickPeak2048Stmt P :=
  PQ5.quotientSemiclassicalKickPeak2048_of P lowStmt supportStmt

/-- `lem:nv` (P-Q5): the two printed kick widths. -/
theorem kickQ2048_nonvacuity : kickQ2048 46 = 4490 ∧ kickQ2048 45 = 4488 := by
  unfold kickQ2048
  have : indexWidth 2347 = 12 := by decide
  rw [this]
  omega

end Shor.AF.Quotient
