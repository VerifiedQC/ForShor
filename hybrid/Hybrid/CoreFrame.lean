import Hybrid.PolicyPeak
import Hybrid.PolicyRootSupport
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach

/-!
# The frame lemma for ForShor's qubit walk

ForShor's live-set walk (`QubitCount.after`, `QubitCount.peak`, `QubitCount.WellFormed`,
`QubitCount/Statement.lean`, `QubitCount/Proofs/Walk.lean`) is local: qubits that are live but
that the circuit never reaches are carried along unchanged and add their number to the peak.

* `QubitCount.frame_walk`: for every `LowGate g`, direction `d` and live set `L`, a frame `F`
  disjoint from `L` and from `QubitCount.reach g` gives
  `after g d (L ∪ F) = after g d L ∪ F`, `peak anc g d (L ∪ F) = peak anc g d L + |F|`, and
  `WellFormed g d L → WellFormed g d (L ∪ F)`.
* `WalkFact.frame` / `WalkFact.of_superset`: a walk fact from a base `B` (return to `B`, peak
  `|B| + e`, well formed, both directions) holds from every live set `L ⊇ B` whose qubits outside
  `B` are not reached by the circuit, with the same term `e`.

The premise is stated with ForShor's `QubitCount.reach` (every qubit the walk can make live,
deallocation bits included). `LowGate.usedQubits` is **not** enough in general: it omits the bits
of a `zeroDealloc`, which the backward walk (an adjoint) activates; e.g.
`†(zeroDealloc r 1) ;; zeroDealloc r 1` is a walk fact from any `B` disjoint from `r.newBits 1`,
uses no qubit, and fails the frame property for `F = r.newBits 1`. ForShor's `LowGate.ownedFoot`
(`reach ⊆ ownedFoot`, `Readout/Proofs/LowFootprintReach.lean`) is the support notion that covers
both; the second half of this file bounds `ownedFoot` for the components of the policy core.

## `ownedFoot` of the policy-core components

`MiddleOwnedFootIn S middle` (every middle call's `ownedFoot` inside its operands and `S`) is the
`ownedFoot` analogue of `MiddleFootprintIn` (`Hybrid/PolicyRootSupport.lean`); the Fourier
constructions, Step 3, the streamed comparator, the policy roots and the Step 1/2/5 shells are
re-proved with `ownedFoot` in place of `usedQubits`, with the same bounds. The policy middle has
it for `S = pl.wires` (`policyMiddle_ownedFootIn`, via ForShor's `lowerGateRec_ownedFoot`).
-/

namespace Shor
namespace QubitCount

/-! ## The frame lemma for the walk -/

private theorem union_union_comm (A B F : Finset ℕ) : A ∪ F ∪ B = A ∪ B ∪ F := by
  rw [Finset.union_right_comm]

/-- **Frame lemma.** Live qubits the circuit never reaches are carried along: the after-set gains
them, the peak gains their number, and well-formedness is kept. -/
theorem frame_walk (anc : LowGate → ℕ) :
    ∀ (g : LowGate) (d : Bool) {L F : Finset ℕ}, _root_.Disjoint F L →
      _root_.Disjoint F (reach g) →
      after g d (L ∪ F) = after g d L ∪ F ∧
      peak anc g d (L ∪ F) = peak anc g d L + F.card ∧
      (WellFormed g d L → WellFormed g d (L ∪ F)) := by
  intro g
  induction g with
  | id =>
      intro d L F hL _
      simp only [after, peak, WellFormed, implies_true, and_true, true_and]
      exact Finset.card_union_of_disjoint hL.symm
  | seq U V ihU ihV =>
      intro d L F hL hR
      have hRU : _root_.Disjoint F (reach U) := Finset.disjoint_of_subset_right
        (by simp [reach]) hR
      have hRV : _root_.Disjoint F (reach V) := Finset.disjoint_of_subset_right
        (by simp [reach]) hR
      cases d
      · obtain ⟨aV, pV, wV⟩ := ihV false hL hRV
        have hL' : _root_.Disjoint F (after V false L) := by
          refine Finset.disjoint_of_subset_right (after_subset_and_peak_le V false L).1 ?_
          exact Finset.disjoint_union_right.mpr ⟨hL, hRV⟩
        obtain ⟨aU, pU, wU⟩ := ihU false hL' hRU
        refine ⟨?_, ?_, ?_⟩
        · show after U false (after V false (L ∪ F)) = after U false (after V false L) ∪ F
          rw [aV, aU]
        · show max (peak anc V false (L ∪ F)) (peak anc U false (after V false (L ∪ F))) =
            max (peak anc V false L) (peak anc U false (after V false L)) + F.card
          rw [aV, pV, pU, max_add_add_right]
        · rintro ⟨h1, h2⟩
          exact ⟨wV h1, by rw [aV]; exact wU h2⟩
      · obtain ⟨aU, pU, wU⟩ := ihU true hL hRU
        have hL' : _root_.Disjoint F (after U true L) := by
          refine Finset.disjoint_of_subset_right (after_subset_and_peak_le U true L).1 ?_
          exact Finset.disjoint_union_right.mpr ⟨hL, hRU⟩
        obtain ⟨aV, pV, wV⟩ := ihV true hL' hRV
        refine ⟨?_, ?_, ?_⟩
        · show after V true (after U true (L ∪ F)) = after V true (after U true L) ∪ F
          rw [aU, aV]
        · show max (peak anc U true (L ∪ F)) (peak anc V true (after U true (L ∪ F))) =
            max (peak anc U true L) (peak anc V true (after U true L)) + F.card
          rw [aU, pU, pV, max_add_add_right]
        · rintro ⟨h1, h2⟩
          exact ⟨wU h1, by rw [aU]; exact wV h2⟩
  | adj U ih =>
      intro d L F hL hR
      exact ih (!d) hL hR
  | H _ | X _ | Phase _ _ | CNOT _ _ | Toffoli _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _
  | AddScaled _ _ _ _ | RadixReverse _ _ =>
      intro d L F hL hR
      simp only [reach] at hR
      have hd : _root_.Disjoint F (L ∪ _) := Finset.disjoint_union_right.mpr ⟨hL, hR⟩
      refine ⟨union_union_comm _ _ _, ?_, ?_⟩
      · simp only [peak]
        rw [union_union_comm, Finset.card_union_of_disjoint hd.symm]
        omega
      · simp only [WellFormed]
        exact fun h => h.trans Finset.subset_union_left
  | zeroExtend r n | signExtend r n | zeroDealloc r n | signDealloc r n =>
      intro d L F hL hR
      simp only [reach] at hR
      have hmove : ∀ d' : Bool, move d' (allocBits r n) (L ∪ F) =
          move d' (allocBits r n) L ∪ F := by
        intro d'
        cases d'
        · simp only [move_false]
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hR]
        · simp only [move_true]
          exact union_union_comm _ _ _
      have hcard : ∀ d' : Bool, (move d' (allocBits r n) L ∪ F).card =
          (move d' (allocBits r n) L).card + F.card := by
        intro d'
        refine Finset.card_union_of_disjoint ?_
        refine Finset.disjoint_of_subset_left (move_subset d' _ L) ?_
        exact (Finset.disjoint_union_right.mpr ⟨hL, hR⟩).symm
      have hok : ∀ d' : Bool, MoveOK d' (allocBits r n) L →
          MoveOK d' (allocBits r n) (L ∪ F) := by
        intro d' h
        cases d'
        · simp only [moveOK_false] at h ⊢
          exact h.trans Finset.subset_union_left
        · simp only [moveOK_true] at h ⊢
          exact Finset.disjoint_union_right.mpr ⟨h, hR.symm⟩
      have hLF : (L ∪ F).card = L.card + F.card := Finset.card_union_of_disjoint hL.symm
      first
        | exact ⟨hmove d, by simp only [peak]; rw [hmove, hcard, hLF, max_add_add_right],
            hok d⟩
        | exact ⟨hmove (!d), by simp only [peak]; rw [hmove, hcard, hLF, max_add_add_right],
            hok (!d)⟩

end QubitCount
end Shor

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

namespace WalkFact

variable {anc : LowGate → ℕ}

/-- **Frame for walk facts.** A walk fact from `B` holds from `B ∪ F`, with the same term, when
`F` is disjoint from `B` and from every qubit the circuit reaches. -/
theorem frame {B F : Finset ℕ} {g : LowGate} {e : ℕ} (h : WalkFact anc B g e)
    (hB : _root_.Disjoint F B) (hR : _root_.Disjoint F (reach g)) :
    WalkFact anc (B ∪ F) g e := by
  intro d
  obtain ⟨a, p, w⟩ := h d
  obtain ⟨a', p', w'⟩ := frame_walk anc g d hB hR
  refine ⟨by rw [a', a], ?_, w' w⟩
  rw [p', p, Finset.card_union_of_disjoint hB.symm]
  omega

/-- **Walk facts from a larger live set** (the frame lemma). From any live set `L ⊇ B` whose qubits
outside `B` are not reached by `g`, `g` returns to `L` and peaks at `|L| + e`, in both directions,
well formed. -/
theorem of_superset {B L : Finset ℕ} {g : LowGate} {e : ℕ} (h : WalkFact anc B g e)
    (hBL : B ⊆ L) (hR : _root_.Disjoint (L \ B) (reach g)) : WalkFact anc L g e := by
  have hL : B ∪ (L \ B) = L := Finset.union_sdiff_of_subset hBL
  rw [← hL]
  exact h.frame Finset.sdiff_disjoint hR

/-- The same with the premise on a support bound `reach g ⊆ S`: the live qubits outside `B` avoid
`S`. -/
theorem of_superset_of_reach {B L S : Finset ℕ} {g : LowGate} {e : ℕ} (h : WalkFact anc B g e)
    (hBL : B ⊆ L) (hS : reach g ⊆ S) (hLS : ∀ q ∈ L, q ∈ S → q ∈ B) : WalkFact anc L g e := by
  refine h.of_superset hBL (Finset.disjoint_left.mpr fun q hq hr => ?_)
  rw [Finset.mem_sdiff] at hq
  exact hq.2 (hLS q hq.1 (hS hr))

end WalkFact

/-! ## `ownedFoot` of the policy-core components -/

/-- Every call of `middle` has its `ownedFoot` (hence its walk reach) in its two operands and the
fixed wires `S`. -/
def MiddleOwnedFootIn (S : Finset ℕ) (middle : Middle) : Prop :=
  ∀ x z θ, (middle x z θ).ownedFoot ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ S

private theorem mem_ext_owned {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) {p : ℕ} :
    (p ∈ ws.xExt.ownedQubits → p ∈ x.qubits ∨ p ∈ ws.xReserve.qubits) ∧
    (p ∈ ws.zExt.ownedQubits → p ∈ z.qubits ∨ p ∈ ws.zReserve.qubits) :=
  ⟨fun h => by simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using h,
   fun h => by simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using h⟩

/-- The policy middle's `ownedFoot` lies in its operands and the two pools. -/
theorem policyMiddle_ownedFootIn (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (pl : PolicyPools) :
    MiddleOwnedFootIn pl.wires (policyMiddle Lw pl) := by
  intro x z θ p hp
  by_cases h : PoolFit Lw pl x z
  · rw [policyMiddle_of_fit Lw pl h] at hp
    have hx : ∀ p, p ∈ h.workspace.xExt.ownedQubits → p ∈ x.qubits ∨ p ∈ pl.X.qubits :=
      fun p hp => (mem_ext_owned h.workspace (p := p)).1 hp
    have hz : ∀ p, p ∈ h.workspace.zExt.ownedQubits → p ∈ z.qubits ∨ p ∈ pl.Z.qubits :=
      fun p hp => (mem_ext_owned h.workspace (p := p)).2 hp
    have hgx : p ∈ extRegGrowQubits h.workspace.xExt 1 → p ∈ x.qubits ∨ p ∈ pl.X.qubits :=
      fun hh => hx p (Readout.mem_owned_of_grow' hh)
    have hgz : p ∈ extRegGrowQubits h.workspace.zExt 1 → p ∈ z.qubits ∨ p ∈ pl.Z.qubits :=
      fun hh => hz p (Readout.mem_owned_of_grow' hh)
    unfold policyProduct at hp
    change p ∈ (LowGate.zeroExtend h.workspace.xExt 1 ;; LowGate.zeroExtend h.workspace.zExt 1 ;;
      Lw.lowerSignedPhaseProd θ (h.workspace.xExt.grow 1) (h.workspace.zExt.grow 1) ;;
      LowGate.zeroDealloc h.workspace.zExt 1 ;; LowGate.zeroDealloc h.workspace.xExt 1).ownedFoot at hp
    simp only [LowGate.ownedFoot, Finset.mem_union] at hp
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires]
    rcases hp with h1 | h1 | h1 | h1 | h1
    · have := hgx h1; tauto
    · have := hgz h1; tauto
    · have h' := F.footprint.owned θ _ _ h.workspaceOK p h1
      simp only [Gate.qubitSupport, Set.mem_ofPred_eq, Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h'
      · have := hx p h'; tauto
      · have := hz p h'; tauto
    · have := hgz h1; tauto
    · have := hgx h1; tauto
  · rw [policyMiddle_of_not_fit Lw pl h] at hp
    simp [LowGate.ownedFoot] at hp

section Fourier
variable {S : Finset ℕ}

theorem scaledCT_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (a : ℤ) (r : Reg) : (scaledCT middle a r).ownedFoot ⊆ r.qubits.toFinset ∪ S := by
  rw [scaledCT]
  split
  · simp [LowGate.ownedFoot]
  split
  · simp only [LowGate.ownedFoot, Finset.singleton_subset_iff, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (List.get_mem _ _)
  next hn0 hn1 =>
    simp only [LowGate.ownedFoot, Finset.union_subset_iff]
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    refine ⟨(scaledCT_ownedFoot_in middle hm a (rightReg r)).trans
        (Finset.union_subset_union hr subset_rfl),
      (hm _ _ _).trans (Finset.union_subset_union (Finset.union_subset hl hr) subset_rfl),
      (scaledCT_ownedFoot_in middle hm a (leftReg r)).trans
        (Finset.union_subset_union hl subset_rfl), ?_⟩
    exact Finset.subset_union_left
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

theorem fourierMul_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (a : ℤ) (r : Reg) : (fourierMul middle a r).ownedFoot ⊆ r.qubits.toFinset ∪ S := by
  simp only [fourierMul, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨scaledCT_ownedFoot_in middle hm a r, scaledCT_ownedFoot_in middle hm 1 r⟩

theorem splitTransferWithHigh_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (a : ℤ) (x high z : Reg) :
    (splitTransferWithHigh middle a x high z).ownedFoot ⊆
      x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset ∪ S := by
  let T := x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset ∪ S
  have hx : x.qubits.toFinset ∪ S ⊆ T := by
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hz : z.qubits.toFinset ∪ S ⊆ T := by
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hxz (θ) : (middle x z θ).ownedFoot ⊆ T := by
    refine (hm x z θ).trans ?_
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hhz (θ) : (middle high z θ).ownedFoot ⊆ T := by
    refine (hm high z θ).trans ?_
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  unfold splitTransferWithHigh
  split <;> simp only [splitTransfer, splitTransferRegion, splitActions, LowGate.ownedFoot,
    Finset.union_subset_iff]
  · exact ⟨(scaledCT_ownedFoot_in middle hm 1 z).trans hz, hxz _,
      (fourierMul_ownedFoot_in middle hm a x).trans hx, hxz _,
      (scaledCT_ownedFoot_in middle hm 1 z).trans hz⟩
  · exact ⟨(scaledCT_ownedFoot_in middle hm 1 z).trans hz, ⟨hhz _, hxz _⟩,
      (fourierMul_ownedFoot_in middle hm a x).trans hx, hxz _,
      (scaledCT_ownedFoot_in middle hm 1 z).trans hz⟩

theorem gradientWires_ownedFoot (w : List Nat) (rate : ℚ) :
    (gradientWires w rate).ownedFoot ⊆ w.toFinset := by
  induction w generalizing rate with
  | nil => simp [gradientWires, LowGate.ownedFoot]
  | cons q qs ih =>
    simp only [gradientWires, LowGate.ownedFoot, List.toFinset_cons, Finset.union_subset_iff]
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
      (ih (2*rate)).trans (Finset.subset_insert _ _)⟩

theorem phaseGradient_ownedFoot (r : Reg) (c : ℤ) :
    (phaseGradient r c).ownedFoot ⊆ r.qubits.toFinset :=
  gradientWires_ownedFoot _ _

private theorem hadamards_ownedFoot_aux (qs : List Nat) (acc : LowGate) (T : Finset Nat)
    (hq : qs.toFinset ⊆ T) (ha : acc.ownedFoot ⊆ T) :
    (qs.foldl (fun l q => LowGate.H q ;; l) acc).ownedFoot ⊆ T := by
  induction qs generalizing acc with
  | nil => exact ha
  | cons q qs ih =>
    apply ih _ (fun a ha => hq (by simp [List.mem_toFinset.mp ha]))
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hq (by simp))) ha

theorem hadamards_ownedFoot (qs : List Nat) :
    (retainedHadamards qs).ownedFoot ⊆ qs.toFinset :=
  hadamards_ownedFoot_aux qs .id qs.toFinset (fun _ h => h) (by simp [LowGate.ownedFoot])

theorem constantTranslation_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (r : Reg) (c : ℤ) :
    (constantTranslation middle r c).ownedFoot ⊆ r.qubits.toFinset ∪ S := by
  simp only [constantTranslation, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨scaledCT_ownedFoot_in middle hm 1 r,
    (phaseGradient_ownedFoot r c).trans Finset.subset_union_left,
    scaledCT_ownedFoot_in middle hm 1 r⟩

theorem scaledTranslation_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (a : ℤ) (source accum : Reg) :
    (scaledTranslation middle a source accum).ownedFoot ⊆
      source.qubits.toFinset ∪ accum.qubits.toFinset ∪ S := by
  have hz : accum.qubits.toFinset ∪ S ⊆ source.qubits.toFinset ∪ accum.qubits.toFinset ∪ S :=
    Finset.union_subset_union Finset.subset_union_right subset_rfl
  simp only [scaledTranslation, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨(scaledCT_ownedFoot_in middle hm 1 accum).trans hz, hm _ _ _,
    (scaledCT_ownedFoot_in middle hm 1 accum).trans hz⟩

theorem step3_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag) (N : Nat) :
    (Step3.step3 middle layout N).ownedFoot ⊆ (data.qubits ++ [helper, flag]).toFinset ∪ S := by
  let T := (data.qubits ++ [helper, flag]).toFinset ∪ S
  have hw : (Step3.wide layout).qubits.toFinset ∪ S ⊆ T := by
    refine Finset.union_subset_union ?_ subset_rfl
    simp [Step3.wide, Reg.append, qubitReg, Reg.singleton]
  have hf : flag ∈ T := by simp [T]
  have hh : helper ∈ T := by simp [T]
  have ht : (scaledTranslation middle (-(N : ℤ)) (qubitReg flag) data).ownedFoot ⊆ T := by
    apply (scaledTranslation_ownedFoot_in middle hm _ _ _).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, qubitReg, Reg.singleton,
      List.mem_singleton] at hq
    simp only [T, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  simp only [Step3.step3, Step3.comparison, computeCopyUncompute, LowGate.ownedFoot,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨⟨⟨⟨hh,hf⟩, (constantTranslation_ownedFoot_in middle hm _ _).trans hw,
    ⟨hh,hf⟩, (constantTranslation_ownedFoot_in middle hm _ _).trans hw⟩,hf⟩,ht⟩

/-- `ownedFoot` of the streamed comparator (Step 4): the bound of
`streamedComparator_support_in`. -/
theorem streamedComparator_ownedFoot_in (middle : Middle) (hm : MiddleOwnedFootIn S middle)
    (l : Layout) (M : ℕ) :
    (streamedComparator middle l M).ownedFoot ⊆
      l.lowWork.qubits.toFinset ∪ l.highWork.qubits.toFinset ∪ l.accum.qubits.toFinset ∪
        {l.top, l.helper, l.flag} ∪ S := by
  let T := l.lowWork.qubits.toFinset ∪ l.highWork.qubits.toFinset ∪ l.accum.qubits.toFinset ∪
    {l.top, l.helper, l.flag} ∪ S
  have hc : (maskedCopy l).ownedFoot ⊆ T := by
    intro q hq
    simp only [maskedCopy, LowGate.ownedFoot, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hq
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb : (streamBody middle l M).ownedFoot ⊆ T := by
    refine (splitTransferWithHigh_ownedFoot_in middle hm _ _ _ _).trans ?_
    intro q hq
    simp only [Finset.mem_union] at hq
    simp only [T, Finset.mem_union]
    tauto
  simp only [streamedComparator, computeCopyUncompute, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨hc, hb, hc, hb⟩

end Fourier

/-! ### Policy roots and the Step 1/2/5 shells -/

namespace PolicyRoot
variable {Lw : PhaseProductLowerer} {x z : Reg} {ctrl : Option Nat} {φ : Angle} {pl : PolicyPools}

private theorem xExt_owned' (r : PolicyRoot Lw x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.xExt.ownedQubits) : p ∈ x.qubits ∨ p ∈ pl.X.qubits := by
  rw [← r.xReserve_eq]
  simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using h

private theorem zExt_owned' (r : PolicyRoot Lw x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.zExt.ownedQubits) : p ∈ z.qubits ∨ p ∈ pl.Z.qubits := by
  rw [← r.zReserve_eq]
  simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using h

/-- **`ownedFoot` of a policy root**: the bound of `PolicyRoot.circuit_footprint`. -/
theorem circuit_ownedFoot (F : PhaseProductLowerer.Facts Lw) (r : PolicyRoot Lw x z ctrl φ pl) :
    r.circuit.ownedFoot ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪
      pl.Z.qubits.toFinset ∪ ctrl.toFinset := by
  intro p hp
  have hx := r.xExt_owned'
  have hz := r.zExt_owned'
  have hgx : p ∈ extRegGrowQubits r.ws.xExt 1 → p ∈ x.qubits ∨ p ∈ pl.X.qubits :=
    fun h => hx p (Readout.mem_owned_of_grow' h)
  have hgz : p ∈ extRegGrowQubits r.ws.zExt 1 → p ∈ z.qubits ∨ p ∈ pl.Z.qubits :=
    fun h => hz p (Readout.mem_owned_of_grow' h)
  simp only [Finset.mem_union, List.mem_toFinset]
  cases ctrl with
  | none =>
    have hok := (gateWorkspaceOK_uncontrolled_iff Lw φ r.ws).mp r.hws
    rw [circuit_none] at hp
    simp only [LowGate.ownedFoot, Finset.mem_union] at hp
    rcases hp with h | h | h | h | h
    · have := hgx h; tauto
    · have := hgz h; tauto
    · have h' := F.footprint.owned φ _ _ hok p h
      simp only [Gate.qubitSupport, Set.mem_ofPred_eq, Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h'
      · have := hx p h'; tauto
      · have := hz p h'; tauto
    · have := hgz h; tauto
    · have := hgx h; tauto
  | some c =>
    have hok := (gateWorkspaceOK_controlled_iff Lw c φ r.ws).mp r.hws
    rw [circuit_some] at hp
    simp only [LowGate.ownedFoot, Finset.mem_union] at hp
    simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq]
    rcases hp with h | h | h | h | h
    · have := hgx h; tauto
    · have := hgz h; tauto
    · have h' := F.footprint.cowned c φ _ _ hok p h
      simp only [Gate.qubitSupport, Set.mem_ofPred_eq, Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h' | h'
      · exact Or.inr h'.symm
      · have := hx p h'; tauto
      · have := hz p h'; tauto
    · have := hgz h; tauto
    · have := hgx h; tauto

end PolicyRoot

section StepFoot
variable {Lw : PhaseProductLowerer} {pl : PolicyPools}

theorem policyLoad_ownedFoot_of (F : PhaseProductLowerer.Facts Lw) {x z : Reg} {c : ℕ} {φ : Angle} (middle : Middle)
    (hm : MiddleOwnedFootIn pl.wires middle) (r : PolicyRoot Lw x z (some c) φ pl) :
    (policyLoad middle r).ownedFoot ⊆
      x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.wires ∪ {c} := by
  have hH := hadamards_ownedFoot z.qubits
  have hT := scaledCT_ownedFoot_in middle hm 1 z
  have hr := r.circuit_ownedFoot F
  intro q hq
  simp only [policyLoad, LowGate.ownedFoot, Finset.mem_union] at hq
  simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, PolicyPools.mem_wires]
  rcases hq with h | h | h
  · have := List.mem_toFinset.mp (hH h); tauto
  · have := hr h
    simp only [Finset.mem_union, List.mem_toFinset, Option.mem_toFinset, Option.mem_def,
      Option.some.injEq] at this
    rcases this with (((h | h) | h) | h) | h
    · tauto
    · tauto
    · tauto
    · tauto
    · exact Or.inr h.symm
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto

theorem policyStep1_ownedFoot (F : PhaseProductLowerer.Facts Lw) (c N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw data.active work.active (some ctrl) (step1Coefficient c N) pl) :
    (policyStep1 (policyMiddle Lw pl) c N ctrl data work hw r).ownedFoot ⊆
      data.active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyLoad_ownedFoot_of F _ (policyMiddle_ownedFootIn Lw F pl) r

theorem policyStep2_ownedFoot (F : PhaseProductLowerer.Facts Lw) (N : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw work.active (data.grow 1).active none (step2Coefficient N data work) pl) :
    (policyStep2 (policyMiddle Lw pl) N data work hw r).ownedFoot ⊆
      work.active.qubits.toFinset ∪ (data.grow 1).active.qubits.toFinset ∪ pl.wires := by
  have hT := scaledCT_ownedFoot_in _ (policyMiddle_ownedFootIn Lw F pl) 1 (data.grow 1).active
  have hr := r.circuit_ownedFoot F
  intro q hq
  simp only [policyStep2, LowGate.ownedFoot, Finset.mem_union] at hq
  simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires]
  rcases hq with h | h | h
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto
  · have := hr h
    simp only [Finset.mem_union, List.mem_toFinset, Option.toFinset_none,
      Finset.notMem_empty, or_false] at this
    tauto
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto

theorem policyStep5_ownedFoot (F : PhaseProductLowerer.Facts Lw) (k5 N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl) :
    (policyStep5 (policyMiddle Lw pl) k5 N ctrl data work hw r).ownedFoot ⊆
      (data.grow 1).active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyLoad_ownedFoot_of F _ (policyMiddle_ownedFootIn Lw F pl) r

end StepFoot

#print axioms Shor.QubitCount.frame_walk
#print axioms WalkFact.frame
#print axioms WalkFact.of_superset
#print axioms WalkFact.of_superset_of_reach
#print axioms policyMiddle_ownedFootIn
#print axioms step3_ownedFoot_in
#print axioms streamedComparator_ownedFoot_in
#print axioms PolicyRoot.circuit_ownedFoot
#print axioms policyStep1_ownedFoot
#print axioms policyStep2_ownedFoot
#print axioms policyStep5_ownedFoot

end Hybrid
