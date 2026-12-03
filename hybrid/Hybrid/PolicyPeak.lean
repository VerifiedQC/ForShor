import Hybrid.PolicyRoot
import Hybrid.PolicyMiddle
import Hybrid.Construction
import Hybrid.Step3
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Blocks

/-!
# Peak walks of the policy core's components (adapter lemma 11)

ForShor's qubit-count model (`QubitCount.after`, `QubitCount.peak`, `QubitCount.WellFormed`,
`LowGate.peakQubitsFor`, `QubitCount/Statement.lean`) applied to the components of the
policy-taking hybrid core `hybridCoreWith`.

`WalkFact anc L g e`: walked from the live set `L` in **either** direction, `g` returns to `L`,
peaks at exactly `L.card + e` (scratch charged by `anc`) and is well formed. It is ForShor's
`SFact … L L (L.card + e)` (`QubitCount/Proofs/Blocks.lean`) stated directly on a `LowGate`, for
both directions at once, so that sequencing (`WalkFact.seq`, the peak is the `max` of the
terms) and adjoints (`WalkFact.adj`) compose without side conditions.

Every fact is an equality. The premises are the ones of ForShor's own block facts: the operands
are live, both pools are disjoint from the live set (they are the policy's clean workspace), every
single-qubit control and helper the skeleton touches is live, and the policy fits the pools at every
executed product (`PoolFit`, `CTSplitsFit`; under `CorePools` these are the core's `CoreSitesFit`).

* policy products (`policyProduct_fact`, `policyMiddle_fact`): term `2 + pp(|x|+1, |z|+1)`, with
  `pp = F.peak.need`, via ForShor's `wrap_walk` and `plan_walk`;
* policy roots (`PolicyRoot.circuit_fact`, controlled and uncontrolled): the same term, via
  `wrap_walk` and `signedPhaseProductPeak` / `cSignedPhaseProductPeak`;
* `scaledCT (policyMiddle Lw pl) a r` for **every** `a : ℤ` and its adjoint (`scaledCT_fact`): term
  `qftPeakL F (regSize r)`, the peak of ForShor's own lowered QFT (`qftPeak_claim`);
* the shapes `fourierTranslate_fact`, `computeCopyUncompute_fact`, `splitActions_fact`, and the
  Fourier skeletons (`fourierMul_fact`, `constantTranslation_fact`, `scaledTranslation_fact`,
  `splitTransfer_fact`, `splitTransferRegion_fact`, `streamBody_fact`, `streamedComparator_fact`,
  `Step3.comparison_fact`, `Step3.step3_fact`) and the Step 1/2/5 shells (`policyLoad_fact`,
  `policyStep1_fact`, `policyStep2_fact`, `policyStep5_fact`).

The skeleton's own gates (`H`, `X`, `Phase`, `CNOT`, `Toffoli`, `RadixReverse`) charge no
scratch and move no qubits, so they only need their qubits live and contribute `0`.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Walk facts -/

/-- Walked from `L` in either direction, `g` returns to `L`, peaks at `L.card + e` with scratch
charge `anc`, and is well formed. -/
def WalkFact (anc : LowGate → ℕ) (L : Finset ℕ) (g : LowGate) (e : ℕ) : Prop :=
  ∀ d : Bool, after g d L = L ∧ peak anc g d L = L.card + e ∧ WellFormed g d L

namespace WalkFact

variable {anc : LowGate → ℕ} {L : Finset ℕ}

/-- A forward walk that returns to its start set is a walk fact: ForShor's `reverse` gives the
backward walk with the same peak. -/
theorem of_forward {g : LowGate} {e : ℕ} (ha : after g true L = L)
    (hp : peak anc g true L = L.card + e) (hw : WellFormed g true L) : WalkFact anc L g e := by
  intro d
  cases d
  · obtain ⟨w, a, p⟩ := QubitCount.reverse anc g true L hw
    rw [ha] at w a p
    exact ⟨a, p.trans hp, w⟩
  · exact ⟨ha, hp, hw⟩

theorem congr {g : LowGate} {a b : ℕ} (h : WalkFact anc L g a) (e : a = b) :
    WalkFact anc L g b := e ▸ h

theorem id : WalkFact anc L .id 0 := by
  intro d
  cases d <;> simp [after, peak, WellFormed]

theorem seq {U V : LowGate} {a b : ℕ} (hU : WalkFact anc L U a) (hV : WalkFact anc L V b) :
    WalkFact anc L (U ;; V) (max a b) := by
  intro d
  cases d
  · obtain ⟨aV, pV, wV⟩ := hV false
    obtain ⟨aU, pU, wU⟩ := hU false
    refine ⟨?_, ?_, ?_⟩
    · show after U false (after V false L) = L
      rw [aV, aU]
    · show max (peak anc V false L) (peak anc U false (after V false L)) = _
      rw [aV, pV, pU, max_comm, max_add_add_left]
    · exact ⟨wV, by rw [aV]; exact wU⟩
  · obtain ⟨aU, pU, wU⟩ := hU true
    obtain ⟨aV, pV, wV⟩ := hV true
    refine ⟨?_, ?_, ?_⟩
    · show after V true (after U true L) = L
      rw [aU, aV]
    · show max (peak anc U true L) (peak anc V true (after U true L)) = _
      rw [aU, pU, pV, max_add_add_left]
    · exact ⟨wU, by rw [aU]; exact wV⟩

theorem adj {U : LowGate} {a : ℕ} (h : WalkFact anc L U a) : WalkFact anc L (†U) a :=
  fun d => h (!d)

/-- A circuit that acts on live qubits only and charges no scratch. -/
theorem touch {g : LowGate} (h : TouchIn L g) (hq : tmax anc g = 0) : WalkFact anc L g 0 := by
  intro d
  obtain ⟨a, p, w⟩ := QubitCount.touch_walk_anc anc L g h d
  exact ⟨a, by rw [p, hq], w⟩

/-! ### The skeleton's primitives -/

variable (m : NegationMethod)

theorem H {q : ℕ} (hq : q ∈ L) : WalkFact (scratchFor m) L (.H q) 0 :=
  touch (show ({q} : Finset ℕ) ⊆ L by simpa using hq) rfl

theorem X {q : ℕ} (hq : q ∈ L) : WalkFact (scratchFor m) L (.X q) 0 :=
  touch (show ({q} : Finset ℕ) ⊆ L by simpa using hq) rfl

theorem Phase {q : ℕ} (θ : Angle) (hq : q ∈ L) : WalkFact (scratchFor m) L (.Phase q θ) 0 :=
  touch (show ({q} : Finset ℕ) ⊆ L by simpa using hq) rfl

theorem CNOT {c t : ℕ} (hc : c ∈ L) (ht : t ∈ L) : WalkFact (scratchFor m) L (.CNOT c t) 0 :=
  touch (show ({c, t} : Finset ℕ) ⊆ L by simp [Finset.insert_subset_iff, hc, ht]) rfl

theorem Toffoli {a b t : ℕ} (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) :
    WalkFact (scratchFor m) L (.Toffoli a b t) 0 :=
  touch (show ({a, b, t} : Finset ℕ) ⊆ L by simp [Finset.insert_subset_iff, ha, hb, ht]) rfl

theorem RadixReverse {r : Reg} (k : ℕ) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor m) L (.RadixReverse r k) 0 :=
  touch hr rfl

end WalkFact

/-! ## Hadamard layers and phase gradients -/

section Skeleton

variable (m : NegationMethod) {L : Finset ℕ}

private theorem foldH_fact :
    ∀ (l : List ℕ) (acc : LowGate), (∀ q ∈ l, q ∈ L) → WalkFact (scratchFor m) L acc 0 →
      WalkFact (scratchFor m) L (l.foldl (fun acc q => LowGate.H q ;; acc) acc) 0
  | [], _, _, h => h
  | q :: l, _, hl, h =>
      foldH_fact l _ (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
        ((WalkFact.seq (WalkFact.H m (hl q List.mem_cons_self)) h).congr (max_self 0))

theorem retainedHadamards_fact {l : List ℕ} (hl : ∀ q ∈ l, q ∈ L) :
    WalkFact (scratchFor m) L (retainedHadamards l) 0 :=
  foldH_fact m l _ hl WalkFact.id

private theorem gradientWires_fact :
    ∀ (l : List ℕ) (rate : ℚ), (∀ q ∈ l, q ∈ L) →
      WalkFact (scratchFor m) L (gradientWires l rate) 0
  | [], _, _ => by simpa only [gradientWires] using WalkFact.id
  | q :: l, rate, hl => by
      simp only [gradientWires]
      exact (WalkFact.seq (WalkFact.Phase m _ (hl q List.mem_cons_self))
        (gradientWires_fact l _ fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))).congr
        (max_self 0)

theorem phaseGradient_fact {r : Reg} (c : ℤ) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor m) L (phaseGradient r c) 0 :=
  gradientWires_fact m r.qubits _ fun _ hq => hr (QubitCount.mem_regQubitSet.mpr hq)

theorem maskedCopy_fact (l : Layout) (ht : l.top ∈ L) (hh : l.helper ∈ L) (hf : l.flag ∈ L) :
    WalkFact (scratchFor m) L (maskedCopy l) 0 :=
  ((WalkFact.X m ht).seq ((WalkFact.Toffoli m ht hh hf).seq (WalkFact.X m ht))).congr (by simp)

end Skeleton

/-! ## Policy products and policy roots -/

section Products

variable {Lw : PhaseProductLowerer}

/-- ForShor's unsigned wrapper (`QubitCount.wrap`: grow each operand by its first pool bit, run
`S`, release) around an inner circuit whose forward walk from the grown live set is known. -/
theorem wrap_fact {anc : LowGate → ℕ} {x z : Reg} (ws : Gate.PhaseProdWorkspace x z)
    {S : LowGate} {L : Finset ℕ} {E : ℕ} (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet ws.xReserve ∪ regQubitSet ws.zReserve))
    (hS : QubitCount.ppLive (ws.xExt.grow 1) (ws.zExt.grow 1)
        (L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1) →
      after S true (L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1) =
          L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1 ∧
        peak anc S true (L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1) =
          (L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1).card + E ∧
        WellFormed S true (L ∪ allocBits ws.xExt 1 ∪ allocBits ws.zExt 1)) :
    WalkFact anc L (QubitCount.wrap ws.xExt ws.zExt S) (2 + E) := by
  obtain ⟨h1, h2, hpp, -, -, -⟩ := QubitCount.wrapFacts ws hx hz hres
  obtain ⟨aS, pS, wS⟩ := hS hpp
  have hxz : _root_.Disjoint (allocBits ws.xExt 1) (allocBits ws.zExt 1) :=
    (Finset.disjoint_union_right.mp h2).2.symm
  have hzL : _root_.Disjoint (allocBits ws.zExt 1) L := (Finset.disjoint_union_right.mp h2).1
  obtain ⟨a, p, w⟩ := QubitCount.wrap_walk ws.xExt_canGrow ws.zExt_canGrow hxz hzL aS pS
  have hL : L \ allocBits ws.xExt 1 = L := Finset.sdiff_eq_self_of_disjoint h1.symm
  rw [hL] at a p
  exact WalkFact.of_forward a (by rw [p]; omega) (w h1 wS)

theorem grow_width_x {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    (ws.xExt.grow 1).width = regSize x + 1 := ExtReg.width_grow ws.xExt 1 ws.xExt_canGrow

theorem grow_width_z {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    (ws.zExt.grow 1).width = regSize z + 1 := ExtReg.width_grow ws.zExt 1 ws.zExt_canGrow

/-- **Policy product.** At a fitting pair whose operands are live and whose pools are not, the
policy's lowered `PhaseProdUsing` returns to `L` and peaks `2 + pp(|x|+1, |z|+1)` above it. -/
theorem policyProduct_fact (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools) {x z : Reg}
    (h : PoolFit Lw pl x z) (θ : Angle) {L : Finset ℕ} (hx : regQubitSet x ⊆ L)
    (hz : regQubitSet z ⊆ L) (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    WalkFact (scratchFor Lw.policy.negation) L (policyProduct Lw pl h θ)
      (2 + F.peak.need (regSize x + 1) (regSize z + 1)) := by
  unfold policyProduct
  change WalkFact _ L (QubitCount.wrap h.workspace.xExt h.workspace.zExt
    (Lw.lowerSignedPhaseProd θ (h.workspace.xExt.grow 1) (h.workspace.zExt.grow 1))) _
  apply wrap_fact h.workspace hx hz hpool
  intro hl
  obtain ⟨a, p, w⟩ := F.peak.walk hP θ _ _ h.workspaceOK _ hl.1 hl.2.1 hl.2.2
  refine ⟨a, ?_, w⟩
  change LowGate.peakQubitsFor Lw.policy.negation _ _ = _
  rw [p, grow_width_x, grow_width_z]

/-- The policy middle at a fitting pair (the `.id` fallback is not taken). -/
theorem policyMiddle_fact (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools) {x z : Reg}
    (h : PoolFit Lw pl x z) (θ : Angle) {L : Finset ℕ} (hx : regQubitSet x ⊆ L)
    (hz : regQubitSet z ⊆ L) (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    WalkFact (scratchFor Lw.policy.negation) L (policyMiddle Lw pl x z θ)
      (2 + F.peak.need (regSize x + 1) (regSize z + 1)) := by
  rw [policyMiddle_of_fit Lw pl h]
  exact policyProduct_fact hP F pl h θ hx hz hpool

/-- **Policy root.** `PolicyRoot.circuit` (ForShor's `Lw.lowerGate` of the controlled or
uncontrolled macro on the pools) returns to `L` and peaks `2 + pp(|x|+1, |z|+1)` above it, when its
operands (and control) are live and its pools are not. This is ForShor's step-fact term. -/
theorem PolicyRoot.circuit_fact (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) {x z : Reg} {ctrl : Option ℕ} {φ : Angle}
    {pl : PolicyPools} (r : PolicyRoot Lw x z ctrl φ pl) {L : Finset ℕ}
    (hc : ∀ c, ctrl = some c → c ∈ L) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    WalkFact (scratchFor Lw.policy.negation) L r.circuit
      (2 + F.peak.need (regSize x + 1) (regSize z + 1)) := by
  have hres : _root_.Disjoint L (regQubitSet r.ws.xReserve ∪ regQubitSet r.ws.zReserve) := by
    rw [r.xReserve_eq, r.zReserve_eq]; exact hpool
  cases ctrl with
  | none =>
    have hok : Lw.WorkspaceOK (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) :=
      (PolicyRoot.gateWorkspaceOK_uncontrolled_iff Lw φ r.ws).mp r.hws
    change WalkFact _ L (QubitCount.wrap r.ws.xExt r.ws.zExt
      (Lw.lowerSignedPhaseProd φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1))) _
    apply wrap_fact r.ws hx hz hres
    intro hl
    obtain ⟨a, p, w⟩ := F.peak.walk hP φ _ _ hok _ hl.1 hl.2.1 hl.2.2
    refine ⟨a, ?_, w⟩
    change LowGate.peakQubitsFor Lw.policy.negation _ _ = _
    rw [p, grow_width_x, grow_width_z]
  | some c =>
    have hok : Lw.CWorkspaceOK c (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) :=
      (PolicyRoot.gateWorkspaceOK_controlled_iff Lw c φ r.ws).mp r.hws
    change WalkFact _ L (QubitCount.wrap r.ws.xExt r.ws.zExt
      (Lw.lowerCSignedPhaseProd c φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1))) _
    apply wrap_fact r.ws hx hz hres
    intro hl
    obtain ⟨a, p, w⟩ := F.peak.cwalk hP c φ _ _ hok _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hc c rfl))) hl.1 hl.2.1 hl.2.2
    refine ⟨a, ?_, w⟩
    change LowGate.peakQubitsFor Lw.policy.negation _ _ = _
    rw [p, grow_width_x, grow_width_z]

end Products

/-! ## The Cooley–Tukey transform with the policy middle, for every `a` -/

/-- Every split node of the halving tree of `r` (fuel `n ≥ regSize r`) satisfies `fit`; under
`CorePools`, the core's `CoreSitesFit` gives it on every CT register of the core. -/
def CTSplitsFit (fit : Reg → Reg → Prop) : ℕ → Reg → Prop
  | 0, _ => True
  | n + 1, r => 2 ≤ regSize r →
      fit (leftReg r) (rightReg r) ∧ CTSplitsFit fit n (rightReg r) ∧ CTSplitsFit fit n (leftReg r)

theorem regQubitSet_leftReg (r : Reg) : regQubitSet (leftReg r) ⊆ regQubitSet r :=
  QubitCount.regQubitSet_subset_of_sublist (List.take_sublist _ _)

theorem regQubitSet_rightReg (r : Reg) : regQubitSet (rightReg r) ⊆ regQubitSet r :=
  QubitCount.regQubitSet_subset_of_sublist (List.drop_sublist _ _)

section CT

variable (m : Middle) (a : ℤ)

theorem scaledCT_of_zero {r : Reg} (h : regSize r = 0) : scaledCT m a r = .id := by
  rw [scaledCT]; simp [h]

theorem scaledCT_of_one {r : Reg} (h : regSize r = 1) :
    scaledCT m a r = .H (r.lowQubit (by omega)) := by
  rw [scaledCT]; simp [h]

theorem scaledCT_of_two {r : Reg} (h : 2 ≤ regSize r) :
    scaledCT m a r = (scaledCT m a (rightReg r) ;;
      m (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) ;;
      scaledCT m a (leftReg r) ;; .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [scaledCT]
  simp [h0, h1]

end CT

/-- **The scaled CT with the policy middle, for every `a`.** With `r` live, the pools not live and
every split fitting, `scaledCT (policyMiddle Lw pl) a r` returns to `L` and peaks exactly
`qftPeakL F (regSize r)` above it, in either direction (so also its adjoint). `a` only enters
the angles, so `a = 1` (ForShor's QFT), `a = -M` (C4b) and every other value give the same walk. -/
theorem scaledCT_fact {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools) (a : ℤ)
    {L : Finset ℕ} (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → CTSplitsFit (PoolFit Lw pl) n r → regQubitSet r ⊆ L →
      WalkFact (scratchFor Lw.policy.negation) L (scaledCT (policyMiddle Lw pl) a r)
        (qftPeakL F (regSize r)) := by
  intro n
  induction n with
  | zero =>
    intro r hr _ _
    have h0 : regSize r = 0 := by omega
    rw [scaledCT_of_zero _ _ h0, qftPeakL_lt_two F (by omega)]
    exact WalkFact.id
  | succ n ih =>
    intro r hr hfit hL
    by_cases h0 : regSize r = 0
    · rw [scaledCT_of_zero _ _ h0, qftPeakL_lt_two F (by omega)]
      exact WalkFact.id
    by_cases h1 : regSize r = 1
    · rw [scaledCT_of_one _ _ h1, qftPeakL_lt_two F (by omega)]
      apply WalkFact.H
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    obtain ⟨hm, hR, hLf⟩ := hfit h2
    rw [scaledCT_of_two _ _ h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) hR
      ((regQubitSet_rightReg r).trans hL)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) hLf
      ((regQubitSet_leftReg r).trans hL)
    have fM := policyMiddle_fact hP F pl hm (2 * (a : ℚ) / ASize r)
      ((regQubitSet_leftReg r).trans hL) ((regQubitSet_rightReg r).trans hL) hpool
    have fX := WalkFact.RadixReverse Lw.policy.negation (regSize r / 2) hL
    refine (fR.seq (fM.seq (fL.seq fX))).congr ?_
    rw [qftPeakL_split F h2]
    simp only [regSize_leftReg, regSize_rightReg]
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-! ## Fourier skeletons -/

section Shapes

variable {anc : LowGate → ℕ} {L : Finset ℕ}

/-- `fourierTranslate F G = F; G; F†`. -/
theorem fourierTranslate_fact {F G : LowGate} {a b : ℕ} (hF : WalkFact anc L F a)
    (hG : WalkFact anc L G b) : WalkFact anc L (fourierTranslate F G) (max a b) :=
  (hF.seq (hG.seq hF.adj)).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

/-- `computeCopyUncompute A C = A; C; A†`. -/
theorem computeCopyUncompute_fact {A C : LowGate} {a b : ℕ} (hA : WalkFact anc L A a)
    (hC : WalkFact anc L C b) : WalkFact anc L (computeCopyUncompute A C) (max a b) :=
  (hA.seq (hC.seq hA.adj)).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

/-- `splitActions F first lowMul second = F; first; lowMul; second; F†`. -/
theorem splitActions_fact {F first lowMul second : LowGate} {a b c e : ℕ}
    (hF : WalkFact anc L F a) (h₁ : WalkFact anc L first b) (hM : WalkFact anc L lowMul c)
    (h₂ : WalkFact anc L second e) :
    WalkFact anc L (splitActions F first lowMul second) (max a (max b (max c e))) :=
  (hF.seq (h₁.seq (hM.seq (h₂.seq hF.adj)))).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

end Shapes

section Fourier

variable {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools) {L : Finset ℕ}
  (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z))
include hP F hpool

/-- `scaledCT_fact` at the natural fuel. -/
theorem scaledCT_fact' (a : ℤ) {r : Reg} (hfit : CTSplitsFit (PoolFit Lw pl) (regSize r) r)
    (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (scaledCT (policyMiddle Lw pl) a r)
      (qftPeakL F (regSize r)) :=
  scaledCT_fact hP F pl a hpool _ r le_rfl hfit hr

theorem fourierMul_fact (a : ℤ) {r : Reg} (hfit : CTSplitsFit (PoolFit Lw pl) (regSize r) r)
    (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (fourierMul (policyMiddle Lw pl) a r)
      (qftPeakL F (regSize r)) :=
  ((scaledCT_fact' hP F pl hpool a hfit hr).seq
    (scaledCT_fact' hP F pl hpool 1 hfit hr).adj).congr (max_self _)

theorem constantTranslation_fact (c : ℤ) {r : Reg}
    (hfit : CTSplitsFit (PoolFit Lw pl) (regSize r) r) (hr : regQubitSet r ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (constantTranslation (policyMiddle Lw pl) r c)
      (qftPeakL F (regSize r)) := by
  have hF := scaledCT_fact' hP F pl hpool 1 hfit hr
  exact (hF.seq ((phaseGradient_fact Lw.policy.negation c hr).seq hF.adj)).congr (by simp)

theorem scaledTranslation_fact (a : ℤ) {source accum : Reg} (hfit : PoolFit Lw pl source accum)
    (hct : CTSplitsFit (PoolFit Lw pl) (regSize accum) accum) (hs : regQubitSet source ⊆ L)
    (hacc : regQubitSet accum ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (scaledTranslation (policyMiddle Lw pl) a source accum)
      (max (qftPeakL F (regSize accum))
        (2 + F.peak.need (regSize source + 1) (regSize accum + 1))) := by
  have hF := scaledCT_fact' hP F pl hpool 1 hct hacc
  have hM := policyMiddle_fact hP F pl hfit (2 * (a : ℚ) / ASize accum) hs hacc hpool
  refine (hF.seq (hM.seq hF.adj)).congr ?_
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

theorem splitTransfer_fact (a : ℤ) {x z : Reg} (hfit : PoolFit Lw pl x z)
    (hz : CTSplitsFit (PoolFit Lw pl) (regSize z) z) (hxct : CTSplitsFit (PoolFit Lw pl) (regSize x) x)
    (hxL : regQubitSet x ⊆ L) (hzL : regQubitSet z ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (splitTransfer (policyMiddle Lw pl) a x z)
      (max (qftPeakL F (regSize z))
        (max (2 + F.peak.need (regSize x + 1) (regSize z + 1)) (qftPeakL F (regSize x)))) := by
  have hF := scaledCT_fact' hP F pl hpool 1 hz hzL
  have hM₁ := policyMiddle_fact hP F pl hfit (2 * (a : ℚ) / (ASize x * ASize z)) hxL hzL hpool
  have hM₂ := policyMiddle_fact hP F pl hfit (-2 / (ASize x * ASize z)) hxL hzL hpool
  have hX := fourierMul_fact hP F pl hpool a hxct hxL
  refine (hF.seq (hM₁.seq (hX.seq (hM₂.seq hF.adj)))).congr ?_
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

theorem splitTransferRegion_fact (a : ℤ) {x high z : Reg} (hfit : PoolFit Lw pl x z)
    (hhigh : PoolFit Lw pl high z)
    (hz : CTSplitsFit (PoolFit Lw pl) (regSize z) z) (hxct : CTSplitsFit (PoolFit Lw pl) (regSize x) x)
    (hxL : regQubitSet x ⊆ L) (hhL : regQubitSet high ⊆ L) (hzL : regQubitSet z ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (splitTransferRegion (policyMiddle Lw pl) a x high z)
      (max (qftPeakL F (regSize z))
        (max (2 + F.peak.need (regSize x + 1) (regSize z + 1))
          (max (qftPeakL F (regSize x))
            (2 + F.peak.need (regSize high + 1) (regSize z + 1))))) := by
  have hF := scaledCT_fact' hP F pl hpool 1 hz hzL
  have hH := policyMiddle_fact hP F pl hhigh (2 * (a : ℚ) / ASize z) hhL hzL hpool
  have hM₁ := policyMiddle_fact hP F pl hfit (2 * (a : ℚ) / (ASize x * ASize z)) hxL hzL hpool
  have hM₂ := policyMiddle_fact hP F pl hfit (-2 / (ASize x * ASize z)) hxL hzL hpool
  have hX := fourierMul_fact hP F pl hpool a hxct hxL
  refine (hF.seq ((hH.seq hM₁).seq (hX.seq (hM₂.seq hF.adj)))).congr ?_
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-- The Step-4 product term on `highWork × accum` (P4c): present iff `highWork` is nonempty. -/
def highTerm {Lw : PhaseProductLowerer} (F : PhaseProductLowerer.Facts Lw) (l : Layout) : ℕ :=
  if regSize l.highWork = 0 then 0
  else 2 + F.peak.need (regSize l.highWork + 1) (regSize l.accum + 1)

/-- The streamed comparator's body: accumulator CT (C4a), `lowWork × accum` (P4a/P4b),
`lowWork` CTs (C4b with `a = -M`, C4c), and `highWork × accum` (P4c) iff `highWork ≠ ∅`. -/
theorem streamBody_fact (l : Layout) (M : ℕ) (hfit : PoolFit Lw pl l.lowWork l.accum)
    (hhigh : regSize l.highWork ≠ 0 → PoolFit Lw pl l.highWork l.accum)
    (hacc : CTSplitsFit (PoolFit Lw pl) (regSize l.accum) l.accum)
    (hlow : CTSplitsFit (PoolFit Lw pl) (regSize l.lowWork) l.lowWork)
    (hlowL : regQubitSet l.lowWork ⊆ L) (hhighL : regQubitSet l.highWork ⊆ L)
    (haccL : regQubitSet l.accum ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (streamBody (policyMiddle Lw pl) l M)
      (max (qftPeakL F (regSize l.accum))
        (max (2 + F.peak.need (regSize l.lowWork + 1) (regSize l.accum + 1))
          (max (qftPeakL F (regSize l.lowWork)) (highTerm F l)))) := by
  unfold streamBody splitTransferWithHigh
  by_cases h : regSize l.highWork = 0
  · simp only [h, ↓reduceIte]
    refine (splitTransfer_fact hP F pl hpool _ hfit hacc hlow hlowL haccL).congr ?_
    simp only [highTerm, h, ite_true]
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  · simp only [h, ↓reduceIte]
    refine (splitTransferRegion_fact hP F pl hpool _ hfit (hhigh h) hacc hlow hlowL hhighL
      haccL).congr ?_
    simp only [highTerm, h, ite_false]

/-- **The streamed comparator** (masked copy, body, masked copy, body†): the body's term. The
Step-4 helper `l.helper` (top bit of `accum`) and the data top `l.top` must be live. -/
theorem streamedComparator_fact (l : Layout) (M : ℕ) (hfit : PoolFit Lw pl l.lowWork l.accum)
    (hhigh : regSize l.highWork ≠ 0 → PoolFit Lw pl l.highWork l.accum)
    (hacc : CTSplitsFit (PoolFit Lw pl) (regSize l.accum) l.accum)
    (hlow : CTSplitsFit (PoolFit Lw pl) (regSize l.lowWork) l.lowWork)
    (hlowL : regQubitSet l.lowWork ⊆ L) (hhighL : regQubitSet l.highWork ⊆ L)
    (haccL : regQubitSet l.accum ⊆ L) (ht : l.top ∈ L) (hh : l.helper ∈ L) (hf : l.flag ∈ L) :
    WalkFact (scratchFor Lw.policy.negation) L (streamedComparator (policyMiddle Lw pl) l M)
      (max (qftPeakL F (regSize l.accum))
        (max (2 + F.peak.need (regSize l.lowWork + 1) (regSize l.accum + 1))
          (max (qftPeakL F (regSize l.lowWork)) (highTerm F l)))) := by
  have hB := streamBody_fact hP F pl hpool l M hfit hhigh hacc hlow hlowL hhighL haccL
  have hC := maskedCopy_fact Lw.policy.negation l ht hh hf
  unfold streamedComparator computeCopyUncompute
  exact (hC.seq (hB.seq (hC.seq hB.adj))).congr (by simp)

/-- Step 3's comparison on `wide = data ++ [helper]` (C3a): `CNOT; A; CNOT; A†; X`. -/
theorem Step3.comparison_fact {data : Reg} {helper flag : ℕ} (layout : Step3.Layout data helper flag)
    (N : ℕ) (hw : CTSplitsFit (PoolFit Lw pl) (regSize (Step3.wide layout)) (Step3.wide layout))
    (hwL : regQubitSet (Step3.wide layout) ⊆ L) (hh : helper ∈ L) (hf : flag ∈ L) :
    WalkFact (scratchFor Lw.policy.negation) L (Step3.comparison (policyMiddle Lw pl) layout N)
      (qftPeakL F (regSize (Step3.wide layout))) := by
  have hA := constantTranslation_fact hP F pl hpool (-(N : ℤ)) hw hwL
  have hC := WalkFact.CNOT Lw.policy.negation hh hf
  unfold Step3.comparison computeCopyUncompute
  exact ((hC.seq (hA.seq (hC.seq hA.adj))).seq (WalkFact.X Lw.policy.negation hf)).congr (by simp)

/-- **Step 3** (C3a, C3b, P3): the comparison and the scaled translation by `flag × data`. -/
theorem Step3.step3_fact {data : Reg} {helper flag : ℕ} (layout : Step3.Layout data helper flag)
    (N : ℕ) (hw : CTSplitsFit (PoolFit Lw pl) (regSize (Step3.wide layout)) (Step3.wide layout))
    (hd : CTSplitsFit (PoolFit Lw pl) (regSize data) data) (hp : PoolFit Lw pl (qubitReg flag) data)
    (hwL : regQubitSet (Step3.wide layout) ⊆ L) (hdL : regQubitSet data ⊆ L) (hh : helper ∈ L)
    (hf : flag ∈ L) :
    WalkFact (scratchFor Lw.policy.negation) L (Step3.step3 (policyMiddle Lw pl) layout N)
      (max (qftPeakL F (regSize (Step3.wide layout)))
        (max (qftPeakL F (regSize data)) (2 + F.peak.need 2 (regSize data + 1)))) := by
  have hC := Step3.comparison_fact hP F pl hpool layout N hw hwL hh hf
  have hfL : regQubitSet (qubitReg flag) ⊆ L := by
    intro q hq
    rw [QubitCount.mem_regQubitSet] at hq
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    exact hq ▸ hf
  have hT := scaledTranslation_fact hP F pl hpool (-(N : ℤ)) hp hd hfL hdL
  exact (hC.seq hT).congr rfl

/-! ## Steps 1, 2 and 5 with policy roots -/

/-- `policyLoad` (Step 1 shell): Hadamards on `z`, the controlled root, `CT†` on `z`. -/
theorem policyLoad_fact {x z : Reg} {c : ℕ} {φ : Angle} (r : PolicyRoot Lw x z (some c) φ pl)
    (hz : CTSplitsFit (PoolFit Lw pl) (regSize z) z) (hc : c ∈ L) (hxL : regQubitSet x ⊆ L)
    (hzL : regQubitSet z ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (policyLoad (policyMiddle Lw pl) r)
      (max (2 + F.peak.need (regSize x + 1) (regSize z + 1)) (qftPeakL F (regSize z))) := by
  have hH := retainedHadamards_fact Lw.policy.negation (l := z.qubits)
    (fun q hq => hzL (QubitCount.mem_regQubitSet.mpr hq))
  have hR := PolicyRoot.circuit_fact hP F r (fun _ h => Option.some.inj h ▸ hc) hxL hzL hpool
  have hF := scaledCT_fact' hP F pl hpool 1 hz hzL
  exact (hH.seq (hR.seq hF.adj)).congr (by simp)

theorem policyStep1_fact {c N ctrl : ℕ} {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw data.active work.active (some ctrl) (step1Coefficient c N) pl)
    (hz : CTSplitsFit (PoolFit Lw pl) (regSize work.active) work.active) (hc : ctrl ∈ L)
    (hdL : regQubitSet data.active ⊆ L) (hwL : regQubitSet work.active ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (policyStep1 (policyMiddle Lw pl) c N ctrl data work hw r)
      (max (2 + F.peak.need (regSize data.active + 1) (regSize work.active + 1))
        (qftPeakL F (regSize work.active))) :=
  policyLoad_fact hP F pl hpool r hz hc hdL hwL

/-- Step 2 shell: `CT` on `dataCarry`, the uncontrolled root, `CT†` on `dataCarry`. -/
theorem policyStep2_fact {N : ℕ} {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw work.active (data.grow 1).active none (step2Coefficient N data work) pl)
    (hd : CTSplitsFit (PoolFit Lw pl) (regSize (data.grow 1).active) (data.grow 1).active)
    (hdL : regQubitSet (data.grow 1).active ⊆ L) (hwL : regQubitSet work.active ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (policyStep2 (policyMiddle Lw pl) N data work hw r)
      (max (qftPeakL F (regSize (data.grow 1).active))
        (2 + F.peak.need (regSize work.active + 1) (regSize (data.grow 1).active + 1))) := by
  have hF := scaledCT_fact' hP F pl hpool 1 hd hdL
  have hR := PolicyRoot.circuit_fact hP F r (fun _ h => absurd h (by simp)) hwL hdL hpool
  exact (hF.seq (hR.seq hF.adj)).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

/-- Step 5 shell: the adjoint of the load with the controlled root on `dataCarry × work`. -/
theorem policyStep5_fact {k5 N ctrl : ℕ} {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot Lw (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl)
    (hz : CTSplitsFit (PoolFit Lw pl) (regSize work.active) work.active) (hc : ctrl ∈ L)
    (hdL : regQubitSet (data.grow 1).active ⊆ L) (hwL : regQubitSet work.active ⊆ L) :
    WalkFact (scratchFor Lw.policy.negation) L (policyStep5 (policyMiddle Lw pl) k5 N ctrl data work hw r)
      (max (2 + F.peak.need (regSize (data.grow 1).active + 1) (regSize work.active + 1))
        (qftPeakL F (regSize work.active))) :=
  (policyLoad_fact hP F pl hpool r hz hc hdL hwL).adj

end Fourier

#print axioms WalkFact.of_forward
#print axioms WalkFact.seq
#print axioms wrap_fact
#print axioms policyProduct_fact
#print axioms policyMiddle_fact
#print axioms PolicyRoot.circuit_fact
#print axioms scaledCT_fact
#print axioms fourierTranslate_fact
#print axioms computeCopyUncompute_fact
#print axioms splitActions_fact
#print axioms fourierMul_fact
#print axioms constantTranslation_fact
#print axioms scaledTranslation_fact
#print axioms splitTransfer_fact
#print axioms splitTransferRegion_fact
#print axioms streamBody_fact
#print axioms streamedComparator_fact
#print axioms Step3.comparison_fact
#print axioms Step3.step3_fact
#print axioms policyLoad_fact
#print axioms policyStep1_fact
#print axioms policyStep2_fact
#print axioms policyStep5_fact

end Hybrid
