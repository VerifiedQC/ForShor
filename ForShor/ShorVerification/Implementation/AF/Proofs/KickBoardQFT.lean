import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand

/-!
# The J5 kick board peaks: the kicked QFT walks, both forms (lane K, P-AF17p)

`qft_proof : qft_Stmt`, `qftPre_proof : qftPre_Stmt`, by hand, on lane Q's QFT plan walk (`qftPlan_walkK`,
`qftPeak_claimK`) with a middle walk at `carries`:
* the middle is the gadget fold of `prodOps` (`opsLow_LW`, equality from a kick: `SF17.sf_N9_prodOps`);
* `MidWalkK` quantifies over every operand, and under AF-B2u an operand of width at least `bigMstar` would carry
  register kicks, so the plan is walked with the middle cut off at `bigMstar` (`midCut`: an empty carry window above
  it), which agrees with the run's middle on every twiddle of a register below `bigMstar` (`planK_congr`).
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4b_eq sf_C2_N4c sf5_lowKOps_t)

/-- The plan's lowering depends on the middle only through operands at most `B` wide, for registers at most `B` wide. -/
theorem planK_congr (Lw : PhaseProductLowerer) (hS hS' : Angle → ExtReg → ExtReg → LowGate)
    (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) (B : ℕ)
    (hmid : ∀ phi x z, lowerGateRecK (P := Lw.policy) hS hC (Lw.plan phi x z) = hS phi x z)
    (hmid' : ∀ phi x z, lowerGateRecK (P := Lw.policy) hS' hC (Lw.plan phi x z) = hS' phi x z)
    (hag : ∀ phi x z, x.width ≤ B → z.width ≤ B → hS phi x z = hS' phi x z) :
    ∀ (n : ℕ) (r xW zW : Reg) (h : Lw.QFTWorkspaceOK r xW zW), regSize r ≤ n → regSize r ≤ B →
      lowerQFTPlanK hS hC (Lw.qftPlan r xW zW h) = lowerQFTPlanK hS' hC (Lw.qftPlan r xW zW h) := by
  intro n
  induction n with
  | zero =>
    intro r xW zW h hn _
    have hzero : regSize r = 0 := by omega
    rw [PhaseProductLowerer.qftPlan]
    simp only [hzero, ↓reduceDIte]
    rfl
  | succ n ih =>
    intro r xW zW h hn hB
    by_cases hzero : regSize r = 0
    · rw [PhaseProductLowerer.qftPlan]; simp only [hzero, ↓reduceDIte]; rfl
    by_cases hone : regSize r = 1
    · rw [PhaseProductLowerer.qftPlan]; simp only [hone, ↓reduceDIte]; rfl
    have hlarge : 2 ≤ regSize r := by omega
    set ws : Gate.PhaseProdWorkspace (leftReg r) (rightReg r) := h.phaseWorkspace hlarge with hws
    have hp : ∀ T : Angle → ExtReg → ExtReg → LowGate, lowerQFTPlanK T hC (Lw.qftPlan r xW zW h)
        = (lowerQFTPlanK T hC (Lw.qftPlan (rightReg r) xW zW (h.right hlarge)) ;;
            lowerGateRecK T hC (Lw.phaseProdUsingPlan (qftPhi (regSize r)) ws) ;;
            lowerQFTPlanK T hC (Lw.qftPlan (leftReg r) xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r (regSize r / 2)) := by
      intro T; rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hc : lowerGateRecK hS hC (Lw.phaseProdUsingPlan (qftPhi (regSize r)) ws)
        = wrap ws.xExt ws.zExt (hS (qftPhi (regSize r)) (ws.xExt.grow 1) (ws.zExt.grow 1)) := by
      rw [← hmid]; rfl
    have hc' : lowerGateRecK hS' hC (Lw.phaseProdUsingPlan (qftPhi (regSize r)) ws)
        = wrap ws.xExt ws.zExt (hS' (qftPhi (regSize r)) (ws.xExt.grow 1) (ws.zExt.grow 1)) := by
      rw [← hmid']; rfl
    have hwxx : (ws.xExt.grow 1).width = regSize (leftReg r) + 1 := ExtReg.width_grow ws.xExt 1 ws.xExt_canGrow
    have hwzz : (ws.zExt.grow 1).width = regSize (rightReg r) + 1 := ExtReg.width_grow ws.zExt 1 ws.zExt_canGrow
    rw [hp hS, hp hS', hc, hc', hag _ _ _ (by rw [hwxx, regSize_leftReg]; omega) (by rw [hwzz, regSize_rightReg]; omega),
      ih (rightReg r) xW zW (h.right hlarge) (by rw [regSize_rightReg]; omega) (by rw [regSize_rightReg]; omega),
      ih (leftReg r) xW zW (h.left hlarge) (by rw [regSize_leftReg]; omega) (by rw [regSize_leftReg]; omega)]

section QFT

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun) (s : KScope)

/-- The run's middle cut off at `bigMstar`. -/
def midCut : Angle → ExtReg → ExtReg → LowGate := fun phi x z =>
  if x.width < bigMstar ∧ z.width < bigMstar then prodS P t Lw k s phi x z
  else inWindow k.lay.car LowGate.id

/-- The cut middle walks exactly `carries` above every live set it fits (`MidWalkK`), any tree and lowerer. -/
theorem midCut_walk (hAdm : P.Admissible) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : LayoutFits f k.p k.lay) (Lw' : PhaseProductLowerer) (hneg : Lw'.policy.negation = P.negation) :
    QubitCount.PQ5.MidWalkK Lw' (midCut P t Lw k s) k.lay.car.width (regQubitSet k.lay.cat)
      (regQubitSet k.lay.car) := by
  intro _ phi x z hws hphi h1 h2 Ls hx hz _ hCs hKs
  rw [hneg]
  have hcw : 0 < k.lay.car.width := by
    obtain ⟨hW, -, hs⟩ := hfit
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => simp only at hs; omega
    | b2r j => simp only at hs; omega
  have hKs' : _root_.Disjoint Ls (regQubitSet k.lay.car) := hKs.symm
  unfold midCut
  split_ifs with hwB
  · have hS_eq : prodS P t Lw k s phi x z =
        opsLow (.gadget k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      unfold prodS; rw [hσ]; simp only [real_gadget k f hf hmode]; rfl
    rw [hS_eq]
    have hsup : sf_OpsSupp k.p k.lay Ls (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      refine opsSupp_of_OKo f k.p k.lay Ls _ (sf_S (f.config k.p k.lay.tIdle) none x.active z.active)
        x.active.qubits z.active.qubits hf hfit hCs ?_ ?_ ?_ ?_
      · intro q hq
        rcases hq with hq | hq | ⟨h1, _⟩
        · rcases List.mem_append.1 hq with hq | hq
          · exact hx (List.mem_toFinset.2 hq)
          · exact hz (List.mem_toFinset.2 hq)
        · cases hq
        · simp at h1
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hx (List.mem_toFinset.2 hq)
        · exact hz (List.mem_toFinset.2 hq)
      · intro o ho
        obtain ⟨h1, h2⟩ := sf_prodOps_ok P hAdm t (f.config k.p k.lay.tIdle) none phi x z o ho
        rw [config_mstar] at h2
        exact ⟨h1, h2⟩
      · intro hb o ho Q sg c
        subst hb
        exact sf_N6_prodOps P hAdm t k.p k.lay.tIdle none phi x z (fun _ => hwB) o ho Q sg c
    have hLW := opsLow_LW P.negation k.p k.lay Ls hKs' _ hsup
    have hfwd := sf_opsLow_gadget_fwd P.negation k.p k.lay Ls _ hcw hKs'.symm hsup
    set cfg := f.config k.p k.lay.tIdle with hcfg
    obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset (x.ownedQubits ++ z.ownedQubits).toFinset
    have ht0x : t0 ∉ x.ownedQubits := fun h => ht0 (by simp [h])
    have ht0z : t0 ∉ z.ownedQubits := fun h => ht0 (by simp [h])
    have hh : ProdHyps { cfg with t := t0 } none x z := ⟨hws.owned_disjoint, (fun c hc => by cases hc), ht0x, ht0z⟩
    obtain ⟨o, ho, hk⟩ := SF17.sf_N9_prodOps P hAdm t { cfg with t := t0 } none phi x z hh hphi
      (by omega) (by omega)
    have ho' : o ∈ prodOps P t cfg none phi x z := by
      unfold prodOps at ho ⊢
      rwa [sf5_lowKOps_t] at ho
    exact ⟨hLW.2.1, hfwd.2.2 ⟨o, ho', hk⟩, hLW.1⟩
  · have h0 : sf_LWEq P.negation LowGate.id (Ls ∪ regQubitSet k.lay.car) 0 :=
      sf_C2_N4c P.negation LowGate.id rfl _ (by simp [LowGate.usedQubits])
    obtain ⟨w, a, pk⟩ := sf_C2_N4b_eq k.lay.car LowGate.id Ls 0 hKs' h0
    refine ⟨a, ?_, w⟩
    rw [pk]; rfl

/-- A lowerer whose product plans lower to the middle (`lowerGateRecK` of `Lw.plan` is the middle itself). -/
def PlanIsMiddle (Lw : PhaseProductLowerer) : Prop :=
  ∀ (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) phi x z,
    lowerGateRecK (P := Lw.policy) hS hC (Lw.plan phi x z) = hS phi x z

theorem planIsMiddle_policy (P : ShorLoweringPolicy) : PlanIsMiddle (ofPolicyShaved P) :=
  fun hS hC => QubitCount.PQ5.hmidP P hS hC

/-- On a register below `bigMstar`, the kicked QFT is the plan over the cut middle. -/
theorem lowerQFTK_cut (hpl : PlanIsMiddle Lw) (f : Form) (hσ : k.σ s = some f) (r : ExtReg)
    (h : Lw.QFTReserveOK r) (hw : r.width < bigMstar) :
    lowerQFTK P t Lw k s r h =
      lowerQFTPlanK (midCut P t Lw k s) (prodC P t Lw k s) (Lw.reserveQftPlan r h) := by
  have hQ : lowerQFTK P t Lw k s r h = lowerQFTPlanK (prodS P t Lw k s) (prodC P t Lw k s) (Lw.reserveQftPlan r h) := by
    unfold lowerQFTK; rw [hσ]
  rw [hQ, PhaseProductLowerer.reserveQftPlan]
  exact planK_congr Lw _ _ _ r.width (hpl _ _) (hpl _ _)
    (fun phi x z hx hz => by unfold midCut; rw [ite_eq_left ⟨by omega, by omega⟩]) _ _ _ _ _ le_rfl le_rfl

end QFT

/-- **qft, any tree and lowerer** whose product plans lower to the middle and whose policy is admissible with `P`'s
negation (the policy board: `planIsMiddle_policy`). -/
theorem qft_gen (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : LayoutFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    WellFormed (lowerQFTK P t Lw k s r h) true L ∧ after (lowerQFTK P t Lw k s r h) true L = L ∧
      peak (scratchFor P.negation) (lowerQFTK P t Lw k s r h) true L =
        L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw]
  obtain ⟨a, pk, w⟩ := QubitCount.PQ5.qftPeak_claimK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walk P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL r h L hr hres hcat hcar.symm
  rw [← hneg]
  exact ⟨w, a, pk⟩

/-- **qft.** -/
theorem qft_proof : qft_Stmt := fun P hAdm k s f hσ hmode hf hfit r h L hr hres hcat hcar hw =>
  qft_gen P .bands (ofPolicyShaved P) (planIsMiddle_policy P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hr hres
    hcat hcar hw

/-- **qftPre, any tree and lowerer** (as `qft_gen`). -/
theorem qftPre_gen (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : LayoutFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ) (hw2 : 2 ≤ r.width)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    kW P.negation (lowerQFTK P t Lw k s r h) (L ∪ allocBits r 1) L (L.card + (2 + k.lay.car.width)) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw, PhaseProductLowerer.reserveQftPlan]
  have hpools := qftPools_subsetL Lw r
  have hneed : 1 ≤ (Lw.qftWorkspaceNeed r.width).1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hw2
    rw [hm]; simp [PhaseProductLowerer.qftWorkspaceNeed, qftWorkspaceNeedOf]
  have hfirst : firstOf (Lw.qftXWork r) = allocBits r 1 := by
    simp only [firstOf, PhaseProductLowerer.qftXWork, qftXWorkOf, allocBits, ExtReg.newBits, Reg.take,
      List.take_take, Nat.min_eq_left hneed]
  have hbR : allocBits r 1 ⊆ regQubitSet r.reserve := allocBits_subset_reserve r 1
  have hbL : _root_.Disjoint (allocBits r 1) L := Finset.disjoint_of_subset_left hbR hres.symm
  have hzb : _root_.Disjoint (allocBits r 1) (regQubitSet (Lw.qftZWork r)) := by
    rw [← hfirst, Finset.disjoint_left]
    intro q h1 h2
    simp only [firstOf, PhaseProductLowerer.qftXWork, qftXWorkOf, PhaseProductLowerer.qftZWork, qftZWorkOf,
      mem_regQubitSet, Reg.take, Reg.drop] at h1 h2
    have h1' : q ∈ (List.take (Lw.qftWorkspaceNeed r.width).1 r.reserve.qubits) := List.mem_of_mem_take h1
    exact List.disjoint_take_drop r.reserve.nodup le_rfl h1' (List.mem_of_mem_take h2)
  have hz : _root_.Disjoint (L ∪ allocBits r 1) (regQubitSet (Lw.qftZWork r)) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hpools.2 hres, hzb⟩
  have hx : (L ∪ allocBits r 1) ∩ regQubitSet (Lw.qftXWork r) ⊆ firstOf (Lw.qftXWork r) := by
    rw [hfirst]
    intro q hq
    rw [Finset.mem_inter, Finset.mem_union] at hq
    rcases hq.1 with h' | h'
    · exact absurd (hpools.1 hq.2) (Finset.disjoint_left.mp hres h')
    · exact h'
  have hCx : _root_.Disjoint (regQubitSet k.lay.cat) (regQubitSet (Lw.qftXWork r)) :=
    Finset.disjoint_of_subset_left hcat (Finset.disjoint_of_subset_right hpools.1 hres)
  have hKs : _root_.Disjoint (regQubitSet k.lay.car)
      (L ∪ allocBits r 1 ∪ regQubitSet (Lw.qftXWork r) ∪ regQubitSet (Lw.qftZWork r)) := by
    refine Finset.disjoint_of_subset_right ?_ hcar.symm
    intro q hq
    simp only [Finset.mem_union] at hq ⊢
    rcases hq with ((h' | h') | h') | h'
    · exact Or.inl h'
    · exact Or.inr (hbR h')
    · exact Or.inr (hpools.1 h')
    · exact Or.inr (hpools.2 h')
  obtain ⟨a, pk, -⟩ := QubitCount.PQ5.qftPlan_walkK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walk P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL _ _ r.active h.explicitWorkspace (L ∪ allocBits r 1)
    (hr.trans Finset.subset_union_left) hz hx (hcat.trans Finset.subset_union_left) hCx hKs
  have hw2' : 2 ≤ regSize r.active := hw2
  have hdiff : (L ∪ allocBits r 1) \ firstOf (Lw.qftXWork r) = L := by
    rw [hfirst]; exact Finset.union_sdiff_cancel_right hbL.symm
  rw [ite_eq_left hw2', hdiff] at a pk
  have pk' : peak (scratchFor P.negation) (lowerQFTPlanK (midCut P t Lw k s) (prodC P t Lw k s)
      (Lw.qftPlan r.active (Lw.qftXWork r) (Lw.qftZWork r)
        h.explicitWorkspace)) true (L ∪ allocBits r 1) =
      L.card + QubitCount.Rec.qftPeakOf (fun _ _ => k.lay.car.width) (regSize r.active) := by rw [← hneg]; exact pk
  refine ⟨a, ?_⟩
  rw [pk', QubitCount.PQ5.qftPeakOf_const, ite_eq_left hw2']

/-- **qftPre.** -/
theorem qftPre_proof : qftPre_Stmt := fun P hAdm k s f hσ hmode hf hfit r h L hw2 hr hres hcat hcar hw =>
  qftPre_gen P .bands (ofPolicyShaved P) (planIsMiddle_policy P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hw2 hr
    hres hcat hcar hw

end Shor.AF.SF17p
