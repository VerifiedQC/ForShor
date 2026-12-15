import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT

/-!
# Kicked sites and QFTs under a loose layout fit (lane K2)

Lane K's `site_proof`, `qft_gen` and `qftPre_gen` (`KickBoardHand`, `KickBoardQFT`) take `LayoutFits f`: the
catalyst exactly the form's width. A run whose scope map mixes AF-B2u and AF-B2r scopes has an AF-B2r layout
(`cat = W`, `car = W − 2`), and an AF-B2u scope does not fit it exactly. The proofs use only the lower bounds
`W − 3 ≤ cat, car` (AF-B2u) and `W ≤ cat`, `W − 2 ≤ car` (AF-B2r). `k2LooseFits` states those bounds, and the
declarations below are lane K's text with `LayoutFits` replaced by `k2LooseFits` (suffix `L`).
`k2_looseFits_runLayout`: every non-AF-B3 form of a kicked scope fits its run's layout loosely, at `4 ≤ W`.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4b_eq sf_C2_N4c sf_LW_mono sf_LWEq.toLW
  sf5_lowKOps_t)

/-- The catalyst and carries at least the form's widths, disjoint, `4 ≤ W`. -/
def k2LooseFits (f : Form) (p : KParams) (lay : KLayout) : Prop :=
  4 ≤ p.W ∧ Disjoint lay.cat lay.car ∧
  match f with
  | .b2r _ => p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width
  | .b2u => p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width
  | .b3 => True

theorem k2_looseFits_of (f : Form) (p : KParams) (lay : KLayout) (h : LayoutFits f p lay) : k2LooseFits f p lay := by
  obtain ⟨hW, hd, hs⟩ := h
  refine ⟨hW, hd, ?_⟩
  cases f with
  | b2r j => have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs; exact ⟨hs'.1.ge, hs'.2⟩
  | b2u => have hs' : lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width := hs; exact ⟨hs'.1.ge, hs'.2⟩
  | b3 => trivial

/-- The support condition from the stream facts. -/
theorem opsSupp_of_OKoL (f : Form) (p : KParams) (lay : KLayout) (L : Finset ℕ) (ops : List KOp) (S : ℕ → Prop)
    (U V : List ℕ) (hf : f ≠ .b3) (hfit : k2LooseFits f p lay) (hcat : regQubitSet lay.cat ⊆ L)
    (hSL : ∀ q, S q → q ∈ L) (hUV : ∀ q, q ∈ U ++ V → q ∈ L)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ sf_OKo S U V (f.mstar p) o)
    (hnoreg : f = .b2u → ∀ o ∈ ops, ∀ Q s c, o ≠ .kreg Q s c) :
    sf_OpsSupp p lay L ops := by
  intro o ho
  obtain ⟨hc, h⟩ := hops o ho
  obtain ⟨h1, h2⟩ := h hc
  obtain ⟨hW, -, hs⟩ := hfit
  have hsite : p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := by
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => have hs' : p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := hs; exact hs'
    | b2r k => have hs' : p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width := hs; exact ⟨by omega, by omega⟩
  have hcatL : ∀ y, y ∈ regQubitSet lay.cat → y ∈ L := fun y hy => hcat hy
  cases o with
  | cnot c t' => exact ⟨hSL _ (h1 c (by simp [KOp.qubits])), hSL _ (h1 t' (by simp [KOp.qubits]))⟩
  | tof a b t' =>
    exact ⟨hSL _ (h1 a (by simp [KOp.qubits])), hSL _ (h1 b (by simp [KOp.qubits])),
      hSL _ (h1 t' (by simp [KOp.qubits]))⟩
  | kick q θ =>
    have hq := hSL q (h1 q (by simp [KOp.qubits]))
    have := sf_N2b_site p lay q θ hW hsite.1 hsite.2
    rw [sf_lowKick_gadget] at this
    show (sf_kickBody p lay q θ).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, Finset.mem_singleton] at hy' ⊢
    rcases hy' with ((h | h) | h)
    · subst h; exact Or.inl hq
    · exact Or.inl (hcatL y h)
    · exact Or.inr h
  | kreg Q s c =>
    obtain ⟨⟨hnd, hside⟩, hm⟩ := h2 Q s c rfl
    have hcat' : p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width := by
      cases f with
      | b3 => exact absurd rfl hf
      | b2u => exact absurd rfl (hnoreg rfl _ ho Q s c)
      | b2r k => have hs' : p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width := hs; exact hs'
    have hpos := sf_mstar_pos p f
    have := sf_N2b_reg p lay Q s c hW hcat'.1 hcat'.2 (by omega)
    rw [sf_lowKreg_gadget] at this
    show (sf_kregBody p lay Q s c).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, List.mem_toFinset] at hy' ⊢
    rcases hy' with (h | h) | h
    · rcases hside with hU | hV
      · exact Or.inl (hUV y (List.mem_append_left _ (hU y h)))
      · exact Or.inl (hUV y (List.mem_append_right _ (hV y h)))
    · exact Or.inl (hcatL y h)
    · exact Or.inr h
  | child θ X Z => trivial
  | cchild c θ X Z => trivial

/-- **site**, with the loose fit. -/
theorem site_proofL (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : k2LooseFits f k.p k.lay) (hhost : k.lay.tFresh = false)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (L : Finset ℕ)
    (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L) (hc : ∀ c, ctrl = some c → c ∈ L ∧ k.lay.t ∈ L)
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint L (regQubitSet k.lay.car))
    (hB : B2uWidthsOK f x.width z.width) :
    sf_LW P.negation (siteS P t Lw k 1 s ctrl phi x z) L k.lay.car.width := by
  set tc := if ctrl.isSome then k.lay.t else k.lay.tIdle with htc
  have hg : siteS P t Lw k 1 s ctrl phi x z = opsLow (.gadget k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    unfold siteS
    rw [hσ]
    simp only [siteK, real_gadget k f hf hmode, KRun.tWindow, hhost, Bool.false_and, Bool.false_eq_true, ite_false, ite_self]
    rfl
  rw [hg]
  apply opsLow_LW _ _ _ _ hcar
  refine opsSupp_of_OKoL f k.p k.lay L _ (sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
  · intro q hq
    rcases hq with hq | hq | ⟨h1, h2⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact hx (List.mem_toFinset.2 hq)
      · exact hz (List.mem_toFinset.2 hq)
    · exact (hc q hq).1
    · obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 h1
      rw [h2, sf_cfg_t, htc, ite_eq_left h1]
      exact (hc c hcs).2
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hx (List.mem_toFinset.2 hq)
    · exact hz (List.mem_toFinset.2 hq)
  · intro o ho
    obtain ⟨h1, h2⟩ := lk_siteOps_ok P hP t (f.config k.p tc) 1 ctrl phi x z o ho
    rw [config_mstar] at h2
    exact ⟨h1, h2⟩
  · intro hb o ho Q sg c
    subst hb
    exact peakNodes.siteNoKreg P hP t k.p tc 1 ctrl phi x z hB o ho Q sg c

section QFTL

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun) (s : KScope)

/-- The cut middle walks exactly `carries` above every live set it fits (`MidWalkK`), any tree and lowerer. -/
theorem midCut_walkL (hAdm : P.Admissible) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : k2LooseFits f k.p k.lay) (Lw' : PhaseProductLowerer) (hneg : Lw'.policy.negation = P.negation) :
    QubitCount.PQ5.MidWalkK Lw' (midCut P t Lw k s) k.lay.car.width (regQubitSet k.lay.cat)
      (regQubitSet k.lay.car) := by
  intro _ phi x z hws hphi h1 h2 Ls hx hz _ hCs hKs
  rw [hneg]
  have hcw : 0 < k.lay.car.width := by
    obtain ⟨hW, -, hs⟩ := hfit
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => have hs' : k.p.W - 3 ≤ k.lay.cat.width ∧ k.p.W - 3 ≤ k.lay.car.width := hs; omega
    | b2r j => have hs' : k.p.W ≤ k.lay.cat.width ∧ k.p.W - 2 ≤ k.lay.car.width := hs; omega
  have hKs' : _root_.Disjoint Ls (regQubitSet k.lay.car) := hKs.symm
  unfold midCut
  split_ifs with hwB
  · have hS_eq : prodS P t Lw k s phi x z =
        opsLow (.gadget k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      unfold prodS; rw [hσ]; simp only [real_gadget k f hf hmode]; rfl
    rw [hS_eq]
    have hsup : sf_OpsSupp k.p k.lay Ls (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      refine opsSupp_of_OKoL f k.p k.lay Ls _ (sf_S (f.config k.p k.lay.tIdle) none x.active z.active)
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

end QFTL

/-- **qft, any tree and lowerer** whose product plans lower to the middle and whose policy is admissible with `P`'s
negation (the policy board: `planIsMiddle_policy`). -/
theorem qft_genL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : k2LooseFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    WellFormed (lowerQFTK P t Lw k s r h) true L ∧ after (lowerQFTK P t Lw k s r h) true L = L ∧
      peak (scratchFor P.negation) (lowerQFTK P t Lw k s r h) true L =
        L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw]
  obtain ⟨a, pk, w⟩ := QubitCount.PQ5.qftPeak_claimK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walkL P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL r h L hr hres hcat hcar.symm
  rw [← hneg]
  exact ⟨w, a, pk⟩

/-- **qftPre, any tree and lowerer** (as `qft_gen`). -/
theorem qftPre_genL (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : k2LooseFits f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ) (hw2 : 2 ≤ r.width)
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
    (midCut_walkL P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL _ _ r.active h.explicitWorkspace (L ∪ allocBits r 1)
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

/-- The policy instances. -/
theorem qft_proofL (P : ShorLoweringPolicy) (hAdm : P.Admissible) (k : KRun) (s : KScope) (f : Form)
    (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3) (hfit : k2LooseFits f k.p k.lay)
    (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    WellFormed (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L ∧
      after (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L = L ∧
      peak (scratchFor P.negation) (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L =
        L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0) :=
  qft_genL P .bands (ofPolicyShaved P) (planIsMiddle_policy P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hr hres
    hcat hcar hw

theorem qftPre_proofL (P : ShorLoweringPolicy) (hAdm : P.Admissible) (k : KRun) (s : KScope) (f : Form)
    (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3) (hfit : k2LooseFits f k.p k.lay)
    (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ) (hw2 : 2 ≤ r.width)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    kW P.negation (lowerQFTK P .bands (ofPolicyShaved P) k s r h) (L ∪ allocBits r 1) L
      (L.card + (2 + k.lay.car.width)) :=
  qftPre_genL P .bands (ofPolicyShaved P) (planIsMiddle_policy P) hAdm rfl hAdm k s f hσ hmode hf hfit r h L hw2
    hr hres hcat hcar hw

/-- Every non-AF-B3 form of a kicked scope fits its run's layout loosely (`4 ≤ W`). -/
theorem k2_looseFits_runLayout (σ : KScopes) (p : KParams) (base : ℕ) (host : Option ℕ) (s : KScope) (f : Form)
    (hσ : σ s = some f) (hf : f ≠ .b3) (hW : 4 ≤ p.W) : k2LooseFits f p (runLayout σ p base host) := by
  have hs : s ∈ KScope.all := by cases s <;> simp [KScope.all]
  unfold runLayout
  generalize hB2 : List.any KScope.all _ = b2
  generalize hR : KScopes.anyB2r σ = r
  have key : b2 = true := by
    rw [← hB2, List.any_eq_true]
    refine ⟨s, hs, ?_⟩
    rw [hσ]
    cases f <;> simp_all
  subst key
  refine ⟨hW, Reference.interval_disjoint_of_end_le (le_refl _), ?_⟩
  cases r with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, KLayout.above, sf_width_interval_lk]
    cases f with
    | b2r j => exact ⟨le_refl _, le_refl _⟩
    | b2u => omega
    | b3 => trivial
  | false =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, KLayout.above, sf_width_interval_lk]
    cases f with
    | b2r j =>
      exfalso
      rw [KScopes.anyB2r, List.any_eq_false] at hR
      have := hR s hs
      rw [hσ] at this
      simp at this
    | b2u => exact ⟨le_refl _, le_refl _⟩
    | b3 => trivial

end Shor.AF.SF17p
