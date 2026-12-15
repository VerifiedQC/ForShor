import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardQFT
import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5N2
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickPeak
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrect
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrectTree
import ForShor.ShorVerification.Submission.ShaveQuotientKickStepsCert

/-!
# P-Q5s: the quotient board with a kick leaf or primitive (lane Q, by hand)

The four statements of `Submission/ShaveQuotientKickStepsCert.lean`, closed for every policy (and tree):

* `AF.Quotient.quotientSemiclassicalKickCorrectAny P`, `quotientTreeSemiclassicalKickCorrectAny P t`: P-Q5 C1's proofs
  (policy and tree), which never used `familiesOnly`, restated for every scope set.
* `AF.Quotient.quotientSemiclassicalKickStepsPeak2048 P`, `quotientTreeSemiclassicalKickStepsPeak2048 P t`:
  - **the walk** (`sk_peak_reserved`) is C2's (P-Q5) with kicked steps. Every round returns the base set, the
    catalyst and the hosted transient, and peaks at `max 14 (2 + carries)` above them:
    - Steps 1, 2, 5's kicked sites walk at most `carries` (`sk8_site_LW`, lane K's `site_proof` under `WFit`);
    - their QFTs walk exactly `2 + carries` when kicked (lane K's `qft_gen` under `WFit`, `sk8_QFT`);
    - W1's window is 14 (C2-N9), and the lower bound is Step 1's inverse work QFT (`sk_N8lb`).
  - **`WFit`**: a run that mixes AF-B2u and AF-B2r scopes lays out AF-B2r's catalyst, so an AF-B2u site sits on a
    wider catalyst than its own. The walks need only the gradient's lower bounds.
  - **The printed board** starts from the base set and the catalyst, with the transient not yet live, so its peak is
    at most the walk's (`mlow_mono`).
* The tree's walk is the policy's, twinned (`…Tq`: `ofTreeShaved P t`, Q20's `…T` nodes, the tree plan `hmidT`).
-/

set_option autoImplicit false

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17 Shor.AF.SF17p
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4b_eq sf_C2_N4c sf_LW_mono sf_LWEq.toLW
  sf5_lowKOps_t)

/-- What a kicked scope of form `f` needs of the run's layout. -/
def WFit (f : Form) (p : KParams) (lay : KLayout) : Prop :=
  4 ≤ p.W ∧ p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width ∧
    ∀ j, f = .b2r j → p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width

theorem WFit.of_fits {f : Form} {p : KParams} {lay : KLayout} (hf : f ≠ .b3) (h : LayoutFits f p lay) :
    WFit f p lay := by
  obtain ⟨hW, -, hs⟩ := h
  cases f with
  | b3 => exact absurd rfl hf
  | b2u =>
    have hs' : lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width := hs
    exact ⟨hW, by omega, hs'.2, fun j hj => by cases hj⟩
  | b2r k =>
    have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs
    exact ⟨hW, by omega, by omega, fun j _ => ⟨hs'.1.ge, hs'.2⟩⟩

/-- `opsSupp_of_OKo` under `WFit`. -/
theorem opsSupp_of_OKoW (f : Form) (p : KParams) (lay : KLayout) (L : Finset ℕ) (ops : List KOp) (S : ℕ → Prop)
    (U V : List ℕ) (hf : f ≠ .b3) (hfit : WFit f p lay) (hcat : regQubitSet lay.cat ⊆ L)
    (hSL : ∀ q, S q → q ∈ L) (hUV : ∀ q, q ∈ U ++ V → q ∈ L)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ sf_OKo S U V (f.mstar p) o)
    (hnoreg : f = .b2u → ∀ o ∈ ops, ∀ Q s c, o ≠ .kreg Q s c) :
    sf_OpsSupp p lay L ops := by
  intro o ho
  obtain ⟨hc, h⟩ := hops o ho
  obtain ⟨h1, h2⟩ := h hc
  obtain ⟨hW, hcw, hrw, hr⟩ := hfit
  have hsite : p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := ⟨hcw, hrw⟩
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
      | b2r k => exact hr k rfl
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

/-- **A kicked macro site under `WFit`**: lane K's `site_proof`. -/
theorem site_W (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : WFit f k.p k.lay) (hhost : k.lay.tFresh = false)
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
  refine opsSupp_of_OKoW f k.p k.lay L _ (sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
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

/-- `midCut_walk` under `WFit`. -/
theorem midCut_walkW (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (hAdm : P.Admissible) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : WFit f k.p k.lay) (Lw' : PhaseProductLowerer) (hneg : Lw'.policy.negation = P.negation) :
    QubitCount.PQ5.MidWalkK Lw' (midCut P t Lw k s) k.lay.car.width (regQubitSet k.lay.cat)
      (regQubitSet k.lay.car) := by
  intro _ phi x z hws hphi h1 h2 Ls hx hz _ hCs hKs
  rw [hneg]
  have hcw : 0 < k.lay.car.width := by
    obtain ⟨hW, -, hs, -⟩ := hfit
    omega
  have hKs' : _root_.Disjoint Ls (regQubitSet k.lay.car) := hKs.symm
  unfold midCut
  split_ifs with hwB
  · have hS_eq : prodS P t Lw k s phi x z =
        opsLow (.gadget k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      unfold prodS; rw [hσ]; simp only [real_gadget k f hf hmode]; rfl
    rw [hS_eq]
    have hsup : sf_OpsSupp k.p k.lay Ls (prodOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      refine opsSupp_of_OKoW f k.p k.lay Ls _ (sf_S (f.config k.p k.lay.tIdle) none x.active z.active)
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

/-- **A kicked QFT under `WFit`**: lane K's `qft_gen`. -/
theorem qft_W (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (hpl : PlanIsMiddle Lw)
    (hAdmL : Lw.policy.Admissible) (hneg : Lw.policy.negation = P.negation) (hAdm : P.Admissible)
    (k : KRun) (s : KScope) (f : Form) (hσ : k.σ s = some f) (hmode : k.mode = .gadget) (hf : f ≠ .b3)
    (hfit : WFit f k.p k.lay) (r : ExtReg) (h : Lw.QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hcat : regQubitSet k.lay.cat ⊆ L) (hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car))
    (hw : r.width < bigMstar) :
    WellFormed (lowerQFTK P t Lw k s r h) true L ∧ after (lowerQFTK P t Lw k s r h) true L = L ∧
      peak (scratchFor P.negation) (lowerQFTK P t Lw k s r h) true L =
        L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0) := by
  rw [lowerQFTK_cut P t Lw k s hpl f hσ r h hw]
  obtain ⟨a, pk, w⟩ := QubitCount.PQ5.qftPeak_claimK Lw _ _ k.lay.car.width _ _ (hpl _ _)
    (midCut_walkW P t Lw k s hAdm f hσ hmode hf hfit Lw hneg) hAdmL r h L hr hres hcat hcar.symm
  rw [← hneg]
  exact ⟨w, a, pk⟩

end Shor.AF.Quotient.PQ5s


/-! # P-Q5s: the quotient board with kicked steps (lane Q) — layout and setup -/

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_KFits sf_N3_top sf_N3_gen sf_N3_interval_mem sf_N3_own_mem)

theorem sk_lay (σ : KScopes) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0) (hf0 : f0 ≠ .b3) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (mode : KMode) :
    (j5Run σ p RL mode).lay = KLayout.above (layoutTop RL) (stepsCat σ p.W) (stepsCar σ p.W) (some (scratchHost RL)) := by
  show runLayout σ p (layoutTop RL) (some (scratchHost RL)) = _
  unfold runLayout stepsCat stepsCar
  dsimp only
  split_ifs with h1 h2
  · exfalso
    simp only [Bool.not_eq_true', List.any_eq_false] at h1
    have := h1 s0 (by cases s0 <;> simp [KScope.all])
    rw [hs0] at this
    cases f0 with
    | b3 => exact hf0 rfl
    | b2u => simp at this
    | b2r _ => simp at this
  · exfalso
    simp only [Bool.not_eq_true', List.any_eq_false] at h1
    have := h1 s0 (by cases s0 <;> simp [KScope.all])
    rw [hs0] at this
    cases f0 with
    | b3 => exact hf0 rfl
    | b2u => simp at this
    | b2r _ => simp at this
  all_goals rfl

/-- Every kicked scope of a run without AF-B3 fits the run's layout (`WFit`). -/
theorem sk_wfit (σ : KScopes) (hnb3 : ∀ s, σ s ≠ some .b3) (p : KParams) (hW : 4 ≤ p.W)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (mode : KMode) (s : KScope) (f : Form) (hs : σ s = some f) :
    WFit f p (j5Run σ p RL mode).lay := by
  have hf : f ≠ .b3 := fun h => hnb3 s (h ▸ hs)
  rw [sk_lay σ s f hs hf p RL mode]
  simp only [WFit, KLayout.above, Reg.interval, Reg.width, List.length_map, List.length_range, stepsCat, stepsCar]
  by_cases ha : σ.anyB2r = true
  · simp only [ha, ite_true]
    exact ⟨hW, by omega, by omega, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  · simp only [ha, Bool.false_eq_true, ite_false]
    refine ⟨hW, le_rfl, le_rfl, fun j hj => ?_⟩
    exfalso; apply ha
    unfold KScopes.anyB2r
    rw [List.any_eq_true]
    exact ⟨s, by cases s <;> simp [KScope.all], by rw [hs, hj]⟩

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_N3_top sf_N3_gen sf_N3_interval_mem sf_N3_own_mem)

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

/-- **SK-N3** (C2-N3 for any run with a gadget scope; catalyst width `stepsCat`). The 2048-bit numerals and the live-set facts every later node needs, from the `F` hypothesis:
`|L0| = 4398 + W`; the multiplier space of `L0` (the scratch is idle: an empty scratch register); `m >= 1` rounds;
`work` has 2347 qubits; the catalyst is inside `L0`, the carries are outside `L0` and the reserves; W1's layout
is a `Step4Layout` whose clean qubits `F..F+13` are outside `L0`. -/
theorem sk_N3 (P : ShorLoweringPolicy) (σ : KScopes) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (hf0 : f0 ≠ .b3) (p : KickLower.KParams) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    (sfL0).card = 4398 + stepsCat σ p.W ∧
    QubitCount.MulSpace (sfRL).data (sfRL).work (ExtReg.ofReg Reg.empty) (sfRL).flag sfC (sfL0) ∧
    0 < regSize (sfRL).x.active ∧
    0 < regSize (sfRL).data.active ∧
    regSize (sfRL).work.active = 2347 ∧
    regQubitSet (sfK).lay.cat ⊆ sfL0 ∧
    _root_.Disjoint (sfL0 ∪ (regQubitSet ((sfRL).data.grow 1).reserve ∪ regQubitSet (sfRL).work.reserve))
      (regQubitSet (sfK).lay.car) ∧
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
  have hlay := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have hcat : (sfK).lay.cat = Reg.interval (KickBoards.layoutTop (sfRL)) (stepsCat σ p.W) := by rw [hlay]; rfl
  have hcar : (sfK).lay.car = Reg.interval (KickBoards.layoutTop (sfRL) + stepsCat σ p.W) (stepsCar σ p.W) := by
    rw [hlay]; rfl
  have hcw : regSize (sfK).lay.cat = stepsCat σ p.W := by rw [hcat]; exact regSize_interval _ _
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
      q < KickBoards.layoutTop (sfRL) + stepsCat σ p.W := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf_N3_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet (sfK).lay.car, KickBoards.layoutTop (sfRL) + stepsCat σ p.W ≤ q := by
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
  have hLtop : ∀ q ∈ sfL0, q < KickBoards.layoutTop (sfRL) + stepsCat σ p.W := by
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
  refine ⟨by have h1 := hcard; rw [hdg, hww, hcw] at h1; omega, hMul, hxpos, by have := hdw; omega, hww, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.subset_union_right
  · rw [Finset.disjoint_left]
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


end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

/-- **SK-N3t.** The transient (the scratch's first qubit) is outside the base set, the catalyst and the carries,
below `F` and outside the reserves; with it the live set is `L0 ∪ {t}`, one larger, and still a multiplication's. -/
theorem sk_N3t (P : ShorLoweringPolicy) (σ : KScopes) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (hf0 : f0 ≠ .b3) (p : KickLower.KParams) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N)
    (hF : ∀ q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    (sfK).lay.t = scratchHost (sfRL) ∧ (sfK).lay.tFresh = false ∧
    (sfK).lay.t ∉ sfL0 ∧ (sfK).lay.t ∉ regQubitSet (sfK).lay.car ∧ (sfK).lay.t < F ∧
    (sfK).lay.t ∉ regQubitSet ((sfRL).data.grow 1).reserve ∧ (sfK).lay.t ∉ regQubitSet (sfRL).work.reserve := by
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
  have hmod := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  have hL := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have ht : (sfK).lay.t = scratchHost (sfRL) := by rw [hL]; rfl
  have htf : (sfK).lay.tFresh = false := by rw [hL]; rfl
  have hsw : 2 ≤ regSize (sfRL).scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]; omega
  have htS : scratchHost (sfRL) ∈ (sfRL).scratch.active.qubits := SF16.sf_scratchHost_mem (sfRL) hsw
  have htO : scratchHost (sfRL) ∈ QubitCount.ownSet (sfRL).scratch :=
    QubitCount.active_sub_own _ (QubitCount.mem_regQubitSet.2 htS)
  have httop : scratchHost (sfRL) < KickBoards.layoutTop (sfRL) :=
    SF16.sf_layoutTop_gt (sfRL) _ (Or.inr (Or.inr (Or.inr (Or.inl (SF16.sf_active_sub _ _ htS)))))
  have hcat : ∀ q ∈ regQubitSet (sfK).lay.cat, KickBoards.layoutTop (sfRL) ≤ q := by
    intro q hq
    rw [hL] at hq
    rw [QubitCount.mem_regQubitSet] at hq
    exact (Shor.AF.Quotient.PQ5.sf_N3_interval_mem.1 hq).1
  have hcar : ∀ q ∈ regQubitSet (sfK).lay.car, KickBoards.layoutTop (sfRL) ≤ q := by
    intro q hq
    rw [hL] at hq
    rw [QubitCount.mem_regQubitSet] at hq
    have := (Shor.AF.Quotient.PQ5.sf_N3_interval_mem.1 hq).1
    omega
  have hcx : sfC ∈ regQubitSet (sfRL).x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst _root_.Shor.Reference.m2048
    rw [this]; exact List.mem_cons_self
  have hyA := QubitCount.yGrow_active_sub (sfRL).data
  have hyR := QubitCount.yGrow_reserve_sub (sfRL).data
  refine ⟨ht, htf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    intro hm
    rcases Finset.mem_union.1 hm with hm | hm
    · simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact Finset.disjoint_left.mp hxs (hm ▸ QubitCount.active_sub_own _ hcx) htO
      · exact Finset.disjoint_left.mp hys (hyA hm) htO
      · exact Finset.disjoint_left.mp hws (QubitCount.active_sub_own _ hm) htO
      · have h' := hm ▸ htO
        exact hfs h'
    · have := hcat _ hm; omega
  · rw [ht]; intro hm; have := hcar _ hm; omega
  · rw [ht]
    apply hF
    simp only [layoutQubits, List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inr (SF16.sf_active_sub _ _ htS))))
  · rw [ht]; intro hm; exact Finset.disjoint_left.mp hys (hyR hm) htO
  · rw [ht]; intro hm; exact Finset.disjoint_left.mp hws (QubitCount.reserve_sub_own _ hm) htO

/-- `MulSpace` grows by a qubit outside the three reserves. -/
theorem mulSpace_insert {D W S : ExtReg} {flag c : ℕ} {L : Finset ℕ} (h : QubitCount.MulSpace D W S flag c L) (q : ℕ)
    (hD : q ∉ regQubitSet (D.grow 1).reserve) (hW : q ∉ regQubitSet W.reserve) (hS : q ∉ regQubitSet S.reserve) :
    QubitCount.MulSpace D W S flag c (insert q L) :=
  { ctrl_mem := Finset.mem_insert_of_mem h.ctrl_mem
    flag_mem := Finset.mem_insert_of_mem h.flag_mem
    data_live := h.data_live.trans (Finset.subset_insert _ _)
    work_live := h.work_live.trans (Finset.subset_insert _ _)
    scratch_live := h.scratch_live.trans (Finset.subset_insert _ _)
    data_res := Finset.disjoint_insert_left.2 ⟨hD, h.data_res⟩
    work_res := Finset.disjoint_insert_left.2 ⟨hW, h.work_res⟩
    scratch_res := Finset.disjoint_insert_left.2 ⟨hS, h.scratch_res⟩
    data_work := h.data_work
    data_scratch := h.data_scratch
    work_scratch := h.work_scratch }

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4a sf_C2_N4d sf_C2_N4e sf_C2_N6b sf8_seq3 sf8_adj sf8_IQFT
  sf8_Hreg_LW sf8_strip_LW sf8_plainQFT sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq
  sf8_macro_qft)

/-- The facts a kick-form step needs of its run and its live set `L`: no AF-B3 scope, the gadgets, the hosted
transient live, the catalyst live, the carries apart from `L` and the data / work reserves. -/
structure SKCtx (σ : KScopes) (p : KParams) (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) : Prop where
  nb3 : ∀ s, σ s ≠ some .b3
  W4 : 4 ≤ p.W
  hosted : (j5Run σ p RL .gadget).lay.tFresh = false
  t_mem : (j5Run σ p RL .gadget).lay.t ∈ L
  cat_sub : regQubitSet (j5Run σ p RL .gadget).lay.cat ⊆ L
  car_apart : _root_.Disjoint (L ∪ (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve))
    (regQubitSet (j5Run σ p RL .gadget).lay.car)

/-- A macro site of a kick-form step: `carries` above `L`. -/
theorem sk8_site_LW (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate) (hG : KickLower.macroArgs? G = some (ctrl, φ, x, z))
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (hX : regQubitSet x ⊆ L) (hZ : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L) (hxw : x.width < bigMstar) (hzw : z.width < bigMstar) :
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) G hws) L (KickBoards.j5Run σ p RL .gadget).lay.car.width := by
  have hstrip : sf_LW P.negation (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl φ x z false false)) L
      (KickBoards.j5Run σ p RL .gadget).lay.car.width :=
    sf_LW_mono (sf8_strip_LW P P.negation ctrl φ x z L hX hZ hc) (Nat.zero_le _)
  cases G with
  | seq U V =>
    simp only [KickLower.lowerGateK, hG]
    cases hcls : (KickBoards.j5Classifier RL).site ctrl x z with
    | none => exact hstrip
    | some s =>
      simp only
      cases hs : σ s with
      | none =>
        have e : siteS P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 s ctrl φ x z =
            lowerOps (ofPolicyShaved P) (stripOps 1 ctrl φ x z false false) := by
          unfold siteS; simp only [KickBoards.j5Run, hs]
        rw [e]; exact hstrip
      | some f =>
        have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
        exact site_W P hAdm .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf
          (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) C.hosted ctrl φ x z L hX hZ
          (fun c hc' => ⟨hc c hc', C.t_mem⟩) C.cat_sub
          (Finset.disjoint_of_subset_left Finset.subset_union_left C.car_apart)
          (fun _ => ⟨hxw, hzw⟩)
  | _ => simp [KickLower.macroArgs?] at hG

/-- A QFT of a kick-form step (its register live, its reserve not): `2 + carries` above `L`; exactly that when
kicked on a register of at least two qubits. -/
theorem sk8_QFT (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (r : ExtReg) (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r))
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hsub : regQubitSet r.reserve ⊆ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve)
    (hw : r.width < bigMstar) :
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
  have hplain := sf_LW_mono (sf8_plainQFT P hAdm r h L hr hres)
    (show 2 ≤ 2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width by omega)
  cases hc : (KickBoards.j5Classifier RL).qft r with
  | none => simp only [KickLower.lowerGateK, hc]; exact hplain
  | some s =>
    simp only [KickLower.lowerGateK, hc]
    cases hs : σ s with
    | none =>
      have e : KickLower.lowerQFTK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) s r h =
          (ofPolicyShaved P).lowerQFT r h := by
        simp only [KickLower.lowerQFTK, KickBoards.j5Run, hs]
      rw [e]; exact hplain
    | some f =>
      have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
      have hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (KickBoards.j5Run σ p RL .gadget).lay.car) :=
        Finset.disjoint_of_subset_left (Finset.union_subset_union (Finset.Subset.refl _) hsub) C.car_apart
      obtain ⟨w, a, pk⟩ := qft_W P .bands (ofPolicyShaved P) (SF17p.planIsMiddle_policy P) hAdm rfl hAdm
        (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) r h L hr hres
        C.cat_sub hcar hw
      refine ⟨w, a, ?_⟩
      rw [pk]
      split <;> omega

/-- The kicked QFT's exact walk (for the lower bound). -/
theorem sk8_QFT_eq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (s : KScope) (f : Form) (hs : σ s = some f)
    (r : ExtReg) (h : (ofPolicyShaved P).GateWorkspaceOK (Gate.QFT r)) (hcls : (KickBoards.j5Classifier RL).qft r = some s)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hsub : regQubitSet r.reserve ⊆ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve)
    (hw : r.width < bigMstar) (hw2 : 2 ≤ r.width) :
    sf_LWEq P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
  simp only [KickLower.lowerGateK, hcls]
  have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
  have hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (KickBoards.j5Run σ p RL .gadget).lay.car) :=
    Finset.disjoint_of_subset_left (Finset.union_subset_union (Finset.Subset.refl _) hsub) C.car_apart
  obtain ⟨w, a, pk⟩ := qft_W P .bands (ofPolicyShaved P) (SF17p.planIsMiddle_policy P) hAdm rfl hAdm
    (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) r h L hr hres
    C.cat_sub hcar hw
  exact ⟨w, a, by rw [pk, ite_eq_left hw2]⟩

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4a sf_C2_N4d sf_C2_N4e sf8_seq3 sf8_adj sf8_IQFT
  sf8_Hreg_LW sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq sf8_macro_qft)

/-- **SK-N8.** Steps 1, 2 and 5 in kick form (sites and QFTs kicked or not, any gadget form), from a live set `L`
with the hosted transient and the catalyst: each returns `L` and peaks at most `2 + carries` above it. -/
theorem sk_N8 (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (C : SKCtx σ p RL L)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hdw : (RL.data.grow 1).width < bigMstar) (hww : RL.work.width < bigMstar)
    (hdA : RL.data.active.width < bigMstar) (hdG : (RL.data.grow 1).active.width < bigMstar)
    (hwA : RL.work.active.width < bigMstar)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ∧
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ∧
    sf_LW P.negation (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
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
    have f2 := sk8_site_LW P hAdm σ p RL L C (some c) _ RL.data.active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h1.2.1 hMul.data_active_live hMul.work_live hcL hdA hwA
    have f3 := sk8_QFT P hAdm σ p RL L C hmod.step1Workspace.zExt h1.2.2 hMul.work_live hMul.work_res Finset.subset_union_right hww
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := sk8_QFT P hAdm σ p RL L C hmod.step2Workspace.zExt h2.1 hMul.data_live hMul.data_res Finset.subset_union_left hdw
    have f2 := sk8_site_LW P hAdm σ p RL L C none _ RL.work.active (RL.data.grow 1).active _
      (sf8_macro_u _ _ _ _) h2.2.1 hMul.work_live hMul.data_live (fun c' hc' => by cases hc') hwA hdG
    have f3 := sk8_QFT P hAdm σ p RL L C hmod.step2Workspace.zExt h2.2.2 hMul.data_live hMul.data_res Finset.subset_union_left hdw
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
    have f2 := sk8_site_LW P hAdm σ p RL L C (some c) _ (RL.data.grow 1).active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h5.2.1 hMul.data_live hMul.work_live hcL hdG hwA
    have f3 := sk8_QFT P hAdm σ p RL L C hmod.step5Workspace.zExt h5.2.2 hMul.work_live hMul.work_res Finset.subset_union_right hww
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- **SK-N8lb.** Step 1's peak reaches `|L| + 2 + carries` (its inverse work QFT is kicked). -/
theorem sk_N8lb (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (C : SKCtx σ p RL L) (fw : Form) (hσw : σ .qftWork = some fw)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (_hdw : (RL.data.grow 1).width < bigMstar) (hww : RL.work.width < bigMstar)
    (hdA : RL.data.active.width < bigMstar) (_hdG : (RL.data.grow 1).active.width < bigMstar)
    (hwA : RL.work.active.width < bigMstar)
    (hwk : 2 ≤ RL.work.width)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  rw [show KickLower.lowerGateK P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P .bands (ofPolicyShaved P) (KickBoards.j5Run σ p RL .gadget) 1
    (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
  have f2 := sk8_site_LW P hAdm σ p RL L C (some c) _ RL.data.active RL.work.active _
    (sf8_macro_c _ _ _ _ _) h1.2.1 hMul.data_active_live hMul.work_live hcL hdA hwA
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hq : (KickBoards.j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [KickBoards.j5Classifier, e1]
  obtain ⟨w6, a6, p6⟩ := sk8_QFT_eq P hAdm σ p RL L C .qftWork fw hσw hmod.step1Workspace.zExt h1.2.2 hq
    hMul.work_live hMul.work_res Finset.subset_union_right hww hwk
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := QubitCount.scratchFor P.negation) w6 a6
  rw [sf8_IQFT]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2.2.1]
  simp only [QubitCount.peak, Bool.not_true, hbk, p6]
  rfl


end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4c sf_C2_N7c sf_C2_N9 sf_C2_N10 sf_C2_N10lb sf_C2_N11a
  sf_C2_N11b sf_C2_N12 sf_C2_N12lb)

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

set_option hygiene false in
local notation "sfL1" => insert (sfK).lay.t sfL0

/-- **SK-N13 (reserved transient).** The kick-form quotient board with kicked steps, walked from the base set, the
catalyst and the hosted transient: every round returns that set, and the peak is its size plus
`max 14 (2 + carries)`. -/
theorem sk_peak_reserved (P : ShorLoweringPolicy) (hAdm : P.Admissible)
    (hS : SupportStmt) (σ : KScopes) (hnb3 : ∀ s, σ s ≠ some .b3) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (fw : Form) (hσw : σ .qftWork = some fw) (p : KParams) (hW4 : 4 ≤ p.W)
    (inst : ShorOrderFindingInstance) (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    MLowGate.after (quotientSemiclassicalK P σ p inst _root_.Shor.Reference.m2048 F) sfL1 = sfL1 ∧
    (quotientSemiclassicalK P σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation sfL1 =
      4399 + stepsCat σ p.W + max 14 (2 + stepsCar σ p.W) := by
  have hf0 : f0 ≠ .b3 := fun h => hnb3 s0 (h ▸ hs0)
  obtain ⟨hcard, hMul0, hx0, hd0, hwk, hcat0, hcar0, h4l, hlive0, hfresh0⟩ :=
    sk_N3 P σ s0 f0 hs0 hf0 p inst F hN hOdd hF
  obtain ⟨-, hhost, htL0, htcar, htF, htD, htW⟩ := sk_N3t P σ s0 f0 hs0 hf0 p inst F hN hF
  obtain ⟨hdW, hwW, -, -⟩ := QubitCount.reference_widths_2048 hN
  have hL := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have hcarw : (sfK).lay.car.width = stepsCar σ p.W := by
    rw [hL]; exact regSize_interval _ _
  -- the live set with the transient
  have hcard1 : (sfL1).card = 4399 + stepsCat σ p.W := by
    rw [Finset.card_insert_of_notMem htL0, hcard]; omega
  have hE' : regQubitSet (ExtReg.ofReg Reg.empty).reserve = ∅ := by
    simp [ExtReg.ofReg, regQubitSet, Reg.empty]
  have hMul : QubitCount.MulSpace (sfRL).data (sfRL).work (ExtReg.ofReg Reg.empty) (sfRL).flag sfC sfL1 :=
    mulSpace_insert hMul0 _ htD htW (by rw [hE']; exact Finset.notMem_empty _)
  have C : SKCtx σ p (sfRL) sfL1 :=
    { nb3 := hnb3, W4 := hW4, hosted := hhost, t_mem := Finset.mem_insert_self _ _
      cat_sub := hcat0.trans (Finset.subset_insert _ _)
      car_apart := by
        rw [Finset.insert_union]
        exact Finset.disjoint_insert_left.2 ⟨htcar, hcar0⟩ }
  have hlive : ∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q ∈ sfL1 :=
    fun q hq => Finset.mem_insert_of_mem (hlive0 q hq)
  have hfresh : ∀ q, F ≤ q → q < F + 2 + indexWidth (sfRL).work.active.qubits.length → q ∉ sfL1 := by
    intro q h1 h2 hq
    rcases Finset.mem_insert.1 hq with hq | hq
    · subst hq; omega
    · exact hfresh0 q h1 h2 hq
  -- widths
  have hdA : regSize (sfRL).data.active = 2048 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdW
  have hcap1 : (sfRL).data.CanGrow 1 := le_trans (by norm_num)
    (PhaseProductLowerer.Reference.reference_layoutOK (L := ofPolicyShaved P) inst _root_.Shor.Reference.m2048).modMul.1
  have hdG : regSize ((sfRL).data.grow 1).active = 2049 := by
    have := ExtReg.width_grow (sfRL).data 1 hcap1
    show ((sfRL).data.grow 1).width = 2049
    rw [this]; show regSize (sfRL).data.active + 1 = 2049
    omega
  have hwA : regSize (sfRL).work.active = 2347 := hwk
  have hbig : (2349 : ℕ) < bigMstar := by unfold bigMstar; norm_num
  have w1 : ((sfRL).data.grow 1).width < bigMstar := by show regSize _ < _; omega
  have w2 : (sfRL).work.width < bigMstar := by show regSize _ < _; omega
  have w3 : (sfRL).data.active.width < bigMstar := by show regSize _ < _; omega
  have w4 : ((sfRL).data.grow 1).active.width < bigMstar := by show regSize _ < _; omega
  have w5 : (sfRL).work.active.width < bigMstar := by show regSize _ < _; omega
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    sf_C2_N11b P σ p inst _root_.Shor.Reference.m2048 .gadget hd0
  have hcL : sfC ∈ sfL1 := hMul.ctrl_mem
  have hidx : indexWidth 2347 = 12 := by decide
  have hwk' : (sfRL).work.active.qubits.length = 2347 := hwk
  have hw : sf_LWEq P.negation (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) sfL1 14 := by
    have h9 := sf_C2_N9 hS P.negation inst.N F _ _ (sfRL).flag sfL1 h4l hlive hfresh
    rw [hwk', hidx] at h9
    exact h9
  set e := 2 + (sfK).lay.car.width with he
  have hrd : ∀ j, sf_LW P.negation (replace34 (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (U j))
        sfL1 (max 14 e) ∧
      (sfL1).card + max 14 e ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
        (replace34 (w1Ref (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 F) (U j)) true sfL1 := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    have e7 := sf_C2_N7c P .bands (ofPolicyShaved P) (sfK) 1 (KickBoards.j5Classifier (sfRL)) _ _ _ _ _ _ _ _ _ hj
    rw [hUj.trans e7]
    obtain ⟨f1, f2, f5⟩ := sk_N8 P hAdm σ p (sfRL) (ExtReg.ofReg Reg.empty) sfC sfL1 C hMul
      w1 w2 w3 w4 w5 _ _ _ _ hj.1 hj.2.1 hj.2.2.2.2
    have f1lb := sk_N8lb P hAdm σ p (sfRL) (ExtReg.ofReg Reg.empty) sfC sfL1 C fw hσw hMul
      w1 w2 w3 w4 w5 (by show 2 ≤ regSize (sfRL).work.active; omega) _ _ _ hj.1
    refine ⟨sf_LW_mono (sf_C2_N10 f1 f2 hw.toLW f5) (by omega), ?_⟩
    rcases le_total 14 e with hle | hle
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ sfL1 f1.2.1 f2.2.1 hw.2.1).1
      rw [max_eq_right hle]; exact f1lb
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ sfL1 f1.2.1 f2.2.1 hw.2.1).2
      rw [max_eq_left hle]; exact le_of_eq hw.2.2.symm
  have hqI : sf_LW P.negation I sfL1 0 := by
    rw [hI]
    have hqL : q ∈ sfL1 := hMul.data_active_live (by simp [regQubitSet, hq])
    exact (sf_C2_N4c P.negation (LowGate.X q) rfl sfL1 (by simpa [LowGate.usedQubits] using hqL)).toLW
  have hup := sf_C2_N12 P.negation I Z _ (fun j => replace34 (w1Ref (ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC sfL1 (max 14 e) (regSize (sfRL).x.active) hcL hZ rfl hqI
    (fun j => (hrd j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ (fun j => replace34 (w1Ref (ofPolicyShaved P) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC sfL1 (regSize (sfRL).x.active) hcL hZ rfl hqI.2.1
    (fun j => (hrd j).1.2.1) 0 hx0
  unfold quotientSemiclassicalK
  rw [hM, sf_C2_N11a]
  refine ⟨hup.1, ?_⟩
  unfold MLowGate.peakQubitsFor
  have : (sfL1).card + max 14 e = 4399 + stepsCat σ p.W + max 14 (2 + stepsCar σ p.W) := by
    rw [hcard1, he, hcarw]
  rw [← this]
  exact le_antisymm hup.2 (le_trans (hrd 0).2 hdn)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

/-- A larger starting set gives a larger set after, and a peak at least as large (`QubitCount.mono` for measured
circuits). -/
theorem mlow_mono (anc : LowGate → ℕ) :
    ∀ (g : MLowGate) {L L' : Finset ℕ}, L ⊆ L' → MLowGate.after g L ⊆ MLowGate.after g L' ∧
      MLowGate.peak anc g L ≤ MLowGate.peak anc g L'
  | .unitary g, _, _, h => QubitCount.mono anc g true h
  | .seq a b, _, _, h => by
    obtain ⟨a1, a2⟩ := mlow_mono anc a h
    obtain ⟨b1, b2⟩ := mlow_mono anc b a1
    exact ⟨b1, max_le_max a2 b2⟩
  | .measureReset _, _, _, h => ⟨Finset.insert_subset_insert _ h, Finset.card_le_card (Finset.insert_subset_insert _ h)⟩
  | .ffPhase q _, _, _, h => ⟨Finset.insert_subset_insert _ h, (QubitCount.mono anc (LowGate.Phase q 0) true h).2⟩

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- The scopes of a quotient declaration with a kick leaf or primitive: no AF-B3, Step 1 kicked in the leaf's form,
the work family kicked. -/
theorem steps_scopes (prim : PrimitiveSynthesis) (l : PhaseLeaf) (f : Form) (hf : stepsForm prim l = some f)
    (d : FullRunDesign) (hd : d ∈ quotientDesigns) :
    (∀ s, KScopes.ofDecl false prim l d s ≠ some .b3) ∧ KScopes.ofDecl false prim l d .step1 = some f ∧
      ∃ fw, KScopes.ofDecl false prim l d .qftWork = some fw := by
  have hfb3 : f ≠ .b3 := by
    intro h; subst h
    unfold stepsForm at hf
    rcases h : formOf (PhaseLeaf.effectivePrimitive prim l) l with _ | g
    · rw [h] at hf; simp at hf
    · rw [h] at hf; cases g <;> simp_all
  have hD : KScopes.ofDecl false prim l d .product = some f := by
    unfold stepsForm at hf
    unfold KScopes.ofDecl
    dsimp only
    rcases h : formOf (PhaseLeaf.effectivePrimitive prim l) l with _ | g
    · rw [h] at hf; simp at hf
    · rw [h] at hf; cases g <;> simp_all
  have hfam : ∀ c : Option QftChoice, familyForm (some f) c ≠ some .b3 := by
    intro c
    rcases c with _ | ⟨b, tg⟩
    · exact fun h => hfb3 (Option.some.inj h)
    · cases b
      · exact fun h => hfb3 (Option.some.inj h)
      · intro h; cases h
  have hstep : ∀ c : Option PhaseBackend, stepForm (some f) c ≠ some .b3 := by
    intro c
    rcases c with _ | b
    · exact fun h => hfb3 (Option.some.inj h)
    · cases b <;> intro h <;> cases h
  have eS : ∀ c, stepForm (KScopes.ofDecl false prim l d .product) c ≠ some .b3 := by rw [hD]; exact hstep
  have eF : ∀ c, familyForm (KScopes.ofDecl false prim l d .product) c ≠ some .b3 := by rw [hD]; exact hfam
  simp only [quotientDesigns, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨?_, ?_, ?_⟩
  · intro s
    cases s
    · rw [hD]; exact fun h => hfb3 (Option.some.inj h)
    · exact eS d.step1
    · exact eS d.step2
    · exact eS d.step4
    · exact eS d.step5
    · exact eF d.data
    · exact eF d.work
    · exact eF d.scratch
    · exact eF d.exponent
    · exact eF d.comparator
    · rw [show KScopes.ofDecl false prim l d .hybridSite = KScopes.ofDecl false prim l d .product from rfl, hD]
      exact fun h => hfb3 (Option.some.inj h)
  · rw [show KScopes.ofDecl false prim l d .step1 = stepForm (KScopes.ofDecl false prim l d .product) d.step1 from rfl,
      hD]
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [show KScopes.ofDecl false prim l d .qftWork = familyForm (KScopes.ofDecl false prim l d .product) d.work from rfl,
      hD]
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨f, rfl⟩
    all_goals exact ⟨_, rfl⟩

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- `thm:peak` (P-Q5s), from W1's support facts. -/
theorem quotientSemiclassicalKickStepsPeak2048_of (P : ShorLoweringPolicy) (hS : SupportStmt) :
    QuotientSemiclassicalKickStepsPeak2048Stmt P := by
  intro hAdm prim l f hf d hd p hW4 _hW64 inst F hN hOdd
  dsimp only
  intro hF
  obtain ⟨hnb3, h1, fw, hw⟩ := steps_scopes prim l f hf d hd
  have R := sk_peak_reserved P hAdm hS (KScopes.ofDecl false prim l d) hnb3 .step1 f h1 fw hw p hW4 inst F hN hOdd hF
  refine ⟨?_, R.2⟩
  unfold MLowGate.peakQubitsFor at R ⊢
  exact le_trans (mlow_mono _ _ (Finset.subset_insert _ _)).2 (le_of_eq R.2)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient

open KickLower KickBoards KickCert PhaseProductLowerer SF16

/-- **P-Q5s, policy correctness: the kick-form quotient board's success bound for every scope set** (P-Q5 C1's proof;
it never used `familiesOnly`). -/
theorem quotientSemiclassicalKickCorrectAny (P : ShorLoweringPolicy) : QuotientSemiclassicalKickCorrectAnyStmt P := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst F hodd hK RL hW1
  have h16 := PQ5c.q_assembly (qs := qs) step3Stmt step4Stmt supportStmt P hP σ p hσ inst m hK F hodd hW1
  have hn := sf_n3_runState_norm_one (qs := qs) P σ p hσ inst m hK
  have hws := PQ5c.qMG_wsOK (ofPolicyShaved P) inst m F
  have hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (PQ5c.qMG (ofPolicyShaved P) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _ hws
  have hP' : (ofPolicyShaved P).policy.Admissible := hP
  have hu : Readout.l2 (regSize RL.x.active) ((quotientSemiclassicalK P σ p inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientSemiclassicalK P σ p inst m F)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientSemiclassicalK P σ p inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientK_eq P σ p inst m F .gadget, sf_n3_measureCount_lowerMK, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hv : Readout.l2 (regSize RL.x.active) ((quotientSemiclassical P inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientSemiclassical P inst m F)
      (MState.init (runState qs (j5SemiclassicalRun P σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientSemiclassical P inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientP_eq P inst m F hws', sf_n3_measureCount_lowerM_mapUnitary, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hps := PQ5c.q_printed_success (qs := qs) step3Stmt step4Stmt P hP σ p hσ m T hT inst hK F hodd hW1
  have h3 := sf_N3_measured_prob (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active) rfl _ _ hu hv _ h16
  exact le_trans (sub_le_sub_right hps _) h3

/-- **P-Q5s, policy peak** (closed with P-Q3). -/
theorem quotientSemiclassicalKickStepsPeak2048 (P : ShorLoweringPolicy) : QuotientSemiclassicalKickStepsPeak2048Stmt P :=
  PQ5s.quotientSemiclassicalKickStepsPeak2048_of P supportStmt

end Shor.AF.Quotient


-- ===== KSpol.lean =====


/-! # P-Q5s: the quotient board with kicked steps (lane Q) — layout and setup -/

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_KFits sf_N3_top sf_N3_gen sf_N3_interval_mem sf_N3_own_mem)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_N3_top sf_N3_gen sf_N3_interval_mem sf_N3_own_mem)

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

/-- **SK-N3** (C2-N3 for any run with a gadget scope; catalyst width `stepsCat`). The 2048-bit numerals and the live-set facts every later node needs, from the `F` hypothesis:
`|L0| = 4398 + W`; the multiplier space of `L0` (the scratch is idle: an empty scratch register); `m >= 1` rounds;
`work` has 2347 qubits; the catalyst is inside `L0`, the carries are outside `L0` and the reserves; W1's layout
is a `Step4Layout` whose clean qubits `F..F+13` are outside `L0`. -/
theorem sk_N3Tq (P : ShorLoweringPolicy) (σ : KScopes) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (hf0 : f0 ≠ .b3) (p : KickLower.KParams) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    (sfL0).card = 4398 + stepsCat σ p.W ∧
    QubitCount.MulSpace (sfRL).data (sfRL).work (ExtReg.ofReg Reg.empty) (sfRL).flag sfC (sfL0) ∧
    0 < regSize (sfRL).x.active ∧
    0 < regSize (sfRL).data.active ∧
    regSize (sfRL).work.active = 2347 ∧
    regQubitSet (sfK).lay.cat ⊆ sfL0 ∧
    _root_.Disjoint (sfL0 ∪ (regQubitSet ((sfRL).data.grow 1).reserve ∪ regQubitSet (sfRL).work.reserve))
      (regQubitSet (sfK).lay.car) ∧
    Step4Layout inst.N ((sfRL).data.grow 1).active.qubits (sfRL).work.active.qubits (sfRL).flag F (F + 1)
      ((List.range (indexWidth (sfRL).work.active.qubits.length)).map (· + (F + 2))) ∧
    (∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q ∈ sfL0) ∧
    (∀ q, F ≤ q → q < F + 2 + indexWidth (sfRL).work.active.qubits.length → q ∉ sfL0) := by
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hmod := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  have hlay := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have hcat : (sfK).lay.cat = Reg.interval (KickBoards.layoutTop (sfRL)) (stepsCat σ p.W) := by rw [hlay]; rfl
  have hcar : (sfK).lay.car = Reg.interval (KickBoards.layoutTop (sfRL) + stepsCat σ p.W) (stepsCar σ p.W) := by
    rw [hlay]; rfl
  have hcw : regSize (sfK).lay.cat = stepsCat σ p.W := by rw [hcat]; exact regSize_interval _ _
  have hxpos := PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hcx : sfC ∈ regQubitSet (sfRL).x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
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
      q < KickBoards.layoutTop (sfRL) + stepsCat σ p.W := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf_N3_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet (sfK).lay.car, KickBoards.layoutTop (sfRL) + stepsCat σ p.W ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, sf_N3_interval_mem] at hq
    exact hq.1
  obtain ⟨hcard, hMul⟩ := sf_N3_gen (sfRL).x (sfRL).data (sfRL).work (sfRL).flag sfC
    (KickBoards.layoutTop (sfRL)) (sfK).lay.cat hcx hcap1 hxy hxw hyw hfx hfy hfw
    (fun q hq => (hcatq q hq).1) htop
  have hLsub : ∀ q ∈ sfL0, q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++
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
  have hLtop : ∀ q ∈ sfL0, q < KickBoards.layoutTop (sfRL) + stepsCat σ p.W := by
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
  refine ⟨by have h1 := hcard; rw [hdg, hww, hcw] at h1; omega, hMul, hxpos, by have := hdw; omega, hww, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.subset_union_right
  · rw [Finset.disjoint_left]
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


end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

/-- **SK-N3t.** The transient (the scratch's first qubit) is outside the base set, the catalyst and the carries,
below `F` and outside the reserves; with it the live set is `L0 ∪ {t}`, one larger, and still a multiplication's. -/
theorem sk_N3tTq (P : ShorLoweringPolicy) (σ : KScopes) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (hf0 : f0 ≠ .b3) (p : KickLower.KParams) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N)
    (hF : ∀ q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    (sfK).lay.t = scratchHost (sfRL) ∧ (sfK).lay.tFresh = false ∧
    (sfK).lay.t ∉ sfL0 ∧ (sfK).lay.t ∉ regQubitSet (sfK).lay.car ∧ (sfK).lay.t < F ∧
    (sfK).lay.t ∉ regQubitSet ((sfRL).data.grow 1).reserve ∧ (sfK).lay.t ∉ regQubitSet (sfRL).work.reserve := by
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hmod := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  have hL := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have ht : (sfK).lay.t = scratchHost (sfRL) := by rw [hL]; rfl
  have htf : (sfK).lay.tFresh = false := by rw [hL]; rfl
  have hsw : 2 ≤ regSize (sfRL).scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]; omega
  have htS : scratchHost (sfRL) ∈ (sfRL).scratch.active.qubits := SF16.sf_scratchHost_mem (sfRL) hsw
  have htO : scratchHost (sfRL) ∈ QubitCount.ownSet (sfRL).scratch :=
    QubitCount.active_sub_own _ (QubitCount.mem_regQubitSet.2 htS)
  have httop : scratchHost (sfRL) < KickBoards.layoutTop (sfRL) :=
    SF16.sf_layoutTop_gt (sfRL) _ (Or.inr (Or.inr (Or.inr (Or.inl (SF16.sf_active_sub _ _ htS)))))
  have hcat : ∀ q ∈ regQubitSet (sfK).lay.cat, KickBoards.layoutTop (sfRL) ≤ q := by
    intro q hq
    rw [hL] at hq
    rw [QubitCount.mem_regQubitSet] at hq
    exact (Shor.AF.Quotient.PQ5.sf_N3_interval_mem.1 hq).1
  have hcar : ∀ q ∈ regQubitSet (sfK).lay.car, KickBoards.layoutTop (sfRL) ≤ q := by
    intro q hq
    rw [hL] at hq
    rw [QubitCount.mem_regQubitSet] at hq
    have := (Shor.AF.Quotient.PQ5.sf_N3_interval_mem.1 hq).1
    omega
  have hcx : sfC ∈ regQubitSet (sfRL).x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
    rw [this]; exact List.mem_cons_self
  have hyA := QubitCount.yGrow_active_sub (sfRL).data
  have hyR := QubitCount.yGrow_reserve_sub (sfRL).data
  refine ⟨ht, htf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    intro hm
    rcases Finset.mem_union.1 hm with hm | hm
    · simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact Finset.disjoint_left.mp hxs (hm ▸ QubitCount.active_sub_own _ hcx) htO
      · exact Finset.disjoint_left.mp hys (hyA hm) htO
      · exact Finset.disjoint_left.mp hws (QubitCount.active_sub_own _ hm) htO
      · have h' := hm ▸ htO
        exact hfs h'
    · have := hcat _ hm; omega
  · rw [ht]; intro hm; have := hcar _ hm; omega
  · rw [ht]
    apply hF
    simp only [layoutQubits, List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inl (Or.inl (Or.inr (SF16.sf_active_sub _ _ htS))))
  · rw [ht]; intro hm; exact Finset.disjoint_left.mp hys (hyR hm) htO
  · rw [ht]; intro hm; exact Finset.disjoint_left.mp hws (QubitCount.reserve_sub_own _ hm) htO

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4a sf_C2_N4d sf_C2_N4e sf_C2_N6b sf8_seq3 sf8_adj sf8_IQFT
  sf8_Hreg_LW sf8_strip_LW sf8_plainQFT sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq
  sf8_macro_qft)

/-- A macro site of a kick-form step: `carries` above `L`. -/
theorem sk8_site_LWTq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate) (hG : KickLower.macroArgs? G = some (ctrl, φ, x, z))
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (hX : regQubitSet x ⊆ L) (hZ : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L) (hxw : x.width < bigMstar) (hzw : z.width < bigMstar) :
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) G hws) L (KickBoards.j5Run σ p RL .gadget).lay.car.width := by
  have hstrip : sf_LW P.negation (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl φ x z false false)) L
      (KickBoards.j5Run σ p RL .gadget).lay.car.width :=
    sf_LW_mono (Shor.AF.Quotient.PQ5.sf8_strip_LWT P t P.negation ctrl φ x z L hX hZ hc) (Nat.zero_le _)
  cases G with
  | seq U V =>
    simp only [KickLower.lowerGateK, hG]
    cases hcls : (KickBoards.j5Classifier RL).site ctrl x z with
    | none => exact hstrip
    | some s =>
      simp only
      cases hs : σ s with
      | none =>
        have e : siteS P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 s ctrl φ x z =
            lowerOps (ofTreeShaved P t) (stripOps 1 ctrl φ x z false false) := by
          unfold siteS; simp only [KickBoards.j5Run, hs]
        rw [e]; exact hstrip
      | some f =>
        have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
        exact site_W P hAdm t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf
          (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) C.hosted ctrl φ x z L hX hZ
          (fun c hc' => ⟨hc c hc', C.t_mem⟩) C.cat_sub
          (Finset.disjoint_of_subset_left Finset.subset_union_left C.car_apart)
          (fun _ => ⟨hxw, hzw⟩)
  | _ => simp [KickLower.macroArgs?] at hG

/-- A QFT of a kick-form step (its register live, its reserve not): `2 + carries` above `L`; exactly that when
kicked on a register of at least two qubits. -/
theorem sk8_QFTTq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (r : ExtReg) (h : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r))
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hsub : regQubitSet r.reserve ⊆ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve)
    (hw : r.width < bigMstar) :
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
  have hplain := sf_LW_mono (Shor.AF.Quotient.PQ5.sf8_plainQFTT P t hAdm r h L hr hres)
    (show 2 ≤ 2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width by omega)
  cases hc : (KickBoards.j5Classifier RL).qft r with
  | none => simp only [KickLower.lowerGateK, hc]; exact hplain
  | some s =>
    simp only [KickLower.lowerGateK, hc]
    cases hs : σ s with
    | none =>
      have e : KickLower.lowerQFTK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) s r h =
          (ofTreeShaved P t).lowerQFT r h := by
        simp only [KickLower.lowerQFTK, KickBoards.j5Run, hs]
      rw [e]; exact hplain
    | some f =>
      have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
      have hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (KickBoards.j5Run σ p RL .gadget).lay.car) :=
        Finset.disjoint_of_subset_left (Finset.union_subset_union (Finset.Subset.refl _) hsub) C.car_apart
      obtain ⟨w, a, pk⟩ := qft_W P t (ofTreeShaved P t) ((fun hS hC => Shor.AF.Quotient.PQ5.hmidT P t hS hC)) hAdm rfl hAdm
        (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) r h L hr hres
        C.cat_sub hcar hw
      refine ⟨w, a, ?_⟩
      rw [pk]
      split <;> omega

/-- The kicked QFT's exact walk (for the lower bound). -/
theorem sk8_QFT_eqTq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KScopes) (p : KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (L : Finset ℕ) (C : SKCtx σ p RL L)
    (s : KScope) (f : Form) (hs : σ s = some f)
    (r : ExtReg) (h : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r)) (hcls : (KickBoards.j5Classifier RL).qft r = some s)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hsub : regQubitSet r.reserve ⊆ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve)
    (hw : r.width < bigMstar) (hw2 : 2 ≤ r.width) :
    sf_LWEq P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
  simp only [KickLower.lowerGateK, hcls]
  have hf : f ≠ .b3 := fun h => C.nb3 s (h ▸ hs)
  have hcar : _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet (KickBoards.j5Run σ p RL .gadget).lay.car) :=
    Finset.disjoint_of_subset_left (Finset.union_subset_union (Finset.Subset.refl _) hsub) C.car_apart
  obtain ⟨w, a, pk⟩ := qft_W P t (ofTreeShaved P t) ((fun hS hC => Shor.AF.Quotient.PQ5.hmidT P t hS hC)) hAdm rfl hAdm
    (KickBoards.j5Run σ p RL .gadget) s f hs rfl hf (sk_wfit σ C.nb3 p C.W4 RL .gadget s f hs) r h L hr hres
    C.cat_sub hcar hw
  exact ⟨w, a, by rw [pk, ite_eq_left hw2]⟩

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4a sf_C2_N4d sf_C2_N4e sf8_seq3 sf8_adj sf8_IQFT
  sf8_Hreg_LW sf8_macro_Hreg sf8_macro_c sf8_macro_u sf8_macro_cseq sf8_macro_useq sf8_macro_qft)

/-- **SK-N8.** Steps 1, 2 and 5 in kick form (sites and QFTs kicked or not, any gadget form), from a live set `L`
with the hosted transient and the catalyst: each returns `L` and peaks at most `2 + carries` above it. -/
theorem sk_N8Tq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (C : SKCtx σ p RL L)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hdw : (RL.data.grow 1).width < bigMstar) (hww : RL.work.width < bigMstar)
    (hdA : RL.data.active.width < bigMstar) (hdG : (RL.data.grow 1).active.width < bigMstar)
    (hwA : RL.work.active.width < bigMstar)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ∧
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ∧
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) := by
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  refine ⟨?_, ?_, ?_⟩
  · rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (_root_.Shor.H_reg RL.work.active)
        (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
          hmod.step1Workspace)
        (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
    have f2 := sk8_site_LWTq t P hAdm σ p RL L C (some c) _ RL.data.active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h1.2.1 hMul.data_active_live hMul.work_live hcL hdA hwA
    have f3 := sk8_QFTTq t P hAdm σ p RL L C hmod.step1Workspace.zExt h1.2.2 hMul.work_live hMul.work_res Finset.subset_union_right hww
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := sk8_QFTTq t P hAdm σ p RL L C hmod.step2Workspace.zExt h2.1 hMul.data_live hMul.data_res Finset.subset_union_left hdw
    have f2 := sk8_site_LWTq t P hAdm σ p RL L C none _ RL.work.active (RL.data.grow 1).active _
      (sf8_macro_u _ _ _ _) h2.2.1 hMul.work_live hMul.data_live (fun c' hc' => by cases hc') hwA hdG
    have f3 := sk8_QFTTq t P hAdm σ p RL L C hmod.step2Workspace.zExt h2.2.2 hMul.data_live hMul.data_res Finset.subset_union_left hdw
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5 = _ from
      sf8_adj P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5]
    apply sf_C2_N4d
    rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL)
        (Gate.seq (_root_.Shor.H_reg RL.work.active)
          (Gate.seq (Gate.CPhaseProdUsing c ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active
            RL.work.active hmod.step5Workspace) (_root_.Shor.IQFT hmod.step5Workspace.zExt))) h5 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        _ _ _ h5 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
    have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h5.1
    have f2 := sk8_site_LWTq t P hAdm σ p RL L C (some c) _ (RL.data.grow 1).active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h5.2.1 hMul.data_live hMul.work_live hcL hdG hwA
    have f3 := sk8_QFTTq t P hAdm σ p RL L C hmod.step5Workspace.zExt h5.2.2 hMul.work_live hMul.work_res Finset.subset_union_right hww
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)

/-- **SK-N8lb.** Step 1's peak reaches `|L| + 2 + carries` (its inverse work QFT is kicked). -/
theorem sk_N8lbTq (P : ShorLoweringPolicy) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (C : SKCtx σ p RL L) (fw : Form) (hσw : σ .qftWork = some fw)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (_hdw : (RL.data.grow 1).width < bigMstar) (hww : RL.work.width < bigMstar)
    (hdA : RL.data.active.width < bigMstar) (_hdG : (RL.data.grow 1).active.width < bigMstar)
    (hwA : RL.work.active.width < bigMstar)
    (hwk : 2 ≤ RL.work.width)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + (2 + (KickBoards.j5Run σ p RL .gadget).lay.car.width) ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
    (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
  have f2 := sk8_site_LWTq t P hAdm σ p RL L C (some c) _ RL.data.active RL.work.active _
    (sf8_macro_c _ _ _ _ _) h1.2.1 hMul.data_active_live hMul.work_live hcL hdA hwA
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hq : (KickBoards.j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [KickBoards.j5Classifier, e1]
  obtain ⟨w6, a6, p6⟩ := sk8_QFT_eqTq t P hAdm σ p RL L C .qftWork fw hσw hmod.step1Workspace.zExt h1.2.2 hq
    hMul.work_live hMul.work_res Finset.subset_union_right hww hwk
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := QubitCount.scratchFor P.negation) w6 a6
  rw [sf8_IQFT]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2.2.1]
  simp only [QubitCount.peak, Bool.not_true, hbk, p6]
  rfl


end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_LW_mono sf_C2_N4c sf_C2_N7c sf_C2_N9 sf_C2_N10 sf_C2_N10lb sf_C2_N11a
  sf_C2_N11b sf_C2_N12 sf_C2_N12lb)

set_option hygiene false in
local notation "sfRL" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfC" =>
  PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
local notation "sfK" => KickBoards.j5Run σ p sfRL

set_option hygiene false in
local notation "sfL0" =>
  (quotientBaseSet sfC (sfRL).data (sfRL).work (sfRL).flag ∪ regQubitSet (sfK).lay.cat)

set_option hygiene false in
local notation "sfL1" => insert (sfK).lay.t sfL0

/-- **SK-N13 (reserved transient).** The kick-form quotient board with kicked steps, walked from the base set, the
catalyst and the hosted transient: every round returns that set, and the peak is its size plus
`max 14 (2 + carries)`. -/
theorem sk_peak_reservedTq (P : ShorLoweringPolicy) (hAdm : P.Admissible)
    (hS : SupportStmt) (σ : KScopes) (hnb3 : ∀ s, σ s ≠ some .b3) (s0 : KScope) (f0 : Form) (hs0 : σ s0 = some f0)
    (fw : Form) (hσw : σ .qftWork = some fw) (p : KParams) (hW4 : 4 ≤ p.W)
    (inst : ShorOrderFindingInstance) (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++ (sfK).lay.cat.qubits ++
      (sfK).lay.car.qubits, q < F) :
    MLowGate.after (quotientTreeSemiclassicalK P t σ p inst _root_.Shor.Reference.m2048 F) sfL1 = sfL1 ∧
    (quotientTreeSemiclassicalK P t σ p inst _root_.Shor.Reference.m2048 F).peakQubitsFor P.negation sfL1 =
      4399 + stepsCat σ p.W + max 14 (2 + stepsCar σ p.W) := by
  have hf0 : f0 ≠ .b3 := fun h => hnb3 s0 (h ▸ hs0)
  obtain ⟨hcard, hMul0, hx0, hd0, hwk, hcat0, hcar0, h4l, hlive0, hfresh0⟩ :=
    sk_N3Tq t P σ s0 f0 hs0 hf0 p inst F hN hOdd hF
  obtain ⟨-, hhost, htL0, htcar, htF, htD, htW⟩ := sk_N3tTq t P σ s0 f0 hs0 hf0 p inst F hN hF
  obtain ⟨hdW, hwW, -, -⟩ := QubitCount.reference_widths_2048 hN
  have hL := sk_lay σ s0 f0 hs0 hf0 p (sfRL) .gadget
  have hcarw : (sfK).lay.car.width = stepsCar σ p.W := by
    rw [hL]; exact regSize_interval _ _
  -- the live set with the transient
  have hcard1 : (sfL1).card = 4399 + stepsCat σ p.W := by
    rw [Finset.card_insert_of_notMem htL0, hcard]; omega
  have hE' : regQubitSet (ExtReg.ofReg Reg.empty).reserve = ∅ := by
    simp [ExtReg.ofReg, regQubitSet, Reg.empty]
  have hMul : QubitCount.MulSpace (sfRL).data (sfRL).work (ExtReg.ofReg Reg.empty) (sfRL).flag sfC sfL1 :=
    mulSpace_insert hMul0 _ htD htW (by rw [hE']; exact Finset.notMem_empty _)
  have C : SKCtx σ p (sfRL) sfL1 :=
    { nb3 := hnb3, W4 := hW4, hosted := hhost, t_mem := Finset.mem_insert_self _ _
      cat_sub := hcat0.trans (Finset.subset_insert _ _)
      car_apart := by
        rw [Finset.insert_union]
        exact Finset.disjoint_insert_left.2 ⟨htcar, hcar0⟩ }
  have hlive : ∀ q ∈ ((sfRL).data.grow 1).active.qubits ++ (sfRL).work.active.qubits ++ [(sfRL).flag], q ∈ sfL1 :=
    fun q hq => Finset.mem_insert_of_mem (hlive0 q hq)
  have hfresh : ∀ q, F ≤ q → q < F + 2 + indexWidth (sfRL).work.active.qubits.length → q ∉ sfL1 := by
    intro q h1 h2 hq
    rcases Finset.mem_insert.1 hq with hq | hq
    · subst hq; omega
    · exact hfresh0 q h1 h2 hq
  -- widths
  have hdA : regSize (sfRL).data.active = 2048 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdW
  have hcap1 : (sfRL).data.CanGrow 1 := le_trans (by norm_num)
    (PhaseProductLowerer.Reference.reference_layoutOK (L := ofTreeShaved P t) inst _root_.Shor.Reference.m2048).modMul.1
  have hdG : regSize ((sfRL).data.grow 1).active = 2049 := by
    have := ExtReg.width_grow (sfRL).data 1 hcap1
    show ((sfRL).data.grow 1).width = 2049
    rw [this]; show regSize (sfRL).data.active + 1 = 2049
    omega
  have hwA : regSize (sfRL).work.active = 2347 := hwk
  have hbig : (2349 : ℕ) < bigMstar := by unfold bigMstar; norm_num
  have w1 : ((sfRL).data.grow 1).width < bigMstar := by show regSize _ < _; omega
  have w2 : (sfRL).work.width < bigMstar := by show regSize _ < _; omega
  have w3 : (sfRL).data.active.width < bigMstar := by show regSize _ < _; omega
  have w4 : ((sfRL).data.grow 1).active.width < bigMstar := by show regSize _ < _; omega
  have w5 : (sfRL).work.active.width < bigMstar := by show regSize _ < _; omega
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    Shor.AF.Quotient.PQ5.sf_C2_N11bT P t σ p inst _root_.Shor.Reference.m2048 .gadget hd0
  have hcL : sfC ∈ sfL1 := hMul.ctrl_mem
  have hidx : indexWidth 2347 = 12 := by decide
  have hwk' : (sfRL).work.active.qubits.length = 2347 := hwk
  have hw : sf_LWEq P.negation (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) sfL1 14 := by
    have h9 := sf_C2_N9 hS P.negation inst.N F _ _ (sfRL).flag sfL1 h4l hlive hfresh
    rw [hwk', hidx] at h9
    exact h9
  set e := 2 + (sfK).lay.car.width with he
  have hrd : ∀ j, sf_LW P.negation (replace34 (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (U j))
        sfL1 (max 14 e) ∧
      (sfL1).card + max 14 e ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
        (replace34 (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (U j)) true sfL1 := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    have e7 := sf_C2_N7c P t (ofTreeShaved P t) (sfK) 1 (KickBoards.j5Classifier (sfRL)) _ _ _ _ _ _ _ _ _ hj
    rw [hUj.trans e7]
    obtain ⟨f1, f2, f5⟩ := sk_N8Tq t P hAdm σ p (sfRL) (ExtReg.ofReg Reg.empty) sfC sfL1 C hMul
      w1 w2 w3 w4 w5 _ _ _ _ hj.1 hj.2.1 hj.2.2.2.2
    have f1lb := sk_N8lbTq t P hAdm σ p (sfRL) (ExtReg.ofReg Reg.empty) sfC sfL1 C fw hσw hMul
      w1 w2 w3 w4 w5 (by show 2 ≤ regSize (sfRL).work.active; omega) _ _ _ hj.1
    refine ⟨sf_LW_mono (sf_C2_N10 f1 f2 hw.toLW f5) (by omega), ?_⟩
    rcases le_total 14 e with hle | hle
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ sfL1 f1.2.1 f2.2.1 hw.2.1).1
      rw [max_eq_right hle]; exact f1lb
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ sfL1 f1.2.1 f2.2.1 hw.2.1).2
      rw [max_eq_left hle]; exact le_of_eq hw.2.2.symm
  have hqI : sf_LW P.negation I sfL1 0 := by
    rw [hI]
    have hqL : q ∈ sfL1 := hMul.data_active_live (by simp [regQubitSet, hq])
    exact (sf_C2_N4c P.negation (LowGate.X q) rfl sfL1 (by simpa [LowGate.usedQubits] using hqL)).toLW
  have hup := sf_C2_N12 P.negation I Z _ (fun j => replace34 (w1Ref (ofTreeShaved P t) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC sfL1 (max 14 e) (regSize (sfRL).x.active) hcL hZ rfl hqI
    (fun j => (hrd j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ (fun j => replace34 (w1Ref (ofTreeShaved P t) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfC sfL1 (regSize (sfRL).x.active) hcL hZ rfl hqI.2.1
    (fun j => (hrd j).1.2.1) 0 hx0
  unfold quotientTreeSemiclassicalK
  rw [hM, sf_C2_N11a]
  refine ⟨hup.1, ?_⟩
  unfold MLowGate.peakQubitsFor
  have : (sfL1).card + max 14 e = 4399 + stepsCat σ p.W + max 14 (2 + stepsCar σ p.W) := by
    rw [hcard1, he, hcarw]
  rw [← this]
  exact le_antisymm hup.2 (le_trans (hrd 0).2 hdn)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient.PQ5s

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- `thm:peak` (P-Q5s), from W1's support facts. -/
theorem quotientSemiclassicalKickStepsPeak2048_ofTq (P : ShorLoweringPolicy) (hS : SupportStmt) :
    QuotientTreeSemiclassicalKickStepsPeak2048Stmt P t := by
  intro hAdm prim l f hf d hd p hW4 _hW64 inst F hN hOdd
  dsimp only
  intro hF
  obtain ⟨hnb3, h1, fw, hw⟩ := steps_scopes prim l f hf d hd
  have R := sk_peak_reservedTq t P hAdm hS (KScopes.ofDecl false prim l d) hnb3 .step1 f h1 fw hw p hW4 inst F hN hOdd hF
  refine ⟨?_, R.2⟩
  unfold MLowGate.peakQubitsFor at R ⊢
  exact le_trans (mlow_mono _ _ (Finset.subset_insert _ _)).2 (le_of_eq R.2)

end Shor.AF.Quotient.PQ5s

namespace Shor.AF.Quotient

variable (t : ShorLoweringTree)

open KickLower KickBoards KickCert PhaseProductLowerer SF16



end Shor.AF.Quotient

namespace Shor.AF.Quotient

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-- **P-Q5s, tree correctness** (the P-Q5 tree twin's proof, which never used `familiesOnly`). -/
theorem quotientTreeSemiclassicalKickCorrectAny (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    QuotientTreeSemiclassicalKickCorrectAnyStmt P t := by
  intro hP σ p hσ qs _ _ _ _ m T hT inst F hodd hK RL hW1
  have h16 := PQ5c.q_assemblyTq t (qs := qs) step3Stmt step4Stmt supportStmt P hP σ p hσ inst m hK F hodd hW1
  have hn := sf_n3_runState_norm_oneTq t (qs := qs) P σ p hσ inst m hK
  have hws := PQ5c.qMG_wsOK (ofTreeShaved P t) inst m F
  have hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (PQ5c.qMG (ofTreeShaved P t) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _ hws
  have hP' : (ofTreeShaved P t).policy.Admissible := hP
  have hu : Readout.l2 (regSize RL.x.active) ((quotientTreeSemiclassicalK P t σ p inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientTreeSemiclassicalK P t σ p inst m F)
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientTreeSemiclassicalK P t σ p inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientK_eqTq t P σ p inst m F .gadget, sf_n3_measureCount_lowerMKTq, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hv : Readout.l2 (regSize RL.x.active) ((quotientTreeSemiclassical P t inst m F).eval
      (MState.init (runState qs (j5Run σ p RL) (RegEncoding.zero (Basis := qs.Basis))))) = 1 := by
    have h := sf_n3_l2_MLowGate_eval (qs := qs) hP' (quotientTreeSemiclassical P t inst m F)
      (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) 0
    rw [zero_add, Readout.l2_init, hn] at h
    have hc : (quotientTreeSemiclassical P t inst m F).measureCount = regSize RL.x.active := by
      rw [PQ5c.quotientP_eqTq t P inst m F hws', sf_n3_measureCount_lowerM_mapUnitaryTq t, PQ5c.qMG_numMeas]
    rw [hc] at h
    exact h
  have hps := PQ5c.q_printed_successTq t (qs := qs) step3Stmt step4Stmt P hP σ p hσ m T hT inst hK F hodd hW1
  have h3 := sf_N3_measured_prob (qs := qs) T (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize RL.x.active) (ord inst.a inst.N inst.coprime) (2 ^ regSize RL.x.active) rfl _ _ hu hv _ h16
  exact le_trans (sub_le_sub_right hps _) h3

/-- **P-Q5s, tree peak** (closed with P-Q3). -/
theorem quotientTreeSemiclassicalKickStepsPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    QuotientTreeSemiclassicalKickStepsPeak2048Stmt P t :=
  PQ5s.quotientSemiclassicalKickStepsPeak2048_ofTq t P supportStmt

end Shor.AF.Quotient
