import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybCoreM
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Hyb

/-!
# The measured hybrid kick board with a partial scope map, at 2048 (lane K2)

Lane K's measured hybrid core walk (`PHM`, P-AF17pHM run 1, `KickHybCoreM`) is stated for a constant scope map. This
module runs the same walk for any scope map `σ` whose kicked scopes share one non-AF-B3 form `f`. Unkicked slots
are the plain AF lowering and walk at `0` (P-AF9's `afSites_walk`, `scaledCT_afMiddle_walk`); kicked slots use lane
K's `mid_proof`, `root_proof`, `ct_proof`. Lane K's helpers are reused, not restated; only `sf_N2` and `sf_N5`
(stated there for a constant map) are restated here for one kicked scope (`k2hp_N2`, `k2hp_N5`).

* `hybrid_measured_partial`: `|L0| + (step1 kicked ? car + 1 : 0) ≤ peak ≤ |L0| + k2hE σ car`, where
  `|L0| = 4399 + |cat|` and `k2hE σ car = max (slot kicked ? car : 0) (controlled root kicked ? car + 1 : 0)`.
* Cells at their printed `(W, g)`: `hyb_K3_peak` (`≤ 4493`), `hyb_HS1_peak` (`= 4486`), `hyb_HD_peak` (`≤ 4487`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq)
open PHM

/-- A kicked slot of the hybrid core other than the two controlled roots. -/
def k2hsK (σ : KScopes) : Bool :=
  (σ .qftWork).isSome || (σ .qftData).isSome || (σ .qftComparator).isSome || (σ .hybridSite).isSome ||
    (σ .step4).isSome || (σ .step2).isSome

/-- A kicked controlled root (load, unload). -/
def k2hrK (σ : KScopes) : Bool := (σ .step1).isSome || (σ .step5).isSome

/-- The core's excess over its live set. -/
def k2hE (σ : KScopes) (car : ℕ) : ℕ := max (if k2hsK σ then car else 0) (if k2hrK σ then car + 1 else 0)

theorem k2hE_slot {σ : KScopes} {s : KScope}
    (hs : s = .qftWork ∨ s = .qftData ∨ s = .qftComparator ∨ s = .hybridSite ∨ s = .step4 ∨ s = .step2)
    (car : ℕ) :
    (if (σ s).isSome then car else 0) ≤ k2hE σ car := by
  by_cases h : (σ s).isSome = true
  · rw [show (if (σ s).isSome = true then car else 0) = car from by simp [h]]
    apply le_max_of_le_left
    unfold k2hsK
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]
  · rw [show (if (σ s).isSome = true then car else 0) = 0 from by simp [h]]; exact Nat.zero_le _

theorem k2hE_root {σ : KScopes} {s : KScope} (hs : s = .step1 ∨ s = .step5) (car : ℕ) :
    (if (σ s).isSome then car + 1 else 0) ≤ k2hE σ car := by
  by_cases h : (σ s).isSome = true
  · rw [show (if (σ s).isSome = true then car + 1 else 0) = car + 1 from by simp [h]]
    apply le_max_of_le_right
    unfold k2hrK
    rcases hs with rfl | rfl <;> simp [h]
  · rw [show (if (σ s).isSome = true then car + 1 else 0) = 0 from by simp [h]]; exact Nat.zero_le _

theorem k2hp_relabel (σ : KScopes) (f : Form) (hone : ∀ s g, σ s = some g → g = f) (hf : f ≠ .b3) :
    SF16.sf_relabel σ f = f := by
  cases f with
  | b3 => exact absurd rfl hf
  | b2r k => rfl
  | b2u =>
    have : σ.anyB2r = false := by
      simp only [KScopes.anyB2r, List.any_eq_false]
      intro s _
      cases h : σ s with
      | none => simp
      | some g => rw [hone s g h]; simp
    simp [SF16.sf_relabel, this]

/-- The reference control lies outside the data, the work and the data's carry. -/
theorem k2hp_ctrl (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) :
    (sfCtx P inst c).ctrl ∉ (sfCtx P inst c).data.active.qubits ∧
      (sfCtx P inst c).ctrl ∉ (sfCtx P inst c).work.active.qubits ∧
      (sfCtx P inst c).ctrl ∉ (dataCarry (sfCtx P inst c)).qubits := by
  have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst Reference.m2048
  have hctrl : PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 ∈
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x.ownedQubits :=
    List.mem_append_left _ (hx ▸ List.mem_cons_self ..)
  have hxd := PhaseProductLowerer.Reference.reference_exponent_data_disjoint (ofPolicyShaved P) inst Reference.m2048
  have hxw := PhaseProductLowerer.Reference.reference_exponent_work_disjoint (ofPolicyShaved P) inst Reference.m2048
  refine ⟨fun h => hxd hctrl (List.mem_append_left _ h), fun h => hxw hctrl (List.mem_append_left _ h), fun h => ?_⟩
  have ho : (sfCtx P inst c).ctrl ∈ ((sfCtx P inst c).data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at ho
  exact hxd hctrl ho

/-- Lane K's `sf_N2` for a scope map with one kicked form (`s0` kicked). -/
theorem k2hp_N2 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (f : Form) (s0 : KScope) (hs0 : σ s0 = some f)
    (hone : ∀ s g, σ s = some g → g = f)
    (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64) (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N)
    (c : ℕ) (_hc : Nat.Coprime c inst.N) :
    let k := hybridRun P σ p inst Reference.m2048
    let L0 := sfL0 P σ p inst
    let ctx := sfCtx P inst c
    hybridBase ctx ⊆ L0 ∧ regQubitSet k.lay.cat ⊆ L0 ∧ k.lay.tFresh = true ∧ k.lay.t ∉ L0 ∧
      _root_.Disjoint (L0 ∪ {k.lay.t}) (regQubitSet k.lay.car) ∧ ctx.ctrl ∈ L0 ∧ 0 < k.lay.car.width ∧
      k.mode = .gadget ∧ LayoutFits f k.p k.lay ∧
      (∀ r : Reg, regQubitSet r ⊆ hybridBase ctx → r.width < bigMstar) := by
  intro k L0 ctx
  have hσ' : ScopesOK σ p := ⟨hW4, hW⟩
  obtain ⟨hF, hT, hge, htop, -, -, -⟩ := SF16.sf_hyb_run_facts P σ p hσ' inst Reference.m2048 .gadget
  have hfit0 := SF16.sf_N8_layoutFits σ p hσ' (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) none s0 f hs0
  rw [k2hp_relabel σ f hone hf] at hfit0
  have hlt := sf_base_lt P inst c
  have hbaseEq : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hL0 : L0 = hybridBase ctx ∪ regQubitSet k.lay.cat := by
    show measuredBaseK P inst Reference.m2048 ∪ _ = _
    rw [hbaseEq]
  have hlay : k.lay = runLayout σ p (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) none := rfl
  have hfit : LayoutFits f k.p k.lay := hfit0
  obtain ⟨-, hdisj, hwid⟩ := hfit
  obtain ⟨cw, dw, hform⟩ : ∃ cw dw, k.lay = KLayout.above (layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048)) cw dw none := ⟨_, _, rfl⟩
  have hcar : 0 < k.lay.car.width := by
    have hp : k.p = p := rfl
    rw [hp] at hwid
    cases f <;> simp at hwid hf ⊢ <;> omega
  have hcat_ge : ∀ q ∈ k.lay.cat.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_left _ h)
  have hcar_ge : ∀ q ∈ k.lay.car.qubits, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ q := fun q h => hge q (List.mem_append_right _ h)
  have htcat : k.lay.t ∉ k.lay.cat.qubits := by
    intro h; rw [hform] at h
    simp [KLayout.above, Reg.interval] at h
    obtain ⟨a, ha, he⟩ := h
    omega
  have htB : layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
    (ofPolicyShaved P) inst Reference.m2048) ≤ k.lay.t := by rw [hT]; exact htop
  refine ⟨?_, ?_, hF, ?_, ?_, ?_, hcar, rfl, hfit0, ?_⟩
  · rw [hL0]; exact Finset.subset_union_left
  · rw [hL0]; exact Finset.subset_union_right
  · intro h
    rw [hL0, Finset.mem_union] at h
    rcases h with h | h
    · have := hlt _ h; omega
    · exact htcat (mem_regQubitSet.mp h)
  · rw [Finset.disjoint_left]
    intro q hq hq'
    have hq'' := mem_regQubitSet.mp hq'
    rw [Finset.mem_union, Finset.mem_singleton, hL0, Finset.mem_union] at hq
    rcases hq with (hq | hq) | hq
    · have := hlt _ hq; have := hcar_ge _ hq''; omega
    · exact (List.disjoint_left.mp hdisj) (mem_regQubitSet.mp hq) hq''
    · rw [hform] at hq hq''
      simp [KLayout.above, Reg.interval] at hq hq''
      omega
  · rw [hL0]; exact Finset.mem_union_left _ ctrl_mem_hybridBase
  · intro r hr
    obtain ⟨hx, hd, hw, -⟩ := SF16.sf_ref_widths inst Reference.m2048 (sf_kickSizeOK inst h2048)
    have hbig : (2:ℕ) ^ 24 < bigMstar := by unfold bigMstar; norm_num
    have hd' : (ctx.data.active).width < 2 ^ 21 := by
      show Reg.width (Reg.interval _ _) < _
      rw [SF16.sf_interval_width]; exact hd
    have hw' : (ctx.work.active).width < 2 ^ 23 := by
      show Reg.width (Reg.interval _ _) < _
      rw [SF16.sf_interval_width]; exact hw
    have h1 : r.width = (regQubitSet r).card := by
      unfold regQubitSet Reg.width
      exact (List.toFinset_card_of_nodup r.nodup).symm
    have h2 : (hybridBase ctx).card ≤ ctx.data.active.width + ctx.work.active.width + 4 := by
      have c1 : (regQubitSet ctx.data.active).card ≤ ctx.data.active.width := List.toFinset_card_le _
      have c2 : (regQubitSet ctx.work.active).card ≤ ctx.work.active.width := List.toFinset_card_le _
      unfold hybridBase
      have e1 := Finset.card_insert_le ctx.ctrl (insert ctx.flag (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪
        regQubitSet ctx.work.active ∪ {step4Helper ctx}))
      have e2 := Finset.card_insert_le ctx.flag (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪
        regQubitSet ctx.work.active ∪ {step4Helper ctx})
      have e3 := Finset.card_union_le (regQubitSet ctx.data.active ∪ {dataTop ctx} ∪ regQubitSet ctx.work.active)
        {step4Helper ctx}
      have e4 := Finset.card_union_le (regQubitSet ctx.data.active ∪ {dataTop ctx}) (regQubitSet ctx.work.active)
      have e5 := Finset.card_union_le (regQubitSet ctx.data.active) {dataTop ctx}
      simp only [Finset.card_singleton] at e3 e5
      omega
    have h3 := Finset.card_le_card hr
    have h4 : (2:ℕ) ^ 23 + 2 ^ 21 + 4 ≤ 2 ^ 24 := by norm_num
    omega

example (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c : ℕ) : 0 < (sfCtx P inst c).work.width :=
  sf_work_pos P inst Reference.m2048 c _


/-- The fourteen slot walks at `L0`: kicked slots as in lane K's `sf_N4`, unkicked slots at `0`. -/
theorem k2hp_N4 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form) (s0 : KScope)
    (hs0 : σ s0 = some f) (hone : ∀ s g, σ s = some g → g = f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    ∃ t : CoreTerms,
      sf_WalksAt (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c))
        (sfCtx P inst c) P.negation (sfL0 P σ p inst) t ∧
      (t.load ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft1 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft2 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.subtract ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpWide ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpCarry ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site3 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpAccum ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site4Low ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLowM ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.cmpLow ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.site4High ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.unload ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width ∧
       t.qft5 ≤ k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width) := by
  obtain ⟨hsub, hcat, htF, htL, hdisj, hctrl, hcar, hmode, hfit, hwid⟩ :=
    k2hp_N2 P σ p f s0 hs0 hone hf hW4 hW inst h2048 c hc
  obtain ⟨hd1, hwork⟩ := sf4_dims P inst Reference.m2048 c
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048)
  obtain ⟨c1, c2, c3⟩ := k2hp_ctrl P inst c
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Hybrid.AFP9.layout_D (sfCtx P inst c)
  set k := hybridRun P σ p inst Reference.m2048 with hk
  set ctx := sfCtx P inst c with hctx
  set L0 := sfL0 P σ p inst with hL0d
  have hPW : PhaseProductLowerer.PlanWalk (ofPolicyShaved P) AF.zeroWalk := (AF.ofPolicyShavedOf_walk P _ _).1
  have hCW : PhaseProductLowerer.CPlanWalk (ofPolicyShaved P) AF.zeroWalk := (AF.ofPolicyShavedOf_walk P _ _).2
  have hN0 : (ofPolicyShaved P).need = AF.zeroNeed := rfl
  have hP0 : (ofPolicyShaved P).policy.Admissible := hP
  have hcarD : _root_.Disjoint L0 (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
  have ct : ∀ s a r, regQubitSet r ⊆ hybridBase ctx →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width else 0), WalkFact (scratchFor P.negation) L0
        (scaledCT (middleK P .bands (ofPolicyShaved P) k s) a r) e := by
    intro s a r hr
    cases hs : σ s with
    | none =>
      have e : middleK P .bands (ofPolicyShaved P) k s = Hybrid.AFProvider.afMiddle (ofPolicyShaved P) := by
        unfold middleK; rw [show k.σ s = none from hs]
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [e]
      exact Hybrid.AFP9.scaledCT_afMiddle_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 a _ r le_rfl (hr.trans hsub)
    | some g =>
      have hs' : k.σ s = some f := by rw [← hone s g hs]; exact hs
      simp only [Option.isSome_some, ite_true]
      exact sf_N3b _ _ _ _ (ct_proof P hP .bands (ofPolicyShaved P) k s f hs' hmode hf hfit a r L0
        (hr.trans hsub) hcat hcarD (hwid r hr))
  have rt : ∀ s (ctl : Option ℕ) phi (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      (∀ c', ctl = some c' → c' ∈ L0 ∧ c' ∉ x.qubits ∧ c' ∉ z.qubits) → Shor.Disjoint x z →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width + (if ctl.isSome then 1 else 0) else 0),
        WalkFact (scratchFor P.negation) L0 (rootK P .bands (ofPolicyShaved P) k s ctl phi x z) e := by
    intro s ctl phi x z hx hz hcl hxz
    cases hs : σ s with
    | none =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      have hw := Hybrid.AFP9.afSites_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)
      cases ctl with
      | none =>
        have e : rootK P .bands (ofPolicyShaved P) k s none phi x z =
            AF.lowerPhaseProdUsingAF (ofPolicyShaved P) phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.1 phi
      | some c' =>
        obtain ⟨h1, h2, h3⟩ := hcl c' rfl
        have e : rootK P .bands (ofPolicyShaved P) k s (some c') phi x z =
            AF.lowerCPhaseProdUsingAF (ofPolicyShaved P) c' phi x z := by
          unfold rootK; rw [show k.σ s = none from hs]
        rw [e]; exact hw.2 c' phi h2 h3 h1
    | some g =>
      have hs' : k.σ s = some f := by rw [← hone s g hs]; exact hs
      simp only [Option.isSome_some, ite_true]
      exact sf_N3b _ _ _ _ (root_proof P hP .bands (ofPolicyShaved P) k s f hs' hmode hf hfit htF ctl phi x z L0
        (hx.trans hsub) (hz.trans hsub) (fun c' h => (hcl c' h).1) htL hcat hdisj (fun _ => ⟨hwid x hx, hwid z hz⟩))
  have md : ∀ (s : KScope) (x z : Reg), regQubitSet x ⊆ hybridBase ctx → regQubitSet z ⊆ hybridBase ctx →
      Shor.Disjoint x z → 2 ≤ z.width →
      ∃ e ≤ (if (σ s).isSome then k.lay.car.width else 0), ∀ θ : Angle,
        WalkFact (scratchFor P.negation) L0 (middleK P .bands (ofPolicyShaved P) k s x z θ) e := by
    intro s x z hx hz hxz hzw
    cases hs : σ s with
    | none =>
      refine ⟨0, Nat.zero_le _, fun θ => ?_⟩
      have e : middleK P .bands (ofPolicyShaved P) k s = Hybrid.AFProvider.afMiddle (ofPolicyShaved P) := by
        unfold middleK; rw [show k.σ s = none from hs]
      rw [e]
      exact (Hybrid.AFP9.afSites_walk (ofPolicyShaved P) hN0 hP0 hPW hCW L0 x z hxz (hx.trans hsub)
        (hz.trans hsub)).1 θ
    | some g =>
      have hs' : k.σ s = some f := by rw [← hone _ g hs]; exact hs
      simp only [Option.isSome_some, ite_true]
      refine ⟨if x.width = 0 then 0 else k.lay.car.width, by split <;> omega, fun θ => ?_⟩
      exact sf4_mid_walk mid_proof P hP .bands (ofPolicyShaved P) k s f hs' hmode hf hfit x z θ L0
        (hx.trans hsub) (hz.trans hsub) hcat hcarD (fun _ => ⟨hwid x hx, hwid z hz⟩) hzw hcar
  have hdc : (dataCarry ctx).qubits = ctx.data.active.qubits ++ [dataTop ctx] := dataCarry_qubits ctx
  have hzC : 2 ≤ (dataCarry ctx).width := by
    show 2 ≤ (dataCarry ctx).qubits.length
    rw [hdc]; simp only [List.length_append, List.length_singleton]
    have : regSize ctx.data.active = ctx.data.active.qubits.length := rfl
    have h1 : 1 ≤ regSize ctx.data.active := hd1
    omega
  have hzA : 2 ≤ (coreLayout ctx).accum.width := by
    show 2 ≤ (coreLayout ctx).accum.qubits.length
    rw [Layout.accum_qubits]; simp only [List.length_append, List.length_singleton]
    have : regSize ctx.data.active = ctx.data.active.qubits.length := rfl
    show 2 ≤ ctx.data.active.qubits.length + 1
    have h1 : 1 ≤ regSize ctx.data.active := hd1
    omega
  have sD : regQubitSet ctx.data.active ⊆ hybridBase ctx := data_sub_hybridBase
  have sW : regQubitSet ctx.work.active ⊆ hybridBase ctx := work_sub_hybridBase
  have sC : regQubitSet (dataCarry ctx) ⊆ hybridBase ctx := dataCarry_sub_hybridBase
  have sWide : regQubitSet (wideOf ctx) ⊆ hybridBase ctx := wideOf_sub_hybridBase hwork
  have sA : regQubitSet (coreLayout ctx).accum ⊆ hybridBase ctx := accum_sub_hybridBase
  have sLo : regQubitSet (coreLayout ctx).lowWork ⊆ hybridBase ctx := lowWork_sub_hybridBase
  have sHi : regQubitSet (coreLayout ctx).highWork ⊆ hybridBase ctx := highWork_sub_hybridBase
  have sF : regQubitSet (qubitReg ctx.flag) ⊆ hybridBase ctx := flagReg_sub_hybridBase
  obtain ⟨eq1, bq1, wq1⟩ := ct .qftWork 1 _ sW
  obtain ⟨eq2, bq2, wq2⟩ := ct .qftData 1 _ sC
  obtain ⟨eq5, bq5, wq5⟩ := ct .qftWork 1 _ sW
  obtain ⟨ecw, bcw, wcw⟩ := ct .qftComparator 1 _ sWide
  obtain ⟨ecc, bcc, wcc⟩ := ct .qftComparator 1 _ sC
  obtain ⟨eca, bca, wca⟩ := ct .qftComparator 1 _ sA
  obtain ⟨ecm, bcm, wcm⟩ := ct .qftComparator (-(oddPart ctx : ℤ)) _ sLo
  obtain ⟨ecl, bcl, wcl⟩ := ct .qftComparator 1 _ sLo
  obtain ⟨eld, bld, wld⟩ := rt .step1 (some ctx.ctrl) (step1Coefficient ctx.c ctx.N) _ _ sD sW
    (fun c' h => by cases h; exact ⟨hctrl, c1, c2⟩) d1
  obtain ⟨esb, bsb, wsb⟩ := rt .step2 none (step2Coefficient ctx.N ctx.data ctx.work) _ _ sW sC
    (fun c' h => by cases h) d2
  obtain ⟨eul, bul, wul⟩ := rt .step5 (some ctx.ctrl) (step5Coefficient (coreK5 ctx) ctx.N) _ _ sC sW
    (fun c' h => by cases h; exact ⟨hctrl, c3, c2⟩) d3
  obtain ⟨e3, b3, w3⟩ := md .hybridSite (qubitReg ctx.flag) (dataCarry ctx) sF sC d4 hzC
  obtain ⟨e4l, b4l, w4l⟩ := md .step4 (coreLayout ctx).lowWork (coreLayout ctx).accum sLo sA d5 hzA
  obtain ⟨e4h, b4h, w4h⟩ := md .step4 (coreLayout ctx).highWork (coreLayout ctx).accum sHi sA d6 hzA
  refine ⟨CoreTerms.mk eld eq1 eq2 esb ecw ecc e3 eca e4l ecm ecl e4h eul eq5,
    ⟨wq1, wq2, wq5, wcw, wcc, wca, wcm, wcl, w3, w4l, fun _ => w4h, wld, wsb, wul⟩, ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
    at bld bul bsb
  exact ⟨le_trans bld (k2hE_root (by simp) _), le_trans bq1 (k2hE_slot (by simp) _),
    le_trans bq2 (k2hE_slot (by simp) _), le_trans bsb (k2hE_slot (by simp) _),
    le_trans bcw (k2hE_slot (by simp) _), le_trans bcc (k2hE_slot (by simp) _),
    le_trans b3 (k2hE_slot (by simp) _), le_trans bca (k2hE_slot (by simp) _),
    le_trans b4l (k2hE_slot (by simp) _), le_trans bcm (k2hE_slot (by simp) _),
    le_trans bcl (k2hE_slot (by simp) _), le_trans b4h (k2hE_slot (by simp) _),
    le_trans bul (k2hE_root (by simp) _), le_trans bq5 (k2hE_slot (by simp) _)⟩

section SF56
open Shor.AF.Quotient.PQ5 (sf_C2_N4b_eq)
open SF17

/-- Lane K's `sf_N5` with only the load's scope kicked: the kicked load reaches `carries + 1`. -/
theorem k2hp_N5 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (f : Form) (hs1 : σ .step1 = some f) (hone : ∀ s g, σ s = some g → g = f)
    (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    WalkFact (scratchFor P.negation)
      (sfL0 P σ p inst)
      (afProviderK P .bands (ofPolicyShaved P) (hybridRun P σ p inst Reference.m2048) (sfCtx P inst c)).load
      ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) := by
  obtain ⟨hsub, hcatL, hfresh, htL, hdisj, hctrlL, hcar0, hmode, hfit, hwid⟩ :=
    k2hp_N2 P σ p f .step1 hs1 hone hf hW4 hW inst h2048 c hc
  have hN : 2 ^ 2047 ≤ inst.N := h2048.1
  have hd2 : 2 ≤ Reference.referenceDataWidth inst := by
    unfold Reference.referenceDataWidth
    exact (Nat.le_log2 (by omega)).mpr (by
      have : (2:ℕ) ^ 2 ≤ 2 ^ 2047 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega)
  have hxw : 2 ≤ (sfCtx P inst c).data.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width (L := ofPolicyShaved P) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst
      Reference.m2048).data.active
    rw [this]; exact hd2
  have hzw : 2 ≤ (sfCtx P inst c).work.active.width := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (L := ofPolicyShaved P) (inst := inst)
      (m := Reference.m2048)
    show 2 ≤ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst
      Reference.m2048).work.active
    rw [this]; omega
  set k := hybridRun P σ p inst Reference.m2048 with hk
  have hxL : regQubitSet (sfCtx P inst c).data.active ⊆ sfL0 P σ p inst :=
    data_sub_hybridBase.trans hsub
  have hzL : regQubitSet (sfCtx P inst c).work.active ⊆ sfL0 P σ p inst :=
    work_sub_hybridBase.trans hsub
  have hB : B2uWidthsOK f (sfCtx P inst c).data.active.width (sfCtx P inst c).work.active.width :=
    fun _ => ⟨hwid _ data_sub_hybridBase, hwid _ work_sub_hybridBase⟩
  have hT := regQubitSet_interval_one k.lay.t
  set L0 := sfL0 P σ p inst with hL0
  have hdisjT : _root_.Disjoint L0 (regQubitSet (Reg.interval k.lay.t 1)) := by
    rw [hT]; exact Finset.disjoint_singleton_right.mpr htL
  have hL' : L0 ⊆ L0 ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
  have hcarU : _root_.Disjoint (L0 ∪ regQubitSet (Reg.interval k.lay.t 1)) (regQubitSet k.lay.car) := by
    rw [hT]; exact hdisj
  have hg := sf_usingOps_LWEq P hP .bands k f hf hfit k.lay.t (some (sfCtx P inst c).ctrl)
    (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active
    (sfCtx P inst c).work.active (L0 ∪ regQubitSet (Reg.interval k.lay.t 1))
    (hxL.trans hL') (hzL.trans hL')
    (fun c' h => by cases h; exact ⟨hL' hctrlL, by rw [hT]; simp⟩) (hcatL.trans hL') hcarU hB hxw hzw hcar0
  have e : (afProviderK P .bands (ofPolicyShaved P) k (sfCtx P inst c)).load = inWindow (Reg.interval k.lay.t 1)
      (opsLow (.gadget k.p k.lay) (usingOps P .bands (f.config k.p k.lay.t) (some (sfCtx P inst c).ctrl)
        (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active
        (sfCtx P inst c).work.active)) := by
    have e0 : (afProviderK P .bands (ofPolicyShaved P) k (sfCtx P inst c)).load = rootK P .bands (ofPolicyShaved P) k .step1 (some (sfCtx P inst c).ctrl) (step1Coefficient (sfCtx P inst c).c (sfCtx P inst c).N) (sfCtx P inst c).data.active (sfCtx P inst c).work.active := rfl
    rw [e0]
    unfold rootK; rw [show k.σ .step1 = some f from hs1]
    simp only [real_gadget k f hf hmode, Option.isSome_some, ite_true, KRun.tWindow, hfresh, hmode,
      Bool.true_and]
    simp only [show (KMode.gadget == KMode.gadget) = true from rfl, ite_true]
  rw [e]
  have h := sf_C2_N4b_eq (Reg.interval k.lay.t 1) _ L0 _ hdisjT hg
  have hr : regSize (Reg.interval k.lay.t 1) = 1 := regSize_interval _ _
  rw [hr] at h
  exact WalkFact.of_forward h.2.1 (by rw [h.2.2]; omega) h.1
end SF56

/-- **One round of the measured hybrid, partial scope map.** It returns its live set and peaks at most
`k2hE σ car` above it; when the load is kicked it reaches `car + 1`. -/
theorem k2hp_core (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form) (s0 : KScope)
    (hs0 : σ s0 = some f) (hone : ∀ s g, σ s = some g → g = f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W) (hW : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (h2048 : Is2048Bit inst.N) (c : ℕ) (hc : Nat.Coprime c inst.N) :
    let ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
    let L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat
    kW P.negation (afCoreAtK P σ p inst Reference.m2048 c ctrl) L0 L0 (L0.card + k2hE σ (hybridRun P σ p inst Reference.m2048).lay.car.width) ∧
      ((σ .step1).isSome → L0.card + ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) ≤
        peak (scratchFor P.negation) (afCoreAtK P σ p inst Reference.m2048 c ctrl) true L0) := by
  obtain ⟨hs, hcore, hbase⟩ := sf_N1 P σ p inst c hc
  obtain ⟨t, hW', hB⟩ := k2hp_N4 P hP σ p f s0 hs0 hone hf hW4 hW inst h2048 c hc
  obtain ⟨hsub, -, -, -, -, -, -, -, -, -⟩ := k2hp_N2 P σ p f s0 hs0 hone hf hW4 hW inst h2048 c hc
  have hwork : 0 < (sfCtx P inst c).work.width := sf_work_pos P inst Reference.m2048 c _
  have hw := sf_N3c _ _ P.negation t _ hsub hW' ⟨hs.1, hs.2.1, hs.2.2⟩ hwork
  obtain ⟨hup, hlo⟩ := sf_N3d t (coreLayout (sfCtx P inst c)).highWork _ hB
  intro ctrl L0
  have hL0 : L0 = sfL0 P σ p inst := rfl
  rw [hL0, hcore]
  have w := hw true
  refine ⟨⟨w.1, ?_⟩, ?_⟩
  · rw [w.2.1]; omega
  · intro h1
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h1
    have h5 := k2hp_N5 P hP σ p f (by rw [← hone _ g hg]; exact hg) hone hf hW4 hW inst h2048 c hc
    have hload : t.load = (hybridRun P σ p inst Reference.m2048).lay.car.width + 1 := by
      have a := (hW'.load true).2.1
      have b := (h5 true).2.1
      omega
    rw [w.2.1]; omega

/-- **The measured hybrid kick board at 2048, partial scope map** (every admissible policy, `4 ≤ W ≤ 64`, every
2048-bit instance; the kicked scopes share one non-AF-B3 form). The base is the printed base plus the run's
catalyst. Lower: the kicked load's window. Upper: `k2hE σ car`. -/
theorem hybrid_measured_partial (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (f : Form)
    (s0 : KScope) (hs0 : σ s0 = some f) (hone : ∀ s g, σ s = some g → g = f) (hf : f ≠ .b3) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let k := hybridRun P σ p inst Reference.m2048
    let Q := MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P σ p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet k.lay.cat)
    4399 + regSize k.lay.cat + (if (σ .step1).isSome then k.lay.car.width + 1 else 0) ≤ Q ∧
      Q ≤ 4399 + regSize k.lay.cat + k2hE σ k.lay.car.width := by
  intro k Q
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  set ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 with hctrl
  set ctx := refContextL (ofPolicyShaved P) inst Reference.m2048 1 ctrl with hctx
  set L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet k.lay.cat with hL0
  have hbase : measuredBaseK P inst Reference.m2048 = hybridBase ctx := rfl
  have hcatTop : ∀ q ∈ regQubitSet k.lay.cat, layoutTop RL ≤ q := fun q hq =>
    SF16.lk_hybrid_hB P σ p inst Reference.m2048 .gadget q
      (Or.inr (Or.inr (Or.inr ((QubitCount.mem_regQubitSet).1 hq))))
  have hdisj : _root_.Disjoint (measuredBaseK P inst Reference.m2048) (regQubitSet k.lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hq2
    have h1 : q < layoutTop RL := k2_measuredBaseK_lt P inst Reference.m2048 q hq
    have h2 : layoutTop RL ≤ q := hcatTop q hq2
    omega
  have hcard : L0.card = 4399 + regSize k.lay.cat := by
    rw [hL0, Finset.card_union_of_disjoint hdisj, QubitCount.card_regQubitSet]
    have := Hybrid.AFP15.base_card P inst hN
    exact congrArg (· + regSize k.lay.cat) this
  have hctrlL : ctrl ∈ L0 := Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inl rfl))
  have hyL : ∀ q ∈ RL.data.active.qubits, q ∈ L0 := fun q hq =>
    Finset.mem_union_left _ (by rw [hbase]; exact mem_hybridBase.2 (Or.inr (Or.inr (Or.inl hq))))
  set U : ℕ → LowGate := fun j => afCoreAtK P σ p inst Reference.m2048
    (inst.a ^ (2 ^ (Reference.referenceXWidth inst - 1 - j)) % inst.N) ctrl .gadget with hU
  have hR : ∀ j, kW P.negation (U j) L0 L0 (L0.card + k2hE σ k.lay.car.width) ∧
      ((σ .step1).isSome → L0.card + (k.lay.car.width + 1) ≤ peak (scratchFor P.negation) (U j) true L0) :=
    fun j => k2hp_core P hP σ p f s0 hs0 hone hf hW4 hW64 inst hN _
      (Shor.Readout.coprime_pow_mod inst.a inst.N inst.coprime _)
  set e : ℕ → ℕ := fun j => peak (scratchFor P.negation) (U j) true L0 - L0.card with he
  have hM : ∀ j < Reference.referenceXWidth inst, Readout.MFact P (.unitary (U j)) L0 L0 (L0.card + e j) := by
    intro j _
    refine ⟨(hR j).1.1, ?_⟩
    have := sf_N3a (scratchFor P.negation) (U j) true L0
    show peak (scratchFor P.negation) (U j) true L0 = L0.card + (peak (scratchFor P.negation) (U j) true L0 - L0.card)
    omega
  have hF := Readout.MFact.seq (Hybrid.initY1Low_fact (P := P) hyL)
    (Hybrid.lowRounds_fact (P := P) U e hctrlL (Reference.referenceXWidth inst) hM)
  have hpk : Q = L0.card + max 0 ((Finset.range (Reference.referenceXWidth inst)).sup e) := hF.2
  have hx0 : Reference.referenceXWidth inst ≠ 0 := by
    have := PhaseProductLowerer.Reference.referenceX_pos (ofPolicyShaved P) inst Reference.m2048
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_x_width] at this
    exact Nat.pos_iff_ne_zero.1 this
  have hup : (Finset.range (Reference.referenceXWidth inst)).sup e ≤ k2hE σ k.lay.car.width :=
    Finset.sup_le fun j _ => by
      have := (hR j).1.2
      show peak (scratchFor P.negation) (U j) true L0 - L0.card ≤ _
      omega
  have h0 : e 0 ≤ (Finset.range (Reference.referenceXWidth inst)).sup e :=
    Finset.le_sup (Finset.mem_range.2 (Nat.pos_of_ne_zero hx0))
  refine ⟨?_, by rw [hpk, ← hcard]; omega⟩
  rw [hpk, ← hcard]
  split
  · rename_i h1
    have := (hR 0).2 h1
    have h0' : e 0 = peak (scratchFor P.negation) (U 0) true L0 - L0.card := rfl
    omega
  · omega

end Shor.AF.SF17p
