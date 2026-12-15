import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickFinal

/-! # Instantiating both tree driver run estimates on the reference layouts -/

namespace Hybrid.J5Aqft.KickCert.TreePilot

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {inst : ShorOrderFindingInstance} {m : ℕ}

/-- Shared reference data, with the original (pre-driver) gate workspace. -/
structure Board (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) where
  rl : Shor.Reference.ReferenceShorLayout
  first : ℕ
  mem : first ∈ rl.x.active.qubits
  dataWidth : regSize rl.data.active = Nat.log2 (2 * inst.N)
  precision : Algorithm1Precision (Shor.Reference.referencePrecision m) rl.data.active rl.work.active
  mul : ModMulCircuitWorkspaceOK rl.data rl.work
  cmp : CmpLtNWWorkspace inst.N (rl.data.grow 1) rl.work rl.scratch rl.flag
  space : OrderFindingSpaceLayout rl.x rl.data rl.work rl.scratch rl.flag
  widths : sf_widthsOK rl
  scr : 2 ≤ regSize rl.scratch.active
  sent : layoutTop rl < sentinel
  ws : (ofTreeShaved P t).GateWorkspaceOK
    (orderFindingApprox inst.a inst.N rl.x rl.data rl.work rl.scratch rl.flag mul cmp)

private theorem first_mem (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    PhaseProductLowerer.Reference.referenceControl L inst m ∈
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active.qubits := by
  rw [PhaseProductLowerer.Reference.referenceX_qubits_eq]
  exact List.mem_cons_self ..

/-- Semiclassical J5 reuses the first active exponent qubit of the standard allocation. -/
def scBoard (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hk : KickSizeOK inst m) : Board P t inst m where
  rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m
  first := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m
  mem := first_mem _ _ _
  dataWidth := PhaseProductLowerer.Reference.allocateReferenceLayout_data_width _ _ _
  precision := PhaseProductLowerer.Reference.reference_algorithm1Precision _ _ _
  mul := PhaseProductLowerer.Reference.referenceCircuitWorkspace _ _ _
  cmp := PhaseProductLowerer.Reference.referenceStep4Workspace _ _ _
  space := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout _ _ _
  widths := (sf_N8_widthsTq t P inst m hk).1
  scr := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]
    unfold Shor.Reference.referenceScratchWidth
    omega
  sent := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hk).1
  ws := PhaseProductLowerer.Reference.reference_gateWorkspaceOK _ _ _

/-- The coherent chain uses the AF allocation, with its own reserve sizes. -/
def coBoard (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hk : KickSizeOK inst m) : Board P t inst m := by
  let L := ofTreeShaved P t
  let layout := ReferenceAF.layoutOK L inst m
  refine ⟨ReferenceAF.allocateLayout L inst m, PhaseProductLowerer.Reference.referenceControl L inst m,
    first_mem L inst m, ReferenceAF.data_width L inst m, ?_, layout.modMul, layout.step4Workspace,
    ReferenceAF.orderFindingSpaceLayout L inst m, (sf_N8_widthsTq t P inst m hk).2, ?_,
    (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hk).2, ?_⟩
  · refine ⟨Shor.Reference.referencePrecision_pos m, Shor.Reference.referencePrecision_lt_half m, ?_⟩
    change (ReferenceAF.work L inst m).width = (ReferenceAF.data L inst m).width + _
    rw [ReferenceAF.work_width, ReferenceAF.data_width, Shor.Reference.algorithm1ExtraBits_referencePrecision]
    rfl
  · change 2 ≤ regSize (ReferenceAF.scratch L inst m).active
    rw [layout.scratch_width]
    unfold cmpLtNWWidth
    omega
  · have hl := modExpLayout_of_disjoint (ReferenceAF.x_data_disjoint L inst m)
      (ReferenceAF.data_work_disjoint L inst m) (ReferenceAF.flag_outside_data L inst m)
      (ReferenceAF.flag_outside_work L inst m) (ReferenceAF.controls_outside_work L inst m)
      (ReferenceAF.flag_outside_controls L inst m)
    exact gateWorkspaceOK_orderFindingApprox_of_static L inst.a inst.N _ _ _ _ _ _ _ hl
      (ReferenceAF.shorWorkspaceLargeEnough L inst m (fun _ _ => rfl))

theorem size2048 (inst : ShorOrderFindingInstance) (h : Is2048Bit inst.N) :
    KickSizeOK inst Shor.Reference.m2048 := by
  have bound (n : ℕ) (hn : n ≤ 2 ^ 20) : 2 ^ n ≤ (2 : ℕ) ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by decide) hn
  exact ⟨h.2.trans_le (bound 2048 (by decide)),
    (show Shor.Reference.m2048 < 2 ^ 150 by decide).trans_le (bound 150 (by decide))⟩

namespace Board

variable (b : Board P t inst m)

theorem capacity : inst.N ≤ ASize b.rl.data.active := by
  simpa only [ASize, b.dataWidth] using shor_data_capacity_from_log2 inst.N

/-- Total extension only for unused indices of `cfgOf`; real controls pass through unchanged. -/
def control (q : ℕ) := if q ∈ b.rl.x.active.qubits then q else b.first

theorem control_eq {q : ℕ} (h : q ∈ b.rl.x.active.qubits) : b.control q = q := ite_eq_left h

theorem control_mem (q : ℕ) : b.control q ∈ b.rl.x.active.qubits := by
  unfold control
  split
  · assumption
  · exact b.mem

def cfg (e q : ℕ) : ModMulConfig (Shor.Reference.referencePrecision m) where
  env := ⟨inst.N, b.rl.data, b.rl.work, b.rl.scratch, by have := inst.range; omega,
    b.capacity, b.precision, b.mul⟩
  c := (inst.a ^ (2 ^ e)) % inst.N
  flag := b.rl.flag
  ctrl := b.control q
  coprime := coprime_pow_mod _ _ inst.coprime _
  layout := by
    have hq : b.control q ∈ b.rl.x.ownedQubits := List.mem_append_left _ (b.control_mem q)
    exact ⟨b.mul.2.2, by simpa [Gate.ExtReg.ownedQubits_grow] using b.cmp.flag_not_data,
      b.cmp.flag_not_work, List.disjoint_left.mp b.space.exponent_data_disjoint hq,
      List.disjoint_left.mp b.space.exponent_work_disjoint hq, fun h => b.space.flag_outside_exponent (h ▸ hq)⟩
  step4_workspace := b.cmp

theorem iso (e q : ℕ) : FullControlIsolated (configContext (b.cfg e q)) :=
  fullControl_of_config _ (List.disjoint_left.mp b.space.exponent_scratch_disjoint
    (List.mem_append_left _ (b.control_mem q)))

theorem layout {σ : KScopes} {p : KParams} (hs : ScopesOK σ p) (e q : ℕ) :
    KickCoreLayout σ p b.rl (configContext (b.cfg e q)) :=
  ⟨hs, rfl, rfl, rfl, rfl, b.space, b.widths, b.scr, List.mem_append_left _ (b.control_mem q), b.sent⟩

private theorem steps (L : PhaseProductLowerer) (a N : ℕ) (data work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK data work) (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) :
    ∀ (qs : List ℕ) (e : ℕ), L.GateWorkspaceOK (modExpApproxStepsValid a N data work scratch flag hw hs4 e qs) →
      ∀ c q, q ∈ qs → L.GateWorkspaceOK (CmodMulInPlaceCore c N q data work scratch flag hw hs4)
  | [], _, _, _, _, hq => absurd hq (List.not_mem_nil)
  | q0 :: qs, e, h, c, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h.1
    · exact steps L a N data work scratch flag hw hs4 qs (e + 1) h.2 c q hq'

theorem workspace (e q : ℕ) : (ofTreeShaved P t).GateWorkspaceOK (configContext (b.cfg e q)).coreGate :=
  steps _ inst.a inst.N _ _ _ _ b.mul b.cmp _ 0 b.ws.2.2.1 _ _ (b.control_mem q)

theorem fits (ch : Role → FourierChoice) (hp : ∀ r, (ch r).ParameterOK) (e q : ℕ) (s : Site) :
    (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (configContext (b.cfg e q)) s) := by
  refine ⟨hp _, ?_⟩
  cases ch (siteRole s) with
  | arithmeticCT n =>
    let ctx := configContext (b.cfg e q)
    change (ofTreeShaved P t).QFTReserveOK (siteRegister ctx s)
    have hw : (ofTreeShaved P t).GateWorkspaceOK ((corePlan ctx).erase ctx) := b.workspace e q
    cases s <;> first | exact hw.1.2.2 | exact hw.2.1.1 | exact hw.2.2.2.1.1.1
  | _ => trivial

/-- A bare input can occupy any active exponent and data bits. Everything else starts clean. -/
def side (x : Model.qs.Basis) : Prop :=
  ∀ q, q ∉ b.rl.x.active.qubits → q ∉ b.rl.data.active.qubits → RegEncoding.bit q x = false

theorem entry (e c : ℕ) (x : Model.qs.Basis) (hx : b.side x) : EntryZeroed (configContext (b.cfg e c)) x := by
  intro q hq
  apply hx
  · intro h
    have hn := ctrl_not_mem_entryZero (b.iso e q)
    change b.control q ∉ entryZero (configContext (b.cfg e q)) at hn
    rw [b.control_eq h] at hn
    exact hn hq
  · exact fun h => data_not_mem_entryZero (b.cfg e c) q h hq

theorem clean (σ : KScopes) (p : KParams) (x : Model.qs.Basis) (hx : b.side x) :
    ∀ q ∈ coreT σ p b.rl, RegEncoding.bit q x = false := by
  have hcc := sf_runLayout_ge σ p (layoutTop b.rl) (some (scratchHost b.rl))
  have hd := sf_disjA b.rl inst.N b.mul b.cmp b.space (j5Run σ p b.rl).lay hcc.1 hcc.2
    {q | q ∈ b.rl.data.active.qubits} (fun _ h => Or.inl (List.mem_append_left _ h))
  intro q hq
  exact hx q (fun h => sf_disjX σ p b.rl b.space hcc.1 hcc.2 q h hq) (Set.disjoint_left.mp hd hq)

theorem write_data (x : Model.qs.Basis) (v : ℕ) (hx : b.side x) :
    b.side (RegEncoding.writeNat b.rl.data.active v x) := by
  intro q hq hd
  rw [RegEncoding.bit_writeNat_out _ _ _ _ hd]
  exact hx q hq hd

theorem write_ctrl (x : Model.qs.Basis) (v : ℕ) (hx : b.side x) :
    b.side (RegEncoding.writeNat (qubitReg b.first) v x) := by
  intro q hq hd
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (by rw [mem_qubitReg]; rintro rfl; exact hq b.mem)]
  exact hx q hq hd

theorem first_out : b.first ∉ b.rl.data.active.qubits :=
  fun h => List.disjoint_left.mp b.space.exponent_data_disjoint
    (List.mem_append_left _ b.mem) (List.mem_append_left _ h)

noncomputable def start : Model.qs.State :=
  Model.qs.ket (RegEncoding.writeNat b.rl.data.active 1 RegEncoding.zero)

theorem start_unit : ‖b.start‖ = 1 := ket_norm_one Model.qs _

theorem start_range : InRangeOn b.first b.rl.data.active inst.N b.side b.start := by
  have hn : 1 < inst.N := by have := inst.range; omega
  refine Submodule.subset_span ⟨RegEncoding.writeNat b.rl.data.active 1 RegEncoding.zero, ⟨?_, ?_, ?_⟩, rfl⟩
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ b.first_out, RegEncoding.bit_zero]
  · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (hn.trans_le b.capacity)]
    exact hn
  · exact b.write_data _ _ (fun q _ _ => RegEncoding.bit_zero q)

noncomputable def span : Submodule ℂ Model.State :=
  ValidSpan (qs := Model.qs) b.rl.data.active inst.N b.side

theorem start_mem : b.start ∈ b.span := by
  refine Submodule.span_mono ?_ b.start_range
  rintro _ ⟨x, ⟨_, h⟩, rfl⟩
  exact ⟨x, h, rfl⟩

theorem span_clean (σ : KScopes) (p : KParams) (ψ : Model.State) (hψ : ψ ∈ b.span) :
    AFP12.sf_Cl Model.qs (coreT σ p b.rl) ψ := by
  unfold span ValidSpan at hψ
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hx
    exact CleanClosure.ket x (b.clean σ p x hx)
  | zero => exact CleanClosure.zero
  | add _ _ _ _ ha hb => exact CleanClosure.add ha hb
  | smul z _ _ ha => exact CleanClosure.smul z ha

theorem invariant (e q : ℕ) (ψ : Model.State) (hψ : ψ ∈ b.span) :
    evalHighCLM (b.cfg e q).idealGate ψ ∈ b.span := by
  unfold span ValidSpan at hψ
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, ⟨hl, hx⟩, rfl⟩ := hx
    let f := b.cfg e q
    have hi : CoreBasisInput (configContext f) x := ⟨hl, b.entry e q x hx⟩
    have he := IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_good_ket_exact Model.qs
      f.c f.env.N _ _ _ _ x f.env.modulus_gt_one f.env.data_capacity f.coprime f.layout hi.good.1
    change Model.qs.eval (.idealCtrlModMul ..) (Model.qs.ket x) ∈ b.span
    rw [he]
    have hval : (if RegEncoding.bit f.ctrl x then f.c * RegEncoding.toNat b.rl.data.active x % inst.N
        else RegEncoding.toNat b.rl.data.active x) < inst.N := by
      split
      · exact Nat.mod_lt _ (by have := inst.range; omega)
      · exact hl
    exact Submodule.subset_span ⟨_, ⟨(RegEncoding.toNat_writeNat_of_lt _ _ x (hval.trans_le b.capacity)).trans_lt hval,
      b.write_data x _ hx⟩, rfl⟩
  | zero => rw [map_zero]; exact b.span.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact b.span.add_mem ha hb
  | smul z _ _ ha => rw [map_smul]; exact b.span.smul_mem z ha

variable (σ : KScopes) (p : KParams) (ch : Role → FourierChoice)

noncomputable def gate (e q : ℕ) : LowGate :=
  j5AqftTreeCoreRK P t (j5Run σ p b.rl) (j5Classifier b.rl) ch (configContext (b.cfg e q)) (b.workspace e q)

noncomputable def error (e q : ℕ) : ℝ :=
  kickEpsT P t σ p b.rl ch (configContext (b.cfg e q)) (b.workspace e q) +
    (coreQFTBudget ⟨ofTreeShaved P t, ch⟩ (configContext (b.cfg e q)) : ℝ) +
    stepErr 1600 (Shor.Reference.referencePrecision m)

def Measured : Prop :=
  let n := regSize b.rl.x.active
  let input := MState.init (att (j5Run σ p b.rl) b.start)
  let a := fun j => b.gate σ p ch (n - 1 - j) b.first
  ∑ w : List.Vector Bool n, |recordProb ((lowRounds a b.first n).eval input) w.1 -
      recordProb ((semiclassicalIdeal inst.a inst.N n b.rl.data.active b.first).eval input) w.1| ≤
    2 * ∑ j ∈ Finset.range n, b.error σ p ch (n - 1 - j) b.first

theorem measured (hp : P.Admissible) (hs : ScopesOK σ p) (hc : ∀ r, (ch r).ParameterOK) :
    b.Measured σ p ch := by
  let n := regSize b.rl.x.active
  let idx := fun j => n - 1 - j
  have hn : 1 < inst.N := by have := inst.range; omega
  exact j5AqftTreeK_measured P t hp σ p b.rl inst.a inst.N n b.rl.data.active b.first b.side
    hn b.capacity inst.coprime b.first_out b.write_ctrl b.write_data (b.clean σ p) b.start b.start_range
    b.start_unit (fun j => b.cfg (idx j) b.first) ch (fun j => b.layout hs (idx j) b.first)
    (fun j => b.iso (idx j) b.first) (fun j => b.fits ch hc (idx j) b.first)
    (fun j => b.workspace (idx j) b.first) (fun _ _ => ⟨rfl, rfl, rfl, b.control_eq b.mem⟩)
    (fun j _ => b.entry (idx j) b.first)

def ideal (e q : ℕ) : Gate := .idealCtrlModMul ((inst.a ^ (2 ^ e)) % inst.N) inst.N b.rl.data.active q

def Coherent : Prop :=
  let xs := b.rl.x.active.qubits
  ∀ ψ ∈ b.span,
    ‖evalLowCLM (lowSteps (b.gate σ p ch) 0 xs) (att (j5Run σ p b.rl) ψ) -
      evalHighCLM (highSteps b.ideal 0 xs) (att (j5Run σ p b.rl) ψ)‖ ≤
      (∑ i ∈ Finset.range xs.length, b.error σ p ch (0 + i) (xs.getD i 0)) * ‖ψ‖

theorem coherent (hp : P.Admissible) (hs : ScopesOK σ p) (hc : ∀ r, (ch r).ParameterOK) :
    b.Coherent σ p ch := by
  let xs := b.rl.x.active.qubits
  have hi (i : Fin xs.length) : (b.cfg (0 + i.val) (xs.get i)).idealGate = b.ideal (0 + i.val) (xs.get i) := by
    change b.ideal (0 + i.val) (b.control (xs.get i)) = _
    rw [b.control_eq (List.get_mem _ _)]
  refine j5AqftTreeK_coherent P t hp σ p b.rl b.span b.cfg ch (b.layout hs) b.iso (b.fits ch hc)
    b.workspace b.ideal xs 0 hi ?_ ?_ (b.span_clean σ p)
  · intro i
    exact validSpan_le_coreInput (b.cfg _ _) (b.entry _ _)
  · intro i ψ hψ
    rw [← hi i]
    exact b.invariant _ _ ψ hψ

end Board

end Hybrid.J5Aqft.KickCert.TreePilot
