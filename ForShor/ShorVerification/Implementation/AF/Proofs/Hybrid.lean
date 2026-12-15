import Hybrid.AFProvider
import Premises2048
import ForShor.ShorVerification.Implementation.AF.Proofs.Sites
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReference2048
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The HRS-PP-hybrid core with ancilla-free sites: proofs (package P-AF9, J5 hybrid)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF9/run1` (`lean/Final.lean`; CHECK 10/10,
reference judge faithful, `cor:peak` stronger). Run declarations verbatim, wrapped in `namespace Hybrid` (so `Hybrid.AFP9.*`).
The last section adds the reference names of `build_scope/packages/P-AF9/_judge/Reference.lean` in `Hybrid.AFProvider`.

Results: the AF provider (`hybrid/Hybrid/AFProvider.lean`) is exact and walks at `0` at every configuration (with
`FullControlIsolated`); its core is `cfg.approxGate`; its peak is `data + work + 4`, i.e. **4,399** at every 2048-bit
configuration (`afBench2048`, the semiclassical readout's recycled control included). Ross–Selinger figure: the
mixed-fallback engine's one measured ancilla (4,400) is not modelled.

Note: the context-level `AFProviderExactStmt` / `AFProviderWalksStmt` of `AFProvider.lean` are NOT proved here; they are
likely false as stated (no layout hypotheses: the control may lie in an operand, `oddPart` may be even, `work.width` may
be `0`; walks also lack `L.need = AF.zeroNeed`).
-/


set_option maxRecDepth 100000

namespace Hybrid

namespace AFP9

open Shor Shor.QubitCount Hybrid Hybrid.AFProvider ArithmeticAQFT HybridLayout


/-- N1: lowered op lists (controlled or not) evaluate to their gates. -/
theorem evalL_lowerOps_okd (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) (ctrl : Option ℕ) (X Z : Reg) (hd : Shor.Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    ∀ ops : List AF.Op, (∀ o ∈ ops, AF.OpOKD X Z ctrl o) → ∀ ψ : Model.State,
      LowerGateClass.evalL (qs := Model.qs) (AF.lowerOps L ops) ψ =
        Model.qs.eval (AF.opsGate ops) ψ := by
  intro ops
  induction ops with
  | nil =>
    intro _ ψ
    simp [AF.lowerOps, LowGate.sequence, AF.opsGate, LowerGateClass.evalL_id, Model.qs.eval_id]
  | cons o os ih =>
    intro hg ψ
    have ho := hg o (by simp)
    have hos : ∀ o' ∈ os, AF.OpOKD X Z ctrl o' := fun o' h => hg o' (by simp [h])
    have e1 : AF.lowerOps L (o :: os) = AF.opLow L o ;; AF.lowerOps L os := by
      simp [AF.lowerOps, LowGate.sequence]
    rw [e1, LowerGateClass.evalL_seq]
    have e2 : AF.opsGate (o :: os) = o.gate ;; AF.opsGate os := rfl
    rw [e2, Model.qs.eval_seq]
    have hws := AF.op_wsOK L hN ctrl X Z hd hc o ho
    have h1 : LowerGateClass.evalL (qs := Model.qs) (AF.opLow L o) ψ
        = Model.qs.eval o.gate ψ := by
      cases o with
      | cnot c t => exact ho.elim
      | tof a b t => exact ho.elim
      | tap θ a b =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct Model.qs L hP θ _ _ ψ hws
          (AF7aH.clean_univ Model.qs _ _ ψ (AF7aH.fresh0 Model.qs _ _ rfl rfl))
      | ctap θ c a b =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct Model.qs L hP c θ _ _ ψ hws
          (AF7aH.clean_univ Model.qs _ _ ψ (AF7aH.fresh0 Model.qs _ _ rfl rfl))
      | child l θ P Q =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct Model.qs L hP θ _ _ ψ hws
          (AF7aH.clean_univ Model.qs _ _ ψ (AF7aH.fresh0 Model.qs _ _ rfl rfl))
      | cchild l c θ P Q =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct Model.qs L hP c θ _ _ ψ hws
          (AF7aH.clean_univ Model.qs _ _ ψ (AF7aH.fresh0 Model.qs _ _ rfl rfl))
    rw [h1, ih hos]


/-- N4: layout facts (disjointness and control facts) at a configuration. -/
theorem layout_facts {η : ℝ} (cfg : ModMulConfig η) (iso : FullControlIsolated (configContext cfg)) :
    Shor.Disjoint (configContext cfg).data.active (configContext cfg).work.active ∧
    Shor.Disjoint (configContext cfg).work.active (dataCarry (configContext cfg)) ∧
    Shor.Disjoint (dataCarry (configContext cfg)) (configContext cfg).work.active ∧
    Shor.Disjoint (qubitReg (configContext cfg).flag) (dataCarry (configContext cfg)) ∧
    Shor.Disjoint (coreLayout (configContext cfg)).lowWork (coreLayout (configContext cfg)).accum ∧
    Shor.Disjoint (coreLayout (configContext cfg)).highWork (coreLayout (configContext cfg)).accum ∧
    (configContext cfg).ctrl ∉ (configContext cfg).data.active.qubits ∧
    (configContext cfg).ctrl ∉ (configContext cfg).work.active.qubits ∧
    (configContext cfg).ctrl ∉ (dataCarry (configContext cfg)).qubits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Hybrid.coreSites_live (ctx := configContext cfg)
      (p := ((configContext cfg).data.active, (configContext cfg).work.active))
      (List.mem_append_left _ (by simp [rootSites]))).1
  · exact (Hybrid.coreSites_live (ctx := configContext cfg)
      (p := ((configContext cfg).work.active, dataCarry (configContext cfg)))
      (List.mem_append_left _ (by simp [rootSites]))).1
  · exact (Hybrid.coreSites_live (ctx := configContext cfg)
      (p := (dataCarry (configContext cfg), (configContext cfg).work.active))
      (List.mem_append_left _ (by simp [rootSites]))).1
  · exact (Hybrid.coreSites_live (ctx := configContext cfg)
      (p := (qubitReg (configContext cfg).flag, dataCarry (configContext cfg)))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_singleton_self _)))))))).1
  · exact Layout.low_accum _
  · exact Layout.high_accum _
  · exact FullControlIsolated.ctrl_not_data iso
  · exact FullControlIsolated.ctrl_not_work iso
  · exact FullControlIsolated.ctrl_not_dataCarry iso


theorem opLow_walk (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (ctrl : Option ℕ) (X Z : Reg) (Ls : Finset ℕ) (hd : Shor.Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits)
    (hX : regQubitSet X ⊆ Ls) (hZ : regQubitSet Z ⊆ Ls) (hcL : ∀ c, ctrl = some c → c ∈ Ls) :
    ∀ o : AF.Op, AF.OpOKD X Z ctrl o →
      WalkFact (scratchFor L.policy.negation) Ls (AF.opLow L o) 0 := by
  intro o h
  have hws := AF.op_wsOK L hN ctrl X Z hd hc o h
  have hl := AF.OpOKD.live h hX hZ hcL
  have hres : ∀ x z : ExtReg, x.reserve = Reg.empty → z.reserve = Reg.empty →
      _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) := by
    intro x z hx hz
    rw [hx, hz]; simp [Reg.empty, regQubitSet]
  cases o with
  | cnot _ _ => exact h.elim
  | tof _ _ _ => exact h.elim
  | tap θ a b =>
    show WalkFact (scratchFor L.policy.negation) Ls (L.lowerSignedPhaseProd θ (AF.bitReg a) (AF.bitReg b)) 0
    obtain ⟨ha, hb⟩ := hl
    obtain ⟨af, pk, wf⟩ := hPW hP θ (AF.bitReg a) (AF.bitReg b) hws Ls (AF.bit_sub ha)
      (AF.bit_sub hb) (hres _ _ rfl rfl)
    exact WalkFact.of_forward af (by simpa [LowGate.peakQubitsFor, AF.zeroWalk] using pk) wf
  | ctap θ c a b =>
    show WalkFact (scratchFor L.policy.negation) Ls (L.lowerCSignedPhaseProd c θ (AF.bitReg a) (AF.bitReg b)) 0
    obtain ⟨hcl, ha, hb⟩ := hl
    obtain ⟨af, pk, wf⟩ := hCW hP c θ (AF.bitReg a) (AF.bitReg b) hws Ls hcl (AF.bit_sub ha)
      (AF.bit_sub hb) (hres _ _ rfl rfl)
    exact WalkFact.of_forward af (by simpa [LowGate.peakQubitsFor, AF.zeroWalk] using pk) wf
  | child l θ R S =>
    show WalkFact (scratchFor L.policy.negation) Ls (L.lowerSignedPhaseProd θ (ExtReg.ofReg R) (ExtReg.ofReg S)) 0
    obtain ⟨hR, hS⟩ := hl
    obtain ⟨af, pk, wf⟩ := hPW hP θ (ExtReg.ofReg R) (ExtReg.ofReg S) hws Ls hR hS
      (hres _ _ rfl rfl)
    exact WalkFact.of_forward af (by simpa [LowGate.peakQubitsFor, AF.zeroWalk] using pk) wf
  | cchild l c θ R S =>
    show WalkFact (scratchFor L.policy.negation) Ls (L.lowerCSignedPhaseProd c θ (ExtReg.ofReg R) (ExtReg.ofReg S)) 0
    obtain ⟨hcl, hR, hS⟩ := hl
    obtain ⟨af, pk, wf⟩ := hCW hP c θ (ExtReg.ofReg R) (ExtReg.ofReg S) hws Ls hcl hR hS
      (hres _ _ rfl rfl)
    exact WalkFact.of_forward af (by simpa [LowGate.peakQubitsFor, AF.zeroWalk] using pk) wf

theorem afSites_walk (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (Ls : Finset ℕ) (X Z : Reg) (hd : Shor.Disjoint X Z)
    (hX : regQubitSet X ⊆ Ls) (hZ : regQubitSet Z ⊆ Ls) :
    (∀ θ, WalkFact (scratchFor L.policy.negation) Ls (AF.lowerPhaseProdUsingAF L θ X Z) 0) ∧
    (∀ (c : ℕ) θ, c ∉ X.qubits → c ∉ Z.qubits → c ∈ Ls →
      WalkFact (scratchFor L.policy.negation) Ls (AF.lowerCPhaseProdUsingAF L c θ X Z) 0) := by
  refine ⟨fun θ => ?_, fun c θ hcX hcZ hcL => ?_⟩
  · unfold AF.lowerPhaseProdUsingAF AF.lowerOps
    apply sequence_fact
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    exact opLow_walk L hN hP hPW hCW none X Z Ls hd (by simp) hX hZ (by simp) o
      (AF.callChild_okd 0 none θ X Z false false o ho)
  · unfold AF.lowerCPhaseProdUsingAF AF.lowerOps
    apply sequence_fact
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
    exact opLow_walk L hN hP hPW hCW (some c) X Z Ls hd
      (fun c' h' => by cases h'; exact ⟨hcX, hcZ⟩) hX hZ
      (fun c' h' => by cases h'; exact hcL) o
      (AF.callChild_okd 0 (some c) θ X Z false false o ho)


/-- N9: `scaledCT (afMiddle L) a r` walks at `0`, for every `a`. -/
theorem scaledCT_afMiddle_walk (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (Ls : Finset ℕ) (a : ℤ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regQubitSet r ⊆ Ls →
      WalkFact (scratchFor L.policy.negation) Ls (scaledCT (afMiddle L) a r) 0 := by
  have h8 : ∀ (X Z : Reg), Shor.Disjoint X Z → regQubitSet X ⊆ Ls → regQubitSet Z ⊆ Ls →
      ∀ θ, WalkFact (scratchFor L.policy.negation) Ls (afMiddle L X Z θ) 0 :=
    fun X Z hd hX hZ θ => (afSites_walk L hN hP hPW hCW Ls X Z hd hX hZ).1 θ
  intro n
  induction n with
  | zero =>
    intro r hr _
    rw [scaledCT_of_zero _ _ (by omega)]
    exact WalkFact.id
  | succ n ih =>
    intro r hr hL
    by_cases h0 : regSize r = 0
    · rw [scaledCT_of_zero _ _ h0]
      exact WalkFact.id
    by_cases h1 : regSize r = 1
    · rw [scaledCT_of_one _ _ h1]
      apply WalkFact.H
      apply hL
      rw [QubitCount.mem_regQubitSet]
      exact List.get_mem _ _
    have h2 : 2 ≤ regSize r := by omega
    rw [scaledCT_of_two _ _ h2]
    have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega)
      ((regQubitSet_rightReg r).trans hL)
    have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega)
      ((regQubitSet_leftReg r).trans hL)
    have fM := h8 (leftReg r) (rightReg r) (AF7aH.leftRight_disj r)
      ((regQubitSet_leftReg r).trans hL) ((regQubitSet_rightReg r).trans hL)
      (2 * (a : ℚ) / ASize r)
    have fX := WalkFact.RadixReverse L.policy.negation (regSize r / 2) hL
    refine (fR.seq (fM.seq (fL.seq fX))).congr ?_
    simp


/-! ## Auxiliary: the walks from the layout facts, and the iso-free base count -/

theorem walks_of_facts (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible)
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    {η : ℝ} (cfg : ModMulConfig η) (hw : 0 < (configContext cfg).work.width)
    (d1 : Shor.Disjoint (configContext cfg).data.active (configContext cfg).work.active)
    (d2 : Shor.Disjoint (configContext cfg).work.active (dataCarry (configContext cfg)))
    (d3 : Shor.Disjoint (dataCarry (configContext cfg)) (configContext cfg).work.active)
    (d4 : Shor.Disjoint (qubitReg (configContext cfg).flag) (dataCarry (configContext cfg)))
    (d5 : Shor.Disjoint (coreLayout (configContext cfg)).lowWork (coreLayout (configContext cfg)).accum)
    (d6 : Shor.Disjoint (coreLayout (configContext cfg)).highWork (coreLayout (configContext cfg)).accum)
    (c1 : (configContext cfg).ctrl ∉ (configContext cfg).data.active.qubits)
    (c2 : (configContext cfg).ctrl ∉ (configContext cfg).work.active.qubits)
    (c3 : (configContext cfg).ctrl ∉ (dataCarry (configContext cfg)).qubits) :
    (afProvider L (configContext cfg)).Walks (configContext cfg) L.policy.negation afTerms := by
  have ct : ∀ (r : Reg) (a : ℤ), regQubitSet r ⊆ hybridBase (configContext cfg) →
      WalkFact (scratchFor L.policy.negation) (hybridBase (configContext cfg))
        (scaledCT (afMiddle L) a r) 0 :=
    fun r a hr => scaledCT_afMiddle_walk L hN hP hPW hCW _ a (regSize r) r le_rfl hr
  have S := fun {X Z : Reg} (hd : Shor.Disjoint X Z)
      (hX : regQubitSet X ⊆ hybridBase (configContext cfg))
      (hZ : regQubitSet Z ⊆ hybridBase (configContext cfg)) =>
    afSites_walk L hN hP hPW hCW _ X Z hd hX hZ
  exact
    { qft1 := ct _ 1 work_sub_hybridBase
      qft2 := ct _ 1 dataCarry_sub_hybridBase
      qft5 := ct _ 1 work_sub_hybridBase
      cmpWide := ct _ 1 (wideOf_sub_hybridBase hw)
      cmpCarry := ct _ 1 dataCarry_sub_hybridBase
      cmpAccum := ct _ 1 accum_sub_hybridBase
      cmpLowM := ct _ _ lowWork_sub_hybridBase
      cmpLow := ct _ 1 lowWork_sub_hybridBase
      site3 := fun θ => (S d4 flagReg_sub_hybridBase dataCarry_sub_hybridBase).1 θ
      site4Low := fun θ => (S d5 lowWork_sub_hybridBase accum_sub_hybridBase).1 θ
      site4High := fun _ θ => (S d6 highWork_sub_hybridBase accum_sub_hybridBase).1 θ
      load := (S d1 data_sub_hybridBase work_sub_hybridBase).2 _ _ c1 c2 ctrl_mem_hybridBase
      subtract := (S d2 work_sub_hybridBase dataCarry_sub_hybridBase).1 _
      unload := (S d3 dataCarry_sub_hybridBase work_sub_hybridBase).2 _ _ c3 c2
        ctrl_mem_hybridBase }

theorem dataCarry_work_disj' (ctx : ArithmeticContext) :
    Shor.Disjoint (dataCarry ctx) ctx.work.active := by
  rw [Shor.Disjoint, List.disjoint_left]
  intro q hq hw
  have ho : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ hq
  rw [Gate.ExtReg.ownedQubits_grow] at ho
  exact ctx.hworkspace.2.2 ho (List.mem_append_left _ hw)

/-- The disjointness facts, for any context (no isolation hypothesis). -/
theorem layout_D (ctx : ArithmeticContext) :
    Shor.Disjoint ctx.data.active ctx.work.active ∧
    Shor.Disjoint ctx.work.active (dataCarry ctx) ∧
    Shor.Disjoint (dataCarry ctx) ctx.work.active ∧
    Shor.Disjoint (qubitReg ctx.flag) (dataCarry ctx) ∧
    Shor.Disjoint (coreLayout ctx).lowWork (coreLayout ctx).accum ∧
    Shor.Disjoint (coreLayout ctx).highWork (coreLayout ctx).accum := by
  refine ⟨?_, List.Disjoint.symm (dataCarry_work_disj' ctx), dataCarry_work_disj' ctx, ?_,
    (coreLayout ctx).low_accum, (coreLayout ctx).high_accum⟩
  · rw [Shor.Disjoint, List.disjoint_left]
    intro q hd hw
    exact ctx.hworkspace.2.2 (List.mem_append_left _ hd) (List.mem_append_left _ hw)
  · have hf : ctx.flag ∉ (dataCarry ctx).qubits := by
      rw [dataCarry_qubits]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(coreLayout ctx).flag_not_data, (coreLayout ctx).flag_ne_top⟩
    rw [Shor.Disjoint, List.disjoint_left]
    intro q hq hd
    simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
    exact hf (hq ▸ hd)

/-- `hybridBase` count, using only the layout part of the isolation (not the scratch part). -/
theorem hybridBase_card' (ctx : ArithmeticContext)
    (h1 : ctx.ctrl ∉ ctx.data.ownedQubits) (h2 : ctx.ctrl ∉ ctx.work.ownedQubits)
    (h4 : ctx.ctrl ≠ ctx.flag) :
    (hybridBase ctx).card = ctx.data.width + ctx.work.width + 4 := by
  have e : (coreLayout ctx).lowWork.qubits ++ (coreLayout ctx).highWork.qubits =
      ctx.work.active.qubits := by
    rw [← Layout.work_qubits, coreLayout_work]
  have hd := (coreLayout ctx).distinct
  rw [e] at hd
  change (ctx.flag :: dataTop ctx :: step4Helper ctx ::
    (ctx.work.active.qubits ++ ctx.data.active.qubits)).Nodup at hd
  have hctrl : ctx.ctrl ∉ ctx.flag :: dataTop ctx :: step4Helper ctx ::
      (ctx.work.active.qubits ++ ctx.data.active.qubits) := by
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨h4, fun h => h1 ?_, fun h => h2 ?_, fun h => h2 ?_, fun h => h1 ?_⟩
    · rw [h]; exact List.mem_append_right _ (dataTop_mem ctx)
    · rw [h]; exact List.mem_append_right _ (step4Helper_mem ctx)
    · exact List.mem_append_left _ h
    · exact List.mem_append_left _ h
  have hnd := List.nodup_cons.mpr ⟨hctrl, hd⟩
  have hset : hybridBase ctx = (ctx.ctrl :: ctx.flag :: dataTop ctx :: step4Helper ctx ::
      (ctx.work.active.qubits ++ ctx.data.active.qubits)).toFinset := by
    ext q
    rw [mem_hybridBase, List.mem_toFinset]
    simp only [List.mem_cons, List.mem_append]
    tauto
  rw [hset, List.toFinset_card_of_nodup hnd]
  have hw : ctx.work.width = ctx.work.active.qubits.length := rfl
  have hdw : ctx.data.width = ctx.data.active.qubits.length := rfl
  simp only [List.length_cons, List.length_append]
  omega

section Claims

variable (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (hP : L.policy.Admissible)

include hN hP in
/-- lem:middleExact -/
theorem afMiddle_exact (code : Model.ModelBasis → Prop) :
    MiddleExact Model.qs code (afMiddle L) := by
  intro x z hd θ b _hb
  unfold afMiddle
  rw [AF7aH.twiddle_AF Model.qs L hP hN θ x z hd,
    AF.phaseProdUsingAF_ket Model.qs θ x z hd b, macroPhase_eq_turnPhase]

include hN hP in
/-- N3a: controlled AF root law. -/
theorem afRoot_ctrl_law (code : Model.ModelBasis → Prop) (c : ℕ) (φ : Angle) (x z : Reg)
    (hd : Shor.Disjoint x z) (hcx : c ∉ x.qubits) (hcz : c ∉ z.qubits) :
    RootLaw code (AF.lowerCPhaseProdUsingAF L c φ x z) (some c) φ x z := by
  intro b _
  rw [evalLowCLM_apply]
  unfold AF.lowerCPhaseProdUsingAF
  rw [evalL_lowerOps_okd L hN hP (some c) x z hd
    (fun c' h => by obtain rfl := Option.some.inj h; exact ⟨hcx, hcz⟩) _
    (AF.callChild_okd 0 (some c) φ x z false false)]
  have h := AF.cPhaseProdUsingAF_ket Model.qs c φ x z hd hcx hcz b
  unfold Gate.CPhaseProdUsingAF at h
  first | exact h

include hN hP in
/-- N3b: uncontrolled AF root law. -/
theorem afRoot_law (code : Model.ModelBasis → Prop) (φ : Angle) (x z : Reg)
    (hd : Shor.Disjoint x z) :
    RootLaw code (AF.lowerPhaseProdUsingAF L φ x z) none φ x z := by
  intro b _
  rw [evalLowCLM_apply]
  rw [AF7aH.twiddle_AF Model.qs L hP hN φ x z hd]
  have h := AF.phaseProdUsingAF_ket Model.qs φ x z hd b
  first | exact h

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg))

include hN hP profile iso in
/-- thm:exact -/
theorem afProvider_exact (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) :
    (afProvider L (configContext cfg)).Exact (configContext cfg) pl := by
  obtain ⟨d1, d2, d3, d4, d5, d6, c1, c2, c3⟩ := layout_facts cfg iso
  have m := afMiddle_exact L hN hP pl.code
  have hodd : Odd (oddPart (configContext cfg) : ℤ) := (coreLayout_admitted cfg profile).odd
  exact
  { qft1 := scaledCT_law Model.qs m (by decide) hpl.work_writeStable
    qft2 := scaledCT_law Model.qs m (by decide) hpl.dataCarry_writeStable
    qft5 := scaledCT_law Model.qs m (by decide) hpl.work_writeStable
    cmpWide := scaledCT_law Model.qs m (by decide) hpl.wideOf_writeStable
    cmpCarry := scaledCT_law Model.qs m (by decide) hpl.dataCarry_writeStable
    cmpAccum := scaledCT_law Model.qs m (by decide) hpl.accum_writeStable
    cmpLow := scaledCT_law Model.qs m (by decide) hpl.lowWork_writeStable
    cmpLowM := scaledCT_law Model.qs m hodd.neg hpl.lowWork_writeStable
    site3 := m.siteLaw d4
    site4Low := m.siteLaw d5
    site4High := fun _ => m.siteLaw d6
    load := afRoot_ctrl_law L hN hP pl.code _ _ _ _ d1 c1 c2
    subtract := afRoot_law L hN hP pl.code _ _ _ d2
    unload := afRoot_ctrl_law L hN hP pl.code _ _ _ _ d3 c3 c2 }

include hN hP iso in
/-- cor:eval -/
theorem afCore_eval (hcap : P₀Capacity (configContext cfg))
    (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs)
        ((afProvider L (configContext cfg)).core cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  have hpl : CorePools (configContext cfg) emptyPools := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
      simp [emptyPools, Reg.empty] at hq
  exact SiteProvider.core_eval cfg profile emptyPools hpl
    (afProvider_exact L hN hP cfg profile iso emptyPools hpl) iso hcap hψ

include hN hP profile iso in
/-- thm:walks -/
theorem afProvider_walks
    (hPW : PhaseProductLowerer.PlanWalk L AF.zeroWalk)
    (hCW : PhaseProductLowerer.CPlanWalk L AF.zeroWalk) :
    (afProvider L (configContext cfg)).Walks (configContext cfg) L.policy.negation afTerms := by
  obtain ⟨d1, d2, d3, d4, d5, d6, c1, c2, c3⟩ := layout_facts cfg iso
  exact walks_of_facts L hN hP hPW hCW cfg (configContext_work_pos cfg profile)
    d1 d2 d3 d4 d5 d6 c1 c2 c3

end Claims

section Peak

variable {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
  (iso : FullControlIsolated (configContext cfg))

/-- cor:peak -/
theorem afPeak_ofShaved (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ((afProvider (PhaseProductLowerer.ofPolicyShaved P) (configContext cfg)).core cfg profile).peakQubitsFor
        (PhaseProductLowerer.ofPolicyShaved P).policy.negation (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := layout_D (configContext cfg)
  have l := cfg.layout
  have c1 : (configContext cfg).ctrl ∉ (configContext cfg).data.active.qubits :=
    fun h => l.2.2.2.1 (List.mem_append_left _ h)
  have c2 : (configContext cfg).ctrl ∉ (configContext cfg).work.active.qubits :=
    fun h => l.2.2.2.2.1 (List.mem_append_left _ h)
  have c3 : (configContext cfg).ctrl ∉ (dataCarry (configContext cfg)).qubits := by
    intro h
    have ho : (configContext cfg).ctrl ∈ ((configContext cfg).data.grow 1).ownedQubits :=
      List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact l.2.2.2.1 ho
  have hW := walks_of_facts (PhaseProductLowerer.ofPolicyShaved P)
    (PhaseProductLowerer.ofPolicyShaved_need P) hP (AF.ofPolicyShavedOf_walk P _ _).1 (AF.ofPolicyShavedOf_walk P _ _).2 cfg
    (configContext_work_pos cfg profile) d1 d2 d3 d4 d5 d6 c1 c2 c3
  rw [SiteProvider.core_peak cfg profile hW,
    hybridBase_card' (configContext cfg) l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2, afTerms_total]

end Peak

/-- cor:target2048, first part. -/
theorem afTarget2048_ofShaved (P : ShorLoweringPolicy) (hP : P.Admissible) :
    AFPeak2048Stmt (PhaseProductLowerer.ofPolicyShaved P) := by
  intro η cfg profile hd hw iso
  rw [afPeak_ofShaved cfg profile P hP, hd, hw]

/-- cor:target2048, second part. -/
theorem afTarget2048_reference : AFPeak2048Stmt PhaseProductLowerer.ReferenceAF.afLowerer2048 := by
  exact afTarget2048_ofShaved _ PolicySubmission.Policies.AfPp2048.admissible

/-- generic eval at the reference lowerer, for any context equal to `configContext cfg`. -/
theorem afCore_eval_ref {η : ℝ} (Γ : ArithmeticContext) (cfg : ModMulConfig η)
    (hΓ : Γ = configContext cfg) (profile : FactoringProfile (configContext cfg))
    (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity Γ) (ψ : Model.State) (hψ : ψ ∈ coreInputCode Γ) :
    LowerGateClass.evalL (qs := Model.qs)
        ((afProvider PhaseProductLowerer.ReferenceAF.afLowerer2048 Γ).core cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  subst hΓ
  exact afCore_eval (PhaseProductLowerer.ofPolicyShaved PolicySubmission.Policies.AfPp2048.policy.policy)
    (PhaseProductLowerer.ofPolicyShaved_need _) PolicySubmission.Policies.AfPp2048.admissible
    cfg profile iso hcap ψ hψ

-- owner ruling 2026-12-11: `{ℓ}` is unused, but the published statement (`ShaveRecord.censusNames`) stays
-- byte-identical, and an implicit binder prints, so the binder keeps its name: the one linter exemption (PLAN.md)
set_option linter.unusedVariables false in
/-- cor:bench2048 -/
theorem afBench2048 {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N Reference.m2048 R ctrl) :
    ((afProvider PhaseProductLowerer.ReferenceAF.afLowerer2048 (ctx2048 hN hR hc hctrl)).core
          (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)).peakQubitsFor
        PhaseProductLowerer.ReferenceAF.afLowerer2048.policy.negation
        (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 ∧
    ∀ ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl),
      LowerGateClass.evalL (qs := Model.qs)
          ((afProvider PhaseProductLowerer.ReferenceAF.afLowerer2048 (ctx2048 hN hR hc hctrl)).core
            (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)) ψ =
        Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate ψ := by
  refine ⟨?_, fun ψ hψ => ?_⟩
  · have h := afTarget2048_reference (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
      (by rw [configContext_data_width, dataWidth_2048 hN])
      (by rw [configContext_work_width]; exact workWidth_m2048 hN)
      (iso2048 hN hR hc hctrl)
    exact h
  · exact afCore_eval_ref (ctx2048 hN hR hc hctrl) (cfg2048 hN hR hc hctrl) rfl
      (profile2048 hN hR hc hctrl) (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) ψ hψ

/-- lem:nv, part (i): witnesses. -/
theorem afNV_witness :
    ∃ (N : ℕ) (R : ReserveSizes) (c ctrl : ℕ),
      Is2048Bit N ∧ R.Ready ∧ Nat.Coprime c N ∧ ControlOutside N Reference.m2048 R ctrl := by
  have hN : Is2048Bit (2 ^ 2047) :=
    ⟨le_refl _, pow_lt_pow_right₀ (by norm_num) (by norm_num)⟩
  exact ⟨2 ^ 2047, ⟨1, 3, 2, 2⟩, 1,
    HybridLayout.firstControl (2 ^ 2047) ⟨1, 3, 2, 2⟩ (one_lt_of_is2048Bit hN), hN,
    ⟨by decide, by decide, by decide⟩, Nat.coprime_one_left _,
    HybridLayout.firstControl_outside (one_lt_of_is2048Bit hN)⟩

/-- lem:nv, part (ii): the roots and Step-4 product at 2048 are shaved nodes. -/
theorem afNV_shaved :
    AF.shavedAt PolicySubmission.Policies.AfPp2048.policy.policy 2048 2347 = true ∧
    AF.shavedAt PolicySubmission.Policies.AfPp2048.policy.policy 2347 2049 = true ∧
    AF.shavedAt PolicySubmission.Policies.AfPp2048.policy.policy 2049 2347 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end AFP9

end Hybrid

/-! ## Reference-name aliases (P-AF9 `_judge/Reference.lean`) -/

namespace Hybrid
namespace AFProvider

open Shor ArithmeticAQFT HybridLayout
open Shor.QubitCount

theorem afMiddle_exact (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) (code : Model.ModelBasis → Prop) :
    MiddleExact Model.qs code (afMiddle L) := AFP9.afMiddle_exact L hN hP code

theorem afProvider_exact (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (pl : PolicyPools) (hpl : CorePools (configContext cfg) pl) :
    (afProvider L (configContext cfg)).Exact (configContext cfg) pl :=
  AFP9.afProvider_exact L hN hP cfg profile iso pl hpl

theorem afCore_eval (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) ((afProvider L (configContext cfg)).core cfg profile) ψ =
      Model.qs.eval cfg.approxGate ψ :=
  AFP9.afCore_eval L hN hP cfg profile iso hcap ψ hψ

theorem afProvider_walks (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (hW : PhaseProductLowerer.PlanWalk L AF.zeroWalk) (hC : PhaseProductLowerer.CPlanWalk L AF.zeroWalk)
    (hP : L.policy.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (afProvider L (configContext cfg)).Walks (configContext cfg) L.policy.negation afTerms :=
  AFP9.afProvider_walks L hN hP cfg profile iso hW hC

theorem afPeak_shaved (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (_iso : FullControlIsolated (configContext cfg)) :
    ((afProvider (PhaseProductLowerer.ofPolicyShaved P) (configContext cfg)).core cfg profile).peakQubitsFor
        (PhaseProductLowerer.ofPolicyShaved P).policy.negation (hybridBase (configContext cfg)) =
      (configContext cfg).data.width + (configContext cfg).work.width + 4 :=
  AFP9.afPeak_ofShaved cfg profile P hP

theorem afPeak2048_shaved (P : ShorLoweringPolicy) (hP : P.Admissible) :
    AFPeak2048Stmt (PhaseProductLowerer.ofPolicyShaved P) := AFP9.afTarget2048_ofShaved P hP

theorem afPeak2048_afPp : AFPeak2048Stmt PhaseProductLowerer.ReferenceAF.afLowerer2048 :=
  AFP9.afTarget2048_reference

theorem afPeak_cfg2048 {N : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N Reference.m2048 R ctrl) :
    ((afProvider PhaseProductLowerer.ReferenceAF.afLowerer2048 (ctx2048 hN hR hc hctrl)).core
        (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)).peakQubitsFor
        PhaseProductLowerer.ReferenceAF.afLowerer2048.policy.negation
        (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 :=
  (AFP9.afBench2048 (ℓ := 0) hN hR hc hctrl).1

theorem afCore_eval_cfg2048 {N : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N Reference.m2048 R ctrl)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl)) :
    LowerGateClass.evalL (qs := Model.qs)
        ((afProvider PhaseProductLowerer.ReferenceAF.afLowerer2048 (ctx2048 hN hR hc hctrl)).core
          (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)) ψ =
      Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate ψ :=
  (AFP9.afBench2048 (ℓ := 0) hN hR hc hctrl).2 ψ hψ

theorem nonvacuous :
    (∃ (N : ℕ) (R : ReserveSizes) (c ctrl : ℕ), Is2048Bit N ∧ R.Ready ∧ Nat.Coprime c N ∧
      ControlOutside N Reference.m2048 R ctrl) ∧
    ([(2048, 2347), (2347, 2049), (2049, 2347)].map fun p =>
      AF.shavedAt PolicySubmission.Policies.AfPp2048.policy.policy p.1 p.2) = [true, true, true] := by
  obtain ⟨h1, h2, h3⟩ := AFP9.afNV_shaved
  refine ⟨AFP9.afNV_witness, ?_⟩
  simp only [List.map_cons, List.map_nil, h1, h2, h3]

end AFProvider
end Hybrid
