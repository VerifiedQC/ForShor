import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickCorrect
import ForShor.Extensions.HRSHybrid.Proofs.ShaveTreeCoherentPeak

/-!
# P-Q5, tree: the tree kick-form quotient board's success bound and peak (lane Q, by hand)

* `Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrect P t : QuotientTreeSemiclassicalKickCorrectStmt P t` (C1, tree).
* `Shor.AF.Quotient.quotientTreeSemiclassicalKickPeak2048 P t : QuotientTreeSemiclassicalKickPeak2048Stmt P t` (C2, tree).

Both closed, for every policy and tree.

**C1.** Lane K's K5 transport (`KickJ5Parts` to `KickJ5M`, `KickJ5Q`) and lane Q's policy proof (`KickCorrect`, plus
P-Q4's `Board`) are generic in the kick tree `t` but fix the lowerer `ofPolicyShaved P`. Every declaration that
depends on the lowerer is restated here for `ofTreeShaved P t`, with the suffix `Tq` and the original text otherwise
unchanged. The policy-only facts it uses are replaced by their tree twins: `AFP12T` for `AFP12`'s step and
semiclassical transports, `ofTreeShavedFacts`, `ofTreeShaved_needQ`, `ReferenceAF.j5TreeSemiclassical(Gate)`,
`quotientTreeSemiclassical(Correct)` and `j5TreeSemiclassicalK`. A declaration that names the tree but has no
binder for it takes the section variable `t` as its first explicit argument. Lowerer-free declarations are
reused directly.

**C2.** `KickPeak`'s nodes, twinned the same way. The only new fact is `hmidT`: `lowerGateRecK` sends the tree
plan to its signed product, because `treeSignedPlanOf` is a base or a `signedBy` node at every tree. The plain-QFT
walk comes from `ofTreeShavedFacts`, and the strip lemmas from `AFP14T`.
-/

namespace Shor.PhaseProductLowerer

/-- The tree lowerer's reserve need is zero (`ofPolicyShaved_need`'s twin). -/
@[simp] theorem ofTreeShaved_needQ (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (ofTreeShaved P t).need = AF.zeroNeed := rfl

end Shor.PhaseProductLowerer

namespace Shor.AF.KickBoards

/-- The kick run of the tree's semiclassical J5 circuit (`j5SemiclassicalRun` with `ofTreeShaved P t`). -/
abbrev j5TreeSemiclassicalRunQ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KickLower.KScopes)
    (p : KickLower.KParams) (inst : ShorOrderFindingInstance) (m : ℕ) : KickLower.KRun :=
  j5Run σ p (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m)

end Shor.AF.KickBoards

-- ===== KickJ5Parts.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Helper definitions (predicates only) -/

section Defs

variable (qs : QSemantics) [RegEncoding qs.Basis]

variable [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The printed (reference) circuit of a gate: the lowering of its `fullBoardAF 1` rewrite. -/
noncomputable def sf_printedTq (P : ShorLoweringPolicy) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) :
    LowGate :=
  (ofTreeShaved P t).lowerGate (AF.fullBoardAF 1 G) (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws)

/-- The ledger budget of a gate: `epsOf` of the ledger-mode kicked circuit. -/
noncomputable def sf_budgetTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) : ℝ :=
  epsOf k.p (ledgerUnits (lowerGateK P t (ofTreeShaved P t) (k.withMode .ledger) rho cls G hws))

end Defs
/-! ## N1 ISO. Every `LowGate` is a global isometry.  [firm statement; the `adj` case may need the reverse law
(`evalL_apply_adj`, `LowLocality.lean`), which the workbench has] -/

section Nodes
variable {qs : QSemantics} [RegEncoding qs.Basis]

end Nodes

/-! ## N4 CIRC. Chord at most arc. [firm; numerically checked] -/

/-! ## N6 ATT. The catalyst is a tensor factor. -/

section N6

variable {qs : QSemantics} [RegEncoding qs.Basis]

end N6

/-! ## N7 FOOT. Footprints and never-written qubits. -/

theorem sf_N7_printed_footprintTq (P : ShorLoweringPolicy) (G : Gate) (h : (ofTreeShaved P t).GateWorkspaceOK G) :
    (↑((ofTreeShaved P t).lowerGate G h).lowFootprint : Set ℕ) ⊆ G.qubitSupport :=
  sf_lowerGate_foot _ (ofTreeShavedFacts P t).footprint G h
theorem sf_N7_layout_semiclassicalTq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (g : Gate)
    (_hg : ∀ q ∈ g.qubitSupport, q ≤ layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
      (ofTreeShaved P t) inst m)) :
    ∀ q ∈ (j5TreeSemiclassicalRunQ P t σ p inst m).lay.cat.qubits ++ (j5TreeSemiclassicalRunQ P t σ p inst m).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q := by
  intro q hq
  exact (sf_runLayout_ge σ p _ _).1 q hq

/-! ## N8 WIDTH. Size, scopes, relabel. -/

/-- N8a: `KickSizeOK` gives every register width below `bigMstar`. [firm statement; the arithmetic is
`log2 N < 2^20`, so widths are at most about `2^21 + 64`] -/
theorem sf_N8_widthsTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) :
    sf_widthsOK (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ∧
    sf_widthsOK (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) := by
  obtain ⟨hx, hd, hw, hs⟩ := sf_ref_widths inst m hK
  have hb : (2 : ℕ) ^ 24 + 1 < bigMstar := by unfold bigMstar; norm_num
  have hI : ∀ lo n : ℕ, regSize (Reg.interval lo n) = n := fun lo n => sf_interval_width lo n
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · have := sf_regSize_grow_le (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data
      have h2 : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.active
          < 2 ^ 21 := by
        show regSize (Reg.interval _ _) < _
        rw [hI]; omega
      omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · have := sf_regSize_grow_le (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m).data
      have h2 : regSize (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m).data.active
          < 2 ^ 21 := by
        show regSize (Reg.interval _ _) < _
        rw [hI]; omega
      omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega

/-! ## N9 SKEL. Skeleton equalities. -/

/-! ## N10 SITE. Site-level error. -/

section N10

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_evalL_lowerOpsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (ctrl : Option ℕ) (X Z : Reg)
    (hd : Disjoint X Z) (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    ∀ ops : List AF.Op, (∀ o ∈ ops, AF.OpOKD X Z ctrl o) → ∀ ψ : qs.State,
      LowerGateClass.evalL (qs := qs) (AF.lowerOps (ofTreeShaved P t) ops) ψ =
        qs.eval (AF.opsGate ops) ψ := by
  have hN : (ofTreeShaved P t).need = AF.zeroNeed := PhaseProductLowerer.ofTreeShaved_needQ P t
  intro ops
  induction ops with
  | nil =>
    intro _ ψ
    simp [AF.lowerOps, LowGate.sequence, AF.opsGate, LowerGateClass.evalL_id, qs.eval_id]
  | cons o os ih =>
    intro hg ψ
    have ho := hg o (by simp)
    have hos : ∀ o' ∈ os, AF.OpOKD X Z ctrl o' := fun o' h => hg o' (by simp [h])
    have e1 : AF.lowerOps (ofTreeShaved P t) (o :: os) = AF.opLow (ofTreeShaved P t) o ;; AF.lowerOps (ofTreeShaved P t) os := by
      simp [AF.lowerOps, LowGate.sequence]
    rw [e1, LowerGateClass.evalL_seq]
    have e2 : AF.opsGate (o :: os) = o.gate ;; AF.opsGate os := rfl
    rw [e2, qs.eval_seq]
    have hws := AF.op_wsOK (ofTreeShaved P t) hN ctrl X Z hd hc o ho
    have h1 : LowerGateClass.evalL (qs := qs) (AF.opLow (ofTreeShaved P t) o) ψ
        = qs.eval o.gate ψ := by
      cases o with
      | cnot c t => exact ho.elim
      | tof a b t => exact ho.elim
      | tap θ a b =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs (ofTreeShaved P t) hP θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | ctap θ c a b =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct qs (ofTreeShaved P t) hP c θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | child l θ Pr Qr =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs (ofTreeShaved P t) hP θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | cchild l c θ Pr Qr =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct qs (ofTreeShaved P t) hP c θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
    rw [h1, ih hos]

theorem sf_N10_printed_diagTq (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams) (lay : KLayout)
    (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (b : qs.Basis) (hxz : Disjoint x z)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (hap : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ lay.cat.qubits) :
    LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false))
        (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  have hev := sf_evalL_lowerOpsTq t (qs := qs) P hP ctrl x z hxz hc _ (AF.stripOps_okd 1 ctrl phi x z false false)
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false)))
    _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  rw [hev]
  have hx : RegEncoding.toNat x b' = RegEncoding.toNat x b :=
    sf_toNat_congr x b' b (fun q hq => hb' q (hap q (Or.inl hq)))
  have hz : RegEncoding.toNat z b' = RegEncoding.toNat z b :=
    sf_toNat_congr z b' b (fun q hq => hb' q (hap q (Or.inr (Or.inl hq))))
  have hu : ∀ R : Reg, KickForm.valOn R false (fun q => RegEncoding.bit q b) = ((RegEncoding.toNat R b : ℕ) : ℚ) := by
    intro R
    rw [sf_valOn_false, AF.uval_bits_eq_toNat]
    simp
  cases ctrl with
  | none =>
    have e1 : qs.eval (AF.opsGate (stripOps 1 none phi x z false false)) (qs.ket b') =
        qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b') :=
      AF7aH.A12_using qs 1 le_rfl phi x z hxz (qs.ket b')
    rw [e1, AF7aH.A11 qs phi x z hxz b', hx, hz]
    congr 2
    simp only [usingPhase, Option.all_none, ite_true, hu, Angle.toReal]
    push_cast
    ring
  | some c =>
    have hcb : RegEncoding.bit c b' = RegEncoding.bit c b := hb' c (hap c (Or.inr (Or.inr rfl)))
    have e1 : qs.eval (AF.opsGate (stripOps 1 (some c) phi x z false false)) (qs.ket b') =
        qs.eval (Gate.CPhaseProdUsingAF c phi x z) (qs.ket b') :=
      AF7aH.A12_cusing qs 1 le_rfl c phi x z hxz (hc c rfl).1 (hc c rfl).2 (qs.ket b')
    rw [e1, AF7aH.A11c qs c phi x z hxz (hc c rfl).1 (hc c rfl).2 b', hcb, hx, hz]
    cases hb : RegEncoding.bit c b
    · simp [usingPhase, hb, Angle.toReal]
    · simp only [usingPhase, Option.all_some, hb, ite_true, hu, Angle.toReal]
      congr 2
      push_cast
      ring

theorem sf_N10_site_errorTq (hSiteD : SiteDiagStmt qs) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (t : ShorLoweringTree) (k : KRun) (hmode : k.mode = .gadget) (htF : k.lay.tFresh = false) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hfit : LayoutFits f k.p k.lay) (hw : B2uWidthsOK f x.width z.width)
    (tc : ℕ) (htc : tc = if ctrl.isSome then k.lay.t else k.lay.tIdle)
    (hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (S : Set ℕ) (hS : tc ∈ S ∧ ∀ q ∈ k.lay.car.qubits, q ∈ S)
    (ψ : qs.State) (hψ : sf_CatSpan qs f k.p k.lay S ψ) :
    ‖LowerGateClass.evalL (qs := qs) (siteS P t (ofTreeShaved P t) k 1 s ctrl phi x z) ψ -
        LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false)) ψ‖ ≤
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) * ‖ψ‖ := by
  have hsite : siteS P t (ofTreeShaved P t) k 1 s ctrl phi x z =
      opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    have hreal : k.real f = f.realisation k.p k.lay := by
      cases f <;> simp [KRun.real, Form.realisation, hmode]
    subst htc
    unfold siteS
    rw [hf]
    simp [siteK, KRun.tWindow, htF, hreal]
  rw [hsite]
  have hO := AF15.sf_ofReg_owned
  let ι := {b : qs.Basis // (∀ q ∈ S, RegEncoding.bit q b = false) ∧ ∀ q ∈ k.lay.cat.qubits, RegEncoding.bit q b = false}
  let e : ι → qs.State := fun i => catState qs f k.p k.lay i.1
  have he : Orthonormal ℂ e := by
    have := sf_N5_catState_orthonormal (qs := qs) f k.p k.lay hfit
    exact this.comp (fun i : ι => (⟨i.1, i.2.2⟩ : {b : qs.Basis // ∀ q ∈ k.lay.cat.qubits, RegEncoding.bit q b = false}))
      (fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hdiag : ∀ i : ι, ∃ zc wc : ℂ,
      LowerGateClass.evalL (qs := qs) (opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z))
        (e i) = zc • e i ∧
      LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false)) (e i) =
        wc • e i ∧
      ‖zc - wc‖ ≤ Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) := by
    intro i
    obtain ⟨hiS, hic⟩ := i.2
    have htcb : RegEncoding.bit tc i.1 = false := hiS tc hS.1
    have hcar : ∀ q ∈ k.lay.car.qubits, RegEncoding.bit q i.1 = false := fun q hq => hiS q (hS.2 q hq)
    obtain ⟨hK, -⟩ := hSiteD P t f k.p k.lay tc 1 ctrl phi x z i.1 hP le_rfl hfit hw hph hap htcb hcar
    obtain ⟨α, hα, hcd⟩ := hK
    obtain ⟨hod, hcc, -, -⟩ := hph
    refine ⟨_, Complex.exp (((Angle.toReal (usingPhase ctrl phi x z i.1) : ℝ) : ℂ) * Complex.I), hα, ?_, ?_⟩
    · refine sf_N10_printed_diagTq t P hP f k.p k.lay ctrl phi x z i.1 ?_ ?_ ?_
      · unfold ExtReg.OwnedDisjoint at hod
        rw [hO, hO] at hod
        exact hod
      · intro c hc'
        have := hcc c hc'
        rw [hO, hO] at this
        exact ⟨this.1, this.2.1⟩
      · intro q hq
        refine (hap q ?_).1
        rcases hq with hq | hq | hq
        · exact Or.inl (by rw [hO]; exact hq)
        · exact Or.inr (Or.inl (by rw [hO]; exact hq))
        · exact Or.inr (Or.inr (Or.inl hq))
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd
  choose zc wc hK hPr hδ using hdiag
  have := sf_N5_diag e he (sf_evalLin (qs := qs) (opsLow (f.realisation k.p k.lay)
      (siteOps P t (f.config k.p tc) 1 ctrl phi x z)))
    (sf_evalLin (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false))) zc wc hK hPr _ hδ ψ
    (by
      refine Submodule.span_mono ?_ hψ
      rintro φ ⟨b, hbS, hbc, rfl⟩
      exact ⟨⟨b, hbS, hbc⟩, rfl⟩)
  exact this

end N10

/-! ## N11 QFT. Kicked QFT-plan hybrid. [GUESS in the side conditions] -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N11

/-! ## N12 KTR. The generic hybrid, by induction on the gate. -/

section N12

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)

end N12

/-! ## N13 J5. The J5-specific invariants. [GUESS in exact form: the steps of the layout gate are quoted with the
binders of `ScratchHostStmt` / `sf_Tr_step*`] -/

section N13

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N13

/-! ## N14 MEAS. Measured version of N12. [GUESS in the hypotheses; firm in the conclusion] -/

section N14

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N14

/-! ## N15 LEDGER. The ledger identity. -/

/-- N15b: the ledger of one kicked site is `π · allowance` (AF-B3: `silent`, allowance `0`). [firm statement] -/
theorem sf_N15_ledger_siteTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (tc : ℕ)
    (htc : tc = if ctrl.isSome then k.lay.t else k.lay.tIdle) :
    epsOf k.p (ledgerUnits (siteS P t (ofTreeShaved P t) (k.withMode .ledger) rho s ctrl phi x z)) =
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) rho ctrl phi x z) : ℚ) : ℝ) := by
  have hw : ∀ g : LowGate, (k.withMode .ledger).tWindow g = g := by
    intro g; simp [KRun.tWindow, KRun.withMode]
    intro _ h; exact absurd h (by decide)
  subst htc
  simp only [siteS, KRun.withMode, hf] at *
  simp only [hw, ite_self]
  unfold siteK
  cases f <;> simp [KRun.real, allowance, sf_ledger_opsLow_silent, epsOf] <;>
    exact sf_N15_ledger_ops _ _

/-! ## N16 FINAL. Assembly pieces (the catalyst invariance of success; the claims themselves are above). -/

section N16

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N16

end SF16
end AF
end Shor



-- ===== KickJ5Hand.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-- N9d. -/
theorem sf_N9_printed_siteTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (G : Gate) (hG : macroArgs? G = some (ctrl, phi, x, z))
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) :
    sf_printedTq t P G hws = lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false) := by
  cases G with
  | seq U V =>
    have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V) =
        some (sf_stripSite ctrl phi x z) := by
      have := sf_macroSite_eq (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V)
      rw [hG] at this
      simpa [sf_stripSite] using this
    have e : AF.fullBoardAF 1 (Gate.seq U V) = sf_stripSite ctrl phi x z := by
      simp [AF.fullBoardAF, AF.unextendBy, hn]
    have h' := AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws
    unfold sf_printedTq
    rw [PhaseProductLowerer.lowerGate_congr _ e h' (by rw [← e]; exact h')]
    cases ctrl with
    | none => exact sf_lowerGate_opsGate _ _ _
    | some c => exact sf_lowerGate_opsGate _ _ _
  | _ => simp [macroArgs?] at hG

end SF16
end AF
end Shor


-- ===== KickJ5Skel.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Definitions -/

section Defs

/-- **KTrA** (bare-state hybrid error, N7): for every bare `w` that is `T ∪ cat`-clean with clean lowering
workspace, the kicked and the printed circuit, run on the catalyst-attached state `Att w`, differ by at
most `b * ‖w‖`. -/
noncomputable def sf16r2_KTrATq (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) (T : Set ℕ)
    (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) (b : ℝ) : Prop :=
  ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
    (ofTreeShaved P t).GateWorkspaceCleanState qs G hws w →
      ‖LowerGateClass.evalL (qs := qs) (lowerGateK P t (ofTreeShaved P t) k rho cls G hws)
            (sf16r2_AttK qs k w) -
          LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) (sf16r2_AttK qs k w)‖ ≤ b * ‖w‖

/-- **SiteFacts**: the static side conditions of `sf_N10_site_errorTq` at every J5 site of classifier scope with
control `ctrl` and operands `x`, `z`, for a run `k` and an invariant set `T` (N12). -/
def sf16r2_SiteFactsTq (RL : Reference.ReferenceShorLayout) (k : KRun) (T : Set ℕ) (ctrl : Option ℕ) (x z : Reg) :
    Prop :=
  ∀ (s : KScope) (f : Form), (j5Classifier RL).site ctrl x z = some s → k.σ s = some f →
    LayoutFits (sf_relabel k.σ f) k.p k.lay ∧ B2uWidthsOK f x.width z.width ∧
    ProdHyps (f.config k.p (sf16r2_tc k ctrl)) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    ApartT k.lay (sf16r2_tc k ctrl) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    sf16r2_tc k ctrl ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tFresh = false

end Defs

section Nodes

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-! ## N1-N4: the catalyst layer -/

/-! ## N5: leaf site error, all forms (mixed runs and AF-B3 included) -/

/-! ## N6, N11, N12: static facts -/

section
open _root_.Shor.Reference

/-- **N11b.** Both layouts of a run lie strictly below the sentinel `2^62`, for every admissible `P` under
`KickSizeOK` (`ofPolicyShaved` reserves nothing: its need is `zeroNeed`). Every unkicked piece then has ledger `0`. -/
theorem sf16r2_layoutTop_lt_sentinelTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (m : ℕ) (hK : KickSizeOK inst m) :
    layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) < sentinel ∧
      layoutTop (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m) < sentinel := by
  obtain ⟨hN, hm⟩ := hK
  obtain ⟨wx, wd, ww, ws⟩ := sf16r2_widths_gen inst m (2 ^ 20) hN hm (by norm_num)
  have e : (2:ℕ) ^ 20 = 1048576 := by norm_num
  rw [e] at wx wd ww ws
  have e25 : (2:ℕ) ^ 25 = 33554432 := by norm_num
  have hres1 : ∀ a b, a ≤ 2 ^ 25 → b ≤ 2 ^ 25 →
      (PhaseProductLowerer.Reference.referenceSiteReserve (ofTreeShaved P t) a b).1 ≤ 2 ^ 25 ∧
      (PhaseProductLowerer.Reference.referenceSiteReserve (ofTreeShaved P t) a b).2 ≤ 2 ^ 25 := by
    intro a b ha hb
    have := sf16r2_siteNeed_le a b
    show max (AF.zeroNeed a b).1
        (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule a b).1 ≤ 2 ^ 25 ∧
      max (AF.zeroNeed a b).2
        (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule a b).2 ≤ 2 ^ 25
    simp only [AF.zeroNeed]
    constructor <;> omega
  have hres2 : ∀ a b, a ≤ 2 ^ 25 → b ≤ 2 ^ 25 →
      (ReferenceAF.afSiteReserve a b).1 ≤ 2 ^ 25 ∧ (ReferenceAF.afSiteReserve a b).2 ≤ 2 ^ 25 := by
    intro a b _ _
    simp [ReferenceAF.afSiteReserve]
  have key1 := sf16r2_shorNeed_le _ (2 ^ 25) (referenceXWidth inst) (referenceDataWidth inst)
    (referenceWorkWidth inst m) (referenceScratchWidth inst m) hres1 (by omega) (by omega) (by omega)
    (by omega)
  have key2 := sf16r2_shorNeed_le _ (2 ^ 25) (referenceXWidth inst) (referenceDataWidth inst)
    (referenceWorkWidth inst m) (referenceScratchWidth inst m) hres2 (by omega) (by omega) (by omega)
    (by omega)
  have a1 : PhaseProductLowerer.Reference.referenceXReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    key1.1
  have a2 : PhaseProductLowerer.Reference.referenceDataReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.1
  have a3 : PhaseProductLowerer.Reference.referenceWorkReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.2.1
  have a4 : PhaseProductLowerer.Reference.referenceScratchReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.2.2
  have b1 : ReferenceAF.xReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 := key2.1
  have b2 : ReferenceAF.dataReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.1
  have b3 : ReferenceAF.workReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.2.1
  have b4 : ReferenceAF.scratchReserveSize (ofTreeShaved P t) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.2.2
  constructor
  · have h := sf16r2_top_of_shape (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)
      (referenceXWidth inst) (PhaseProductLowerer.Reference.referenceXReserveSize (ofTreeShaved P t) inst m)
      (referenceDataWidth inst) (PhaseProductLowerer.Reference.referenceDataReserveSize (ofTreeShaved P t) inst m)
      (referenceWorkWidth inst m) (PhaseProductLowerer.Reference.referenceWorkReserveSize (ofTreeShaved P t) inst m)
      (referenceScratchWidth inst m) (PhaseProductLowerer.Reference.referenceScratchReserveSize (ofTreeShaved P t) inst m)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    unfold sentinel
    omega
  · have h := sf16r2_top_of_shape (ReferenceAF.allocateLayout (ofTreeShaved P t) inst m)
      (referenceXWidth inst) (ReferenceAF.xReserveSize (ofTreeShaved P t) inst m)
      (referenceDataWidth inst) (ReferenceAF.dataReserveSize (ofTreeShaved P t) inst m)
      (referenceWorkWidth inst m) (ReferenceAF.workReserveSize (ofTreeShaved P t) inst m)
      (referenceScratchWidth inst m) (ReferenceAF.scratchReserveSize (ofTreeShaved P t) inst m)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    unfold sentinel
    omega

end

theorem sf16r2_lowerM_supportTq (P : ShorLoweringPolicy) (g : MGate)
    (h : MWorkspaceOK (ofTreeShaved P t) g) :
    ∀ q ∈ ((ofTreeShaved P t).lowerM g h).lowSupport, q ∈ g.qubitSupport := by
  induction g with
  | unitary G =>
    intro q hq
    simp only [PhaseProductLowerer.lowerM, MLowGate.lowSupport] at hq
    exact sf_lowerGate_foot _ (ofTreeShavedFacts P t).footprint G h hq
  | seq a b iha ihb =>
    intro q hq
    simp only [PhaseProductLowerer.lowerM, MLowGate.lowSupport, Finset.mem_union] at hq
    simp only [MGate.qubitSupport, Set.mem_union]
    rcases hq with hq | hq
    · exact Or.inl (iha h.1 q hq)
    · exact Or.inr (ihb h.2 q hq)
  | measureReset q' =>
    intro q hq
    simpa [PhaseProductLowerer.lowerM, MLowGate.lowSupport, MGate.qubitSupport] using hq
  | ffPhase q' j =>
    intro q hq
    simpa [PhaseProductLowerer.lowerM, MLowGate.lowSupport, MGate.qubitSupport] using hq

/-- **N12c.** Semiclassical support bound (REFUTE 3): the printed measured circuit's low support (control and
flag included) is below `layoutTop`. -/
theorem sf16r2_semiclassical_supportTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ (ReferenceAF.j5TreeSemiclassical P t inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
  intro q hq
  have h1 : q ∈ (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)).qubitSupport :=
    sf16r2_lowerM_supportTq t P _
      (ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
        (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _)) q hq
  have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
  have h3 : q ∈ semiclassicalQubits
      (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).flag :=
    Readout.orderFindingSemiclassical_support inst.a inst.N _
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) h2
  refine sf_layoutTop_gt _ q ?_
  rcases h3 with h | h | h | h | h
  · left
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m
    subst h
    exact List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self ..)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## N7: hybrid combinators on bare states -/

/-- Zero-error leaf: kicked circuit equals the printed one. -/
theorem sf16r2_KTrA_of_eqTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (T : Set ℕ) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G)
    (h : lowerGateK P t (ofTreeShaved P t) k rho cls G hws = sf_printedTq t P G hws) :
    sf16r2_KTrATq qs P t k rho cls T G hws 0 := by
  intro w _ _
  rw [h, sub_self, norm_zero, zero_mul]

/-- Weakening: larger `T`, larger budget (budget nonnegative scaling). -/
theorem sf16r2_KTrA_monoTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (T T' : Set ℕ) (hT : T ⊆ T') (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) (b b' : ℝ)
    (hb : b ≤ b') (h : sf16r2_KTrATq qs P t k rho cls T G hws b) : sf16r2_KTrATq qs P t k rho cls T' G hws b' := by
  intro w hw hW
  have hw' : AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w :=
    AFP12.sf_cl_mono (fun b hb q hq => hb q (by
      rcases hq with hq | hq
      · exact Or.inl (hT hq)
      · exact Or.inr hq)) hw
  exact (h w hw' hW).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- printed circuit avoids the catalyst -/
theorem sf16r2_printed_footTq (P : ShorLoweringPolicy) (k : KRun) (G : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport) :
    ∀ q ∈ k.lay.cat.qubits, q ∉ (sf_printedTq t P G hws).lowFootprint := by
  intro q hq hq'
  have := sf_N7_printed_footprintTq t P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) (Finset.mem_coe.2 hq')
  exact hfoot q hq (sf16r2_fba_support G this)

theorem sf16r2_printed_commTq (P : ShorLoweringPolicy) (k : KRun) (G : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport)
    (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) (sf16r2_AttK qs k ψ) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) ψ) :=
  sf16r2_Att_comm _ _ _ _ (sf16r2_printed_footTq t P k G hws hfoot) ψ

theorem sf16r2_lowerGateK_seqTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G1 G2 : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) :
    lowerGateK P t (ofTreeShaved P t) k rho cls (G1 ;; G2) hws =
      lowerGateK P t (ofTreeShaved P t) k rho cls G1 hws.1 ;; lowerGateK P t (ofTreeShaved P t) k rho cls G2 hws.2 := by
  simp only [lowerGateK, hmac]

theorem sf16r2_printed_seqTq (P : ShorLoweringPolicy) (G1 G2 : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; G2)) (hmac : macroArgs? (G1 ;; G2) = none) :
    sf_printedTq t P (G1 ;; G2) hws = sf_printedTq t P G1 hws.1 ;; sf_printedTq t P G2 hws.2 := by
  have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq G1 G2) = none := by
    rw [sf_macroSite_eq, hmac]; rfl
  have e : AF.fullBoardAF 1 (Gate.seq G1 G2) = Gate.seq (AF.fullBoardAF 1 G1) (AF.fullBoardAF 1 G2) := by
    simp [AF.fullBoardAF, AF.unextendBy, hn]
  have h' := AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws
  unfold sf_printedTq
  have hh : (ofTreeShaved P t).GateWorkspaceOK (Gate.seq (AF.fullBoardAF 1 G1) (AF.fullBoardAF 1 G2)) := by
    rw [← e]; exact h'
  rw [PhaseProductLowerer.lowerGate_congr _ e h' hh]
  rfl

/-- Binary seq, per-side invariants `T1` (at `w`) and `T2` (at the printed image of `w`). -/
theorem sf16r2_KTrA_seqTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (G1 G2 : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) (b1 b2 : ℝ)
    (h1 : sf16r2_KTrATq qs P t k rho cls T1 G1 hws.1 b1) (h2 : sf16r2_KTrATq qs P t k rho cls T2 G2 hws.2 b2)
    (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G1.qubitSupport)
    (hT2 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; G2) hws w →
        AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G2 hws.2
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w)) :
    sf16r2_KTrATq qs P t k rho cls T1 (G1 ;; G2) hws (b1 + b2) := by
  intro w hCl hW
  obtain ⟨hCl2, hW2⟩ := hT2 w hCl hW
  have hW1 := hW.1
  rw [sf16r2_lowerGateK_seqTq P t k rho cls G1 G2 hws hmac, sf16r2_printed_seqTq t P G1 G2 hws hmac]
  simp only [LowerGateClass.evalL_seq]
  refine (sf_hybrid_seq (sf_evalLin (qs := qs) (lowerGateK P t (ofTreeShaved P t) k rho cls G2 hws.2))
    (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G2 hws.2)) (sf_N1_norm _)
    (LowerGateClass.evalL (qs := qs) (lowerGateK P t (ofTreeShaved P t) k rho cls G1 hws.1))
    (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1)) (sf16r2_AttK qs k w)).trans ?_
  have a1 := h1 w hCl hW1
  have a2 := h2 _ hCl2 hW2
  rw [sf_N1_norm] at a2
  rw [← sf16r2_printed_commTq t P k G1 hws.1 hfoot w] at a2
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

/-- Ternary seq `G1 ;; (G2 ;; G3)` with three invariant sets (REFUTE 1: `core` = `U3 ;; (U4 ;; U5)` has the
host dirty at the middle state). -/
theorem sf16r2_KTrA_seq3Tq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 T3 : Set ℕ) (G1 G2 G3 : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; (G2 ;; G3)))
    (hmac1 : macroArgs? (G1 ;; (G2 ;; G3)) = none) (hmac2 : macroArgs? (G2 ;; G3) = none) (b1 b2 b3 : ℝ)
    (h1 : sf16r2_KTrATq qs P t k rho cls T1 G1 hws.1 b1) (h2 : sf16r2_KTrATq qs P t k rho cls T2 G2 hws.2.1 b2)
    (h3 : sf16r2_KTrATq qs P t k rho cls T3 G3 hws.2.2 b3)
    (hfoot1 : ∀ q ∈ k.lay.cat.qubits, q ∉ G1.qubitSupport) (hfoot2 : ∀ q ∈ k.lay.cat.qubits, q ∉ G2.qubitSupport)
    (hT2 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G2 hws.2.1
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w))
    (hT3 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs (T3 ∪ sf16r2_catSet k.lay)
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w)) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G3 hws.2.2
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w))) :
    sf16r2_KTrATq qs P t k rho cls T1 (G1 ;; (G2 ;; G3)) hws (b1 + b2 + b3) := by
  intro w hCl hW
  obtain ⟨hCl2, hW2⟩ := hT2 w hCl hW
  obtain ⟨hCl3, hW3⟩ := hT3 w hCl hW
  have hW1 := hW.1
  rw [sf16r2_lowerGateK_seqTq P t k rho cls G1 (G2 ;; G3) hws hmac1,
    sf16r2_printed_seqTq t P G1 (G2 ;; G3) hws hmac1,
    sf16r2_lowerGateK_seqTq P t k rho cls G2 G3 hws.2 hmac2, sf16r2_printed_seqTq t P G2 G3 hws.2 hmac2]
  simp only [LowerGateClass.evalL_seq]
  set K1 := lowerGateK P t (ofTreeShaved P t) k rho cls G1 hws.1
  set K2 := lowerGateK P t (ofTreeShaved P t) k rho cls G2 hws.2.1
  set K3 := lowerGateK P t (ofTreeShaved P t) k rho cls G3 hws.2.2
  set P1 := sf_printedTq t P G1 hws.1
  set P2 := sf_printedTq t P G2 hws.2.1
  set P3 := sf_printedTq t P G3 hws.2.2
  have s1 := sf_hybrid_seq (sf_evalLin (qs := qs) K3) (LowerGateClass.evalL (qs := qs) P3) (sf_N1_norm _)
    (fun x => LowerGateClass.evalL (qs := qs) K2 (LowerGateClass.evalL (qs := qs) K1 x))
    (fun x => LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 x)) (sf16r2_AttK qs k w)
  have s2 := sf_hybrid_seq (sf_evalLin (qs := qs) K2) (LowerGateClass.evalL (qs := qs) P2) (sf_N1_norm _)
    (LowerGateClass.evalL (qs := qs) K1) (LowerGateClass.evalL (qs := qs) P1) (sf16r2_AttK qs k w)
  have a1 := h1 w hCl hW1
  have a2 := h2 _ hCl2 hW2
  have a3 := h3 _ hCl3 hW3
  rw [sf_N1_norm] at a2
  rw [sf_N1_norm, sf_N1_norm] at a3
  have c1 := sf16r2_printed_commTq t P k G1 hws.1 hfoot1 w
  have c2 := sf16r2_printed_commTq t P k G2 hws.2.1 hfoot2 (LowerGateClass.evalL (qs := qs) P1 w)
  have e2 : LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 (sf16r2_AttK qs k w)) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 w)) := by
    rw [c1, c2]
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk] at s1 s2
  rw [← c1] at a2
  rw [← e2] at a3
  linarith

/-- Adjoint (via `sf_hybrid_adj`): invariants on the FORWARD image `printed (adj G) w`. -/
theorem sf16r2_KTrA_adjTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T T' : Set ℕ) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) (b : ℝ)
    (h : sf16r2_KTrATq qs P t k rho cls T' G hws b) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport)
    (hI : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (Gate.adj G) hws w →
        AFP12.sf_Cl qs (T' ∪ sf16r2_catSet k.lay)
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj G) hws) w) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G hws
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj G) hws) w)) :
    sf16r2_KTrATq qs P t k rho cls T (Gate.adj G) hws b := by
  intro w hCl hW
  obtain ⟨hCl', hW'⟩ := hI w hCl hW
  have e : sf_printedTq t P (Gate.adj G) hws = LowGate.adj (sf_printedTq t P G hws) := rfl
  have eK : lowerGateK P t (ofTreeShaved P t) k rho cls (Gate.adj G) hws =
      LowGate.adj (lowerGateK P t (ofTreeShaved P t) k rho cls G hws) := rfl
  have hfp : ∀ q ∈ k.lay.cat.qubits, q ∉ (LowGate.adj (sf_printedTq t P G hws)).lowFootprint := by
    intro q hq
    simpa [LowGate.lowFootprint] using sf16r2_printed_footTq t P k G hws hfoot q hq
  rw [eK, e]
  rw [e] at hCl' hW'
  set K := lowerGateK P t (ofTreeShaved P t) k rho cls G hws
  set Pr := sf_printedTq t P G hws
  have hc : LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) (sf16r2_AttK qs k w) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w) :=
    sf16r2_Att_comm _ _ _ _ hfp w
  have key := sf_hybrid_adj (sf_evalLin (qs := qs) K) (sf_evalLin (qs := qs) Pr)
    (sf_evalLin (qs := qs) (LowGate.adj K)) (sf_evalLin (qs := qs) (LowGate.adj Pr))
    (fun φ => LowerGateClass.evalL_adj_apply K φ) (fun φ => LowerGateClass.evalL_adj_apply Pr φ)
    (fun a => sf_N1_norm _ a) (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) (sf16r2_AttK qs k w))
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk, Readout.evalL_apply_adj] at key
  have hPr : LowerGateClass.evalL (qs := qs) Pr (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w))
      = sf16r2_AttK qs k w := by
    rw [← hc]; exact Readout.evalL_apply_adj Pr _
  rw [key, norm_sub_rev, hc]
  have a : ‖LowerGateClass.evalL (qs := qs) K (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w)) -
      LowerGateClass.evalL (qs := qs) Pr (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w))‖
      ≤ b * ‖LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w‖ := h _ hCl' hW'
  rw [sf_N1_norm, hPr] at a
  exact a

/-- Budget additivity on seq and adj (`ledgerUnits` additive; `epsOf` linear). -/
theorem sf16r2_budget_seq_adjTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G1 G2 : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) :
    sf_budgetTq P t k rho cls (G1 ;; G2) hws = sf_budgetTq P t k rho cls G1 hws.1 + sf_budgetTq P t k rho cls G2 hws.2 ∧
    ∀ (G : Gate) (hw : (ofTreeShaved P t).GateWorkspaceOK G),
      sf_budgetTq P t k rho cls (Gate.adj G) hw = sf_budgetTq P t k rho cls G hw := by
  refine ⟨?_, fun G hw => rfl⟩
  unfold sf_budgetTq
  rw [sf16r2_lowerGateK_seqTq P t (k.withMode .ledger) rho cls G1 G2 hws hmac]
  simp only [ledgerUnits]
  unfold epsOf
  push_cast
  ring

/-! ## N8: macro leaf and unkicked atoms -/

/-! ## N9, N10: QFT twiddle leaf and kicked QFT -/

/-! ## N14: host restoration through step 3 ;; step 4 (on printed states) -/

/-- **N14.** From a `sf_S ∪ scratch ∪ E`-clean bare state with clean workspace, the printed `step3` then the
printed `step4` restore the scratch (`AF.scratch_host` part 2 lifted by `sf_cl_map`). -/
theorem sf16r2_host_restoreTq (P : ShorLoweringPolicy) (hP : P.Admissible) (c N ctrl : ℕ)
    (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hl : ModMulCoreLayout data work flag ctrl)
    (hc : ctrl ∉ scratch.ownedQubits) (E : Set ℕ)
    (hE : ∀ q ∈ E, q ∉ (step3 N (data.grow 1) scratch flag).sf_writeSupport ∧
      q ∉ (step4 N (data.grow 1) work scratch flag hs4).sf_writeSupport)
    (hws3 : (ofTreeShaved P t).GateWorkspaceOK (step3 N (data.grow 1) scratch flag))
    (hws4 : (ofTreeShaved P t).GateWorkspaceOK (step4 N (data.grow 1) work scratch flag hs4))
    (w : qs.State) (hw0 : AFP12.sf_Cl qs (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E) w)
    (hwc3 : (ofTreeShaved P t).GateWorkspaceCleanState qs (step3 N (data.grow 1) scratch flag) hws3 w)
    (hwc4 : (ofTreeShaved P t).GateWorkspaceCleanState qs (step4 N (data.grow 1) work scratch flag hs4) hws4
      (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step3 N (data.grow 1) scratch flag) hws3) w)) :
    AFP12.sf_Cl qs (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E)
      (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step4 N (data.grow 1) work scratch flag hs4) hws4)
        (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step3 N (data.grow 1) scratch flag) hws3) w)) := by
  -- write-support disjointness
  have hd := AFP12.sf_disjoint_core (c := c) (N := N) (ctrl := ctrl) (flag := flag) hw hs4
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨_, _, d3, d4, _⟩ := hd
  obtain ⟨_, _, n3, n4, _⟩ := hn
  have P3S : AFP12.sf_Pres qs (AFP12.sf_S data work scratch) (step3 N (data.grow 1) scratch flag) :=
    AFP12.sf_pres_of_write n3 d3
  have hd3 : _root_.Disjoint (AFP12.sf_S data work scratch ∪ E) (step3 N (data.grow 1) scratch flag).sf_writeSupport := by
    rw [Set.disjoint_left]
    rintro q (h | h) hq
    · exact Set.disjoint_left.mp d3 h hq
    · exact (hE q h).1 hq
  have hd4 : _root_.Disjoint (AFP12.sf_S data work scratch ∪ E)
      (step4 N (data.grow 1) work scratch flag hs4).sf_writeSupport := by
    rw [Set.disjoint_left]
    rintro q (h | h) hq
    · exact Set.disjoint_left.mp d4 h hq
    · exact (hE q h).2 hq
  have hpres : AFP12.sf_Pres qs (AFP12.sf_S data work scratch ∪ E)
      (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4) :=
    AFP12.sf_pres_seq (AFP12.sf_pres_of_write n3 hd3) (AFP12.sf_pres_of_write n4 hd4)
  -- printed = eval
  have hClS : AFP12.sf_Cl qs (AFP12.sf_S data work scratch) w :=
    AFP12.sf_cl_mono (fun b hb q hq => hb q (Or.inl (Or.inl hq))) hw0
  have h3 := AFP12T.sf_Tr_step3 (qs := qs) (y := data) (work := work) (scratch := scratch) (flag := flag) P t hws3 w hClS hwc3
  have e3 : LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step3 N (data.grow 1) scratch flag) hws3) w =
      qs.eval (step3 N (data.grow 1) scratch flag) w :=
    (lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w h3.1).trans h3.2
  rw [e3] at hwc4 ⊢
  have hClS1 : AFP12.sf_Cl qs (AFP12.sf_S data work scratch) (qs.eval (step3 N (data.grow 1) scratch flag) w) :=
    AFP12.sf_pres_cl P3S hClS
  have h4 := AFP12T.sf_Tr_step4 (qs := qs) P t hP hs4 hws4 _ hClS1 hwc4
  have e4 : LowerGateClass.evalL (qs := qs)
      (sf_printedTq t P (step4 N (data.grow 1) work scratch flag hs4) hws4)
      (qs.eval (step3 N (data.grow 1) scratch flag) w) =
      qs.eval (step4 N (data.grow 1) work scratch flag hs4) (qs.eval (step3 N (data.grow 1) scratch flag) w) :=
    (lowerGate_correctness qs (ofTreeShaved P t) hP _ _ _ h4.1).trans h4.2
  rw [e4, ← QSemantics.eval_seq]
  -- the lift
  refine AFP12.sf_cl_map (P := AFP12.sf_P0 qs _) (Q := AFP12.sf_P0 qs _)
    (qs.eval (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4))
    (fun a b => GateSemanticsCore.eval_add (qs := qs) _ a b)
    (fun a v => GateSemanticsCore.eval_smul (qs := qs) _ a v) ?_ hw0
  intro b hb
  have hz : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E)) →
      FreshZero r b :=
    fun r hr => AFP12.sf_freshZero_of_bits r b (fun q hq => hb q (hr q hq))
  obtain ⟨b', hev, hsc, -, -, -⟩ := (scratch_host c N ctrl data work scratch flag hw hs4 hl hc).2 qs b
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inl (List.mem_of_mem_take hq)))))
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inr (Or.inl (List.mem_of_mem_take hq))))))
    (hz _ (fun q hq => Or.inl (Or.inr hq)))
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inr (Or.inr (List.mem_of_mem_take hq))))))
  rw [hev]
  refine CleanClosure.ket b' (fun q hq => ?_)
  rcases hq with (h | h) | h
  · have hag := sf16r2_ket_cl_inv (hev ▸ hpres b)
    exact (hag q (Or.inl h)).trans (hb q (Or.inl (Or.inl h)))
  · exact bit_of_toNat_zero_of_mem _ b' hsc h
  · have hag := sf16r2_ket_cl_inv (hev ▸ hpres b)
    exact (hag q (Or.inr h)).trans (hb q (Or.inr h))

/-! ## N13: the J5 structure with invariants (`rho = 1`, `t = t`, `cls = j5Classifier RL`) -/

/-! ## N15: coherent start, catalyst invariance, printed success -/

end Nodes

section NodesM

/-! ## N15c, N16, N17: the printed success bound and the measured side (`QSemantics.{0}`) -/

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end NodesM

end SF16


end AF
end Shor


-- ===== KickJ5Nodes.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- **N5.** A kicked macro site on `Att w` is within `pi * allowance * ‖w‖` of the printed site (any form `f`
of the site; for a b3 site in a b2r run the diagonal argument is on every ket). -/
abbrev sf16r2_leaf_site_error_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (_hmode : k.mode = .gadget) (_htF : k.lay.tFresh = false) (s : KScope) (f : Form) (_hf : k.σ s = some f)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (_hw : B2uWidthsOK f x.width z.width) (tc : ℕ) (_htc : tc = sf16r2_tc k ctrl)
    (_hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (S : Set ℕ)
    (_hS : tc ∈ S ∧ ∀ q ∈ k.lay.car.qubits, q ∈ S) (w : qs.State)
    (_hw' : AFP12.sf_Cl qs (S ∪ sf16r2_catSet k.lay) w),
    ‖LowerGateClass.evalL (qs := qs) (siteS P t (ofTreeShaved P t) k 1 s ctrl phi x z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false))
          (sf16r2_AttK qs k w)‖ ≤
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) * ‖w‖

/-- **N8a.** A macro site (kicked scope, any form): error `<= budget`, from N5 and `sf_N15_ledger_siteTq`. -/
abbrev sf16r2_KTrA_macro_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (_hmode : k.mode = .gadget) (T : Set ℕ) (G : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (_hG : macroArgs? G = some (ctrl, phi, x, z)) (s : KScope) (_hs : cls.site ctrl x z = some s) (f : Form)
    (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hw : B2uWidthsOK f x.width z.width)
    (_hph : ProdHyps (f.config k.p (sf16r2_tc k ctrl)) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hap : ApartT k.lay (sf16r2_tc k ctrl) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (_hS : sf16r2_tc k ctrl ∈ T ∧ ∀ q ∈ k.lay.car.qubits, q ∈ T) (_htF : k.lay.tFresh = false),
    sf16r2_KTrATq qs P t k 1 cls T G hws (sf_budgetTq P t k 1 cls G hws)

/-- **N8b.** A macro site whose scope is not kicked (`cls.site = none` or `σ s = none`): error `0`, budget `0`
given that the printed site has no sentinel qubit. -/
abbrev sf16r2_KTrA_macro_unkicked_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (cls : Classifier) (T : Set ℕ) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (_hG : macroArgs? G = some (ctrl, phi, x, z))
    (_hs : ∀ s, cls.site ctrl x z = some s → k.σ s = none)
    (_hsent : sentinel ∉ (sf_printedTq t P G hws).lowFootprint),
    sf16r2_KTrATq qs P t k 1 cls T G hws 0 ∧ sf_budgetTq P t k 1 cls G hws = 0

/-- **N8c.** An atom (not seq, adj, QFT; no product scope): `lowerGateK = lowerGate`, `fullBoardAF 1 G = G`,
error and budget `0`. -/
abbrev sf16r2_KTrA_atom_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G)
    (_hseq : ∀ U V, G ≠ Gate.seq U V) (_hadj : ∀ U, G ≠ Gate.adj U) (_hqft : ∀ r, G ≠ Gate.QFT r)
    (_hprod : ∀ ctrl x z, cls.prod ctrl x z = none) (_hsent : sentinel ∉ (sf_printedTq t P G hws).lowFootprint),
    sf16r2_KTrATq qs P t k 1 cls T G hws 0 ∧ sf_budgetTq P t k 1 cls G hws = 0

/-- **N10a.** Kicked QFT (plan induction `split = R ;; Ph ;; L ;; RadixReverse` with three hybrid steps and
leaves N9): error `<= budget`. -/
abbrev sf16r2_KTrA_qft_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (_hmode : k.mode = .gadget) (T : Set ℕ) (r : ExtReg)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r)) (s : KScope) (_hs : cls.qft r = some s) (f : Form)
    (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hSize : regSize r.active < bigMstar)
    (_hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (_hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (_hr : ∀ q ∈ r.active.qubits, q ∉ T),
    sf16r2_KTrATq qs P t k 1 cls T (Gate.QFT r) hws (sf_budgetTq P t k 1 cls (Gate.QFT r) hws)

/-- **N10b.** Unkicked QFT scope (`cls.qft r` is `none` or its scope has no form): error and budget `0`. -/
abbrev sf16r2_KTrA_qft_unkicked_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier)
    (T : Set ℕ) (r : ExtReg) (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r))
    (_hs : ∀ s, cls.qft r = some s → k.σ s = none)
    (_hsent : sentinel ∉ (sf_printedTq t P (Gate.QFT r) hws).lowFootprint),
    sf16r2_KTrATq qs P t k 1 cls T (Gate.QFT r) hws 0 ∧ sf_budgetTq P t k 1 cls (Gate.QFT r) hws = 0

include t in
/-- **N17b.** The printed measured circuit from the catalyst start meets the reference bound (branchwise `Att`
and `recordProb`, `sf_semiclassical_transport`, `referenceSemiclassical_raw_success`, clamp). -/
abbrev sf16r2_semi_printed_success_StmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (m : ℕ) (T : ℕ → ℕ) (_hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (_hK : KickSizeOK inst m),
    Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
        (ord inst.a inst.N inst.coprime)
        (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
        ((ReferenceAF.j5TreeSemiclassical P t inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))))

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF
end Shor


-- ===== KickJ5NodesHand.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

theorem sf16r2_KTrA_atom_proofTq : sf16r2_KTrA_atom_StmtTq := by
  intro qs _ _ _ P _hP t k cls T G hws hseq hadj hqft hprod hsent
  have e : ∀ k' : KRun, lowerGateK P t (ofTreeShaved P t) k' 1 cls G hws = sf_printedTq t P G hws := by
    intro k'
    unfold sf_printedTq
    cases G with
    | seq U V => exact absurd rfl (hseq U V)
    | adj U => exact absurd rfl (hadj U)
    | QFT r => exact absurd rfl (hqft r)
    | SignedPhaseProd phi x z => simp only [lowerGateK, hprod]; rfl
    | CSignedPhaseProd c phi x z => simp only [lowerGateK, hprod]; rfl
    | _ => rfl
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e k, sub_self, norm_zero, zero_mul]
  · unfold sf_budgetTq
    rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

theorem sf16r2_KTrA_qft_unkicked_proofTq : sf16r2_KTrA_qft_unkicked_StmtTq := by
  intro qs _ _ _ P t k cls T r hws hs hsent
  have e : ∀ md : KMode, lowerGateK P t (ofTreeShaved P t) (k.withMode md) 1 cls (Gate.QFT r) hws =
      sf_printedTq t P (Gate.QFT r) hws := by
    intro md
    unfold sf_printedTq
    simp only [lowerGateK]
    cases hc : cls.qft r with
    | none => rfl
    | some s => simp [lowerQFTK, KRun.withMode, hs s hc]; rfl
  have e0 : lowerGateK P t (ofTreeShaved P t) k 1 cls (Gate.QFT r) hws = sf_printedTq t P (Gate.QFT r) hws := by
    have := e k.mode
    simpa [KRun.withMode] using this
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e0, sub_self, norm_zero, zero_mul]
  · unfold sf_budgetTq
    rw [e .ledger, sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

theorem sf16r2_KTrA_macro_unkicked_proofTq : sf16r2_KTrA_macro_unkicked_StmtTq := by
  intro qs _ _ _ P hP t k cls T G hws ctrl phi x z hG hs hsent
  have e : ∀ md : KMode, lowerGateK P t (ofTreeShaved P t) (k.withMode md) 1 cls G hws = sf_printedTq t P G hws := by
    intro md
    rw [sf_N9_printed_siteTq t P hP ctrl phi x z G hG hws]
    cases G with
    | seq U V =>
      simp only [lowerGateK, hG]
      cases hc : cls.site ctrl x z with
      | none => rfl
      | some s => simp [siteS, KRun.withMode, hs s hc]
    | _ => simp [macroArgs?] at hG
  have e0 : lowerGateK P t (ofTreeShaved P t) k 1 cls G hws = sf_printedTq t P G hws := by
    have := e k.mode
    simpa [KRun.withMode] using this
  refine ⟨fun w _ _ => ?_, ?_⟩
  · rw [e0, sub_self, norm_zero, zero_mul]
  · unfold sf_budgetTq
    rw [e .ledger, sf16r2_ledger_eq_zero _ hsent]
    simp [epsOf]

end SF16
end AF
end Shor


-- ===== KickJ5N1.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section SFHelpers

end SFHelpers

theorem sf_leaf_site_error_proofTq : sf16r2_leaf_site_error_StmtTq := by
  intro qs _ _ _ P hP t k hmode htF s f hf ctrl phi x z hfit hw tc htc hph hap S hS w hw'
  obtain ⟨hr1, hr2, hr3⟩ := sf_N8_relabel_same k.σ k.p k.lay tc f
    (siteOps P t (f.config k.p tc) 1 ctrl phi x z)
  have hsite : siteS P t (ofTreeShaved P t) k 1 s ctrl phi x z =
      opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    have hreal : k.real f = f.realisation k.p k.lay := by
      cases f <;> simp [KRun.real, Form.realisation, hmode]
    subst htc
    unfold siteS
    rw [hf]
    simp [siteK, KRun.tWindow, htF, hreal, sf16r2_tc]
  rw [hsite]
  have hAtt : sf16r2_AttK qs k w = sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w := rfl
  rw [hAtt]
  have hO := AF15.sf_ofReg_owned
  have hxz : Disjoint x z ∧ ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits := by
    obtain ⟨hod, hcc, -, -⟩ := hph
    refine ⟨?_, ?_⟩
    · unfold ExtReg.OwnedDisjoint at hod
      rw [hO, hO] at hod
      exact hod
    · intro c hc'
      have := hcc c hc'
      rw [hO, hO] at this
      exact ⟨this.1, this.2.1⟩
  have hapq : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ k.lay.cat.qubits := by
    intro q hq
    refine (hap q ?_).1
    rcases hq with hq | hq | hq
    · exact Or.inl (by rw [hO]; exact hq)
    · exact Or.inr (Or.inl (by rw [hO]; exact hq))
    · exact Or.inr (Or.inr (Or.inl hq))
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := hfit
    have hSd : ∀ b : qs.Basis, (∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, RegEncoding.bit q b = false) →
        sf_evalLin (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (qs.ket b) =
          sf_evalLin (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false)) (qs.ket b) := by
      intro b hb
      obtain ⟨hK, -⟩ := AF.site_diag qs P t .b3 k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit3
        (fun h => by cases h) hph hap (hb tc (Or.inl rfl)) (fun q hq => hb q (Or.inr hq))
      obtain ⟨α, hα, hcd⟩ := hK
      have hcd0 : circDist α (usingPhase ctrl phi x z b) = 0 :=
        le_antisymm (by simpa [allowance] using hcd) (abs_nonneg _)
      have hpr := sf_N10_printed_diagTq t P hP .b3 k.p k.lay ctrl phi x z b hxz.1 hxz.2 hapq
      have heq := sf_N4_eq_of_circDist_zero _ _ hcd0
      have hα' : LowerGateClass.evalL (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (qs.ket b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • qs.ket b := hα
      have hpr' : LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false))
          (qs.ket b) = Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • qs.ket b := hpr
      show LowerGateClass.evalL (qs := qs) _ _ = LowerGateClass.evalL (qs := qs) _ _
      rw [hα', hpr', heq]
    have hsub : {q | q = tc ∨ q ∈ k.lay.car.qubits} ⊆ S := by
      rintro q (rfl | hq)
      · exact hS.1
      · exact hS.2 q hq
    have hS0 : ∀ q ∈ {q | q = tc ∨ q ∈ k.lay.car.qubits}, q ∉ k.lay.cat.qubits := by
      rintro q (rfl | hq)
      · exact (hap q (Or.inr (Or.inr (Or.inr rfl)))).1
      · intro hc
        exact hfit3.2.1 hc hq
    have hag := sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay _ S hsub hS0 hSd w hw'
    have hag' : LowerGateClass.evalL (qs := qs) (opsLow (Form.b3.realisation k.p k.lay)
            (siteOps P t (Form.b3.config k.p tc) 1 ctrl phi x z)) (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) =
        LowerGateClass.evalL (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false))
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) := hag
    rw [hag', sub_self, norm_zero]
    simp [allowance]
  · have key : (∀ b : qs.Basis, catState qs (sf_catForm k.σ) k.p k.lay b =
        catState qs (sf_relabel k.σ f) k.p k.lay b) ∧ LayoutFits (sf_catForm k.σ) k.p k.lay := by
      rcases sf_form_cases k.σ s f hf hb3 with ⟨hc, m, hm⟩ | ⟨hc, hm⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, (sf_LayoutFits_b2r_irrel _ _ _ _).1 hfit⟩
      · rw [hc]; rw [hm] at hfit ⊢
        exact ⟨fun b => rfl, hfit⟩
    have hph' : ProdHyps ((sf_relabel k.σ f).config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) := by
      rw [hr1]; exact hph
    refine sf_diag_error_Att (sf_catForm k.σ) k.p k.lay key.2
      (sf_evalLin (qs := qs) (opsLow (f.realisation k.p k.lay)
        (siteOps P t (f.config k.p tc) 1 ctrl phi x z)))
      (sf_evalLin (qs := qs) (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl phi x z false false)))
      S (Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ)) ?_ w hw'
    intro b hbS hbc
    obtain ⟨hK, -⟩ := AF.site_diag qs P t (sf_relabel k.σ f) k.p k.lay tc 1 ctrl phi x z b hP le_rfl hfit
      (sf_relabel_widths k.σ f _ _ hw) hph' hap (hbS tc hS.1) (fun q hq => hbS q (hS.2 q hq))
    obtain ⟨α, hα, hcd⟩ := hK
    have hα' : LowerGateClass.evalL (qs := qs) (opsLow (f.realisation k.p k.lay)
        (siteOps P t (f.config k.p tc) 1 ctrl phi x z)) (catState qs (sf_relabel k.σ f) k.p k.lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs (sf_relabel k.σ f) k.p k.lay b := by
      rw [← hr1, ← hr2]; exact hα
    have hcd' : circDist α (usingPhase ctrl phi x z b) ≤
        allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
      rw [← hr3, ← hr1]; exact hcd
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I), Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_⟩
    · show LowerGateClass.evalL (qs := qs) _ _ = _
      rw [key.1 b]; exact hα'
    · show LowerGateClass.evalL (qs := qs) _ _ = _
      rw [key.1 b]
      exact sf_N10_printed_diagTq t P hP _ k.p k.lay ctrl phi x z b hxz.1 hxz.2 hapq
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd'

theorem sf_leaf_site_errorTq : sf16r2_leaf_site_error_StmtTq := sf_leaf_site_error_proofTq

section N6
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_N6_printed_prod_diagTq (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams)
    (lay : KLayout) (phi : Angle) (X Z : ExtReg) (b : qs.Basis)
    (hod : ExtReg.OwnedDisjoint X Z)
    (hap : ∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∉ lay.cat.qubits)
    (hres : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, RegEncoding.bit q b = false) :
    LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z) (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (prodPhase none phi X Z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z)) _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  have hws : (ofTreeShaved P t).WorkspaceOK X Z := by
    refine ⟨hod, ?_, ?_⟩ <;> simp [PhaseProductLowerer.ofTreeShaved_needQ, AF.zeroNeed]
  have hclean : RecursiveWorkspaceCleanState qs X Z (qs.ket b') := by
    refine CleanClosure.ket b' ?_
    have hz : ∀ R : Reg, (∀ q ∈ R.qubits, RegEncoding.bit q b' = false) → FreshZero R b' :=
      fun R h => sf_freshZero_of_bits R h
    have hnot : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, RegEncoding.bit q b' = false := by
      intro q hq
      rw [hb' q (hap q (by
        rcases List.mem_append.mp hq with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr (List.mem_append_right _ h)))]
      exact hres q hq
    refine ⟨hz _ (fun q hq => hnot q ?_), hz _ (fun q hq => hnot q ?_)⟩
    · exact List.mem_append_left _ (List.mem_of_mem_take hq)
    · exact List.mem_append_right _ (List.mem_of_mem_take hq)
  rw [PhaseProductLowerer.lowerSignedPhaseProd_correct qs _ hP phi X Z _ hws hclean,
    PhaseSemantics.eval_SignedPhaseProd_ket]
  have hx : extToInt X b' = extToInt X b :=
    sf_extToInt_congr X (fun q hq => hb' q (hap q (Or.inl (List.mem_append_left _ hq))))
  have hz : extToInt Z b' = extToInt Z b :=
    sf_extToInt_congr Z (fun q hq => hb' q (hap q (Or.inr (List.mem_append_left _ hq))))
  rw [hx, hz]
  congr 2
  simp only [prodPhase, Option.all_none, ite_true, AF.sval_bits_eq_extToInt, Angle.toReal]
  push_cast
  ring

end N6


theorem sf_N7_ledger_prodSTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (phi : Angle) (X Z : ExtReg) :
    epsOf k.p (ledgerUnits (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s phi X Z)) =
      Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ) := by
  simp only [prodS, KRun.withMode, hf, lowerPhaseProductK]
  cases f <;> simp [KRun.real, allowance, sf_ledger_opsLow_silent, epsOf] <;>
    exact sf_N15_ledger_ops _ _



end SF16
end AF
end Shor


-- ===== KickJ5N2.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- site_facts, corrected: workbench binders plus ADDED `N`, `hw`, `hs4` (after `_hscr`). -/
def sf_site_facts_corrStmtTq : Prop :=
  ∀ (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (_hl : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (_hw : sf_widthsOK RL)
    (_hscr : 2 ≤ regSize RL.scratch.active)
    -- ADDED (disjointness of data/work/scratch/flag):
    (N : ℕ) (_hwm : ModMulCircuitWorkspaceOK RL.data RL.work)
    (_hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ⊆ T) (_hH : {q | q ∈ RL.scratch.active.qubits} ⊆ T)
    (ctrl : Option ℕ) (_hc : ∀ c, ctrl = some c → c ∈ RL.x.ownedQubits) (x z : Reg),
    sf16r2_SiteFactsTq RL (j5Run σ p RL) T ctrl x z

include t in
/-- step15 with ADDED `_hW`, `_hsent`, `_hctrl`. -/
def sf_step15_corrStmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl k5 : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work) (_hcy : ctrl ∉ RL.data.active.qubits)
    (_hcw : ctrl ∉ RL.work.active.qubits) (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (T : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T)
    (_hF1 : sf16r2_SiteFactsTq RL (j5Run σ p RL) T (some ctrl) RL.data.active RL.work.active)
    (_hF5 : sf16r2_SiteFactsTq RL (j5Run σ p RL) T (some ctrl) (RL.data.grow 1).active RL.work.active)
    -- ADDED (width and sentinel bounds; ctrl an exponent qubit, as in core/modExp/gate):
    (_hW : sf_widthsOK RL) (_hsent : layoutTop RL < sentinel) (_hctrl : ctrl ∈ RL.x.ownedQubits)
    (hws1 : (ofTreeShaved P t).GateWorkspaceOK (step1 c N ctrl RL.data RL.work hw))
    (hws5 : (ofTreeShaved P t).GateWorkspaceOK (step5 k5 N ctrl RL.data RL.work hw)),
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (step1 c N ctrl RL.data RL.work hw) hws1
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) hws1) ∧
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (step5 k5 N ctrl RL.data RL.work hw) hws5
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step5 k5 N ctrl RL.data RL.work hw) hws5)

include t in
/-- step234 with ADDED `_hW`, `_hsent`. -/
def sf_step234_corrStmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (T T0 : Set ℕ)
    (_hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T) (_hT0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T0)
    (_hF2 : sf16r2_SiteFactsTq RL (j5Run σ p RL) T none RL.work.active (RL.data.grow 1).active)
    (_hF4 : sf16r2_SiteFactsTq RL (j5Run σ p RL) T0 none RL.work.active RL.scratch.active)
    -- ADDED (width and sentinel bounds):
    (_hW : sf_widthsOK RL) (_hsent : layoutTop RL < sentinel)
    (hws2 : (ofTreeShaved P t).GateWorkspaceOK (step2 N RL.data RL.work hw))
    (hws3 : (ofTreeShaved P t).GateWorkspaceOK (step3 N (RL.data.grow 1) RL.scratch RL.flag))
    (hws4 : (ofTreeShaved P t).GateWorkspaceOK (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)),
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (step2 N RL.data RL.work hw) hws2
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) hws2) ∧
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws3 0 ∧
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T0
        (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4)

include t in
/-- core with ADDED `_hsent`. -/
def sf_core_corrStmtTq : Prop :=
  ∀ {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (_hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (_hc : ctrl ∉ RL.scratch.ownedQubits)
    (_hcy : ctrl ∉ RL.data.active.qubits) (_hcw : ctrl ∉ RL.work.active.qubits)
    (_hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (_hscr : 2 ≤ regSize RL.scratch.active)
    (_hW : sf_widthsOK RL) (_hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (_hctrl : ctrl ∈ RL.x.ownedQubits)
    -- ADDED (sentinel bound):
    (_hsent : layoutTop RL < sentinel)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4)),
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL)
        (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws)

theorem sf_site_facts_corrTq : sf_site_facts_corrStmtTq := by
  intro σ p hσ RL hl hW hscr N hwm hs4 T hT hH ctrl hc x z s f hsite hsf
  have hfit : LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay := sf_N8_layoutFits σ p hσ _ _ s f hsf
  have hhost := sf_scratchHost_mem RL hscr
  have hLh : scratchHost RL < layoutTop RL :=
    sf_layoutTop_gt RL _ (Or.inr (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hhost)))))
  have hTi : (j5Run σ p RL).lay.tIdle ∈ T := hT (Or.inl (Or.inr rfl))
  have hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T := fun q hq => hT (Or.inl (Or.inl (Or.inr hq)))
  have hTh : scratchHost RL ∈ T := hH hhost
  have hLd : ∀ q ∈ (RL.data.grow 1).active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl (sf_grow_sub _ _ hq)))
  have hLw : ∀ q ∈ RL.work.active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hq))))
  have hLs : ∀ q ∈ RL.scratch.active.qubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl (sf_active_sub _ _ hq)))))
  have hDW : List.Disjoint (RL.data.grow 1).active.qubits RL.work.active.qubits :=
    fun q h1 h2 => hs4.data_work_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hDS : List.Disjoint (RL.data.grow 1).active.qubits RL.scratch.active.qubits :=
    fun q h1 h2 => hs4.data_scratch_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hWS : List.Disjoint RL.work.active.qubits RL.scratch.active.qubits :=
    fun q h1 h2 => hs4.work_scratch_disjoint (sf_active_sub _ _ h1) (sf_active_sub _ _ h2)
  have hXD : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ (RL.data.grow 1).active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_data_disjoint hc (h ▸ sf_grow_sub _ _ hq)
  have hXW : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ RL.work.active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_work_disjoint hc (h ▸ sf_active_sub _ _ hq)
  have hXS : ∀ c ∈ RL.x.ownedQubits, ∀ q ∈ RL.scratch.active.qubits, c ≠ q := fun c hc q hq h =>
    hl.exponent_scratch_disjoint hc (h ▸ sf_active_sub _ _ hq)
  have hXL : ∀ c ∈ RL.x.ownedQubits, c < layoutTop RL := fun c hc =>
    sf_layoutTop_gt RL c (Or.inl hc)
  have hDd : ∀ q ∈ RL.data.active.qubits, q ∈ (RL.data.grow 1).active.qubits := sf_grow_sup _
  simp only [j5Classifier] at hsite
  rcases ctrl with _ | c
  · -- uncontrolled
    simp only at hsite
    split_ifs at hsite with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      exact ⟨hfit, fun _ => ⟨hW.2.2.2.1, hW.2.2.1⟩,
        sf_site_aux σ p RL T f none _ _ hDW.symm hLw hLd (by simp) (by simp) hTi hcar⟩
    · obtain ⟨rfl, rfl⟩ := h2
      exact ⟨hfit, fun _ => ⟨hW.2.2.2.1, hW.2.2.2.2⟩,
        sf_site_aux σ p RL T f none _ _ hWS hLw hLs (by simp) (by simp) hTi hcar⟩
  · have hcx := hc c rfl
    simp only at hsite
    have hcs : c ≠ scratchHost RL := hXS c hcx _ hhost
    split_ifs at hsite with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      refine ⟨hfit, fun _ => ⟨hW.2.1, hW.2.2.2.1⟩, ?_⟩
      refine sf_site_aux σ p RL T f (some c) _ _ (fun q h1 h2 => hDW (hDd q h1) h2)
        (fun q hq => hLd q (hDd q hq)) hLw ?_ ?_ hTi hcar
      · intro c' hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hXL c hcx, fun h => hXD c hcx c (hDd c h) rfl, fun h => hXW c hcx c h rfl, hcs⟩
      · intro _
        exact ⟨hLh, fun h => hDS (hDd _ h) hhost, fun h => hWS h hhost, hTh⟩
    · obtain ⟨rfl, rfl⟩ := h2
      refine ⟨hfit, fun _ => ⟨hW.2.2.1, hW.2.2.2.1⟩, ?_⟩
      refine sf_site_aux σ p RL T f (some c) _ _ hDW hLd hLw ?_ ?_ hTi hcar
      · intro c' hc'
        obtain rfl := Option.some.inj hc'
        exact ⟨hXL c hcx, fun h => hXD c hcx c h rfl, fun h => hXW c hcx c h rfl, hcs⟩
      · intro _
        exact ⟨hLh, fun h => hDS h hhost, fun h => hWS h hhost, hTh⟩


section sf_helpers
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_leaf_macroTq (hmacro : sf16r2_KTrA_macro_StmtTq) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (G : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hG : macroArgs? G = some (ctrl, phi, x, z))
    (F : sf16r2_SiteFactsTq RL (j5Run σ p RL) T ctrl x z)
    (hsent : sentinel ∉ (sf_printedTq t P G hws).lowFootprint) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T G hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) G hws) := by
  have hun : ∀ s, (j5Classifier RL).site ctrl x z = some s → (j5Run σ p RL).σ s = none →
      sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T G hws
        (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) G hws) := by
    intro s _ _
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proofTq P hP t (j5Run σ p RL) (j5Classifier RL) T G hws
      ctrl phi x z hG (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  cases hs : (j5Classifier RL).site ctrl x z with
  | none =>
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proofTq P hP t (j5Run σ p RL) (j5Classifier RL) T G hws
      ctrl phi x z hG (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  | some s =>
    cases hσ : (j5Run σ p RL).σ s with
    | none =>
      obtain ⟨h0, hb⟩ := sf16r2_KTrA_macro_unkicked_proofTq P hP t (j5Run σ p RL) (j5Classifier RL) T G hws
        ctrl phi x z hG (fun s' hs' => by rw [hs] at hs'; cases hs'; exact hσ) hsent
      rw [hb]; exact h0
    | some f =>
      obtain ⟨hfit, hw, hph, hap, hS1, hS2, htF⟩ := F s f hs hσ
      exact hmacro P hP t (j5Run σ p RL) (j5Classifier RL) rfl T G hws ctrl phi x z hG s hs f hσ hfit hw hph hap
        ⟨hS1, hS2⟩ htF

theorem sf_leaf_qftTq (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ) (r : ExtReg)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r))
    (hfit : ∀ s f, (j5Classifier RL).qft r = some s → σ s = some f →
      LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay)
    (hSize : regSize r.active < bigMstar)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧ q ∉ (j5Run σ p RL).lay.car.qubits ∧
      q ≠ (j5Run σ p RL).lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T) ∧
      (j5Run σ p RL).lay.tIdle ∈ T)
    (hr : ∀ q ∈ r.active.qubits, q ∉ T)
    (hsent : sentinel ∉ (sf_printedTq t P (Gate.QFT r) hws).lowFootprint) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (Gate.QFT r) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (Gate.QFT r) hws) := by
  cases hs : (j5Classifier RL).qft r with
  | none =>
    obtain ⟨h0, hb⟩ := sf16r2_KTrA_qft_unkicked_proofTq P t (j5Run σ p RL) (j5Classifier RL) T r hws
      (fun s' hs' => by simp_all) hsent
    rw [hb]; exact h0
  | some s =>
    cases hσ : (j5Run σ p RL).σ s with
    | none =>
      obtain ⟨h0, hb⟩ := sf16r2_KTrA_qft_unkicked_proofTq P t (j5Run σ p RL) (j5Classifier RL) T r hws
        (fun s' hs' => by rw [hs] at hs'; cases hs'; exact hσ) hsent
      rw [hb]; exact h0
    | some f =>
      exact hqft P hP t (j5Run σ p RL) (j5Classifier RL) rfl T r hws s hs f hσ (hfit s f hs hσ) hSize hApart hS hr

end sf_helpers

theorem sf_HC_KTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) :
    ∀ (G : Gate), sf_HC G → ∀ (hws : (ofTreeShaved P t).GateWorkspaceOK G),
      lowerGateK P t (ofTreeShaved P t) k rho cls G hws = sf_printedTq t P G hws ∧
      ledgerUnits (lowerGateK P t (ofTreeShaved P t) k rho cls G hws) = 0 := by
  intro G h
  induction h with
  | id => intro hws; exact ⟨rfl, by simp [lowerGateK, ledgerUnits, PhaseProductLowerer.lowerGate]⟩
  | cons q hV ih =>
    intro hws
    rename_i V
    have hm : macroArgs? (Gate.H q ;; V) = none := rfl
    obtain ⟨ih1, ih2⟩ := ih hws.2
    rw [sf16r2_lowerGateK_seqTq P t k rho cls _ _ hws hm, sf16r2_printed_seqTq t P _ _ hws hm]
    have hH : lowerGateK P t (ofTreeShaved P t) k rho cls (Gate.H q) hws.1 = sf_printedTq t P (Gate.H q) hws.1 := rfl
    refine ⟨by rw [hH, ih1], ?_⟩
    have hH0 : ledgerUnits (lowerGateK P t (ofTreeShaved P t) k rho cls (Gate.H q) hws.1) = 0 := by
      simp [lowerGateK, ledgerUnits, PhaseProductLowerer.lowerGate]
    simp only [ledgerUnits, hH0, ih2, add_zero]



section sf_helpers2
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_sentinel_not_footTq (P : ShorLoweringPolicy) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G)
    (L : ℕ) (hL : L < sentinel) (hG : ∀ q ∈ G.qubitSupport, q < L) :
    sentinel ∉ (sf_printedTq t P G hws).lowFootprint := by
  intro h
  have := sf_N7_printed_footprintTq t P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) (Finset.mem_coe.2 h)
  have h2 := hG _ (sf16r2_fba_support G this)
  omega

theorem sf_printed_evalTq (P : ShorLoweringPolicy) (hP : P.Admissible) {S : Set ℕ} {G : Gate}
    (hws : (ofTreeShaved P t).GateWorkspaceOK G)
    (hTr : AFP12.sf_Tr qs (ofTreeShaved P t) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws))
    (w : qs.State) (hCl : AFP12.sf_Cl qs S w) (hc : (ofTreeShaved P t).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) w = qs.eval G w := by
  refine ⟨lowerGate_correctness qs (ofTreeShaved P t) hP G hws w hc, ?_⟩
  obtain ⟨c', e⟩ := hTr w hCl hc
  exact (lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w c').trans e

theorem sf_seq3_invTq (P : ShorLoweringPolicy) (hP : P.Admissible) {S A A1 : Set ℕ} (hSA : S ⊆ A) (hAA1 : A ⊆ A1)
    (G1 G2 G3 : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; (G2 ;; G3)))
    (hTr1 : AFP12.sf_Tr qs (ofTreeShaved P t) S G1 (AF.fullBoardAF 1 G1) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1))
    (hTr2 : AFP12.sf_Tr qs (ofTreeShaved P t) S G2 (AF.fullBoardAF 1 G2) hws.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2.1))
    (hPr1 : AFP12.sf_Pres qs A G1) (hPr2 : AFP12.sf_Pres qs A G2) :
    (∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G2 hws.2.1
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w)) ∧
    (∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs A
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w)) ∧
        (ofTreeShaved P t).GateWorkspaceCleanState qs G3 hws.2.2
          (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w))) := by
  have mono : ∀ {B C : Set ℕ}, B ⊆ C → ∀ w : qs.State, AFP12.sf_Cl qs C w → AFP12.sf_Cl qs B w :=
    fun hBC w hw => AFP12.sf_cl_mono (fun b hb q hq => hb q (hBC hq)) hw
  have step1 : ∀ w : qs.State, AFP12.sf_Cl qs A1 w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
      AFP12.sf_Cl qs A w ∧ AFP12.sf_Cl qs A (qs.eval G1 w) ∧
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G1 hws.1) w = qs.eval G1 w ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w = qs.eval G1 w := by
    intro w h1 hW
    have hA := mono hAA1 w h1
    obtain ⟨e1, e2⟩ := sf_printed_evalTq t P hP hws.1 hTr1 w (mono hSA w hA) hW.1
    exact ⟨hA, AFP12.sf_pres_cl hPr1 hA, e1, e2⟩
  refine ⟨fun w h1 hW => ?_, fun w h1 hW => ?_⟩
  · obtain ⟨hA, hA1, e1, e2⟩ := step1 w h1 hW
    have := hW.2.1
    rw [e1] at this
    rw [e2]
    exact ⟨hA1, this⟩
  · obtain ⟨hA, hA1, e1, e2⟩ := step1 w h1 hW
    have h2 := hW.2
    rw [e1] at h2
    obtain ⟨f1, f2⟩ := sf_printed_evalTq t P hP hws.2.1 hTr2 (qs.eval G1 w) (mono hSA _ hA1) h2.1
    have h3 := h2.2
    rw [f1] at h3
    rw [e2, f2]
    exact ⟨AFP12.sf_pres_cl hPr2 hA1, h3⟩

end sf_helpers2


section sf_hcq_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_hcqTq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (ctrl : ℕ) (phi : Angle)
    {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hzT : ∀ q ∈ z.qubits, q ∉ T2) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ z.qubits)
    (hfoot1 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg z).qubitSupport)
    (hfoot2 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.CPhaseProdUsing ctrl phi x z ws).qubitSupport)
    (F : sf16r2_SiteFactsTq RL (j5Run σ p RL) T2 (some ctrl) x z)
    (hfitQ : ∀ s f, (j5Classifier RL).qft ws.zExt = some s → σ s = some f →
      LayoutFits (sf_relabel σ f) p (j5Run σ p RL).lay)
    (hSize : regSize ws.zExt.active < bigMstar)
    (hApart : ∀ q ∈ ws.zExt.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧
      q ∉ (j5Run σ p RL).lay.car.qubits ∧ q ≠ (j5Run σ p RL).lay.tIdle)
    (hres : ∀ q ∈ ws.zExt.reserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)))
    (hsent2 : sentinel ∉ (sf_printedTq t P (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1).lowFootprint)
    (hsentQ : sentinel ∉ (sf_printedTq t P (Gate.QFT ws.zExt) hws.2.2).lowFootprint) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T
      (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws) := by
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hmac2 : macroArgs? (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h)
  have hmac1 : macroArgs? (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) = none :=
    sf_macroArgs_seq_none _ _ (AFP12.sf_Hreg_ne_zE z)
  have hb1 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws hmac1).1
  have hb2 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws.2 hmac2).1
  obtain ⟨hHK, hHL⟩ := sf_HC_KTq P t k 1 cls _ (sf_HC_Hreg z) hws.1
  have hbH : sf_budgetTq P t k 1 cls (H_reg z) hws.1 = 0 := by
    unfold sf_budgetTq
    have := (sf_HC_KTq P t (k.withMode .ledger) 1 cls _ (sf_HC_Hreg z) hws.1).2
    rw [this]; simp [epsOf]
  have h1 : sf16r2_KTrATq qs P t k 1 cls T (H_reg z) hws.1 0 :=
    sf16r2_KTrA_of_eqTq P t k 1 cls T _ hws.1 hHK
  have h2 : sf16r2_KTrATq qs P t k 1 cls T2 (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1
      (sf_budgetTq P t k 1 cls (Gate.CPhaseProdUsing ctrl phi x z ws) hws.2.1) :=
    sf_leaf_macroTq t hmacro P hP σ p RL T2 _ hws.2.1 (some ctrl) phi x z (sf_macroArgs_cppu ctrl phi ws) F hsent2
  have hQz : ∀ q ∈ T2 ∪ sf16r2_catSet k.lay, q ∉ ws.zExt.active.qubits := by
    rintro q (hq | hq)
    · exact fun hz => hzT q hz hq
    · exact hcatz q hq
  have hQ : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.QFT ws.zExt) := AFP12.sf_pres_QFT _ hQz
  have hQfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (Gate.QFT ws.zExt).qubitSupport := fun q hq hq' =>
    (hApart q hq').1 hq
  have h3' : sf16r2_KTrATq qs P t k 1 cls T2 (Gate.QFT ws.zExt) hws.2.2
      (sf_budgetTq P t k 1 cls (Gate.QFT ws.zExt) hws.2.2) :=
    sf_leaf_qftTq t hqft P hP σ p RL T2 _ hws.2.2 hfitQ hSize hApart ⟨hres, hcar, htI⟩ hzT hsentQ
  have h3 : sf16r2_KTrATq qs P t k 1 cls T2 (IQFT ws.zExt) hws.2.2
      (sf_budgetTq P t k 1 cls (IQFT ws.zExt) hws.2.2) := by
    refine sf16r2_KTrA_adjTq P hP t k 1 cls T2 T2 (Gate.QFT ws.zExt) hws.2.2 _ h3' hQfoot ?_
    intro w hCl hW
    have hTr : AFP12.sf_Tr qs (ofTreeShaved P t) (T2 ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT ws.zExt))
        (AF.fullBoardAF 1 (Gate.adj (Gate.QFT ws.zExt))) hws.2.2
        (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2.2) :=
      AFP12T.sf_Tr_fba_adj hP hws.2.2 hQ (AFP12T.sf_Tr_fba_fix rfl _)
    obtain ⟨_, e2⟩ := sf_printed_evalTq t P hP hws.2.2 hTr w hCl hW
    have e2' : LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj (Gate.QFT ws.zExt)) hws.2.2) w =
        qs.eval (Gate.adj (Gate.QFT ws.zExt)) w := e2
    rw [e2']
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hQ) hCl, hW⟩
  have hSA : T2 ⊆ T2 ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hAA : T2 ∪ sf16r2_catSet k.lay ⊆ T ∪ sf16r2_catSet k.lay := Set.union_subset_union_left _ hT2
  have hPr1 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (H_reg z) :=
    AFP12.sf_pres_Hreg (fun q hq => by
      rcases hq with hq | hq
      · exact fun hz => hzT q hz hq
      · exact hcatz q hq)
  have hPr2 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.CPhaseProdUsing ctrl phi x z ws) :=
    AFP12.sf_pres_cmacro _ _ _ _
  have hTr1 : AFP12.sf_Tr qs (ofTreeShaved P t) T2 (H_reg z) (AF.fullBoardAF 1 (H_reg z)) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) z) _
  have hTr2 : AFP12.sf_Tr qs (ofTreeShaved P t) T2 (Gate.CPhaseProdUsing ctrl phi x z ws)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws)) hws.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2.1) :=
    AFP12T.sf_Tr_cmacro P t T2 ctrl phi ws hcx hcz hxS hzS _
  obtain ⟨hI2, hI3⟩ := sf_seq3_invTq t P hP hSA hAA _ _ _ hws hTr1 hTr2 hPr1 hPr2
  have := sf16r2_KTrA_seq3Tq P hP t k 1 cls T T2 T2 _ _ _ hws hmac1 hmac2 _ _ _ h1 h2 h3 hfoot1 hfoot2 hI2 hI3
  rw [hb1, hb2, hbH]
  convert this using 1
  ring

end sf_hcq_sec


section sf_inst_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_hcq_instTq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (ctrl : ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hzW : z = RL.work.active) (hzr : ws.zReserve = RL.work.reserve)
    (hxo : ∀ q, q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits → q ∈ RL.data.ownedQubits)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hzT : ∀ q ∈ z.qubits, q ∉ T2) (hcx : ctrl ∉ x.qubits)
    (hcz : ctrl ∉ z.qubits)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hW : regSize RL.work.active < bigMstar) (hsent : layoutTop RL < sentinel)
    (hres : ∀ q ∈ RL.work.reserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (F : sf16r2_SiteFactsTq RL (j5Run σ p RL) T2 (some ctrl) x z)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T
      (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)) hws) ∧
    (∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg z ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt)).qubitSupport) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hworkO : ∀ q ∈ RL.work.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl hq)))
  have hworkA : ∀ q ∈ RL.work.active.qubits, q < layoutTop RL := fun q hq =>
    hworkO q (List.mem_append_left _ hq)
  have hworkR : ∀ q ∈ RL.work.reserve.qubits, q < layoutTop RL := fun q hq =>
    hworkO q (List.mem_append_right _ hq)
  have hdataO : ∀ q ∈ RL.data.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inl hq))
  have hctrlL : ctrl < layoutTop RL := sf_layoutTop_gt RL ctrl (Or.inl hctrl)
  subst hzW
  have hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ RL.work.active.qubits := fun q hq hq' => by
    have := hcatge q hq; have := hworkA q hq'; omega
  have hsupp : ∀ q ∈ (Gate.CPhaseProdUsing ctrl phi x RL.work.active ws).qubitSupport, q < layoutTop RL := by
    intro q hq
    rcases sf_cppu_support ctrl phi ws q hq with h | h | h | h | h
    · exact h ▸ hctrlL
    · exact hdataO q (hxo q (Or.inl h))
    · exact hdataO q (hxo q (Or.inr h))
    · exact hworkA q h
    · exact hworkR q (hzr ▸ h)
  have hsuppQ : ∀ q ∈ (Gate.QFT ws.zExt).qubitSupport, q < layoutTop RL := by
    intro q hq
    have hq' : q ∈ ws.zExt.ownedQubits := hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq'
    rcases hq' with h | h
    · exact hworkA q h
    · exact hworkR q (hzr ▸ h)
  have hf1 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (H_reg RL.work.active).qubitSupport := by
    intro q hq hq'
    have := Readout.H_reg_qubitSupport _ hq'
    exact hcatz q hq this
  have hf2 : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits,
      q ∉ (Gate.CPhaseProdUsing ctrl phi x RL.work.active ws).qubitSupport := by
    intro q hq hq'
    have := hsupp q hq'
    have := hcatge q hq; omega
  refine ⟨?_, ?_⟩
  swap
  · intro q hq hq'
    simp only [Gate.qubitSupport, IQFT, Set.mem_union] at hq'
    rcases hq' with h | h | h
    · exact hf1 q hq h
    · exact hf2 q hq h
    · have := hsuppQ q h; have := hcatge q hq; omega
  refine sf_hcqTq t hmacro hqft P hP σ p RL ctrl phi ws T T2 hT2 hzT hcx hcz hxS hzS hcatz hf1 hf2 F ?_ hW ?_ ?_ hcar htI hws
    ?_ ?_
  · intro s f hs hσs
    exact sf_N8_layoutFits σ p hσ (layoutTop RL) (some (scratchHost RL)) s f hσs
  · intro q hq
    have hq' : q ∈ ws.zExt.ownedQubits := hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq'
    have hlt : q < layoutTop RL := by
      rcases hq' with h | h
      · exact hworkA q h
      · exact hworkR q (hzr ▸ h)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hcatge q h; omega
    · have := hcarge q h; omega
    · have := htIge; omega
  · intro q hq
    simp only [Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve] at hq
    exact hres q (hzr ▸ hq)
  · exact sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent hsupp
  · exact sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent hsuppQ

end sf_inst_sec


theorem sf_F_shrinkTq (RL : Reference.ReferenceShorLayout) (k : KRun) (T : Set ℕ) (ctrl : Option ℕ) (x z : Reg)
    (F : sf16r2_SiteFactsTq RL k T ctrl x z) (hcar : ∀ q ∈ k.lay.car.qubits, q ∉ z.qubits) :
    sf16r2_SiteFactsTq RL k {q | q ∈ T ∧ q ∉ z.qubits} ctrl x z := by
  intro s f hs hf
  obtain ⟨a, b, c, d, e, g, h⟩ := F s f hs hf
  refine ⟨a, b, c, d, ⟨e, ?_⟩, fun q hq => ⟨g q hq, hcar q hq⟩, h⟩
  intro hz
  apply c.2.2.2
  show sf16r2_tc k ctrl ∈ (ExtReg.ofReg z).ownedQubits
  exact List.mem_append_left _ hz

section sf_qpq_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_qpq_instTq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (T T2 : Set ℕ) (hT2 : T2 ⊆ T)
    (hlt : ∀ q, q ∈ x.qubits ∨ q ∈ ws.xReserve.qubits ∨ q ∈ z.qubits ∨ q ∈ ws.zReserve.qubits →
      q < layoutTop RL)
    (hsent : layoutTop RL < sentinel) (hzT : ∀ q ∈ z.qubits, q ∉ T2)
    (hxS : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ T2) (hzS : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ T2)
    (hSize : regSize z < bigMstar)
    (hres : ∀ q ∈ ws.zReserve.qubits, q ∈ T2) (hcar : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, q ∈ T2)
    (htI : (j5Run σ p RL).lay.tIdle ∈ T2)
    (F : sf16r2_SiteFactsTq RL (j5Run σ p RL) T2 none x z)
    (hws : (ofTreeShaved P t).GateWorkspaceOK
      (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt))) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T
      (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) hws) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hcatz : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ z.qubits := fun q hq hq' => by
    have := hcatge q hq; have := hlt q (Or.inr (Or.inr (Or.inl hq'))); omega
  have hsupp : ∀ q ∈ (Gate.PhaseProdUsing phi x z ws).qubitSupport, q < layoutTop RL := fun q hq =>
    hlt q (sf_ppu_support phi ws q hq)
  have hzo : ∀ q ∈ ws.zExt.ownedQubits, q < layoutTop RL := by
    intro q hq
    simp only [Gate.PhaseProdWorkspace.zExt, Readout.ownedQubits_withReserve, List.mem_append] at hq
    rcases hq with h | h
    · exact hlt q (Or.inr (Or.inr (Or.inl h)))
    · exact hlt q (Or.inr (Or.inr (Or.inr h)))
  have hsuppQ : ∀ q ∈ (Gate.QFT ws.zExt).qubitSupport, q < layoutTop RL := fun q hq => hzo q hq
  have hApart : ∀ q ∈ ws.zExt.ownedQubits, q ∉ (j5Run σ p RL).lay.cat.qubits ∧
      q ∉ (j5Run σ p RL).lay.car.qubits ∧ q ≠ (j5Run σ p RL).lay.tIdle := by
    intro q hq
    have hlt' := hzo q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hcatge q h; omega
    · have := hcarge q h; omega
    · have := htIge; omega
  have hQfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.QFT ws.zExt).qubitSupport := fun q hq hq' =>
    (hApart q hq').1 hq
  have hPfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (Gate.PhaseProdUsing phi x z ws).qubitSupport :=
    fun q hq hq' => by have := hsupp q hq'; have := hcatge q hq; omega
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hmac2 : macroArgs? (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h)
  have hmac1 : macroArgs? (Gate.QFT ws.zExt ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT ws.zExt)) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hb1 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws hmac1).1
  have hb2 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws.2 hmac2).1
  have hfitQ : ∀ s f, cls.qft ws.zExt = some s → σ s = some f → LayoutFits (sf_relabel σ f) p k.lay :=
    fun s f _ hσs => sf_N8_layoutFits σ p hσ (layoutTop RL) (some (scratchHost RL)) s f hσs
  have hQz : ∀ q ∈ T2 ∪ sf16r2_catSet k.lay, q ∉ ws.zExt.active.qubits := by
    rintro q (hq | hq)
    · exact fun hz => hzT q hz hq
    · exact hcatz q hq
  have hQ : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.QFT ws.zExt) := AFP12.sf_pres_QFT _ hQz
  have hresQ : ∀ q ∈ ws.zExt.reserve.qubits, q ∈ T2 := fun q hq => hres q hq
  have hSizeQ : regSize ws.zExt.active < bigMstar := hSize
  have hzTQ : ∀ q ∈ ws.zExt.active.qubits, q ∉ T2 := hzT
  have h1' : sf16r2_KTrATq qs P t k 1 cls T2 (Gate.QFT ws.zExt) hws.1
      (sf_budgetTq P t k 1 cls (Gate.QFT ws.zExt) hws.1) :=
    sf_leaf_qftTq t hqft P hP σ p RL T2 _ hws.1 hfitQ hSizeQ hApart ⟨hresQ, hcar, htI⟩ hzTQ
      (sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent hsuppQ)
  have h1 := sf16r2_KTrA_monoTq P t k 1 cls T2 T hT2 _ hws.1 _ _ le_rfl h1'
  have h2 : sf16r2_KTrATq qs P t k 1 cls T2 (Gate.PhaseProdUsing phi x z ws) hws.2.1
      (sf_budgetTq P t k 1 cls (Gate.PhaseProdUsing phi x z ws) hws.2.1) :=
    sf_leaf_macroTq t hmacro P hP σ p RL T2 _ hws.2.1 none phi x z (sf_macroArgs_ppu phi ws) F
      (sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent hsupp)
  have h3' : sf16r2_KTrATq qs P t k 1 cls T2 (Gate.QFT ws.zExt) hws.2.2
      (sf_budgetTq P t k 1 cls (Gate.QFT ws.zExt) hws.2.2) :=
    sf_leaf_qftTq t hqft P hP σ p RL T2 _ hws.2.2 hfitQ hSizeQ hApart ⟨hresQ, hcar, htI⟩ hzTQ
      (sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent hsuppQ)
  have h3 : sf16r2_KTrATq qs P t k 1 cls T2 (IQFT ws.zExt) hws.2.2
      (sf_budgetTq P t k 1 cls (IQFT ws.zExt) hws.2.2) := by
    refine sf16r2_KTrA_adjTq P hP t k 1 cls T2 T2 (Gate.QFT ws.zExt) hws.2.2 _ h3' hQfoot ?_
    intro w hCl hW
    have hTr : AFP12.sf_Tr qs (ofTreeShaved P t) (T2 ∪ sf16r2_catSet k.lay) (Gate.adj (Gate.QFT ws.zExt))
        (AF.fullBoardAF 1 (Gate.adj (Gate.QFT ws.zExt))) hws.2.2
        (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2.2) :=
      AFP12T.sf_Tr_fba_adj hP hws.2.2 hQ (AFP12T.sf_Tr_fba_fix rfl _)
    obtain ⟨_, e2⟩ := sf_printed_evalTq t P hP hws.2.2 hTr w hCl hW
    have e2' : LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj (Gate.QFT ws.zExt)) hws.2.2) w =
        qs.eval (Gate.adj (Gate.QFT ws.zExt)) w := e2
    rw [e2']
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hQ) hCl, hW⟩
  have hSA : T2 ⊆ T2 ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hAA : T2 ∪ sf16r2_catSet k.lay ⊆ T ∪ sf16r2_catSet k.lay := Set.union_subset_union_left _ hT2
  have hPr2 : AFP12.sf_Pres qs (T2 ∪ sf16r2_catSet k.lay) (Gate.PhaseProdUsing phi x z ws) :=
    AFP12.sf_pres_macro _ _ _
  have hTr1 : AFP12.sf_Tr qs (ofTreeShaved P t) T2 (Gate.QFT ws.zExt) (AF.fullBoardAF 1 (Gate.QFT ws.zExt)) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1) :=
    AFP12T.sf_Tr_fba_fix rfl _
  have hTr2 : AFP12.sf_Tr qs (ofTreeShaved P t) T2 (Gate.PhaseProdUsing phi x z ws)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws)) hws.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.2.1) :=
    AFP12T.sf_Tr_macro P t T2 phi ws hxS hzS _
  obtain ⟨hI2, hI3⟩ := sf_seq3_invTq t P hP hSA hAA _ _ _ hws hTr1 hTr2 hQ hPr2
  have := sf16r2_KTrA_seq3Tq P hP t k 1 cls T T2 T2 _ _ _ hws hmac1 hmac2 _ _ _ h1 h2 h3 hQfoot hPfoot hI2 hI3
  rw [hb1, hb2]
  convert this using 1
  ring

end sf_qpq_sec


theorem sf_step3_KTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (T : Set ℕ)
    (N : ℕ) (d s : ExtReg) (flag : ℕ) (hws : (ofTreeShaved P t).GateWorkspaceOK (step3 N d s flag)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (step3 N d s flag) hws 0 := by
  have hmac : macroArgs? (step3 N d s flag) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  refine sf16r2_KTrA_of_eqTq P t _ 1 _ T _ hws ?_
  exact (sf16r2_lowerGateK_seqTq P t (j5Run σ p RL) 1 (j5Classifier RL) (Gate.CmpGeConst N d s flag)
    (Gate.CSubConst N d s flag) hws hmac).trans
    (Eq.trans rfl (sf16r2_printed_seqTq t P (Gate.CmpGeConst N d s flag) (Gate.CSubConst N d s flag) hws hmac).symm)



theorem sf_D_KTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (data work scratch : ExtReg) (hd : data.CanGrow 1)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (cmpLtNWDifference data work scratch hd)) :
    lowerGateK P t (ofTreeShaved P t) k rho cls (cmpLtNWDifference data work scratch hd) hws =
      sf_printedTq t P (cmpLtNWDifference data work scratch hd) hws := by
  revert hws
  unfold cmpLtNWDifference
  intro hws
  rw [sf16r2_lowerGateK_seqTq P t k rho cls _ _ hws rfl, sf16r2_printed_seqTq t P _ _ hws rfl,
    sf16r2_lowerGateK_seqTq P t k rho cls _ _ hws.2 rfl, sf16r2_printed_seqTq t P _ _ hws.2 rfl,
    sf16r2_lowerGateK_seqTq P t k rho cls _ _ hws.2.2 rfl, sf16r2_printed_seqTq t P _ _ hws.2.2 rfl]
  rfl

section sf_step4_sec
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_seq2_invTq (P : ShorLoweringPolicy) (hP : P.Admissible) {S A : Set ℕ} (hSA : S ⊆ A)
    (G1 G2 : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK (G1 ;; G2))
    (hTr1 : AFP12.sf_Tr qs (ofTreeShaved P t) S G1 (AF.fullBoardAF 1 G1) hws.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws.1)) (hPr1 : AFP12.sf_Pres qs A G1) :
    ∀ w : qs.State, AFP12.sf_Cl qs A w → (ofTreeShaved P t).GateWorkspaceCleanState qs (G1 ;; G2) hws w →
      AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w) ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs G2 hws.2
        (LowerGateClass.evalL (qs := qs) (sf_printedTq t P G1 hws.1) w) := by
  intro w hA hW
  obtain ⟨e1, e2⟩ := sf_printed_evalTq t P hP hws.1 hTr1 w
    (AFP12.sf_cl_mono (fun b hb q hq => hb q (hSA hq)) hA) hW.1
  have h2 := hW.2
  rw [e1] at h2
  rw [e2]
  exact ⟨AFP12.sf_pres_cl hPr1 hA, h2⟩

theorem sf_adj_invTq (P : ShorLoweringPolicy) (hP : P.Admissible) {S A : Set ℕ} (hSA : S ⊆ A) (G : Gate)
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (hPr : AFP12.sf_Pres qs A G)
    (hTr : AFP12.sf_Tr qs (ofTreeShaved P t) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws)) :
    ∀ w : qs.State, AFP12.sf_Cl qs A w → (ofTreeShaved P t).GateWorkspaceCleanState qs (Gate.adj G) hws w →
      AFP12.sf_Cl qs A (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj G) hws) w) ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs G hws
        (LowerGateClass.evalL (qs := qs) (sf_printedTq t P (Gate.adj G) hws) w) := by
  intro w hA hW
  have hTrA := AFP12T.sf_Tr_fba_adj hP hws (sf_pres_mono' hSA hPr) hTr
  obtain ⟨_, e2⟩ := sf_printed_evalTq t P hP (G := Gate.adj G) hws hTrA w
    (AFP12.sf_cl_mono (fun b hb q hq => hb q (hSA hq)) hA) hW
  rw [e2]
  exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj hPr) hA, hW⟩

end sf_step4_sec


section sf_step4b
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_step4_KTq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout)
    (N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag) (T0 : Set ℕ)
    (hT0 : sf_S0 RL (j5Run σ p RL).lay ⊆ T0)
    (F4 : sf16r2_SiteFactsTq RL (j5Run σ p RL) T0 none RL.work.active RL.scratch.active)
    (hW : sf_widthsOK RL) (hsent : layoutTop RL < sentinel)
    (hws4 : (ofTreeShaved P t).GateWorkspaceOK (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T0
      (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
        (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws4) := by
  have hge : (∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q) ∧
      layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := sf_runLayout_ge σ p (layoutTop RL) (some (scratchHost RL))
  have hcatge : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_left _ hq)
  have hcarge : ∀ q ∈ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := fun q hq =>
    hge.1 q (List.mem_append_right _ hq)
  have htIge : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := hge.2
  have hscrO : ∀ q ∈ RL.scratch.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inl hq))))
  have hworkO : ∀ q ∈ RL.work.ownedQubits, q < layoutTop RL := fun q hq =>
    sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl hq)))
  have hflagL : RL.flag < layoutTop RL := sf_layoutTop_gt RL _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hnS : ∀ q ∈ AFP12.sf_S RL.data RL.work RL.scratch, q ∉ RL.scratch.active.qubits := by
    intro q hq hqa
    rcases hq with h | h | h
    · exact hs4.data_scratch_disjoint (AFP12.sf_mem_grow_owned h) (List.mem_append_left _ hqa)
    · exact hs4.work_scratch_disjoint (List.mem_append_right _ h) (List.mem_append_left _ hqa)
    · exact RL.scratch.active_reserve_disjoint hqa h
  have hnF : RL.flag ∉ AFP12.sf_S RL.data RL.work RL.scratch := by
    rintro (h | h | h)
    · exact hs4.flag_not_data (AFP12.sf_mem_grow_owned h)
    · exact hs4.flag_not_work (List.mem_append_right _ h)
    · exact hs4.flag_not_scratch (List.mem_append_right _ h)
  set Tm : Set ℕ := AFP12.sf_S RL.data RL.work RL.scratch ∪ {q | q ∈ (j5Run σ p RL).lay.car.qubits} ∪
    {(j5Run σ p RL).lay.tIdle} with hTm
  have hTmT0 : Tm ⊆ T0 := fun q hq => hT0 (Or.inl hq)
  have hnA : ∀ q ∈ Tm ∪ sf16r2_catSet (j5Run σ p RL).lay, q ∉ RL.scratch.active.qubits := by
    rintro q (((hq | hq) | hq) | hq) hqa
    · exact hnS q hq hqa
    · have := hcarge q hq; have := hscrO q (List.mem_append_left _ hqa); omega
    · have : q = (j5Run σ p RL).lay.tIdle := hq
      have := htIge; have := hscrO q (List.mem_append_left _ hqa); omega
    · have := hcatge q hq; have := hscrO q (List.mem_append_left _ hqa); omega
  have hnFA : ∀ q ∈ Tm ∪ sf16r2_catSet (j5Run σ p RL).lay, q ≠ RL.flag := by
    rintro q (((hq | hq) | hq) | hq) hqf
    · exact hnF (hqf ▸ hq)
    · have := hcarge q hq; omega
    · have : q = (j5Run σ p RL).lay.tIdle := hq
      have := htIge; omega
    · have := hcatge q hq; omega
  have hsupp4 : ∀ q ∈ (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4).qubitSupport, q < layoutTop RL := by
    intro q hq
    have h1 : q ∈ (CmodMulInPlaceCore 0 N RL.flag RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := by
      simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]
      exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    have h2 := Readout.cmodMul_qubitSupport 0 N hw hs4 h1
    refine sf_layoutTop_gt RL q ?_
    rcases h2 with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have F4m : sf16r2_SiteFactsTq RL (j5Run σ p RL) Tm none RL.work.active RL.scratch.active := by
    intro s f hs hf
    obtain ⟨a, b, c, d, -, -, h⟩ := F4 s f hs hf
    exact ⟨a, b, c, d, Or.inr rfl, fun q hq => Or.inl (Or.inr hq), h⟩
  revert hws4
  unfold step4 cmpLtNW
  intro hws4
  dsimp only
  set mul := fastConstMulInto N RL.work RL.scratch hs4.mulWorkspace with hmul
  set diff := cmpLtNWDifference (RL.data.grow 1) RL.work RL.scratch hs4.data_can_grow with hdiff
  set sgn := cmpLtNWSignQubit RL.scratch
    (hs4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _)) with hsgn
  have hsuppAll : ∀ q, q ∈ mul.qubitSupport ∨ q ∈ diff.qubitSupport ∨ q ∈ (Gate.CNOT sgn RL.flag).qubitSupport →
      q < layoutTop RL := by
    intro q h
    apply hsupp4 q
    show q ∈ (mul ;; (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)))).qubitSupport
    simp only [Gate.qubitSupport, Set.mem_union]
    tauto
  have hfootOf : ∀ G : Gate, (∀ q ∈ G.qubitSupport, q < layoutTop RL) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ G.qubitSupport := fun G hG q hq hq' => by
    have := hG q hq'; have := hcatge q hq; omega
  have hlM := hsuppAll
  -- mul
  have hlt : ∀ q, q ∈ RL.work.active.qubits ∨ q ∈ hs4.mulWorkspace.xReserve.qubits ∨
      q ∈ RL.scratch.active.qubits ∨ q ∈ hs4.mulWorkspace.zReserve.qubits → q < layoutTop RL := by
    rintro q (h | h | h | h)
    · exact hworkO q (List.mem_append_left _ h)
    · rw [hs4.mul_xReserve_eq] at h; exact hworkO q (List.mem_append_right _ h)
    · exact hscrO q (List.mem_append_left _ h)
    · rw [hs4.mul_zReserve_eq] at h; exact hscrO q (List.mem_append_right _ h)
  have hxS : ∀ q ∈ (hs4.mulWorkspace.xExt.newBits 1).qubits, q ∈ Tm := by
    intro q hq
    rw [AFP12.sf_mulWorkspace_xExt_newBits hs4] at hq
    exact Or.inl (Or.inl (Or.inr (Or.inl (List.mem_of_mem_take hq))))
  have hzS : ∀ q ∈ (hs4.mulWorkspace.zExt.newBits 1).qubits, q ∈ Tm := by
    intro q hq
    rw [AFP12.sf_mulWorkspace_zExt_newBits hs4] at hq
    exact Or.inl (Or.inl (Or.inr (Or.inr (List.mem_of_mem_take hq))))
  have hMm := sf_qpq_instTq t hmacro hqft P hP σ p hσ RL ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ))
    hs4.mulWorkspace Tm Tm (fun q hq => hq) hlt hsent
    (fun q hq h => hnA q (Or.inl h) hq) hxS hzS hW.2.2.2.2
    (fun q hq => by rw [hs4.mul_zReserve_eq] at hq; exact Or.inl (Or.inl (Or.inr (Or.inr hq))))
    (fun q hq => Or.inl (Or.inr hq)) (Or.inr rfl) F4m hws4.1
  set k := j5Run σ p RL with hk
  set cls := j5Classifier RL with hcls
  have hM : sf16r2_KTrATq qs P t k 1 cls Tm mul hws4.1 (sf_budgetTq P t k 1 cls mul hws4.1) := hMm
  have hsD : sentinel ∉ (sf_printedTq t P diff hws4.2.1).lowFootprint :=
    sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent (fun q hq => hsuppAll q (Or.inr (Or.inl hq)))
  have hD : sf16r2_KTrATq qs P t k 1 cls Tm diff hws4.2.1 0 :=
    sf16r2_KTrA_of_eqTq P t k 1 cls Tm _ hws4.2.1 (sf_D_KTq P hP _ _ _ _ _ _ _ _ hws4.2.1)
  have hbD : sf_budgetTq P t k 1 cls diff hws4.2.1 = 0 := by
    unfold sf_budgetTq
    rw [sf_D_KTq P hP _ _ _ _ _ _ _ _ hws4.2.1, sf16r2_ledger_eq_zero _ hsD]
    simp [epsOf]
  have hsC : sentinel ∉ (sf_printedTq t P (Gate.CNOT sgn RL.flag) hws4.2.2.1).lowFootprint :=
    sf_sentinel_not_footTq t P _ _ (layoutTop RL) hsent (fun q hq => hsuppAll q (Or.inr (Or.inr hq)))
  obtain ⟨hC, hbC⟩ := sf16r2_KTrA_atom_proofTq P hP t k cls Tm (Gate.CNOT sgn RL.flag) hws4.2.2.1
    (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl) hsC
  have hA1 : Tm ⊆ Tm ∪ sf16r2_catSet k.lay := Set.subset_union_left
  have hQsc : ∀ q ∈ Tm ∪ sf16r2_catSet k.lay, q ∉ hs4.mulWorkspace.zExt.active.qubits := hnA
  have hPrM : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) mul :=
    AFP12.sf_pres_seq (AFP12.sf_pres_QFT _ hQsc) (AFP12.sf_pres_seq (AFP12.sf_pres_macro _ _ _)
      (AFP12.sf_pres_adj (AFP12.sf_pres_QFT _ hQsc)))
  have hPrD : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) diff := by
    refine AFP12.sf_pres_of_write (by simp [hdiff, cmpLtNWDifference, Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [hdiff, cmpLtNWDifference, Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false,
      false_or, or_false] at hw
    rcases hw with hw | hw
    · exact hnA q hq hw
    · exact hnA q hq hw
  have hPrC : AFP12.sf_Pres qs (Tm ∪ sf16r2_catSet k.lay) (Gate.CNOT sgn RL.flag) := by
    refine AFP12.sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hw
    exact hnFA q hq hw
  have hTrM : AFP12.sf_Tr qs (ofTreeShaved P t) Tm mul (AF.fullBoardAF 1 mul) hws4.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws4.1) :=
    AFP12T.sf_Tr_qpq hP hs4.mulWorkspace.zExt (AFP12.sf_pres_QFT hs4.mulWorkspace.zExt (fun q hq => hnA q (Or.inl hq)))
      ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) hs4.mulWorkspace hxS hzS hws4.1
  have hTrD : AFP12.sf_Tr qs (ofTreeShaved P t) Tm diff (AF.fullBoardAF 1 diff) hws4.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws4.2.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _) _
  have hTrC : AFP12.sf_Tr qs (ofTreeShaved P t) Tm (Gate.CNOT sgn RL.flag) (AF.fullBoardAF 1 (Gate.CNOT sgn RL.flag))
      hws4.2.2.1 (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws4.2.2.1) :=
    AFP12T.sf_Tr_fba_fix rfl _
  have hfD := hfootOf diff (fun q hq => hsuppAll q (Or.inr (Or.inl hq)))
  have hfM := hfootOf mul (fun q hq => hsuppAll q (Or.inl hq))
  have hfC := hfootOf (Gate.CNOT sgn RL.flag) (fun q hq => hsuppAll q (Or.inr (Or.inr hq)))
  have hDa : sf16r2_KTrATq qs P t k 1 cls Tm (†diff) hws4.2.2.2.1 0 :=
    sf16r2_KTrA_adjTq P hP t k 1 cls Tm Tm diff hws4.2.1 0 hD hfD
      (sf_adj_invTq t P hP hA1 diff hws4.2.1 hPrD hTrD)
  have hMa : sf16r2_KTrATq qs P t k 1 cls Tm (†mul) hws4.2.2.2.2 (sf_budgetTq P t k 1 cls mul hws4.1) :=
    sf16r2_KTrA_adjTq P hP t k 1 cls Tm Tm mul hws4.1 _ hM hfM
      (sf_adj_invTq t P hP hA1 mul hws4.1 hPrM hTrM)
  have hTrDa : AFP12.sf_Tr qs (ofTreeShaved P t) Tm (†diff) (AF.fullBoardAF 1 (†diff)) hws4.2.2.2.1
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws4.2.2.2.1) :=
    AFP12T.sf_Tr_fba_adj hP hws4.2.2.2.1 (sf_pres_mono' hA1 hPrD) hTrD
  have hm3 : macroArgs? (†diff ;; †mul) = none := sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hX3 := sf16r2_KTrA_seqTq P hP t k 1 cls Tm Tm (†diff) (†mul) hws4.2.2.2 hm3 0 _ hDa hMa hfD
    (sf_seq2_invTq t P hP hA1 (†diff) (†mul) hws4.2.2.2 hTrDa (AFP12.sf_pres_adj hPrD))
  have hm2 : macroArgs? (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; cases h)
  have hX2 := sf16r2_KTrA_seqTq P hP t k 1 cls Tm Tm (Gate.CNOT sgn RL.flag) (†diff ;; †mul) hws4.2.2 hm2 0 _ hC hX3 hfC
    (sf_seq2_invTq t P hP hA1 (Gate.CNOT sgn RL.flag) (†diff ;; †mul) hws4.2.2 hTrC hPrC)
  have hm1 : macroArgs? (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul))) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; rw [hdiff] at h; unfold cmpLtNWDifference at h; cases h)
  have hX1 := sf16r2_KTrA_seqTq P hP t k 1 cls Tm Tm diff (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)) hws4.2 hm1 0 _ hD hX2 hfD
    (sf_seq2_invTq t P hP hA1 diff _ hws4.2 hTrD hPrD)
  have hm0 : macroArgs? (mul ;; (diff ;; (Gate.CNOT sgn RL.flag ;; (†diff ;; †mul)))) = none :=
    sf_macroArgs_seq_none _ _ (by intro r n h; rw [hmul] at h; unfold fastConstMulInto at h; cases h)
  have hX0 := sf16r2_KTrA_seqTq P hP t k 1 cls Tm Tm mul _ hws4 hm0 _ _ hM hX1 hfM
    (sf_seq2_invTq t P hP hA1 mul _ hws4 hTrM hPrM)
  have hb0 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws4 hm0).1
  have hb1 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws4.2 hm1).1
  have hb2 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws4.2.2 hm2).1
  have hb3 := (sf16r2_budget_seq_adjTq P t k 1 cls _ _ hws4.2.2.2 hm3).1
  refine sf16r2_KTrA_monoTq P t k 1 cls Tm T0 hTmT0 _ hws4 _ _ le_rfl ?_
  rw [hb0, hb1, hb2, hb3]
  convert hX0 using 1
  have e1 : sf_budgetTq P t k 1 cls (†diff) hws4.2.2.2.1 = 0 := hbD
  have e2 : sf_budgetTq P t k 1 cls (†mul) hws4.2.2.2.2 = sf_budgetTq P t k 1 cls mul hws4.1 := rfl
  rw [e1, e2, hbD, hbC]

end sf_step4b

theorem sf_step234Tq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) :
    sf_step234_corrStmtTq t := by
  intro qs _ _ _ P hP σ p hσ RL N hw hs4 T T0 hT hT0 F2 F4 hW hsent hws2 hws3 hws4
  have hown := hw.2.2
  have hdl : ∀ q ∈ (RL.data.grow 1).active.qubits, q < layoutTop RL := fun q hq => by
    have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    refine sf_layoutTop_gt RL q (Or.inr (Or.inl ?_))
    rcases this with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  obtain ⟨hS', hcar2, htI2, hcarW, -⟩ := sf_T2_facts_gen σ p RL T hT _ hdl (AFP12.sf_S'_notin_grow hown)
  refine ⟨?_, sf_step3_KTq t P σ p RL T N _ _ _ hws3, ?_⟩
  · exact sf_qpq_instTq t hmacro hqft P hP σ p hσ RL _ hw.step2Workspace T {q | q ∈ T ∧ q ∉ (RL.data.grow 1).active.qubits} (fun q hq => hq.1)
      (fun q hq => by
        rcases hq with hq | hq | hq | hq
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hq))))
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_right _ (by exact hq)))))
        · exact hdl q hq
        · exact sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_right _
            (List.mem_of_mem_drop (by exact hq))))))
      hsent (fun q hq h => h.2 hq)
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      hW.2.2.1 (fun q hq => hS' q (Or.inl (by exact hq))) hcar2 htI2
      (sf_F_shrinkTq _ _ _ _ _ _ F2 hcarW) hws2
  · exact sf_step4_KTq t hmacro hqft P hP σ p hσ RL N hw hs4 T0 hT0 F4 hW hsent hws4


theorem sf_step15Tq (hmacro : sf16r2_KTrA_macro_StmtTq) (hqft : sf16r2_KTrA_qft_StmtTq) :
    sf_step15_corrStmtTq t := by
  intro qs _ _ _ P hP σ p hσ RL c N ctrl k5 hw hcy hcw hcg T hT F1 F5 hW hsent hctrl hws1 hws5
  have hown := hw.2.2
  obtain ⟨hS', hcar2, htI2, hcarW⟩ := sf_T2_facts σ p RL T hT hown
  set T2 : Set ℕ := {q | q ∈ T ∧ q ∉ RL.work.active.qubits} with hT2def
  have hsub : T2 ⊆ T := fun q hq => hq.1
  have hzT : ∀ q ∈ RL.work.active.qubits, q ∉ T2 := fun q hq h => h.2 hq
  have hres : ∀ q ∈ RL.work.reserve.qubits, q ∈ T2 := fun q hq => hS' q (Or.inr hq)
  have hWw : regSize RL.work.active < bigMstar := hW.2.2.2.1
  have hcatz := sf_cat_not_work σ p RL
  refine ⟨?_, ?_⟩
  · exact (sf_hcq_instTq t hmacro hqft P hP σ p hσ RL ctrl ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ))
      hw.step1Workspace T T2 hsub rfl rfl
      (fun q hq => by
        rcases hq with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_of_mem_drop hq))
      hctrl hzT hcy hcw
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      hWw hsent hres hcar2 htI2 (sf_F_shrinkTq _ _ _ _ _ _ F1 hcarW) hws1).1
  · have hinner := sf_hcq_instTq t hmacro hqft P hP σ p hσ RL ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
      hw.step5Workspace T2 T2 (fun q hq => hq) rfl rfl
      (fun q hq => by
        rcases hq with hq | hq
        · have : q ∈ RL.data.active.qubits ∨ q ∈ (RL.data.reserve.take 1).qubits := by
            simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
          rcases this with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_of_mem_take h)
        · exact List.mem_append_right _ (List.mem_of_mem_drop hq))
      hctrl hzT hcg hcw
      (fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq)))
      (fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq)))
      hWw hsent hres hcar2 htI2 (sf_F_shrinkTq _ _ _ _ _ _ F5 hcarW) hws5
    obtain ⟨hK, hfoot⟩ := hinner
    have hxS' : ∀ q ∈ (hw.step5Workspace.xExt.newBits 1).qubits, q ∈ T2 :=
      fun q hq => hS' q (Or.inl (List.mem_of_mem_take hq))
    have hzS' : ∀ q ∈ (hw.step5Workspace.zExt.newBits 1).qubits, q ∈ T2 :=
      fun q hq => hS' q (Or.inr (List.mem_of_mem_take hq))
    have hPr : ∀ A : Set ℕ, (∀ q ∈ A, q ∉ RL.work.active.qubits) →
        AFP12.sf_Pres qs A (H_reg RL.work.active ;; (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
          (RL.data.grow 1).active RL.work.active hw.step5Workspace ;; IQFT hw.step5Workspace.zExt)) := by
      intro A hA
      exact AFP12.sf_pres_seq (AFP12.sf_pres_Hreg hA) (AFP12.sf_pres_seq (AFP12.sf_pres_cmacro _ _ _ _)
        (AFP12.sf_pres_IQFT _ hA))
    have hA2 : ∀ q ∈ T2, q ∉ RL.work.active.qubits := fun q hq => hq.2
    have hA3 : ∀ q ∈ T2 ∪ sf16r2_catSet (j5Run σ p RL).lay, q ∉ RL.work.active.qubits := by
      rintro q (hq | hq)
      · exact hq.2
      · exact hcatz q hq
    refine sf16r2_KTrA_adjTq P hP t (j5Run σ p RL) 1 (j5Classifier RL) T T2
      (H_reg RL.work.active ;; (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
          (RL.data.grow 1).active RL.work.active hw.step5Workspace ;; IQFT hw.step5Workspace.zExt))
      hws5 _ hK hfoot ?_
    intro w hCl hWc
    have hCl2 : AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet (j5Run σ p RL).lay) w :=
      AFP12.sf_cl_mono (fun b hb q hq => hb q (by
        rcases hq with hq | hq
        · exact Or.inl hq.1
        · exact Or.inr hq)) hCl
    have hCl3 : AFP12.sf_Cl qs T2 w :=
      AFP12.sf_cl_mono (fun b hb q hq => hb q (Or.inl hq)) hCl2
    have hTr := AFP12T.sf_Tr_hcq (qs := qs) hP RL.work.active (AFP12.sf_pres_Hreg hA2) ctrl
      ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) hw.step5Workspace hcg hcw hxS' hzS' hws5
    have hTrA := AFP12T.sf_Tr_fba_adj hP hws5 (hPr T2 hA2) hTr
    obtain ⟨_, e2⟩ := sf_printed_evalTq t P hP (G := Gate.adj (H_reg RL.work.active ;;
      (Gate.CPhaseProdUsing ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (RL.data.grow 1).active RL.work.active
        hw.step5Workspace ;; IQFT hw.step5Workspace.zExt))) hws5 hTrA w hCl3 hWc
    rw [e2]
    exact ⟨AFP12.sf_pres_cl (AFP12.sf_pres_adj (hPr _ hA3)) hCl2, hWc⟩



section hop
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open AFP12 in
theorem sf_hopTq {P : ShorLoweringPolicy} (hP : P.Admissible) {S0 A : Set ℕ} (hA : S0 ⊆ A) {G : Gate}
    {hws : (ofTreeShaved P t).GateWorkspaceOK G}
    (hTr : sf_Tr qs (ofTreeShaved P t) S0 G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws))
    (hPres : sf_Pres qs A G) {w : qs.State} (hCl : sf_Cl qs A w)
    (hc : (ofTreeShaved P t).GateWorkspaceCleanState qs G hws w) :
    LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) w = qs.eval G w ∧
    LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws) w = qs.eval G w ∧
    sf_Cl qs A (qs.eval G w) := by
  obtain ⟨c', e⟩ := hTr w (sf_cl_mono (fun _b hb q hq => hb q (hA hq)) hCl) hc
  refine ⟨?_, lowerGate_correctness qs (ofTreeShaved P t) hP G hws w hc, sf_pres_cl hPres hCl⟩
  unfold sf_printedTq
  rw [lowerGate_correctness qs (ofTreeShaved P t) hP _ _ w c', e]

end hop

section chain
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_core_chainTq (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofTreeShaved P t).GateWorkspaceCleanState qs (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws w) :
    ∃ w1 w2 w3 w4 w5 : qs.State,
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step2 N RL.data RL.work hw) hws.2.1 w1 ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.2.2.1 w2 ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.2.2.1 w3 ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2.2.2 w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step1 c N ctrl RL.data RL.work hw) hws.1) w = w1 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step2 N RL.data RL.work hw) hws.2.1) w1 = w2 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.2.2.1) w2 = w3 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.2.2.1) w3 = w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2.2.2) w4 = w5 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w1 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w2 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w3 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w4 ∧
      sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w5 ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws.2.2 w2 := by
  have hws' : (ofTreeShaved P t).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hcl' : (ofTreeShaved P t).GateWorkspaceCleanState qs
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' w := hcl
  obtain ⟨c1, c2, hR⟩ := hcl'
  have hR' := hR
  obtain ⟨c3, c4, c5⟩ := hR
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps c N ctrl (step5Constant c N) RL.data RL.work RL.scratch RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) W :=
    fun W hW => sf_disjA RL N hw hs4 hlay lay hcc htI W hW
  have p1 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step1 c N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n1 (dA _ ws1)
  have p2 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step2 N RL.data RL.work hw) :=
    sf_pres_of_write n2 (dA _ ws2)
  have p5 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n5 (dA _ ws5)
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  -- step 1, 2
  obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step1 (qs := qs) P t hP hw hcy hcw _) p1 hCl c1
  rw [l1] at c2
  obtain ⟨e2, l2, cl2⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step2 (qs := qs) P t hP hw _) p2 cl1 c2
  rw [l1, l2] at c3 hR'
  have p3 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step3 N (RL.data.grow 1) RL.scratch RL.flag) := sf_pres_of_write n3 (dA _ ws3)
  obtain ⟨e3, l3, cl3⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step3 (qs := qs) P t _) p3 cl2 c3
  rw [l1, l2, l3] at c4
  have hSA0 : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl hq)))
  have p4 : sf_Pres qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) := sf_pres_of_write n4 (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4)
  have cl3' : sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))) :=
    sf_cl_mono (fun _b hb q hq => hb q (by rcases hq with h | h
                                           · exact Or.inl (Or.inl h)
                                           · exact Or.inr h)) cl3
  obtain ⟨e4, l4, cl4'⟩ := sf_hopTq t hP hSA0 (AFP12T.sf_Tr_step4 (qs := qs) P t hP hs4 _) p4 cl3' c4
  rw [l1, l2, l3, l4] at c5
  -- host restoration
  have hres := sf16r2_host_restoreTq t (qs := qs) P hP c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4 hl hc
    ({q | q ∈ lay.car.qubits} ∪ {lay.tIdle} ∪ {q | q ∈ RL.x.reserve.qubits} ∪ sf16r2_catSet lay)
    (fun q hq => by
      have hq' : q ∈ sf_S0 RL lay ∪ sf16r2_catSet lay := by
        rcases hq with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact ⟨fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ (fun q hq => by
              have := ws3 q hq; tauto)) hq' h,
        fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4) hq' h⟩)
    hws.2.2.1 hws.2.2.2.1 (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w))
    (sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) cl2) c3 (by rw [e3]; exact c4)
  rw [e3, e4] at hres
  have cl4 : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) (qs.eval (step2 N RL.data RL.work hw) (qs.eval (step1 c N ctrl RL.data RL.work hw) w)))) :=
    sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hres
  obtain ⟨e5, l5, cl5⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step5 (qs := qs) P t hP hw _ hcw hcg _) p5 cl4 c5
  exact ⟨_, _, _, _, _, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR'⟩

set_option maxHeartbeats 1000000 in
open AFP12 in
theorem sf_rest_chainTq (P : ShorLoweringPolicy) (hP : P.Admissible) (RL : Reference.ReferenceShorLayout)
    (c N ctrl : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hl : ModMulCoreLayout RL.data RL.work RL.flag ctrl) (hc : ctrl ∉ RL.scratch.ownedQubits)
    (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag) (lay : KLayout)
    (hcc : ∀ q ∈ lay.cat.qubits ++ lay.car.qubits, layoutTop RL ≤ q) (htI : layoutTop RL ≤ lay.tIdle)
    (hws : (ofTreeShaved P t).GateWorkspaceOK ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))
    (w : qs.State) (hCl : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w)
    (hcl : (ofTreeShaved P t).GateWorkspaceCleanState qs ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws w) :
    ∃ w3 w4 w5 : qs.State,
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.1 w3 ∧
      (ofTreeShaved P t).GateWorkspaceCleanState qs (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2 w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step3 N (RL.data.grow 1) RL.scratch RL.flag) hws.1) w = w3 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws.2.1) w3 = w4 ∧
      LowerGateClass.evalL (qs := qs) (sf_printedTq t P (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws.2.2) w4 = w5 ∧
      sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) w3 ∧ sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w4 ∧ sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) w5 := by
  obtain ⟨c3, c4, c5⟩ := hcl
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := sf_w_steps c N ctrl (step5Constant c N) RL.data RL.work RL.scratch RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) W :=
    fun W hW => sf_disjA RL N hw hs4 hlay lay hcc htI W hW
  have p5 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) :=
    sf_pres_of_write n5 (dA _ ws5)
  have hSA : sf_S RL.data RL.work RL.scratch ⊆ ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have p3 : sf_Pres qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (step3 N (RL.data.grow 1) RL.scratch RL.flag) := sf_pres_of_write n3 (dA _ ws3)
  obtain ⟨e3, l3, cl3⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step3 (qs := qs) P t _) p3 hCl c3
  rw [l3] at c4
  have hSA0 : sf_S RL.data RL.work RL.scratch ⊆ (sf_S0 RL lay ∪ sf16r2_catSet lay) :=
    fun q hq => Or.inl (Or.inl (Or.inl (Or.inl hq)))
  have p4 : sf_Pres qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) := sf_pres_of_write n4 (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4)
  have cl3' : sf_Cl qs (sf_S0 RL lay ∪ sf16r2_catSet lay) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) w) :=
    sf_cl_mono (fun _b hb q hq => hb q (by rcases hq with h | h
                                           · exact Or.inl (Or.inl h)
                                           · exact Or.inr h)) cl3
  obtain ⟨e4, l4, cl4'⟩ := sf_hopTq t hP hSA0 (AFP12T.sf_Tr_step4 (qs := qs) P t hP hs4 _) p4 cl3' c4
  rw [l3, l4] at c5
  have hres := sf16r2_host_restoreTq t (qs := qs) P hP c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4 hl hc
    ({q | q ∈ lay.car.qubits} ∪ {lay.tIdle} ∪ {q | q ∈ RL.x.reserve.qubits} ∪ sf16r2_catSet lay)
    (fun q hq => by
      have hq' : q ∈ sf_S0 RL lay ∪ sf16r2_catSet lay := by
        rcases hq with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact ⟨fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ (fun q hq => by
              have := ws3 q hq; tauto)) hq' h,
        fun h => Set.disjoint_left.mp (sf_disjA0 RL N hw hs4 hlay lay hcc htI _ ws4) hq' h⟩)
    hws.1 hws.2.1 w
    (sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hCl) c3 (by rw [e3]; exact c4)
  rw [e3, e4] at hres
  have cl4 : sf_Cl qs ((sf_S0 RL lay ∪ sf_Shost RL) ∪ sf16r2_catSet lay) (qs.eval (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (qs.eval (step3 N (RL.data.grow 1) RL.scratch RL.flag) w)) :=
    sf_cl_mono (fun _b hb q hq => hb q (by
        simp only [sf_S0, sf_Shost, sf16r2_catSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hq ⊢
        tauto)) hres
  obtain ⟨e5, l5, cl5⟩ := sf_hopTq t hP hSA (AFP12T.sf_Tr_step5 (qs := qs) P t hP hw _ hcw hcg _) p5 cl4 c5
  exact ⟨_, _, _, c4, c5, e3, e4, e5, cl3', cl4, cl5⟩

end chain

theorem sf_printed_foot_subTq (P : ShorLoweringPolicy) (G : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK G) :
    ∀ q ∈ (sf_printedTq t P G hws).lowFootprint, q ∈ G.qubitSupport := fun _ hq =>
  sf16r2_fba_support G (sf_N7_printed_footprintTq t P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hws) (Finset.mem_coe.2 hq))

theorem sf_step3_budgetTq {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (RL : Reference.ReferenceShorLayout)
    (T : Set ℕ) (N : ℕ) (data scratch : ExtReg) (flag : ℕ)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (step3 N data scratch flag))
    (hsent : ∀ q ∈ (step3 N data scratch flag).qubitSupport, q ≠ sentinel) :
    sf_budgetTq P t k 1 (j5Classifier RL) (step3 N data scratch flag) hws = 0 := by
  have a1 := sf16r2_KTrA_atom_proofTq (qs := qs) P hP t k (j5Classifier RL) T (Gate.CmpGeConst N data scratch flag)
    hws.1 (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
    (fun h => hsent sentinel (Or.inl (sf_printed_foot_subTq t P _ hws.1 sentinel h)) rfl)
  have a2 := sf16r2_KTrA_atom_proofTq (qs := qs) P hP t k (j5Classifier RL) T (Gate.CSubConst N data scratch flag)
    hws.2 (by intro U V h; cases h) (by intro U h; cases h) (by intro r h; cases h) (fun _ _ _ => rfl)
    (fun h => hsent sentinel (Or.inr (sf_printed_foot_subTq t P _ hws.2 sentinel h)) rfl)
  have hm : macroArgs? (Gate.CmpGeConst N data scratch flag ;; Gate.CSubConst N data scratch flag) = none :=
    sf_macro_none _ _ (by intro r n h; cases h)
  have := (sf16r2_budget_seq_adjTq P t k 1 (j5Classifier RL) _ _ hws hm).1
  show sf_budgetTq P t k 1 (j5Classifier RL) (Gate.CmpGeConst N data scratch flag ;; Gate.CSubConst N data scratch flag) hws = 0
  rw [this, a1.2, a2.2, add_zero]

theorem sf_sitefacts_T0Tq (RL : Reference.ReferenceShorLayout) (k : KRun) (T T0 : Set ℕ) (x z : Reg)
    (h : sf16r2_SiteFactsTq RL k T none x z) (ht : k.lay.tIdle ∈ T0) (hcar : ∀ q ∈ k.lay.car.qubits, q ∈ T0) :
    sf16r2_SiteFactsTq RL k T0 none x z := fun s f hs hf => by
  obtain ⟨a, b, c, d, e1, e2, e3⟩ := h s f hs hf
  exact ⟨a, b, c, d, by simpa [sf16r2_tc] using ht, hcar, e3⟩

theorem sf_coreTq (h15 : sf_step15_corrStmtTq t) (h234 : sf_step234_corrStmtTq t) :
    sf_core_corrStmtTq t := by
  intro qs _ _ _ P hP σ p hσ RL c N ctrl hw hs4 hl hc hcy hcw hcg hscr hW hlay hctrl hsent hws
  have hws' : (ofTreeShaved P t).GateWorkspaceOK
      ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) := hws
  have hT0' : (sf_S0 RL (j5Run σ p RL).lay) ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) := Set.subset_union_left
  have hHs : {q | q ∈ RL.scratch.active.qubits} ⊆ (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) := Set.subset_union_right
  have hF1 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) RL.data.active RL.work.active
  have hF5 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) (RL.data.grow 1).active RL.work.active
  have hF2 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
    (fun c' h => by cases h) RL.work.active (RL.data.grow 1).active
  have hF4 := sf_sitefacts_T0Tq RL (j5Run σ p RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) _ _
    (sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) hT0' hHs none
      (fun c' h => by cases h) RL.work.active RL.scratch.active)
    (Or.inl (Or.inr rfl)) (fun q hq => Or.inl (Or.inl (Or.inr hq)))
  obtain ⟨a1, a5⟩ := h15 (qs := qs) P hP σ p hσ RL c N ctrl (step5Constant c N) hw hcy hcw hcg (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) subset_rfl hF1 hF5
    hW hsent hctrl hws'.1 hws'.2.2.2.2
  obtain ⟨a2, a3, a4⟩ := h234 (qs := qs) P hP σ p hσ RL N hw hs4 (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) subset_rfl subset_rfl hF2 hF4 hW hsent
    hws'.2.1 hws'.2.2.1 hws'.2.2.2.1
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hlt := sf_core_supp_lt RL c N ctrl hw hs4 hctrl
  have hcatfoot : ∀ g : Gate, (∀ q ∈ g.qubitSupport, q ∈ (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport) →
      ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ g.qubitSupport := fun g hg q hq h => by
    have h1 := hlt q (hg q h)
    have h2 := hcc q (List.mem_append_left _ hq)
    omega
  have hsub : ∀ q, (q ∈ (step1 c N ctrl RL.data RL.work hw).qubitSupport ∨ q ∈ (step2 N RL.data RL.work hw).qubitSupport ∨ q ∈ (step3 N (RL.data.grow 1) RL.scratch RL.flag).qubitSupport ∨
      q ∈ (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4).qubitSupport ∨ q ∈ (step5 (step5Constant c N) N ctrl RL.data RL.work hw).qubitSupport) → q ∈ (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4).qubitSupport := fun q h => by
    simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]
    tauto
  have hb3 := sf_step3_budgetTq (qs := qs) P hP t (j5Run σ p RL) RL (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) N (RL.data.grow 1) RL.scratch RL.flag hws'.2.2.1
    (fun q hq h => by have := hlt q (hsub q (Or.inr (Or.inr (Or.inl hq)))); have := hsent; subst h; omega)
  have hm : ∀ G1 G2 : Gate, (∀ r n, G1 ≠ Gate.zeroExtend r n) → macroArgs? (G1 ;; G2) = none :=
    sf_macro_none
  have hne1 : ∀ r n, (step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step1 at h; cases h
  have hne2 : ∀ r n, (step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by intro r n h; unfold step2 at h; cases h
  have hne3 : ∀ r n, (step3 N (RL.data.grow 1) RL.scratch RL.flag) ≠ Gate.zeroExtend r n := by intro r n h; unfold step3 at h; cases h
  have hne4 : ∀ r n, (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ≠ Gate.zeroExtend r n := by intro r n h; unfold step4 cmpLtNW at h; cases h
  have hrest := sf16r2_KTrA_seq3Tq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (step3 N (RL.data.grow 1) RL.scratch RL.flag) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2
    (hm _ _ hne3) (hm _ _ hne4) 0 _ _ a3 a4 a5
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inl hq)))))
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inr (Or.inr (Or.inl hq))))))
    (fun w hCl hW' => by
      obtain ⟨w3, w4, w5, c4, c5, e3, e4, e5, cl3, cl4, cl5⟩ :=
        sf_rest_chainTq t P hP RL c N ctrl hw hs4 hl hc hcw hcg hlay (j5Run σ p RL).lay hcc htI hws'.2.2 w hCl hW'
      rw [e3]; exact ⟨cl3, c4⟩)
    (fun w hCl hW' => by
      obtain ⟨w3, w4, w5, c4, c5, e3, e4, e5, cl3, cl4, cl5⟩ :=
        sf_rest_chainTq t P hP RL c N ctrl hw hs4 hl hc hcw hcg hlay (j5Run σ p RL).lay hcc htI hws'.2.2 w hCl hW'
      rw [e3, e4]; exact ⟨cl4, c5⟩)
  have hall := sf16r2_KTrA_seq3Tq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) (step1 c N ctrl RL.data RL.work hw) (step2 N RL.data RL.work hw) ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws'
    (hm _ _ hne1) (hm _ _ hne2) _ _ _ a1 a2 hrest
    (hcatfoot _ (fun q hq => hsub q (Or.inl hq)))
    (hcatfoot _ (fun q hq => hsub q (Or.inr (Or.inl hq))))
    (fun w hCl hW' => by
      obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
        sf_core_chainTq t P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI hws w hCl hW'
      rw [e1]; exact ⟨cl1, c2⟩)
    (fun w hCl hW' => by
      obtain ⟨w1, w2, w3, w4, w5, c2, c3, c4, c5, e1, e2, e3, e4, e5, cl1, cl2, cl3, cl4, cl5, hR⟩ :=
        sf_core_chainTq t P hP RL c N ctrl hw hs4 hl hc hcy hcw hcg hlay (j5Run σ p RL).lay hcc htI hws w hCl hW'
      rw [e1, e2]; exact ⟨cl2, hR⟩)
  have hbud : sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4) hws =
      sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) hws'.1 + sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) hws'.2.1 +
        (0 + sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) hws'.2.2.2.1 + sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step1 c N ctrl RL.data RL.work hw) ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw)))) hws'
      (hm _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step2 N RL.data RL.work hw) ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))) hws'.2
      (hm _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step3 N (RL.data.grow 1) RL.scratch RL.flag) ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw)) hws'.2.2
      (hm _ _ hne3)).1
    have e4 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) (step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) (step5 (step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2
      (hm _ _ hne4)).1
    show sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) ((step1 c N ctrl RL.data RL.work hw) ;; ((step2 N RL.data RL.work hw) ;; ((step3 N (RL.data.grow 1) RL.scratch RL.flag) ;; ((step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) ;; (step5 (step5Constant c N) N ctrl RL.data RL.work hw))))) hws' = _
    rw [e1, e2, e3, e4, hb3]
    ring
  rw [hbud]
  exact hall

section hopcore
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end hopcore

section gatehelp
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end gatehelp

section gatemain
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem sf_Hreg_KTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier) (W : Reg)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (H_reg W)) :
    lowerGateK P t (ofTreeShaved P t) k 1 cls (H_reg W) hws = sf_printedTq t P (H_reg W) hws := by
  have key : ∀ (l : List ℕ) (acc : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK
      (l.foldl (fun acc q => Gate.H q ;; acc) acc)),
      (∀ hws', lowerGateK P t (ofTreeShaved P t) k 1 cls acc hws' = sf_printedTq t P acc hws') →
      lowerGateK P t (ofTreeShaved P t) k 1 cls (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws =
        sf_printedTq t P (l.foldl (fun acc q => Gate.H q ;; acc) acc) hws := by
    intro l
    induction l with
    | nil => intro acc hws h; exact h hws
    | cons q l ih =>
      intro acc hws h
      refine ih (Gate.H q ;; acc) hws (fun hws' => ?_)
      have hm := sf_macro_none (Gate.H q) acc (by intro r n h; cases h)
      rw [sf16r2_lowerGateK_seqTq P t k 1 cls _ _ hws' hm, sf16r2_printed_seqTq t P _ _ hws' hm, h hws'.2]
      rfl
  exact key (regQubits W) Gate.id hws (fun hws' => rfl)

theorem sf_Hreg_zeroTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (cls : Classifier) (T : Set ℕ)
    (W : Reg) (hws : (ofTreeShaved P t).GateWorkspaceOK (H_reg W)) (hs : ∀ q ∈ W.qubits, q ≠ sentinel) :
    sf16r2_KTrATq qs P t k 1 cls T (H_reg W) hws 0 ∧ sf_budgetTq P t k 1 cls (H_reg W) hws = 0 := by
  refine ⟨sf16r2_KTrA_of_eqTq P t k 1 cls T _ hws (sf_Hreg_KTq P t k cls W hws), ?_⟩
  unfold sf_budgetTq
  rw [sf_Hreg_KTq P t (k.withMode .ledger) cls W hws, sf16r2_ledger_eq_zero]
  · simp [epsOf]
  · intro h
    exact hs sentinel (Readout.H_reg_qubitSupport W (sf_printed_foot_subTq t P _ hws sentinel h)) rfl

theorem sf_initY1_zeroTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (hcl : ∀ a b c, cls.prod a b c = none) (T : Set ℕ)
    (W : Reg) (hws : (ofTreeShaved P t).GateWorkspaceOK (initY1 W)) (hs : ∀ q ∈ W.qubits, q ≠ sentinel) :
    sf16r2_KTrATq qs P t k 1 cls T (initY1 W) hws 0 ∧ sf_budgetTq P t k 1 cls (initY1 W) hws = 0 := by
  have hq : ∀ G : Gate, initY1 W = G → (∀ r : Reg, ∀ n : ℕ, True) → True := fun _ _ _ => trivial
  generalize hG : initY1 W = G at hws ⊢
  have hGs : G = Gate.id ∨ ∃ q, G = Gate.X q ∧ q ∈ W.qubits := by
    rw [← hG]; unfold initY1
    cases hqq : W.qubits with
    | nil => exact Or.inl rfl
    | cons q l => exact Or.inr ⟨q, rfl, List.mem_cons_self ..⟩
  rcases hGs with rfl | ⟨q, rfl, hqW⟩
  · exact sf16r2_KTrA_atom_proofTq (qs := qs) P hP t k cls T _ hws (by intro U V h; cases h) (by intro U h; cases h)
      (by intro r h; cases h) hcl (fun h => by simpa [Gate.qubitSupport] using sf_printed_foot_subTq t P _ hws sentinel h)
  · exact sf16r2_KTrA_atom_proofTq (qs := qs) P hP t k cls T _ hws (by intro U V h; cases h) (by intro U h; cases h)
      (by intro r h; cases h) hcl (fun h => by
        have := sf_printed_foot_subTq t P _ hws sentinel h
        simp only [Gate.qubitSupport, Set.mem_singleton_iff] at this
        exact hs q hqW this.symm)

end gatemain


end Shor.AF.SF16


-- ===== KickJ5N3.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

theorem sf_n3_measureCount_lowerMKTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) g) :
    (lowerMK P t (ofTreeShaved P t) k rho cls g hws).measureCount = g.numMeas := by
  induction g with
  | unitary u => rfl
  | seq a b iha ihb =>
    exact congrArg₂ (· + ·) (iha hws.1) (ihb hws.2)
  | measureReset q => rfl
  | ffPhase q j => rfl

theorem sf_n3_measureCount_lowerM_mapUnitaryTq (P : ShorLoweringPolicy) (g : MGate)
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g)) :
    ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g) hws').measureCount = g.numMeas :=
  sf_n3_measureCount_mapUnitary_aux _ _ g hws'

theorem sf_n3_runState_norm_oneTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) :
    ‖runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))‖ = 1 := by
  have hfit : LayoutFits (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hcl0 : AFP12.sf_Cl qs (sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay)
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
  have hrun : runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5TreeSemiclassicalRunQ P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  rw [hrun]
  change ‖sf16r2_Att qs (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay
    (qs.ket (RegEncoding.zero (Basis := qs.Basis)))‖ = 1
  rw [sf16r2_Att_norm _ _ _ hfit _ hcl0]
  exact ket_norm_one qs _

theorem sf_n3_j5SemiclassicalGate_numMeasTq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (ReferenceAF.j5SemiclassicalGate P inst m).numMeas =
      regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active := by
  unfold ReferenceAF.j5SemiclassicalGate
  exact Readout.numMeas_orderFindingSemiclassical _ _ _ _ _ _ _ _ _ _

theorem sf_n3_semi_cat_cleanTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams)
    (_hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) :
    ∀ r, AFP12.sf_Cl qs (sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay)
      ((ReferenceAF.j5SemiclassicalGate P inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) r) := by
  have hge : ∀ q ∈ sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) ≤ q := by
    intro q hq
    exact sf_N7_layout_semiclassicalTq t P σ p inst m Gate.id (fun q hq => by simp [Gate.qubitSupport] at hq) q
      (List.mem_append_left _ hq)
  have hinit : ∀ r, AFP12.sf_Cl qs (sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hS : ∀ q ∈ sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay,
      q ∉ semiclassicalQubits
        (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).flag := by
    intro q hq h
    have h1 := hge q hq
    have h2 : q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m) := by
      refine sf_layoutTop_gt _ q ?_
      rcases h with h | h | h | h | h
      · left
        have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst m
        subst h
        exact List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self ..)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    omega
  intro r
  exact sf_n3_MPres_semiclassical (qs := qs) _ _ _ hS _ hinit r

theorem sf_n3_semi_printed_successTq : sf16r2_semi_printed_success_StmtTq t := by
  intro qs _ _ _ _ P hP σ p hσ m T hT inst hK
  have hfit : LayoutFits (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_Att qs (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_Att qs (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hsupp : ∀ q ∈ (j5TreeSemiclassicalRunQ P t σ p inst m).lay.cat.qubits,
      q ∉ (ReferenceAF.j5TreeSemiclassical P t inst m).lowSupport := by
    intro q hq hq'
    have h1 := sf16r2_semiclassical_supportTq t P inst m q hq'
    have h2 := sf_N7_layout_semiclassicalTq t P σ p inst m Gate.id
      (fun q hq => by simp [Gate.qubitSupport] at hq) q (List.mem_append_left _ hq)
    omega
  have hcomm := sf16r2_Att_comm_M_proof (qs := qs) (sf_catForm σ) p
    (j5TreeSemiclassicalRunQ P t σ p inst m).lay (ReferenceAF.j5TreeSemiclassical P t inst m) hsupp
    (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))
  have htr := AFP12T.sf_semiclassical_transport (qs := qs) P t hP inst m
  have hcl := sf_n3_semi_cat_cleanTq t (qs := qs) P hP σ p hσ inst m hK
  have hprob : ∀ rec, recordProb
      ((ReferenceAF.j5TreeSemiclassical P t inst m).eval
        (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) rec =
      recordProb ((ReferenceAF.j5TreeSemiclassical P t inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) rec := by
    intro rec
    rw [hinit, hcomm]
    unfold recordProb
    rw [sf16r2_Att_norm _ _ _ hfit _ (by rw [htr]; exact hcl rec)]
  rw [Readout.probability_of_success_M_congr _ _ _ _ _ hprob]
  exact AFP12T.sf_thm_semiclassical P t hP qs m T hT inst

noncomputable def sf_n3_MKTrAsTq (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) (T : Set ℕ)
    (g : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) g)
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g)) (b : ℝ) : Prop :=
  ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r)) →
    MWorkspaceCleanState qs (ofTreeShaved P t) g hws ψ → ∀ n : ℕ,
      Readout.l2 (n + g.numMeas)
          ((lowerMK P t (ofTreeShaved P t) k rho cls g hws).eval (fun r => sf16r2_AttK qs k (ψ r)) -
            ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g) hws').eval
              (fun r => sf16r2_AttK qs k (ψ r))) ≤ b * Readout.l2 n ψ


theorem sf_n3_MKTrAs_seq_coreTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (hKb : ∀ (ψ : MState qs) (n : ℕ),
      Readout.l2 (n + b.numMeas) ((lowerMK P t (ofTreeShaved P t) k rho cls b hws.2).eval ψ) = Readout.l2 n ψ)
    (hPa : ∀ (ψ : MState qs) (n : ℕ),
      Readout.l2 (n + a.numMeas)
        (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ) = Readout.l2 n ψ)
    (_ha : sf_n3_MKTrAsTq qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf_n3_MKTrAsTq qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofTreeShaved P t) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofTreeShaved P t) b hws.2
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))) :
    sf_n3_MKTrAsTq qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb) := by
  intro ψ hcl hwcs n
  have hwa : MWorkspaceCleanState qs (ofTreeShaved P t) a hws.1 ψ := hwcs.1
  obtain ⟨hcl2, hwb⟩ := _hT2 ψ hcl hwcs
  set Ka := lowerMK P t (ofTreeShaved P t) k rho cls a hws.1 with hKa
  set Kb := lowerMK P t (ofTreeShaved P t) k rho cls b hws.2 with hKb'
  set Pa := (ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa' with hPa'
  set Pb := (ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b) hwb' with hPb'
  set x : MState qs := fun r => sf16r2_AttK qs k (ψ r) with hx
  have hcomm : Pa.eval x = fun r => sf16r2_AttK qs k (Pa.eval ψ r) :=
    sf16r2_Att_comm_M_proof (sf_catForm k.σ) k.p k.lay Pa _hfoot ψ
  have hgoal : (lowerMK P t (ofTreeShaved P t) k rho cls (MGate.seq a b) hws).eval x -
      ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)) hws').eval x =
      Kb.eval (Ka.eval x - Pa.eval x) + (Kb.eval (Pa.eval x) - Pb.eval (Pa.eval x)) := by
    show Kb.eval (Ka.eval x) - Pb.eval (Pa.eval x) = _
    rw [sf_n3_MLowGate_eval_sub]
    abel
  have hn : n + (MGate.seq a b).numMeas = (n + a.numMeas) + b.numMeas := by
    show n + (a.numMeas + b.numMeas) = _
    rw [add_assoc]
  show Readout.l2 (n + (MGate.seq a b).numMeas) (_ - _) ≤ _
  rw [hgoal, hn]
  refine (Readout.l2_add_le _ _ _).trans ?_
  have e1 : Readout.l2 (n + a.numMeas + b.numMeas) (Kb.eval (Ka.eval x - Pa.eval x)) ≤ ba * Readout.l2 n ψ := by
    rw [hKb _ _]
    exact _ha ψ hcl hwa n
  have e2 : Readout.l2 (n + a.numMeas + b.numMeas) (Kb.eval (Pa.eval x) - Pb.eval (Pa.eval x)) ≤
      bb * Readout.l2 n ψ := by
    rw [hcomm]
    have := _hb (Pa.eval ψ) hcl2 hwb (n + a.numMeas)
    rwa [hPa ψ n] at this
  linarith

theorem sf_n3_MKTrAs_unitaryTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (g : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK g)
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary g))) (b : ℝ)
    (_h : sf16r2_KTrATq qs P t k rho cls T g hws b) :
    sf_n3_MKTrAsTq qs P t k rho cls T (MGate.unitary g) hws hws' b := by
  intro ψ hcl hwcs n
  refine Readout.l2_le_of_branch_le n _ _ b (fun r _ => ?_)
  exact _h (ψ r) (hcl r) (hwcs r)

theorem sf_n3_MKTrAs_measTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T : Set ℕ) (q j : ℕ)
    (hw1 : MWorkspaceOK (ofTreeShaved P t) (MGate.measureReset q))
    (hw1' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q)))
    (hw2 : MWorkspaceOK (ofTreeShaved P t) (MGate.ffPhase q j))
    (hw2' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j)))
    (_hq : q ∉ T) (_hqc : q ∉ sf16r2_catSet k.lay) :
    sf_n3_MKTrAsTq qs P t k rho cls T (MGate.measureReset q) hw1 hw1' 0 ∧
    sf_n3_MKTrAsTq qs P t k rho cls T (MGate.ffPhase q j) hw2 hw2' 0 := by
  have hz : ∀ (k : ℕ), Readout.l2 k (0 : MState qs) = 0 := by
    intro k
    have h0 := Readout.l2_le_of_branch_le (qs := qs) k 0 0 0 (fun r _ => by simp)
    linarith [Readout.l2_nonneg (qs := qs) k 0]
  refine ⟨fun ψ _ _ n => ?_, fun ψ _ _ n => ?_⟩
  · have h : (lowerMK P t (ofTreeShaved P t) k rho cls (MGate.measureReset q) hw1).eval
          (fun r => sf16r2_AttK qs k (ψ r)) -
        ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q)) hw1').eval
          (fun r => sf16r2_AttK qs k (ψ r)) = 0 := sub_self _
    rw [h, hz]
    simp
  · have h : (lowerMK P t (ofTreeShaved P t) k rho cls (MGate.ffPhase q j) hw2).eval
          (fun r => sf16r2_AttK qs k (ψ r)) -
        ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j)) hw2').eval
          (fun r => sf16r2_AttK qs k (ψ r)) = 0 := sub_self _
    rw [h, hz]
    simp

theorem sf_n3_MKTrAs_seqTq {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (a b : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b)) (ba bb : ℝ)
    (_ha : sf_n3_MKTrAsTq qs P t k rho cls T1 a hws.1 hwa' ba) (_hb : sf_n3_MKTrAsTq qs P t k rho cls T2 b hws.2 hwb' bb)
    (_hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').lowSupport)
    (_hT2 : ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs (ofTreeShaved P t) (MGate.seq a b) hws ψ →
        (∀ r, AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay)
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ r)) ∧
        MWorkspaceCleanState qs (ofTreeShaved P t) b hws.2
          (((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa').eval ψ))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b))) :
    sf_n3_MKTrAsTq qs P t k rho cls T1 (MGate.seq a b) hws hws' (ba + bb) := by
  have hP' : (ofTreeShaved P t).policy.Admissible := _hP
  refine sf_n3_MKTrAs_seq_coreTq P t k rho cls T1 T2 a b hws hwa' hwb' ba bb ?_ ?_ _ha _hb _hfoot _hT2 hws'
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      (lowerMK P t (ofTreeShaved P t) k rho cls b hws.2) ψ n
    rwa [sf_n3_measureCount_lowerMKTq] at this
  · intro ψ n
    have := sf_n3_l2_MLowGate_eval (qs := qs) hP'
      ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hwa') ψ n
    rwa [sf_n3_measureCount_lowerM_mapUnitaryTq t] at this

end SF16
end AF
end Shor


-- ===== KickJ5Final.lean =====

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

theorem sf16r2_KTrA_macro_of_leafTq (h_leaf : sf16r2_leaf_site_error_StmtTq) : sf16r2_KTrA_macro_StmtTq := by
  intro qs _ _ _ P hP t k cls hmode T G hws ctrl phi x z hG s hs f hf hfit hw hph hap hS htF
  have e : ∀ k' : KRun, lowerGateK P t (ofTreeShaved P t) k' 1 cls G hws =
      siteS P t (ofTreeShaved P t) k' 1 s ctrl phi x z := by
    intro k'
    cases G with
    | seq U V => simp only [lowerGateK, hG, hs]
    | _ => simp [macroArgs?] at hG
  have hb : sf_budgetTq P t k 1 cls G hws =
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p (sf16r2_tc k ctrl)) 1 ctrl phi x z) : ℚ) : ℝ) := by
    unfold sf_budgetTq
    rw [e (k.withMode .ledger)]
    exact sf_N15_ledger_siteTq P t k 1 s f hf ctrl phi x z _ rfl
  intro w hw' _
  rw [e k, sf_N9_printed_siteTq t P hP ctrl phi x z G hG hws, hb]
  exact h_leaf P hP t k hmode htF s f hf ctrl phi x z hfit hw (sf16r2_tc k ctrl) rfl hph hap T hS w hw'

end SF16

open SF16 KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

end AF
end Shor


-- ===== KickJ5Q.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ### N1, N2, N3, N4: plan bookkeeping -/

section N4

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- N4a. Cleanliness of the workspace after the right QFT and after the middle product (printed states). -/
theorem sf_qk_N4aTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (r' xW zW : Reg)
    (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW) (hl : 2 ≤ regSize r') (w : qs.State)
    (hc : QFTWorkspaceCleanState qs xW zW w) :
    QFTWorkspaceCleanState qs xW zW
      (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w) ∧
    QFTWorkspaceCleanState qs xW zW
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w)) := by
  have hphaseStatic : (ofTreeShaved P t).WorkspaceOK ((h.phaseWorkspace hl).xExt.grow 1)
      ((h.phaseWorkspace hl).zExt.grow 1) := by
    exact h.signedWorkspaceOKOf hl
  have hright := qftPlan_ready_and_clean_explicit qs (ofTreeShaved P t) _hP (rightReg r') xW zW w
    (h.right hl) hc
  have hphase := phaseProdUsingPlan_ready_and_clean qs (ofTreeShaved P t) _hP (qftPhi (regSize r'))
    (h.phaseWorkspace hl) rfl rfl
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w)
    hphaseStatic hright.2
  have heval1 : LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w :=
    evalL_lowerQFTPlan_offers (qs := qs) _hP
      (plan := (ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl)) (ψ := w) hright.1
  have heval2 := evalL_lowerGateRec_correct_offers qs _hP
    ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w) hphase.1
  exact ⟨hright.2, hphase.2⟩

/-- N4c. `S`-cleanliness is preserved by the printed right QFT and the middle product, when `S` avoids `r'`. -/
theorem sf_qk_N4cTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (r' xW zW : Reg)
    (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW) (hl : 2 ≤ regSize r') (w : qs.State)
    (hc : QFTWorkspaceCleanState qs xW zW w) (U : Set ℕ) (hU : ∀ q ∈ U, q ∉ r'.qubits)
    (hw : AFP12.sf_Cl qs U w) :
    AFP12.sf_Cl qs U
      (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w) ∧
    AFP12.sf_Cl qs U
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w)) := by
  have hphaseStatic : (ofTreeShaved P t).WorkspaceOK ((h.phaseWorkspace hl).xExt.grow 1)
      ((h.phaseWorkspace hl).zExt.grow 1) := by
    exact h.signedWorkspaceOKOf hl
  have hright := qftPlan_ready_and_clean_explicit qs (ofTreeShaved P t) _hP (rightReg r') xW zW w
    (h.right hl) hc
  have hphase := phaseProdUsingPlan_ready_and_clean qs (ofTreeShaved P t) _hP (qftPhi (regSize r'))
    (h.phaseWorkspace hl) rfl rfl
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w)
    hphaseStatic hright.2
  have heval1 : LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w :=
    evalL_lowerQFTPlan_offers (qs := qs) _hP
      (plan := (ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl)) (ψ := w) hright.1
  have heval2 := evalL_lowerGateRec_correct_offers qs _hP
    ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w) hphase.1
  have hw1 : AFP12.sf_Cl qs U (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hl))) w) := by
    rw [heval1]
    exact AFP12.sf_pres_cl (AFP12.sf_pres_QFT (qs := qs) (ExtReg.ofReg (rightReg r'))
      (fun q hq hq' => hU q hq (Shor.AF7aH.rightReg_sub r' q hq'))) hw
  refine ⟨hw1, ?_⟩
  refine (congrArg (AFP12.sf_Cl qs U) heval2).mpr ?_
  exact AFP12.sf_pres_cl (AFP12.sf_pres_macro (qs := qs) U (qftPhi (regSize r'))
    (h.phaseWorkspace hl)) hw1

/-- N4e. Footprint of the printed plan lies in `r' ∪ xW ∪ zW`. -/
theorem sf_qk_N4eTq (P : ShorLoweringPolicy) (r' xW zW : Reg) (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW) :
    ∀ p ∈ (lowerQFTPlan ((ofTreeShaved P t).qftPlan r' xW zW h)).lowFootprint,
      p ∈ r'.qubits ∨ p ∈ xW.qubits ∨ p ∈ zW.qubits := by
  exact sf_qftPlan_foot (ofTreeShaved P t) (ofTreeShavedFacts P t).footprint (regSize r') r' xW zW h le_rfl

end N4

/-! ### N8, N6: the twiddle leaf -/

/-! ### Stage 3: frame — a stream not naming `p` is blind to the bit at `p` -/

/-! ### Stage 4: the run without a clean transient -/

/-! ### Stage 5: the diagonal action without `bit tc b = false` and without `tc ∉ cat ∪ car` -/

/-! ### Stage 6: N8 -/

theorem sf_twiddle_leaf_error_noTTq
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (_hmode : k.mode = .gadget) (s : KScope) (f : Form) (_hf : k.σ s = some f) (phi : Angle)
    (X Z : ExtReg) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hw : B2uWidthsOK f X.width Z.width)
    (_hph : ProdHyps (f.config k.p k.lay.tIdle) none X Z)
    (_hap : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) → q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits)
    (S : Set ℕ) (_hS : k.lay.tIdle ∈ S ∧ (∀ q ∈ k.lay.car.qubits, q ∈ S) ∧ ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ S)
    (w : qs.State) (_hw' : AFP12.sf_Cl qs (S ∪ sf16r2_catSet k.lay) w) :
    ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofTreeShaved P t) k s phi X Z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
      Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ) * ‖w‖ := by
  have hP := _hP; have hmode := _hmode; have hf := _hf; have hfit := _hfit; have hw := _hw
  have hph := _hph; have hap0 := _hap; have hS := _hS; have hw' := _hw'
  have hreal : k.real f = f.realisation k.p k.lay := by
    cases f <;> simp [KRun.real, Form.realisation, hmode]
  have hprod : prodS P t (ofTreeShaved P t) k s phi X Z =
      opsLow (f.realisation k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) := by
    simp [prodS, hf, lowerPhaseProductK, hreal]
  rw [hprod]
  have hod : ExtReg.OwnedDisjoint X Z := hph.1
  obtain ⟨-, hScar, hSres⟩ := hS
  have hnc : ∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∉ k.lay.cat.qubits := fun q hq => (hap0 q hq).1
  have hresO : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)
  have hAtt : sf16r2_AttK qs k = sf16r2_Att qs (sf_catForm k.σ) k.p k.lay := rfl
  rw [hAtt]
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := by simpa [sf_relabel] using hfit
    have hall : allowance .b3 k.p (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z) = 0 := by
      simp [allowance]
    rw [hall]
    suffices h : sf_evalLin (qs := qs)
        (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) =
        sf_evalLin (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z)
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) by
      change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
      rw [h]; simp
    refine sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay
      {q | q ∈ k.lay.car.qubits ∨ q ∈ X.reserve.qubits ++ Z.reserve.qubits} S ?_ ?_ ?_ w hw'
    · rintro q (h | h)
      · exact hScar q h
      · exact hSres q h
    · rintro q (h | h)
      · have := hfit3.2.1
        rw [Disjoint, List.disjoint_left] at this
        exact fun hc => this hc h
      · exact hnc q (hresO q h)
    · intro b hb
      obtain ⟨α, hα, hcd⟩ := sf_qk_diag_none qs P t .b3 k.p k.lay k.lay.tIdle phi X Z b hP hfit3
        (fun h => by cases h) hph hap0 (fun q hq => hb q (Or.inl hq))
      have hc0 : circDist α (prodPhase none phi X Z b) = 0 := by
        have h1 := AF11.SF.sf_circDist_nonneg α (prodPhase none phi X Z b)
        have h2 : circDist α (prodPhase none phi X Z b) ≤ 0 := by simpa [allowance] using hcd
        exact le_antisymm h2 h1
      have h6 := sf_N6_printed_prod_diagTq t (qs := qs) P hP .b3 k.p k.lay phi X Z b hod hnc
        (fun q hq => hb q (Or.inr hq))
      change LowerGateClass.evalL (qs := qs) _ (qs.ket b) = LowerGateClass.evalL (qs := qs) _ (qs.ket b)
      have hα' : LowerGateClass.evalL (qs := qs)
          (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (qs.ket b) = _ := hα
      have h6' : LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z)
          (qs.ket b) = _ := h6
      rw [hα', h6', sf_N4_eq_of_circDist_zero α _ hc0]
  · obtain hcases := sf_form_cases k.σ s f hf hb3
    obtain ⟨hcfg, hreal', hall⟩ := sf_N8_relabel_same k.σ k.p k.lay k.lay.tIdle f
      (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z)
    have hfc : LayoutFits (sf_catForm k.σ) k.p k.lay ∧
        ∀ b, catState qs (sf_catForm k.σ) k.p k.lay b = catState qs (sf_relabel k.σ f) k.p k.lay b := by
      rcases hcases with ⟨h1, m, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]; rfl⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]⟩
    obtain ⟨hfitcf, hcs⟩ := hfc
    have hw2 : B2uWidthsOK (sf_relabel k.σ f) X.width Z.width := by
      cases f with
      | b3 => exact absurd rfl hb3
      | b2r m => intro h; simp [sf_relabel] at h
      | b2u => intro _; exact hw rfl
    change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
    refine sf_diag_error_Att (sf_catForm k.σ) k.p k.lay hfitcf _ _ S
      (Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ))
      ?_ w hw'
    intro b hbS hbc
    obtain ⟨α, hα, hcd⟩ := sf_qk_diag_none qs P t (sf_relabel k.σ f) k.p k.lay k.lay.tIdle phi X Z b hP hfit
      hw2 (by rw [hcfg]; exact hph) hap0 (fun q hq => hbS q (hScar q hq))
    rw [hcfg] at hα hcd
    rw [hreal'] at hα
    rw [hall] at hcd
    have h6 := sf_N6_printed_prod_diagTq t (qs := qs) P hP (sf_catForm k.σ) k.p k.lay phi X Z b hod hnc
      (fun q hq => hbS q (hSres q hq))
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I),
      Complex.exp (((Angle.toReal (prodPhase none phi X Z b) : ℝ) : ℂ) * Complex.I), ?_, h6, ?_⟩
    · change LowerGateClass.evalL (qs := qs) _ _ = _
      rw [hcs b]; exact hα
    · refine (sf_N4_chord α _).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcd) Real.pi_pos.le




theorem sf_qk_N6Tq
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (hmode : k.mode = .gadget)
    (s : KScope) (f : Form) (hf : k.σ s = some f) (hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (T : Set ℕ) (r : ExtReg)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (phi : Angle) (X Z : ExtReg) (hL : sf_qk_LeafSide r X Z)
    (w : qs.State) (hw : AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w) :
    ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofTreeShaved P t) k s phi X Z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
      epsOf k.p (ledgerUnits (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s phi X Z)) * ‖w‖ := by
  obtain ⟨hOD, hOwn, hRes, hWx, hWz⟩ := hL
  have hap : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) →
      q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits := by
    intro q hq
    have := hApart q (hOwn q hq)
    exact ⟨this.1, this.2.1⟩
  have hne : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) → q ≠ k.lay.tIdle := fun q hq =>
    (hApart q (hOwn q hq)).2.2
  have hph : ProdHyps (f.config k.p k.lay.tIdle) none X Z := by
    have h1 : (f.config k.p k.lay.tIdle).t ∉ X.ownedQubits := fun hm => hne _ (Or.inl hm) rfl
    have h2 : (f.config k.p k.lay.tIdle).t ∉ Z.ownedQubits := fun hm => hne _ (Or.inr hm) rfl
    exact ⟨hOD, (fun c hc => nomatch hc), h1, h2⟩
  have hbound := sf_twiddle_leaf_error_noTTq (qs := qs) P hP t k hmode s f hf phi X Z hfit
    (fun _ => ⟨hWx, hWz⟩) hph hap T
    ⟨hS.2.2, hS.2.1, fun q hq => hS.1 q (hRes q hq)⟩ w hw
  rw [sf_N7_ledger_prodSTq P t k s f hf phi X Z]
  exact hbound

/-! ### N5: the plan invariant -/

/-- N5. Plan induction: on the explicit `qftPlan`, the kicked and printed plans agree up to the ledger budget. The leaf
bound is the hypothesis `hleaf` (supplied by N6). -/
theorem sf_qk_N5Tq
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (_hmode : k.mode = .gadget)
    (s : KScope) (f : Form) (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (T : Set ℕ) (r : ExtReg) (hSize : regSize r.active < bigMstar)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (hr : ∀ q ∈ r.active.qubits, q ∉ T)
    (hleaf : ∀ (phi : Angle) (X Z : ExtReg), sf_qk_LeafSide r X Z → ∀ w : qs.State,
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofTreeShaved P t) k s phi X Z) (sf16r2_AttK qs k w) -
          LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
        epsOf k.p (ledgerUnits (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s phi X Z)) * ‖w‖) :
    ∀ (n : ℕ) (r' xW zW : Reg) (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW), regSize r' ≤ n →
      regSize r' ≤ regSize r.active →
      (∀ q ∈ r'.qubits, q ∈ r.active.qubits) → (∀ q ∈ xW.qubits ++ zW.qubits, q ∈ r.reserve.qubits) →
      ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w → QFTWorkspaceCleanState qs xW zW w →
        ‖LowerGateClass.evalL (qs := qs)
              (lowerQFTPlanK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
                ((ofTreeShaved P t).qftPlan r' xW zW h)) (sf16r2_AttK qs k w) -
            LowerGateClass.evalL (qs := qs) (lowerQFTPlan ((ofTreeShaved P t).qftPlan r' xW zW h))
              (sf16r2_AttK qs k w)‖ ≤
          epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s)
            (prodC P t (ofTreeShaved P t) (k.withMode .ledger) s) ((ofTreeShaved P t).qftPlan r' xW zW h))) * ‖w‖ := by
  have small : ∀ (r' xW zW : Reg) (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW), regSize r' ≤ 1 →
      ∀ hS hC, lowerQFTPlanK hS hC ((ofTreeShaved P t).qftPlan r' xW zW h) =
        lowerQFTPlan ((ofTreeShaved P t).qftPlan r' xW zW h) := by
    intro r' xW zW h hs hS hC
    by_cases hz : regSize r' = 0
    · rw [PhaseProductLowerer.qftPlan]; simp only [hz, ↓reduceDIte]; rfl
    · have h1 : regSize r' = 1 := by omega
      rw [PhaseProductLowerer.qftPlan]; simp only [h1, ↓reduceDIte]; rfl
  have smallCase : ∀ (r' xW zW : Reg) (h : (ofTreeShaved P t).QFTWorkspaceOK r' xW zW), regSize r' ≤ 1 →
      ∀ w : qs.State,
        ‖LowerGateClass.evalL (qs := qs)
              (lowerQFTPlanK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
                ((ofTreeShaved P t).qftPlan r' xW zW h)) (sf16r2_AttK qs k w) -
            LowerGateClass.evalL (qs := qs) (lowerQFTPlan ((ofTreeShaved P t).qftPlan r' xW zW h))
              (sf16r2_AttK qs k w)‖ ≤
          epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s)
            (prodC P t (ofTreeShaved P t) (k.withMode .ledger) s) ((ofTreeShaved P t).qftPlan r' xW zW h))) * ‖w‖ := by
    intro r' xW zW h hs w
    rw [small r' xW zW h hs, sub_self, norm_zero, sf_qk_N2a _ _ _ r' xW zW h hs, sf_qk_N2d, zero_mul]
  intro n
  induction n with
  | zero =>
    intro r' xW zW h hn hsz hsub hW w hCl hclean
    exact smallCase r' xW zW h (by omega) w
  | succ n ih =>
    intro r' xW zW h hn hsz hsub hW w hCl hclean
    by_cases hs1 : regSize r' ≤ 1
    · exact smallCase r' xW zW h hs1 w
    have hlarge : 2 ≤ regSize r' := by omega
    have hzero : ¬ regSize r' = 0 := by omega
    have hone : ¬ regSize r' = 1 := by omega
    have hplP : lowerQFTPlan ((ofTreeShaved P t).qftPlan r' xW zW h)
        = (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge)) ;;
            lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) ;;
            lowerQFTPlan ((ofTreeShaved P t).qftPlan (leftReg r') xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r' (regSize r' / 2)) := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hplK : ∀ hS hC, lowerQFTPlanK hS hC ((ofTreeShaved P t).qftPlan r' xW zW h)
        = (lowerQFTPlanK hS hC ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge)) ;;
            lowerGateRecK hS hC ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) ;;
            lowerQFTPlanK hS hC ((ofTreeShaved P t).qftPlan (leftReg r') xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r' (regSize r' / 2)) := by
      intro hS hC
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hfoot := sf_qk_N4eTq t P r' xW zW h
    have hown : ∀ p, p ∈ (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))).lowFootprint ∨
        p ∈ (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))).lowFootprint →
        p ∈ r.ownedQubits := by
      intro p hp
      have h1 := hfoot p (by
        rw [hplP]; simp only [LowGate.lowFootprint, Finset.mem_union]; tauto)
      rcases h1 with h1 | h1 | h1
      · exact List.mem_append_left _ (hsub p h1)
      · exact List.mem_append_right _ (hW p (List.mem_append_left _ h1))
      · exact List.mem_append_right _ (hW p (List.mem_append_right _ h1))
    have hg1 : ∀ q ∈ k.lay.cat.qubits,
        q ∉ (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))).lowFootprint :=
      fun q hq hp => (hApart q (hown q (Or.inl hp))).1 hq
    have hg2 : ∀ q ∈ k.lay.cat.qubits,
        q ∉ (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))).lowFootprint :=
      fun q hq hp => (hApart q (hown q (Or.inr hp))).1 hq
    obtain ⟨hc1, hc2⟩ := sf_qk_N4aTq t P hP r' xW zW h hlarge w hclean
    have hU : ∀ q ∈ T ∪ sf16r2_catSet k.lay, q ∉ r'.qubits := by
      intro q hq hq'
      rcases hq with hq | hq
      · exact hr q (hsub q hq') hq
      · exact (hApart q (List.mem_append_left _ (hsub q hq'))).1 hq
    obtain ⟨hCl1, hCl2⟩ := sf_qk_N4cTq t P hP r' xW zW h hlarge w hclean _ hU hCl
    have hprint : ∀ ψ : qs.State, LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))) ψ =
        LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerSignedPhaseProd (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1)) ψ := by
      intro ψ
      unfold PhaseProductLowerer.phaseProdUsingPlan
      have hrec : lowerGateRec ((ofTreeShaved P t).plan (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1)) =
          (ofTreeShaved P t).lowerSignedPhaseProd (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1) := rfl
      simp only [lowerGateRec, hrec, LowerGateClass.evalL_seq,
        LowerGateClass.evalL_zeroExtend_id, LowerGateClass.evalL_zeroDealloc_id]
    have hyb : ∀ (G H : LowGate) (K1 P1 : qs.State → qs.State) (ψ : qs.State),
        ‖LowerGateClass.evalL (qs := qs) G (K1 ψ) - LowerGateClass.evalL (qs := qs) H (P1 ψ)‖ ≤
          ‖K1 ψ - P1 ψ‖ + ‖LowerGateClass.evalL (qs := qs) G (P1 ψ) - LowerGateClass.evalL (qs := qs) H (P1 ψ)‖ :=
      fun G H K1 P1 ψ => sf_hybrid_seq (sf_evalLin G) (LowerGateClass.evalL (qs := qs) H)
        (fun a => sf_N1_norm G a) K1 P1 ψ
    have hL3 := sf_qk_N3 (ofTreeShaved P t) r r' xW zW h hlarge hsz hSize hsub hW
    have e2 := hleaf (qftPhi (regSize r')) _ _ hL3
    -- IH
    have ih1 := ih (rightReg r') xW zW (h.right hlarge) (by rw [regSize_rightReg]; omega)
      (by rw [regSize_rightReg]; omega) (fun p hp => hsub p (List.mem_of_mem_drop hp)) hW w hCl hclean
    have hn1 : ‖LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))) w‖ = ‖w‖ :=
      sf_N1_norm _ _
    have hn2 := sf_N1_norm (qs := qs)
        (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))) w)
    have ih2 := ih (leftReg r') xW zW (h.left hlarge) (by rw [regSize_leftReg]; omega)
      (by rw [regSize_leftReg]; omega) (fun p hp => hsub p (List.mem_of_mem_take hp)) hW _ hCl2 hc2
    rw [sf_qk_N2b _ _ _ r' xW zW h hlarge, sf_qk_N2c, sf_qk_N2c, add_mul, add_mul]
    rw [hplK, hplP]
    simp only [LowerGateClass.evalL_seq]
    have e2' := e2 (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))) w) hCl1
    have e2'' : ‖LowerGateClass.evalL (qs := qs)
          (lowerGateRecK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
            ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
          (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))) w)) -
        LowerGateClass.evalL (qs := qs)
          (lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
          (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge))) w))‖ ≤
        epsOf k.p (ledgerUnits (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1))) * ‖w‖ := by
      rw [sf_qk_N1b, hprint, ← hn1]; exact e2'
    set A := sf16r2_AttK qs k w with hAdef
    set PR := lowerQFTPlan ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge)) with hPR
    set PPh := lowerGateRec ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))
      with hPPh
    set KR := lowerQFTPlanK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
      ((ofTreeShaved P t).qftPlan (rightReg r') xW zW (h.right hlarge)) with hKR
    set KPh := lowerGateRecK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
      ((ofTreeShaved P t).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) with hKPh
    set KLf := lowerQFTPlanK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
      ((ofTreeShaved P t).qftPlan (leftReg r') xW zW (h.left hlarge)) with hKLf
    set PLf := lowerQFTPlan ((ofTreeShaved P t).qftPlan (leftReg r') xW zW (h.left hlarge)) with hPLf
    set RR := LowGate.RadixReverse r' (regSize r' / 2) with hRR
    have hA1 : LowerGateClass.evalL (qs := qs) PR A =
        sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PR w) :=
      sf16r2_Att_comm (qs := qs) (sf_catForm k.σ) k.p k.lay PR hg1 w
    have hA2 : LowerGateClass.evalL (qs := qs) PPh (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PR w)) =
        sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PPh (LowerGateClass.evalL (qs := qs) PR w)) :=
      sf16r2_Att_comm (qs := qs) (sf_catForm k.σ) k.p k.lay PPh hg2 _
    have s1 := hyb RR RR (fun x => LowerGateClass.evalL (qs := qs) KLf (LowerGateClass.evalL (qs := qs) KPh
      (LowerGateClass.evalL (qs := qs) KR x)))
      (fun x => LowerGateClass.evalL (qs := qs) PLf (LowerGateClass.evalL (qs := qs) PPh
      (LowerGateClass.evalL (qs := qs) PR x))) A
    have s2 := hyb KLf PLf (fun x => LowerGateClass.evalL (qs := qs) KPh (LowerGateClass.evalL (qs := qs) KR x))
      (fun x => LowerGateClass.evalL (qs := qs) PPh (LowerGateClass.evalL (qs := qs) PR x)) A
    have s3 := hyb KPh PPh (LowerGateClass.evalL (qs := qs) KR) (LowerGateClass.evalL (qs := qs) PR) A
    simp only [sub_self, norm_zero, add_zero] at s1
    rw [← hA1] at e2''
    rw [hn2, hn1, ← hA2, ← hA1] at ih2
    linarith

/-! ### N7 and the main theorem -/

/-- N7 (assembly): the claim from N5 and N6. -/
theorem sf_qk_mainTq : sf16r2_KTrA_qft_StmtTq := by
  intro qs _ _ _ P hP t k cls hmode T r hws s hs f hf hfit hSize hApart hS hr w hw hW
  have hX : ∀ q ∈ ((ofTreeShaved P t).qftXWork r).qubits, q ∈ r.reserve.qubits := by
    intro q hq
    simp only [PhaseProductLowerer.qftXWork, qftXWorkOf, Reg.take] at hq ⊢
    exact List.mem_of_mem_take hq
  have hZ : ∀ q ∈ ((ofTreeShaved P t).qftZWork r).qubits, q ∈ r.reserve.qubits := by
    intro q hq
    simp only [PhaseProductLowerer.qftZWork, qftZWorkOf, Reg.take, Reg.drop] at hq ⊢
    exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hN5 := sf_qk_N5Tq (qs := qs) P hP t k hmode s f hf hfit T r hSize hApart hS hr
    (fun phi X Z hL w' hw' => sf_qk_N6Tq P hP t k hmode s f hf hfit T r hApart hS phi X Z hL w' hw')
    (regSize r.active) r.active ((ofTreeShaved P t).qftXWork r) ((ofTreeShaved P t).qftZWork r)
    hws.explicitWorkspace le_rfl le_rfl (fun q hq => hq)
    (fun q hq => (List.mem_append.mp hq).elim (hX q) (hZ q)) w hw hW
  have e : ∀ md : KMode, lowerGateK P t (ofTreeShaved P t) (k.withMode md) 1 cls (Gate.QFT r) hws =
      lowerQFTPlanK (prodS P t (ofTreeShaved P t) (k.withMode md) s)
        (prodC P t (ofTreeShaved P t) (k.withMode md) s) ((ofTreeShaved P t).reserveQftPlan r hws) := by
    intro md
    simp only [lowerGateK, hs, lowerQFTK, KRun.withMode, hf]
  have e0 : lowerGateK P t (ofTreeShaved P t) k 1 cls (Gate.QFT r) hws =
      lowerQFTPlanK (prodS P t (ofTreeShaved P t) k s) (prodC P t (ofTreeShaved P t) k s)
        ((ofTreeShaved P t).reserveQftPlan r hws) := by
    have := e k.mode
    simpa [KRun.withMode] using this
  have hb : sf_budgetTq P t k 1 cls (Gate.QFT r) hws =
      epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofTreeShaved P t) (k.withMode .ledger) s)
        (prodC P t (ofTreeShaved P t) (k.withMode .ledger) s) ((ofTreeShaved P t).reserveQftPlan r hws))) := by
    unfold sf_budgetTq
    rw [e .ledger]
  have hp : sf_printedTq t P (Gate.QFT r) hws = lowerQFTPlan ((ofTreeShaved P t).reserveQftPlan r hws) := rfl
  rw [e0, hb, hp]
  exact hN5

end Shor.AF.SF16


-- ===== KickJ5M.lean =====

namespace Shor.AF.SF16

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

section m16
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

/-- The ledger budget of a measured gate: `epsOf` of the ledger units of the ledger-mode kicked circuit
(the `MGate` analogue of `sf_budgetTq`). -/
noncomputable abbrev sf_m16_budgetMTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) g) : ℝ :=
  epsOf k.p (ledgerUnitsM (lowerMK P t (ofTreeShaved P t) (k.withMode .ledger) rho cls g hws))

/-- **N1 (budget additivity).** `budgetM` of `seq` is the sum, of `unitary g` is `sf_budgetTq g`, of
`measureReset`/`ffPhase` is `0`. Use: unfold `lowerMK`/`ledgerUnitsM`, `epsOf` is linear in the units
(cf. `sf16r2_budget_seq_adjTq`, `sf_n3_*` measureCount lemmas). -/
theorem sf_m16_budgetM_seqTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (a b : MGate) (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b)) :
    sf_m16_budgetMTq P t k rho cls (MGate.seq a b) hws =
      sf_m16_budgetMTq P t k rho cls a hws.1 + sf_m16_budgetMTq P t k rho cls b hws.2 := by
  unfold sf_m16_budgetMTq
  show epsOf k.p (ledgerUnitsM (MLowGate.seq _ _)) = _
  simp only [ledgerUnitsM, epsOf]
  push_cast
  ring

theorem sf_m16_budgetM_unitaryTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (g : Gate) (hws : (ofTreeShaved P t).GateWorkspaceOK g) :
    sf_m16_budgetMTq P t k rho cls (MGate.unitary g) hws = sf_budgetTq P t k rho cls g hws := by
  rfl

theorem sf_m16_budgetM_measTq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (q j : ℕ) (hw1 : MWorkspaceOK (ofTreeShaved P t) (MGate.measureReset q))
    (hw2 : MWorkspaceOK (ofTreeShaved P t) (MGate.ffPhase q j)) :
    sf_m16_budgetMTq P t k rho cls (MGate.measureReset q) hw1 = 0 ∧
    sf_m16_budgetMTq P t k rho cls (MGate.ffPhase q j) hw2 = 0 := by
  constructor <;> simp [sf_m16_budgetMTq, lowerMK, ledgerUnitsM, epsOf]

omit [MeasureClass qs] in
/-- **N2 (H atom).** `H c` has zero kick error and zero budget when `c ≠ sentinel`. Use: `lowerGateK` of an
atom is the printed circuit (`sf16r2_KTrA_atom_proofTq`, `sf16r2_KTrA_of_eqTq`, `sf16r2_ledger_eq_zero`,
`sf_printed_foot_subTq t`; pattern of `sf_Hreg_zeroTq`). -/
theorem sf_m16_H_atomTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c : ℕ) (hc : c ≠ sentinel)
    (hws : (ofTreeShaved P t).GateWorkspaceOK (Gate.H c)) :
    sf16r2_KTrATq qs P t k 1 cls T (Gate.H c) hws 0 ∧ sf_budgetTq P t k 1 cls (Gate.H c) hws = 0 := by
  have e : ∀ k' : KRun, lowerGateK P t (ofTreeShaved P t) k' 1 cls (Gate.H c) hws =
      sf_printedTq t P (Gate.H c) hws := fun k' => rfl
  refine ⟨sf16r2_KTrA_of_eqTq P t k 1 cls T _ hws (e k), ?_⟩
  unfold sf_budgetTq
  rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero]
  · simp [epsOf]
  · intro h
    have := sf_printed_foot_subTq t P _ hws sentinel h
    simp only [Gate.qubitSupport, Set.mem_singleton_iff] at this
    exact hc this.symm

omit [MeasureClass qs] in
/-! ### helpers for N4 -/

/-- Agreement of the lowering of the mapped (printed) program with the lowering of the program, and
`S`-cleanliness of the result, on `S`-clean states with clean workspace. -/
noncomputable def sf_m16_h_AgreeTq (P : ShorLoweringPolicy) (S : Set ℕ) (a : MGate)
    (hws : MWorkspaceOK (ofTreeShaved P t) a)
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a)) : Prop :=
  ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs S (ψ r)) → MWorkspaceCleanState qs (ofTreeShaved P t) a hws ψ →
    ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hws').eval ψ =
        ((ofTreeShaved P t).lowerM a hws).eval ψ ∧
      ∀ r, AFP12.sf_Cl qs S (((ofTreeShaved P t).lowerM a hws).eval ψ r)

theorem sf_m16_h_agree_seqTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (S : Set ℕ) (a b : MGate)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ha : sf_m16_h_AgreeTq t (qs := qs) P S a hws.1 hws'.1) (hb : sf_m16_h_AgreeTq t (qs := qs) P S b hws.2 hws'.2) :
    sf_m16_h_AgreeTq t (qs := qs) P S (MGate.seq a b) hws hws' := by
  intro ψ hψ hc
  obtain ⟨e1, c1⟩ := ha ψ hψ hc.1
  obtain ⟨e2, c2⟩ := hb _ c1 hc.2
  refine ⟨?_, c2⟩
  show ((ofTreeShaved P t).lowerM _ hws'.2).eval (((ofTreeShaved P t).lowerM _ hws'.1).eval ψ) =
    ((ofTreeShaved P t).lowerM b hws.2).eval (((ofTreeShaved P t).lowerM a hws.1).eval ψ)
  rw [e1]; exact e2

theorem sf_m16_h_agree_of_MPresTq (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (a : MGate)
    (hws : MWorkspaceOK (ofTreeShaved P t) a)
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hpres : AFP12.sf_MPres qs S a)
    (heq : ∀ ψ : MState qs, MWorkspaceCleanState qs (ofTreeShaved P t) a hws ψ →
      ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a) hws').eval ψ =
        ((ofTreeShaved P t).lowerM a hws).eval ψ) :
    sf_m16_h_AgreeTq t (qs := qs) P S a hws hws' := by
  have hP' : (ofTreeShaved P t).policy.Admissible := hP
  intro ψ hψ hc
  refine ⟨heq ψ hc, fun r => ?_⟩
  rw [PhaseProductLowerer.lowerM_eval hP' a hws ψ hc]
  exact hpres ψ hψ r

theorem sf_m16_h_agree_HTq (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (c : ℕ) (hc : c ∉ S)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.unitary (Gate.H c)))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (Gate.H c)))) :
    sf_m16_h_AgreeTq t (qs := qs) P S (MGate.unitary (Gate.H c)) hws hws' :=
  sf_m16_h_agree_of_MPresTq t P hP S _ hws hws' (AFP12.sf_MPres_unitary (sf_m16_h_pres_H S c hc))
    (fun _ψ _ => rfl)

theorem sf_m16_h_agree_ffTq (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (q j : ℕ)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.ffPhase q j))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.ffPhase q j))) :
    sf_m16_h_AgreeTq t (qs := qs) P S (MGate.ffPhase q j) hws hws' :=
  sf_m16_h_agree_of_MPresTq t P hP S _ hws hws' AFP12.sf_MPres_ffPhase (fun _ψ _ => rfl)

theorem sf_m16_h_agree_measTq (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (q : ℕ) (hq : q ∉ S)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.measureReset q))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.measureReset q))) :
    sf_m16_h_AgreeTq t (qs := qs) P S (MGate.measureReset q) hws hws' :=
  sf_m16_h_agree_of_MPresTq t P hP S _ hws hws' (AFP12.sf_MPres_measureReset hq) (fun _ψ _ => rfl)

theorem sf_m16_h_agree_UTq (P : ShorLoweringPolicy) (_hP : P.Admissible) (S : Set ℕ) (G : Gate)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.unitary G))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary G)))
    (hUb : ∀ (w : qs.State), AFP12.sf_Cl qs S w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs G hws w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P G hws) w ∧
      AFP12.sf_Cl qs S (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws) w)) :
    sf_m16_h_AgreeTq t (qs := qs) P S (MGate.unitary G) hws hws' := by
  intro ψ hψ hc
  refine ⟨?_, fun r => (hUb (ψ r) (hψ r) (hc r)).2⟩
  funext r
  exact ((hUb (ψ r) (hψ r) (hc r)).1).symm

theorem sf_m16_h_agree_roundsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (S : Set ℕ) (c : ℕ) (hc : c ∉ S)
    (U : ℕ → Gate)
    (hUb : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs S w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P (U j) hw) w ∧
      AFP12.sf_Cl qs S
        (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofTreeShaved P t) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n))) :
    sf_m16_h_AgreeTq t (qs := qs) P S (readoutRounds U c n) hws hws' := by
  induction n with
  | zero =>
    exact sf_m16_h_agree_of_MPresTq t P hP S _ hws hws'
      (AFP12.sf_MPres_unitary (AFP12.sf_pres_of_write (U := Gate.id) trivial
        (by simp [Gate.sf_writeSupport]))) (fun ψ _ => rfl)
  | succ n ih =>
    refine sf_m16_h_agree_seqTq t P hP S _ _ hws hws' (ih hws.1 hws'.1) ?_
    refine sf_m16_h_agree_seqTq t P hP S _ _ _ _ (sf_m16_h_agree_HTq t P hP S c hc _ _) ?_
    refine sf_m16_h_agree_seqTq t P hP S _ _ _ _ (sf_m16_h_agree_UTq t P hP S _ _ _ (hUb n _)) ?_
    refine sf_m16_h_agree_seqTq t P hP S _ _ _ _ (sf_m16_h_agree_ffTq t P hP S _ _ _ _) ?_
    exact sf_m16_h_agree_seqTq t P hP S _ _ _ _ (sf_m16_h_agree_HTq t P hP S c hc _ _)
      (sf_m16_h_agree_measTq t P hP S c hc _ _)

/-- **N6 (assembly).** From N5 at the start state `ψ0 = MState.init (ket 0)`: `init(runState) = AttK ∘ ψ0`
(cf. `sf_n3_semi_printed_successTq t`), `Cl (T_H ∪ Cat) ψ0` (`CleanClosure.ket`), `MWCS G ψ0` from
`PhaseProductLowerer.semiclassical_clean` (copy `AFP12.sf_semiclassical_transport`), `l2 0 ψ0 = 1`
(`Readout.l2_init`, `ket_norm_one`), `numMeas G = regSize x` (`sf_n3_j5SemiclassicalGate_numMeasTq t`), and
`budgetM G = epsOf p (ledgerUnitsM (j5SemiclassicalK .. .ledger))` (defeq: `withMode .ledger` vs `mode := .ledger`). -/
theorem sf_m16_assemblyTq (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (hws : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.j5SemiclassicalGate P inst m))
    (hws' : MWorkspaceOK (ofTreeShaved P t)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)))
    (hN5 : sf_n3_MKTrAsTq qs P t (j5TreeSemiclassicalRunQ P t σ p inst m) 1
      (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
      (sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)
          (j5TreeSemiclassicalRunQ P t σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
      (ReferenceAF.j5SemiclassicalGate P inst m) hws hws'
      (sf_m16_budgetMTq P t (j5TreeSemiclassicalRunQ P t σ p inst m) 1
        (j5Classifier (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m))
        (ReferenceAF.j5SemiclassicalGate P inst m) hws)) :
    Readout.l2 (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      ((j5TreeSemiclassicalK P t σ p inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)))) -
        (ReferenceAF.j5TreeSemiclassical P t inst m).eval
          (MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (j5TreeSemiclassicalK P t σ p inst m .ledger)) := by
  have hfit : LayoutFits (sf_catForm σ) p (j5TreeSemiclassicalRunQ P t σ p inst m).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5TreeSemiclassicalRunQ P t σ p inst m) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5TreeSemiclassicalRunQ P t σ p inst m) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_AttK qs (j5TreeSemiclassicalRunQ P t σ p inst m)
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hcl : ∀ r, AFP12.sf_Cl qs
      ((sf_S0 (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)
          (j5TreeSemiclassicalRunQ P t σ p inst m).lay ∪
        sf_Shost (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m)) ∪
        sf16r2_catSet (j5TreeSemiclassicalRunQ P t σ p inst m).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hsetup := (PhaseProductLowerer.Reference.referenceApproxSetup (qs := qs) (ofTreeShaved P t) inst m).toSemiclassicalShorSetup
    (PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P t) inst m)
  have hwcs : MWorkspaceCleanState qs (ofTreeShaved P t) (ReferenceAF.j5SemiclassicalGate P inst m) hws
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :=
    PhaseProductLowerer.semiclassical_clean (qs := qs) (L := ofTreeShaved P t) hP inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
      (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m)
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _)
      (PhaseProductLowerer.Reference.referenceSemiclassicalLayout (ofTreeShaved P t) inst m) _
      (Readout.SemiclassicalWorkspaceCleanInput.of_shor
        (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) (ofTreeShaved P t) inst m))
      hsetup.clean_input.2.2.2.2.2.1
  have h := hN5 _ hcl hwcs 0
  rw [zero_add, sf_n3_j5SemiclassicalGate_numMeasTq t, Readout.l2_init, ket_norm_one, mul_one] at h
  rw [hinit]
  exact h

end m16

end Shor.AF.SF16


-- ===== Board.lean =====

/-!
# P-Q4: the plain quotient-stream board, success bound and 2048 peak (lane Q; promoted from `sf_runs/P-Q4/run1`, 5/5)

The run proved, on wb-frozen-DL14, the board's order-finding success bound (policy and tree) and its 4,412 peak at
n = 2048 (policy and tree), with W1's Props as hypotheses (`LowStmt`, `Step3Stmt`, `Step4Stmt`, `SupportStmt`). Its route:
the quotient circuit's state equals J5's (W1 acts as J5's Steps 3-4 on every reachable state, the scratch held at zero),
then J5's certified `j5_semiclassical_correct` / `j5Tree_semiclassical_correct`; the peak walks the rounds with W1's
windows. All three judges rated it faithful ($21.63). Its declarations are here verbatim, in namespace
`Shor.AF.Quotient.PQ4` (helpers `sf_*`).

**The chain is closed**: P-Q1a (`lowStmt`), P-Q2 (`step3Stmt`, `step4Stmt`) and P-Q3 (`supportStmt`) discharge the
hypotheses, so the board statements below are unconditional.
-/

namespace Shor

variable (t : ShorLoweringTree)

namespace AF
namespace Quotient
namespace PQ4

set_option maxHeartbeats 400000

open PhaseProductLowerer

/-! ## Helper definitions (sf_) -/

/-- The lowerers J5 and its tree twin use: `ofTreeShaved P t` / `ofTreeShaved P t` for an admissible `P`. -/
def sf_J5LowererTq (L : PhaseProductLowerer) : Prop :=
  ∃ P : ShorLoweringPolicy, P.Admissible ∧
    (L = ofTreeShaved P t ∨ ∃ t : ShorLoweringTree, L = ofTreeShaved P t)

/-! ## Nodes -/

section Nodes

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis]

/-- **N1 (arith/layout side facts).** From `N` odd and `hF`: `3 <= N`, and W1's Step-3 / Step-4 hypotheses hold
on `dataCarry`, `work`, `flag`, `F`, `F+1`, the index. -/
theorem sf_N1_layoutTq (L : PhaseProductLowerer) (_hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance)
    (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) :
    3 ≤ inst.N ∧
    (let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
     let data := (RL.data.grow 1).active.qubits
     let work := RL.work.active.qubits
     (data ++ work ++ [RL.flag]).Nodup ∧ 2 ≤ work.length ∧ data.length ≤ work.length + 2 ∧
       Step4Layout inst.N data work RL.flag F (F + 1) (sf_idx work F)) := by
  have hr := inst.range
  have hN3 : 3 ≤ inst.N := by omega
  refine ⟨hN3, ?_⟩
  intro RL data work
  have hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m
  have hD2 := Readout.referenceDataWidth_ge_two inst
  have hn : _root_.Shor.Reference.referenceDataWidth inst = Nat.log2 (2 * inst.N) := rfl
  have hcap : 2 ≤ regSize RL.data.reserve := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_capacity L inst m
    have h2 : 2 ≤ PhaseProductLowerer.Reference.referenceDataReserveSize L inst m := le_max_left _ _
    show 2 ≤ ExtReg.capacity RL.data
    rw [this]; exact h2
  have hdlen : data.length = _root_.Shor.Reference.referenceDataWidth inst + 1 := by
    have h1 : regSize RL.data.active = Nat.log2 (2 * inst.N) :=
      PhaseProductLowerer.Reference.allocateReferenceLayout_data_width L inst m
    have : data.length = regSize RL.data.active + min 1 (regSize RL.data.reserve) := by
      simp [data, ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, regSize, Reg.width]
    omega
  have hwlen : work.length = _root_.Shor.Reference.referenceDataWidth inst +
      _root_.Shor.Reference.algorithm1ExtraBitsNat m :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst m
  have hmem : ∀ q, (q ∈ RL.data.ownedQubits ∨ q ∈ RL.work.ownedQubits ∨ q = RL.flag) → q < F := by
    intro q hq
    refine hF q ?_
    change q ∈ RL.data.ownedQubits ++ RL.work.ownedQubits ++ RL.x.ownedQubits ++ RL.scratch.ownedQubits ++ [RL.flag]
    simp only [List.mem_append, List.mem_singleton]
    rcases hq with h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr h
  have hdsub : ∀ q ∈ data, q ∈ (RL.data.grow 1).active.qubits ∧ q ∈ RL.data.ownedQubits := by
    intro q hq
    refine ⟨hq, ?_⟩
    simp only [data, ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, List.mem_append] at hq
    simp only [ExtReg.ownedQubits, List.mem_append]
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (List.mem_of_mem_take hq)
  have hdlt : ∀ q ∈ data, q < F := fun q hq => hmem q (Or.inl (hdsub q hq).2)
  have hwlt : ∀ q ∈ work, q < F := by
    intro q hq
    exact hmem q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, work] at hq ⊢; exact Or.inl hq)))
  have hflt : RL.flag < F := hmem _ (Or.inr (Or.inr rfl))
  have hnd : (data ++ work ++ [RL.flag]).Nodup := by
    have hdw := hs4.data_work_disjoint
    have hfd := hs4.flag_not_data
    have hfw := hs4.flag_not_work
    have hdn : data.Nodup := (RL.data.grow 1).active.nodup
    have hwn : work.Nodup := RL.work.active.nodup
    have hdwd : ∀ q ∈ data, q ∉ work := fun q hq hw =>
      hdw (List.mem_append.2 (Or.inl hq)) (List.mem_append.2 (Or.inl hw))
    have hfdn : ∀ q ∈ data, q ≠ RL.flag := fun q hq h => hfd (h ▸ List.mem_append.2 (Or.inl hq))
    have hfwn : ∀ q ∈ work, q ≠ RL.flag := fun q hq h => hfw (h ▸ List.mem_append.2 (Or.inl hq))
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hdn, hwn, fun a ha b hb h => hdwd a ha (h ▸ hb)⟩
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hfdn a ha
      · exact hfwn a ha
  have hext : 3 ≤ _root_.Shor.Reference.algorithm1ExtraBitsNat m := by
    have h : 4 < Nat.clog 2 ((m + 7) ^ 2) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).2
        (lt_of_lt_of_le (by norm_num : 2 ^ 4 < 7 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    unfold _root_.Shor.Reference.algorithm1ExtraBitsNat
    omega
  have hfit : inst.N < 2 ^ _root_.Shor.Reference.referenceDataWidth inst := by
    have h := @Nat.lt_log2_self (2 * inst.N)
    rw [hn]
    rw [pow_succ] at h
    omega
  have hidxlen : (sf_idx work F).length = indexWidth work.length := by
    simp [sf_idx]
  have hidxnd : (sf_idx work F).Nodup := by
    unfold sf_idx
    exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  have hidxge : ∀ q ∈ sf_idx work F, F + 2 ≤ q := by
    intro q hq
    simp only [sf_idx, List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    omega
  refine ⟨hnd, by omega, by omega, ?_⟩
  refine ⟨?_, hidxlen, by omega, by omega, by omega, hodd, by omega, ?_⟩
  · have e : data ++ work ++ [RL.flag, F, F + 1] ++ sf_idx work F =
        (data ++ work ++ [RL.flag]) ++ (F :: (F + 1) :: sf_idx work F) := by simp
    rw [e, List.nodup_append]
    refine ⟨hnd, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hidxnd⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨by omega, fun h => ?_⟩
        have := hidxge _ h
        omega
      · intro h
        have := hidxge _ h
        omega
    · intro a ha b hb
      have : a < F := by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | ha) | ha
        · exact hdlt a ha
        · exact hwlt a ha
        · subst ha; exact hflt
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · omega
      · omega
      · have := hidxge _ hb
        omega
  · rw [hdlen]; simpa using hfit

/-- **N3 (W1 on kets).** On a ket whose `valid`, `greater` and index bits are zero, W1 is `step4Spec ∘ step3Spec`. -/
theorem sf_N3_w1_ketTq [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (b : qs.Basis)
    (hv : RegEncoding.bit F b = false) (hg : RegEncoding.bit (F + 1) b = false)
    (hi : ∀ q ∈ sf_idx (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits F,
      RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) (qs.ket b) = qs.ket b' ∧
      sf_bitsOf b' = sf_spec L inst m (sf_bitsOf b) := by
  obtain ⟨hdl, hwl, hfl⟩ := sf_below_dwf L inst m F hF
  have h1 := (sf_N1_layoutTq t L hL inst m F hodd hF).2
  simp only at h1
  obtain ⟨hnd, hw2, hdw, hlay⟩ := h1
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m with hRL
  set data := (RL.data.grow 1).active.qubits with hdata
  set work := RL.work.active.qubits with hwork
  obtain ⟨b1, hb1, hb1'⟩ := sf_N2b_toLow (qs := qs) (step3 inst.N data work RL.flag) b
  rw [h3 inst.N data work RL.flag (sf_bitsOf b) hnd hw2 hdw] at hb1'
  have hb1F : sf_bitsOf b1 F = false := by
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => absurd (hdl _ h) (lt_irrefl _)) (by omega)]
    exact hv
  have hb1G : sf_bitsOf b1 (F + 1) = false := by
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact hg
  have hb1I : ∀ q ∈ sf_idx work F, sf_bitsOf b1 q = false := by
    intro q hq
    have hq2 : F + 2 ≤ q := by
      simp only [sf_idx, List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      omega
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact hi q hq
  obtain ⟨b', hb', hb''⟩ := sf_N2b_toLow (qs := qs)
    (step4 inst.N data work RL.flag F (F + 1) (sf_idx work F)) b1
  rw [h4 inst.N data work RL.flag F (F + 1) (sf_idx work F) (sf_bitsOf b1) hlay hb1F hb1G hb1I] at hb''
  refine ⟨b', ?_, ?_⟩
  · show LowerGateClass.evalL (qs := qs) (w1Low inst.N data work RL.flag F) (qs.ket b) = _
    unfold w1Low
    rw [LowerGateClass.evalL_seq, hb1, sf_N2c_inWindow, sf_N2c_inWindow, sf_N2c_inWindow]
    exact hb'
  · rw [hb'', hb1']
    rfl

/-! ### Helpers for N4 / N5 (prover C) -/
theorem sf_C_Tr34Tq [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L)
    (N : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step3 N (y.grow 1) scratch flag))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step3 N (y.grow 1) scratch flag)
        (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4)
        (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4)) hws hws') := by
  obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step3 P t hws, fun hws hws' => AFP12T.sf_Tr_step4 P t hP hs4 hws⟩
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step3 P t hws, fun hws hws' => AFP12T.sf_Tr_step4 P t hP hs4 hws⟩

/-- **N4 (J5's Steps 3-4 on kets).** -/
theorem sf_N4_j5_steps34_ketTq [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (b : qs.Basis)
    (hb : sf_Inv qs L inst m F (qs.ket b)) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (LowGate.seq u3 u4) (qs.ket b) = qs.ket b' ∧
      sf_bitsOf b' = sf_spec L inst m (sf_bitsOf b) ∧ sf_Inv qs L inst m F (qs.ket b') := by
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m with hRL
  have hP : L.policy.Admissible := by
    rcases hL with ⟨P, hP, rfl | ⟨t, rfl⟩⟩ <;> exact hP
  obtain ⟨hdl, hwl, hfl⟩ := sf_below_dwf L inst m F hF
  have hlay := (sf_N1_layoutTq t L hL inst m F hodd hF).2
  simp only at hlay
  obtain ⟨hnd, hw2, hdw, hlay⟩ := hlay
  obtain ⟨h1, h2, h3, h4, h5, -, -, e3, e4, -⟩ := hu
  subst e3 e4
  obtain ⟨hc, hW⟩ := hb
  have hW0 := sf_C_ket_inv hW
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hstep3fix : AF.fullBoardAF 1 (_root_.Shor.step3 inst.N
      (RL.data.grow 1)
      RL.scratch
      RL.flag) =
      _root_.Shor.step3 inst.N
      (RL.data.grow 1)
      RL.scratch
      RL.flag :=
    AF7bP.step3_fix _ _ _ _ _ _
  have h3' := Eq.mp (congrArg L.GateWorkspaceOK hstep3fix) h3
  have h4' := sf_C_ws4 L inst m
  obtain ⟨hT3, hT4⟩ := sf_C_Tr34Tq t (qs := qs) L hL inst.N
    RL.data
    RL.work
    RL.scratch
    RL.flag (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  -- step 3
  obtain ⟨hw3, hP3⟩ := PhaseProductLowerer.lowered_step3_ready_and_clean (qs := qs) L hP Readout.emptyExtReg
    _ _ _ inst.N _ (Readout.emptyExtReg_ownedDisjoint _) (Readout.emptyExtReg_ownedDisjoint _) hw
    (by simp) (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h3' (qs.ket b) hc
  obtain ⟨hw3', he3⟩ := hT3 h3' h3 (qs.ket b) (sf_C_S_of_clean _ _ _ hc) hw3
  have hk3 : qs.eval (_root_.Shor.step3 inst.N (RL.data.grow 1) RL.scratch RL.flag) (qs.ket b) =
      qs.ket (csubConstBasis inst.N (RL.data.grow 1).active RL.flag
        (cmpGeConstBasis inst.N (RL.data.grow 1).active RL.flag b)) := by
    simp [_root_.Shor.step3, ModularArithmeticSemantics.eval_CmpGeConst_ket,
      ModularArithmeticSemantics.eval_CSubConst_ket]
  set b3 := csubConstBasis inst.N (RL.data.grow 1).active RL.flag
        (cmpGeConstBasis inst.N (RL.data.grow 1).active RL.flag b) with hb3
  have hf3 : LowerGateClass.evalL (qs := qs) (L.lowerGate _ h3) (qs.ket b) = qs.ket b3 := by
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ h3 _ hw3', he3, hk3]
  have hP3' : Readout.SemiclassicalCleanState qs RL.data RL.work RL.scratch (qs.ket b3) := by
    have := hP3
    rwa [PhaseProductLowerer.lowerGate_correctness qs L hP _ h3' _ hw3, hk3] at this
  -- step 4
  obtain ⟨hw4, hP4⟩ := PhaseProductLowerer.lowered_step4_ready_and_clean (qs := qs) L hP Readout.emptyExtReg
    _ _ _ inst.N _ (Readout.emptyExtReg_ownedDisjoint _) (Readout.emptyExtReg_ownedDisjoint _)
    (Readout.emptyExtReg_ownedDisjoint _) hw (by simp) (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h4' (qs.ket b3) hP3'
  obtain ⟨hw4', he4⟩ := hT4 h4' h4 (qs.ket b3) (sf_C_S_of_clean _ _ _ hP3') hw4
  obtain ⟨hz1, hz2, hz3, hz4⟩ := sf_C_bits_of_clean _ _ _ hP3'
  have hk4 := eval_cmp_lt_nw_ket (qs := qs) inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) b3
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz1 q (List.mem_of_mem_take hq)))
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz2 q (List.mem_of_mem_take hq)))
    (AFP12.sf_freshZero_of_bits _ _ hz3)
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz4 q (List.mem_of_mem_take hq)))
  set b4 := RegEncoding.writeNat (qubitReg RL.flag)
          (if RegEncoding.bit RL.flag b3 then
            if RegEncoding.toNat (RL.data.grow 1).active b3 * ASize RL.work.active <
                inst.N * RegEncoding.toNat RL.work.active b3 then 0 else 1
          else
            if RegEncoding.toNat (RL.data.grow 1).active b3 * ASize RL.work.active <
                inst.N * RegEncoding.toNat RL.work.active b3 then 1 else 0) b3 with hb4
  have hk4' : qs.eval (_root_.Shor.step4 inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)) (qs.ket b3) = qs.ket b4 := hk4
  have hf4 : LowerGateClass.evalL (qs := qs) (L.lowerGate _ h4) (qs.ket b3) = qs.ket b4 := by
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ h4 _ hw4', he4]
    exact hk4'
  have hP4' : Readout.SemiclassicalCleanState qs RL.data RL.work RL.scratch (qs.ket b4) := by
    have := hP4
    rwa [PhaseProductLowerer.lowerGate_correctness qs L hP _ h4' _ hw4, hk4'] at this
  have hbits : sf_bitsOf b4 = sf_spec L inst m (sf_bitsOf b) := by
    have hfn : RL.flag ∉ (RL.data.grow 1).active.qubits := by
      intro h
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_append_left _ h) _ (List.mem_singleton_self _) rfl
    rw [hb4, sf_C_step4_bits, hb3, sf_C_step3_bits _ _ _ _ hfn]
    rfl
  refine ⟨b4, ?_, hbits, hP4', ?_⟩
  · rw [LowerGateClass.evalL_seq, hf3, hf4]
  · refine CleanClosure.ket b4 (fun q hq => ?_)
    have hq' : F ≤ q := hq
    have : sf_bitsOf b4 q = sf_bitsOf b q := by
      rw [hbits]
      simp only [sf_spec]
      rw [sf_step4Spec_out _ _ _ _ _ _ (by have := hfl; omega),
        sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact this.trans (hW0 q hq)


/-- **N5 (linear extension).** -/
theorem sf_N5_w1_eq_steps34Tq [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ = LowerGateClass.evalL (qs := qs) (LowGate.seq u3 u4) ψ ∧
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ) := by
  obtain ⟨hc, hW⟩ := hψ
  have hI := sf_Ninter_closure _ _ ψ hc hW
  clear hc hW
  have e0 : ∀ g : LowGate, LowerGateClass.evalL (qs := qs) g (0 : qs.State) = 0 := fun g => by
    simp
  induction hI with
  | zero =>
    rw [e0, e0]
    exact ⟨rfl, CleanClosure.zero, CleanClosure.zero⟩
  | ket b hb =>
    have hbI : sf_Inv qs L inst m F (qs.ket b) := ⟨CleanClosure.ket b hb.1, CleanClosure.ket b hb.2⟩
    obtain ⟨b'', hb'', hbits, hI''⟩ := sf_N4_j5_steps34_ketTq t L hL inst m F hodd hF b hbI c' u1 u2 u3 u4 u5 hu
    obtain ⟨b', hb', hbits'⟩ := sf_N3_w1_ketTq t h3 h4 L hL inst m F hodd hF b (hb.2 F (show F ≤ F from le_refl _))
      (hb.2 (F + 1) (by show F ≤ F + 1; omega))
      (fun q hq => hb.2 q (by
        simp only [sf_idx, List.mem_map] at hq
        obtain ⟨i, _, rfl⟩ := hq
        show F ≤ i + (F + 2); omega))
    have hbb : b' = b'' := RegEncoding.basis_ext _ _ (fun q => by
      have := congrFun (hbits'.trans hbits.symm) q
      exact this)
    subst hbb
    rw [hb', hb'']
    exact ⟨rfl, hI''⟩
  | add h1 h2 i1 i2 =>
    rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add]
    exact ⟨by rw [i1.1, i2.1], i1.2.1.add i2.2.1, i1.2.2.add i2.2.2⟩
  | smul a h i =>
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul]
    exact ⟨by rw [i.1], i.2.1.smul a, i.2.2.smul a⟩


theorem sf_Nshape_roundTq (L : PhaseProductLowerer) (_hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance)
    (m c' : ℕ)
    (hws : L.GateWorkspaceOK (AF.fullBoardAF 1
      (CmodMulInPlaceCore c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)))) :
    ∃ u1 u2 u3 u4 u5 : LowGate, sf_IsRound L inst m c' u1 u2 u3 u4 u5 ∧
      roundSplit (L.lowerGate (AF.fullBoardAF 1
        (CmodMulInPlaceCore c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m))) hws) =
        some (u1, u2, u3, u4, u5) := by
  obtain ⟨h1, h2, h3, h4, h5, hs⟩ := sf_core_shape L c' inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hws
  refine ⟨_, _, _, _, _, ?_, hs⟩
  unfold sf_IsRound
  dsimp only
  exact ⟨h1, h2, h3, h4, h5, rfl, rfl, rfl, rfl, rfl⟩

theorem sf_N6_zero_preservedTq [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (_hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u1 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u2 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u5 ψ) := by
  obtain ⟨P, hP, hcase⟩ := hL
  rcases hcase with rfl | ⟨t, rfl⟩
  · exact sf_E_N6_core _ hP inst m F hF c' u1 u2 u3 u4 u5 hu ψ hψ
      (fun hw hcy hcw hws _ => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws)
      (fun hw hws _ => AFP12T.sf_Tr_step2 P t hP hw hws)
      (fun hw k5 hcw hcg hws _ => AFP12T.sf_Tr_step5 P t hP hw k5 hcw hcg hws)
  · exact sf_E_N6_core _ hP inst m F hF c' u1 u2 u3 u4 u5 hu ψ hψ
      (fun hw hcy hcw hws _ => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws)
      (fun hw hws _ => AFP12T.sf_Tr_step2 P t hP hw hws)
      (fun hw k5 hcw hcg hws _ => AFP12T.sf_Tr_step5 P t hP hw k5 hcw hcg hws)


/-! ### Helpers for N7 (prover C) -/

theorem sf_C_Tr125Tq [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L)
    (N c ctrl : ℕ) (y work scratch : ExtReg) (_flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits) (hcg : ctrl ∉ (y.grow 1).active.qubits) :
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step1 c N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step1 c N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step2 N y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step2 N y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch)
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)) hws hws') := by
  obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws, fun hws hws' => AFP12T.sf_Tr_step2 P t hP hw hws,
      fun hws hws' => AFP12T.sf_Tr_step5 P t hP hw _ hcw hcg hws⟩
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws,
      fun hws hws' => AFP12T.sf_Tr_step2 P t hP hw hws,
      fun hws hws' => AFP12T.sf_Tr_step5 P t hP hw _ hcw hcg hws⟩

-- **N7 (one round).**
set_option maxHeartbeats 1600000 in
theorem sf_N7_roundTq [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    LowerGateClass.evalL (qs := qs)
        (replace34 (w1Ref L inst m F) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5))))) ψ =
      LowerGateClass.evalL (qs := qs) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5)))) ψ ∧
    sf_Inv qs L inst m F
      (LowerGateClass.evalL (qs := qs) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5)))) ψ) := by
  have hP : L.policy.Admissible := by
    rcases hL with ⟨P, hP, rfl | ⟨t, rfl⟩⟩ <;> exact hP
  have hN5 := fun ψ' hψ' => sf_N5_w1_eq_steps34Tq t h3 h4 L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu ψ' hψ'
  have hN6 := fun ψ' hψ' => sf_N6_zero_preservedTq t L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu ψ' hψ'
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hcore := sf_C_core L inst m c'
  have hcy : PhaseProductLowerer.Reference.referenceControl L inst m ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active.qubits :=
    fun h => hl.c_not_mem_data (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl h)
  have hcw : PhaseProductLowerer.Reference.referenceControl L inst m ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits :=
    fun h => hl.c_not_mem_work (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl h)
  have hcg : PhaseProductLowerer.Reference.referenceControl L inst m ∉ ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits := fun h =>
    hl.c_not_mem_data (by
      simp only [ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, List.mem_append] at h
      simp only [ExtReg.ownedQubits, List.mem_append]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_take h))
  obtain ⟨hT1, hT2, hT5⟩ := sf_C_Tr125Tq t (qs := qs) L hL inst.N c' _ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag hw hcy hcw hcg
  obtain ⟨hr1, hr2, hr5⟩ := sf_C_lr125 (qs := qs) L hP (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch c' inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m) (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag hw
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  obtain ⟨h1, h2, h3', h4', h5, e1, e2, e3, e4, e5⟩ := hu
  subst e1 e2 e3 e4 e5
  have h1' := hcore.1
  have h2' := hcore.2.1
  have h5' := hcore.2.2.2.2
  have key : ∀ (G G' : Gate) (hws : L.GateWorkspaceOK G) (hws' : L.GateWorkspaceOK G') (φ : qs.State),
      AFP12.sf_Tr qs L (AFP12.sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) G G' hws hws' →
      Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch φ →
      PhaseProductLowerer.LoweredCleanResult qs L
        (Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) G hws φ →
      Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (LowerGateClass.evalL (qs := qs) (L.lowerGate G' hws') φ) := by
    intro G G' hws hws' φ hT hφ hr
    obtain ⟨hw1, hP1⟩ := hr
    obtain ⟨hw1', he1⟩ := hT φ (sf_C_S_of_clean_gen _ _ _ hφ) hw1
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ hws' φ hw1', he1,
      ← PhaseProductLowerer.lowerGate_correctness qs L hP _ hws φ hw1]
    exact hP1
  have hrep : ∀ w : LowGate, replace34 w (LowGate.seq (L.lowerGate _ h1) (LowGate.seq (L.lowerGate _ h2)
      (LowGate.seq (L.lowerGate _ h3') (LowGate.seq (L.lowerGate _ h4') (L.lowerGate _ h5))))) =
      LowGate.seq (L.lowerGate _ h1) (LowGate.seq (L.lowerGate _ h2) (LowGate.seq w (L.lowerGate _ h5))) :=
    fun w => rfl
  rw [hrep]
  simp only [LowerGateClass.evalL_seq]
  have hψ1 := key _ _ h1' h1 ψ (hT1 h1' h1) hψ.1 (hr1 h1' ψ hψ.1)
  have hI1 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h1) ψ) := ⟨hψ1, (hN6 ψ hψ).1⟩
  generalize LowerGateClass.evalL (qs := qs) (L.lowerGate _ h1) ψ = ψ1 at hI1 hψ1 ⊢
  have hψ2 := key _ _ h2' h2 ψ1 (hT2 h2' h2) hψ1 (hr2 h2' ψ1 hψ1)
  have hI2 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h2) ψ1) :=
    ⟨hψ2, (hN6 ψ1 hI1).2.1⟩
  generalize LowerGateClass.evalL (qs := qs) (L.lowerGate _ h2) ψ1 = ψ2 at hI2 hψ2 ⊢
  obtain ⟨hE5, hI5⟩ := hN5 ψ2 hI2
  simp only [LowerGateClass.evalL_seq] at hE5
  have hI4 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h4')
      (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h3') ψ2)) := by
    rw [← hE5]; exact hI5
  have hψ5 := key _ _ h5' h5 _ (hT5 h5' h5) hI4.1 (hr5 h5' _ hI4.1)
  exact ⟨by rw [hE5], hψ5, (hN6 _ hI4).2.2⟩

/-- **N10 (start).** The all-zero ket is in the invariant, and so is it after J5's `init` gate. -/
theorem sf_N10_startTq [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (_hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F)
    (hI : L.GateWorkspaceOK (AF.fullBoardAF 1
      (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active))) :
    (∀ r, sf_Inv qs L inst m F (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r)) ∧
    (∀ r, sf_Inv qs L inst m F
      (LowerGateClass.evalL (qs := qs)
        (L.lowerGate (AF.fullBoardAF 1
          (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active)) hI)
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hz := Readout.SemiclassicalWorkspaceCleanInput.of_shor
    (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m)
  have hempty : FreshZero Readout.emptyExtReg.reserve (RegEncoding.zero (Basis := qs.Basis)) := by
    have := RegEncoding.toNat_lt_ASize Reg.empty (RegEncoding.zero (Basis := qs.Basis))
    simp only [ASize, regSize, Reg.width, Reg.empty, List.length_nil, pow_zero,
      Nat.lt_one_iff] at this
    exact this
  have hscratch : RegEncoding.toNat
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.active
      (RegEncoding.zero (Basis := qs.Basis)) = 0 :=
    AFP12.sf_freshZero_of_bits _ _ (fun q _ => RegEncoding.bit_zero q)
  have hk : sf_Inv qs L inst m F (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    ⟨shorConcreteCleanState_ket ⟨hempty, hz.1, hz.2.1, hz.2.2⟩ hscratch,
      CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)⟩
  have h0 : ∀ r, sf_Inv qs L inst m F (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact hk
    · exact ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
  refine ⟨h0, fun r => ?_⟩
  have hI' : L.GateWorkspaceOK
      (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active) := by
    rw [AFP12.sf_fullBoardAF_initY1] at hI; exact hI
  rw [PhaseProductLowerer.lowerGate_congr L (AFP12.sf_fullBoardAF_initY1 _) hI hI',
    PhaseProductLowerer.lowerGate_correctness qs L hP _ hI' _
      (PhaseProductLowerer.WorkspaceFree.clean (workspaceFree_initY1 _) hI' _)]
  obtain ⟨h1, h2⟩ := h0 r
  refine ⟨Readout.cleanState_initY1 (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h1, ?_⟩
  refine AFP12.sf_pres_cl (AFP12.sf_pres_of_write (S := {q | F ≤ q}) ?_ ?_) h2
  · simp only [initY1]
    split <;> trivial
  · rw [Set.disjoint_left]
    intro q hS hq
    have hq' := AFP12.sf_initY1_writeSupport _ hq
    have hlt := hF q (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hq')))))
    exact absurd hS (not_le.mpr hlt)

theorem sf_N11_coreTq [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5LowererTq t L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F)
    (hws : MWorkspaceOK L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m))) :
    (qSurgery (w1Ref L inst m F) (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws)).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hoff := Readout.offClean_of_layout hl
  have hcF : PhaseProductLowerer.Reference.referenceControl L inst m ∉ {q | F ≤ q} := by
    intro hc
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m
    have hmem : PhaseProductLowerer.Reference.referenceControl L inst m ∈
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.ownedQubits :=
      List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self)
    have := hF _ (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)))
    exact absurd hc (not_le.mpr this)
  obtain ⟨hI, hR, e1, e2⟩ := sf_N8b_surgery_top L (w1Ref L inst m F) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hws
  rw [show qSurgery (w1Ref L inst m F) (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws) = _
      from e2,
    show lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws = _ from e1]
  obtain ⟨_, h10⟩ := sf_N10_startTq t (qs := qs) L hL inst m F hodd hF hI
  have hfree : ∀ (G : Gate) (hg : L.GateWorkspaceOK G), WorkspaceFree G → ∀ φ : qs.State,
      LowerGateClass.evalL (qs := qs) (L.lowerGate G hg) φ = qs.eval G φ := fun G hg hf φ =>
    PhaseProductLowerer.lowerGate_correctness qs L hP G hg φ (PhaseProductLowerer.WorkspaceFree.clean hf hg φ)
  have hround : ∀ k < regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active,
      ∀ (hk : L.GateWorkspaceOK (AF.fullBoardAF 1 (semiclassicalMultipliers inst.a inst.N
        (PhaseProductLowerer.Reference.referenceControl L inst m)
        (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) k))) (ψ : qs.State),
      sf_Inv qs L inst m F ψ →
      LowerGateClass.evalL (qs := qs) (replace34 (w1Ref L inst m F) (L.lowerGate _ hk)) ψ =
        LowerGateClass.evalL (qs := qs) (L.lowerGate _ hk) ψ ∧
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ hk) ψ) := by
    intro k _ hk ψ hψ
    obtain ⟨u1, u2, u3, u4, u5, hu, hsplit⟩ := sf_Nshape_roundTq t L hL inst m
      ((inst.a ^ (2 ^ (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active - 1 - k)))
        % inst.N) hk
    rw [show L.lowerGate _ hk = _ from sf_roundSplit_eq hsplit]
    exact sf_N7_roundTq t h3 h4 L hL inst m F hodd hF _ u1 u2 u3 u4 u5 hu ψ hψ
  have hH : ∀ (hc : L.GateWorkspaceOK (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)))
      (φ : qs.State), sf_Inv qs L inst m F φ →
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs)
        (L.lowerGate (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) hc) φ) := by
    intro hc φ hφ
    rw [hfree _ hc (WorkspaceFree.H _) φ]
    refine ⟨Readout.cleanState_H hoff hφ.1, AFP12.sf_pres_cl (AFP12.sf_pres_of_write (S := {q | F ≤ q}) (U := Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) trivial ?_) hφ.2⟩
    rw [Set.disjoint_left]
    intro q hq hq'
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hq'
    exact hcF (hq' ▸ hq)
  have hid : ∀ (hc : L.GateWorkspaceOK Gate.id) (φ : qs.State), sf_Inv qs L inst m F φ →
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate Gate.id hc) φ) := by
    intro hc φ hφ
    rw [hfree _ hc WorkspaceFree.id φ, qs.eval_id]
    exact hφ
  have hff : ∀ (j : ℕ) (φ : MState qs), (∀ r, sf_Inv qs L inst m F (φ r)) →
      ∀ r, sf_Inv qs L inst m F
        ((MLowGate.ffPhase (PhaseProductLowerer.Reference.referenceControl L inst m) j).eval φ r) := by
    intro j φ hφ r
    exact ⟨Readout.cleanState_Phase _ (hφ r).1, AFP12.sf_cl_evalL_phase _ _ (hφ r).2⟩
  have hmr : ∀ φ : MState qs, (∀ r, sf_Inv qs L inst m F (φ r)) →
      ∀ r, sf_Inv qs L inst m F
        ((MLowGate.measureReset (PhaseProductLowerer.Reference.referenceControl L inst m)).eval φ r) := by
    intro φ hφ r
    show sf_Inv qs L inst m F (if h : r = [] then 0 else measureResetBranchL _ (r.getLast h) (φ r.dropLast))
    split
    · exact ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
    · rw [measureResetBranchL_eq hP]
      exact ⟨Readout.cleanState_measureResetBranch hoff _ (hφ _).1,
        AFP12.sf_cl_measureResetBranch hcF _ (hφ _).2⟩
  exact (sf_N9_surgery_induction (qs := qs) L (w1Ref L inst m F)
    (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl L inst m)
      (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) j))
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (sf_Inv qs L inst m F) hround hH hid hff hmr hR _ h10).1

theorem sf_N11_eq_policyTq [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below (ofTreeShaved P t) inst m F) :
    (quotientTreeSemiclassical P t inst m F).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (ReferenceAF.j5TreeSemiclassical P t inst m).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :=
  sf_N11_coreTq t h3 h4 (ofTreeShaved P t) ⟨P, hP, Or.inl rfl⟩ inst m F hodd hF
  (ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _))

end Nodes

/-! ## The claims -/

end PQ4
end Quotient
end AF
end Shor


namespace Shor.AF.Quotient.PQ4

variable (t : ShorLoweringTree)

set_option maxHeartbeats 400000

open Shor PhaseProductLowerer

/-! ## N1 (lem:nv) -/

/-! ## N2: `toLow` ops on wires already live add nothing -/

/-! ## N3: a window of fresh qubits -/

/-! ## N4: W1 walks from the base set to itself, peaking `2 + indexWidth` above it -/

/-! ## N5: the quotient base set (no scratch) -/

/-! ## N6: Steps 1, 2, 5 of a lowered round walk at base + QFT (<= 2), on a scratch-free live set -/

section Steps

variable (Lw : PhaseProductLowerer) {f : Angle → Reg → Reg → Gate} {cf : ℕ → Angle → Reg → Reg → Gate}
  {D W S : ExtReg} {flag ctrl : ℕ} {L : Finset ℕ}

end Steps

/-! ## N7: a lowered round has the five-step shape; `replace34` swaps Steps 3-4 -/

-- STATEMENT CHANGE (skeleton unsatisfiable at use): `hL` is `MulSpace D W S0 ..` for an arbitrary dummy scratch `S0`
-- (the base set has no scratch, so `MulSpace D W S ..` for the real scratch `S` is false); steps 1,2,5 never read `S`.
/-! ## N8: `qSurgery` on lowered readout rounds -/

/-! ## N9: the peak of the surgered rounds, and of the whole quotient circuit -/

/-! ## N10: instantiation at the 2048-bit reference layout -/

/-! ## The claims -/

end Shor.AF.Quotient.PQ4

namespace Shor.AF.Quotient

variable (t : ShorLoweringTree)

open PhaseProductLowerer

end Shor.AF.Quotient


-- ===== KickCorrect.lean =====

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## W1 as a `Gate` -/

theorem printed_plainTq (P : ShorLoweringPolicy) {G : Gate} (hG : Plain G)
    (h : (ofTreeShaved P t).GateWorkspaceOK G) : SF16.sf_printedTq t P G h = plow G := by
  unfold SF16.sf_printedTq
  rw [PhaseProductLowerer.lowerGate_congr (ofTreeShaved P t) (fba_plain hG) _ h]
  exact lowerGate_plain _ hG h

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## W1 keeps every clean set above `F` and off `dataCarry`, `flag` -/

section W1
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem w1_clTq (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5LowererTq t L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F)
    (S : Set ℕ) (hSF : ∀ q, F ≤ q → q ∈ S)
    (hSd : ∀ q ∈ S, q ∉ ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits ∧
      q ≠ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag)
    (ψ : qs.State) (hψ : AFP12.sf_Cl qs S ψ) :
    AFP12.sf_Cl qs S (LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ) := by
  induction hψ with
  | zero =>
    rw [show LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) (0 : qs.State) = 0 by simp]
    exact CleanClosure.zero
  | ket b hb =>
    obtain ⟨b', e, hbits⟩ := PQ4.sf_N3_w1_ketTq t (qs := qs) h3 h4 L hL inst m F hodd hF b (hb F (hSF F le_rfl))
      (hb (F + 1) (hSF _ (by omega)))
      (fun q hq => hb q (hSF q (by
        simp only [PQ4.sf_idx, List.mem_map] at hq
        obtain ⟨i, _, rfl⟩ := hq
        omega)))
    rw [e]
    refine CleanClosure.ket b' (fun q hq => ?_)
    have hq' := congrFun hbits q
    obtain ⟨hqd, hqf⟩ := hSd q hq
    simp only [PQ4.sf_bitsOf, PQ4.sf_spec] at hq'
    rw [hq', PQ4.sf_step4Spec_out _ _ _ _ _ _ hqf, PQ4.sf_step3Spec_out _ _ _ _ _ hqd hqf]
    exact hb q hq
  | add _ _ i1 i2 => rw [LowerGateClass.evalL_add]; exact i1.add i2
  | smul a _ i => rw [LowerGateClass.evalL_smul]; exact i.smul a

end W1

/-! ## The quotient multiplier: J5's Steps 1, 2, 5 around a plain middle gate -/

section Core
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

open SF16 in
/-- **The quotient multiplier's transport** (lane K's `sf_coreTq t` with Steps 3-4 replaced by a plain gate `G`
that keeps the clean set): kick error at most the multiplier's own ledger budget, on the clean set
`T ∪ cat` for any `T` above lane K's `sf_S0 ∪ sf_Shost` (here: plus W1's qubits `≥ F`). -/
theorem qcore_KTrATq (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hσ : ScopesOK σ p) (RL : Reference.ReferenceShorLayout) (c N ctrl : ℕ)
    (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
    (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
    (hcy : ctrl ∉ RL.data.active.qubits) (hcw : ctrl ∉ RL.work.active.qubits)
    (hcg : ctrl ∉ (RL.data.grow 1).active.qubits) (hscr : 2 ≤ regSize RL.scratch.active)
    (hW : sf_widthsOK RL) (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hctrl : ctrl ∈ RL.x.ownedQubits) (hsent : layoutTop RL < sentinel)
    (T : Set ℕ) (hT : sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL ⊆ T)
    (hTw : ∀ q, (q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      q ∉ T ∪ sf16r2_catSet (j5Run σ p RL).lay)
    (G : Gate) (hG : Plain G) (hGne : ∀ r n, G ≠ Gate.zeroExtend r n)
    (hGcat : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ G.qubitSupport)
    (hGled : ledgerUnits (plow G) = 0)
    (hGcl : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (LowerGateClass.evalL (qs := qs) (plow G) w))
    (hwsJ : (ofTreeShaved P t).GateWorkspaceOK
      (CmodMulInPlaceCore c N ctrl RL.data RL.work RL.scratch RL.flag hw hs4))
    (hws : (ofTreeShaved P t).GateWorkspaceOK (qCoreG G c N ctrl RL.data RL.work hw)) :
    sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T (qCoreG G c N ctrl RL.data RL.work hw) hws
      (sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (qCoreG G c N ctrl RL.data RL.work hw) hws) ∧
    ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (qCoreG G c N ctrl RL.data RL.work hw) hws w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P (qCoreG G c N ctrl RL.data RL.work hw) hws) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay)
        (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws) w) := by
  have hM : sf16r2_KTrA_macro_StmtTq := sf16r2_KTrA_macro_of_leafTq @sf_leaf_site_errorTq
  have h15 : sf_step15_corrStmtTq t := sf_step15Tq t @hM @sf_qk_mainTq
  have h234 : sf_step234_corrStmtTq t := sf_step234Tq t @hM @sf_qk_mainTq
  have hws' : (ofTreeShaved P t).GateWorkspaceOK (Gate.seq (_root_.Shor.step1 c N ctrl RL.data RL.work hw)
      (Gate.seq (_root_.Shor.step2 N RL.data RL.work hw)
        (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)))) := hws
  have hT0' : sf_S0 RL (j5Run σ p RL).lay ⊆ T := fun q hq => hT (Or.inl hq)
  have hHs : {q | q ∈ RL.scratch.active.qubits} ⊆ T := fun q hq => hT (Or.inr hq)
  have hF1 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) RL.data.active RL.work.active
  have hF5 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs (some ctrl)
    (fun c' h => by cases h; exact hctrl) (RL.data.grow 1).active RL.work.active
  have hF2 := sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs none
    (fun c' h => by cases h) RL.work.active (RL.data.grow 1).active
  have hF4 := sf_sitefacts_T0Tq RL (j5Run σ p RL) T (sf_S0 RL (j5Run σ p RL).lay) _ _
    (sf_site_facts_corrTq σ p hσ RL hlay hW hscr N hw hs4 T hT0' hHs none
      (fun c' h => by cases h) RL.work.active RL.scratch.active)
    (Or.inl (Or.inr rfl)) (fun q hq => Or.inl (Or.inl (Or.inr hq)))
  have hgw4 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step3 N (RL.data.grow 1) RL.scratch RL.flag) :=
    hwsJ.2.2.1
  have hgw5 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step4 N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4) :=
    hwsJ.2.2.2.1
  obtain ⟨a1, a5⟩ := h15 (qs := qs) P hP σ p hσ RL c N ctrl (_root_.Shor.step5Constant c N) hw hcy hcw hcg T hT
    hF1 hF5 hW hsent hctrl hws'.1 hws'.2.2.2
  obtain ⟨a2, -, -⟩ := h234 (qs := qs) P hP σ p hσ RL N hw hs4 T (sf_S0 RL (j5Run σ p RL).lay) hT subset_rfl
    hF2 hF4 hW hsent hws'.2.1 hgw4 hgw5
  have hGw : (ofTreeShaved P t).GateWorkspaceOK G := hws'.2.2.1
  have aG : sf16r2_KTrATq qs P t (j5Run σ p RL) 1 (j5Classifier RL) T G hGw 0 :=
    sf16r2_KTrA_of_eqTq P t _ 1 _ T G hGw (by
      rw [lowerGateK_plain _ _ _ _ _ _ hG, printed_plainTq t P hG])
  have hbG : sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) G hGw = 0 := by
    unfold sf_budgetTq
    rw [lowerGateK_plain _ _ _ _ _ _ hG, hGled]
    simp [epsOf]
  -- layout facts
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := RL.flag) hw hs4
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, -, -, n5⟩ := hn
  obtain ⟨ws1, ws2, -, -, ws5⟩ := sf_w_steps c N ctrl (_root_.Shor.step5Constant c N) RL.data RL.work RL.scratch
    RL.flag hw hs4
  have dA : ∀ W : Set ℕ, (∀ q ∈ W, q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      _root_.Disjoint (T ∪ sf16r2_catSet (j5Run σ p RL).lay) W := fun W hW' => by
    rw [Set.disjoint_left]; intro q hq hqW; exact hTw q (hW' q hqW) hq
  have p1 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (_root_.Shor.step1 c N ctrl RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n1 (dA _ ws1)
  have p2 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay) (_root_.Shor.step2 N RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n2 (dA _ ws2)
  have p5 : AFP12.sf_Pres qs (T ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) :=
    AFP12.sf_pres_of_write n5 (dA _ ws5)
  have hSA : AFP12.sf_S RL.data RL.work RL.scratch ⊆ T ∪ sf16r2_catSet (j5Run σ p RL).lay :=
    fun q hq => Or.inl (hT (Or.inl (Or.inl (Or.inl (Or.inl hq)))))
  have t1 := AFP12T.sf_Tr_step1 (qs := qs) (scratch := RL.scratch) P t hP hw hcy hcw hws'.1
  have t2 := AFP12T.sf_Tr_step2 (qs := qs) (scratch := RL.scratch) P t hP hw hws'.2.1
  have t5 := AFP12T.sf_Tr_step5 (qs := qs) (scratch := RL.scratch) P t hP hw (_root_.Shor.step5Constant c N) hcw hcg
    hws'.2.2.2
  have hm : ∀ G1 G2 : Gate, (∀ r n, G1 ≠ Gate.zeroExtend r n) → macroArgs? (G1 ;; G2) = none := sf_macro_none
  have hne1 : ∀ r n, (_root_.Shor.step1 c N ctrl RL.data RL.work hw) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold _root_.Shor.step1 at h; cases h
  have hne2 : ∀ r n, (_root_.Shor.step2 N RL.data RL.work hw) ≠ Gate.zeroExtend r n := by
    intro r n h; unfold _root_.Shor.step2 at h; cases h
  have hsupp : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (_root_.Shor.step1 c N ctrl RL.data RL.work hw).qubitSupport ∧
      q ∉ (_root_.Shor.step2 N RL.data RL.work hw).qubitSupport := by
    intro q hq
    have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
      (sf_runLayout_ge σ p _ _).1
    have hlt := sf_core_supp_lt RL c N ctrl hw hs4 hctrl
    have h2 := hcc q (List.mem_append_left _ hq)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hlt q (by simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]; tauto); omega
    · have := hlt q (by simp only [CmodMulInPlaceCore, Gate.qubitSupport, Set.mem_union]; tauto); omega
  -- the inner pair `G ;; step5`
  have hinner := sf16r2_KTrA_seqTq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) T T G
    (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2 (hm _ _ hGne) 0 _ aG a5
    hGcat (fun w hCl hW' => by
      rw [printed_plainTq t P hG]
      have e : LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate G hws'.2.2.1) w =
          LowerGateClass.evalL (qs := qs) (plow G) w := by rw [lowerGate_plain _ hG]
      exact ⟨hGcl w hCl, by have := hW'.2; rwa [e] at this⟩)
  have hall := sf16r2_KTrA_seq3Tq (qs := qs) P hP t (j5Run σ p RL) 1 (j5Classifier RL) T T T
    (_root_.Shor.step1 c N ctrl RL.data RL.work hw) (_root_.Shor.step2 N RL.data RL.work hw)
    (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)) hws'
    (hm _ _ hne1) (hm _ _ hne2) _ _ _ a1 a2 hinner
    (fun q hq => (hsupp q hq).1) (fun q hq => (hsupp q hq).2)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP hSA t1 p1 hCl hW'.1
      have c2 := hW'.2.1
      rw [l1] at c2
      rw [e1]
      exact ⟨cl1, c2⟩)
    (fun w hCl hW' => by
      obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP hSA t1 p1 hCl hW'.1
      have c2 := hW'.2.1
      rw [l1] at c2
      obtain ⟨e2, l2, cl2⟩ := sf_hopTq t hP hSA t2 p2 cl1 c2
      have c3 := hW'.2.2
      rw [l1, l2] at c3
      rw [e1, e2]
      exact ⟨cl2, c3⟩)
  have hbud : sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (qCoreG G c N ctrl RL.data RL.work hw) hws =
      sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (_root_.Shor.step1 c N ctrl RL.data RL.work hw) hws'.1 +
        sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hw) hws'.2.1 +
        (0 + sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL)
          (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw) hws'.2.2.2) := by
    have e1 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws' (hm _ _ hne1)).1
    have e2 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws'.2 (hm _ _ hne2)).1
    have e3 := (sf16r2_budget_seq_adjTq P t (j5Run σ p RL) 1 (j5Classifier RL) _ _ hws'.2.2 (hm _ _ hGne)).1
    show sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (Gate.seq (_root_.Shor.step1 c N ctrl RL.data RL.work hw)
      (Gate.seq (_root_.Shor.step2 N RL.data RL.work hw)
        (Gate.seq G (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl RL.data RL.work hw)))) hws' = _
    rw [e1, e2, e3, hbG]
    ring
  refine ⟨by rw [hbud]; exact hall, ?_⟩
  -- agreement of the lowering with the printed circuit, and the clean set
  intro w hCl hW'
  have hp1 := sf16r2_printed_seqTq t P _ _ hws' (hm _ _ hne1)
  have hp2 := sf16r2_printed_seqTq t P _ _ hws'.2 (hm _ _ hne2)
  have hp3 := sf16r2_printed_seqTq t P _ _ hws'.2.2 (hm _ _ hGne)
  obtain ⟨e1, l1, cl1⟩ := sf_hopTq t hP hSA t1 p1 hCl hW'.1
  have c2 := hW'.2.1
  rw [l1] at c2
  obtain ⟨e2, l2, cl2⟩ := sf_hopTq t hP hSA t2 p2 cl1 c2
  have c5 := hW'.2.2.2
  rw [l1, l2, lowerGate_plain _ hG] at c5
  obtain ⟨e5, l5, cl5⟩ := sf_hopTq t hP hSA t5 p5 (hGcl _ cl2) c5
  have hl : (ofTreeShaved P t).lowerGate (qCoreG G c N ctrl RL.data RL.work hw) hws =
      LowGate.seq ((ofTreeShaved P t).lowerGate _ hws'.1) (LowGate.seq ((ofTreeShaved P t).lowerGate _ hws'.2.1)
        (LowGate.seq (plow G) ((ofTreeShaved P t).lowerGate _ hws'.2.2.2))) := by
    show LowGate.seq _ (LowGate.seq _ (LowGate.seq ((ofTreeShaved P t).lowerGate G hws'.2.2.1) _)) = _
    rw [lowerGate_plain _ hG]
  have hpr : sf_printedTq t P (qCoreG G c N ctrl RL.data RL.work hw) hws =
      LowGate.seq (sf_printedTq t P _ hws'.1) (LowGate.seq (sf_printedTq t P _ hws'.2.1)
        (LowGate.seq (plow G) (sf_printedTq t P _ hws'.2.2.2))) := by
    show sf_printedTq t P (Gate.seq _ (Gate.seq _ (Gate.seq G _))) hws' = _
    rw [hp1, hp2, hp3, printed_plainTq t P hG]
  rw [hl, hpr]
  simp only [LowerGateClass.evalL_seq]
  rw [l1, e1, l2, e2, l5, e5]
  exact ⟨rfl, cl5⟩

end Core

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## The measured rounds (lane K's `sf_m16_rounds_MKTrAs`, with "support off the catalyst" for "support below
`layoutTop`": W1's qubits `≥ F` lie above the catalyst) -/

section Rounds
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem q_seq_MKTrAsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (a b : MGate)
    (hws : MWorkspaceOK (ofTreeShaved P t) (MGate.seq a b))
    (hwa' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) a))
    (hwb' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) b))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.seq a b)))
    (ba bb : ℝ) (hav : ∀ q ∈ k.lay.cat.qubits, q ∉ a.qubitSupport)
    (ha : sf_n3_MKTrAsTq qs P t k 1 cls T a hws.1 hwa' ba) (hb : sf_n3_MKTrAsTq qs P t k 1 cls T b hws.2 hwb' bb)
    (hag : sf_m16_h_AgreeTq t (qs := qs) P (T ∪ sf16r2_catSet k.lay) a hws.1 hwa') :
    sf_n3_MKTrAsTq qs P t k 1 cls T (MGate.seq a b) hws hws' (ba + bb) := by
  refine sf_n3_MKTrAs_seqTq P hP t k 1 cls T T a b hws hwa' hwb' ba bb ha hb ?_ ?_ hws'
  · intro q hq hq'
    have h1 := sf16r2_lowerM_supportTq t P _ hwa' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support a h1
    exact hav q hq h2
  · intro ψ hψ hc
    obtain ⟨e, c⟩ := hag ψ hψ hc.1
    rw [e]
    exact ⟨c, hc.2⟩

theorem q_rounds_MKTrAsTq (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (cls : Classifier) (T : Set ℕ) (c : ℕ) (U : ℕ → Gate)
    (hcT : c ∉ T) (hcC : c ∉ sf16r2_catSet k.lay)
    (hUav : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (U j).qubitSupport)
    (hH : ∀ hw : (ofTreeShaved P t).GateWorkspaceOK (Gate.H c),
      sf16r2_KTrATq qs P t k 1 cls T (Gate.H c) hw 0 ∧ sf_budgetTq P t k 1 cls (Gate.H c) hw = 0)
    (hUa : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)),
      sf16r2_KTrATq qs P t k 1 cls T (U j) hw (sf_budgetTq P t k 1 cls (U j) hw))
    (hUb : ∀ j (hw : (ofTreeShaved P t).GateWorkspaceOK (U j)) (w : qs.State),
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofTreeShaved P t).GateWorkspaceCleanState qs (U j) hw w →
      LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w =
        LowerGateClass.evalL (qs := qs) (sf_printedTq t P (U j) hw) w ∧
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay)
        (LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate (U j) hw) w))
    (n : ℕ) (hws : MWorkspaceOK (ofTreeShaved P t) (readoutRounds U c n))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c n))) :
    sf_n3_MKTrAsTq qs P t k 1 cls T (readoutRounds U c n) hws hws'
      (sf_m16_budgetMTq P t k 1 cls (readoutRounds U c n) hws) := by
  have hS : c ∉ T ∪ sf16r2_catSet k.lay := fun h => h.elim hcT hcC
  have hcC' : c ∉ k.lay.cat.qubits := hcC
  have hsupp := q_rounds_avoid c U k.lay.cat.qubits hcC' hUav
  have hid : ∀ hw : (ofTreeShaved P t).GateWorkspaceOK Gate.id,
      sf16r2_KTrATq qs P t k 1 cls T Gate.id hw 0 ∧ sf_budgetTq P t k 1 cls Gate.id hw = 0 := by
    intro hw
    have e : ∀ k' : KRun, lowerGateK P t (ofTreeShaved P t) k' 1 cls Gate.id hw = sf_printedTq t P Gate.id hw :=
      fun _ => rfl
    refine ⟨sf16r2_KTrA_of_eqTq P t k 1 cls T _ hw (e k), ?_⟩
    unfold sf_budgetTq
    rw [e (k.withMode .ledger), sf16r2_ledger_eq_zero _ (fun h => by
      simpa [Gate.qubitSupport] using sf_printed_foot_subTq t P _ hw sentinel h)]
    simp [epsOf]
  have hsH : ∀ q ∈ k.lay.cat.qubits, q ∉ (MGate.unitary (Gate.H c)).qubitSupport := by
    intro q hq h
    simp only [MGate.qubitSupport, Gate.qubitSupport, Set.mem_singleton_iff] at h
    exact hcC' (h ▸ hq)
  induction n with
  | zero =>
    have e : sf_m16_budgetMTq P t k 1 cls (readoutRounds U c 0) hws = 0 :=
      (sf_m16_budgetM_unitaryTq P t k 1 cls Gate.id hws).trans (hid hws).2
    rw [e]
    exact sf_n3_MKTrAs_unitaryTq P t k 1 cls T Gate.id hws hws' 0 (hid hws).1
  | succ n ih =>
    have hsF : ∀ q ∈ k.lay.cat.qubits, q ∉ (MGate.ffPhase c n).qubitSupport := by
      intro q hq h
      simp only [MGate.qubitSupport, Set.mem_singleton_iff] at h
      exact hcC' (h ▸ hq)
    have e : sf_m16_budgetMTq P t k 1 cls (readoutRounds U c (n + 1)) hws =
        sf_m16_budgetMTq P t k 1 cls (readoutRounds U c n) hws.1 +
          (0 + (sf_budgetTq P t k 1 cls (U n) hws.2.2.1 + (0 + (0 + 0)))) := by
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws).trans ?_
      refine congrArg₂ (· + ·) rfl ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.1).trans (hH _).2) ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.2.1) ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2.2).trans ?_
      refine congrArg₂ (· + ·) (sf_m16_budgetM_measTq P t k 1 cls c n trivial hws.2.2.2.1).2 ?_
      refine (sf_m16_budgetM_seqTq P t k 1 cls _ _ hws.2.2.2.2).trans ?_
      refine congrArg₂ (· + ·) ((sf_m16_budgetM_unitaryTq P t k 1 cls _ hws.2.2.2.2.1).trans (hH _).2) ?_
      exact (sf_m16_budgetM_measTq P t k 1 cls c n hws.2.2.2.2.2 trivial).1
    rw [e]
    have m5 := q_seq_MKTrAsTq P hP t k cls T (MGate.unitary (Gate.H c)) (MGate.measureReset c)
      hws.2.2.2.2 hws'.2.2.2.2.1 hws'.2.2.2.2.2 hws'.2.2.2.2 0 0 hsH
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.2.2.2.1 hws'.2.2.2.2.1 0 (hH _).1)
      (sf_n3_MKTrAs_measTq P t k 1 cls T c n hws.2.2.2.2.2 hws'.2.2.2.2.2 trivial trivial hcT hcC).1
      (sf_m16_h_agree_HTq t P hP _ c hS _ _)
    have m4 := q_seq_MKTrAsTq P hP t k cls T (MGate.ffPhase c n)
      (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))
      hws.2.2.2 hws'.2.2.2.1 hws'.2.2.2.2 hws'.2.2.2 0 (0 + 0) hsF
      (sf_n3_MKTrAs_measTq P t k 1 cls T c n trivial trivial hws.2.2.2.1 hws'.2.2.2.1 hcT hcC).2 m5
      (sf_m16_h_agree_ffTq t P hP _ c n _ _)
    have m3 := q_seq_MKTrAsTq P hP t k cls T (MGate.unitary (U n))
      (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c)))
      hws.2.2 hws'.2.2.1 hws'.2.2.2 hws'.2.2 _ (0 + (0 + 0)) (fun q hq h => hUav n q hq h)
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.2.1 hws'.2.2.1 _ (hUa n _)) m4
      (sf_m16_h_agree_UTq t P hP _ _ _ _ (hUb n hws.2.2.1))
    have m2 := q_seq_MKTrAsTq P hP t k cls T (MGate.unitary (Gate.H c))
      (MGate.seq (MGate.unitary (U n))
        (MGate.seq (MGate.ffPhase c n) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c))))
      hws.2 hws'.2.1 hws'.2.2 hws'.2 0 _ hsH
      (sf_n3_MKTrAs_unitaryTq P t k 1 cls T _ hws.2.1 hws'.2.1 0 (hH _).1) m3
      (sf_m16_h_agree_HTq t P hP _ c hS _ _)
    exact q_seq_MKTrAsTq P hP t k cls T _ _ hws hws'.1 hws'.2 hws' _ _ (hsupp n)
      (ih hws.1 hws'.1) m2 (sf_m16_h_agree_roundsTq t P hP _ c hS U hUb n _ _)

end Rounds

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## The quotient board as an `MGate` -/

theorem w1GRef_supportTq (hS : SupportStmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5LowererTq t L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) :
    ∀ q ∈ (w1GRef L inst m F).qubitSupport, q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨
      q ∈ (RLr L inst m).work.active.qubits ∨ q = (RLr L inst m).flag ∨ F ≤ q := by
  have h1 := (PQ4.sf_N1_layoutTq t L hL inst m F hodd hF).2
  simp only at h1
  obtain ⟨hnd, hw2, hdw, hlay⟩ := h1
  set S : Set ℕ := {q | q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨
      q ∈ (RLr L inst m).work.active.qubits ∨ q = (RLr L inst m).flag ∨ F ≤ q} with hSdef
  have hint : ∀ a n, F ≤ a → ∀ q ∈ (Reg.interval a n).qubits, q ∈ S := by
    intro a n ha q hq
    simp only [Reg.interval, List.mem_map, List.mem_range] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact Or.inr (Or.inr (Or.inr (by omega)))
  intro q hq
  have : q ∈ S := by
    simp only [w1GRef, w1G, Gate.qubitSupport, Set.mem_union] at hq
    rcases hq with hq | hq
    · refine toGate_support S _ (fun o ho q' hq' => ?_) q hq
      have := hS.1 _ _ _ _ hnd hw2 hdw o ho q' hq'
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · refine winG_support S _ _ (hint _ _ le_rfl) (winG_support S _ _ (hint _ _ (by omega))
        (winG_support S _ _ (hint _ _ (by omega)) (toGate_support S _ (fun o ho q' hq' => ?_)))) q hq
      have := hS.2 _ _ _ _ _ _ _ hlay o ho q' hq'
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at this
      rcases this with ((h | h) | h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h ▸ le_rfl)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · simp only [PQ4.sf_idx, List.mem_map, List.mem_range] at h
        obtain ⟨i, _, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inr (by omega)))
  exact this

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16 AFP12

/-! ## The whole quotient gate: `MKTrAs` with its own ledger budget (lane K's `sf_m16_h_gate`) -/

section Gate
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem q_gate_MKTrAsTq (h3 : Step3Stmt) (h4 : Step4Stmt) (hSu : SupportStmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofTreeShaved P t) (j5Run σ p (RLr (ofTreeShaved P t) inst m)) inst m F)
    (hws : MWorkspaceOK (ofTreeShaved P t) (qMG (ofTreeShaved P t) inst m F))
    (hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F))) :
    sf_n3_MKTrAsTq qs P t (j5Run σ p (RLr (ofTreeShaved P t) inst m)) 1 (j5Classifier (RLr (ofTreeShaved P t) inst m))
      (TQ (RLr (ofTreeShaved P t) inst m) (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay F)
      (qMG (ofTreeShaved P t) inst m F) hws hws'
      (sf_m16_budgetMTq P t (j5Run σ p (RLr (ofTreeShaved P t) inst m)) 1 (j5Classifier (RLr (ofTreeShaved P t) inst m))
        (qMG (ofTreeShaved P t) inst m F) hws) := by
  set L := ofTreeShaved P t with hLdef
  set RL := RLr L inst m with hRL
  set k := j5Run σ p RL with hk
  set T := TQ RL k.lay F with hT
  have hP' : L.policy.Admissible := hP
  have hL : PQ4.sf_J5LowererTq t L := ⟨P, hP, Or.inl rfl⟩
  have hF : PQ4.sf_Below L inst m F := fun q hq => hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hcatF : ∀ q ∈ k.lay.cat.qubits, q < F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hsent : layoutTop RL < sentinel := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hK).1
  have hWd := (sf_N8_widthsTq t P inst m hK).1
  have hscr : 2 ≤ regSize RL.scratch.active := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width]
    unfold Reference.referenceScratchWidth; omega
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout L inst m
  set hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m with hhw
  set hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m with hhs4
  set c := PhaseProductLowerer.Reference.referenceControl L inst m with hcdef
  have hc : c ∈ RL.x.active.qubits := by
    rw [PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m]
    exact List.mem_cons_self ..
  have hcc : ∀ q ∈ k.lay.cat.qubits ++ k.lay.car.qubits, layoutTop RL ≤ q := (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ k.lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hcxo : c ∈ RL.x.ownedQubits := List.mem_append_left _ hc
  have hcF : c < F := hF c (by
    show c ∈ RL.data.ownedQubits ++ RL.work.ownedQubits ++ RL.x.ownedQubits ++ RL.scratch.ownedQubits ++ [RL.flag]
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hcxo)))
  have hcT : c ∉ T := by
    rintro (h | h)
    · exact hdX c hc (Or.inl h)
    · exact absurd h (not_le.mpr hcF)
  have hcC : c ∉ sf16r2_catSet k.lay := fun h => hdX c hc (Or.inr h)
  obtain ⟨hdl, hwl, hfl⟩ := PQ4.sf_below_dwf L inst m F hF
  have hTw : ∀ q, (q ∈ (RL.data.grow 1).active.qubits ∨ q ∈ RL.work.active.qubits ∨ q = RL.flag) →
      q ∉ T ∪ sf16r2_catSet k.lay := by
    intro q hq hq'
    have hqF : q < F := by
      rcases hq with h | h | h
      · exact hdl q h
      · exact hwl q h
      · exact h ▸ hfl
    have ho := sf_w_out RL inst.N hw hs4 hlay k.lay hcc htI q (by
      rcases hq with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
    rcases hq' with ((h | h) | h) | h
    · exact ho.1 h
    · exact ho.2.2 hq h
    · exact absurd h (not_le.mpr hqF)
    · exact ho.2.1 h
  have hTsub : sf_S0 RL k.lay ∪ sf_Shost RL ⊆ T := fun q hq => Or.inl hq
  have hw1sup := w1GRef_supportTq t hSu L hL inst m F hodd hF
  have hGcat : ∀ q ∈ k.lay.cat.qubits, q ∉ (w1GRef L inst m F).qubitSupport := by
    intro q hq h
    have h1 := hcc q (List.mem_append_left _ hq)
    have h2 := hcatF q hq
    rcases hw1sup q h with h' | h' | h' | h'
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inl (sf_grow_owned _ h'))); omega
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h')))); omega
    · have := sf_layoutTop_gt RL q (Or.inr (Or.inr (Or.inr (Or.inr h')))); omega
    · omega
  have hGcl : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (plow (w1GRef L inst m F)) w) := by
    intro w hw'
    rw [plow_w1GRef]
    refine w1_clTq t h3 h4 L hL inst m F hodd hF _ (fun q hq => Or.inl (Or.inr hq)) (fun q hq => ?_) w hw'
    refine ⟨fun h => hTw q (Or.inl h) hq, fun h => hTw q (Or.inr (Or.inr h)) hq⟩
  have hGled : ledgerUnits (plow (w1GRef L inst m F)) = 0 := by rw [plow_w1GRef]; exact ledger_w1Low _ _ _ _ _
  have hcy : c ∉ RL.data.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hcxo (List.mem_append_left _ h)
  have hcw : c ∉ RL.work.active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_work_disjoint hcxo (List.mem_append_left _ h)
  have hcg : c ∉ (RL.data.grow 1).active.qubits := fun h =>
    List.disjoint_left.mp hlay.exponent_data_disjoint hcxo (sf_grow_owned _ h)
  have hcore := fun j (hw' : L.GateWorkspaceOK (qU L inst m F j)) =>
    qcore_KTrATq t (qs := qs) P hP σ p hσ RL _ inst.N c hw hs4 hcy hcw hcg hscr hWd hlay hcxo hsent T hTsub hTw
      (w1GRef L inst m F) (plain_w1GRef L inst m F) (w1GRef_ne_zE L inst m F) hGcat hGled hGcl
      (PQ4.sf_C_core L inst m _) hw'
  have hUav : ∀ j, ∀ q ∈ k.lay.cat.qubits, q ∉ (qU L inst m F j).qubitSupport := by
    intro j q hq h
    have h1 := hcc q (List.mem_append_left _ hq)
    have h' : q < layoutTop RL ∨ q ∈ (w1GRef L inst m F).qubitSupport := qU_supp L inst m F j q h
    rcases h' with h | h
    · omega
    · exact hGcat q hq h
  have hcΛ : c < layoutTop RL := sf_layoutTop_gt RL c (Or.inl hcxo)
  have hH := fun hw' => sf_m16_H_atomTq (qs := qs) P hP t k (j5Classifier RL) T c (by omega) hw'
  have hR := q_rounds_MKTrAsTq (qs := qs) P hP t k (j5Classifier RL) T c (qU L inst m F) hcT hcC hUav hH
    (fun j hw' => (hcore j hw').1) (fun j hw' => (hcore j hw').2) (regSize RL.x.active) hws.2 hws'.2
  have hn2 : ∀ q ∈ RL.data.active.qubits, q ≠ sentinel := fun q hq h => by
    have := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ hq))); omega
  have hi := sf_initY1_zeroTq (qs := qs) P hP t k (j5Classifier RL) (fun _ _ _ => rfl) T RL.data.active hws.1 hn2
  have P2 : sf_Pres qs (T ∪ sf16r2_catSet k.lay) (initY1 RL.data.active) := by
    refine sf_pres_of_write (by simp only [initY1]; split <;> trivial) ?_
    rw [Set.disjoint_left]
    intro q hq hqw
    have hqd : q ∈ RL.data.active.qubits := sf_initY1_writeSupport _ hqw
    have hqg : q ∈ (RL.data.grow 1).active.qubits := by
      simp only [ExtReg.grow, Reg.append, List.mem_append]; exact Or.inl hqd
    exact hTw q (Or.inl hqg) hq
  have T2 : sf_Tr qs L (T ∪ sf16r2_catSet k.lay) (initY1 RL.data.active) (AF.fullBoardAF 1 (initY1 RL.data.active))
      hws.1 (AF.fullBoardAF_wsOK L rfl 1 _ hws.1) :=
    AFP12T.sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _
  have hMT := sf_MTr_unitary (qs := qs) (L := L) hws.1 (AF.fullBoardAF_wsOK L rfl 1 _ hws.1) T2
  have ha := sf_n3_MKTrAs_unitaryTq (qs := qs) P t k 1 (j5Classifier RL) T (initY1 RL.data.active) hws.1
    (hws'.1) 0 hi.1
  have hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ (L.lowerM
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))) hws'.1).lowSupport := by
    intro q hq h
    have h1 := sf16r2_lowerM_supportTq t P _ hws'.1 q h
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    have h3' := Readout.initY1_qubitSupport _ h2
    have h4' := sf_layoutTop_gt RL q (Or.inr (Or.inl (List.mem_append_left _ h3')))
    have h5 := hcc q (List.mem_append_left _ hq)
    omega
  have hT2 : ∀ ψ : MState qs, (∀ r, sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r)) →
      MWorkspaceCleanState qs L (qMG L inst m F) hws ψ →
        (∀ r, sf_Cl qs (T ∪ sf16r2_catSet k.lay)
          ((L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ r)) ∧
        MWorkspaceCleanState qs L
          (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws.2
          ((L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ) := by
    intro ψ hψ hwcs
    obtain ⟨c1, e1⟩ := hMT ψ hψ hwcs.1
    have l1 : (L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (MGate.unitary (initY1 RL.data.active))).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ c1
    have l2 : (L.lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ =
        (MGate.unitary (initY1 RL.data.active)).eval ψ :=
      PhaseProductLowerer.lowerM_eval hP' _ _ _ hwcs.1
    have l3 : (L.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (MGate.unitary (initY1 RL.data.active))) hws'.1).eval ψ =
        (L.lowerM (MGate.unitary (initY1 RL.data.active)) hws.1).eval ψ :=
      l1.trans (e1.trans l2.symm)
    refine ⟨?_, ?_⟩
    · intro r
      have l4 := l1.trans e1
      rw [l4]
      exact sf_pres_cl P2 (hψ r)
    · rw [l3]; exact hwcs.2
  have hseq := sf_n3_MKTrAs_seqTq (qs := qs) P hP t k 1 (j5Classifier RL) T T
    (MGate.unitary (initY1 RL.data.active)) (readoutRounds (qU L inst m F) c (regSize RL.x.active))
    hws hws'.1 hws'.2 0 _ ha hR hfoot hT2 hws'
  have hb : sf_m16_budgetMTq P t k 1 (j5Classifier RL) (qMG L inst m F) hws =
      0 + sf_m16_budgetMTq P t k 1 (j5Classifier RL)
        (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws.2 := by
    have h := sf_m16_budgetM_seqTq P t k 1 (j5Classifier RL)
      (MGate.unitary (initY1 RL.data.active)) (readoutRounds (qU L inst m F) c (regSize RL.x.active)) hws
    have hu := sf_m16_budgetM_unitaryTq P t k 1 (j5Classifier RL) (initY1 RL.data.active) hws.1
    rw [hu, hi.2] at h
    exact h
  rw [hb]
  exact hseq

end Gate

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## The surgery is the lowering of `qMG` (kick form and printed form) -/

section Ref
variable (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m F : ℕ)

/-- **The kick-form quotient board is the kick-form lowering of `qMG`.** -/
theorem quotientK_eqTq (mode : KMode) :
    quotientTreeSemiclassicalK P t σ p inst m F mode =
      lowerMK P t (ofTreeShaved P t) (j5Run σ p (RLr (ofTreeShaved P t) inst m) mode) 1
        (j5Classifier (RLr (ofTreeShaved P t) inst m)) (qMG (ofTreeShaved P t) inst m F)
        (qMG_wsOK (ofTreeShaved P t) inst m F) := by
  have hJ : ∀ j, (ofTreeShaved P t).GateWorkspaceOK (semiclassicalMultipliers inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
      (regSize (RLr (ofTreeShaved P t) inst m).x.active)
      (RLr (ofTreeShaved P t) inst m).data (RLr (ofTreeShaved P t) inst m).work
      (RLr (ofTreeShaved P t) inst m).scratch (RLr (ofTreeShaved P t) inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) j) :=
    fun j => PQ4.sf_C_core (ofTreeShaved P t) inst m _
  unfold quotientTreeSemiclassicalK KickBoards.j5TreeSemiclassicalK
  simp only [ReferenceAF.j5TreeSemiclassicalGate, orderFindingSemiclassical, qMG, lowerMK]
  rw [PQ5.sf_lowerMK_rounds P t (ofTreeShaved P t) _ 1 _ _ _ hJ,
    PQ5.sf_lowerMK_rounds P t (ofTreeShaved P t) _ 1 _ _ _ (qU_wsOK (ofTreeShaved P t) inst m F), surgery_top]
  congr 2
  funext j
  dsimp only [qU, semiclassicalMultipliers]
  refine Eq.trans ?_ (lowerGateK_qCore P t (ofTreeShaved P t) _ 1 _ _ (plain_w1GRef (ofTreeShaved P t) inst m F)
    (w1GRef_ne_zE (ofTreeShaved P t) inst m F) _ _ _ _ _ _ _).symm
  rw [plow_w1GRef, PQ5.sf_C2_N7c P t (ofTreeShaved P t) _ 1 _ _ _ _ _ _ _ _ _ _ (hJ j)]
  rfl

/-- **The printed quotient board is the printed lowering of `qMG`.** -/
theorem quotientP_eqTq (hws : MWorkspaceOK (ofTreeShaved P t)
    (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F))) :
    quotientTreeSemiclassical P t inst m F =
      (ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F)) hws := by
  have hJws := ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _
    (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m
      (regSize (RLr (ofTreeShaved P t) inst m).x.active))
  obtain ⟨hI, hR, -, e2⟩ := PQ4.sf_N8b_surgery_top (ofTreeShaved P t) (w1Ref (ofTreeShaved P t) inst m F) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
    (regSize (RLr (ofTreeShaved P t) inst m).x.active)
    (RLr (ofTreeShaved P t) inst m).data (RLr (ofTreeShaved P t) inst m).work
    (RLr (ofTreeShaved P t) inst m).scratch (RLr (ofTreeShaved P t) inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) hJws
  have hmap : ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F) =
      MGate.seq (MGate.unitary (AF.fullBoardAF 1 (initY1 (RLr (ofTreeShaved P t) inst m).data.active)))
        (readoutRounds (fun j => AF.fullBoardAF 1 (qU (ofTreeShaved P t) inst m F j))
          (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
          (regSize (RLr (ofTreeShaved P t) inst m).x.active)) := by
    simp only [qMG, ReferenceAF.mapUnitary]
    rw [PhaseProductLowerer.ReferenceAF.mapUnitary_readoutRounds (AF.fullBoardAF 1) (fun q => rfl) rfl]
  have e0 : quotientTreeSemiclassical P t inst m F = qSurgery (w1Ref (ofTreeShaved P t) inst m F)
      ((ofTreeShaved P t).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical inst.a inst.N (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)
          (regSize (RLr (ofTreeShaved P t) inst m).x.active)
          (RLr (ofTreeShaved P t) inst m).data (RLr (ofTreeShaved P t) inst m).work
          (RLr (ofTreeShaved P t) inst m).scratch (RLr (ofTreeShaved P t) inst m).flag
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m))) hJws) := rfl
  rw [e0, e2]
  revert hws
  rw [hmap]
  intro hws
  show MLowGate.seq (MLowGate.unitary _) _ =
    MLowGate.seq (MLowGate.unitary ((ofTreeShaved P t).lowerGate _ hws.1)) (lowerM (ofTreeShaved P t) _ hws.2)
  rw [PhaseProductLowerer.lowerGate_congr (ofTreeShaved P t) rfl hI hws.1]
  congr 1
  refine roundsP_surgery (ofTreeShaved P t) (w1Ref (ofTreeShaved P t) inst m F) _ _ _ (fun j hJ hQ => ?_) _ hR hws.2
  dsimp only [qU, semiclassicalMultipliers] at hJ hQ ⊢
  obtain ⟨h1, h2, h3, h4, h5, hs⟩ := PQ4.sf_core_shape (ofTreeShaved P t) _ inst.N _ _ _ _ _ _ _ hJ
  obtain ⟨g1, g2, g5, eq⟩ := lowerGate_fba_qCore (ofTreeShaved P t) _ (plain_w1GRef (ofTreeShaved P t) inst m F)
    (w1GRef_ne_zE (ofTreeShaved P t) inst m F) _ _ _ _ _ _ hQ
  rw [eq, replace34, hs, plow_w1GRef]

end Ref

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-! ## The lowered quotient run is clean (`semiclassical_clean` with W1 for Steps 3-4) -/

section Clean
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

set_option maxHeartbeats 2000000 in
theorem lcr_qUTq (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5LowererTq t L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) (j : ℕ)
    (hws : L.GateWorkspaceOK (qU L inst m F j)) (φ : qs.State) (hφ : PQ4.sf_Inv qs L inst m F φ) :
    PhaseProductLowerer.LoweredCleanResult qs L (PQ4.sf_Inv qs L inst m F) (qU L inst m F j) hws φ := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hneed : L.need = AF.zeroNeed := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> rfl
  set c' := (inst.a ^ (2 ^ (regSize (RLr L inst m).x.active - 1 - j))) % inst.N with hc'
  obtain ⟨hr1, hr2, hr5⟩ := PQ4.sf_C_lr125 (qs := qs) L hP (RLr L inst m).data (RLr L inst m).work
    (RLr L inst m).scratch c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m) (RLr L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  have hn := Readout.cmodMul_noIdeal (cm := c') (N := inst.N)
    (c := PhaseProductLowerer.Reference.referenceControl L inst m) (flag := (RLr L inst m).flag)
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  unfold CmodMulInPlaceCore at hn
  obtain ⟨n1, n2, -, -, n5⟩ := hn
  obtain ⟨ws1, ws2, -, -, ws5⟩ := SF16.sf_w_steps c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
    (_root_.Shor.step5Constant c' inst.N) (RLr L inst m).data (RLr L inst m).work (RLr L inst m).scratch
    (RLr L inst m).flag (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  obtain ⟨hdl, hwl, hfl⟩ := PQ4.sf_below_dwf L inst m F hF
  have hlt : ∀ q, (q ∈ ((RLr L inst m).data.grow 1).active.qubits ∨ q ∈ (RLr L inst m).work.active.qubits ∨
      q = (RLr L inst m).flag) → q < F := by
    rintro q (h | h | h)
    · exact hdl q h
    · exact hwl q h
    · exact h ▸ hfl
  have hws' : L.GateWorkspaceOK (Gate.seq (_root_.Shor.step1 c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
      (RLr L inst m).data (RLr L inst m).work (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))
      (Gate.seq (_root_.Shor.step2 inst.N (RLr L inst m).data (RLr L inst m).work
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))
        (Gate.seq (w1GRef L inst m F) (_root_.Shor.step5 (_root_.Shor.step5Constant c' inst.N) inst.N
          (PhaseProductLowerer.Reference.referenceControl L inst m) (RLr L inst m).data (RLr L inst m).work
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m))))) := hws
  -- one round's round shape, for W1 = Steps 3-4 (`sf_N5_w1_eq_steps34Tq t`)
  obtain ⟨u1, u2, u3, u4, u5, hu, -⟩ := PQ4.sf_Nshape_roundTq t L hL inst m c'
    (AF.fullBoardAF_wsOK L hneed 1 _ (PQ4.sf_C_core L inst m c'))
  have l1 := lcr_inv (qs := qs) L hP inst m F _ n1 (fun q hq => hlt q (ws1 q hq)) hws'.1 φ hφ (hr1 hws'.1 φ hφ.1)
  set φ1 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.1) φ with hφ1
  have l2 := lcr_inv (qs := qs) L hP inst m F _ n2 (fun q hq => hlt q (ws2 q hq)) hws'.2.1 φ1 l1.2
    (hr2 hws'.2.1 φ1 l1.2.1)
  set φ2 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.2.1) φ1 with hφ2
  have lW : PhaseProductLowerer.LoweredCleanResult qs L (PQ4.sf_Inv qs L inst m F) (w1GRef L inst m F) hws'.2.2.1 φ2 := by
    refine ⟨gwcs_plain L (plain_w1GRef L inst m F) _ _, ?_⟩
    rw [lowerGate_plain L (plain_w1GRef L inst m F), plow_w1GRef]
    exact (PQ4.sf_N5_w1_eq_steps34Tq t h3 h4 L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu φ2 l2.2).2
  set φ3 := LowerGateClass.evalL (qs := qs) (L.lowerGate _ hws'.2.2.1) φ2 with hφ3
  have l5 := lcr_inv (qs := qs) L hP inst m F _ n5 (fun q hq => hlt q (ws5 q hq)) hws'.2.2.2 φ3 lW.2
    (hr5 hws'.2.2.2 φ3 lW.2.1)
  exact PhaseProductLowerer.LoweredCleanResult.seq hws φ l1 (PhaseProductLowerer.LoweredCleanResult.seq hws'.2 φ1 l2
    (PhaseProductLowerer.LoweredCleanResult.seq hws'.2.2 φ2 lW l5))

variable [MeasureClass qs]

theorem rounds_cleanTq (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5LowererTq t L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F) :
    ∀ (n : ℕ) (hws : MWorkspaceOK L (readoutRounds (qU L inst m F)
      (PhaseProductLowerer.Reference.referenceControl L inst m) n)),
    PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F)
      (readoutRounds (qU L inst m F) (PhaseProductLowerer.Reference.referenceControl L inst m) n) hws := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hoff := Readout.offClean_of_layout hl
  have hcF : PhaseProductLowerer.Reference.referenceControl L inst m ∉ {q | F ≤ q} := by
    intro hc
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m
    have hmem : PhaseProductLowerer.Reference.referenceControl L inst m ∈ (RLr L inst m).x.ownedQubits :=
      List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self)
    have := hF _ (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)))
    exact absurd hc (not_le.mpr this)
  have hH : ∀ h : L.GateWorkspaceOK (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)),
      PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F)
        (.unitary (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m))) h :=
    fun h => PhaseProductLowerer.MCleanPreserving.free hP (WorkspaceFree.H _) h fun φ hφ =>
      ⟨Readout.cleanState_H hoff hφ.1, AFP12.sf_pres_cl (AFP12.sf_pres_of_write (U := Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) trivial (by
        rw [Set.disjoint_left]
        intro q hq hq'
        simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hq'
        exact hcF (hq' ▸ hq))) hφ.2⟩
  intro n
  induction n with
  | zero =>
      intro hws
      exact PhaseProductLowerer.MCleanPreserving.free hP WorkspaceFree.id hws fun φ hφ => by rw [qs.eval_id]; exact hφ
  | succ k ih =>
      intro hws
      refine PhaseProductLowerer.MCleanPreserving.seq hws (ih hws.1) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ (hH _) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ ?_ ?_
      · exact PhaseProductLowerer.MCleanPreserving.unitary _ fun φ hφ => lcr_qUTq t h3 h4 L hL inst m F hodd hF k _ φ hφ
      refine PhaseProductLowerer.MCleanPreserving.seq _ (PhaseProductLowerer.MCleanPreserving.ffPhase _ fun θ _ hφ =>
        ⟨Readout.cleanState_Phase θ hφ.1, AFP12.sf_cl_evalL_phase _ _ hφ.2⟩) ?_
      refine PhaseProductLowerer.MCleanPreserving.seq _ (hH _) ?_
      exact PhaseProductLowerer.MCleanPreserving.measureReset hP _ ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
        fun b _ hφ => ⟨Readout.cleanState_measureResetBranch hoff b hφ.1, AFP12.sf_cl_measureResetBranch hcF b hφ.2⟩

/-- **`MWorkspaceCleanState` of the quotient gate from the all-zero ket.** -/
theorem qMG_cleanTq (h3 : Step3Stmt) (h4 : Step4Stmt) (L : PhaseProductLowerer) (hL : PQ4.sf_J5LowererTq t L)
    (inst : ShorOrderFindingInstance) (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : PQ4.sf_Below L inst m F)
    (hws : MWorkspaceOK L (qMG L inst m F)) :
    MWorkspaceCleanState qs L (qMG L inst m F) hws (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  obtain ⟨hinit, -⟩ := PQ4.sf_N10_startTq t (qs := qs) L hL inst m F hodd hF
    (by show L.GateWorkspaceOK (AF.fullBoardAF 1 (initY1 (RLr L inst m).data.active))
        rw [AFP12.sf_fullBoardAF_initY1]; exact hws.1)
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m
  obtain ⟨hdl, -, -⟩ := PQ4.sf_below_dwf L inst m F hF
  have hall : PhaseProductLowerer.MCleanPreserving L (PQ4.sf_Inv qs L inst m F) (qMG L inst m F) hws :=
    PhaseProductLowerer.MCleanPreserving.seq hws
      (PhaseProductLowerer.MCleanPreserving.free hP (workspaceFree_initY1 _) hws.1 fun φ hφ =>
        ⟨Readout.cleanState_initY1 (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hφ.1,
          AFP12.sf_pres_cl (AFP12.sf_pres_of_write (by simp only [initY1]; split <;> trivial) (by
            rw [Set.disjoint_left]
            intro q hq hq'
            have hqd := AFP12.sf_initY1_writeSupport _ hq'
            have : q ∈ ((RLr L inst m).data.grow 1).active.qubits := by
              simp only [ExtReg.grow, Reg.append, List.mem_append]; exact Or.inl hqd
            exact absurd (hdl q this) (not_lt.mpr hq))) hφ.2⟩)
      (rounds_cleanTq t h3 h4 L hL inst m F hodd hF _ hws.2)
  exact (hall _ hinit).1

end Clean

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient.PQ5c

variable (t : ShorLoweringTree)

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-! ## Assembly -/

section Assembly
variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

/-- The kick distance of the quotient board (lane K's `sf_m16_assemblyTq t`). -/
theorem q_assemblyTq (h3 : Step3Stmt) (h4 : Step4Stmt) (hSu : SupportStmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofTreeShaved P t) (j5Run σ p (RLr (ofTreeShaved P t) inst m)) inst m F) :
    Readout.l2 (regSize (RLr (ofTreeShaved P t) inst m).x.active)
      ((quotientTreeSemiclassicalK P t σ p inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis)))) -
        (quotientTreeSemiclassical P t inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) ≤
      epsOf p (ledgerUnitsM (quotientTreeSemiclassicalK P t σ p inst m F .ledger)) := by
  have hL : PQ4.sf_J5LowererTq t (ofTreeShaved P t) := ⟨P, hP, Or.inl rfl⟩
  have hF : PQ4.sf_Below (ofTreeShaved P t) inst m F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hws := qMG_wsOK (ofTreeShaved P t) inst m F
  have hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _ hws
  have hfit : LayoutFits (sf_catForm σ) p (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_AttK qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_AttK qs (j5Run σ p (RLr (ofTreeShaved P t) inst m))
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hcl : ∀ r, AFP12.sf_Cl qs
      (TQ (RLr (ofTreeShaved P t) inst m) (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay F ∪
        sf16r2_catSet (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hwcs := qMG_cleanTq t (qs := qs) h3 h4 (ofTreeShaved P t) hL inst m F hodd hF hws
  have h := q_gate_MKTrAsTq t (qs := qs) h3 h4 hSu P hP σ p hσ inst m hK F hodd hW1 hws hws' _ hcl hwcs 0
  rw [zero_add, qMG_numMeas, Readout.l2_init, ket_norm_one, mul_one] at h
  rw [quotientK_eqTq t P σ p inst m F .gadget, quotientP_eqTq t P inst m F hws', hinit,
    quotientK_eqTq t P σ p inst m F .ledger]
  exact h

/-- The printed quotient board from the catalyst's start state meets the reference bound. -/
theorem q_printed_successTq (h3 : Step3Stmt) (h4 : Step4Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p)
    (m : ℕ) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (hK : KickSizeOK inst m) (F : ℕ) (hodd : inst.N % 2 = 1)
    (hW1 : W1Above (ofTreeShaved P t) (j5Run σ p (RLr (ofTreeShaved P t) inst m)) inst m F) :
    _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (regSize (RLr (ofTreeShaved P t) inst m).x.active) (ord inst.a inst.N inst.coprime)
        (2 ^ regSize (RLr (ofTreeShaved P t) inst m).x.active)
        ((quotientTreeSemiclassical P t inst m F).eval
          (MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) := by
  have hF : PQ4.sf_Below (ofTreeShaved P t) inst m F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_left _ hq))
  have hcatF : ∀ q ∈ (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay.cat.qubits, q < F := fun q hq =>
    hW1 q (List.mem_append_left _ (List.mem_append_right _ hq))
  have hcc : ∀ q ∈ (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay.cat.qubits ++
      (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay.car.qubits, layoutTop (RLr (ofTreeShaved P t) inst m) ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have hL : PQ4.sf_J5LowererTq t (ofTreeShaved P t) := ⟨P, hP, Or.inl rfl⟩
  have hfit : LayoutFits (sf_catForm σ) p (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay :=
    sf16r2_catForm_fits σ p hσ _ _
  have hrun : runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis)) =
      sf16r2_Att qs (sf_catForm σ) p (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have hinit : MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis))) =
      fun r => sf16r2_Att qs (sf_catForm σ) p (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    funext r
    rw [hrun]
    unfold MState.init
    split
    · rfl
    · exact (map_zero _).symm
  have hws := qMG_wsOK (ofTreeShaved P t) inst m F
  have hws' : MWorkspaceOK (ofTreeShaved P t) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (qMG (ofTreeShaved P t) inst m F)) :=
    ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _ hws
  have hw1sup := w1GRef_supportTq t supportStmt (ofTreeShaved P t) hL inst m F hodd hF
  have hsupp : ∀ q ∈ (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay.cat.qubits,
      q ∉ (quotientTreeSemiclassical P t inst m F).lowSupport := by
    intro q hq hq'
    rw [quotientP_eqTq t P inst m F hws'] at hq'
    have h1 := sf16r2_lowerM_supportTq t P _ hws' q hq'
    have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
    refine qMG_avoid (ofTreeShaved P t) inst m F _ (fun q hq => ⟨hcc q (List.mem_append_left _ hq), fun h => ?_⟩) q hq h2
    have hqF := hcatF q hq
    have hqT := hcc q (List.mem_append_left _ hq)
    rcases hw1sup q h with h' | h' | h' | h'
    · have := sf_layoutTop_gt (RLr (ofTreeShaved P t) inst m) q (Or.inr (Or.inl (sf_grow_owned _ h'))); omega
    · have := sf_layoutTop_gt (RLr (ofTreeShaved P t) inst m) q
        (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h')))); omega
    · have := sf_layoutTop_gt (RLr (ofTreeShaved P t) inst m) q (Or.inr (Or.inr (Or.inr (Or.inr h')))); omega
    · omega
  have hcomm := sf16r2_Att_comm_M_proof (qs := qs) (sf_catForm σ) p
    (j5Run σ p (RLr (ofTreeShaved P t) inst m)).lay (quotientTreeSemiclassical P t inst m F) hsupp
    (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))
  have htr := AFP12T.sf_semiclassical_transport (qs := qs) P t hP inst m
  have hcl := sf_n3_semi_cat_cleanTq t (qs := qs) P hP σ p hσ inst m hK
  have heq := PQ4.sf_N11_eq_policyTq t (qs := qs) h3 h4 P hP inst m F hodd hF
  have hprob : ∀ rec, recordProb
      ((quotientTreeSemiclassical P t inst m F).eval
        (MState.init (runState qs (j5Run σ p (RLr (ofTreeShaved P t) inst m)) (RegEncoding.zero (Basis := qs.Basis))))) rec =
      recordProb ((quotientTreeSemiclassical P t inst m F).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) rec := by
    intro rec
    rw [hinit, hcomm]
    unfold recordProb
    rw [sf16r2_Att_norm _ _ _ hfit _ (by rw [heq, htr]; exact hcl rec)]
  rw [Readout.probability_of_success_M_congr _ _ _ _ _ hprob]
  exact quotientTreeSemiclassicalCorrect P t hP qs m T hT inst F hodd hF

end Assembly

end Shor.AF.Quotient.PQ5c

namespace Shor.AF.Quotient

open KickForm KickLower KickBoards KickCert PhaseProductLowerer SF16

/-- **P-Q5 claim C1, tree: the tree kick-form quotient board's success bound**, the workbench statement, closed
(lane K's K5 transport twinned for `ofTreeShaved P t`, P-Q4's tree board). -/
theorem quotientTreeSemiclassicalKickCorrect (P : ShorLoweringPolicy) (t : ShorLoweringTree) : QuotientTreeSemiclassicalKickCorrectStmt P t := by
  intro hP σ p hσ _hfam qs _ _ _ _ m T hT inst F hodd hK RL hW1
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

end Shor.AF.Quotient


namespace Shor.AF.Quotient.PQ5

open PhaseProductLowerer

/-! ## The tree twin of C2 (`ofTreeShaved P t`, products through `t`) -/

theorem lowerGateRecK_treeSignedPlanOf (P : ShorLoweringPolicy)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      KickLower.lowerGateRecK (P := P) hS hC (AF.treeSignedPlanOf P t phi x z n) = hS phi x z := by
  intro t phi x z n
  cases t with
  | leaf => rfl
  | bands => exact QubitCount.PQ5.lowerGateRecK_signedPlanOf P hS hC phi x z n _ rfl
  | node band arity children =>
    simp only [AF.treeSignedPlanOf]
    split
    · rfl
    · split <;> rfl

theorem hmidT (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) :
    ∀ phi x z, KickLower.lowerGateRecK (P := P) hS hC ((ofTreeShaved P t).plan phi x z) = hS phi x z :=
  fun phi x z => lowerGateRecK_treeSignedPlanOf P hS hC t phi x z _

set_option hygiene false in
/-- The reference layout of the policy lowerer at precision level `m2048`. -/
local notation "sfRLt" =>
  PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
/-- The reference layout of the policy lowerer at an arbitrary level `m`. -/
local notation "sfRLmt" => PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m

set_option hygiene false in
/-- The control qubit of the 2048-bit layout. -/
local notation "sfCt" =>
  PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst _root_.Shor.Reference.m2048

set_option hygiene false in
/-- The kick run of profile `d` on the 2048-bit layout. -/
local notation "sfKt" => KickBoards.j5Run (profileScopes d) p sfRLt

set_option hygiene false in
/-- The start live set of the C2 statement: base set and catalyst. -/
local notation "sfL0t" =>
  (quotientBaseSet sfCt (sfRLt).data (sfRLt).work (sfRLt).flag ∪ regQubitSet (sfKt).lay.cat)

/-- **C2-N3.** The 2048-bit numerals and the live-set facts every later node needs, from the `F` hypothesis:
`|L0| = 4398 + W`; the multiplier space of `L0` (the scratch is idle: an empty scratch register); `m >= 1` rounds;
`work` has 2347 qubits; the catalyst is inside `L0`, the carries are outside `L0` and the reserves; W1's layout
is a `Step4Layout` whose clean qubits `F..F+13` are outside `L0`. -/
theorem sf_C2_N3T (P : ShorLoweringPolicy) (t : ShorLoweringTree) (_hAdm : P.Admissible) (d : _root_.Shor.FullRunDesign)
    (hd : d ∈ kickProfiles) (p : KickLower.KParams) (hW4 : 4 ≤ p.W) (inst : ShorOrderFindingInstance)
    (F : ℕ) (hN : _root_.Shor.Is2048Bit inst.N) (hOdd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++ (sfKt).lay.cat.qubits ++
      (sfKt).lay.car.qubits, q < F) :
    (sfL0t).card = 4398 + p.W ∧
    QubitCount.MulSpace (sfRLt).data (sfRLt).work (ExtReg.ofReg Reg.empty) (sfRLt).flag sfCt (sfL0t) ∧
    0 < regSize (sfRLt).x.active ∧
    0 < regSize (sfRLt).data.active ∧
    regSize (sfRLt).work.active = 2347 ∧
    sf_KFits p (sfKt).lay (sfL0t)
      (regQubitSet ((sfRLt).data.grow 1).reserve ∪ regQubitSet (sfRLt).work.reserve) ∧
    Step4Layout inst.N ((sfRLt).data.grow 1).active.qubits (sfRLt).work.active.qubits (sfRLt).flag F (F + 1)
      ((List.range (indexWidth (sfRLt).work.active.qubits.length)).map (· + (F + 2))) ∧
    (∀ q ∈ ((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag], q ∈ sfL0t) ∧
    (∀ q, F ≤ q → q < F + 2 + indexWidth (sfRLt).work.active.qubits.length → q ∉ sfL0t) := by
  obtain ⟨hdW, hwW, hsW, hxW⟩ := QubitCount.reference_widths_2048 hN
  have hlayOK := PhaseProductLowerer.Reference.reference_layoutOK (L := ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceOrderFindingSpaceLayout (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hmod := hlayOK.modMul
  have hs4 := hlayOK.step4Workspace
  obtain ⟨hxy, hxw, hxs, hyw, hys, hws, hfx, hfy, hfw, hfs⟩ := QubitCount.base_facts hmod hs4 hlay
  obtain ⟨hσw, hσd, hσo, hany⟩ := sf_C2_N1 d hd
  obtain ⟨hcat, hcar, -, -, hcw, hcarw, -, -, -⟩ := sf_C2_N2 (profileScopes d) hany p (sfRLt) .gadget
  have hxpos := PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
  have hcx : sfCt ∈ regQubitSet (sfRLt).x.active := by
    rw [QubitCount.mem_regQubitSet]
    have := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofTreeShaved P t) inst _root_.Shor.Reference.m2048
    rw [this]; exact List.mem_cons_self
  have hdw : regSize (sfRLt).data.active = 2048 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdW
  have hww : regSize (sfRLt).work.active = 2347 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_work_width]
    have := hwW
    unfold _root_.Shor.Reference.referenceWorkWidth at this
    exact this
  have hcap1 : (sfRLt).data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hdg : regSize ((sfRLt).data.grow 1).active = 2049 := by
    have := ExtReg.width_grow (sfRLt).data 1 hcap1
    show ((sfRLt).data.grow 1).width = 2049
    rw [this]; show regSize (sfRLt).data.active + 1 = 2049
    omega
  have htop := sf_N3_top (sfRLt)
  have hcatq : ∀ q ∈ regQubitSet (sfKt).lay.cat, KickBoards.layoutTop (sfRLt) ≤ q ∧
      q < KickBoards.layoutTop (sfRLt) + p.W := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcat, sf_N3_interval_mem] at hq
    exact hq
  have hcarq : ∀ q ∈ regQubitSet (sfKt).lay.car, KickBoards.layoutTop (sfRLt) + p.W ≤ q := by
    intro q hq
    rw [QubitCount.mem_regQubitSet, hcar, sf_N3_interval_mem] at hq
    exact hq.1
  obtain ⟨hcard, hMul⟩ := sf_N3_gen (sfRLt).x (sfRLt).data (sfRLt).work (sfRLt).flag sfCt
    (KickBoards.layoutTop (sfRLt)) (sfKt).lay.cat hcx hcap1 hxy hxw hyw hfx hfy hfw
    (fun q hq => (hcatq q hq).1) htop
  have hLsub : ∀ q ∈ sfL0t, q ∈ layoutQubits (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 ++
      (sfKt).lay.cat.qubits ++ (sfKt).lay.car.qubits := by
    intro q hq
    simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton, QubitCount.mem_regQubitSet] at hq
    have hyA := QubitCount.yGrow_active_sub (sfRLt).data
    have hiff : ∀ e : ExtReg, ∀ q, q ∈ QubitCount.ownSet e → q ∈ e.ownedQubits := fun e q h =>
      (sf_N3_own_mem e q).1 h
    simp only [layoutQubits, List.mem_append, List.mem_singleton]
    have hdq : ∀ q, q ∈ regQubitSet ((sfRLt).data.grow 1).active → q ∈ (sfRLt).data.ownedQubits := fun q h =>
      hiff _ _ (hyA h)
    have hwq : ∀ q, q ∈ regQubitSet (sfRLt).work.active → q ∈ (sfRLt).work.ownedQubits := fun q h =>
      hiff _ _ (QubitCount.active_sub_own _ h)
    have hxq : ∀ q, q ∈ regQubitSet (sfRLt).x.active → q ∈ (sfRLt).x.ownedQubits := fun q h =>
      hiff _ _ (QubitCount.active_sub_own _ h)
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hxq q (hq ▸ hcx))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hdq q (QubitCount.mem_regQubitSet.2 hq)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hwq q (QubitCount.mem_regQubitSet.2 hq)))))))
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr hq)
  have hLtop : ∀ q ∈ sfL0t, q < KickBoards.layoutTop (sfRLt) + p.W := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · have hyA := QubitCount.yGrow_active_sub (sfRLt).data
      have := htop q (by
        simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hq
        rcases hq with ((hq | hq) | hq) | hq
        · exact Or.inl (hq ▸ QubitCount.active_sub_own _ hcx)
        · exact Or.inr (Or.inl (hyA hq))
        · exact Or.inr (Or.inr (Or.inl (QubitCount.active_sub_own _ hq)))
        · exact Or.inr (Or.inr (Or.inr hq)))
      omega
    · exact (hcatq q hq).2
  have hlive : ∀ q ∈ ((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag], q ∈ sfL0t := by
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
    · have hyR := QubitCount.yGrow_reserve_sub (sfRLt).data
      rcases Finset.mem_union.1 hq with hq | hq
      · have := htop q (Or.inr (Or.inl (hyR hq))); omega
      · have := htop q (Or.inr (Or.inr (Or.inl (QubitCount.reserve_sub_own _ hq)))); omega
  · have hlt : ∀ q ∈ ((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag], q < F :=
      fun q hq => hF q (hLsub q (hlive q hq))
    have hnd1 : (((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag]).Nodup := by
      have hyA := QubitCount.yGrow_active_sub (sfRLt).data
      rw [List.nodup_append]
      refine ⟨List.nodup_append.2 ⟨((sfRLt).data.grow 1).active.nodup, (sfRLt).work.active.nodup, ?_⟩,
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
    have hnd2 : ([F, F + 1] ++ (List.range (indexWidth (sfRLt).work.active.qubits.length)).map (· + (F + 2))).Nodup := by
      rw [List.nodup_append]
      refine ⟨by simp, (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at ha hb
      obtain ⟨i, _, rfl⟩ := hb
      omega
    have hgt1 : 1 < inst.N := lt_of_lt_of_le (Nat.one_lt_two_pow (by norm_num)) hN.1
    have hdl : ((sfRLt).data.grow 1).active.qubits.length = 2049 := hdg
    have hwl : (sfRLt).work.active.qubits.length = 2347 := hww
    refine ⟨?_, by simp, by rw [hdl]; norm_num, by rw [hwl]; norm_num, by rw [hdl, hwl]; norm_num,
      hOdd, hgt1, by rw [hdl, show 2049 - 1 = 2048 from rfl]; exact hN.2⟩
    have heq : ((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag, F, F + 1] ++
        (List.range (indexWidth (sfRLt).work.active.qubits.length)).map (· + (F + 2)) =
        (((sfRLt).data.grow 1).active.qubits ++ (sfRLt).work.active.qubits ++ [(sfRLt).flag]) ++
        ([F, F + 1] ++ (List.range (indexWidth (sfRLt).work.active.qubits.length)).map (· + (F + 2))) := by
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


/-- **sf_kickExistsT (N6b core).** A kick-form product of a nonzero angle on two operands of width at least 2
contains a kick (lane K's `SF17.sf_N9_prodOps`, on a fresh transient: an uncontrolled stream never names it), so its
peak reaches `|L| + (W - 2)`: the carries' window opens around that kick. -/
theorem sf_kickExistsT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (m : NegationMethod) (p : KickLower.KParams)
    (lay : KickLower.KLayout) (tI j : ℕ) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hx : regQubitSet x.active ⊆ L) (hz : regQubitSet z.active ⊆ L) (hfit : sf_KFits p lay L ∅)
    (hphi : phi ≠ 0) (hx2 : 2 ≤ x.width) (hz2 : 2 ≤ z.width) (hd : ExtReg.OwnedDisjoint x z) :
    L.card + (p.W - 2) ≤ QubitCount.peak (QubitCount.scratchFor m)
      (KickLower.lowerPhaseProductK P t (.gadget p lay) ((KickForm.Form.b2r j).config p tI) phi x z) true L := by
  set cfg := (KickForm.Form.b2r j).config p tI with hcfg
  obtain ⟨t0, ht0⟩ := Infinite.exists_notMem_finset (x.ownedQubits ++ z.ownedQubits).toFinset
  have ht0x : t0 ∉ x.ownedQubits := fun h => ht0 (by simp [h])
  have ht0z : t0 ∉ z.ownedQubits := fun h => ht0 (by simp [h])
  have hh : KickLower.ProdHyps { cfg with t := t0 } none x z := ⟨hd, (fun c hc => by cases hc), ht0x, ht0z⟩
  obtain ⟨o, ho, hk⟩ := SF17.sf_N9_prodOps P hAdm t { cfg with t := t0 } none phi x z hh hphi
    (by omega) (by omega)
  have ho' : o ∈ KickLower.prodOps P t cfg none phi x z := by
    unfold KickLower.prodOps at ho ⊢
    rwa [sf5_lowKOps_t] at ho
  have hsup : ∀ o ∈ KickLower.prodOps P t cfg none phi x z, o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ L) ∧
      ∀ Q sg c, o = KickForm.KOp.kreg Q sg c → Q ≠ [] := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := sf5_prodOps_supp P t cfg phi x z o ho
    refine ⟨h1, fun q hq => ?_, fun Q sg c hQ => (h3 Q sg c hQ).1⟩
    rcases h2 q hq with h | h
    · exact hx (by simpa [regQubitSet] using h)
    · exact hz (by simpa [regQubitSet] using h)
  have hafter : ∀ g ∈ (KickLower.prodOps P t cfg none phi x z).map (KickLower.lowPrim (.gadget p lay)),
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
theorem sf_C2_N6_coreT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) :
    QubitCount.after (KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h) true L = L ∧
    QubitCount.peak (QubitCount.scratchFor P.negation) (KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h) true L
      = L.card + (if 2 ≤ r.width then 2 + (k.p.W - 2) else 0) ∧
    QubitCount.WellFormed (KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h) true L := by
  have hS_eq : KickLower.prodS P t (ofTreeShaved P t) k s
      = fun phi x z => KickLower.lowerPhaseProductK P t (.gadget k.p k.lay)
          ((KickForm.Form.b2r j).config k.p k.lay.tIdle) phi x z := by
    unfold KickLower.prodS; rw [hσ]
    simp [KickLower.KRun.real, hmode]
  have hQ : KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h
      = KickLower.lowerQFTPlanK (KickLower.prodS P t (ofTreeShaved P t) k s)
          (KickLower.prodC P t (ofTreeShaved P t) k s) ((ofTreeShaved P t).reserveQftPlan r h) := by
    unfold KickLower.lowerQFTK; rw [hσ]
  have hmid := hmidT P t (KickLower.prodS P t (ofTreeShaved P t) k s)
    (KickLower.prodC P t (ofTreeShaved P t) k s)
  have hW : QubitCount.PQ5.MidWalkK (ofTreeShaved P t) (KickLower.prodS P t (ofTreeShaved P t) k s) (k.p.W - 2)
      (regQubitSet k.lay.cat) (regQubitSet k.lay.car) := by
    intro hP phi x z hws hphi h1 h2 Ls hx hz hresL hCs hKs
    rw [hS_eq]
    have hfit' : sf_KFits k.p k.lay Ls ∅ :=
      ⟨hfit.1, hfit.2.1, hfit.2.2.1, hCs, by simpa using hKs.symm⟩
    obtain ⟨hwf, haf, hpk⟩ := sf_C2_N5 P t P.negation k.p k.lay k.lay.tIdle j phi x z Ls hx hz
      (lt_of_lt_of_le two_pos h1) (lt_of_lt_of_le two_pos h2) hfit'
    exact ⟨haf, le_antisymm hpk (sf_kickExistsT P t hAdm P.negation k.p k.lay k.lay.tIdle j phi x z Ls hx hz hfit' hphi
      h1 h2 hws.owned_disjoint), hwf⟩
  rw [hQ]
  exact QubitCount.PQ5.qftPeak_claimK (ofTreeShaved P t) _ _ (k.p.W - 2) _ _ hmid hW hAdm r h L hr hres
    hfit.2.2.2.1 hfit.2.2.2.2.symm


/-- **C2-N6.** The kicked QFT of a register whose active part is live and whose reserve is not: returns `L`,
peaks `2 + (W-2) = W` above it (two extension bits plus the carries) once the width is `>= 2`. -/
theorem sf_C2_N6T (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h) L
      (if 2 ≤ r.width then k.p.W else 0) := by
  obtain ⟨a, p, w⟩ := sf_C2_N6_coreT P t hAdm k s j hσ hmode r h L hr hres hfit
  refine ⟨w, a, ?_⟩
  rw [p]
  have := hfit.1
  split <;> omega


/-- **C2-N6b.** The lower bound: a kick fires inside the extension window, for every admissible `P`. -/
theorem sf_C2_N6bT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (k : KickLower.KRun) (s : KickLower.KScope)
    (j : ℕ) (hσ : k.σ s = some (.b2r j)) (hmode : k.mode = .gadget) (r : ExtReg)
    (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits k.p k.lay L (regQubitSet r.reserve)) (hw : 2 ≤ r.width) :
    L.card + k.p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerQFTK P t (ofTreeShaved P t) k s r h) true L := by
  obtain ⟨_, p, _⟩ := sf_C2_N6_coreT P t hAdm k s j hσ hmode r h L hr hres hfit
  rw [p, ite_eq_left hw]
  have := hfit.1
  omega


theorem sf8_opLow_usedT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : Finset ℕ) (o : AF.Op) (h : AF.OpLive L o) :
    (AF.opLow (ofTreeShaved P t) o).usedQubits ⊆ L := by
  cases o with
  | cnot c t => exact h.elim
  | tof a b t => exact h.elim
  | tap θ a b =>
    intro q hq
    have := _root_.Hybrid.AFP14T.sf_tree_used P t θ (Reg.singleton a) (Reg.singleton b) (by simpa [AF.opLow, AF.bitReg] using hq)
    simp [Reg.singleton] at this
    rcases this with rfl | rfl
    · exact h.1
    · exact h.2
  | ctap θ c a b =>
    intro q hq
    have := _root_.Hybrid.AFP14T.sf_tree_cused P t c θ (Reg.singleton a) (Reg.singleton b)
      (by simpa [AF.opLow, AF.bitReg] using hq)
    simp [Reg.singleton] at this
    rcases this with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | child l θ X Z =>
    intro q hq
    have := _root_.Hybrid.AFP14T.sf_tree_used P t θ X Z hq
    rw [List.mem_toFinset, List.mem_append] at this
    rcases this with h' | h'
    · exact h.1 (by simpa [regQubitSet] using h')
    · exact h.2 (by simpa [regQubitSet] using h')
  | cchild l c θ X Z =>
    intro q hq
    have := _root_.Hybrid.AFP14T.sf_tree_cused P t c θ X Z hq
    rw [List.mem_toFinset, List.mem_cons, List.mem_append] at this
    rcases this with rfl | h' | h'
    · exact h.1
    · exact h.2.1 (by simpa [regQubitSet] using h')
    · exact h.2.2 (by simpa [regQubitSet] using h')


theorem sf8_strip_LWT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (m : NegationMethod) (ctrl : Option ℕ) (φ : Angle) (X Z : Reg)
    (L : Finset ℕ) (hX : regQubitSet X ⊆ L) (hZ : regQubitSet Z ⊆ L) (hc : ∀ c, ctrl = some c → c ∈ L) :
    sf_LW m (lowerOps (ofTreeShaved P t) (stripOps 1 ctrl φ X Z false false)) L 0 := by
  refine (sf_C2_N4c m _ (_root_.Hybrid.AFP14T.sf_prim_lowerOps P t _) L ?_).toLW
  unfold lowerOps
  apply sf5_used_seq
  intro g hg
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
  exact sf8_opLow_usedT P t L o ((AF.stripOps_okd 1 ctrl φ X Z false false o ho).live hX hZ hc)


theorem sf8_site_LWT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none) (m : NegationMethod)
    (ctrl : Option ℕ) (φ : Angle) (x z : Reg) (G : Gate) (hG : KickLower.macroArgs? G = some (ctrl, φ, x, z))
    (hws : (ofTreeShaved P t).GateWorkspaceOK G) (L : Finset ℕ) (hX : regQubitSet x ⊆ L)
    (hZ : regQubitSet z ⊆ L) (hc : ∀ c, ctrl = some c → c ∈ L) :
    sf_LW m (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) G hws) L 0 := by
  rw [sf_C2_N7a P t (ofTreeShaved P t) _ 1 _ ctrl φ x z G hG hws
    (fun s hs => hσo s (sf8_site_scope RL ctrl x z s hs).1 (sf8_site_scope RL ctrl x z s hs).2)]
  exact sf8_strip_LWT P t m ctrl φ x z L hX hZ hc


theorem sf8_plainQFTT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (r : ExtReg)
    (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ) (hr : regQubitSet r.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    sf_LW P.negation ((ofTreeShaved P t).lowerQFT r h) L 2 := by
  obtain ⟨a, pk, w⟩ := QubitCount.qftPeak_claimL (ofTreeShaved P t) (fun _ _ => 0)
    (ofTreeShavedFacts P t).peak.walk hAdm r h L hr hres
  refine ⟨w, a, ?_⟩
  have e : QubitCount.peak (QubitCount.scratchFor P.negation) ((ofTreeShaved P t).lowerQFT r h) true L =
      L.card + QubitCount.Rec.qftPeakOf (fun _ _ => 0) r.width := pk
  rw [e, QubitCount.PQ5.qftPeakOf_const]
  split <;> omega


theorem sf8_qftKT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (hσ2 : ∀ s, σ s = none ∨ ∃ j, σ s = some (.b2r j))
    (s : KickLower.KScope) (r : ExtReg) (h : (ofTreeShaved P t).QFTReserveOK r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerQFTK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) s r h) L
      p.W := by
  have hW4 : 4 ≤ p.W := hfit.1
  rcases hσ2 s with hs | ⟨j, hs⟩
  · have e : KickLower.lowerQFTK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) s r h =
        (ofTreeShaved P t).lowerQFT r h := by
      simp only [KickLower.lowerQFTK, KickBoards.j5Run, hs]
    rw [e]
    exact sf_LW_mono (sf8_plainQFTT P t hAdm r h L hr hres) (by omega)
  · have h6 := sf_C2_N6T P t hAdm (KickBoards.j5Run σ p RL .gadget) s j hs rfl r h L hr hres hfit
    refine sf_LW_mono h6 ?_
    show (if 2 ≤ r.width then p.W else 0) ≤ p.W
    split <;> omega


theorem sf8_QFT_LWT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (hσ2 : ∀ s, σ s = none ∨ ∃ j, σ s = some (.b2r j))
    (r : ExtReg) (h : (ofTreeShaved P t).GateWorkspaceOK (Gate.QFT r)) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve))
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L (regQubitSet r.reserve)) :
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT r) h) L p.W := by
  have hW4 : 4 ≤ p.W := hfit.1
  cases hc : (KickBoards.j5Classifier RL).qft r with
  | none =>
    simp only [KickLower.lowerGateK, hc]
    exact sf_LW_mono (sf8_plainQFTT P t hAdm r h L hr hres) (by omega)
  | some s =>
    simp only [KickLower.lowerGateK, hc]
    exact sf8_qftKT P t hAdm σ p RL hσ2 s r h L hr hres hfit


/-- **C2-N8.** Steps 1, 2 and 5 in kick form, from `L` (the base set and the catalyst): each returns `L` and peaks at
most `W` above it. Steps are plain sites; only the work (and possibly data) QFT is kicked. -/
theorem sf_C2_N8T (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (hσw : ∃ j, σ .qftWork = some (.b2r j))
    (hσd : (∃ j, σ .qftData = some (.b2r j)) ∨ σ .qftData = none)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L
      (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve))
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N k5 : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod))
    (h2 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step2 N RL.data RL.work hmod))
    (h5 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step5 k5 N c RL.data RL.work hmod)) :
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) L p.W ∧
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2) L p.W ∧
    sf_LW P.negation (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step5 k5 N c RL.data RL.work hmod) h5) L p.W := by
  have hσ2 := sf8_scopes σ hσw hσd hσo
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
    have f2 := sf8_site_LWT P t σ p RL hσo P.negation (some c) _ RL.data.active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h1.2.1 L hMul.data_active_live hMul.work_live hcL
    have f3 := sf8_QFT_LWT P t hAdm σ p RL hσ2 hmod.step1Workspace.zExt h1.2.2 L hMul.work_live hMul.work_res
      (sf8_fit_mono hfit Finset.subset_union_right)
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)
  · rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step2 N RL.data RL.work hmod) h2 = _ from
      sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
        (Gate.QFT hmod.step2Workspace.zExt)
        (Gate.PhaseProdUsing ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize RL.work.active + regSize (RL.data.grow 1).active))
          RL.work.active (RL.data.grow 1).active hmod.step2Workspace)
        (_root_.Shor.IQFT hmod.step2Workspace.zExt) h2 (sf8_macro_qft _ _) (sf8_macro_useq _ _ _ _ _)]
    have f1 := sf8_QFT_LWT P t hAdm σ p RL hσ2 hmod.step2Workspace.zExt h2.1 L hMul.data_live hMul.data_res
      (sf8_fit_mono hfit Finset.subset_union_left)
    have f2 := sf8_site_LWT P t σ p RL hσo P.negation none _ RL.work.active (RL.data.grow 1).active _
      (sf8_macro_u _ _ _ _) h2.2.1 L hMul.work_live hMul.data_live (fun c' hc' => by cases hc')
    have f3 := sf8_QFT_LWT P t hAdm σ p RL hσ2 hmod.step2Workspace.zExt h2.2.2 L hMul.data_live hMul.data_res
      (sf8_fit_mono hfit Finset.subset_union_left)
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
    have f2 := sf8_site_LWT P t σ p RL hσo P.negation (some c) _ (RL.data.grow 1).active RL.work.active _
      (sf8_macro_c _ _ _ _ _) h5.2.1 L hMul.data_live hMul.work_live hcL
    have f3 := sf8_QFT_LWT P t hAdm σ p RL hσ2 hmod.step5Workspace.zExt h5.2.2 L hMul.work_live hMul.work_res
      (sf8_fit_mono hfit Finset.subset_union_right)
    rw [sf8_IQFT]
    exact sf_LW_mono (sf_C2_N4a f1 (sf_C2_N4a f2 (sf_C2_N4d f3))) (by omega)


/-- **C2-N8lb.** Step 1's peak reaches `|L| + W` (its inverse work QFT is kicked). -/
theorem sf_C2_N8lbT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hAdm : P.Admissible) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (RL : _root_.Shor.Reference.ReferenceShorLayout) (S : ExtReg) (c : ℕ) (L : Finset ℕ)
    (hσw : ∃ j, σ .qftWork = some (.b2r j))
    (_hσd : (∃ j, σ .qftData = some (.b2r j)) ∨ σ .qftData = none)
    (hσo : ∀ s : KickLower.KScope, s ≠ .qftWork → s ≠ .qftData → σ s = none)
    (hMul : QubitCount.MulSpace RL.data RL.work S RL.flag c L)
    (hfit : sf_KFits p (KickBoards.j5Run σ p RL .gadget).lay L
      (regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve))
    (hwk : 2 ≤ RL.work.width)
    (hmod : ModMulCircuitWorkspaceOK RL.data RL.work) (a N : ℕ)
    (h1 : (ofTreeShaved P t).GateWorkspaceOK (_root_.Shor.step1 a N c RL.data RL.work hmod)) :
    L.card + p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
      (KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
        (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1) true L := by
  have hcL : ∀ c', some c = some c' → c' ∈ L := fun c' hc' => by cases hc'; exact hMul.ctrl_mem
  obtain ⟨j, hj⟩ := hσw
  rw [show KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (_root_.Shor.step1 a N c RL.data RL.work hmod) h1 = _ from
    sf8_seq3 P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1 (KickBoards.j5Classifier RL)
      (_root_.Shor.H_reg RL.work.active)
      (Gate.CPhaseProdUsing c ((2 * (((a + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) RL.data.active RL.work.active
        hmod.step1Workspace)
      (_root_.Shor.IQFT hmod.step1Workspace.zExt) h1 (sf8_macro_Hreg _ _) (sf8_macro_cseq _ _ _ _ _ _)]
  have f1 := sf8_Hreg_LW P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
    (KickBoards.j5Classifier RL) P.negation RL.work.active L hMul.work_live h1.1
  have f2 := sf8_site_LWT P t σ p RL hσo P.negation (some c) _ RL.data.active RL.work.active _
    (sf8_macro_c _ _ _ _ _) h1.2.1 L hMul.data_active_live hMul.work_live hcL
  have e1 : hmod.step1Workspace.zExt.active = RL.work.active := rfl
  have hq : (KickBoards.j5Classifier RL).qft hmod.step1Workspace.zExt = some .qftWork := by
    simp [KickBoards.j5Classifier, e1]
  have hQ : KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) 1
      (KickBoards.j5Classifier RL) (Gate.QFT hmod.step1Workspace.zExt) h1.2.2 =
      KickLower.lowerQFTK P t (ofTreeShaved P t) (KickBoards.j5Run σ p RL .gadget) .qftWork
        hmod.step1Workspace.zExt h1.2.2 := by
    simp only [KickLower.lowerGateK, hq]
  have hfit' := sf8_fit_mono hfit (Finset.subset_union_right (s₁ := regQubitSet (RL.data.grow 1).reserve))
  have hlb := sf_C2_N6bT P t hAdm (KickBoards.j5Run σ p RL .gadget) .qftWork j hj rfl hmod.step1Workspace.zExt h1.2.2 L
    hMul.work_live hMul.work_res hfit' hwk
  obtain ⟨ha6, -, hw6⟩ := sf_C2_N6_coreT P t hAdm (KickBoards.j5Run σ p RL .gadget) .qftWork j hj rfl
    hmod.step1Workspace.zExt h1.2.2 L hMul.work_live hMul.work_res hfit'
  obtain ⟨-, hbk⟩ := QubitCount.backward_of_forward (anc := QubitCount.scratchFor P.negation) hw6 ha6
  rw [sf8_IQFT, hQ]
  refine le_trans hlb (le_trans ?_ (sf_C2_N4e P.negation _ _ L).2)
  rw [f1.2.1]
  refine le_trans ?_ (sf_C2_N4e P.negation _ _ L).2
  rw [f2.2.1]
  simp only [QubitCount.peak, Bool.not_true, hbk]
  rfl


/-- **C2-N11b.** `j5SemiclassicalK` is a lowered readout: `X` on a data qubit, `r = regSize x` rounds of
`H c`, the lowered five-step core of round `j`, `ffPhase`, `H c`, `measureReset c`. -/
theorem sf_C2_N11bT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KickLower.KScopes) (p : KickLower.KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KickLower.KMode)
    (hdata : 0 < regSize (sfRLmt).data.active) :
    ∃ (I Z : LowGate) (U : ℕ → LowGate),
      KickBoards.j5TreeSemiclassicalK P t σ p inst m mode =
        sf_rounds I Z (LowGate.H (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m)) U
          (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m) (regSize (sfRLmt).x.active) ∧
      Z = LowGate.id ∧ (∃ q ∈ (sfRLmt).data.active.qubits, I = LowGate.X q) ∧
      ∀ j, ∃ hj : (ofTreeShaved P t).GateWorkspaceOK
          (semiclassicalMultipliers inst.a inst.N
            (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m) (regSize (sfRLmt).x.active)
            (sfRLmt).data (sfRLmt).work (sfRLmt).scratch (sfRLmt).flag
            (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
            (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) j),
        U j = KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p (sfRLmt) mode) 1
          (KickBoards.j5Classifier (sfRLmt))
          (semiclassicalMultipliers inst.a inst.N
            (PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m) (regSize (sfRLmt).x.active)
            (sfRLmt).data (sfRLmt).work (sfRLmt).scratch (sfRLmt).flag
            (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
            (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) j) hj := by
  classical
  set M := regSize (sfRLmt).x.active with hM
  let c := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m
  let mult : ℕ → Gate := semiclassicalMultipliers inst.a inst.N c M
    (sfRLmt).data (sfRLmt).work (sfRLmt).scratch (sfRLmt).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m)
  have hws0 := PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m (max M 1)
  have hmult : ∀ j, (ofTreeShaved P t).GateWorkspaceOK (mult j) := by
    intro j
    have h1 := sf_readout_ws (ofTreeShaved P t) _ c (max M 1) hws0.2 (min j (max M 1 - 1)) (by omega)
    have e : mult j = semiclassicalMultipliers inst.a inst.N c (max M 1)
        (sfRLmt).data (sfRLmt).work (sfRLmt).scratch (sfRLmt).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofTreeShaved P t) inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace (ofTreeShaved P t) inst m) (min j (max M 1 - 1)) := by
      simp only [mult, semiclassicalMultipliers]
      have : M - 1 - j = max M 1 - 1 - min j (max M 1 - 1) := by omega
      rw [this]
    rw [e]; exact h1
  obtain ⟨q, qs, hq⟩ : ∃ q qs, (sfRLmt).data.active.qubits = q :: qs := by
    have h0 : (sfRLmt).data.active.qubits ≠ [] := by
      intro h
      have : regSize (sfRLmt).data.active = 0 := by simp [regSize, Reg.width, h]
      omega
    exact List.exists_cons_of_ne_nil h0
  refine ⟨LowGate.X q, LowGate.id, fun j => KickLower.lowerGateK P t (ofTreeShaved P t) (KickBoards.j5Run σ p (sfRLmt) mode) 1
    (KickBoards.j5Classifier (sfRLmt)) (mult j) (hmult j), ?_, rfl, ⟨q, by rw [hq]; exact List.mem_cons_self, rfl⟩,
    fun j => ⟨hmult j, rfl⟩⟩
  unfold KickBoards.j5TreeSemiclassicalK ReferenceAF.j5TreeSemiclassicalGate orderFindingSemiclassical
  simp only [KickLower.lowerMK, sf_rounds]
  have hI : initY1 (sfRLmt).data.active = Gate.X q := by simp [initY1, hq]
  have key : ∀ (G : Gate) (hG : G = Gate.X q) h, KickLower.lowerGateK P t (ofTreeShaved P t)
      (KickBoards.j5Run σ p (sfRLmt) mode) 1 (KickBoards.j5Classifier (sfRLmt)) G h = LowGate.X q := by
    intro G hG; subst hG; intro h; rfl
  refine congrArg₂ MLowGate.seq (congrArg MLowGate.unitary (key _ hI _)) ?_
  exact sf_lowerMK_rounds P t (ofTreeShaved P t) (KickBoards.j5Run σ p (sfRLmt) mode) 1
    (KickBoards.j5Classifier (sfRLmt)) mult c hmult M _


/-- **C2-N13 (the claim).** The kick-form quotient board peaks at `kickQ2048 W`; `LowStmt` is not needed (the peak
sees only wires), `SupportStmt` is used by N9 only. -/
theorem quotientSemiclassicalKickPeak2048_ofT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (_hLow : LowStmt) (hS : SupportStmt) :
    QuotientTreeSemiclassicalKickPeak2048Stmt P t := by
  intro hAdm hNeg d hd p hW4 hW64 inst F hN hOdd
  dsimp only
  intro hF
  obtain ⟨hσw, hσd, hσo, hany⟩ := sf_C2_N1 d hd
  obtain ⟨hcard, hMul, hx0, hd0, hwk, hfit, h4l, hlive, hfresh⟩ :=
    sf_C2_N3T P t hAdm d hd p hW4 inst F hN hOdd hF
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    sf_C2_N11bT P t (profileScopes d) p inst _root_.Shor.Reference.m2048 .gadget hd0
  have hσd' : (∃ j, (profileScopes d) .qftData = some (.b2r j)) ∨ (profileScopes d) .qftData = none :=
    hσd.elim (fun h => Or.inl ⟨0, h⟩) Or.inr
  have hcL : sfCt ∈ sfL0t := hMul.ctrl_mem
  have hidx : indexWidth 2347 = 12 := by decide
  have hwk' : (sfRLt).work.active.qubits.length = 2347 := hwk
  -- W1 as gates (N9)
  have hw : sf_LWEq P.negation (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (sfL0t) 14 := by
    have h9 := sf_C2_N9 hS P.negation inst.N F _ _ (sfRLt).flag (sfL0t) h4l hlive hfresh
    rw [hwk', hidx] at h9
    exact h9
  -- one round (N7c, N8, N10)
  have hrd : ∀ j, sf_LW P.negation (replace34 (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (U j))
        (sfL0t) (max 14 p.W) ∧
      QubitCount.after (replace34 (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (U j)) true
        (sfL0t) = sfL0t ∧
      (sfL0t).card + max 14 p.W ≤ QubitCount.peak (QubitCount.scratchFor P.negation)
        (replace34 (w1Ref (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 F) (U j)) true (sfL0t) := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    have e := sf_C2_N7c P t (ofTreeShaved P t) (sfKt) 1 (KickBoards.j5Classifier (sfRLt)) _ _ _ _ _ _ _ _ _ hj
    have e2 := hUj.trans e
    rw [e2]
    obtain ⟨f1, f2, f5⟩ := sf_C2_N8T P t hAdm (profileScopes d) p (sfRLt) (ExtReg.ofReg Reg.empty) sfCt (sfL0t)
      ⟨0, hσw⟩ hσd' hσo hMul hfit _ _ _ _ hj.1 hj.2.1 hj.2.2.2.2
    have f1lb := sf_C2_N8lbT P t hAdm (profileScopes d) p (sfRLt) (ExtReg.ofReg Reg.empty) sfCt (sfL0t)
      ⟨0, hσw⟩ hσd' hσo hMul hfit (by show 2 ≤ regSize (sfRLt).work.active; omega) _ _ _ hj.1
    refine ⟨sf_LW_mono (sf_C2_N10 f1 f2 hw.toLW f5) (by omega), (sf_C2_N10 f1 f2 hw.toLW f5).2.1, ?_⟩
    have hwlb := hw.2.2
    rcases le_total 14 p.W with hle | hle
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ (sfL0t) f1.2.1 f2.2.1 hw.2.1).1
      rw [max_eq_right hle]; exact f1lb
    · refine le_trans ?_ (sf_C2_N10lb P.negation _ _ _ _ _ _ (sfL0t) f1.2.1 f2.2.1 hw.2.1).2
      rw [max_eq_left hle]; exact le_of_eq hwlb.symm
  -- the circuit (N11a, N12, N12lb)
  have hqI : sf_LW P.negation I (sfL0t) 0 := by
    rw [hI]
    have hqL : q ∈ sfL0t := hMul.data_active_live (by simp [regQubitSet, hq])
    have := sf_C2_N4c P.negation (LowGate.X q) rfl (sfL0t) (by simpa [LowGate.usedQubits] using hqL)
    exact this.toLW
  have hup := sf_C2_N12 P.negation I Z _ (fun j => replace34 (w1Ref (ofTreeShaved P t) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfCt (sfL0t) (max 14 p.W) (regSize (sfRLt).x.active) hcL hZ rfl hqI (fun j => (hrd j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ (fun j => replace34 (w1Ref (ofTreeShaved P t) inst
    _root_.Shor.Reference.m2048 F) (U j)) sfCt (sfL0t) (regSize (sfRLt).x.active) hcL hZ rfl hqI.2.1
    (fun j => (hrd j).2.1) 0 hx0
  have hkick : kickQ2048 p.W = (sfL0t).card + max 14 p.W := by
    rw [hcard]; unfold kickQ2048; rw [hidx]; omega
  unfold quotientTreeSemiclassicalK
  rw [hM, sf_C2_N11a, hkick]
  exact le_antisymm hup.2 (le_trans (hrd 0).2.2 hdn)


end Shor.AF.Quotient.PQ5

namespace Shor.AF.Quotient

/-- **The tree kick-form quotient board's peak at n = 2048 is `kickQ2048 W`** (P-Q5 C2, tree; closed). -/
theorem quotientTreeSemiclassicalKickPeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    QuotientTreeSemiclassicalKickPeak2048Stmt P t :=
  PQ5.quotientSemiclassicalKickPeak2048_ofT P t lowStmt supportStmt

end Shor.AF.Quotient
