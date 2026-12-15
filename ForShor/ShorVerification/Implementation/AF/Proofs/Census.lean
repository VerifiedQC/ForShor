import ForShor.ShorVerification.Implementation.AF.Census
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Submission.Policies.RefPp2048
import ForShor.ShorVerification.Submission.Policies.BoardPP.Row6f036362302e

/-!
# The ancilla-free census, its 2048-bit numerals, and below-naive (package P-AF5, A15)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF5/run1` (`lean/Final.lean`; CHECK 15/15,
FIDELITY faithful, reference judge 7/7 faithful). Run declarations verbatim (namespace `Shor.AF5`); the last
section adds the reference names of `build_scope/packages/P-AF5/_judge/Reference.lean` in `Shor.AF`.
`belowNaive2048` is the cost-side non-vacuity guard of the whole ancilla-free lowerer.
-/

namespace Shor
namespace AF5

open LowerGateClass

theorem res_sequence_const (M : LowGateResourceModel) (r : GateResources) (hr : r.cleanAnc = 0)
    (gs : List LowGate) (h : ∀ g ∈ gs, LowGate.resources M g = r) :
    LowGate.resources M (LowGate.sequence gs) = AF.Rec.scale gs.length r := by
  induction gs with
  | nil => simp [LowGate.sequence, LowGate.resources, AF.Rec.scale]
  | cons g gs ih =>
    have hg := h g (by simp)
    have ih' := ih (fun g' hg' => h g' (by simp [hg']))
    simp only [LowGate.sequence, LowGate.resources, hg, ih', GateResources.seq, AF.Rec.scale,
      List.length_cons]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
    simp only at hr
    subst hr
    simp only [GateResources.mk.injEq, Nat.succ_mul]
    omega

theorem res_CPhase (M : LowGateResourceModel) (a b : ℕ) (θ : Angle) (h : a ≠ b) :
    LowGate.resources M (LowGate.CPhase a b θ) = AF.Rec.tapCost false := by
  simp [LowGate.CPhase, h, LowGate.resources, GateResources.seq, AF.Rec.tapCost]

theorem res_CCPhase (M : LowGateResourceModel) (a b c : ℕ) (θ : Angle)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LowGate.resources M (LowGate.CCPhase a b c θ) = AF.Rec.tapCost true := by
  simp [LowGate.CCPhase, LowGate.CPhase, hab, hac, hbc, LowGate.resources, GateResources.seq,
    AF.Rec.tapCost]

theorem leaf_signed (M : LowGateResourceModel) (phi : Angle) (x z : ExtReg)
    (hd : ExtReg.OwnedDisjoint x z) :
    LowGate.resources M (LowGate.Naive_SignedPhaseProd phi x z)
      = AF.Rec.leaf false x.width z.width := by
  unfold LowGate.Naive_SignedPhaseProd
  rw [res_sequence_const M (AF.Rec.tapCost false) (by simp [AF.Rec.tapCost])]
  · rw [naiveSignedPhaseGates_length]; rfl
  · intro g hg
    simp only [LowGate.naiveSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨xt, hxt, zt, hzt, rfl⟩
    exact res_CPhase M _ _ _ (signedTerms_ne_of_ownedDisjoint x z hd hxt hzt)

theorem leaf_csigned (M : LowGateResourceModel) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hd : ExtReg.CtrlDisjoint ctrl x z) (hxz : ExtReg.OwnedDisjoint x z) :
    LowGate.resources M (LowGate.Naive_CSignedPhaseProd ctrl phi x z)
      = AF.Rec.leaf true x.width z.width := by
  unfold LowGate.Naive_CSignedPhaseProd
  rw [res_sequence_const M (AF.Rec.tapCost true) (by simp [AF.Rec.tapCost])]
  · rw [LowGate.naiveCSignedPhaseGates_length]; rfl
  · intro g hg
    simp only [LowGate.naiveCSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
    rcases hg with ⟨xt, hxt, zt, hzt, rfl⟩
    have hxo : xt.1 ∈ x.ownedQubits := by
      simp [ExtReg.ownedQubits, signedTerms_fst_mem hxt]
    have hzo : zt.1 ∈ z.ownedQubits := by
      simp [ExtReg.ownedQubits, signedTerms_fst_mem hzt]
    refine res_CCPhase M _ _ _ _ ?_ ?_ ?_
    · intro h; exact hd.1 (h ▸ hxo)
    · intro h; exact hd.2 (h ▸ hzo)
    · exact signedTerms_ne_of_ownedDisjoint x z hxz hxt hzt

theorem num_pp2048_census :
    AF.Rec.census PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048
      = { cnot := 2225166, toffoli := 246296, rz := 2596209 } := by
  decide +kernel

theorem num_pp2048_ccensus :
    AF.Rec.cCensus PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048
      = { cnot := 2225166, toffoli := 1977102, rz := 4327015 } := by
  decide +kernel

theorem num_below_ref :
    AF.Rec.CensusBelowNaive PolicySubmission.Policies.RefPp2048.policy.policy 2048 := by
  decide +kernel

theorem num_below_board :
    AF.Rec.CensusBelowNaive PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 := by
  decide +kernel

theorem nv_width_x : (ExtReg.ofReg (Reg.interval 0 2048)).width = 2048 := by
  simp [ExtReg.ofReg, ExtReg.width, regSize, Reg.width, Reg.interval]

theorem nv_width_z : (ExtReg.ofReg (Reg.interval 2048 2048)).width = 2048 := by
  simp [ExtReg.ofReg, ExtReg.width, regSize, Reg.width, Reg.interval]

theorem nv_disjoint :
    ExtReg.OwnedDisjoint (ExtReg.ofReg (Reg.interval 0 2048))
      (ExtReg.ofReg (Reg.interval 2048 2048)) := by
  simp only [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.interval, Reg.empty,
    List.append_nil, List.disjoint_left, List.mem_map, List.mem_range]
  rintro a ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
  omega

/-! ## Helper definitions (derived from workbench objects; no re-definition of workbench constants) -/

open AF AF.Rec Operations

/-- Resources of the lowering of a plan. -/
def Res (M : LowGateResourceModel) {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (p : PhaseLoweringPlan P n U) : GateResources :=
  LowGate.resources M (lowerGateRec p)

/-- N4: the census cost of one op, given the census callbacks `ch` (plain child) and `chc`
(controlled child) and the node's `bound`; a child not narrower than `bound` is the leaf. -/
def opCost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) : Op → GateResources
  | .cnot _ _ => { cnot := 1 }
  | .tof _ _ _ => { toffoli := 1 }
  | .tap _ _ _ => tapCost false
  | .ctap _ _ _ _ => tapCost true
  | .child _ _ X Z =>
      if max X.width Z.width < bound then ch X.width Z.width else leaf false X.width Z.width
  | .cchild _ _ _ X Z =>
      if max X.width Z.width < bound then chc X.width Z.width else leaf true X.width Z.width

/-- N4: total census cost of an op list. -/
def opsCost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ops : List Op) : GateResources :=
  (ops.map (opCost ch chc bound)).foldl GateResources.seq {}

/-- N4: the callback `callChildCost` is applied to: `ch` if uncontrolled, `chc` if controlled. -/
def chOf (ctrl : Option ℕ) (ch chc : ℕ → ℕ → GateResources) : ℕ → ℕ → GateResources :=
  if ctrl.isSome then chc else ch

/-- N4: the control (if any) lies outside both active qubit lists. -/
def CtrlOut (Sx Sz : List ℕ) (ctrl : Option ℕ) : Prop :=
  ∀ c, ctrl = some c → c ∉ Sx ∧ c ∉ Sz

/-- N4: the invariant that makes every tap/child of an op touch distinct qubits:
`Sx`, `Sz` are the active qubit lists of `x`, `z`. -/
def Inside (Sx Sz : List ℕ) (ctrl : Option ℕ) : Op → Prop
  | .cnot _ _ => True
  | .tof _ _ _ => True
  | .tap _ a b => ctrl = none ∧ ((a ∈ Sx ∧ b ∈ Sz) ∨ (a ∈ Sz ∧ b ∈ Sx))
  | .ctap _ c a b =>
      ctrl = some c ∧ c ∉ Sx ∧ c ∉ Sz ∧ ((a ∈ Sx ∧ b ∈ Sz) ∨ (a ∈ Sz ∧ b ∈ Sx))
  | .child _ _ X Z => ctrl = none ∧ X.qubits ⊆ Sx ∧ Z.qubits ⊆ Sz
  | .cchild _ c _ X Z => ctrl = some c ∧ c ∉ Sx ∧ c ∉ Sz ∧ X.qubits ⊆ Sx ∧ Z.qubits ⊆ Sz

/-- N7: the qubits of a limb list. -/
def limbQubits (L : List Reg) : List ℕ := L.flatMap (·.qubits)

/-- N8: cost of the departure half (MAJ and UMA) of an adder of width `a`. -/
def halfCost (a : ℕ) : GateResources := { cnot := 4 * a, toffoli := 2 * a }

/-- N8: cost of the return (no-carry) adder of width `a`. -/
def retCost (a : ℕ) : GateResources := { cnot := 4 * a - 2, toffoli := 2 * a - 2 }

/-! ## N0 Resource algebra -/

theorem seq_assoc_pA (a b c : GateResources) :
    GateResources.seq (GateResources.seq a b) c = GateResources.seq a (GateResources.seq b c) := by
  simp [GateResources.seq, Nat.add_assoc, Nat.max_assoc]

theorem seq_empty_pA (a : GateResources) : GateResources.seq {} a = a := by
  simp [GateResources.seq]

theorem foldl_seq_pA (l : List GateResources) (acc : GateResources) :
    l.foldl GateResources.seq acc = GateResources.seq acc (l.foldl GateResources.seq {}) := by
  induction l generalizing acc with
  | nil => simp [GateResources.seq]
  | cons r l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (GateResources.seq {} r), seq_empty_pA, seq_assoc_pA]

theorem opsCost_cons_pA (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (o : Op) (os : List Op) :
    opsCost ch chc bound (o :: os) = GateResources.seq (opCost ch chc bound o) (opsCost ch chc bound os) := by
  unfold opsCost
  simp only [List.map_cons, List.foldl_cons]
  rw [foldl_seq_pA, seq_empty_pA]

theorem opsCost_nil_pA (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) :
    opsCost ch chc bound [] = {} := rfl

theorem width_ofReg_pA (X : Reg) : (ExtReg.ofReg X).width = X.width := by
  simp [ExtReg.ofReg, ExtReg.width, regSize, Reg.width]

theorem leaf_one_pA (cc : Bool) : leaf cc 1 1 = tapCost cc := by
  cases cc <;> simp [leaf, scale, tapCost]

theorem bitReg_width_pA (q : ℕ) : (bitReg q).width = 1 := by
  simp [bitReg, ExtReg.ofReg, ExtReg.width, regSize, Reg.width, Reg.singleton]

theorem ownedDisj_of_sub_pA (X Z : Reg) (Sx Sz : List ℕ) (hS : Sx.Disjoint Sz)
    (hX : X.qubits ⊆ Sx) (hZ : Z.qubits ⊆ Sz) :
    ExtReg.OwnedDisjoint (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  simp only [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty, List.append_nil,
    List.disjoint_left]
  intro a ha hb
  exact hS (hX ha) (hZ hb)

theorem ctrlDisj_of_sub_pA (c : ℕ) (X Z : Reg) (Sx Sz : List ℕ)
    (hX : X.qubits ⊆ Sx) (hZ : Z.qubits ⊆ Sz) (hcx : c ∉ Sx) (hcz : c ∉ Sz) :
    ExtReg.CtrlDisjoint c (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  simp only [ExtReg.CtrlDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty, List.append_nil]
  exact ⟨fun h => hcx (hX h), fun h => hcz (hZ h)⟩

/-- N0. -/
theorem GateResources_ext' (a b : GateResources) (h1 : a.h = b.h) (h2 : a.x = b.x)
    (h3 : a.cnot = b.cnot) (h4 : a.toffoli = b.toffoli) (h5 : a.rz = b.rz)
    (h6 : a.cleanAnc = b.cleanAnc) : a = b := by
  cases a; cases b; simp_all

/-- N0. -/
theorem Res_seq (M : LowGateResourceModel) {P : ShorLoweringPolicy} {n : ℕ} {U V : Gate}
    (a : PhaseLoweringPlan P n U) (b : PhaseLoweringPlan P n V) :
    Res M (PhaseLoweringPlan.seq a b) = GateResources.seq (Res M a) (Res M b) := by
  simp [Res, lowerGateRec, LowGate.resources]

/-- N0. -/
theorem Res_id (M : LowGateResourceModel) (P : ShorLoweringPolicy) (n : ℕ) :
    Res M (PhaseLoweringPlan.id (P := P) n) = {} := by
  simp [Res, lowerGateRec, LowGate.resources]

/-- N0. -/
theorem scale_add (m n : ℕ) (r : GateResources) (hr : r.cleanAnc = 0) :
    scale (m + n) r = GateResources.seq (scale m r) (scale n r) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
  simp only at hr
  subst hr
  simp [scale, GateResources.seq, Nat.add_mul]

/-- N0: the foldl-sum of an op list has no clean ancilla. -/
theorem opsCost_cleanAnc (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ops : List Op)
    (hch : ∀ a b, (ch a b).cleanAnc = 0) (hchc : ∀ a b, (chc a b).cleanAnc = 0) :
    (opsCost ch chc bound ops).cleanAnc = 0 := by
  have key : ∀ (l : List GateResources) (acc : GateResources), acc.cleanAnc = 0 →
      (∀ r ∈ l, r.cleanAnc = 0) → (l.foldl GateResources.seq acc).cleanAnc = 0 := by
    intro l
    induction l with
    | nil => intro acc h _; simpa using h
    | cons r l ih =>
      intro acc h hl
      simp only [List.foldl_cons]
      apply ih
      · simp [GateResources.seq, h, hl r (by simp)]
      · intro r' hr'; exact hl r' (by simp [hr'])
  unfold opsCost
  apply key
  · rfl
  · intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨o, _, rfl⟩ := hr
    cases o <;> simp [opCost, tapCost, leaf, scale] <;> first | split <;> simp [hch, hchc]

/-! ## N4 `opsPlan` sum lemma -/

/-- N4: for `Inside`-disjoint ops, `opsPlan` costs the sum of `opCost`. The callbacks' hypotheses
are only needed for disjoint children (and, for `crec`, a control disjoint from them). -/
theorem opsPlan_res (M : LowGateResourceModel) (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (ch chc : ℕ → ℕ → GateResources) (Sx Sz : List ℕ) (ctrl : Option ℕ)
    (hS : Sx.Disjoint Sz) (_hc : CtrlOut Sx Sz ctrl)
    (hrec : ctrl = none → ∀ l θ X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ExtReg.OwnedDisjoint (ExtReg.ofReg X) (ExtReg.ofReg Z) →
        Res M (rec l θ X Z h) = ch X.width Z.width)
    (hcrec : ∀ c, ctrl = some c →
      ∀ l θ X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ExtReg.OwnedDisjoint (ExtReg.ofReg X) (ExtReg.ofReg Z) →
      ExtReg.CtrlDisjoint c (ExtReg.ofReg X) (ExtReg.ofReg Z) →
        Res M (crec l c θ X Z h) = chc X.width Z.width)
    (ops : List Op) (hin : ∀ o ∈ ops, Inside Sx Sz ctrl o) :
    Res M (opsPlan P n bound rec crec ops) = opsCost ch chc bound ops := by
  induction ops with
  | nil => exact Res_id M P n
  | cons o os ih =>
    have hos : ∀ o' ∈ os, Inside Sx Sz ctrl o' := fun o' h => hin o' (by simp [h])
    have ho := hin o (by simp)
    refine (Res_seq M (opPlan P n bound rec crec o) (opsPlan P n bound rec crec os)).trans ?_
    rw [ih hos, opsCost_cons_pA]
    congr 1
    cases o with
    | cnot c t => simp [opPlan, Res, lowerGateRec, LowGate.resources, opCost]
    | tof a b t => simp [opPlan, Res, lowerGateRec, LowGate.resources, opCost]
    | tap θ a b =>
      obtain ⟨_, h⟩ := ho
      have hne : a ≠ b := by
        rintro rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hS h1 h2
        · exact hS h2 h1
      have hd : ExtReg.OwnedDisjoint (bitReg a) (bitReg b) := by
        simp [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, bitReg, ExtReg.ofReg, Reg.singleton,
          Reg.empty, hne.symm]
      simp only [opPlan, opCost, Res, lowerGateRec]
      rw [leaf_signed M θ _ _ hd, bitReg_width_pA, bitReg_width_pA, leaf_one_pA]
    | ctap θ c a b =>
      obtain ⟨_, hcx, hcz, h⟩ := ho
      have hne : a ≠ b := by
        rintro rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hS h1 h2
        · exact hS h2 h1
      have hca : c ≠ a := by
        rintro rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcx h1
        · exact hcz h1
      have hcb : c ≠ b := by
        rintro rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcz h2
        · exact hcx h2
      have hd : ExtReg.OwnedDisjoint (bitReg a) (bitReg b) := by
        simp [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, bitReg, ExtReg.ofReg, Reg.singleton,
          Reg.empty, hne.symm]
      have hcd : ExtReg.CtrlDisjoint c (bitReg a) (bitReg b) := by
        simp [ExtReg.CtrlDisjoint, ExtReg.ownedQubits, bitReg, ExtReg.ofReg, Reg.singleton,
          Reg.empty, hca, hcb]
      simp only [opPlan, opCost, Res, lowerGateRec]
      rw [leaf_csigned M c θ _ _ hcd hd, bitReg_width_pA, bitReg_width_pA, leaf_one_pA]
    | child l θ X Z =>
      obtain ⟨hct, hX, hZ⟩ := ho
      have hd := ownedDisj_of_sub_pA X Z Sx Sz hS hX hZ
      by_cases hlt : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have hlt' : max X.width Z.width < bound := by
          simpa [phaseInputSize, width_ofReg_pA] using hlt
        have e : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z hlt := by
          unfold opPlan; exact dite_eq_left hlt
        rw [e]
        simp only [opCost, ite_eq_left hlt']
        exact hrec hct l θ X Z hlt hd
      · have hlt' : ¬ max X.width Z.width < bound := by
          simpa [phaseInputSize, width_ofReg_pA] using hlt
        have e : opPlan P n bound rec crec (.child l θ X Z)
            = PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          unfold opPlan; exact dite_eq_right hlt
        rw [e]
        simp only [opCost, ite_eq_right hlt']
        simp only [Res, lowerGateRec]
        rw [leaf_signed M θ _ _ hd, width_ofReg_pA, width_ofReg_pA]
    | cchild l c θ X Z =>
      obtain ⟨hct, hcx, hcz, hX, hZ⟩ := ho
      have hd := ownedDisj_of_sub_pA X Z Sx Sz hS hX hZ
      have hcd := ctrlDisj_of_sub_pA c X Z Sx Sz hX hZ hcx hcz
      by_cases hlt : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have hlt' : max X.width Z.width < bound := by
          simpa [phaseInputSize, width_ofReg_pA] using hlt
        have e : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z hlt := by
          unfold opPlan; exact dite_eq_left hlt
        rw [e]
        simp only [opCost, ite_eq_left hlt']
        exact hcrec c hct l θ X Z hlt hd hcd
      · have hlt' : ¬ max X.width Z.width < bound := by
          simpa [phaseInputSize, width_ofReg_pA] using hlt
        have e : opPlan P n bound rec crec (.cchild l c θ X Z)
            = PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          unfold opPlan; exact dite_eq_right hlt
        rw [e]
        simp only [opCost, ite_eq_right hlt']
        simp only [Res, lowerGateRec]
        rw [leaf_csigned M c θ _ _ hcd hd, width_ofReg_pA, width_ofReg_pA]

/-! ## N5 Block counts -/

theorem pB_seq_zero_left (r : GateResources) : GateResources.seq {} r = r := by
  cases r; simp [GateResources.seq]

theorem pB_seq_assoc (a b c : GateResources) :
    GateResources.seq (GateResources.seq a b) c = GateResources.seq a (GateResources.seq b c) := by
  cases a; cases b; cases c; simp [GateResources.seq, Nat.add_assoc, Nat.max_assoc]

theorem pB_foldl_init (rs : List GateResources) (s : GateResources) :
    rs.foldl GateResources.seq s = GateResources.seq s (rs.foldl GateResources.seq {}) := by
  induction rs generalizing s with
  | nil => cases s; simp [GateResources.seq]
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih (GateResources.seq s r), ih (GateResources.seq {} r), pB_seq_zero_left, pB_seq_assoc]

theorem pB_opsCost_nil (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) :
    opsCost ch chc bound [] = {} := by
  simp [opsCost]

theorem pB_opsCost_cons (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (o : Op) (ops : List Op) :
    opsCost ch chc bound (o :: ops)
      = GateResources.seq (opCost ch chc bound o) (opsCost ch chc bound ops) := by
  simp only [opsCost, List.map_cons, List.foldl_cons]
  rw [pB_foldl_init, pB_seq_zero_left]

theorem pB_opsCost_append (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (l1 l2 : List Op) :
    opsCost ch chc bound (l1 ++ l2)
      = GateResources.seq (opsCost ch chc bound l1) (opsCost ch chc bound l2) := by
  induction l1 with
  | nil => rw [List.nil_append, pB_opsCost_nil, pB_seq_zero_left]
  | cons o l ih => rw [List.cons_append, pB_opsCost_cons, pB_opsCost_cons, ih, pB_seq_assoc]

theorem pB_scale_succ (n : ℕ) (r : GateResources) (hr : r.cleanAnc = 0) :
    scale (n + 1) r = GateResources.seq r (scale n r) := by
  cases r; simp only at hr; subst hr
  simp [scale, GateResources.seq, Nat.succ_mul, Nat.add_comm]

theorem pB_opsCost_flatMap_const (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) {α : Type}
    (l : List α) (g : α → List Op) (r : GateResources) (hr : r.cleanAnc = 0)
    (h : ∀ a ∈ l, opsCost ch chc bound (g a) = r) :
    opsCost ch chc bound (l.flatMap g) = scale l.length r := by
  induction l with
  | nil => simp [pB_opsCost_nil, scale]
  | cons a l ih =>
    rw [List.flatMap_cons, pB_opsCost_append, h a (by simp),
      ih (fun a ha => h a (by simp [ha])), List.length_cons, pB_scale_succ _ _ hr]

theorem pB_tapCost_clean (cc : Bool) : (tapCost cc).cleanAnc = 0 := by
  cases cc <;> simp [tapCost]

theorem pB_half_aux (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (A : List ℕ)
    (g : ℕ → List Op) (hg : ∀ i, opsCost ch chc bound (g i) = { cnot := 2, toffoli := 1 }) (L : List ℕ)
    (hL : L.length = A.length) :
    opsCost ch chc bound (L.flatMap g) = { cnot := 2 * A.length, toffoli := A.length } := by
  rw [pB_opsCost_flatMap_const ch chc bound L g _ (by rfl) (fun a _ => hg a), hL]
  simp [scale, Nat.mul_comm]

theorem pB_three_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (a b c d e f g : ℕ) :
    opsCost ch chc bound [.cnot a b, .cnot c d, .tof e f g] = { cnot := 2, toffoli := 1 } := by
  simp only [pB_opsCost_cons, pB_opsCost_nil, opCost]
  simp [GateResources.seq]

theorem pB_three_cost' (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (a b c d e f g : ℕ) :
    opsCost ch chc bound [.tof e f g, .cnot a b, .cnot c d] = { cnot := 2, toffoli := 1 } := by
  simp only [pB_opsCost_cons, pB_opsCost_nil, opCost]
  simp [GateResources.seq]

theorem pB_limb_getD (x : Reg) (k W j : ℕ) (hj : j < k) :
    (limbs x k W).getD j Reg.empty
      = if j + 1 = k then x.drop (j * W) else (x.drop (j * W)).take W := by
  simp [limbs, List.getD_eq_getElem?_getD, hj]

/-- N5(a): a tap block costs `|lst|` taps. -/
theorem tapBlock_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ctrl : Option ℕ) (b : ℕ)
    (lst : List (ℕ × Angle)) :
    opsCost ch chc bound (tapBlock ctrl b lst) = scale lst.length (tapCost ctrl.isSome) := by
  have key : ∀ (f : (ℕ × Angle) → Op) (r : GateResources), r.cleanAnc = 0 →
      (∀ p, opCost ch chc bound (f p) = r) →
      opsCost ch chc bound (lst.map f) = scale lst.length r := by
    intro f r hr hf
    induction lst with
    | nil => simp [pB_opsCost_nil, scale]
    | cons p l ih =>
      rw [List.map_cons, pB_opsCost_cons, hf, ih, List.length_cons, pB_scale_succ _ _ hr]
  cases ctrl with
  | none => exact key _ _ (pB_tapCost_clean false) (fun p => rfl)
  | some c => exact key _ _ (pB_tapCost_clean true) (fun p => rfl)

/-- N5(a): a tap block is `Inside` when `b` is on one side and all partners on the other. -/
theorem tapBlock_inside (Sx Sz : List ℕ) (ctrl : Option ℕ) (hc : CtrlOut Sx Sz ctrl) (b : ℕ)
    (lst : List (ℕ × Angle))
    (hb : (b ∈ Sx ∧ ∀ p ∈ lst, p.1 ∈ Sz) ∨ (b ∈ Sz ∧ ∀ p ∈ lst, p.1 ∈ Sx)) :
    ∀ o ∈ tapBlock ctrl b lst, Inside Sx Sz ctrl o := by
  intro o ho
  cases ctrl with
  | none =>
    simp only [tapBlock, List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    refine ⟨rfl, ?_⟩
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 p hp⟩
    · exact Or.inr ⟨h1, h2 p hp⟩
  | some c =>
    simp only [tapBlock, List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    obtain ⟨hcx, hcz⟩ := hc c rfl
    refine ⟨rfl, hcx, hcz, ?_⟩
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 p hp⟩
    · exact Or.inr ⟨h1, h2 p hp⟩

/-- N5(b): the MAJ half. -/
theorem majHalf_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (A B : List ℕ) (cin : ℕ) :
    (majHalf A B cin).length = 3 * A.length ∧
      opsCost ch chc bound (majHalf A B cin) = { cnot := 2 * A.length, toffoli := A.length } := by
  constructor
  · simp [majHalf, List.length_flatMap, Nat.mul_comm]
  · exact pB_half_aux ch chc bound A _ (fun i => pB_three_cost ch chc bound _ _ _ _ _ _ _) _
      (by simp)

/-- N5(b): the UMA half. -/
theorem umaHalf_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (A B : List ℕ) (cin : ℕ) :
    (umaHalf A B cin).length = 3 * A.length ∧
      opsCost ch chc bound (umaHalf A B cin) = { cnot := 2 * A.length, toffoli := A.length } := by
  constructor
  · simp [umaHalf, List.length_flatMap, Nat.mul_comm]
  · exact pB_half_aux ch chc bound A _ (fun i => pB_three_cost' ch chc bound _ _ _ _ _ _ _) _
      (by simp)

/-- N5(c): the no-carry adder, `|A| ≥ 1`. -/
theorem addNoCarry_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (A B : List ℕ) (cin : ℕ)
    (hA : 1 ≤ A.length) :
    opsCost ch chc bound (addNoCarry A B cin) = retCost A.length := by
  unfold addNoCarry
  simp only []
  rw [pB_opsCost_append, pB_opsCost_append, (majHalf_cost ch chc bound _ _ _).2,
    (umaHalf_cost ch chc bound _ _ _).2]
  simp only [pB_opsCost_cons, pB_opsCost_nil, opCost, retCost, GateResources.seq,
    List.length_take]
  have : min (A.length - 1) A.length = A.length - 1 := by omega
  rw [this]
  simp only [GateResources.mk.injEq]
  exact ⟨trivial, trivial, by omega, by omega, trivial, by simp⟩

/-- N5: departure adder (MAJ + UMA) plus return is `adderCost`. -/
theorem adderCost_split (a : ℕ) (ha : 1 ≤ a) :
    adderCost a = GateResources.seq (halfCost a) (retCost a) := by
  simp only [adderCost, halfCost, retCost, GateResources.seq, GateResources.mk.injEq]
  exact ⟨trivial, trivial, by omega, by omega, trivial, by simp⟩

/-- N5: ops of the adder pieces are all `cnot`/`tof`, hence `Inside` for any `Sx Sz ctrl`. -/
theorem adder_inside (Sx Sz : List ℕ) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ) :
    (∀ o ∈ majHalf A B cin, Inside Sx Sz ctrl o) ∧ (∀ o ∈ umaHalf A B cin, Inside Sx Sz ctrl o) ∧
      (∀ o ∈ addNoCarry A B cin, Inside Sx Sz ctrl o) := by
  have hmaj : ∀ A B : List ℕ, ∀ o ∈ majHalf A B cin, Inside Sx Sz ctrl o := by
    intro A B o ho
    simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨i, _, rfl | rfl | rfl⟩ := ho <;> simp [Inside]
  have huma : ∀ A B : List ℕ, ∀ o ∈ umaHalf A B cin, Inside Sx Sz ctrl o := by
    intro A B o ho
    simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨i, _, rfl | rfl | rfl⟩ := ho <;> simp [Inside]
  refine ⟨hmaj A B, huma A B, ?_⟩
  intro o ho
  unfold addNoCarry at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | rfl | rfl) | ho
  · exact hmaj _ _ o ho
  · simp [Inside]
  · simp [Inside]
  · exact huma _ _ o ho

/-! ## N6 Limbs -/

/-- N6(a,d): widths and count of the limbs. -/
theorem limbs_widths (x : Reg) (k W : ℕ) (_hW : W * k ≤ x.width) :
    (limbs x k W).length = k ∧ (limbs x k W).map Reg.width = limbWidths x.width k W := by
  refine ⟨by simp [limbs], ?_⟩
  simp only [limbs, limbWidths, List.map_map]
  apply List.map_congr_left
  intro j _
  by_cases h : j + 1 = k <;> simp [h, Reg.width, Reg.drop, Reg.take]

/-- N6(b): each limb's qubit list is a sublist of `x.qubits`. -/
theorem limbs_sublist (x : Reg) (k W : ℕ) (_hW : W * k ≤ x.width) (j : ℕ) (hj : j < k) :
    ((limbs x k W).getD j Reg.empty).qubits.Sublist x.qubits := by
  rw [pB_limb_getD x k W j hj]
  by_cases h : j + 1 = k
  · simp only [h, ite_true, Reg.drop]; exact List.drop_sublist _ _
  · simp only [h, ite_false, Reg.drop, Reg.take]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- N6(c): distinct limbs are disjoint. -/
theorem limbs_disjoint (x : Reg) (k W : ℕ) (_hW : W * k ≤ x.width) (i j : ℕ) (hi : i < k)
    (hj : j < k) (hij : i ≠ j) :
    ((limbs x k W).getD i Reg.empty).qubits.Disjoint ((limbs x k W).getD j Reg.empty).qubits := by
  have key : ∀ i j, i < j → j < k →
      ((limbs x k W).getD i Reg.empty).qubits.Disjoint
        ((limbs x k W).getD j Reg.empty).qubits := by
    intro i j hij hj
    have hi : i < k := by omega
    have hne : ¬ (i + 1 = k) := by omega
    have hjs : ((limbs x k W).getD j Reg.empty).qubits.Sublist (x.qubits.drop (j * W)) := by
      rw [pB_limb_getD x k W j hj]
      by_cases h : j + 1 = k
      · simp only [h, ite_true, Reg.drop]; exact List.Sublist.refl _
      · simp only [h, ite_false, Reg.drop, Reg.take]; exact List.take_sublist _ _
    rw [pB_limb_getD x k W i hi]
    simp only [hne, ite_false, Reg.drop, Reg.take]
    have hle : i * W + W ≤ j * W := by
      have : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right _ hij
      nlinarith
    have hnd := x.nodup
    rw [← List.take_append_drop (i * W + W) x.qubits] at hnd
    have hsplit : x.qubits.drop (i * W) =
        (x.qubits.drop (i * W)).take W ++ x.qubits.drop (i * W + W) := by
      conv_lhs => rw [← List.take_append_drop W (x.qubits.drop (i * W))]
      rw [List.drop_drop]
    have hnd2 : ((x.qubits.drop (i * W)).take W ++ x.qubits.drop (i * W + W)).Nodup := by
      rw [← hsplit]; exact x.nodup.sublist (List.drop_sublist _ _)
    have hd := List.disjoint_of_nodup_append hnd2
    have hsub : (x.qubits.drop (j * W)).Sublist (x.qubits.drop (i * W + W)) := by
      have : x.qubits.drop (j * W) = (x.qubits.drop (i * W + W)).drop (j * W - (i * W + W)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this]; exact List.drop_sublist _ _
    exact fun a ha hb => hd ha (hsub.subset (hjs.subset hb))
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h hj
  · exact (key j i h hi).symm

/-- N6: with `1 ≤ W`, every limb has width `≥ 1`. -/
theorem limbs_width_pos (x : Reg) (k W : ℕ) (hW1 : 1 ≤ W) (hW : W * k ≤ x.width) (j : ℕ)
    (hj : j < k) : 1 ≤ ((limbs x k W).getD j Reg.empty).width := by
  rw [pB_limb_getD x k W j hj]
  have : (j + 1) * W ≤ k * W := Nat.mul_le_mul_right _ hj
  have h2 : W * k = k * W := Nat.mul_comm _ _
  have hw : x.width = x.qubits.length := rfl
  by_cases h : j + 1 = k
  · simp only [h, ite_true, Reg.drop, Reg.width, List.length_drop]
    have e : (j + 1) * W = j * W + W := by ring
    omega
  · simp only [h, ite_false, Reg.drop, Reg.take, Reg.width, List.length_drop, List.length_take]
    have e : (j + 1) * W = j * W + W := by ring
    omega

/-! ## N7 `sidePlan` shape (the hard counting lemma) -/

theorem accum_keys (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) :
    (accum m q v).map Prod.fst =
      if q ∈ m.map Prod.fst then m.map Prod.fst else m.map Prod.fst ++ [q] := by
  unfold accum
  by_cases h : q ∈ m.map Prod.fst
  · have h' : m.any (fun e => e.1 = q) = true := by
      simp only [List.mem_map] at h
      obtain ⟨e, he, rfl⟩ := h
      exact List.any_eq_true.2 ⟨e, he, by simp⟩
    simp only [h', h, ite_true, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp]
    split <;> rfl
  · have h' : ¬ m.any (fun e => e.1 = q) = true := by
      intro hh
      obtain ⟨e, he, he'⟩ := List.any_eq_true.1 hh
      exact h (List.mem_map.2 ⟨e, he, by simpa using he'⟩)
    simp only [h', h, ite_false, Bool.false_eq_true]
    simp

theorem accum_nodup (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) (h : (m.map Prod.fst).Nodup) :
    ((accum m q v).map Prod.fst).Nodup := by
  rw [accum_keys]
  split
  · exact h
  · rename_i hq
    rw [List.nodup_append]
    simp_all
    intro a x hx rfl; exact hq x hx

theorem accum_mem (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) (p : ℕ) :
    p ∈ (accum m q v).map Prod.fst ↔ p = q ∨ p ∈ m.map Prod.fst := by
  rw [accum_keys]
  split
  · constructor
    · exact Or.inr
    · rintro (rfl | h) <;> assumption
  · simp [or_comm]

theorem width_getD (L : List Reg) (j : ℕ) :
    (L.map Reg.width).getD j 0 = (L.getD j Reg.empty).width := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? <;> rfl


def pcMT (L : List Reg) (f : List Bool) (md : ℕ) (t : Term) (p : ℕ) : Prop :=
  (∃ i, i < (L.getD t.j Reg.empty).width ∧ min (md - t.h) (L.getD t.j Reg.empty).width ≤ i ∧
      p = qAt (L.getD t.j Reg.empty).qubits i) ∨
    (1 ≤ min (md - t.h) (L.getD t.j Reg.empty).width ∧ f.getD t.j false = true ∧
      min (md - t.h) (L.getD t.j Reg.empty).width = (L.getD t.j Reg.empty).width ∧
      p = qAt (L.getD t.j Reg.empty).qubits ((L.getD t.j Reg.empty).width - 1))

def pcAd (L : List Reg) (R : Reg) (md : ℕ) (t : Term) : List Adder :=
  if 1 ≤ min (md - t.h) (L.getD t.j Reg.empty).width then
    [⟨(L.getD t.j Reg.empty).qubits.take (min (md - t.h) (L.getD t.j Reg.empty).width),
      ((R.drop t.h).take (min (md - t.h) (L.getD t.j Reg.empty).width)).qubits, t.s,
      t.s * 2 ^ (t.h + min (md - t.h) (L.getD t.j Reg.empty).width)⟩]
  else []

theorem foldl_accum (g : ℕ → ℕ) (v : ℕ → ℤ) (is : List ℕ) : ∀ (st0 : List (ℕ × ℤ)),
    (st0.map Prod.fst).Nodup →
    ((is.foldl (fun st i => accum st (g i) (v i)) st0).map Prod.fst).Nodup ∧
    ∀ p, p ∈ (is.foldl (fun st i => accum st (g i) (v i)) st0).map Prod.fst ↔
      p ∈ st0.map Prod.fst ∨ ∃ i ∈ is, p = g i := by
  induction is with
  | nil => intro st0 h; simp [h]
  | cons i is ih =>
    intro st0 h
    obtain ⟨h1, h2⟩ := ih (accum st0 (g i) (v i)) (accum_nodup _ _ _ h)
    refine ⟨h1, fun p => ?_⟩
    rw [List.foldl_cons, h2, accum_mem]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem sideStep_spec (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (t : Term) (h : (acc.1.map Prod.fst).Nodup) :
    ((sideStep L f R md acc t).1.map Prod.fst).Nodup ∧
    (∀ p, p ∈ (sideStep L f R md acc t).1.map Prod.fst ↔
      p ∈ acc.1.map Prod.fst ∨ pcMT L f md t p) ∧
    (sideStep L f R md acc t).2.1 = acc.2.1 ++ pcAd L R md t := by
  obtain ⟨h1, h2⟩ := foldl_accum (qAt (L.getD t.j Reg.empty).qubits)
    (fun i => t.s * 2 ^ t.h * (wts (L.getD t.j Reg.empty).width (f.getD t.j false)).getD i 0)
    ((List.range (L.getD t.j Reg.empty).width).filter
      (min (md - t.h) (L.getD t.j Reg.empty).width ≤ ·)) acc.1 h
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h2
  unfold sideStep pcMT pcAd
  simp only []
  split_ifs with ha hs
  · refine ⟨accum_nodup _ _ _ h1, fun p => ?_, rfl⟩
    rw [accum_mem, h2]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    constructor
    · rintro (rfl | h | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨ha, hs.1, hs.2, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, hi1, hi2, rfl⟩)
    · rintro (h | ⟨i, hi1, hi2, rfl⟩ | ⟨_, _, _, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact Or.inl rfl
  · refine ⟨h1, fun p => ?_, rfl⟩
    rw [h2]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hs
    constructor
    · rintro (h | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, hi1, hi2, rfl⟩)
    · rintro (h | ⟨i, hi1, hi2, rfl⟩ | ⟨_, hf, he, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · exact absurd he (hs hf)
  · refine ⟨h1, fun p => ?_, by simp⟩
    rw [h2]
    constructor
    · rintro (h | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, hi1, hi2, rfl⟩)
    · rintro (h | ⟨i, hi1, hi2, rfl⟩ | ⟨h1', _, _, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · exact absurd h1' ha

theorem sideFold_spec (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) :
    ∀ (ts : List Term) (acc : List (ℕ × ℤ) × List Adder × ℤ), (acc.1.map Prod.fst).Nodup →
    ((ts.foldl (sideStep L f R md) acc).1.map Prod.fst).Nodup ∧
    (∀ p, p ∈ (ts.foldl (sideStep L f R md) acc).1.map Prod.fst ↔
      p ∈ acc.1.map Prod.fst ∨ ∃ t ∈ ts, pcMT L f md t p) ∧
    (ts.foldl (sideStep L f R md) acc).2.1 = acc.2.1 ++ ts.flatMap (pcAd L R md) := by
  intro ts
  induction ts with
  | nil => intro acc h; simp [h]
  | cons t ts ih =>
    intro acc h
    obtain ⟨s1, s2, s3⟩ := sideStep_spec L f R md acc t h
    obtain ⟨i1, i2, i3⟩ := ih _ s1
    refine ⟨i1, fun p => ?_, ?_⟩
    · rw [List.foldl_cons, i2, s2]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [List.foldl_cons, i3, s3, List.flatMap_cons, List.append_assoc]

theorem sidePlan_spec (L : List Reg) (f : List Bool) (rp : RowPlan) :
    ((sidePlan L f rp).static.map Prod.fst).Nodup ∧
    (∀ p, p ∈ (sidePlan L f rp).static.map Prod.fst ↔
      p = lastQ (L.getD rp.d Reg.empty) ∨
        ∃ t ∈ rp.terms, pcMT L f ((L.getD rp.d Reg.empty).width - 1) t p) ∧
    (sidePlan L f rp).adders = rp.terms.flatMap
      (pcAd L ((L.getD rp.d Reg.empty).take ((L.getD rp.d Reg.empty).width - 1))
        ((L.getD rp.d Reg.empty).width - 1)) ∧
    (sidePlan L f rp).R = (L.getD rp.d Reg.empty).take ((L.getD rp.d Reg.empty).width - 1) ∧
    (sidePlan L f rp).cin = lastQ (L.getD rp.d Reg.empty) := by
  obtain ⟨i1, i2, i3⟩ := sideFold_spec L f
    ((L.getD rp.d Reg.empty).take ((L.getD rp.d Reg.empty).width - 1))
    ((L.getD rp.d Reg.empty).width - 1) rp.terms ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0)
    (by simp)
  refine ⟨accum_nodup _ _ _ i1, fun p => ?_, by rw [List.nil_append] at i3; exact i3, rfl, rfl⟩
  simp only [sidePlan]
  rw [accum_mem, i2]
  simp only [List.map_cons, List.map_nil, List.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem foldl_min_le (l : List ℕ) : ∀ init i, l.foldl min init ≤ i ↔ init ≤ i ∨ ∃ x ∈ l, x ≤ i := by
  induction l with
  | nil => intro init i; simp
  | cons x l ih =>
    intro init i
    rw [List.foldl_cons, ih, min_le_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem qAt_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : qAt l i ∈ l := by
  unfold qAt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- grouped static bits of source limb `j`. -/
def pcLo (L : List Reg) (md : ℕ) (ts : List Term) (j : ℕ) : ℕ :=
  ((ts.filter (fun t => decide (t.j = j))).map
    (fun t => min (md - t.h) (L.getD t.j Reg.empty).width)).foldl min (L.getD j Reg.empty).width

def pcSg (L : List Reg) (f : List Bool) (md : ℕ) (ts : List Term) (j : ℕ) : Bool :=
  f.getD j false && (ts.filter (fun t => decide (t.j = j))).any (fun t =>
    decide (min (md - t.h) (L.getD t.j Reg.empty).width = (L.getD j Reg.empty).width ∧
      1 ≤ (L.getD j Reg.empty).width)) &&
    decide (pcLo L md ts j = (L.getD j Reg.empty).width)

def pcG (L : List Reg) (f : List Bool) (md : ℕ) (ts : List Term) (j : ℕ) : Finset ℕ :=
  (Finset.Ico (pcLo L md ts j) (L.getD j Reg.empty).width).image (qAt (L.getD j Reg.empty).qubits) ∪
    (if pcSg L f md ts j then {qAt (L.getD j Reg.empty).qubits ((L.getD j Reg.empty).width - 1)}
      else ∅)

theorem pcLo_le (L : List Reg) (md : ℕ) (ts : List Term) (j : ℕ) :
    pcLo L md ts j ≤ (L.getD j Reg.empty).width := by
  unfold pcLo; rw [foldl_min_le]; exact Or.inl le_rfl

theorem pcG_mem (L : List Reg) (f : List Bool) (md : ℕ) (ts : List Term) (j p : ℕ) :
    (∃ t ∈ ts, t.j = j ∧ pcMT L f md t p) ↔ p ∈ pcG L f md ts j := by
  have hlo := pcLo_le L md ts j
  constructor
  · rintro ⟨t, ht, rfl, hm⟩
    unfold pcG
    rw [Finset.mem_union, Finset.mem_image]
    rcases hm with ⟨i, hi1, hi2, rfl⟩ | ⟨h1, hf, he, rfl⟩
    · refine Or.inl ⟨i, ?_, rfl⟩
      rw [Finset.mem_Ico]
      refine ⟨?_, hi1⟩
      unfold pcLo; rw [foldl_min_le]
      exact Or.inr ⟨_, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp⟩, rfl⟩, hi2⟩
    · by_cases hl : pcLo L md ts t.j = (L.getD t.j Reg.empty).width
      · right
        have : pcSg L f md ts t.j = true := by
          unfold pcSg
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
          refine ⟨⟨hf, t, List.mem_filter.2 ⟨ht, by simp⟩, ?_⟩, hl⟩
          omega
        rw [ite_eq_left this]; exact Finset.mem_singleton_self _
      · refine Or.inl ⟨_, ?_, rfl⟩
        rw [Finset.mem_Ico]; omega
  · intro hp
    unfold pcG at hp
    rw [Finset.mem_union, Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩ | hp
    · rw [Finset.mem_Ico] at hi
      have := hi.1
      unfold pcLo at this; rw [foldl_min_le] at this
      rcases this with h | ⟨x, hx, hxi⟩
      · omega
      · obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hx
        obtain ⟨ht, htj⟩ := List.mem_filter.1 htm
        simp only [decide_eq_true_eq] at htj
        subst htj
        exact ⟨t, ht, rfl, Or.inl ⟨i, hi.2, hxi, rfl⟩⟩
    · split_ifs at hp with hs
      · rw [Finset.mem_singleton] at hp
        subst hp
        unfold pcSg at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs
        obtain ⟨⟨hf, t, htm, hte⟩, _⟩ := hs
        obtain ⟨ht, htj⟩ := List.mem_filter.1 htm
        simp only [decide_eq_true_eq] at htj
        subst htj
        exact ⟨t, ht, rfl, Or.inr ⟨by omega, hf, hte.1, rfl⟩⟩
      · simp at hp

theorem pcG_sub (L : List Reg) (f : List Bool) (md : ℕ) (ts : List Term) (j p : ℕ)
    (hp : p ∈ pcG L f md ts j) : p ∈ (L.getD j Reg.empty).qubits := by
  unfold pcG at hp
  rw [Finset.mem_union, Finset.mem_image] at hp
  rcases hp with ⟨i, hi, rfl⟩ | hp
  · rw [Finset.mem_Ico] at hi
    exact qAt_mem _ _ hi.2
  · split_ifs at hp with hs
    · rw [Finset.mem_singleton] at hp
      subst hp
      unfold pcSg at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hs
      obtain ⟨⟨_, t, _, hte⟩, _⟩ := hs
      have h2 := hte.2
      exact qAt_mem _ _ (by unfold Reg.width at *; omega)
    · simp at hp

theorem pcG_card (L : List Reg) (f : List Bool) (md : ℕ) (ts : List Term) (j : ℕ) :
    (pcG L f md ts j).card = ((L.getD j Reg.empty).width - pcLo L md ts j) +
      (if pcSg L f md ts j then 1 else 0) := by
  unfold pcG
  split_ifs with hs
  · have hl : pcLo L md ts j = (L.getD j Reg.empty).width := by
      unfold pcSg at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.2
    rw [hl]; simp
  · rw [Finset.union_empty, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hn := (L.getD j Reg.empty).nodup
    unfold qAt at hab
    unfold Reg.width at ha hb
    rw [List.getD_eq_getElem _ _ ha.2, List.getD_eq_getElem _ _ hb.2] at hab
    exact (hn.getElem_inj_iff).1 hab

theorem foldl_add2 (g h : ℕ → ℕ) (l : List ℕ) : ∀ n,
    l.foldl (fun acc j => acc + g j + h j) n = n + (l.map (fun j => g j + h j)).sum := by
  induction l with
  | nil => intro n; simp
  | cons x l ih => intro n; rw [List.foldl_cons, ih]; simp; omega

theorem static_count (L : List Reg) (f : List Bool) (rp : RowPlan)
    (hdisj : ∀ i j, i < L.length → j < L.length → i ≠ j →
      (L.getD i Reg.empty).qubits.Disjoint (L.getD j Reg.empty).qubits)
    (hd : rp.d < L.length) (hDw : 1 ≤ (L.getD rp.d Reg.empty).width)
    (ht : ∀ t ∈ rp.terms, t.j < L.length ∧ t.j ≠ rp.d) :
    (sidePlan L f rp).static.length = 1 + ((rp.terms.map (·.j)).dedup.map (fun j =>
      ((L.getD j Reg.empty).width - pcLo L ((L.getD rp.d Reg.empty).width - 1) rp.terms j) +
      (if pcSg L f ((L.getD rp.d Reg.empty).width - 1) rp.terms j then 1 else 0))).sum := by
  obtain ⟨hn, hm, -⟩ := sidePlan_spec L f rp
  set md := (L.getD rp.d Reg.empty).width - 1
  set js := (rp.terms.map (·.j)).dedup
  have hcin : lastQ (L.getD rp.d Reg.empty) ∈ (L.getD rp.d Reg.empty).qubits :=
    by unfold lastQ; exact qAt_mem _ _ (by unfold Reg.width at *; omega)
  have hjs : ∀ j ∈ js, j < L.length ∧ j ≠ rp.d := by
    intro j hj
    obtain ⟨t, ht', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hj)
    exact ht t ht'
  have heq : ((sidePlan L f rp).static.map Prod.fst).toFinset =
      insert (lastQ (L.getD rp.d Reg.empty)) (js.toFinset.biUnion (pcG L f md rp.terms)) := by
    ext p
    rw [List.mem_toFinset, hm, Finset.mem_insert, Finset.mem_biUnion]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨t, ht', hmt⟩
      refine ⟨t.j, List.mem_toFinset.2 (List.mem_dedup.2 (List.mem_map.2 ⟨t, ht', rfl⟩)), ?_⟩
      exact (pcG_mem L f md rp.terms t.j p).1 ⟨t, ht', rfl, hmt⟩
    · rintro ⟨j, -, hp⟩
      obtain ⟨t, ht', -, hmt⟩ := (pcG_mem L f md rp.terms j p).2 hp
      exact ⟨t, ht', hmt⟩
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hn, heq,
    Finset.card_insert_of_notMem, Finset.card_biUnion, List.sum_toFinset _ (List.nodup_dedup _)]
  · rw [add_comm]
    congr 1
    apply congrArg
    apply List.map_congr_left
    intro j _
    exact pcG_card L f md rp.terms j
  · intro i hi j hj hij
    rw [Finset.mem_coe, List.mem_toFinset] at hi hj
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    exact hdisj i j (hjs i hi).1 (hjs j hj).1 hij (pcG_sub L f md rp.terms i p hpi)
      (pcG_sub L f md rp.terms j p hpj)
  · rw [Finset.mem_biUnion]
    rintro ⟨j, hj, hp⟩
    rw [List.mem_toFinset] at hj
    exact hdisj j rp.d (hjs j hj).1 hd (hjs j hj).2 (pcG_sub L f md rp.terms j _ hp) hcin

theorem pcAd_widths (L : List Reg) (R : Reg) (md : ℕ) (ts : List Term) :
    (ts.flatMap (pcAd L R md)).map (·.A.length) =
      (ts.map (fun t => min (md - t.h) (L.getD t.j Reg.empty).width)).filter (fun a => decide (1 ≤ a)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.filter_cons]
    unfold pcAd
    by_cases h : 1 ≤ min (md - t.h) (L.getD t.j Reg.empty).width
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
      simp only [List.map_cons, List.map_nil, List.length_take, List.cons_append, List.nil_append]
      congr 1
      unfold Reg.width; omega
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
      simp

theorem getD_mem_limbQubits (L : List Reg) (j p : ℕ) (hj : j < L.length)
    (hp : p ∈ (L.getD j Reg.empty).qubits) : p ∈ limbQubits L := by
  unfold limbQubits
  rw [List.mem_flatMap]
  exact ⟨_, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, hp⟩



/-- N7(a): the adder widths of `sidePlan` are `(sideShape ..).2`. -/
theorem sidePlan_adder_widths (x : Reg) (k W : ℕ) (_hW1 : 1 ≤ W) (hW : W * k ≤ x.width)
    (f : List Bool) (rp : RowPlan) (_hd : rp.d < k) (_ht : ∀ t ∈ rp.terms, t.j < k ∧ t.j ≠ rp.d) :
    ((sidePlan (limbs x k W) f rp).adders.map (·.A.length))
      = (sideShape (limbWidths x.width k W) f rp).2 := by
  obtain ⟨_, hws⟩ := limbs_widths x k W hW
  rw [(sidePlan_spec _ f rp).2.2.1, ← hws]
  unfold sideShape
  simp only [width_getD]
  exact pcAd_widths _ _ _ _

/-- N7(b): the residue has width `ws[d] - 1` and the borrowed bit is in the destination limb. -/
theorem sidePlan_R (x : Reg) (k W : ℕ) (hW1 : 1 ≤ W) (hW : W * k ≤ x.width)
    (f : List Bool) (rp : RowPlan) (hd : rp.d < k) :
    (sidePlan (limbs x k W) f rp).R.width = (limbWidths x.width k W).getD rp.d 0 - 1 ∧
      (sidePlan (limbs x k W) f rp).cin ∈ ((limbs x k W).getD rp.d Reg.empty).qubits ∧
      (sidePlan (limbs x k W) f rp).R.qubits ⊆ ((limbs x k W).getD rp.d Reg.empty).qubits := by
  obtain ⟨hlen, hws⟩ := limbs_widths x k W hW
  obtain ⟨-, -, -, hR, hc⟩ := sidePlan_spec (limbs x k W) f rp
  have hpos := limbs_width_pos x k W hW1 hW rp.d hd
  rw [hR, hc, ← hws, width_getD]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Reg.width, Reg.take, List.length_take]
    omega
  · unfold lastQ
    exact qAt_mem _ _ (by unfold Reg.width at *; omega)
  · exact List.take_subset _ _

/-- N7(c): the number of distinct static bits is `(sideShape ..).1`. -/
theorem sidePlan_static_length (x : Reg) (k W : ℕ) (hW1 : 1 ≤ W) (hW : W * k ≤ x.width)
    (f : List Bool) (rp : RowPlan) (hd : rp.d < k) (ht : ∀ t ∈ rp.terms, t.j < k ∧ t.j ≠ rp.d) :
    (sidePlan (limbs x k W) f rp).static.length
      = (sideShape (limbWidths x.width k W) f rp).1 := by
  obtain ⟨hlen, hws⟩ := limbs_widths x k W hW
  rw [static_count (limbs x k W) f rp
    (fun i j hi hj hij => limbs_disjoint x k W hW i j (by rw [hlen] at hi; exact hi) (by rw [hlen] at hj; exact hj) hij)
    (by rw [hlen]; exact hd) (limbs_width_pos x k W hW1 hW rp.d hd)
    (fun t ht' => ⟨by rw [hlen]; exact (ht t ht').1, (ht t ht').2⟩), ← hws]
  unfold sideShape
  simp only [width_getD]
  rw [foldl_add2, zero_add]
  rfl

/-- N7(d): static keys, adder carries and adder operands lie in the limbs' qubits. -/
theorem sidePlan_inside (x : Reg) (k W : ℕ) (hW1 : 1 ≤ W) (hW : W * k ≤ x.width)
    (f : List Bool) (rp : RowPlan) (hd : rp.d < k) (ht : ∀ t ∈ rp.terms, t.j < k ∧ t.j ≠ rp.d) :
    (∀ e ∈ (sidePlan (limbs x k W) f rp).static, e.1 ∈ limbQubits (limbs x k W)) ∧
      (∀ ad ∈ (sidePlan (limbs x k W) f rp).adders, 1 ≤ ad.A.length ∧
        qAt ad.A (ad.A.length - 1) ∈ limbQubits (limbs x k W)) := by
  obtain ⟨hlen, hws⟩ := limbs_widths x k W hW
  obtain ⟨-, hm, hA, -, -⟩ := sidePlan_spec (limbs x k W) f rp
  have hpos := limbs_width_pos x k W hW1 hW rp.d hd
  refine ⟨fun e he => ?_, fun ad had => ?_⟩
  · have := (hm e.1).1 (List.mem_map.2 ⟨e, he, rfl⟩)
    rcases this with h | ⟨t, ht', hmt⟩
    · rw [h]
      refine getD_mem_limbQubits _ rp.d _ (by rw [hlen]; exact hd) ?_
      unfold lastQ
      exact qAt_mem _ _ (by unfold Reg.width at *; omega)
    · refine getD_mem_limbQubits _ t.j _ (by rw [hlen]; exact (ht t ht').1) ?_
      rcases hmt with ⟨i, hi, -, h⟩ | ⟨h1, -, -, h⟩
      · rw [h]; exact qAt_mem _ _ hi
      · rw [h]
        have h2 := le_trans h1 (min_le_right _ _)
        exact qAt_mem _ _ (by unfold Reg.width at *; omega)
  · rw [hA, List.mem_flatMap] at had
    obtain ⟨t, ht', had⟩ := had
    unfold pcAd at had
    split_ifs at had with h1
    · rw [List.mem_singleton] at had
      subst had
      have hle := min_le_right (((limbs x k W).getD rp.d Reg.empty).width - 1 - t.h)
        ((limbs x k W).getD t.j Reg.empty).width
      simp only [List.length_take, Reg.width] at hle h1 ⊢
      refine ⟨by omega, ?_⟩
      refine getD_mem_limbQubits _ t.j _ (by rw [hlen]; exact (ht t ht').1) ?_
      exact List.take_subset _ _ (qAt_mem _ _ (by rw [List.length_take]; omega))
    · simp at had

/-! ## N8 Departure and return costs -/

theorem seq_assoc_pD (a b c : GateResources) :
    GateResources.seq (GateResources.seq a b) c = GateResources.seq a (GateResources.seq b c) := by
  simp [GateResources.seq, Nat.add_assoc, Nat.max_assoc]

theorem seq_comm_pD (a b : GateResources) : GateResources.seq a b = GateResources.seq b a := by
  simp [GateResources.seq, Nat.add_comm, Nat.max_comm]

theorem seq_empty_pD (a : GateResources) : GateResources.seq {} a = a := by
  simp [GateResources.seq]

theorem seq_empty_right_pD (a : GateResources) : GateResources.seq a {} = a := by
  simp [GateResources.seq]

theorem seq_swap_pD (a b c d : GateResources) :
    GateResources.seq (GateResources.seq a b) (GateResources.seq c d)
      = GateResources.seq (GateResources.seq a c) (GateResources.seq b d) := by
  simp only [GateResources.seq, GateResources.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem foldl_seq_pD (l : List GateResources) (acc : GateResources) :
    l.foldl GateResources.seq acc = GateResources.seq acc (l.foldl GateResources.seq {}) := by
  induction l generalizing acc with
  | nil => simp [GateResources.seq]
  | cons r l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (GateResources.seq {} r), seq_empty_pD, seq_assoc_pD]

theorem foldl_cons_pD (r : GateResources) (l : List GateResources) :
    (r :: l).foldl GateResources.seq {} = GateResources.seq r (l.foldl GateResources.seq {}) := by
  simp only [List.foldl_cons]
  rw [foldl_seq_pD, seq_empty_pD]

theorem foldl_append_pD (l1 l2 : List GateResources) :
    (l1 ++ l2).foldl GateResources.seq {}
      = GateResources.seq (l1.foldl GateResources.seq {}) (l2.foldl GateResources.seq {}) := by
  rw [List.foldl_append, foldl_seq_pD l2]

theorem foldl_reverse_pD (l : List GateResources) :
    l.reverse.foldl GateResources.seq {} = l.foldl GateResources.seq {} := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.reverse_cons, foldl_append_pD, ih, foldl_cons_pD]
    simp only [List.foldl_cons, List.foldl_nil, seq_empty_pD, seq_empty_right_pD]
    rw [foldl_seq_pD l r]
    exact seq_comm_pD _ _

theorem foldl_map_add_pD {α : Type} (l : List α) (f g : α → GateResources) :
    (l.map fun x => GateResources.seq (f x) (g x)).foldl GateResources.seq {}
      = GateResources.seq ((l.map f).foldl GateResources.seq {})
          ((l.map g).foldl GateResources.seq {}) := by
  induction l with
  | nil => simp [GateResources.seq]
  | cons x l ih =>
    simp only [List.map_cons, foldl_cons_pD, ih]
    exact seq_swap_pD _ _ _ _

theorem foldl_map_const_pD {α : Type} (l : List α) (r : GateResources) (hr : r.cleanAnc = 0) :
    (l.map fun _ => r).foldl GateResources.seq {} = scale l.length r := by
  induction l with
  | nil => simp [scale]
  | cons x l ih =>
    simp only [List.map_cons, foldl_cons_pD, ih, List.length_cons]
    simp only [GateResources.seq, scale, GateResources.mk.injEq, Nat.succ_mul, hr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem scale_add_pD (m n : ℕ) (r : GateResources) :
    scale (m + n) r = GateResources.seq (scale m r) (scale n r) := by
  simp [GateResources.seq, scale, Nat.add_mul]

theorem scale_scale_pD (m n : ℕ) (r : GateResources) :
    scale m (scale n r) = scale (m * n) r := by
  simp [scale, Nat.mul_assoc]

theorem scale_cleanAnc_pD (n : ℕ) (r : GateResources) : (scale n r).cleanAnc = 0 := rfl

theorem opsCost_nil_pD (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) :
    opsCost ch chc bound [] = {} := rfl

theorem opsCost_cons_pD (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (o : Op) (os : List Op) :
    opsCost ch chc bound (o :: os)
      = GateResources.seq (opCost ch chc bound o) (opsCost ch chc bound os) := by
  unfold opsCost
  simp only [List.map_cons]
  exact foldl_cons_pD _ _

theorem opsCost_append_pD (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (l1 l2 : List Op) :
    opsCost ch chc bound (l1 ++ l2)
      = GateResources.seq (opsCost ch chc bound l1) (opsCost ch chc bound l2) := by
  unfold opsCost
  rw [List.map_append, foldl_append_pD]

theorem opsCost_reverse_pD (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (l : List Op) :
    opsCost ch chc bound l.reverse = opsCost ch chc bound l := by
  unfold opsCost
  rw [List.map_reverse, foldl_reverse_pD]

theorem opsCost_flatMap_pD {α : Type} (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (L : List α)
    (f : α → List Op) :
    opsCost ch chc bound (L.flatMap f)
      = (L.map fun a => opsCost ch chc bound (f a)).foldl GateResources.seq {} := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, opsCost_append_pD, ih, List.map_cons, foldl_cons_pD]

theorem tapsAgainst_cost_pD (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ctrl : Option ℕ)
    (a : Angle) (Pl : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ) :
    opsCost ch chc bound (tapsAgainst ctrl a Pl b γ) = scale Pl.length (tapCost ctrl.isSome) := by
  unfold tapsAgainst
  rw [tapBlock_cost, List.length_map]

theorem tapsAgainst_inside_pD (Sx Sz : List ℕ) (ctrl : Option ℕ) (hc : CtrlOut Sx Sz ctrl)
    (a : Angle) (Pl : List (ℕ × ℤ)) (side other : List ℕ)
    (hside : (side = Sx ∧ other = Sz) ∨ (side = Sz ∧ other = Sx))
    (hPl : ∀ p ∈ Pl, p.1 ∈ other) (b : ℕ) (hb : b ∈ side) (γ : ℤ) :
    ∀ o ∈ tapsAgainst ctrl a Pl b γ, Inside Sx Sz ctrl o := by
  unfold tapsAgainst
  apply tapBlock_inside Sx Sz ctrl hc
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨hb, ?_⟩
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hPl q hq
  · right
    refine ⟨hb, ?_⟩
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hPl q hq

/-- N8: cost of a departure. `Pl` is the linear form tapped against, `sp` the side plan; every
adder has `|A| ≥ 1`. The cost does not depend on the tap angles/weights. -/
theorem departWith_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ctrl : Option ℕ) (a : Angle)
    (Pl : List (ℕ × ℤ)) (sp : SidePlan) (_hA : ∀ ad ∈ sp.adders, 1 ≤ ad.A.length) :
    opsCost ch chc bound (departWith id sp (tapsAgainst ctrl a Pl))
      = GateResources.seq
          (scale ((sp.static.length + sp.adders.length) * Pl.length) (tapCost ctrl.isSome))
          ((sp.adders.map fun ad => halfCost ad.A.length).foldl GateResources.seq {}) := by
  have hT := fun b γ => tapsAgainst_cost_pD ch chc bound ctrl a Pl b γ
  unfold departWith
  simp only [List.map_id, opsCost_append_pD, opsCost_flatMap_pD]
  have hst : (sp.static.map fun e => opsCost ch chc bound (tapsAgainst ctrl a Pl e.1 e.2))
      = sp.static.map fun _ => scale Pl.length (tapCost ctrl.isSome) :=
    List.map_congr_left (fun e _ => hT e.1 e.2)
  have had : (sp.adders.map fun ad => opsCost ch chc bound
        (if 0 < ad.s then
          (majHalf ad.A ad.B sp.cin) ++ tapsAgainst ctrl a Pl (qAt ad.A (ad.A.length - 1)) ad.kappa ++
            (umaHalf ad.A ad.B sp.cin)
        else
          (umaHalf ad.A ad.B sp.cin).reverse ++ tapsAgainst ctrl a Pl (qAt ad.A (ad.A.length - 1)) ad.kappa ++
            (majHalf ad.A ad.B sp.cin).reverse))
      = sp.adders.map fun ad => GateResources.seq (scale Pl.length (tapCost ctrl.isSome))
          (halfCost ad.A.length) := by
    apply List.map_congr_left
    intro ad _
    obtain ⟨hm1, hm2⟩ := majHalf_cost ch chc bound ad.A ad.B sp.cin
    obtain ⟨hu1, hu2⟩ := umaHalf_cost ch chc bound ad.A ad.B sp.cin
    split
    · simp only [opsCost_append_pD, hm2, hu2, hT]
      simp only [GateResources.seq, halfCost, scale, GateResources.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · simp only [opsCost_append_pD, opsCost_reverse_pD, hm2, hu2, hT]
      simp only [GateResources.seq, halfCost, scale, GateResources.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [hst, had, foldl_map_add_pD, foldl_map_const_pD _ _ (by simp [tapCost]; split <;> rfl),
    foldl_map_const_pD _ _ (by simp [tapCost]; split <;> rfl)]
  rw [← seq_assoc_pD, ← scale_add_pD, scale_scale_pD]

/-- N8: cost of a return. -/
theorem retOps_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (sp : SidePlan)
    (hA : ∀ ad ∈ sp.adders, 1 ≤ ad.A.length) :
    opsCost ch chc bound (retOps sp)
      = (sp.adders.map fun ad => retCost ad.A.length).foldl GateResources.seq {} := by
  unfold retOps
  rw [opsCost_flatMap_pD, List.map_reverse, foldl_reverse_pD]
  congr 1
  apply List.map_congr_left
  intro ad had
  have h := addNoCarry_cost ch chc bound ad.A ad.B sp.cin (hA ad had)
  split
  · rw [opsCost_reverse_pD, h]
  · exact h

/-- N8: a departure is `Inside` when the static keys and carries are on one side and the linear
form on the other. -/
theorem departWith_inside (Sx Sz : List ℕ) (ctrl : Option ℕ) (hc : CtrlOut Sx Sz ctrl)
    (a : Angle) (Pl : List (ℕ × ℤ)) (sp : SidePlan) (side other : List ℕ)
    (hside : (side = Sx ∧ other = Sz) ∨ (side = Sz ∧ other = Sx))
    (hPl : ∀ p ∈ Pl, p.1 ∈ other) (hst : ∀ e ∈ sp.static, e.1 ∈ side)
    (hcar : ∀ ad ∈ sp.adders, qAt ad.A (ad.A.length - 1) ∈ side) :
    ∀ o ∈ departWith id sp (tapsAgainst ctrl a Pl), Inside Sx Sz ctrl o := by
  unfold departWith
  intro o ho
  simp only [List.mem_append, List.mem_flatMap] at ho
  rcases ho with ⟨e, he, ho⟩ | ⟨ad, had, ho⟩
  · exact tapsAgainst_inside_pD Sx Sz ctrl hc a Pl side other hside hPl e.1 (hst e he) e.2 o ho
  · obtain ⟨hmaj, huma, -⟩ := adder_inside Sx Sz ctrl ad.A ad.B sp.cin
    have hb := tapsAgainst_inside_pD Sx Sz ctrl hc a Pl side other hside hPl _ (hcar ad had) ad.kappa
    split at ho
    · simp only [List.map_id, List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact hmaj o ho
      · exact hb o ho
      · exact huma o ho
    · simp only [List.map_id, List.mem_append, List.mem_reverse] at ho
      rcases ho with (ho | ho) | ho
      · exact huma o ho
      · exact hb o ho
      · exact hmaj o ho

/-- N8: a return is `Inside` unconditionally. -/
theorem retOps_inside (Sx Sz : List ℕ) (ctrl : Option ℕ) (sp : SidePlan) :
    ∀ o ∈ retOps sp, Inside Sx Sz ctrl o := by
  unfold retOps
  intro o ho
  simp only [List.mem_flatMap] at ho
  obtain ⟨ad, -, ho⟩ := ho
  obtain ⟨-, -, hret⟩ := adder_inside Sx Sz ctrl ad.A ad.B sp.cin
  split at ho
  · exact hret o (List.mem_reverse.mp ho)
  · exact hret o ho

/-! ## N9 Child call -/

/-- N9: cost of `callChild` is `callChildCost`. -/
theorem callChild_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (l : ℕ) (ctrl : Option ℕ)
    (a : Angle) (X Z : Reg) (sx sz : Bool) :
    opsCost ch chc bound (callChild l ctrl a X Z sx sz)
      = callChildCost ctrl.isSome (chOf ctrl ch chc) bound X.width Z.width sx sz := by
  unfold callChild callChildCost
  by_cases h : X.width = 0 ∨ Z.width = 0
  · simp only [h, ite_true]; rfl
  · rw [ite_eq_right h, ite_eq_right h, opsCost_append_pD]
    dsimp only
    have hcomp : opsCost ch chc bound (compOps ctrl a X Z sx sz)
        = scale (if (!sx && !sz) = true then Z.width - 1 + (X.width - 1)
            else if (!sx) = true then Z.width else if (!sz) = true then X.width else 0)
            (tapCost ctrl.isSome) := by
      cases sx <;> cases sz <;>
        simp [compOps, opsCost_append_pD, tapBlock_cost, scale_add_pD, Reg.width];
        simp [opsCost_nil_pD, scale]
    rw [hcomp]
    cases ctrl <;> simp [opsCost_cons_pD, opsCost_nil_pD, opCost, chOf, seq_empty_right_pD]

/-- N9: `callChild` is `Inside` when `X` lies in `Sx` and `Z` in `Sz`. -/
theorem callChild_inside (Sx Sz : List ℕ) (ctrl : Option ℕ) (hc : CtrlOut Sx Sz ctrl) (l : ℕ)
    (a : Angle) (X Z : Reg) (sx sz : Bool) (hX : X.qubits ⊆ Sx) (hZ : Z.qubits ⊆ Sz) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, Inside Sx Sz ctrl o := by
  have hmem : ∀ q, q ∈ X.qubits → q ∈ Sx := fun q hq => hX hq
  have hmemZ : ∀ q, q ∈ Z.qubits → q ∈ Sz := fun q hq => hZ hq
  unfold callChild
  split
  · intro o ho; simp at ho
  · rename_i hw
    push Not at hw
    obtain ⟨hwx, hwz⟩ := hw
    have hXl : lastQ X ∈ X.qubits := by
      unfold lastQ qAt
      rw [List.getD_eq_getElem?_getD]
      have : X.width - 1 < X.qubits.length := by unfold Reg.width at hwx ⊢; omega
      rw [List.getElem?_eq_getElem this]
      exact List.getElem_mem _
    have hZl : lastQ Z ∈ Z.qubits := by
      unfold lastQ qAt
      rw [List.getD_eq_getElem?_getD]
      have : Z.width - 1 < Z.qubits.length := by unfold Reg.width at hwz ⊢; omega
      rw [List.getElem?_eq_getElem this]
      exact List.getElem_mem _
    have hXq : ∀ i, i < X.width → qAt X.qubits i ∈ X.qubits := by
      intro i hi
      unfold qAt
      rw [List.getD_eq_getElem?_getD]
      have : i < X.qubits.length := hi
      rw [List.getElem?_eq_getElem this]
      exact List.getElem_mem _
    have hZq : ∀ i, i < Z.width → qAt Z.qubits i ∈ Z.qubits := by
      intro i hi
      unfold qAt
      rw [List.getD_eq_getElem?_getD]
      have : i < Z.qubits.length := hi
      rw [List.getElem?_eq_getElem this]
      exact List.getElem_mem _
    -- tap blocks
    have hblk : ∀ (b : ℕ) (lst : List (ℕ × Angle)),
        ((b ∈ Sx ∧ ∀ p ∈ lst, p.1 ∈ Sz) ∨ (b ∈ Sz ∧ ∀ p ∈ lst, p.1 ∈ Sx)) →
        ∀ o ∈ tapBlock ctrl b lst, Inside Sx Sz ctrl o :=
      fun b lst hb => tapBlock_inside Sx Sz ctrl hc b lst hb
    intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · unfold compOps at ho
      split at ho
      · simp only [List.mem_append] at ho
        rcases ho with ho | ho
        · refine hblk _ _ (Or.inl ⟨hmem _ hXl, ?_⟩) o ho
          intro p hp
          simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          exact hmemZ _ (hZq j (by omega))
        · refine hblk _ _ (Or.inr ⟨hmemZ _ hZl, ?_⟩) o ho
          intro p hp
          simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          exact hmem _ (hXq j (by omega))
      split at ho
      · refine hblk _ _ (Or.inl ⟨hmem _ hXl, ?_⟩) o ho
        intro p hp
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact hmemZ _ (hZq j (by omega))
      split at ho
      · refine hblk _ _ (Or.inr ⟨hmemZ _ hZl, ?_⟩) o ho
        intro p hp
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact hmem _ (hXq j (by omega))
      · simp at ho
    · cases ctrl with
      | none => exact ⟨rfl, hX, hZ⟩
      | some c =>
        obtain ⟨h1, h2⟩ := hc c rfl
        exact ⟨rfl, h1, h2, hX, hZ⟩

/-! ## N10 Point program = `pointCost` -/

theorem seq_assoc_pE (a b c : GateResources) :
    GateResources.seq (GateResources.seq a b) c = GateResources.seq a (GateResources.seq b c) := by
  simp [GateResources.seq, Nat.add_assoc, Nat.max_assoc]

theorem seq_comm_pE (a b : GateResources) :
    GateResources.seq a b = GateResources.seq b a := by
  simp [GateResources.seq, Nat.add_comm, Nat.max_comm]

theorem seq_empty_pE (a : GateResources) : GateResources.seq {} a = a := by
  simp [GateResources.seq]

theorem seq_empty_r_pE (a : GateResources) : GateResources.seq a {} = a := by
  simp [GateResources.seq]

instance : Std.Associative GateResources.seq := ⟨seq_assoc_pE⟩
instance : Std.Commutative GateResources.seq := ⟨seq_comm_pE⟩

theorem foldl_seq_pE (l : List GateResources) (acc : GateResources) :
    l.foldl GateResources.seq acc = GateResources.seq acc (l.foldl GateResources.seq {}) := by
  induction l generalizing acc with
  | nil => simp [GateResources.seq]
  | cons r l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (GateResources.seq {} r), seq_empty_pE, seq_assoc_pE]

theorem sumRes_append_pE (l1 l2 : List GateResources) :
    (l1 ++ l2).foldl GateResources.seq {} =
      GateResources.seq (l1.foldl GateResources.seq {}) (l2.foldl GateResources.seq {}) := by
  rw [List.foldl_append, foldl_seq_pE l2]

theorem sumRes_map_seq_pE {α : Type} (l : List α) (f g : α → GateResources) :
    (l.map fun a => GateResources.seq (f a) (g a)).foldl GateResources.seq {} =
      GateResources.seq ((l.map f).foldl GateResources.seq {}) ((l.map g).foldl GateResources.seq {}) := by
  induction l with
  | nil => simp [GateResources.seq]
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons, seq_empty_pE]
    rw [foldl_seq_pE _ (f a), foldl_seq_pE _ (g a), foldl_seq_pE _ (GateResources.seq (f a) (g a)), ih]
    ac_rfl

theorem opsCost_append_pE (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (a b : List Op) :
    opsCost ch chc bound (a ++ b) =
      GateResources.seq (opsCost ch chc bound a) (opsCost ch chc bound b) := by
  unfold opsCost
  rw [List.map_append, sumRes_append_pE]

theorem opsCost_flatMap_pE {α : Type} (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (L : List α)
    (f : α → List Op) :
    opsCost ch chc bound (L.flatMap f) =
      (L.map fun a => opsCost ch chc bound (f a)).foldl GateResources.seq {} := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, opsCost_append_pE, ih, List.map_cons, List.foldl_cons, seq_empty_pE,
      foldl_seq_pE _ (opsCost ch chc bound (f a))]

theorem sum_filter_pE (l : List ℕ) (p : ℕ → Bool) (w : ℕ → ℕ) :
    (l.map fun j => if p j then w j else 0).sum = ((l.filter p).map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

theorem width_getD_pE (L : List Reg) (ws : List ℕ) (h : L.map Reg.width = ws) (j : ℕ) (_hj : j < L.length) :
    (L.getD j Reg.empty).width = ws.getD j 0 := by
  subst h
  have := List.getD_map (f := Reg.width) (l := L) (n := j) (d := Reg.empty)
  simpa [Reg.width, Reg.empty] using this.symm

theorem mem_support_pE {r : List ℤ} {j : ℕ} (h : j ∈ support r) : j < r.length ∧ r.getD j 0 ≠ 0 := by
  simpa [support] using h

theorem dest_mem_pE {r : List ℤ} {fl : List Bool} {d : ℕ} (h : dest? r fl = some d) :
    d ∈ support r := by
  unfold dest? at h
  simp only at h
  split at h
  · rename_i d' rest hm
    have h' : d' = d := Option.some.inj h
    have : d' ∈ (((support r).filter fun j => (r.getD j 0).natAbs = 1).filter
        (fun j => !fl.getD j false)) := by rw [hm]; simp
    rw [← h']
    exact (List.mem_filter.1 (List.mem_filter.1 this).1).1
  · have := List.mem_of_mem_head? h
    exact (List.mem_filter.1 this).1

theorem planRow_some_pE {r : List ℤ} {fl : List Bool} {rp : RowPlan} (h : planRow r fl = some rp) :
    rp.d ∈ support r ∧ ∀ t ∈ rp.terms, t.j ∈ support r ∧ t.j ≠ rp.d := by
  unfold planRow at h
  split at h
  · simp at h
  · rename_i d hd
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨dest_mem_pE hd, ?_⟩
    intro t ht
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at ht
    obtain ⟨j, ⟨hj, hne⟩, hs, _, rfl⟩ := ht
    exact ⟨hj, by simpa using hne⟩

theorem lin_reg_length_pE (R : Reg) (s : Bool) : (lin (.reg R s)).length = R.width := by
  simp [lin, wts, Reg.width]

theorem lin_reg_mem_pE (R : Reg) (s : Bool) : ∀ p ∈ lin (.reg R s), p.1 ∈ R.qubits := by
  intro p hp
  simp only [lin] at hp
  exact (List.of_mem_zip hp).1

theorem lin_row_mem_pE (r : List ℤ) (L : List Reg) (f : List Bool) :
    ∀ p ∈ lin (.row r L f), ∃ j ∈ support r, p.1 ∈ (L.getD j Reg.empty).qubits := by
  intro p hp
  simp only [lin, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨j, hj, hp⟩ := hp
  by_cases hz : r.getD j 0 = 0
  · rw [ite_eq_left hz] at hp
    exact (List.not_mem_nil hp).elim
  · rw [ite_eq_right hz] at hp
    obtain ⟨qw, hqw, rfl⟩ := List.mem_map.1 hp
    refine ⟨j, ?_, (List.of_mem_zip hqw).1⟩
    simp only [support, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hj, hz⟩

theorem lin_row_length_pE (r : List ℤ) (L : List Reg) (f : List Bool) :
    (lin (.row r L f)).length = ((support r).map fun j => (L.getD j Reg.empty).width).sum := by
  have h := sum_filter_pE (List.range r.length) (fun j => decide (r.getD j 0 ≠ 0))
    (fun j => (L.getD j Reg.empty).width)
  simp only [support]
  rw [← h]
  simp only [lin, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases hz : r.getD j 0 = 0
  · rw [ite_eq_left hz]
    simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.length_nil]
  · rw [ite_eq_right hz]
    simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_map,
      List.length_zip]
    simp [wts, Reg.width]

theorem limb_sub_pE (x : Reg) (k W : ℕ) (hW : W * k ≤ x.width) (j : ℕ) (hj : j < k) :
    ((limbs x k W).getD j Reg.empty).qubits ⊆ x.qubits :=
  fun _ ha => (limbs_sublist x k W hW j hj).subset ha

theorem limb_width_pE (x : Reg) (k W : ℕ) (hW : W * k ≤ x.width) (j : ℕ) (hj : j < k) :
    ((limbs x k W).getD j Reg.empty).width = (limbWidths x.width k W).getD j 0 :=
  width_getD_pE _ _ (limbs_widths x k W hW).2 j (by rw [(limbs_widths x k W hW).1]; exact hj)

theorem limbQubits_sub_pE (x : Reg) (k W : ℕ) (hW : W * k ≤ x.width) :
    limbQubits (limbs x k W) ⊆ x.qubits := by
  intro a ha
  simp only [limbQubits, List.mem_flatMap] at ha
  obtain ⟨L, hL, haL⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hL
  have hlen := (limbs_widths x k W hW).1
  have hjk : j < k := by rw [← hlen]; exact hj
  have : (limbs x k W).getD j Reg.empty = (limbs x k W)[j] := by
    simp [List.getD_eq_getElem?_getD, hj]
  exact limb_sub_pE x k W hW j hjk (by rw [this]; exact haL)

theorem evalPP_A_pE (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (xl zl : List Reg)
    (fl : List Bool) (j : ℕ) (hs : support r = [j]) (h1 : (r.getD j 0).natAbs = 1) :
    ∃ a' : Angle, evalPP l ctrl a (.row r xl fl) (.row r zl fl) =
      callChild l ctrl a' (xl.getD j Reg.empty) (zl.getD j Reg.empty) (fl.getD j false)
        (fl.getD j false) := by
  refine ⟨a * ((r.getD j 0 : ℤ) : ℚ) * ((r.getD j 0 : ℤ) : ℚ), ?_⟩
  simp only [evalPP, AF.norm, hs, h1, evalPPz, ite_true]

theorem evalPP_B_pE (_l : ℕ) (_ctrl : Option ℕ) (_a : Angle) (r : List ℤ) (_xl _zl : List Reg)
    (fl : List Bool) (hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1) :
    ∀ (L : List Reg) (a : Angle), AF.norm (.row r L fl) a = (.row r L fl, a) := by
  intro L a
  rcases hs : support r with _ | ⟨j, _ | ⟨j', js⟩⟩
  · simp [AF.norm, hs]
  · have := hB j hs
    simp only [AF.norm, hs, ite_eq_right this]
  · simp [AF.norm, hs]

theorem evalPP_none_pE (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (xl zl : List Reg)
    (fl : List Bool) (hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1)
    (hp : planRow r fl = none) :
    evalPP l ctrl a (.row r xl fl) (.row r zl fl) = [] := by
  have hn := evalPP_B_pE l ctrl a r xl zl fl hB
  simp only [evalPP, hn, hp]

theorem evalPP_some_pE (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (xl zl : List Reg)
    (fl : List Bool) (hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1)
    (rp : RowPlan) (hp : planRow r fl = some rp) :
    ∃ a1 a2 : Angle, evalPP l ctrl a (.row r xl fl) (.row r zl fl) =
      departWith id (sidePlan xl fl rp) (tapsAgainst ctrl a1 (lin (.row r zl fl))) ++
        ((departWith id (sidePlan zl fl rp)
            (tapsAgainst ctrl a2 (lin (.reg (sidePlan xl fl rp).R false))) ++
          (callChild l ctrl a2 (sidePlan xl fl rp).R (sidePlan zl fl rp).R false false ++
            retOps (sidePlan zl fl rp))) ++ retOps (sidePlan xl fl rp)) := by
  have hn := evalPP_B_pE l ctrl a r xl zl fl hB
  refine ⟨a * (rp.sigma : ℚ), a * (rp.sigma : ℚ) * (rp.sigma : ℚ), ?_⟩
  simp only [evalPP, hn, hp, evalPPz, List.append_assoc]

theorem pointCost_B_pE (cc : Bool) (ch : ℕ → ℕ → GateResources) (bound : ℕ) (r : List ℤ)
    (wsx wsz : List ℕ) (fl : List Bool) (hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1) :
    pointCost cc ch bound r wsx wsz fl = multiCost cc ch bound r wsx wsz fl := by
  unfold pointCost
  rcases hs : support r with _ | ⟨j, _ | ⟨j', js⟩⟩
  · rfl
  · have := hB j hs
    simp only [ite_eq_right this]
  · rfl

theorem tapCost_cleanAnc_pE (b : Bool) : (tapCost b).cleanAnc = 0 := by
  cases b <;> rfl

theorem row_length_pE (k : ℕ) (pt : Point) : (row k pt).length = k := by
  simp [row]

theorem evalPP_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (ctrl : Option ℕ) (l : ℕ)
    (a : Angle) (k W : ℕ) (x z : Reg) (r : List ℤ) (hr : r.length = k) (hW1 : 1 ≤ W)
    (hx : W * k ≤ x.width) (hz : W * k ≤ z.width) :
    opsCost ch chc bound
        (evalPP l ctrl a (.row r (limbs x k W) (limbFlags k true))
          (.row r (limbs z k W) (limbFlags k true)))
      = pointCost ctrl.isSome (chOf ctrl ch chc) bound r (limbWidths x.width k W)
          (limbWidths z.width k W) (limbFlags k true) := by
  by_cases hA : ∃ j, support r = [j] ∧ (r.getD j 0).natAbs = 1
  · obtain ⟨j, hs, h1⟩ := hA
    obtain ⟨a', ha'⟩ := evalPP_A_pE l ctrl a r (limbs x k W) (limbs z k W) (limbFlags k true) j hs h1
    rw [ha']
    have hj : j < k := by
      have := (mem_support_pE (r := r) (j := j) (by rw [hs]; simp)).1
      omega
    rw [callChild_cost]
    unfold pointCost
    rw [hs]
    simp only [ite_eq_left h1]
    rw [limb_width_pE x k W hx j hj, limb_width_pE z k W hz j hj]
  · have hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1 := fun j hs h1 => hA ⟨j, hs, h1⟩
    rw [pointCost_B_pE _ _ _ _ _ _ _ hB]
    cases hp : planRow r (limbFlags k true) with
    | none =>
      rw [evalPP_none_pE l ctrl a r _ _ _ hB hp]
      simp [multiCost, hp, opsCost]
    | some rp =>
      obtain ⟨a1, a2, he⟩ := evalPP_some_pE l ctrl a r (limbs x k W) (limbs z k W)
        (limbFlags k true) hB rp hp
      rw [he]
      obtain ⟨hd, ht⟩ := planRow_some_pE hp
      have hdk : rp.d < k := by
        have := (mem_support_pE hd).1
        omega
      have htk : ∀ t ∈ rp.terms, t.j < k ∧ t.j ≠ rp.d := fun t ht' =>
        ⟨by have := (mem_support_pE (ht t ht').1).1; omega, (ht t ht').2⟩
      have hx7 := sidePlan_inside x k W hW1 hx (limbFlags k true) rp hdk htk
      have hz7 := sidePlan_inside z k W hW1 hz (limbFlags k true) rp hdk htk
      have hxR := sidePlan_R x k W hW1 hx (limbFlags k true) rp hdk
      have hzR := sidePlan_R z k W hW1 hz (limbFlags k true) rp hdk
      have hxa := sidePlan_adder_widths x k W hW1 hx (limbFlags k true) rp hdk htk
      have hza := sidePlan_adder_widths z k W hW1 hz (limbFlags k true) rp hdk htk
      have hxs := sidePlan_static_length x k W hW1 hx (limbFlags k true) rp hdk htk
      have hzs := sidePlan_static_length z k W hW1 hz (limbFlags k true) rp hdk htk
      have hxA : ∀ ad ∈ (sidePlan (limbs x k W) (limbFlags k true) rp).adders, 1 ≤ ad.A.length :=
        fun ad h => (hx7.2 ad h).1
      have hzA : ∀ ad ∈ (sidePlan (limbs z k W) (limbFlags k true) rp).adders, 1 ≤ ad.A.length :=
        fun ad h => (hz7.2 ad h).1
      -- abbreviations
      generalize hspx : sidePlan (limbs x k W) (limbFlags k true) rp = spx at *
      generalize hspz : sidePlan (limbs z k W) (limbFlags k true) rp = spz at *
      have hpz : (lin (.row r (limbs z k W) (limbFlags k true))).length =
          ((support r).map fun j => (limbWidths z.width k W).getD j 0).sum := by
        rw [lin_row_length_pE]
        congr 1
        apply List.map_congr_left
        intro j hj
        exact limb_width_pE z k W hz j (by have := (mem_support_pE hj).1; omega)
      have hmdx : (lin (.reg spx.R false)).length = (limbWidths x.width k W).getD rp.d 0 - 1 := by
        rw [lin_reg_length_pE, hxR.1]
      have hmdz : spz.R.width = (limbWidths z.width k W).getD rp.d 0 - 1 := hzR.1
      have hmdx' : spx.R.width = (limbWidths x.width k W).getD rp.d 0 - 1 := hxR.1
      rw [opsCost_append_pE, opsCost_append_pE, opsCost_append_pE, opsCost_append_pE,
        departWith_cost _ _ _ _ _ _ _ hxA, departWith_cost _ _ _ _ _ _ _ hzA, callChild_cost,
        retOps_cost _ _ _ _ hxA, retOps_cost _ _ _ _ hzA, hpz, hmdx, hmdz, hmdx']
      simp only [multiCost, hp]
      rw [← hxs, ← hzs]
      -- adders
      have hadd : ∀ (sp : SidePlan), (∀ ad ∈ sp.adders, 1 ≤ ad.A.length) →
          ((sp.adders.map (·.A.length)).map adderCost).foldl GateResources.seq {} =
            GateResources.seq ((sp.adders.map fun ad => halfCost ad.A.length).foldl GateResources.seq {})
              ((sp.adders.map fun ad => retCost ad.A.length).foldl GateResources.seq {}) := by
        intro sp hsp
        rw [← sumRes_map_seq_pE]
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro ad had
        exact adderCost_split _ (hsp ad had)
      rw [← hxa, ← hza, List.length_map, List.length_map,
        ← List.foldl_map (f := adderCost) (g := GateResources.seq), List.map_append,
        sumRes_append_pE, hadd spx hxA, hadd spz hzA,
        scale_add _ _ _ (tapCost_cleanAnc_pE _)]
      ac_rfl

theorem evalPP_inside (ctrl : Option ℕ) (l : ℕ) (a : Angle) (k W : ℕ) (x z : Reg) (r : List ℤ)
    (hr : r.length = k) (hW1 : 1 ≤ W) (hx : W * k ≤ x.width) (hz : W * k ≤ z.width)
    (_hS : x.qubits.Disjoint z.qubits) (hc : CtrlOut x.qubits z.qubits ctrl) :
    ∀ o ∈ evalPP l ctrl a (.row r (limbs x k W) (limbFlags k true))
        (.row r (limbs z k W) (limbFlags k true)), Inside x.qubits z.qubits ctrl o := by
  by_cases hA : ∃ j, support r = [j] ∧ (r.getD j 0).natAbs = 1
  · obtain ⟨j, hs, h1⟩ := hA
    obtain ⟨a', ha'⟩ := evalPP_A_pE l ctrl a r (limbs x k W) (limbs z k W) (limbFlags k true) j hs h1
    rw [ha']
    have hj : j < k := by
      have := (mem_support_pE (r := r) (j := j) (by rw [hs]; simp)).1
      omega
    exact callChild_inside x.qubits z.qubits ctrl hc l a' _ _ _ _ (limb_sub_pE x k W hx j hj)
      (limb_sub_pE z k W hz j hj)
  · have hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1 := fun j hs h1 => hA ⟨j, hs, h1⟩
    cases hp : planRow r (limbFlags k true) with
    | none =>
      rw [evalPP_none_pE l ctrl a r _ _ _ hB hp]
      intro o ho; simp at ho
    | some rp =>
      obtain ⟨a1, a2, he⟩ := evalPP_some_pE l ctrl a r (limbs x k W) (limbs z k W)
        (limbFlags k true) hB rp hp
      rw [he]
      obtain ⟨hd, ht⟩ := planRow_some_pE hp
      have hdk : rp.d < k := by
        have := (mem_support_pE hd).1
        omega
      have htk : ∀ t ∈ rp.terms, t.j < k ∧ t.j ≠ rp.d := fun t ht' =>
        ⟨by have := (mem_support_pE (ht t ht').1).1; omega, (ht t ht').2⟩
      have hx7 := sidePlan_inside x k W hW1 hx (limbFlags k true) rp hdk htk
      have hz7 := sidePlan_inside z k W hW1 hz (limbFlags k true) rp hdk htk
      have hxR := sidePlan_R x k W hW1 hx (limbFlags k true) rp hdk
      have hzR := sidePlan_R z k W hW1 hz (limbFlags k true) rp hdk
      have hxRs : (sidePlan (limbs x k W) (limbFlags k true) rp).R.qubits ⊆ x.qubits :=
        fun a ha => limb_sub_pE x k W hx rp.d hdk (hxR.2.2 ha)
      have hzRs : (sidePlan (limbs z k W) (limbFlags k true) rp).R.qubits ⊆ z.qubits :=
        fun a ha => limb_sub_pE z k W hz rp.d hdk (hzR.2.2 ha)
      intro o ho
      simp only [List.mem_append] at ho
      rcases ho with ho | ((ho | ho | ho) | ho)
      · refine departWith_inside x.qubits z.qubits ctrl hc a1 _ _ x.qubits z.qubits
          (Or.inl ⟨rfl, rfl⟩) ?_ ?_ ?_ o ho
        · intro p hp'
          obtain ⟨j, hj, hpj⟩ := lin_row_mem_pE _ _ _ p hp'
          exact limb_sub_pE z k W hz j (by have := (mem_support_pE hj).1; omega) hpj
        · intro e he
          exact limbQubits_sub_pE x k W hx (hx7.1 e he)
        · intro ad had
          exact limbQubits_sub_pE x k W hx ((hx7.2 ad had).2)
      · refine departWith_inside x.qubits z.qubits ctrl hc a2 _ _ z.qubits x.qubits
          (Or.inr ⟨rfl, rfl⟩) ?_ ?_ ?_ o ho
        · intro p hp'
          exact hxRs (lin_reg_mem_pE _ _ p hp')
        · intro e he
          exact limbQubits_sub_pE z k W hz (hz7.1 e he)
        · intro ad had
          exact limbQubits_sub_pE z k W hz ((hz7.2 ad had).2)
      · exact callChild_inside x.qubits z.qubits ctrl hc l a2 _ _ _ _ hxRs hzRs o ho
      · exact retOps_inside _ _ _ _ o ho
      · exact retOps_inside _ _ _ _ o ho

/-! ## N11 Node program -/

theorem nodeOps_cost (ch chc : ℕ → ℕ → GateResources) (bound : ℕ) (k : ℕ) (pts : List Point)
    (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (W : ℕ) (hW1 : 1 ≤ W)
    (hx : W * k ≤ x.width) (hz : W * k ≤ z.width) :
    opsCost ch chc bound (nodeOps k pts c ctrl phi x z W)
      = (List.range pts.length).foldl (fun acc l =>
          GateResources.seq acc
            (pointCost ctrl.isSome (chOf ctrl ch chc) bound (row k (pts.getD l (.int 0)))
              (limbWidths x.width k W) (limbWidths z.width k W) (limbFlags k true))) {} := by
  unfold nodeOps
  rw [opsCost_flatMap_pE, List.foldl_map]
  have : ∀ l, opsCost ch chc bound
      (evalPP l ctrl (phi * c l) (.row (row k (pts.getD l (.int 0))) (limbs x k W) (limbFlags k true))
        (.row (row k (pts.getD l (.int 0))) (limbs z k W) (limbFlags k true))) =
      pointCost ctrl.isSome (chOf ctrl ch chc) bound (row k (pts.getD l (.int 0)))
        (limbWidths x.width k W) (limbWidths z.width k W) (limbFlags k true) :=
    fun l => evalPP_cost ch chc bound ctrl l (phi * c l) k W x z _ (row_length_pE _ _) hW1 hx hz
  simp only [this]

theorem nodeOps_inside (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (W : ℕ) (hW1 : 1 ≤ W) (hx : W * k ≤ x.width) (hz : W * k ≤ z.width)
    (hS : x.qubits.Disjoint z.qubits) (hc : CtrlOut x.qubits z.qubits ctrl) :
    ∀ o ∈ nodeOps k pts c ctrl phi x z W, Inside x.qubits z.qubits ctrl o := by
  intro o ho
  unfold nodeOps at ho
  simp only [List.mem_flatMap] at ho
  obtain ⟨l, _, ho⟩ := ho
  exact evalPP_inside ctrl l (phi * c l) k W x z _ (row_length_pE _ _) hW1 hx hz hS hc o ho



/-! ## N12 / N13 fuel induction for the dispatchers -/

/-- N12: fuel induction for `signedPlanOf` (generalised over the index `n`, the lookup proof and
the fuel). -/
theorem signedPlanOf_res (P : ShorLoweringPolicy) (M : LowGateResourceModel) :
    ∀ (fuel : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z < fuel →
      ExtReg.OwnedDisjoint x z →
      Res M (signedPlanOf P phi x z n o h) = censusFuel P false fuel x.width z.width := by
  intro fuel
  induction fuel with
  | zero => intro phi x z n o h hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ f ih =>
    intro phi x z n o h hlt0 hd
    have h' : P.choose (max x.width z.width) = o := h
    cases o with
    | none =>
      rw [signedPlanOf]
      simp only [censusFuel, h']
      exact leaf_signed M phi x z hd
    | some T =>
      rw [signedPlanOf]
      simp only [censusFuel, h']
      by_cases hs : shaveable T x.width z.width = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        have hW1 : 1 ≤ phaseLimbWidth x z T.k := by
          have := hs
          simp only [shaveable, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
        have hW1' : 1 ≤ min (x.width / T.k) (z.width / T.k) := hW1
        have hxk : phaseLimbWidth x z T.k * T.k ≤ x.width :=
          le_trans (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.div_mul_le_self _ _)
        have hzk : phaseLimbWidth x z T.k * T.k ≤ z.width :=
          le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self _ _)
        have hSd : x.active.qubits.Disjoint z.active.qubits := fun a ha hb =>
          hd (List.mem_append_left _ ha) (List.mem_append_left _ hb)
        have hc : CtrlOut x.active.qubits z.active.qubits none := fun c hc => by cases hc
        have key := opsPlan_res M P n (phaseInputSize x z)
          (fun _l θ X Z _hlt => signedPlanOf P θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun cx cz => censusFuel P false f cx cz) (fun cx cz => censusFuel P false f cx cz)
          x.active.qubits z.active.qubits none hSd hc
          (by
            intro _ l θ X Z hlt hdXZ
            have hf : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < f :=
              lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hlt0)
            rw [ih θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl hf hdXZ, width_ofReg_pA,
              width_ofReg_pA])
          (by intro c hc'; cases hc')
          (bodyOps T phi x z) (by
            intro o ho
            exact nodeOps_inside T.k T.pts (weight T x z) none phi x.active z.active
              (phaseLimbWidth x z T.k) hW1 hxk hzk hSd hc o ho)
        have hcost := nodeOps_cost (fun cx cz => censusFuel P false f cx cz)
          (fun cx cz => censusFuel P false f cx cz) (phaseInputSize x z) T.k T.pts
          (weight T x z) none phi x.active z.active (phaseLimbWidth x z T.k) hW1 hxk hzk
        refine key.trans ?_
        unfold bodyOps
        rw [hcost]
        rfl
      · rw [ite_eq_right hs, ite_eq_right hs]
        exact leaf_signed M phi x z hd

/-- N13: fuel induction for `cSignedPlanOf`. -/
theorem cSignedPlanOf_res (P : ShorLoweringPolicy) (M : LowGateResourceModel) :
    ∀ (fuel : ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z < fuel →
      ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z →
      Res M (cSignedPlanOf P ctrl phi x z n o h) = censusFuel P true fuel x.width z.width := by
  intro fuel
  induction fuel with
  | zero => intro ctrl phi x z n o h hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ f ih =>
    intro ctrl phi x z n o h hlt0 hd hcd
    have h' : P.choose (max x.width z.width) = o := h
    cases o with
    | none =>
      rw [cSignedPlanOf]
      simp only [censusFuel, h']
      exact leaf_csigned M ctrl phi x z hcd hd
    | some T =>
      rw [cSignedPlanOf]
      simp only [censusFuel, h']
      by_cases hs : shaveable T x.width z.width = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        have hW1 : 1 ≤ phaseLimbWidth x z T.k := by
          have := hs
          simp only [shaveable, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
        have hxk : phaseLimbWidth x z T.k * T.k ≤ x.width :=
          le_trans (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.div_mul_le_self _ _)
        have hzk : phaseLimbWidth x z T.k * T.k ≤ z.width :=
          le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self _ _)
        have hSd : x.active.qubits.Disjoint z.active.qubits := fun a ha hb =>
          hd (List.mem_append_left _ ha) (List.mem_append_left _ hb)
        have hc : CtrlOut x.active.qubits z.active.qubits (some ctrl) := by
          intro c hc'
          cases hc'
          exact ⟨fun hm => hcd.1 (List.mem_append_left _ hm),
            fun hm => hcd.2 (List.mem_append_left _ hm)⟩
        have key := opsPlan_res M P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _hlt => cSignedPlanOf P c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (fun cx cz => censusFuel P true f cx cz) (fun cx cz => censusFuel P true f cx cz)
          x.active.qubits z.active.qubits (some ctrl) hSd hc
          (by intro hnone; cases hnone)
          (by
            intro c hc' _ θ X Z hlt hdXZ hcdXZ
            cases hc'
            have hf : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < f :=
              lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hlt0)
            rw [ih ctrl θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl hf hdXZ hcdXZ, width_ofReg_pA,
              width_ofReg_pA])
          (cBodyOps T ctrl phi x z) (by
            intro o ho
            exact nodeOps_inside T.k T.pts (weight T x z) (some ctrl) phi x.active z.active
              (phaseLimbWidth x z T.k) hW1 hxk hzk hSd hc o ho)
        have hcost := nodeOps_cost (fun cx cz => censusFuel P true f cx cz)
          (fun cx cz => censusFuel P true f cx cz) (phaseInputSize x z) T.k T.pts
          (weight T x z) (some ctrl) phi x.active z.active (phaseLimbWidth x z T.k) hW1 hxk hzk
        refine key.trans ?_
        unfold cBodyOps
        rw [hcost]
        rfl
      · rw [ite_eq_right hs, ite_eq_right hs]
        exact leaf_csigned M ctrl phi x z hcd hd

/-! ## Claims -/

theorem census_thm : ∀ P : ShorLoweringPolicy, AF.Rec.CensusStmt P := by
  intro P M phi x z hd
  have h := signedPlanOf_res P M (x.width + z.width + 1) phi x z (phaseInputSize x z) _ rfl
    (by unfold phaseInputSize; omega) hd
  exact h

theorem ccensus_thm : ∀ P : ShorLoweringPolicy, AF.Rec.CCensusStmt P := by
  intro P M ctrl phi x z hd hcd
  have h := cSignedPlanOf_res P M (x.width + z.width + 1) ctrl phi x z (phaseInputSize x z) _ rfl
    (by unfold phaseInputSize; omega) hd hcd
  exact h

theorem belowNaive_of_census :
    ∀ (P : ShorLoweringPolicy) (w : ℕ), AF.Rec.CensusBelowNaive P w → AF.BelowNaiveStmt P w := by
  intro P w h M phi x z hx hz hd
  rw [census_thm P M phi x z hd, leaf_signed M phi x z hd, hx, hz]
  exact h

theorem belowNaive_afpp2048 :
    AF.BelowNaiveStmt PolicySubmission.Policies.AfPp2048.policy.policy 2048 :=
  belowNaive_of_census _ _ PolicySubmission.Policies.AfPp2048.census_below_naive

theorem belowNaive_ref :
    AF.BelowNaiveStmt PolicySubmission.Policies.RefPp2048.policy.policy 2048 :=
  belowNaive_of_census _ _ num_below_ref

theorem belowNaive_board :
    AF.BelowNaiveStmt PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 :=
  belowNaive_of_census _ _ num_below_board

end AF5
end Shor

/-! ## Reference-name aliases (P-AF5 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

/-- `lem:leaf`. -/
theorem naive_resources_eq_leaf (M : LowGateResourceModel) (phi : Angle) (x z : ExtReg)
    (hxz : ExtReg.OwnedDisjoint x z) :
    LowGate.resources M (LowGate.Naive_SignedPhaseProd phi x z) = AF.Rec.leaf false x.width z.width :=
  AF5.leaf_signed M phi x z hxz

theorem naiveC_resources_eq_leaf (M : LowGateResourceModel) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hxz : ExtReg.OwnedDisjoint x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    LowGate.resources M (LowGate.Naive_CSignedPhaseProd ctrl phi x z) = AF.Rec.leaf true x.width z.width :=
  AF5.leaf_csigned M ctrl phi x z hctrl hxz

/-- `thm:census`. -/
theorem census_eq (P : ShorLoweringPolicy) : AF.Rec.CensusStmt P := AF5.census_thm P

/-- `thm:ccensus`. -/
theorem cCensus_eq (P : ShorLoweringPolicy) : AF.Rec.CCensusStmt P := AF5.ccensus_thm P

/-- `num:pp2048`. -/
theorem census_afPp2048 :
    AF.Rec.census PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048 =
      { cnot := 2225166, toffoli := 246296, rz := 2596209 } ∧
    AF.Rec.cCensus PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048 =
      { cnot := 2225166, toffoli := 1977102, rz := 4327015 } :=
  ⟨AF5.num_pp2048_census, AF5.num_pp2048_ccensus⟩

/-- `num:below`. -/
theorem censusBelowNaive_shipped :
    AF.Rec.CensusBelowNaive PolicySubmission.Policies.RefPp2048.policy.policy 2048 ∧
    AF.Rec.CensusBelowNaive PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 :=
  ⟨AF5.num_below_ref, AF5.num_below_board⟩

/-- `lem:belowNaive` (general form). -/
theorem belowNaive_of_census (P : ShorLoweringPolicy) (w : ℕ) (h : AF.Rec.CensusBelowNaive P w) :
    AF.BelowNaiveStmt P w :=
  AF5.belowNaive_of_census P w h

/-- `lem:belowNaive` at the three shipped policies. -/
theorem belowNaive2048 :
    AF.BelowNaiveStmt PolicySubmission.Policies.AfPp2048.policy.policy 2048 ∧
    AF.BelowNaiveStmt PolicySubmission.Policies.RefPp2048.policy.policy 2048 ∧
    AF.BelowNaiveStmt PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 :=
  ⟨AF5.belowNaive_afpp2048, AF5.belowNaive_ref, AF5.belowNaive_board⟩

/-- `lem:nv`. -/
theorem belowNaive_hyps_2048 :
    (ExtReg.ofReg (Reg.interval 0 2048)).width = 2048 ∧ (ExtReg.ofReg (Reg.interval 2048 2048)).width = 2048 ∧
    ExtReg.OwnedDisjoint (ExtReg.ofReg (Reg.interval 0 2048)) (ExtReg.ofReg (Reg.interval 2048 2048)) :=
  ⟨AF5.nv_width_x, AF5.nv_width_z, AF5.nv_disjoint⟩

end AF
end Shor
