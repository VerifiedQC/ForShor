import ForShor.Extensions.HRSHybrid.ShaveJ5AqftBand
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft

/-! A4 banded QFTs as arithmetic-CT driver choices for a zero-need compiler. -/

set_option autoImplicit false

namespace Hybrid.J5Aqft.BandMerge

open Shor ArithmeticAQFT PhaseProductLowerer QftBand

private theorem middle_eq (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (pl : PolicyPools) (c : ℕ) (r : Reg) (h : TableWorkspaceOK L c r pl.X pl.Z) (hn : 2 ≤ regSize r) :
    approxMiddleCall (policyMiddle L pl) c r = tableMiddle h hn := by
  let ws := tableWorkspace h hn
  let x := highReg (leftReg r) c
  let z := highReg (rightReg r) c
  have fit : PoolFit L pl x z := by
    refine ⟨ws.xz_disjoint, ws.x_reserve_disjoint, ws.zReserve_not_x.symm,
      ws.xReserve_not_z.symm, ws.z_reserve_disjoint, ?_, ?_⟩
    · rw [hN]; exact ws.x_can_grow
    · rw [hN]; exact ws.z_can_grow
  have angle : (2 / ((ASize x : ℚ) * (ASize z : ℚ))) = tableAngle r c := by
    change 2 / ((ASize x : ℚ) * (ASize z : ℚ)) = (2 : ℚ) / 2 ^ (regSize x + regSize z)
    simp [ASize, pow_add]
  unfold approxMiddleCall
  rw [policyMiddle_of_fit L pl fit, angle]
  rfl

private theorem fold_eq (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (pl : PolicyPools) (c : ℕ) (r : Reg) (h : TableWorkspaceOK L c r pl.X pl.Z) :
    approxCTWith (policyMiddle L pl) c r = tableCT L c r pl.X pl.Z := by
  by_cases h0 : regSize r = 0
  · simp [approxCTWith, tableCT, leadingPlan, h0, QFTPlan.lowerWith]
  by_cases h1 : regSize r = 1
  · simp [approxCTWith, tableCT, leadingPlan, h1, QFTPlan.lowerWith]
  have hn : 2 ≤ regSize r := by omega
  rw [tableCT_split h hn, approxCTWith, leadingPlan]
  simp only [h0, h1, dite_false, QFTPlan.lowerWith]
  exact congrArg₂ LowGate.seq (fold_eq L hN pl c _ (h.right hn))
    (congrArg₂ LowGate.seq (middle_eq L hN pl c r h hn)
      (congrArg₂ LowGate.seq (fold_eq L hN pl c _ (h.left hn)) rfl))
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r hn).1 | exact (child_widths_lt r hn).2

theorem table_need (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (c : ℕ) :
    tableWorkspaceNeed L c = L.qftWorkspaceNeed := by
  have e : retainedSignedNeed L c = L.need := by
    funext x z
    rw [retainedSignedNeed, hN]
    rfl
  exact congrArg qftWorkspaceNeedOf e

/-- Syntactic equality at every width and cut. Positivity is needed for driver
admission, not for this gate identity. The two sides need not reduce by `rfl`. -/
theorem banded_eq_arithmeticCT (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (c : ℕ) (r : ExtReg) (hw : L.QFTReserveOK r) :
    bandedQFT L c r hw = (FourierChoice.arithmeticCT c).circuit L r hw := by
  let pl := reservePools L r hw
  have h : TableWorkspaceOK L c r.active pl.X pl.Z := by
    unfold TableWorkspaceOK
    rw [table_need L hN c]
    exact hw.explicitWorkspace
  rw [bandedQFT, fold_eq L hN pl c r.active h, FourierChoice.circuit, table_need L hN c]
  rfl

abbrev Cuts := List (String × ℕ)

/-- The same precedence and first lookup as the actual lowerers. A non-exact
driver wins; this describes the circuit, not permission to stack declarations. -/
def merged (ch : Role → FourierChoice) (cuts : Cuts) (r : Role) : FourierChoice :=
  match ch r, cuts.lookup (roleFamily r) with
  | .exact, some c => .arithmeticCT c
  | choice, _ => choice

def PositiveCuts (cuts : Cuts) : Prop :=
  ∀ (r : Role) (c : ℕ), cuts.lookup (roleFamily r) = some c → 0 < c

private theorem site_ws (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (hw : L.GateWorkspaceOK ctx.coreGate) (s : Site) : L.QFTReserveOK (siteRegister ctx s) := by
  cases s with
  | step1 | step5 => exact hw.1.2.2
  | step2Enter | step2Exit => exact hw.2.1.1
  | _ => exact hw.2.2.2.1.1.1

theorem merged_fits (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed)
    (ch : Role → FourierChoice) (cuts : Cuts) (hc : PositiveCuts cuts) (ctx : ArithmeticContext)
    (hw : L.GateWorkspaceOK ctx.coreGate)
    (fits : ∀ s, (ch (siteRole s)).Fits L (siteRegister ctx s)) (s : Site) :
    (merged ch cuts (siteRole s)).Fits L (siteRegister ctx s) := by
  unfold merged
  split
  · rename_i c _ he
    refine ⟨hc _ c he, ?_⟩
    change QFTReserveOKOf (tableWorkspaceNeed L c) (siteRegister ctx s)
    rw [table_need L hN c]
    exact site_ws L ctx hw s
  · exact fits s

/-- Charge only substitutions for roles the driver left exact. -/
def extra (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext) (r : Role) : ℚ :=
  match ch r, cuts.lookup (roleFamily r) with
  | .exact, some c => ctBound (roleWidth ctx r) c
  | _, _ => 0

def bandBudget (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext) : ℚ :=
  2 * extra ch cuts ctx .work + 2 * extra ch cuts ctx .dataCarry + 4 * extra ch cuts ctx .scratch

theorem budget_eq (L : PhaseProductLowerer) (ch : Role → FourierChoice) (cuts : Cuts) (ctx : ArithmeticContext) :
    coreQFTBudget ⟨L, merged ch cuts⟩ ctx = coreQFTBudget ⟨L, ch⟩ ctx + bandBudget ch cuts ctx := by
  have hr (r : Role) : ArithmeticPolicy.roleBound ⟨L, merged ch cuts⟩ ctx r =
      ArithmeticPolicy.roleBound ⟨L, ch⟩ ctx r + extra ch cuts ctx r := by
    dsimp only [ArithmeticPolicy.roleBound, merged, extra]
    cases ch r <;> cases cuts.lookup (roleFamily r) <;> simp [FourierChoice.bound]
  unfold coreQFTBudget bandBudget
  rw [hr, hr, hr]
  ring

/-- In the measured work-band case the new allowance across `n` multipliers is
exactly the band's family bound for `2*n` transforms, once. -/
theorem work_family (L : PhaseProductLowerer) (ch : Role → FourierChoice) (he : ch .work = .exact)
    (ctx : ArithmeticContext) (c n : ℕ) :
    (n : ℚ) * coreQFTBudget ⟨L, merged ch [("work", c)]⟩ ctx =
      (n : ℚ) * coreQFTBudget ⟨L, ch⟩ ctx + familyBound [(ctx.work.width, 2 * n)] c := by
  have hb : bandBudget ch [("work", c)] ctx = 2 * ctBound ctx.work.width c := by
    unfold bandBudget extra
    rw [he]
    cases ch .dataCarry <;> cases ch .scratch <;>
      simp [roleFamily, roleWidth, List.lookup]
  rw [budget_eq, hb]
  simp only [familyBound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

theorem cutFor_sound {ε : ℚ} {sites : List (ℕ × ℕ)} {limit c : ℕ} (h : cutFor ε sites limit = some c) :
    0 < c ∧ familyBound sites c ≤ ε := by
  unfold cutFor at h
  have hm := List.mem_of_find?_eq_some h
  simp only [List.mem_range'] at hm
  have hb := List.find?_some h
  obtain ⟨i, _, hi⟩ := hm
  exact ⟨by omega, of_decide_eq_true hb⟩

/-- The banded syntax consults the original driver for the release. Only a
newly banded scratch role can change this instruction. -/
def SameRelease (ch : Role → FourierChoice) (cuts : Cuts) : Prop :=
  ch .scratch = .exact → cuts.lookup "scratch" = none

open Shor.AF.KickLower

structure Agreement (same : Prop) (a b : LowGate) : Prop where
  eval : Model.evalLG a = Model.evalLG b
  ledger : ledgerUnits a = ledgerUnits b
  gates : same → a = b

namespace Agreement

variable {same : Prop} {a b u v : LowGate}

theorem refl (same : Prop) (g : LowGate) : Agreement same g g := ⟨rfl, rfl, fun _ => rfl⟩

theorem seq (ha : Agreement same a u) (hb : Agreement same b v) :
    Agreement same (.seq a b) (.seq u v) :=
  ⟨congrArg₂ LinearIsometryEquiv.trans ha.eval hb.eval, congrArg₂ (· + ·) ha.ledger hb.ledger,
    fun h => congrArg₂ LowGate.seq (ha.gates h) (hb.gates h)⟩

theorem adj (ha : Agreement same a u) : Agreement same a.adj u.adj :=
  ⟨congrArg LinearIsometryEquiv.symm ha.eval, ha.ledger, fun h => congrArg LowGate.adj (ha.gates h)⟩

end Agreement

private theorem release_units (ctx : ArithmeticContext) (ch : FourierChoice) (s : Site) (g : LowGate) :
    ledgerUnits (scratchRelease ctx ch s g) = ledgerUnits g := by
  unfold scratchRelease
  split <;> simp [ledgerUnits]

private theorem at_band (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (ctx : ArithmeticContext)
    (s : Site) (hw : L.QFTReserveOK (siteRegister ctx s)) (c : ℕ) {same : Prop}
    (hs : same → s ≠ .step4ComputeEnter) :
    Agreement same (scratchRelease ctx .exact s (bandedQFT L c (siteRegister ctx s) hw))
      (scratchRelease ctx (.arithmeticCT c) s ((FourierChoice.arithmeticCT c).circuit L (siteRegister ctx s) hw)) := by
  rw [banded_eq_arithmeticCT L hN]
  constructor
  · rw [scratchRelease_evalLG, scratchRelease_evalLG]
  · rw [release_units, release_units]
  · intro h
    cases s <;> first | rfl | exact (hs h rfl).elim

private theorem safe_at (ch : Role → FourierChoice) (cuts : Cuts) (s : Site) (c : ℕ)
    (he : ch (siteRole s) = .exact) (hc : cuts.lookup (roleFamily (siteRole s)) = some c) :
    SameRelease ch cuts → s ≠ .step4ComputeEnter := by
  intro hs h
  subst s
  have hbad : (none : Option ℕ) = some c := (hs he).symm.trans hc
  cases hbad

/-- All modes, including `.ledger`, and every family in the arithmetic plan. -/
theorem kicked_plan (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier)
    (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (ch : Role → FourierChoice) (cuts : Cuts)
    (ctx : ArithmeticContext) (q : ArithmeticPlan) (h : L.GateWorkspaceOK (q.erase ctx)) :
    Agreement (SameRelease ch cuts) (j5LowerRKB P k cls ⟨L, ch⟩ cuts ctx q h)
      (j5LowerRK P k cls ⟨L, merged ch cuts⟩ ctx q h) := by
  induction q with
  | atom => exact Agreement.refl _ _
  | seq a b ia ib => exact (ia h.1).seq (ib h.2)
  | adj a ia => exact (ia h).adj
  | qft s =>
    dsimp only [j5LowerRKB, j5LowerRK, merged]
    cases he : ch (siteRole s) with
    | exact =>
      cases hc : cuts.lookup (roleFamily (siteRole s)) with
      | none => exact Agreement.refl _ _
      | some c => exact at_band L hN ctx s h c (safe_at ch cuts s c he hc)
    | classic | directCT | arithmeticCT => exact Agreement.refl _ _

/-- Plain plan bridge for both policy and tree lowerers. -/
theorem plain_plan (L : PhaseProductLowerer) (hN : L.need = AF.zeroNeed) (ch : Role → FourierChoice)
    (cuts : Cuts) (ctx : ArithmeticContext) (q : ArithmeticPlan) (h : L.GateWorkspaceOK (j5Erase ctx q)) :
    Agreement (SameRelease ch cuts) (j5LowerRB ⟨L, ch⟩ cuts ctx q h)
      (j5LowerR ⟨L, merged ch cuts⟩ ctx q h) := by
  induction q with
  | atom => exact Agreement.refl _ _
  | seq a b ia ib => exact (ia h.1).seq (ib h.2)
  | adj a ia => exact (ia h).adj
  | qft s =>
    dsimp only [j5LowerRB, j5LowerR, merged]
    cases he : ch (siteRole s) with
    | exact =>
      cases hc : cuts.lookup (roleFamily (siteRole s)) with
      | none => exact Agreement.refl _ _
      | some c => exact at_band L hN ctx s h c (safe_at ch cuts s c he hc)
    | classic | directCT | arithmeticCT => exact Agreement.refl _ _

theorem kicked_core (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (ch : Role → FourierChoice)
    (cuts : Cuts) (ctx : ArithmeticContext) (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    Agreement (SameRelease ch cuts) (j5AqftCoreRKB P k cls ch cuts ctx hw)
      (j5AqftCoreRK P k cls (merged ch cuts) ctx hw) :=
  kicked_plan P k cls (ofPolicyShaved P) rfl ch cuts ctx (corePlan ctx) hw

theorem plain_core (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (cuts : Cuts)
    (ctx : ArithmeticContext) (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    Agreement (SameRelease ch cuts) (j5AqftCoreRB P ch cuts ctx hw) (j5AqftCoreR P (merged ch cuts) ctx hw) :=
  plain_plan (ofPolicyShaved P) rfl ch cuts ctx (corePlan ctx) (j5Erase_wsOK _ rfl ctx _ hw)

/-- A real syntax obstruction at the first Step-4 site, even though the evaluation
and the ledger are identical. The merged driver inserts a zero-deallocation. -/
theorem scratch_site_ne (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier) (L : PhaseProductLowerer)
    (hN : L.need = AF.zeroNeed) (ch : Role → FourierChoice) (he : ch .scratch = .exact)
    (c : ℕ) (ctx : ArithmeticContext) (hw : L.QFTReserveOK (siteRegister ctx .step4ComputeEnter)) :
    j5LowerRKB P k cls ⟨L, ch⟩ [("scratch", c)] ctx (.qft .step4ComputeEnter) hw ≠
      j5LowerRK P k cls ⟨L, merged ch [("scratch", c)]⟩ ctx (.qft .step4ComputeEnter) hw := by
  dsimp only [j5LowerRKB, j5LowerRK, merged, siteRole, roleFamily]
  rw [he]
  change bandedQFT L c _ hw ≠ LowGate.seq (.zeroDealloc ctx.scratch 1)
    ((FourierChoice.arithmeticCT c).circuit L (siteRegister ctx .step4ComputeEnter) hw)
  rw [banded_eq_arithmeticCT L hN]
  intro h
  have hsize := congrArg sizeOf h
  simp at hsize

set_option maxRecDepth 8192 in
/-- The differing entry instruction is visible even in the syntax of the entire core. -/
theorem scratch_core_ne (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (he : ch .scratch = .exact) (c : ℕ) (ctx : ArithmeticContext)
    (hw : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    j5AqftCoreRKB P k cls ch [("scratch", c)] ctx hw ≠
      j5AqftCoreRK P k cls (merged ch [("scratch", c)]) ctx hw := by
  intro e
  have e2345 := (LowGate.seq.inj e).2
  have e345 := (LowGate.seq.inj e2345).2
  have e45 := (LowGate.seq.inj e345).2
  have e4 := (LowGate.seq.inj e45).1
  have entry := (LowGate.seq.inj (LowGate.seq.inj e4).1).1
  exact scratch_site_ne P k cls (ofPolicyShaved P) rfl ch he c ctx hw.2.2.2.1.1.1 entry

end Hybrid.J5Aqft.BandMerge
