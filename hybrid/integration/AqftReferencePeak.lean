import AqftDriver
import AqftTableWalk

/-!
# The peak of the reference core with the approximate-QFT driver

The second half of the reference core's module judgment (`aqftLowSpec` is the first): the walk of
forshor_aqft's `buildCore A ctx hw` in ForShor's qubit model (`QubitCount.after`/`peak`, scratch
charged by the policy's negation method), for every driver whose `work` and `dataCarry` roles are
`exact`, `classic m` or `directCT t` and whose `scratch` role is `exact`.

* `pAfter`/`pPeak`/`pGood`: ForShor's opaque-block walk (`sAfter`/`sPeak`/`sGood`) lifted to a tagged
  `ArithmeticPlan`: an atom walks as ForShor's lowered gate, a tagged site as its choice's circuit
  (the exact choice as ForShor's QFT block; the direct-phase choices act on the active register only).
* `lower_walk_aqft`: the walk of the lowered plan **is** that walk (ForShor's `lower_walk` for the
  atoms, `lowerPlan_fact` for the direct-phase sites).
* `pFacts_of_allExact`: on a sub-plan whose sites are all exact it is ForShor's own walk of the
  erased gate, so Steps 3 and 4 reuse ForShor's `step3_fact` / `step4_fact` unchanged.
* `aqftCore_fact`: from every `MulSpace` live set the core returns to it and peaks at
  `|L| + aqftModMulPeak`: ForShor's `modMulPhasePeaksWith` with the work and data QFT entries
  replaced by the driver's terms (`roleTerm`: `qftPeak` for exact, `0` for the direct-phase choices).
  At the all-exact driver it is ForShor's `modMulPeakWith` (`aqftModMulPeak_exact`).
* Seam (S1) into the measured loop: `aqftMeasured_fact`.

Extended since: an approximate `scratch` role (`AqftScratchPeak.lean`, `aqftCore_factS`) and `arithmeticCT` on
`work` / `dataCarry` (`AqftTableWalk.lean`'s `tableCT` walk, used by `lower_walk_aqft` and `PFact.site'`;
`AqftArithPeak.lean`, `aqftCore_factA`). Still not covered: `arithmeticCT` on the scratch role.
-/

namespace Hybrid.AqftPeak

open Shor Shor.QubitCount ArithmeticAQFT Gate

/-! ## The reference core's plan, spelled out (it is `corePlan` by `rfl`) -/

theorem qftTrace_H_reg' (r : Reg) : qftTrace (H_reg r) = [] := by
  have fold_trace (qs : List ℕ) (acc : Gate) (h : qftTrace acc = []) :
      qftTrace (qs.foldl (fun gate q => Gate.H q ;; gate) acc) = [] := by
    induction qs generalizing acc with
    | nil => exact h
    | cons q qs ih => exact ih (Gate.H q ;; acc) h
  exact fold_trace (regQubits r) Gate.id rfl

def step1Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let phi : Angle := (2 * (((ctx.c + ctx.N - 1) % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)
  .seq (.atom (H_reg ctx.work.active) (qftTrace_H_reg' ctx.work.active)) <|
    .seq (.atom (CPhaseProdUsing ctx.ctrl phi ctx.data.active ctx.work.active
      ctx.hworkspace.step1Workspace) rfl) <|
    .adj (.qft .step1)

def step2Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let dataCarry := ctx.data.grow 1
  let phi : Angle :=
    (2 * (ctx.N : ℚ)) / (2 : ℚ) ^ (regSize ctx.work.active + regSize dataCarry.active)
  .seq (.qft .step2Enter) <|
    .seq (.atom (PhaseProdUsing phi ctx.work.active dataCarry.active ctx.hworkspace.step2Workspace)
      rfl) <|
    .adj (.qft .step2Exit)

def step3Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  .atom (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) rfl

def comparatorMulPlan (ctx : ArithmeticContext) (enter exit : Site) : ArithmeticPlan :=
  let ws := ctx.hstep4.mulWorkspace
  let phi : Angle := (2 * (ctx.N : ℚ)) / (ASize ws.zExt.active : ℚ)
  .seq (.qft enter) <|
    .seq (.atom (PhaseProdUsing phi ctx.work.active ctx.scratch.active ws) rfl) <|
    .adj (.qft exit)

def step4Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let diff : ArithmeticPlan :=
    .atom (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) rfl
  let sign := cmpLtNWSignQubit ctx.scratch
    (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))
  .seq (comparatorMulPlan ctx .step4ComputeEnter .step4ComputeExit) <|
    .seq diff <|
    .seq (.atom (Gate.CNOT sign ctx.flag) rfl) <|
    .seq (.adj diff) <|
    .adj (comparatorMulPlan ctx .step4UncomputeExit .step4UncomputeEnter)

def step5Plan (ctx : ArithmeticContext) (residue : ℕ) : ArithmeticPlan :=
  let phi : Angle := (2 * (residue : ℚ)) / (ctx.N : ℚ)
  .adj <|
    .seq (.atom (H_reg ctx.work.active) (qftTrace_H_reg' ctx.work.active)) <|
    .seq (.atom (CPhaseProdUsing ctx.ctrl phi (ctx.data.grow 1).active ctx.work.active
      ctx.hworkspace.step5Workspace) rfl) <|
    .adj (.qft .step5)

def refCorePlan (ctx : ArithmeticContext) : ArithmeticPlan :=
  .seq (step1Plan ctx) <|
  .seq (step2Plan ctx) <|
  .seq (step3Plan ctx) <|
  .seq (step4Plan ctx) (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N))

theorem corePlan_eq (ctx : ArithmeticContext) : corePlan ctx = refCorePlan ctx := rfl

/-! ## The walk of a tagged plan -/

variable (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (ctx : ArithmeticContext)

/-- A site's walk term under its choice: ForShor's QFT peak for `exact`, nothing for the
direct-phase choices. -/
def roleTerm {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (n : ℕ) : FourierChoice → ℕ
  | .exact => qftPeakL F n
  | .arithmeticCT t => approxQftPeak F t n
  | _ => 0

def siteAfter (s : Site) (d : Bool) (L : Finset ℕ) : Finset ℕ :=
  match A.choice (siteRole s) with
  | .exact => sAfterL A.compiler (.QFT (siteRegister ctx s)) d L
  | _ => L

def sitePeak (s : Site) (d : Bool) (L : Finset ℕ) : ℕ :=
  match A.choice (siteRole s) with
  | .exact => sPeakL A.compiler F.peak.need (ppPeakL F) (.QFT (siteRegister ctx s)) d L
  | .arithmeticCT t => L.card + approxQftPeak F t (siteRegister ctx s).width
  | _ => L.card

def siteGood (s : Site) (d : Bool) (L : Finset ℕ) : Prop :=
  match A.choice (siteRole s) with
  | .exact => sGoodL A.compiler (.QFT (siteRegister ctx s)) d L
  | .classic _ => regQubitSet (siteRegister ctx s).active ⊆ L
  | .directCT _ => regQubitSet (siteRegister ctx s).active ⊆ L
  | .arithmeticCT t => TableReserveOK A.compiler t (siteRegister ctx s) ∧
      regQubitSet (siteRegister ctx s).active ⊆ L ∧ _root_.Disjoint L (regQubitSet (siteRegister ctx s).reserve)

def pAfter : ArithmeticPlan → Bool → Finset ℕ → Finset ℕ
  | .atom g _, d, L => sAfterL A.compiler g d L
  | .qft s, d, L => siteAfter A ctx s d L
  | .seq a b, true, L => pAfter b true (pAfter a true L)
  | .seq a b, false, L => pAfter a false (pAfter b false L)
  | .adj a, d, L => pAfter a (!d) L

def pPeak : ArithmeticPlan → Bool → Finset ℕ → ℕ
  | .atom g _, d, L => sPeakL A.compiler F.peak.need (ppPeakL F) g d L
  | .qft s, d, L => sitePeak A F ctx s d L
  | .seq a b, true, L => max (pPeak a true L) (pPeak b true (pAfter A ctx a true L))
  | .seq a b, false, L => max (pPeak b false L) (pPeak a false (pAfter A ctx b false L))
  | .adj a, d, L => pPeak a (!d) L

def pGood : ArithmeticPlan → Bool → Finset ℕ → Prop
  | .atom g _, d, L => sGoodL A.compiler g d L
  | .qft s, d, L => siteGood A ctx s d L
  | .seq a b, true, L => pGood a true L ∧ pGood b true (pAfter A ctx a true L)
  | .seq a b, false, L => pGood b false L ∧ pGood a false (pAfter A ctx b false L)
  | .adj a, d, L => pGood a (!d) L

/-- **The walk of the lowered plan is the tagged walk.** -/
theorem lower_walk_aqft (hP : A.compiler.policy.Admissible) :
    ∀ (p : ArithmeticPlan) (hw : A.compiler.GateWorkspaceOK (p.erase ctx)) (d : Bool)
      (L : Finset ℕ), pGood A ctx p d L →
      after (p.lower A ctx hw) d L = pAfter A ctx p d L ∧
      peak (scratchFor A.compiler.policy.negation) (p.lower A ctx hw) d L = pPeak A F ctx p d L := by
  intro p
  induction p with
  | atom g _ =>
    intro hw d L h
    exact lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP g hw d L h
  | qft s =>
    intro hw d L h
    have hl : ArithmeticPlan.lower A ctx (.qft s) hw =
        (A.choice (siteRole s)).circuit A.compiler (siteRegister ctx s) hw := rfl
    rw [hl]
    simp only [pGood, siteGood] at h
    simp only [pAfter, pPeak, siteAfter, sitePeak]
    revert h
    cases A.choice (siteRole s) with
    | exact => intro h; exact lower_walkL A.compiler F.peak.need F.peak.walk F.peak.cwalk hP (.QFT (siteRegister ctx s)) hw d L h
    | classic m =>
      intro h
      obtain ⟨a, p, -⟩ := Hybrid.lowerPlan_fact A.compiler.policy.negation (truncPlan _ m) h d
      exact ⟨a, p.trans (Nat.add_zero _)⟩
    | directCT t =>
      intro h
      obtain ⟨a, p, -⟩ := Hybrid.lowerPlan_fact A.compiler.policy.negation (leadingPlan _ t) h d
      exact ⟨a, p.trans (Nat.add_zero _)⟩
    | arithmeticCT t =>
      intro h
      obtain ⟨a, p, -⟩ := tableCT_reserve_fact hP F h.1 h.2.1 h.2.2 d
      exact ⟨a, p⟩
  | seq a b iha ihb =>
    intro hw d L h
    cases d
    · obtain ⟨hb, ha⟩ := h
      obtain ⟨ab, pb⟩ := ihb hw.2 false L hb
      obtain ⟨aa, pa⟩ := iha hw.1 false _ (ab ▸ ha)
      rw [ab] at aa pa
      simp only [ArithmeticPlan.lower, after, peak, pAfter, pPeak]
      rw [ab, aa, pb, pa]
      exact ⟨rfl, rfl⟩
    · obtain ⟨ha, hb⟩ := h
      obtain ⟨aa, pa⟩ := iha hw.1 true L ha
      obtain ⟨ab, pb⟩ := ihb hw.2 true _ (aa ▸ hb)
      rw [aa] at ab pb
      simp only [ArithmeticPlan.lower, after, peak, pAfter, pPeak]
      rw [aa, ab, pa, pb]
      exact ⟨rfl, rfl⟩
  | adj a ih =>
    intro hw d L h
    exact ih hw (!d) L h

/-- Every tagged site of the plan carries the exact choice. -/
def AllExact : ArithmeticPlan → Prop
  | .atom .. => True
  | .qft s => A.choice (siteRole s) = .exact
  | .seq a b => AllExact a ∧ AllExact b
  | .adj a => AllExact a

/-- **On an all-exact sub-plan the tagged walk is ForShor's walk of the erased gate.** -/
theorem pFacts_of_allExact : ∀ (p : ArithmeticPlan), AllExact A p → ∀ (d : Bool) (L : Finset ℕ),
    pAfter A ctx p d L = sAfterL A.compiler (p.erase ctx) d L ∧
    pPeak A F ctx p d L = sPeakL A.compiler F.peak.need (ppPeakL F) (p.erase ctx) d L ∧
    (pGood A ctx p d L ↔ sGoodL A.compiler (p.erase ctx) d L) := by
  intro p
  induction p with
  | atom g _ => intro _ d L; exact ⟨rfl, rfl, Iff.rfl⟩
  | qft s =>
    intro h d L
    simp only [AllExact] at h
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [pAfter, pPeak, pGood, siteAfter, sitePeak, siteGood, h, ArithmeticPlan.erase]
  | seq a b iha ihb =>
    intro h d L
    cases d
    · obtain ⟨b1, b2, b3⟩ := ihb h.2 false L
      obtain ⟨a1, a2, a3⟩ := iha h.1 false (pAfter A ctx b false L)
      refine ⟨?_, ?_, ?_⟩
      · show pAfter A ctx a false (pAfter A ctx b false L) = _
        rw [a1, b1]; rfl
      · show max (pPeak A F ctx b false L) (pPeak A F ctx a false (pAfter A ctx b false L)) = _
        rw [b2, a2, b1]; rfl
      · show (pGood A ctx b false L ∧ pGood A ctx a false (pAfter A ctx b false L)) ↔ _
        rw [b3, a3, b1]; rfl
    · obtain ⟨a1, a2, a3⟩ := iha h.1 true L
      obtain ⟨b1, b2, b3⟩ := ihb h.2 true (pAfter A ctx a true L)
      refine ⟨?_, ?_, ?_⟩
      · show pAfter A ctx b true (pAfter A ctx a true L) = _
        rw [b1, a1]; rfl
      · show max (pPeak A F ctx a true L) (pPeak A F ctx b true (pAfter A ctx a true L)) = _
        rw [a2, b2, a1]; rfl
      · show (pGood A ctx a true L ∧ pGood A ctx b true (pAfter A ctx a true L)) ↔ _
        rw [a3, b3, a1]; rfl
  | adj a ih => intro h d L; exact ih h (!d) L

/-! ## Facts about tagged plans -/

/-- `p`, walked in direction `d` from `L`, is ready, ends at `M` and peaks at `q`. -/
def PFact (p : ArithmeticPlan) (d : Bool) (L M : Finset ℕ) (q : ℕ) : Prop :=
  pGood A ctx p d L ∧ pAfter A ctx p d L = M ∧ pPeak A F ctx p d L = q

variable {A F ctx}

theorem PFact.seq {U V : ArithmeticPlan} {L M K : Finset ℕ} {c a b : ℕ}
    (hU : PFact A F ctx U true L M (c + a)) (hV : PFact A F ctx V true M K (c + b)) :
    PFact A F ctx (.seq U V) true L K (c + max a b) := by
  obtain ⟨g1, a1, p1⟩ := hU
  obtain ⟨g2, a2, p2⟩ := hV
  refine ⟨⟨g1, by rw [a1]; exact g2⟩, ?_, ?_⟩
  · show pAfter A ctx V true (pAfter A ctx U true L) = K
    rw [a1, a2]
  · show max (pPeak A F ctx U true L) (pPeak A F ctx V true (pAfter A ctx U true L)) = _
    rw [p1, a1, p2, max_add_add_left]

theorem PFact.seqB {U V : ArithmeticPlan} {L M K : Finset ℕ} {c a b : ℕ}
    (hV : PFact A F ctx V false L M (c + a)) (hU : PFact A F ctx U false M K (c + b)) :
    PFact A F ctx (.seq U V) false L K (c + max a b) := by
  obtain ⟨g1, a1, p1⟩ := hV
  obtain ⟨g2, a2, p2⟩ := hU
  refine ⟨⟨g1, by rw [a1]; exact g2⟩, ?_, ?_⟩
  · show pAfter A ctx U false (pAfter A ctx V false L) = K
    rw [a1, a2]
  · show max (pPeak A F ctx V false L) (pPeak A F ctx U false (pAfter A ctx V false L)) = _
    rw [p1, a1, p2, max_add_add_left]

theorem PFact.adj {U : ArithmeticPlan} {d : Bool} {L M : Finset ℕ} {q : ℕ}
    (h : PFact A F ctx U (!d) L M q) : PFact A F ctx (.adj U) d L M q := h

theorem PFact.congr_peak {U : ArithmeticPlan} {d : Bool} {L M : Finset ℕ} {q q' : ℕ}
    (h : PFact A F ctx U d L M q) (e : q = q') : PFact A F ctx U d L M q' := e ▸ h

/-- An atom's fact is ForShor's `SFact` of its gate. -/
theorem PFact.atom {g : Gate} (hg : qftTrace g = []) {d : Bool} {L M : Finset ℕ} {q : ℕ}
    (h : SFactL A.compiler F.peak.need (ppPeakL F) g d L M q) : PFact A F ctx (.atom g hg) d L M q := h

/-- A sub-plan whose sites are all exact has ForShor's `SFact` of its erased gate. -/
theorem PFact.ofExact {p : ArithmeticPlan} (hp : AllExact A p) {d : Bool} {L M : Finset ℕ} {q : ℕ}
    (h : SFactL A.compiler F.peak.need (ppPeakL F) (p.erase ctx) d L M q) : PFact A F ctx p d L M q := by
  obtain ⟨e1, e2, e3⟩ := pFacts_of_allExact A F ctx p hp d L
  exact ⟨e3.mpr h.1, e1.trans h.2.1, e2.trans h.2.2⟩

/-- A tagged site with its register live and its reserve not, under a non-arithmetic choice. -/
theorem PFact.site (s : Site) (hne : ∀ t, A.choice (siteRole s) ≠ .arithmeticCT t) {L : Finset ℕ}
    (hr : regQubitSet (siteRegister ctx s).active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet (siteRegister ctx s).reserve)) (d : Bool) :
    PFact A F ctx (.qft s) d L L
      (L.card + roleTerm F (siteRegister ctx s).width (A.choice (siteRole s))) := by
  unfold PFact
  simp only [pGood, pAfter, pPeak, siteGood, siteAfter, sitePeak, roleTerm]
  revert hne
  cases A.choice (siteRole s) with
  | exact => intro _; exact SFactL.qft hr hres d
  | classic m => intro _; exact ⟨hr, rfl, rfl⟩
  | directCT t => intro _; exact ⟨hr, rfl, rfl⟩
  | arithmeticCT t => intro h; exact absurd rfl (h t)

/-- **A tagged site under any choice**, its register live, its reserve not, and (for `arithmeticCT t`)
its reserve fitting the table (forshor_aqft's `ReserveFits`; the walk `tableCT_reserve_fact`). -/
theorem PFact.site' (s : Site) (hfit : (A.choice (siteRole s)).ReserveFits A.compiler (siteRegister ctx s))
    {L : Finset ℕ} (hr : regQubitSet (siteRegister ctx s).active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet (siteRegister ctx s).reserve)) (d : Bool) :
    PFact A F ctx (.qft s) d L L
      (L.card + roleTerm F (siteRegister ctx s).width (A.choice (siteRole s))) := by
  unfold PFact
  simp only [pGood, pAfter, pPeak, siteGood, siteAfter, sitePeak, roleTerm]
  revert hfit
  cases A.choice (siteRole s) with
  | exact => intro _; exact SFactL.qft hr hres d
  | classic m => intro _; exact ⟨hr, rfl, rfl⟩
  | directCT t => intro _; exact ⟨hr, rfl, rfl⟩
  | arithmeticCT t => intro hf; exact ⟨⟨hf, hr, hres⟩, rfl, rfl⟩

/-! ## The core -/

/-- ForShor's eight phase peaks of one multiplication (`Rec.modMulPhasePeaksWith`) with the work and
data QFT entries replaced by the driver's terms `qW`, `qD`. -/
def aqftModMulPhasePeaks {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (pp : ℕ → ℕ → ℕ → ℕ → ℕ) (qW qD : ℕ)
    (dW dC wW wC sW sC : ℕ) : List ℕ :=
  [ 2 + pp (dW + 1) (dC - 2) (wW + 1) (wC - 1)
  , qW
  , qD
  , 2 + pp (wW + 1) (wC - 1) (dW + 2) (dC - 2)
  , step3Peak L.policy.negation sW
  , qftPeakL F sW
  , 2 + pp (wW + 1) (wC - 1) (sW + 1) (sC - 1)
  , 2 + pp (dW + 2) (dC - 2) (wW + 1) (wC - 1) ]

/-- The peak above the start set of one multiplication with the driver. -/
def aqftModMulPeak (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (ctx : ArithmeticContext) : ℕ :=
  (aqftModMulPhasePeaks F (ppPeakL F)
    (roleTerm F ctx.work.width (A.choice .work))
    (roleTerm F (ctx.data.width + 1) (A.choice .dataCarry))
    ctx.data.width ctx.data.capacity ctx.work.width ctx.work.capacity ctx.scratch.width
    ctx.scratch.capacity).foldr max 0

/-- At the all-exact driver it is ForShor's own budget. -/
theorem aqftModMulPeak_exact (P : ShorLoweringPolicy) (ctx : ArithmeticContext) :
    aqftModMulPeak (.baseline (PhaseProductLowerer.ofPolicy P)) (PhaseProductLowerer.ofPolicyFacts P) ctx = Rec.modMulPeakWith P (Rec.ppPeak P) ctx.data.width
      ctx.data.capacity ctx.work.width ctx.work.capacity ctx.scratch.width ctx.scratch.capacity := rfl

section Core
variable {L : Finset ℕ}
  (hP : A.compiler.policy.Admissible)
  (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
  (hcs : A.choice .scratch = .exact)
  (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)
include F hcw hcd hcs h

omit hcd hcs in
theorem step1_pfact : PFact A F ctx (step1Plan ctx) true L L
    (L.card + max (2 + ppPeakL F (ctx.data.width + 1) (ctx.data.capacity - 2)
      (ctx.work.width + 1) (ctx.work.capacity - 1))
      (roleTerm F ctx.work.width (A.choice .work))) := by
  have hmod := ctx.hworkspace
  have f1 := SFactL.H_reg (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) h.work_live true
  have f2 := SFactL.cppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step1Workspace ctx.ctrl
    ((2 * (((ctx.c + ctx.N - 1) % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)) h.ctrl_mem h.data_active_live
    h.work_live h.res_dw true
  rw [step1_xcap ctx.hworkspace, step1_zcap ctx.hworkspace] at f2
  have f3 : PFact A F ctx (.adj (.qft .step1)) true L L
      (L.card + roleTerm F ctx.work.width (A.choice .work)) :=
    PFact.adj (PFact.site (A := A) (F := F) (ctx := ctx) .step1 hcw h.work_live h.work_res false)
  exact (PFact.seq (PFact.atom (qftTrace_H_reg' _) f1) (PFact.seq (PFact.atom rfl f2) f3)).congr_peak
    (by simp)

omit hcw hcs in
theorem step2_pfact : PFact A F ctx (step2Plan ctx) true L L
    (L.card + max (roleTerm F (ctx.data.width + 1) (A.choice .dataCarry))
      (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1) (ctx.data.width + 2)
        (ctx.data.capacity - 2))) := by
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : (ctx.data.grow 1).width = ctx.data.width + 1 := ExtReg.width_grow ctx.data 1 hcap1
  have f1 : PFact A F ctx (.qft .step2Enter) true L L
      (L.card + roleTerm F (ctx.data.width + 1) (A.choice .dataCarry)) := by
    have := PFact.site (A := A) (F := F) (ctx := ctx) .step2Enter hcd h.data_live h.data_res true
    rw [show (siteRegister ctx .step2Enter).width = ctx.data.width + 1 from hw1] at this
    exact this
  have f2 := SFactL.ppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step2Workspace
    ((2 * (ctx.N : ℚ)) / (2 : ℚ) ^ (regSize ctx.work.active + regSize (ctx.data.grow 1).active))
    h.work_live h.data_live h.res_wd true
  rw [step2_xcap ctx.hworkspace, step2_zcap ctx.hworkspace] at f2
  have f3 : PFact A F ctx (.adj (.qft .step2Exit)) true L L
      (L.card + roleTerm F (ctx.data.width + 1) (A.choice .dataCarry)) := by
    have := PFact.site (A := A) (F := F) (ctx := ctx) .step2Exit hcd h.data_live h.data_res false
    rw [show (siteRegister ctx .step2Exit).width = ctx.data.width + 1 from hw1] at this
    exact PFact.adj this
  have := PFact.seq f1 (PFact.seq (PFact.atom rfl f2) f3)
  refine this.congr_peak ?_
  have hr : regSize (ctx.data.grow 1).active + 1 = ctx.data.width + 2 := by
    rw [show regSize (ctx.data.grow 1).active = (ctx.data.grow 1).width from rfl, hw1]
  rw [hr, show regSize ctx.work.active = ctx.work.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

omit hcd hcs in
theorem step5_pfact : PFact A F ctx (step5Plan ctx (step5Constant ctx.c ctx.N % ctx.N)) true L L
    (L.card + max (2 + ppPeakL F (ctx.data.width + 2) (ctx.data.capacity - 2)
      (ctx.work.width + 1) (ctx.work.capacity - 1))
      (roleTerm F ctx.work.width (A.choice .work))) := by
  have hcap1 : ctx.data.CanGrow 1 := le_trans (by norm_num) ctx.hworkspace.1
  have hw1 : regSize (ctx.data.grow 1).active + 1 = ctx.data.width + 2 := by
    rw [show regSize (ctx.data.grow 1).active = (ctx.data.grow 1).width from rfl,
      ExtReg.width_grow ctx.data 1 hcap1]
  have fH := SFactL.H_reg (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) h.work_live false
  have fC := SFactL.cppUsing (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F)
    ctx.hworkspace.step5Workspace ctx.ctrl
    ((2 * ((step5Constant ctx.c ctx.N % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)) h.ctrl_mem h.data_live
    h.work_live h.res_dw false
  rw [step5_xcap ctx.hworkspace, step5_zcap ctx.hworkspace] at fC
  have fQ : PFact A F ctx (.adj (.qft .step5)) false L L
      (L.card + roleTerm F ctx.work.width (A.choice .work)) :=
    PFact.adj (PFact.site (A := A) (F := F) (ctx := ctx) .step5 hcw h.work_live h.work_res true)
  have := PFact.adj (d := true) (PFact.seqB (PFact.seqB fQ (PFact.atom rfl fC)) (PFact.atom (qftTrace_H_reg' _) fH))
  refine this.congr_peak ?_
  rw [hw1, show regSize ctx.work.active = ctx.work.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

omit F hcw hcd h in
theorem step4_allExact : AllExact A (step4Plan ctx) := by
  simp only [step4Plan, comparatorMulPlan, AllExact, siteRole, hcs, and_self]

include F hP in
/-- **The walk of the reference core with the driver**, from every `MulSpace` live set. -/
theorem aqftCore_fact (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    after (buildCore A ctx hw) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (buildCore A ctx hw) true L =
        L.card + aqftModMulPeak A F ctx := by
  have f1 := step1_pfact (F := F) hcw h
  have f2 := step2_pfact (F := F) hcd h
  have f3 : PFact A F ctx (step3Plan ctx) true L (L ∪ allocBits ctx.scratch 1)
      (L.card + step3Peak A.compiler.policy.negation ctx.scratch.width) :=
    PFact.atom rfl (step3_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h)
  have f4 : PFact A F ctx (step4Plan ctx) true (L ∪ allocBits ctx.scratch 1) L
      (L.card + max (qftPeakL F ctx.scratch.width)
        (max (2 + ppPeakL F (ctx.work.width + 1) (ctx.work.capacity - 1)
          (ctx.scratch.width + 1) (ctx.scratch.capacity - 1))
          (1 + negationScratch A.compiler.policy.negation ctx.scratch.width))) :=
    PFact.ofExact (step4_allExact hcs)
      (step4_factL (Lw := A.compiler) (need := F.peak.need) (pc := ppPeakL F) ctx.N ctx.hstep4 h)
  have f5 := step5_pfact (F := F) hcw h
  have hall := PFact.seq f1 (PFact.seq f2 (PFact.seq f3 (PFact.seq f4 f5)))
  replace hall : PFact A F ctx (corePlan ctx) true L L _ := hall
  obtain ⟨g, a, p⟩ := hall
  obtain ⟨a', p'⟩ := lower_walk_aqft A F ctx hP (corePlan ctx) (corePlan_erase ctx ▸ hw) true L g
  refine ⟨a'.trans a, p'.trans (p.trans ?_)⟩
  congr 1
  have := one_le_negationScratch A.compiler.policy.negation ctx.scratch.width
  simp only [aqftModMulPeak, aqftModMulPhasePeaks, List.foldr, step3Peak] at *
  apply le_antisymm
  · repeat' apply max_le
    all_goals omega
  · repeat' apply max_le
    all_goals omega

include F hP in
/-- The same, as the measured loop's round fact. -/
theorem aqftCore_mfact (hw : A.compiler.GateWorkspaceOK ctx.coreGate) :
    Shor.Readout.MFact A.compiler.policy (MLowGate.unitary (buildCore A ctx hw)) L L (L.card + aqftModMulPeak A F ctx) :=
  aqftCore_fact hP hcw hcd hcs h hw

end Core

/-! ## Seam (S1): the measured loop -/

/-- **The reference's measured run with the driver, peak.** Every round's core starts from a
`MulSpace` live set `L` holding the control: the loop returns to `L` and peaks at
`|L| + max_j aqftModMulPeak`. -/
theorem aqftMeasured_fact (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
    (hcs : A.choice .scratch = .exact) (ctxOf : ℕ → ArithmeticContext)
    (hw : ∀ j, A.compiler.GateWorkspaceOK (ctxOf j).coreGate) {c : ℕ} {L : Finset ℕ}
    (hc : c ∈ L) (m : ℕ)
    (hL : ∀ j < m, MulSpace (ctxOf j).data (ctxOf j).work (ctxOf j).scratch (ctxOf j).flag
      (ctxOf j).ctrl L) :
    Shor.Readout.MFact A.compiler.policy (Hybrid.lowRounds (fun j => buildCore A (ctxOf j) (hw j)) c m) L L
      (L.card + (Finset.range m).sup fun j => aqftModMulPeak A F (ctxOf j)) :=
  Hybrid.lowRounds_fact (P := A.compiler.policy) _ _ hc m fun j hj =>
    aqftCore_mfact hP hcw hcd hcs (hL j hj) (hw j)

#print axioms lower_walk_aqft
#print axioms PFact.site'
#print axioms pFacts_of_allExact
#print axioms aqftModMulPeak_exact
#print axioms aqftCore_fact
#print axioms aqftCore_mfact
#print axioms aqftMeasured_fact

end Hybrid.AqftPeak
