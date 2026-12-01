import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Coefficients
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Compile
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Layout
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Workspace
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Lower
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Plan
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanBuilders
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Math.MasterTheorem
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Lowerable
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Support
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Body.Controlled
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.GeneratedProgram
import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.BoundModel.Basic

namespace Shor.BoundModel

/-! =========================================================
    Phase-product gate-count lemmas

The proof of the phase-product gate-count bound: width-growth bounds, one-node
cost estimates, the balanced recurrence and its solution, the extension to
operands of any widths, and the comparison of the controlled and uncontrolled
products, under the bound model. `Policy.lean` assembles them.
========================================================= -/

open Operations

/-! ---------------------------------------------------------
    One-node arithmetic overhead

This short section isolates the fact that the nonrecursive body work at one
PhaseProduct recursion node is linear in the common working width.
--------------------------------------------------------- -/

section ArithmeticOverhead

/-- The fixed body program contributes at most a linear function of the working
width to each recursion node, whichever negation method is charged. -/
lemma phaseProgramOverheadFor_linear
    (nm : NegationMethod)
    {k : ℕ}
    (ops : Prog k) :
    ∃ A B : ℕ, ∀ W : ℕ,
      phaseProgramOverheadFor nm W ops ≤ A * W + B := by
  induction ops with
  | nil =>
      refine ⟨0, 0, ?_⟩
      intro W
      simp [phaseProgramOverheadFor]
  | cons op ops ih =>
      rcases ih with ⟨A, B, htail⟩
      refine ⟨A + phaseOpSlope nm, B + 4, ?_⟩
      intro W
      have hop :
          phaseArithmeticOpCostFor nm (k := k) W op ≤ phaseOpSlope nm * W + 4 :=
        phaseArithmeticOpCostFor_le nm W op
      calc
        phaseProgramOverheadFor nm W (op :: ops)
            = phaseArithmeticOpCostFor nm (k := k) W op + phaseProgramOverheadFor nm W ops := rfl
        _ ≤ (phaseOpSlope nm * W + 4) + (A * W + B) :=
            Nat.add_le_add hop (htail W)
        _ ≤ (A + phaseOpSlope nm) * W + (B + 4) := by
            nlinarith [Nat.zero_le A, Nat.zero_le B, Nat.zero_le W]


end ArithmeticOverhead


@[simp] theorem shorGateCostModel_radixReverse (r : Reg) (m : ℕ) :
    shorGateCostModel.radixReverse r m = radixReverseGateCount r m := rfl


/-! The same facts for the bound model of a negation method. -/

@[simp] theorem shorGateCostModelFor_shiftL (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).shiftL r n = negateGateBoundFor nm r := rfl

@[simp] theorem shorGateCostModelFor_shiftR (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).shiftR r n = negateGateBoundFor nm r := rfl

@[simp] theorem shorGateCostModelFor_zeroExtend (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).zeroExtend r n = 0 := rfl

@[simp] theorem shorGateCostModelFor_signExtend (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).signExtend r n = n := rfl

@[simp] theorem shorGateCostModelFor_zeroDealloc (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).zeroDealloc r n = 0 := rfl

@[simp] theorem shorGateCostModelFor_signDealloc (nm : NegationMethod) (r : ExtReg) (n : ℕ) :
    (shorGateCostModelFor nm).signDealloc r n = n := rfl

theorem shorGateCostModelFor_negate_eq (nm : NegationMethod) (r : ExtReg) :
    (shorGateCostModelFor nm).negate r = negateGateBoundFor nm r := rfl

theorem shorGateCostModelFor_addScaled_eq (nm : NegationMethod) (dst src : ExtReg)
    (negSrc : Bool) (shift : ℕ) :
    (shorGateCostModelFor nm).addScaled dst src negSrc shift = rippleAdderGateBound (ExtReg.width dst) := rfl

@[simp] theorem shorGateCostModelFor_radixReverse (nm : NegationMethod) (r : Reg) (m : ℕ) :
    (shorGateCostModelFor nm).radixReverse r m = radixReverseGateCount r m := rfl

theorem shorGateCostModelFor_negate_le (nm : NegationMethod) (r : ExtReg) :
    (shorGateCostModelFor nm).negate r ≤ negateGateBoundFor nm r := le_refl _

theorem shorGateCostModelFor_addScaled_le (nm : NegationMethod) (dst src : ExtReg)
    (negSrc : Bool) (shift : ℕ) :
    (shorGateCostModelFor nm).addScaled dst src negSrc shift ≤ rippleAdderGateBound (ExtReg.width dst) :=
  le_refl _

variable (nm : NegationMethod)

/-! ---------------------------------------------------------
    Width-growth bounds for recursive children

This section follows the width scanner through a PhaseProduct body program.  It
shows that every child width is bounded by the top-heavy split width plus a
program-dependent constant, and that failure to recurse can only happen when one
operand is bounded by a program-dependent constant.
--------------------------------------------------------- -/

section WidthGrowthBounds

/-- Updating a bounded width state by one operation preserves boundedness after
adding that operation's advertised width growth. -/
lemma updateWidthState_bounded
    {k : ℕ}
    {st : WidthState k}
    {B : ℕ}
    (hst : WidthStateBounded st B)
    (op : valid_ops k) :
    WidthStateBounded
      (updateWidthState st op)
      (B + phaseOpWidthGrowth op) := by
  classical
  intro i

  cases op with
  | shiftL j n =>
      by_cases hij : i = j
      · subst i
        rcases hst j with ⟨hx, hz⟩
        have hpair :
            st.xw j + n ≤ B + n ∧
            st.zw j + n ≤ B + n := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth] using hpair
      ·
        rcases hst i with ⟨hx, hz⟩
        have hpair :
            st.xw i ≤ B + n ∧
            st.zw i ≤ B + n := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth,
          hij, Ne.symm hij] using hpair

  | shiftR j n =>
      by_cases hij : i = j
      · subst i
        rcases hst j with ⟨hx, hz⟩
        have hpair :
            st.xw j - n ≤ B ∧
            st.zw j - n ≤ B := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth] using hpair
      ·
        rcases hst i with ⟨hx, hz⟩
        have hpair :
            st.xw i ≤ B ∧
            st.zw i ≤ B :=
          ⟨hx, hz⟩
        simpa [updateWidthState, phaseOpWidthGrowth,
          hij, Ne.symm hij] using hpair

  | negate j =>
      by_cases hij : i = j
      · subst i
        rcases hst j with ⟨hx, hz⟩
        have hpair :
            st.xw j + 1 ≤ B + 1 ∧
            st.zw j + 1 ≤ B + 1 := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth] using hpair
      ·
        rcases hst i with ⟨hx, hz⟩
        have hpair :
            st.xw i ≤ B + 1 ∧
            st.zw i ≤ B + 1 := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth,
          hij, Ne.symm hij] using hpair

  | addScaled dst src negSrc shift =>
      by_cases hidst : i = dst
      · subst i
        rcases hst dst with ⟨hxdst, hzdst⟩
        rcases hst src with ⟨hxsrc, hzsrc⟩

        have hxmax :
            max (st.xw dst) (st.xw src + shift)
              ≤ B + shift := by
          apply max_le
          · omega
          · omega

        have hzmax :
            max (st.zw dst) (st.zw src + shift)
              ≤ B + shift := by
          apply max_le
          · omega
          · omega

        have hpair :
            1 + max (st.xw dst) (st.xw src + shift)
                ≤ B + (shift + 1) ∧
            1 + max (st.zw dst) (st.zw src + shift)
                ≤ B + (shift + 1) := by
          constructor <;> omega

        simpa [updateWidthState, phaseOpWidthGrowth] using hpair
      ·
        rcases hst i with ⟨hx, hz⟩
        have hpair :
            st.xw i ≤ B + (shift + 1) ∧
            st.zw i ≤ B + (shift + 1) := by
          omega
        simpa [updateWidthState, phaseOpWidthGrowth,
          hidst, Ne.symm hidst] using hpair

  | phaseProduct j =>
      simpa [updateWidthState, phaseOpWidthGrowth] using hst i

/-- The current width state is also a valid bound on the recorded needed
widths, used to initialize the scan invariant. -/
lemma widthsOfState_bounded
    {k : ℕ}
    {st : WidthState k}
    {B : ℕ}
    (hst : WidthStateBounded st B) :
    NeededWidthsBounded (widthsOfState st) B := by
  intro i
  simpa [widthsOfState] using hst i

/-- Needed-width bounds can be weakened, letting later scan steps absorb more
additive growth. -/
lemma neededWidthsBounded_mono
    {k : ℕ}
    {need : NeededWidths k}
    {A B : ℕ}
    (hneed : NeededWidthsBounded need A)
    (hAB : A ≤ B) :
    NeededWidthsBounded need B := by
  intro i
  rcases hneed i with ⟨hx, hz⟩
  exact ⟨hx.trans hAB, hz.trans hAB⟩

/-- Merging two needed-width summaries preserves a common upper bound. -/
lemma mergeNeededWidths_bounded
    {k : ℕ}
    {a b : NeededWidths k}
    {B : ℕ}
    (ha : NeededWidthsBounded a B)
    (hb : NeededWidthsBounded b B) :
    NeededWidthsBounded (mergeNeededWidths a b) B := by
  intro i
  rcases ha i with ⟨hax, haz⟩
  rcases hb i with ⟨hbx, hbz⟩
  change
    max (a.xneed i) (b.xneed i) ≤ B ∧
    max (a.zneed i) (b.zneed i) ≤ B
  exact ⟨max_le hax hbx, max_le haz hbz⟩

/-- Scanning a full program accumulates only the sum of per-operation width
growth, a key input to the recursive-size bound. -/
lemma scanNeededWidthsAux_bounded
    {k : ℕ}
    (cur : WidthState k)
    (mx : NeededWidths k)
    (ops : List (valid_ops k))
    (B : ℕ)
    (hcur : WidthStateBounded cur B)
    (hmx : NeededWidthsBounded mx B) :
    NeededWidthsBounded
      (scanNeededWidthsAux cur mx ops)
      (B + phaseProgramWidthGrowth ops) := by
  induction ops generalizing cur mx B with
  | nil =>
      simpa [scanNeededWidthsAux, phaseProgramWidthGrowth] using hmx

  | cons op rest ih =>
      have hcur' :
          WidthStateBounded
            (updateWidthState cur op)
            (B + phaseOpWidthGrowth op) :=
        updateWidthState_bounded hcur op

      have hmxOld :
          NeededWidthsBounded
            mx
            (B + phaseOpWidthGrowth op) := by
        apply neededWidthsBounded_mono hmx
        omega

      have hcurNeed :
          NeededWidthsBounded
            (widthsOfState (updateWidthState cur op))
            (B + phaseOpWidthGrowth op) :=
        widthsOfState_bounded hcur'

      have hmx' :
          NeededWidthsBounded
            (mergeNeededWidths
              mx
              (widthsOfState (updateWidthState cur op)))
            (B + phaseOpWidthGrowth op) :=
        mergeNeededWidths_bounded hmxOld hcurNeed

      have htail :=
        ih
          (cur := updateWidthState cur op)
          (mx :=
            mergeNeededWidths
              mx
              (widthsOfState (updateWidthState cur op)))
          (B := B + phaseOpWidthGrowth op)
          hcur'
          hmx'

      simpa [scanNeededWidthsAux, phaseProgramWidthGrowth,
        Nat.add_assoc] using htail

/-- A bound on every recorded needed width bounds the common target width
chosen for recursive children. -/
lemma commonNeededWidth_le_of_bounded
    {k : ℕ}
    {need : NeededWidths k}
    {B : ℕ}
    (hneed : NeededWidthsBounded need B) :
    commonNeededWidth need ≤ B + 1 := by
  unfold commonNeededWidth

  have hsup :
      Finset.univ.sup
          (fun i : Fin k =>
            max (need.xneed i) (need.zneed i))
        ≤ B := by
    apply Finset.sup_le
    intro i hi
    exact max_le (hneed i).1 (hneed i).2

  omega

/-- The top-heavy split leaves every limb no larger than the top chunk, which
is the initial width before fixed program growth is added. -/
lemma phaseSplitLogicalWidth_le_topHeavy
    (k W w n : ℕ)
    (hk : 0 < k)
    (hw : w ≤ n)
    (hkW : k * W ≤ n)
    (i : Fin k) :
    phaseSplitLogicalWidth w W k i
      ≤ n - (k - 1) * W := by
  by_cases htop : isTopChunk i
  ·
    have hiSucc : i.val + 1 = k := by
      simpa [isTopChunk] using htop

    have hi : i.val = k - 1 := by
      omega

    simp only [phaseSplitLogicalWidth, ite_eq_left htop, hi]
    omega

  ·
    have hkDecomp : k - 1 + 1 = k := by
      omega

    have hsum :
        W + (k - 1) * W ≤ n := by
      calc
        W + (k - 1) * W
            = (k - 1) * W + W := Nat.add_comm _ _
        _ = ((k - 1) + 1) * W := by
              simp [Nat.add_mul]
        _ = k * W := by
              rw [hkDecomp]
        _ ≤ n := hkW

    have hW :
        W ≤ n - (k - 1) * W := by
      omega

    simpa [phaseSplitLogicalWidth, htop] using hW

/-- The initial layout created from the two input registers is bounded by the
top-heavy chunk width. -/
lemma initWidthState_bounded_topHeavy
    (k : ℕ)
    (hk : 0 < k)
    (x z : ExtReg) :
    WidthStateBounded
      (initWidthState x z k)
      (phaseInputSize x z
        - (k - 1) * phaseLimbWidth x z k) := by
  intro i

  let W : ℕ := phaseLimbWidth x z k
  let n : ℕ := phaseInputSize x z

  have hxle : ExtReg.width x ≤ n := by
    simp [n, phaseInputSize]

  have hzle : ExtReg.width z ≤ n := by
    simp [n, phaseInputSize]

  have hWdiv :
      W ≤ ExtReg.width x / k := by
    simp [W, phaseLimbWidth]

  have hWmul :
      W * k ≤ ExtReg.width x :=
    (Nat.le_div_iff_mul_le hk).mp hWdiv

  have hkW : k * W ≤ n := by
    have hWmax : W * k ≤ n :=
      hWmul.trans hxle
    simpa [Nat.mul_comm] using hWmax

  change
    phaseSplitLogicalWidth (ExtReg.width x) W k i
        ≤ n - (k - 1) * W ∧
    phaseSplitLogicalWidth (ExtReg.width z) W k i
        ≤ n - (k - 1) * W

  exact
    ⟨phaseSplitLogicalWidth_le_topHeavy
        k W (ExtReg.width x) n hk hxle hkW i,
      phaseSplitLogicalWidth_le_topHeavy
        k W (ExtReg.width z) n hk hzle hkW i⟩

/-- The recursive child width is at most the top-heavy chunk width plus the
fixed program's additive growth. -/
lemma nextSignedWidth_le_topHeavy_add_growth
    {k : ℕ}
    (hk : 0 < k)
    (ops : Prog k)
    (x z : ExtReg) :
    nextSignedWidth x z ops
      ≤
    phaseInputSize x z
      - (k - 1) * phaseLimbWidth x z k
      + (phaseProgramWidthGrowth ops + 1) := by
  have hinit :
      WidthStateBounded
        (initWidthState x z k)
        (phaseInputSize x z
          - (k - 1) * phaseLimbWidth x z k) :=
    initWidthState_bounded_topHeavy k hk x z

  have hscan :
      NeededWidthsBounded
        (scanNeededWidths x z ops)
        ((phaseInputSize x z
            - (k - 1) * phaseLimbWidth x z k)
          + phaseProgramWidthGrowth ops) := by
    simpa [scanNeededWidths] using
      scanNeededWidthsAux_bounded
        (cur := initWidthState x z k)
        (mx := widthsOfState (initWidthState x z k))
        (ops := ops)
        (B :=
          phaseInputSize x z
            - (k - 1) * phaseLimbWidth x z k)
        hinit
        (widthsOfState_bounded hinit)

  have hcommon :=
    commonNeededWidth_le_of_bounded hscan

  simpa [nextSignedWidth, Nat.add_assoc] using hcommon


end WidthGrowthBounds

/-! ---------------------------------------------------------
    Exact one-recursion-level cost

This section proves the exact bookkeeping facts for allocation/deallocation and
the one-level low-gate-count estimate for compiling a signed PhaseProduct body.
--------------------------------------------------------- -/

section OneLevelCost
open Gate

variable {Basis : Type u}
  [RegEncoding Basis]
variable (k : ℕ) (hk : 1 < k) (pts : List Point) (hpts : pts.length = q k) (ops : Prog k)
variable (P : ShorLoweringPolicy)

set_option hygiene false in
local notation "COST " plan =>
  LowGate.gateCount (shorGateCostModelFor nm)
    (lowerGateRec plan)

@[simp] lemma lgc_id
    (initSize : ℕ) :
    LowGate.gateCount
        (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.id
            (P := P)
            initSize))
      =
    0 := by
  rfl

@[simp] lemma lgc_seq
    {initSize : ℕ}
    {U V : Gate}
    (left :
      PhaseLoweringPlan P initSize U)
    (right :
      PhaseLoweringPlan P initSize V) :
    LowGate.gateCount
        (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.seq left right))
      =
    LowGate.gateCount
        (shorGateCostModelFor nm)
        (lowerGateRec left)
      +
    LowGate.gateCount
        (shorGateCostModelFor nm)
        (lowerGateRec right) := by
  rfl


/-- Lowering commutes with transporting a plan along an equality of gates, in the `Eq.mpr` orientation. -/
lemma lowerGateRec_mpr_gate_of_eq
    {initSize : ℕ}
    {U V : Gate}
    (hUV : U = V)
    {hType :
      PhaseLoweringPlan P initSize V =
        PhaseLoweringPlan P initSize U}
    (plan : PhaseLoweringPlan P initSize U) :
    lowerGateRec (Eq.mpr hType plan) = lowerGateRec plan := by
  subst V
  have hh : hType = rfl := Subsingleton.elim _ _
  cases hh
  rfl

@[simp] lemma lgc_shiftL
    (initSize : ℕ) (r : ExtReg) (n : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.ShiftL
            (P := P) initSize r n))
      = negateGateBoundFor nm r := by
  rfl

@[simp] lemma lgc_shiftR
    (initSize : ℕ) (r : ExtReg) (n : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.ShiftR
            (P := P) initSize r n))
      = negateGateBoundFor nm r := by
  rfl

@[simp] lemma lgc_negate
    (initSize : ℕ) (r : ExtReg) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.Negate
            (P := P) initSize r))
      =
    negateGateBoundFor nm r := by
  rfl


@[simp] lemma lgc_addScaled
    (initSize : ℕ)
    (dst src : ExtReg)
    (b : Bool)
    (sh : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.AddScaled
            (P := P) initSize dst src b sh))
      =
    rippleAdderGateBound (ExtReg.width dst) := by
  rfl

lemma lgc_addScaled_le
    (initSize : ℕ)
    (dst src : ExtReg)
    (b : Bool)
    (sh : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.AddScaled
            (P := P) initSize dst src b sh))
      ≤
    rippleAdderGateBound (ExtReg.width dst) := by
  rw [lgc_addScaled]


@[simp] lemma lgc_radixReverse
    (initSize : ℕ) (r : Reg) (m : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (PhaseLoweringPlan.RadixReverse
            (P := P) initSize r m))
      =
    radixReverseGateCount r m := by
  simp [lowerGateRec, LowGate.gateCount]

/-
The direct plan-unfolding proof below is intentionally disabled.  The
conditional plan definitions elaborate to opaque `Eq.mpr` transports, so
reducing those particular proof terms is the wrong abstraction for gate
counting.
-/

/-!
Allocation and deallocation plans are indexed by conditional high-level gates.
Gate counting does not need to unfold those dependent plan terms.  Instead, we
recognize the zero-cost bookkeeping fragment from the plan's gate index and
reason structurally over `PhaseLoweringPlan`.
-/

/-- The fragment of high-level gates whose lowerings are pure zero-cost allocation bookkeeping. -/
def BookkeepingGate : Gate → Prop
  | Gate.id =>
      True
  | Gate.seq U V =>
      BookkeepingGate U ∧ BookkeepingGate V
  | Gate.zeroExtend _ _ =>
      True
  | Gate.signExtend _ _ =>
      True
  | Gate.zeroDealloc _ _ =>
      True
  | Gate.signDealloc _ _ =>
      True
  | _ =>
      False

def bookkeepingGateCost : Gate → ℕ
  | Gate.id =>
      0
  | Gate.seq U V =>
      bookkeepingGateCost U + bookkeepingGateCost V
  | Gate.zeroExtend _ _ =>
      0
  | Gate.signExtend _ n =>
      n
  | Gate.zeroDealloc _ _ =>
      0
  | Gate.signDealloc _ n =>
      n
  | _ =>
      0

/-- Any lowering plan whose gate index is bookkeeping has zero low-gate cost. -/
lemma gateCount_lowerGateRec_eq_bookkeepingCost
    {initSize : ℕ}
    {U : Gate}
    (plan :
      PhaseLoweringPlan P initSize U)
    (hbook : BookkeepingGate U) :
    LowGate.gateCount (shorGateCostModelFor nm)
      (lowerGateRec plan)
      =
    bookkeepingGateCost U := by
  revert hbook

  induction plan with

  | id initSize =>
      intro _
      rfl

  | seq left right ihLeft ihRight =>
      intro hbook
      rcases hbook with ⟨hleft, hright⟩

      change
        LowGate.gateCount (shorGateCostModelFor nm)
            (lowerGateRec left)
          +
        LowGate.gateCount (shorGateCostModelFor nm)
            (lowerGateRec right)
        =
        bookkeepingGateCost _ +
          bookkeepingGateCost _

      rw [
        ihLeft hleft,
        ihRight hright
      ]

  | zeroExtend initSize r n =>
      intro _
      simp [
        lowerGateRec,
        LowGate.gateCount,
        bookkeepingGateCost
      ]

  | signExtend initSize r n =>
      intro _
      simp [
        lowerGateRec,
        LowGate.gateCount,
        bookkeepingGateCost
      ]

  | zeroDealloc initSize r n =>
      intro _
      simp [
        lowerGateRec,
        LowGate.gateCount,
        bookkeepingGateCost
      ]

  | signDealloc initSize r n =>
      intro _
      simp [
        lowerGateRec,
        LowGate.gateCount,
        bookkeepingGateCost
      ]

  | H initSize qbit =>
      simp [BookkeepingGate]

  | X initSize qbit =>
      simp [BookkeepingGate]

  | ShiftL initSize r n =>
      simp [BookkeepingGate]

  | ShiftR initSize r n =>
      simp [BookkeepingGate]

  | Negate initSize r =>
      simp [BookkeepingGate]

  | AddScaled initSize dst src negSrc shift =>
      simp [BookkeepingGate]

  | RadixReverse initSize r m =>
      simp [BookkeepingGate]

  | signedBase phi x z =>
      simp [BookkeepingGate]

  | signedStep phi x z T layout child ihChild =>
      simp [BookkeepingGate]

  | cSignedBase ctrl phi x z =>
      simp [BookkeepingGate]

  | cSignedStep ctrl phi x z T layout child ihChild =>
      simp [BookkeepingGate]

/-- Allocating one chunk is recognized as zero-cost bookkeeping. -/
lemma allocChunkGate_bookkeeping
    (i : Fin k)
    (src dst : ExtReg) :
    BookkeepingGate
      (allocChunkGate i src dst) := by
  by_cases h0 : extraDelta src dst = 0
  · simp [allocChunkGate, h0, BookkeepingGate]
  · by_cases htop : isTopChunk i <;>
      simp [allocChunkGate, h0, htop, BookkeepingGate]

/-- Deallocating one chunk is recognized as zero-cost bookkeeping. -/
lemma deallocChunkGate_bookkeeping
    (i : Fin k)
    (src dst : ExtReg) :
    BookkeepingGate
      (deallocChunkGate i src dst) := by
  by_cases h0 : extraDelta src dst = 0
  · simp [deallocChunkGate, h0, BookkeepingGate]
  · by_cases htop : isTopChunk i <;>
      simp [deallocChunkGate, h0, htop, BookkeepingGate]

/-- The auxiliary signed-allocation compiler emits only bookkeeping gates. -/
lemma compileSignedAllocationsAux_bookkeeping
    (src dst : LayoutState k) :
    ∀ (n : ℕ) (hn : n ≤ k),
      BookkeepingGate
        (compileSignedAllocationsAux src dst n hn) := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp [compileSignedAllocationsAux, BookkeepingGate]
  | succ m ih =>
      intro hn
      simp only [compileSignedAllocationsAux, BookkeepingGate]
      constructor
      · exact
          ih
            (Nat.le_trans
              (Nat.le_of_lt (Nat.lt_succ_self m))
              hn)
      · constructor
        · exact allocChunkGate_bookkeeping (k := k) ⟨m, Nat.lt_of_succ_le hn⟩ (src.xslot ⟨m, Nat.lt_of_succ_le hn⟩) (dst.xslot ⟨m, Nat.lt_of_succ_le hn⟩)
        · exact allocChunkGate_bookkeeping (k := k) ⟨m, Nat.lt_of_succ_le hn⟩ (src.zslot ⟨m, Nat.lt_of_succ_le hn⟩) (dst.zslot ⟨m, Nat.lt_of_succ_le hn⟩)

/-- The auxiliary signed-deallocation compiler emits only bookkeeping gates. -/
lemma compileSignedDeallocationsAux_bookkeeping
    (src dst : LayoutState k) :
    ∀ (n : ℕ) (hn : n ≤ k),
      BookkeepingGate
        (compileSignedDeallocationsAux src dst n hn) := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp [compileSignedDeallocationsAux, BookkeepingGate]
  | succ m ih =>
      intro hn
      simp only [compileSignedDeallocationsAux, BookkeepingGate]
      constructor
      · exact deallocChunkGate_bookkeeping (k := k) ⟨m, Nat.lt_of_succ_le hn⟩ (src.zslot ⟨m, Nat.lt_of_succ_le hn⟩) (dst.zslot ⟨m, Nat.lt_of_succ_le hn⟩)
      · constructor
        · exact deallocChunkGate_bookkeeping (k := k) ⟨m, Nat.lt_of_succ_le hn⟩ (src.xslot ⟨m, Nat.lt_of_succ_le hn⟩) (dst.xslot ⟨m, Nat.lt_of_succ_le hn⟩)
        · exact
            ih
              (Nat.le_trans
                (Nat.le_of_lt (Nat.lt_succ_self m))
                hn)

/-- The signed-allocation compiler emits only bookkeeping gates. -/
lemma compileSignedAllocations_bookkeeping
    (src dst : LayoutState k) :
    BookkeepingGate
      (compileSignedAllocations k src dst) := by
  unfold compileSignedAllocations
  exact
    compileSignedAllocationsAux_bookkeeping
      (k := k) src dst k le_rfl

/-- The signed-deallocation compiler emits only bookkeeping gates. -/
lemma compileSignedDeallocations_bookkeeping
    (src dst : LayoutState k) :
    BookkeepingGate
      (compileSignedDeallocations k src dst) := by
  unfold compileSignedDeallocations
  exact
    compileSignedDeallocationsAux_bookkeeping
      (k := k) src dst k le_rfl

/-- Signed allocation plans contribute zero to the low-gate count. -/
lemma lgc_allocs
    (initSize : ℕ) (src dst : LayoutState k) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileSignedAllocations
            (P := P) initSize src dst))
      =
    bookkeepingGateCost
      (compileSignedAllocations k src dst) := by
  apply gateCount_lowerGateRec_eq_bookkeepingCost
  exact compileSignedAllocations_bookkeeping (k := k) src dst

lemma lgc_deallocs
    (initSize : ℕ) (src dst : LayoutState k) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileSignedDeallocations
            (P := P) initSize src dst))
      =
    bookkeepingGateCost
      (compileSignedDeallocations k src dst) := by
  apply gateCount_lowerGateRec_eq_bookkeepingCost
  exact compileSignedDeallocations_bookkeeping (k := k) src dst


/-- The body overhead of a cons program splits into the head operation cost plus tail overhead. -/
lemma phaseProgramOverheadFor_cons (W : ℕ) (op : valid_ops k) (rest : List (valid_ops k)) :
    phaseProgramOverheadFor nm W (op :: rest)
      = phaseArithmeticOpCostFor nm W op + phaseProgramOverheadFor nm W rest := rfl

lemma bookkeepingGateCost_allocChunkGate_le_width
    (i : Fin k)
    (src dst : ExtReg) :
    bookkeepingGateCost (allocChunkGate i src dst)
      ≤ ExtReg.width dst := by
  by_cases h0 : extraDelta src dst = 0
  · simp [allocChunkGate, h0, bookkeepingGateCost]
  · by_cases htop : isTopChunk i
    · unfold bookkeepingGateCost
      simp [
        allocChunkGate,
        htop,
        extraDelta
      ] at *
      simp[h0]
    · simp [
        allocChunkGate,
        h0,
        htop,
        bookkeepingGateCost
      ]

lemma bookkeepingGateCost_deallocChunkGate_le_width
    (i : Fin k)
    (src dst : ExtReg) :
    bookkeepingGateCost (deallocChunkGate i src dst)
      ≤ ExtReg.width dst := by
  by_cases h0 : extraDelta src dst = 0
  · simp [deallocChunkGate, h0, bookkeepingGateCost]
  · by_cases htop : isTopChunk i
    · unfold bookkeepingGateCost
      simp [
        deallocChunkGate,
        htop,
        extraDelta
      ] at *
      simp[h0]
    · simp [
        deallocChunkGate,
        h0,
        htop,
        bookkeepingGateCost
      ]

lemma bookkeepingGateCost_compileSignedAllocationsAux_le
    (src dst : LayoutState k)
    (W : ℕ)
    (hxw : ∀ i : Fin k, ExtReg.width (dst.xslot i) ≤ W)
    (hzw : ∀ i : Fin k, ExtReg.width (dst.zslot i) ≤ W) :
    ∀ (n : ℕ) (hn : n ≤ k),
      bookkeepingGateCost
          (compileSignedAllocationsAux src dst n hn)
        ≤ 2 * n * W := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp [compileSignedAllocationsAux, bookkeepingGateCost]

  | succ m ih =>
      intro hn

      let i : Fin k :=
        ⟨m, Nat.lt_of_succ_le hn⟩

      have hm : m ≤ k := by
        omega

      have hprev :
          bookkeepingGateCost
              (compileSignedAllocationsAux src dst m hm)
            ≤ 2 * m * W :=
        ih hm

      have hx :
          bookkeepingGateCost
              (allocChunkGate
                i
                (src.xslot i)
                (dst.xslot i))
            ≤ W := by
        exact
          (bookkeepingGateCost_allocChunkGate_le_width
            (k := k)
            i
            (src.xslot i)
            (dst.xslot i)).trans
            (hxw i)

      have hz :
          bookkeepingGateCost
              (allocChunkGate
                i
                (src.zslot i)
                (dst.zslot i))
            ≤ W := by
        exact
          (bookkeepingGateCost_allocChunkGate_le_width
            (k := k)
            i
            (src.zslot i)
            (dst.zslot i)).trans
            (hzw i)

      calc
        bookkeepingGateCost
            (compileSignedAllocationsAux src dst (m + 1) hn)
            =
          bookkeepingGateCost
              (compileSignedAllocationsAux src dst m hm)
            +
          (bookkeepingGateCost
              (allocChunkGate
                i
                (src.xslot i)
                (dst.xslot i))
            +
           bookkeepingGateCost
              (allocChunkGate
                i
                (src.zslot i)
                (dst.zslot i))) := by
              simp [
                compileSignedAllocationsAux,
                bookkeepingGateCost,
                i
              ]

        _ ≤ 2 * m * W + (W + W) :=
          Nat.add_le_add hprev
            (Nat.add_le_add hx hz)

        _ = 2 * (m + 1) * W := by
          ring

lemma bookkeepingGateCost_compileSignedDeallocationsAux_le
    (src dst : LayoutState k)
    (W : ℕ)
    (hxw : ∀ i : Fin k, ExtReg.width (dst.xslot i) ≤ W)
    (hzw : ∀ i : Fin k, ExtReg.width (dst.zslot i) ≤ W) :
    ∀ (n : ℕ) (hn : n ≤ k),
      bookkeepingGateCost
          (compileSignedDeallocationsAux src dst n hn)
        ≤ 2 * n * W := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp [compileSignedDeallocationsAux, bookkeepingGateCost]

  | succ m ih =>
      intro hn

      let i : Fin k :=
        ⟨m, Nat.lt_of_succ_le hn⟩

      have hm : m ≤ k := by
        omega

      have hprev :
          bookkeepingGateCost
              (compileSignedDeallocationsAux src dst m hm)
            ≤ 2 * m * W :=
        ih hm

      have hx :
          bookkeepingGateCost
              (deallocChunkGate
                i
                (src.xslot i)
                (dst.xslot i))
            ≤ W := by
        exact
          (bookkeepingGateCost_deallocChunkGate_le_width
            (k := k)
            i
            (src.xslot i)
            (dst.xslot i)).trans
            (hxw i)

      have hz :
          bookkeepingGateCost
              (deallocChunkGate
                i
                (src.zslot i)
                (dst.zslot i))
            ≤ W := by
        exact
          (bookkeepingGateCost_deallocChunkGate_le_width
            (k := k)
            i
            (src.zslot i)
            (dst.zslot i)).trans
            (hzw i)

      calc
        bookkeepingGateCost
            (compileSignedDeallocationsAux src dst (m + 1) hn)
            =
          bookkeepingGateCost
              (deallocChunkGate
                i
                (src.zslot i)
                (dst.zslot i))
            +
          (bookkeepingGateCost
              (deallocChunkGate
                i
                (src.xslot i)
                (dst.xslot i))
            +
           bookkeepingGateCost
              (compileSignedDeallocationsAux src dst m hm)) := by
              simp [
                compileSignedDeallocationsAux,
                bookkeepingGateCost,
                i
              ]

        _ ≤ W + (W + 2 * m * W) :=
          Nat.add_le_add hz
            (Nat.add_le_add hx hprev)

        _ = 2 * (m + 1) * W := by
          ring

lemma lgc_allocs_le
    (initSize : ℕ)
    (src dst : LayoutState k)
    (W : ℕ)
    (hxw : ∀ i : Fin k, ExtReg.width (dst.xslot i) ≤ W)
    (hzw : ∀ i : Fin k, ExtReg.width (dst.zslot i) ≤ W) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileSignedAllocations
            (P := P) initSize src dst))
      ≤
    2 * k * W := by
  rw [lgc_allocs]
  unfold compileSignedAllocations
  exact
    bookkeepingGateCost_compileSignedAllocationsAux_le
      (k := k) src dst W hxw hzw k le_rfl

lemma lgc_deallocs_le
    (initSize : ℕ)
    (src dst : LayoutState k)
    (W : ℕ)
    (hxw : ∀ i : Fin k, ExtReg.width (dst.xslot i) ≤ W)
    (hzw : ∀ i : Fin k, ExtReg.width (dst.zslot i) ≤ W) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileSignedDeallocations
            (P := P) initSize src dst))
      ≤
    2 * k * W := by
  rw [lgc_deallocs]
  unfold compileSignedDeallocations
  exact
    bookkeepingGateCost_compileSignedDeallocationsAux_le
      (k := k) src dst W hxw hzw k le_rfl

/-- Bounds the lowered cost of a compiled signed body by node overhead plus recursive leaf costs. -/
lemma lgc_body_le
    (W : ℕ)
    (st : LayoutState k)
    (coeff : Fin (q k) → ℚ)
    (φ : Angle) (R : ℝ)
    (hR : 0 ≤ R)
    (hxw : ∀ i : Fin k, ExtReg.width (st.xslot i) = W)
    (hzw : ∀ i : Fin k, ExtReg.width (st.zslot i) = W)
    (recurse :
      ∀ (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P W
          (Gate.SignedPhaseProd
            theta
            (st.xslot i)
            (st.zslot i)))
    (hchild : ∀ (ψ : Angle) (i : Fin k),
      ((LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec (recurse i ψ))) : ℝ) ≤ R)
    (n : ℕ) (l : List (valid_ops k)) :
      ((LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAux
            (P := P) (hk := hk) W φ coeff st recurse
            (annotatePhaseTermsAux k n l)))) : ℝ)
      ≤ (phaseProgramOverheadFor nm W l : ℝ) + (phaseProductCount l : ℝ) * R := by
  induction l generalizing n with
  | nil =>
      simp [annotatePhaseTermsAux, planCompileAnnotatedOpsToSignedGateAux,
        phaseProgramOverheadFor, phaseProductCount]
      erw [lgc_id]
  | cons op rest ih =>
      cases op with
      | shiftL i m =>
          have ht := ih n
          have hx :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.ShiftL (P := P) W (st.xslot i) m)) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.ShiftL (P := P) W (st.xslot i) m))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_shiftL, negateGateBoundFor_eq, hxw i])
          have hz :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.ShiftL (P := P) W (st.zslot i) m)) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.ShiftL (P := P) W (st.zslot i) m))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_shiftL, negateGateBoundFor_eq, hzw i])
          simp only [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToSignedGateAux,
            phaseProgramOverheadFor_cons,
            phaseProductCount,
            phaseArithmeticOpCostFor,
            Nat.cast_add,
            Nat.cast_mul
          ]
          erw [lgc_seq, lgc_seq]
          push_cast
          calc
            (COST PhaseLoweringPlan.ShiftL W (st.xslot i) m : ℝ)
                +
              ((COST PhaseLoweringPlan.ShiftL W (st.zslot i) m : ℝ)
                +
                (COST
                  planCompileAnnotatedOpsToSignedGateAux
                    W φ coeff st recurse
                    (annotatePhaseTermsAux k n rest) : ℝ))
              ≤
              (negateWidthBoundFor nm W : ℝ)
                +
              ((negateWidthBoundFor nm W : ℝ)
                +
                ((phaseProgramOverheadFor nm W rest : ℝ)
                  + (phaseProductCount rest : ℝ) * R)) := by
              exact add_le_add hx (add_le_add hz ht)
            _ =
              (2 : ℝ) * (negateWidthBoundFor nm W : ℝ)
                + (phaseProgramOverheadFor nm W rest : ℝ)
                + (phaseProductCount rest : ℝ) * R := by
              ring
      | shiftR i m =>
          have ht := ih n
          have hx :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.ShiftR (P := P) W (st.xslot i) m)) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.ShiftR (P := P) W (st.xslot i) m))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_shiftR, negateGateBoundFor_eq, hxw i])
          have hz :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.ShiftR (P := P) W (st.zslot i) m)) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.ShiftR (P := P) W (st.zslot i) m))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_shiftR, negateGateBoundFor_eq, hzw i])
          simp only [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToSignedGateAux,
            phaseProgramOverheadFor_cons,
            phaseProductCount,
            phaseArithmeticOpCostFor,
            Nat.cast_add,
            Nat.cast_mul
          ]
          erw [lgc_seq, lgc_seq]
          push_cast
          calc
            (COST PhaseLoweringPlan.ShiftR W (st.xslot i) m : ℝ)
                +
              ((COST PhaseLoweringPlan.ShiftR W (st.zslot i) m : ℝ)
                +
                (COST
                  planCompileAnnotatedOpsToSignedGateAux
                    W φ coeff st recurse
                    (annotatePhaseTermsAux k n rest) : ℝ))
              ≤
              (negateWidthBoundFor nm W : ℝ)
                +
              ((negateWidthBoundFor nm W : ℝ)
                +
                ((phaseProgramOverheadFor nm W rest : ℝ)
                  + (phaseProductCount rest : ℝ) * R)) := by
              exact add_le_add hx (add_le_add hz ht)
            _ =
              (2 : ℝ) * (negateWidthBoundFor nm W : ℝ)
                + (phaseProgramOverheadFor nm W rest : ℝ)
                + (phaseProductCount rest : ℝ) * R := by
              ring
      | negate i =>
          have ht := ih n
          have hx :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.Negate (P := P) W (st.xslot i))) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.Negate (P := P) W (st.xslot i)))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_negate, negateGateBoundFor_eq, hxw i])
          have hz :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec (PhaseLoweringPlan.Negate (P := P) W (st.zslot i))) : ℝ)
                ≤ (negateWidthBoundFor nm W : ℝ) := by
            exact_mod_cast
              (show LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec (PhaseLoweringPlan.Negate (P := P) W (st.zslot i)))
                  ≤ negateWidthBoundFor nm W
                from by rw [lgc_negate, negateGateBoundFor_eq, hzw i])
          simp only [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToSignedGateAux,
            phaseProgramOverheadFor_cons,
            phaseProductCount,
            phaseArithmeticOpCostFor,
            Nat.cast_add,
            Nat.cast_mul
          ]
          erw [lgc_seq, lgc_seq]
          push_cast
          calc
            (COST PhaseLoweringPlan.Negate W (st.xslot i) : ℝ)
                +
              ((COST PhaseLoweringPlan.Negate W (st.zslot i) : ℝ)
                +
                (COST
                  planCompileAnnotatedOpsToSignedGateAux
                    W φ coeff st recurse
                    (annotatePhaseTermsAux k n rest) : ℝ))
              ≤
              (negateWidthBoundFor nm W : ℝ)
                +
              ((negateWidthBoundFor nm W : ℝ)
                +
                ((phaseProgramOverheadFor nm W rest : ℝ)
                  + (phaseProductCount rest : ℝ) * R)) := by
              exact add_le_add hx (add_le_add hz ht)
            _ =
              (2 : ℝ) * (negateWidthBoundFor nm W : ℝ)
                + (phaseProgramOverheadFor nm W rest : ℝ)
                + (phaseProductCount rest : ℝ) * R := by
              ring
      | addScaled dst src negSrc sh =>
          have ht := ih n

          have hxNat :=
            lgc_addScaled_le nm
              (P := P)
              W
              (st.xslot dst)
              (st.xslot src)
              negSrc sh

          have hzNat :=
            lgc_addScaled_le nm
              (P := P)
              W
              (st.zslot dst)
              (st.zslot src)
              negSrc sh

          have hx :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec
                    (PhaseLoweringPlan.AddScaled
                      (P := P)
                      W
                      (st.xslot dst)
                      (st.xslot src)
                      negSrc sh)) : ℝ)
                ≤
              (rippleAdderGateBound W : ℝ) := by
            exact_mod_cast
              (show
                LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec
                      (PhaseLoweringPlan.AddScaled
                        (P := P)
                        W
                        (st.xslot dst)
                        (st.xslot src)
                        negSrc sh))
                  ≤ rippleAdderGateBound W
                from by
                  simpa [hxw dst] using hxNat)

          have hz :
              (LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec
                    (PhaseLoweringPlan.AddScaled
                      (P := P)
                      W
                      (st.zslot dst)
                      (st.zslot src)
                      negSrc sh)) : ℝ)
                ≤
              (rippleAdderGateBound W : ℝ) := by
            exact_mod_cast
              (show
                LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec
                      (PhaseLoweringPlan.AddScaled
                        (P := P)
                        W
                        (st.zslot dst)
                        (st.zslot src)
                        negSrc sh))
                  ≤ rippleAdderGateBound W
                from by
                  simpa [hzw dst] using hzNat)

          simp only [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToSignedGateAux,
            phaseProgramOverheadFor_cons,
            phaseProductCount,
            phaseArithmeticOpCostFor,
            Nat.cast_add,
            Nat.cast_mul
          ]
          erw [lgc_seq, lgc_seq]
          push_cast
          calc
            (COST PhaseLoweringPlan.AddScaled
                W (st.xslot dst) (st.xslot src) negSrc sh : ℝ)
                +
              ((COST PhaseLoweringPlan.AddScaled
                  W (st.zslot dst) (st.zslot src) negSrc sh : ℝ)
                +
                (COST
                  planCompileAnnotatedOpsToSignedGateAux
                    W φ coeff st recurse
                    (annotatePhaseTermsAux k n rest) : ℝ))
              ≤
              (rippleAdderGateBound W : ℝ)
                +
              ((rippleAdderGateBound W : ℝ)
                +
                ((phaseProgramOverheadFor nm W rest : ℝ)
                  + (phaseProductCount rest : ℝ) * R)) := by
              exact add_le_add hx (add_le_add hz ht)

            _ =
              (2 : ℝ) * (rippleAdderGateBound W : ℝ)
                + (phaseProgramOverheadFor nm W rest : ℝ)
                + (phaseProductCount rest : ℝ) * R := by
              ring
      | phaseProduct i =>
              classical

  let bodyCost : List (AnnotatedOp k) → ℕ :=
    fun annotatedOps =>
      LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAux (hk := hk)
            W φ coeff st recurse annotatedOps))

  change
    (bodyCost
        (annotatePhaseTermsAux
          k n (valid_ops.phaseProduct i :: rest)) : ℝ)
      ≤
    (phaseProgramOverheadFor nm
        W (valid_ops.phaseProduct i :: rest) : ℝ)
      +
    (phaseProductCount
        (valid_ops.phaseProduct i :: rest) : ℝ) * R

  by_cases hn : n < q k

  · let childCost : ℕ :=
      LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (recurse i
            (φ * coeff ⟨n, hn⟩)))

    have hann :
        annotatePhaseTermsAux
            k n (valid_ops.phaseProduct i :: rest)
          =
        ⟨valid_ops.phaseProduct i, some ⟨n, hn⟩⟩
          ::
        annotatePhaseTermsAux k (n + 1) rest := by
      simp [annotatePhaseTermsAux, hn]

    have hcost :
        bodyCost
            (⟨valid_ops.phaseProduct i, some ⟨n, hn⟩⟩
              ::
            annotatePhaseTermsAux k (n + 1) rest)
          =
        childCost
          +
        bodyCost
          (annotatePhaseTermsAux k (n + 1) rest) := by
      rfl

    have hc :
        (childCost : ℝ) ≤ R := by
      dsimp [childCost]
      exact
        hchild
          (φ * coeff ⟨n, hn⟩)
          i

    have ht :
        (bodyCost
            (annotatePhaseTermsAux
              k (n + 1) rest) : ℝ)
          ≤
        (phaseProgramOverheadFor nm W rest : ℝ)
          +
        (phaseProductCount rest : ℝ) * R := by
      simpa [bodyCost] using ih (n + 1)

    calc
      (bodyCost
          (annotatePhaseTermsAux
            k n (valid_ops.phaseProduct i :: rest)) : ℝ)
          =
        (bodyCost
          (⟨valid_ops.phaseProduct i, some ⟨n, hn⟩⟩
            ::
          annotatePhaseTermsAux k (n + 1) rest) : ℝ) := by
            rw [hann]

      _ =
        (childCost : ℝ)
          +
        (bodyCost
          (annotatePhaseTermsAux k (n + 1) rest) : ℝ) := by
            rw [hcost, Nat.cast_add]

      _ ≤
        R +
          ((phaseProgramOverheadFor nm W rest : ℝ)
            +
          (phaseProductCount rest : ℝ) * R) :=
        add_le_add hc ht

      _ =
        (phaseProgramOverheadFor nm W rest : ℝ)
          +
        ((phaseProductCount rest : ℝ) + 1) * R := by
          ring

      _ =
        (phaseProgramOverheadFor nm
            W (valid_ops.phaseProduct i :: rest) : ℝ)
          +
        (phaseProductCount
            (valid_ops.phaseProduct i :: rest) : ℝ) * R := by
          simp only [
            phaseProgramOverheadFor_cons,
            phaseArithmeticOpCostFor,
            phaseProductCount,
            Nat.zero_add,
            Nat.cast_add,
            Nat.cast_one
          ]

  · have hann :
        annotatePhaseTermsAux
            k n (valid_ops.phaseProduct i :: rest)
          =
        ⟨valid_ops.phaseProduct i, none⟩
          ::
        annotatePhaseTermsAux k (n + 1) rest := by
      simp [annotatePhaseTermsAux, hn]

    have hcost :
        bodyCost
            (⟨valid_ops.phaseProduct i, none⟩
              ::
            annotatePhaseTermsAux k (n + 1) rest)
          =
        bodyCost
          (annotatePhaseTermsAux k (n + 1) rest) := by
      rfl

    have ht :
        (bodyCost
            (annotatePhaseTermsAux
              k (n + 1) rest) : ℝ)
          ≤
        (phaseProgramOverheadFor nm W rest : ℝ)
          +
        (phaseProductCount rest : ℝ) * R := by
      simpa [bodyCost] using ih (n + 1)

    have hcountMono :
        (phaseProductCount rest : ℝ) * R
          ≤
        ((phaseProductCount rest : ℝ) + 1) * R := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · exact hR

    calc
      (bodyCost
          (annotatePhaseTermsAux
            k n (valid_ops.phaseProduct i :: rest)) : ℝ)
          =
        (bodyCost
          (⟨valid_ops.phaseProduct i, none⟩
            ::
          annotatePhaseTermsAux k (n + 1) rest) : ℝ) := by
            rw [hann]

      _ =
        (bodyCost
          (annotatePhaseTermsAux k (n + 1) rest) : ℝ) := by
            rw [hcost]

      _ ≤
        (phaseProgramOverheadFor nm W rest : ℝ)
          +
        (phaseProductCount rest : ℝ) * R :=
        ht

      _ ≤
        (phaseProgramOverheadFor nm W rest : ℝ)
          +
        ((phaseProductCount rest : ℝ) + 1) * R := by
        simp[hcountMono]

      _ =
        (phaseProgramOverheadFor nm
            W (valid_ops.phaseProduct i :: rest) : ℝ)
          +
        (phaseProductCount
            (valid_ops.phaseProduct i :: rest) : ℝ) * R := by
          simp only [
            phaseProgramOverheadFor_cons,
            phaseArithmeticOpCostFor,
            phaseProductCount,
            Nat.zero_add,
            Nat.cast_add,
            Nat.cast_one
          ]

end OneLevelCost

/-! ---------------------------------------------------------
    Signed PhaseProduct recurrence setup

This section lifts the one-node gate-count facts into the natural-number
recurrence for recursively lowered signed PhaseProduct gates, then proves the
finite bounded-input base needed by strong induction.
--------------------------------------------------------- -/

section SignedRecurrence

-- The constant-policy table is spelled out at every plan-builder application
-- below, so the terms this proof manipulates are larger than they were when
-- the table was a plan parameter.
set_option maxHeartbeats 4000000 in

/-- The per-operation overhead is monotone in the common working width. -/
lemma phaseArithmeticOpCostFor_mono
    {k : ℕ}
    {W₁ W₂ : ℕ}
    (hW : W₁ ≤ W₂)
    (op : valid_ops k) :
    phaseArithmeticOpCostFor nm W₁ op ≤
      phaseArithmeticOpCostFor nm W₂ op := by
  cases nm <;> cases op <;>
    simp [phaseArithmeticOpCostFor, negateWidthBoundFor, rippleAdderGateBound] <;>
    omega


/-- The nonrecursive overhead of a fixed program is monotone in width. -/
lemma phaseProgramOverheadFor_mono
    {k : ℕ}
    (ops : Prog k)
    {W₁ W₂ : ℕ}
    (hW : W₁ ≤ W₂) :
    phaseProgramOverheadFor nm W₁ ops ≤
      phaseProgramOverheadFor nm W₂ ops := by
  induction ops with
  | nil =>
      simp [phaseProgramOverheadFor]

  | cons op rest ih =>
      have hop :
          phaseArithmeticOpCostFor nm W₁ op ≤
            phaseArithmeticOpCostFor nm W₂ op :=
        phaseArithmeticOpCostFor_mono nm hW op

      simpa [phaseProgramOverheadFor] using
        Nat.add_le_add hop ih


end SignedRecurrence

/-! ---------------------------------------------------------
    Exponent arithmetic

This section contains the real-analysis facts about the comparison exponent
`log_k (2k - 1)` used when solving the PhaseProduct recurrence.
--------------------------------------------------------- -/

section ExponentArithmetic

/-- Since `2k - 1 > k` for `k > 1`, the paper's exponent is greater than one. -/
lemma one_lt_phaseProductExponent
    (k : ℕ)
    (hk : 1 < k) :
    1 < phaseProductExponent k := by
  have hkR : 1 < (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := lt_trans zero_lt_one hkR
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos hkR
  have hkqNat : k < q k  := by
    unfold q
    omega
  have hkq : (k : ℝ) < (q k  : ℝ) := by exact_mod_cast hkqNat
  have hloglt : Real.log (k : ℝ) < Real.log (q k  : ℝ) :=
    Real.log_lt_log hkpos hkq
  unfold phaseProductExponent
  rw [lt_div_iff₀ hlogpos]
  simpa using hloglt

/--
The exponent was chosen so that one level's branching factor is exactly the
corresponding power of the shrink factor:

  k ^ log_k(2k - 1) = 2k - 1.
-/
lemma rpow_phaseProductExponent_eq_q
    (k : ℕ)
    (hk : 1 < k) :
    Real.rpow (k : ℝ) (phaseProductExponent k) = (q k : ℝ) := by
  have hkR : 1 < (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := lt_trans zero_lt_one hkR
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos hkR
  have hqposNat : 0 < q k  := by
    unfold q
    omega
  have hqpos : 0 < (q k  : ℝ) := by exact_mod_cast hqposNat
  unfold phaseProductExponent
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hkpos]
  have hmul :
      Real.log (k : ℝ) * (Real.log (q k  : ℝ) / Real.log (k : ℝ))
        = Real.log (q k : ℝ) := by
    field_simp [hlogpos.ne']
  rw [hmul, Real.exp_log hqpos]


end ExponentArithmetic

/-! ---------------------------------------------------------
    Unsigned and generated-program bounds

This section turns the balanced signed bound into a bound for operands of any
widths and proves the program width hypotheses `Policy.lean` consumes.
--------------------------------------------------------- -/

section UnsignedReductionLemmas


/-- Supplies the balanced child-width shrinkage hypothesis for an arbitrary fixed program. -/
lemma prog_balanced_nextSignedWidth
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k) :
    ∃ c : ℕ, ∀ x z : ExtReg,
      ExtReg.width x = ExtReg.width z →
      nextSignedWidth x z ops
        ≤
      (ExtReg.width x + k - 1) / k + c := by
  let hk0 : 0 < k := by omega
  let c : ℕ := phaseProgramWidthGrowth ops + 1

  refine ⟨c + (k - 1), ?_⟩
  intro x z hbalanced

  let n := ExtReg.width x

  have hsize :
      phaseInputSize x z = n := by
    simp [phaseInputSize, n, hbalanced]

  have hlimb :
      phaseLimbWidth x z k = n / k := by
    simp [phaseLimbWidth, n, hbalanced]

  have htop :
      nextSignedWidth x z ops
        ≤
      phaseInputSize x z
        - (k - 1) * phaseLimbWidth x z k
        + c := by
    simpa [c] using
      nextSignedWidth_le_topHeavy_add_growth
        hk0 ops x z

  have hceil :
      n - (k - 1) * (n / k)
        ≤
      (n + k - 1) / k + (k - 1) := by
    let d := n / k

    have hdiv :
        k * d ≤ n := by
      simpa [d] using Nat.mul_div_le n k

    have hrem :
        n % k = n - k * d := by
      simpa [d] using
        (Nat.mod_eq_sub_mul_div :
          n % k = n - k * (n / k))

    have hsplit :
        n - (k - 1) * d = n % k + d := by
      simp[hrem]
      simp[Nat.sub_mul];
      have hd_le_kd : d ≤ k * d := by
        nlinarith [hk0, Nat.zero_le d]
      rw [Nat.sub_sub_right n hd_le_kd]
      rw [Nat.sub_add_comm hdiv]


    have hmod :
        n % k ≤ k - 1 := by
      have hlt := Nat.mod_lt n hk0
      omega

    have hdceil :
        d ≤ (n + k - 1) / k := by
      apply Nat.div_le_div_right
      omega

    rw [show n / k = d by rfl, hsplit]
    omega

  calc
    nextSignedWidth x z ops
        ≤
      phaseInputSize x z
        - (k - 1) * phaseLimbWidth x z k
        + c :=
      htop
    _ =
      n - (k - 1) * (n / k) + c := by
      rw [hsize, hlimb]
    _ ≤
      (n + k - 1) / k + (c + (k - 1)) := by
      omega


/-- Supplies the small-operand nonrecursion hypothesis for an arbitrary fixed program. -/
lemma prog_no_recurse_implies_small_operand
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k) :
    ∃ d : ℕ, ∀ x z : ExtReg,
      (¬ nextSignedWidth x z ops < phaseInputSize x z) →
      min (ExtReg.width x) (ExtReg.width z) ≤ d := by
  let hk0 : 0 < k := by omega
  let c : ℕ := phaseProgramWidthGrowth ops + 1

  refine ⟨k * c + k, ?_⟩
  intro x z hnot

  let n := phaseInputSize x z
  let m := min (ExtReg.width x) (ExtReg.width z)
  let W := phaseLimbWidth x z k

  have hn_le_next :
      n ≤ nextSignedWidth x z ops := by
    exact Nat.le_of_not_gt hnot

  have hnext :
      nextSignedWidth x z ops
        ≤ n - (k - 1) * W + c := by
    simpa [n, W, c] using
      nextSignedWidth_le_topHeavy_add_growth
        hk0 ops x z

  have hn_le :
      n ≤ n - (k - 1) * W + c :=
    hn_le_next.trans hnext

  have hW :
      W = m / k := by
    unfold W m phaseLimbWidth
    by_cases hxz : ExtReg.width x ≤ ExtReg.width z
    · have hdiv :
          ExtReg.width x / k ≤ ExtReg.width z / k :=
        Nat.div_le_div_right hxz
      simp [Nat.min_eq_left hxz, Nat.min_eq_left hdiv]
    · have hzx :
          ExtReg.width z ≤ ExtReg.width x :=
        le_of_not_ge hxz
      have hdiv :
          ExtReg.width z / k ≤ ExtReg.width x / k :=
        Nat.div_le_div_right hzx
      simp [Nat.min_eq_right hzx, Nat.min_eq_right hdiv]

  by_cases hremove : (k - 1) * W ≤ n
  · have hremove_le_c :
        (k - 1) * W ≤ c := by
      omega

    have hW_le_c : W ≤ c := by
      have hkpred : 1 ≤ k - 1 := by omega
      nlinarith [hremove_le_c, hkpred, Nat.zero_le W]

    have hmod :
        m % k ≤ k - 1 := by
      have hlt := Nat.mod_lt m hk0
      omega

    have hsplit :
        m = k * (m / k) + m % k := by
      simpa [Nat.add_comm] using
        (Nat.mod_add_div m k).symm

    change m ≤ k * c + k
    rw [hW] at hW_le_c

    calc
      m = k * (m / k) + m % k := hsplit
      _ ≤ k * c + (k - 1) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left k hW_le_c)
          hmod
      _ ≤ k * c + k := by omega

  · have hn_le_c : n ≤ c := by
      omega

    have hm_le_n : m ≤ n := by
      simp [m, n, phaseInputSize]

    change m ≤ k * c + k
    exact hm_le_n.trans
      (hn_le_c.trans (by
        nlinarith [Nat.zero_le k, Nat.zero_le c]))


end UnsignedReductionLemmas

/-! ---------------------------------------------------------
    Controlled PhaseProduct

This namespace contains the comparison between controlled and uncontrolled
signed PhaseProduct lowering.  The main controlled asymptotic theorem is kept in
`PhaseProduct.Main`; this file proves the reusable five-times-cost lemmas.
--------------------------------------------------------- -/

namespace CPhaseProductReduction

lemma lgc_cbody_le_five
    {k : ℕ}
    {hk : 1 < k}
    (W : ℕ)
    (ctrl : ℕ)
    (st : LayoutState k)
    (coeff : Fin (q k) → ℚ)
    (φ : Angle)
    (recurseC :
      ∀ (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P W
          (Gate.CSignedPhaseProd
            ctrl theta
            (st.xslot i)
            (st.zslot i)))
    (recurseS :
      ∀ (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P W
          (Gate.SignedPhaseProd
            theta
            (st.xslot i)
            (st.zslot i)))
    (hchild :
      ∀ (i : Fin k) (theta : Angle),
        LowGate.gateCount (shorGateCostModelFor nm)
            (lowerGateRec (recurseC i theta))
          ≤
        5 *
          LowGate.gateCount (shorGateCostModelFor nm)
            (lowerGateRec (recurseS i theta)))
    (n : ℕ)
    (l : List (valid_ops k)) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileAnnotatedOpsToCSignedGateAux
            (P := P) (hk := hk)
            W ctrl φ coeff st recurseC
            (annotatePhaseTermsAux k n l)))
      ≤
    5 *
      LowGate.gateCount (shorGateCostModelFor nm)
        (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAux
            (P := P) (hk := hk)
            W φ coeff st recurseS
            (annotatePhaseTermsAux k n l))) := by
  induction l generalizing n with
  | nil =>
      simp [
        annotatePhaseTermsAux,
        planCompileAnnotatedOpsToCSignedGateAux,
        planCompileAnnotatedOpsToSignedGateAux
      ]
      -- Both plans are `PhaseLoweringPlan.id`, at gate indices that only unfold to
      -- `Gate.id` at default transparency.
      erw [lgc_id]

  | cons op rest ih =>
      cases op with

      | shiftL i m =>
          have ht := ih n

          simp [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToCSignedGateAux,
            planCompileAnnotatedOpsToSignedGateAux,
            lowerGateRec,
            LowGate.gateCount
          ] at ht ⊢

          omega

      | shiftR i m =>
          have ht := ih n

          simp [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToCSignedGateAux,
            planCompileAnnotatedOpsToSignedGateAux,
            lowerGateRec,
            LowGate.gateCount
          ] at ht ⊢

          omega

      | negate i =>
          have ht := ih n

          simp [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToCSignedGateAux,
            planCompileAnnotatedOpsToSignedGateAux,
            lowerGateRec,
            LowGate.gateCount
          ] at ht ⊢

          omega

      | addScaled dst src negSrc shift =>
          have ht := ih n

          simp [
            annotatePhaseTermsAux,
            planCompileAnnotatedOpsToCSignedGateAux,
            planCompileAnnotatedOpsToSignedGateAux,
            lowerGateRec,
            LowGate.gateCount
          ] at ht ⊢

          omega

      | phaseProduct i =>
          classical

          by_cases hn : n < q k

          · have hc :=
              hchild i
                (φ *
                  coeff ⟨n, hn⟩)

            have ht :=
              ih (n + 1)

            have hann :
                annotatePhaseTermsAux
                    k n
                    (valid_ops.phaseProduct i :: rest)
                  =
                ⟨valid_ops.phaseProduct i,
                  some ⟨n, hn⟩⟩
                  ::
                annotatePhaseTermsAux
                  k (n + 1) rest := by
              simp [annotatePhaseTermsAux, hn]

            rw [hann]

            change
              LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec
                      (recurseC i
                        (φ *
                          coeff ⟨n, hn⟩)))
                +
              LowGate.gateCount (shorGateCostModelFor nm)
                    (lowerGateRec
                      (planCompileAnnotatedOpsToCSignedGateAux
                        W ctrl φ coeff st recurseC
                        (annotatePhaseTermsAux
                          k (n + 1) rest)))
              ≤
              5 *
                (LowGate.gateCount (shorGateCostModelFor nm)
                      (lowerGateRec
                        (recurseS i
                          (φ *
                            coeff ⟨n, hn⟩)))
                  +
                LowGate.gateCount (shorGateCostModelFor nm)
                      (lowerGateRec
                        (planCompileAnnotatedOpsToSignedGateAux
                          W φ coeff st recurseS
                          (annotatePhaseTermsAux
                            k (n + 1) rest))))

            omega

          · have ht :=
              ih (n + 1)

            have hann :
                annotatePhaseTermsAux
                    k n
                    (valid_ops.phaseProduct i :: rest)
                  =
                ⟨valid_ops.phaseProduct i, none⟩
                  ::
                annotatePhaseTermsAux
                  k (n + 1) rest := by
              simp [annotatePhaseTermsAux, hn]

            rw [hann]

            change
              LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec
                    (planCompileAnnotatedOpsToCSignedGateAux
                      W ctrl φ coeff st recurseC
                      (annotatePhaseTermsAux
                        k (n + 1) rest)))
                ≤
              5 *
                LowGate.gateCount (shorGateCostModelFor nm)
                  (lowerGateRec
                    (planCompileAnnotatedOpsToSignedGateAux
                      W φ coeff st recurseS
                      (annotatePhaseTermsAux
                        k (n + 1) rest)))

            exact ht


end CPhaseProductReduction

end Shor.BoundModel
