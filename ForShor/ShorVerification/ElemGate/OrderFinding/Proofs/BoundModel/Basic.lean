import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel
import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.BoundModel.Model

/-!
# Phase-product gate count: the recursion data

The objects the gate-count proof is phrased in: the balanced-input bound the
recursion is solved for, the per-node arithmetic cost and width growth of a
table's program, and width-bookkeeping predicates, under the bound model.
-/

namespace Shor.BoundModel
open Operations

/-! ## Negation methods: the cost model and the width bound -/

/-- The bound `negateGateBoundFor nm` as a function of the width alone. -/
def negateWidthBoundFor : NegationMethod → ℕ → ℕ
  | .oneQubit, W => 34 * W + 1
  | .scratch, W => W + rippleAdderGateBound W

theorem negateGateBoundFor_eq (nm : NegationMethod) (r : ExtReg) :
    negateGateBoundFor nm r = negateWidthBoundFor nm (ExtReg.width r) := by
  cases nm <;> rfl


@[simp] theorem shorGateCostModelFor_oneQubit : shorGateCostModelFor .oneQubit = shorGateCostModel := rfl


/-! ## The comparison rates -/

/-- The Toom-Cook phase-product exponent `log_k (2k - 1)`. -/
noncomputable def phaseProductExponent (k : ℕ) : ℝ := Real.log (q k : ℝ) / Real.log (k : ℝ)


/-- The comparison function with its input clamped to at least one, so small
widths do not create degenerate powers. -/
noncomputable def phaseProductSafeRate (k n : ℕ) : ℝ :=
  Real.rpow (((max 1 n : ℕ) : ℝ)) (phaseProductExponent k)

/-! ## The signed recursion -/

section SignedPhaseProductRecurrence

/-- Gate count of the lowered signed phase product for a fixed table, under a negation method. -/
noncomputable def signedPhaseProductGateCountFor (nm : NegationMethod)
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (φ : Angle) (x z : ExtReg) : ℕ :=
  LowGate.gateCount (shorGateCostModelFor nm)
    (lowerSignedPhaseProd k hk φ x z ops pts hpts)

/-- Gate count of the lowered controlled signed phase product for a fixed table, under a negation method. -/
noncomputable def cSignedPhaseProductGateCountFor (nm : NegationMethod)
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (ctrl : ℕ) (φ : Angle) (x z : ExtReg) : ℕ :=
  LowGate.gateCount (shorGateCostModelFor nm)
    (lowerCSignedPhaseProd k hk ctrl φ x z ops pts hpts)


/-- Nonrecursive arithmetic cost of one body operation at common working width `W`, under a negation
method (a negation is charged twice, as the phase product negates both an `x` and a `z` slot). -/
def phaseArithmeticOpCostFor (nm : NegationMethod) {k : ℕ} (W : ℕ) : valid_ops k → ℕ
  | .shiftL _ _ => 2 * negateWidthBoundFor nm W
  | .shiftR _ _ => 2 * negateWidthBoundFor nm W
  | .negate _ => 2 * negateWidthBoundFor nm W
  | .addScaled _ _ _ _ => 2 * rippleAdderGateBound W
  | .phaseProduct _ => 0

/-- One body operation's nonrecursive cost has slope `phaseOpSlope nm` in the working width: `68` for
`oneQubit` (a negation or a shift is charged `2 (34 W + 1)`), `20` for `scratch` (`2 (W + 9 W + 2)`). -/
def phaseOpSlope : NegationMethod → ℕ
  | .oneQubit => 68
  | .scratch => 20

theorem phaseArithmeticOpCostFor_le (nm : NegationMethod) {k : ℕ} (W : ℕ) (op : valid_ops k) :
    phaseArithmeticOpCostFor nm W op ≤ phaseOpSlope nm * W + 4 := by
  cases nm <;> cases op <;>
    simp [phaseArithmeticOpCostFor, negateWidthBoundFor, phaseOpSlope, rippleAdderGateBound] <;> omega


/-- Total nonrecursive arithmetic overhead of one recursion node at common working width `W`, under a
negation method. -/
def phaseProgramOverheadFor (nm : NegationMethod) {k : ℕ} (W : ℕ) (ops : Prog k) : ℕ :=
  ops.foldr (fun op total => phaseArithmeticOpCostFor nm W op + total) 0


/-- Additive width growth one source operation requests. -/
def phaseOpWidthGrowth {k : ℕ} : valid_ops k → ℕ
  | .shiftL _ n => n
  | .shiftR _ _ => 0
  | .negate _ => 1
  | .addScaled _ _ _ shift => shift + 1
  | .phaseProduct _ => 0

/-- Total additive width growth a program requests. -/
def phaseProgramWidthGrowth {k : ℕ} : List (valid_ops k) → ℕ
  | [] => 0
  | op :: ops => phaseOpWidthGrowth op + phaseProgramWidthGrowth ops


end SignedPhaseProductRecurrence

/-! ## Width bookkeeping -/

section WidthBookkeeping

/-- Every `x`- and `z`-slot in a width state is bounded by `B`. -/
def WidthStateBounded {k : ℕ} (st : WidthState k) (B : ℕ) : Prop :=
  ∀ i : Fin k, st.xw i ≤ B ∧ st.zw i ≤ B

/-- Every recorded needed width in a completed scan is bounded by `B`. -/
def NeededWidthsBounded {k : ℕ} (need : NeededWidths k) (B : ℕ) : Prop :=
  ∀ i : Fin k, need.xneed i ≤ B ∧ need.zneed i ≤ B

end WidthBookkeeping

end Shor.BoundModel
