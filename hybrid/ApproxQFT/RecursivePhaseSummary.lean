import ApproxQFT.Proofs.SignedLeaf
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Policy

namespace ArithmeticAQFT

open Shor Operations

/-- Gate-vector price and compact literal phase multiplicities at unit angle. -/
structure SignedPhaseSummary where
  resources : GateResources
  frequency : PhaseFrequency

namespace SignedPhaseSummary

def priced (r : GateResources) : SignedPhaseSummary := ⟨r, ∅⟩

def seq (s t : SignedPhaseSummary) : SignedPhaseSummary :=
  ⟨s.resources.seq t.resources, t.frequency.union s.frequency⟩

def scale (q : Angle) (s : SignedPhaseSummary) : SignedPhaseSummary :=
  ⟨s.resources, s.frequency.push q⟩

def leaf (c : Bool) (a b : ℕ) : SignedPhaseSummary :=
  ⟨signedLeafResources c a b, signedLeafFrequency c 1 a b false⟩

def negationPrice (m : NegationMethod) (w : ℕ) : GateResources :=
  match m with
  | .oneQubit => { x := negateXGates w, cnot := negateCnotGates w,
                   toffoli := negateToffoliGates w, cleanAnc := 1 }
  | .scratch =>
    let a := cuccaroModAddResources w
    { a with x := w + a.x + 2, cleanAnc := w + a.cleanAnc }

/-- Each arithmetic operation acts on both operands. Term indices select Cramer
coefficients while slot indices select the callback's equal-width layouts. -/
def body {k : ℕ} (m : NegationMethod) (w : ℕ) (coeff : Fin (q k) → ℚ)
    (child : SignedPhaseSummary) : List (AnnotatedOp k) → SignedPhaseSummary
  | [] => priced {}
  | ⟨op, term⟩ :: ops =>
    let tail := body m w coeff child ops
    match op with
    | .shiftL .. | .shiftR .. => tail
    | .negate _ =>
      let s := priced (negationPrice m w)
      s.seq (s.seq tail)
    | .addScaled _ _ _ sh =>
      let s := priced (cuccaroModAddResources (shiftedAddWidth w sh))
      s.seq (s.seq tail)
    | .phaseProduct _ =>
      match term with
      | some l => (child.scale (coeff l)).seq tail
      | none => tail

def growth (k limb w a b : ℕ) := (w - (a - (k-1)*limb)) + (w - (b - (k-1)*limb))

def node (m : NegationMethod) (T : ToomCookTable) (a b w : ℕ)
    (child : SignedPhaseSummary) : SignedPhaseSummary :=
  let limb := min (a / T.k) (b / T.k)
  let ends := priced { cnot := growth T.k limb w a b }
  let coeff := cramerCoeffFromPtsWidth T.k limb T.pts T.hpts
  ends.seq ((body m w coeff child (annotatePhaseTermsAux T.k 0 T.ops)).seq ends)

end SignedPhaseSummary

/-- The next width is strictly smaller at each recursive node. All occurrences
in that node share one computed, normalized child. -/
def canonicalPhaseSummary (P : ShorLoweringPolicy) (controlled : Bool)
    (a b : ℕ) : SignedPhaseSummary :=
  match P.choose (max a b) with
  | none => .leaf controlled a b
  | some T =>
    let w := RecursivePhaseWorkspace.nextWidthBy P.widthRule T.ops a b
    if _h : w < max a b then
      let child := canonicalPhaseSummary P controlled w w
      .node P.negation T a b w child
    else .leaf controlled a b
termination_by max a b
decreasing_by simpa only [Nat.max_self] using _h

end ArithmeticAQFT
