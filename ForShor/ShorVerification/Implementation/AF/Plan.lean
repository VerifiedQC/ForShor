import ForShor.ShorVerification.Implementation.AF.Body

/-!
# Ancilla-free phase products: plans (D11, D12)

`AF.opsPlan` is the lowering plan of an op list: `CNOT`/`Toffoli` arms for the adders, the naive
base (one `CPhase`, or one `CCPhase` controlled) for every tap, and a caller-supplied plan for every
child. A child's plan is requested only with a proof that the child is narrower than `bound`
(otherwise it keeps the naive base), which is what lets the dispatcher recurse through it.

`AF.signedPlanOf` is the dispatcher, the same shape as `Policy.signedPlanOf`: the lookup result `o`
is passed in, so its equation lemmas reduce by `cases o`. Where the policy chooses `T` and
`AF.shaveable T` holds, the product is lowered by the plan of its shaved body (`signedBy`), with
every child planned by the dispatcher again; otherwise by the naive leaf. Every plan it produces
touches only the operands' active qubits (and the control): the reserve need is `(0, 0)`.

On a shaveable node every child is strictly narrower than the node (limb pairs, top-limb pairs and
residues all are), so the narrowness fallback of `opsPlan` is never taken there.
-/

namespace Shor
namespace AF

open Operations

/-- The plan of one op. -/
def opPlan (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))) :
    (o : Op) → PhaseLoweringPlan P n o.gate
  | .cnot c t => PhaseLoweringPlan.CNOT n c t
  | .tof a b t => PhaseLoweringPlan.Toffoli n a b t
  | .tap θ a b => PhaseLoweringPlan.signedBase θ (bitReg a) (bitReg b)
  | .ctap θ c a b => PhaseLoweringPlan.cSignedBase c θ (bitReg a) (bitReg b)
  | .child l θ X Z =>
      if h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound then rec l θ X Z h
      else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
  | .cchild l c θ X Z =>
      if h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound then crec l c θ X Z h
      else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)

/-- The plan of an op list. -/
def opsPlan (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))) :
    (ops : List Op) → PhaseLoweringPlan P n (opsGate ops)
  | [] => PhaseLoweringPlan.id n
  | o :: os => PhaseLoweringPlan.seq (opPlan P n bound rec crec o) (opsPlan P n bound rec crec os)

/-- The ancilla-free dispatcher, with the lookup result `o` passed in. -/
def signedPlanOf (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | none, _ => PhaseLoweringPlan.signedBase phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.signedBy phi x z (body T phi x z)
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _hlt => signedPlanOf P θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (bodyOps T phi x z))
      else PhaseLoweringPlan.signedBase phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The controlled ancilla-free dispatcher. -/
def cSignedPlanOf (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) :
    ∀ (o : Option ToomCookTable), P.choose (phaseInputSize x z) = o →
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | none, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | some T, _ =>
      if shaveable T x.width z.width then
        PhaseLoweringPlan.cSignedBy ctrl phi x z (cBody T ctrl phi x z)
          (opsPlan P n (phaseInputSize x z)
            (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
            (fun _l c θ X Z _hlt => cSignedPlanOf P c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
            (cBodyOps T ctrl phi x z))
      else PhaseLoweringPlan.cSignedBase ctrl phi x z
termination_by phaseInputSize x z
decreasing_by exact _hlt

/-- The ancilla-free plan of a signed phase product under a policy. -/
def signedPlan (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  signedPlanOf P phi x z (phaseInputSize x z) _ rfl

/-- The ancilla-free plan of a controlled signed phase product under a policy. -/
def cSignedPlan (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  cSignedPlanOf P ctrl phi x z (phaseInputSize x z) _ rfl

/-- The root of the ancilla-free plan at operand widths `wx`, `wz` is a shaved node (not the naive
leaf). Reads widths and table rows only; the non-vacuity claim `lem:shaves2048` is
`shavedAt P 2048 2048 = true` for a shipped policy. -/
def shavedAt (P : ShorLoweringPolicy) (wx wz : ℕ) : Bool :=
  match P.choose (max wx wz) with
  | none => false
  | some T => shaveable T wx wz

end AF
end Shor
