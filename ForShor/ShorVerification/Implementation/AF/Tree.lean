import ForShor.ShorVerification.Implementation.AF.Plan

/-!
# Ancilla-free phase products: trees (D14, J2a)

A `ShorLoweringTree` lowered with every node shaved: a node `(band, arity, children)` whose band's
table `T` has `arity = q T.k` children and is `AF.shaveable` at the call's widths lowers by
`signedBy` with the shaved body of `T`, and the child of point `l` is planned by `children l`; a
`leaf` (and a node that does not fit) is the naive leaf; `bands` is the policy's own ancilla-free
dispatcher. Every plan touches only the operands (need `(0, 0)`), so a pure-shave tree needs no
reserve threading. Mixed grow/shave trees (J2b) are a later option.
-/

namespace Shor
namespace AF

open Operations

/-- The all-shave plan of a tree. -/
def treeSignedPlanOf (P : ShorLoweringPolicy) :
    ShorLoweringTree → (phi : Angle) → (x z : ExtReg) → (n : ℕ) →
      PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.signedBase phi x z
  | .bands, phi, x, z, n => signedPlanOf P phi x z n _ rfl
  | .node band arity children, phi, x, z, n =>
      match P.tableAt band with
      | none => PhaseLoweringPlan.signedBase phi x z
      | some T =>
          if arity = q T.k ∧ shaveable T x.width z.width = true then
            PhaseLoweringPlan.signedBy phi x z (body T phi x z)
              (opsPlan P n (phaseInputSize x z)
                (fun l θ X Z _ =>
                  if hl : l < arity then
                    treeSignedPlanOf P (children ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
                  else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (fun _l c θ X Z _ =>
                  PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (bodyOps T phi x z))
          else PhaseLoweringPlan.signedBase phi x z

/-- The controlled all-shave plan of a tree. -/
def treeCSignedPlanOf (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ShorLoweringTree → (phi : Angle) → (x z : ExtReg) → (n : ℕ) →
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | .bands, phi, x, z, n => cSignedPlanOf P ctrl phi x z n _ rfl
  | .node band arity children, phi, x, z, n =>
      match P.tableAt band with
      | none => PhaseLoweringPlan.cSignedBase ctrl phi x z
      | some T =>
          if arity = q T.k ∧ shaveable T x.width z.width = true then
            PhaseLoweringPlan.cSignedBy ctrl phi x z (cBody T ctrl phi x z)
              (opsPlan P n (phaseInputSize x z)
                (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (fun l c θ X Z _ =>
                  if hl : l < arity then
                    treeCSignedPlanOf P c (children ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
                  else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (cBodyOps T ctrl phi x z))
          else PhaseLoweringPlan.cSignedBase ctrl phi x z

/-- The all-shave plan of a tree at a call site. -/
def treeSignedPlan (P : ShorLoweringPolicy) (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  treeSignedPlanOf P t phi x z (phaseInputSize x z)

/-- The controlled all-shave plan of a tree at a call site. -/
def treeCSignedPlan (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) : PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  treeCSignedPlanOf P ctrl t phi x z (phaseInputSize x z)

end AF
end Shor
