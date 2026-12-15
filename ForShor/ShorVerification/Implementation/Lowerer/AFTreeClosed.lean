import ForShor.ShorVerification.Implementation.AF.Proofs.Tree
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.Lowerer.Forest

/-!
# The closed all-shave tree and forest lowerers (P-AF4 promotion)

`PhaseProductLowerer.ofTreeShaved P t` and `ofForestShaved P f` are `ofTreeShavedOf` / `ofForestShavedOf`
(`Lowerer/AF.lean`) applied to the readiness proofs of package P-AF4 (`AF.treePlan_ready`, `AF.forestPlan_ready`,
`Implementation/AF/Proofs/Tree.lean`), for every policy, tree and forest. A separate leaf module (not an edit of
`AFClosed.lean`), so nothing that imports `AFClosed` is rebuilt. Corollaries as for `ofPolicyShaved`.
-/

namespace Shor

namespace PhaseProductLowerer

/-- **The all-shave tree lowerer** (need `(0, 0)`). -/
def ofTreeShaved (P : ShorLoweringPolicy) (t : ShorLoweringTree) : PhaseProductLowerer :=
  ofTreeShavedOf P t (AF.treePlan_ready P t).1 (AF.treePlan_ready P t).2

/-- **The all-shave forest lowerer** (need `(0, 0)`). -/
def ofForestShaved (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) : PhaseProductLowerer :=
  ofForestShavedOf P f (AF.forestPlan_ready P f).1 (AF.forestPlan_ready P f).2

@[simp] theorem ofTreeShaved_policy (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (ofTreeShaved P t).policy = P := rfl

@[simp] theorem ofForestShaved_policy (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    (ofForestShaved P f).policy = P := rfl

/-- The tree lowerer's facts (footprint; both walks at need `0`). -/
def ofTreeShavedFacts (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Facts (ofTreeShaved P t) where
  footprint := (AF.ofTreeShavedOf_facts P t _ _).1
  peak := ⟨fun _ _ => 0, (AF.ofTreeShavedOf_facts P t _ _).2.1, (AF.ofTreeShavedOf_facts P t _ _).2.2.1⟩

/-- The forest lowerer's facts. -/
def ofForestShavedFacts (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) : Facts (ofForestShaved P f) where
  footprint := (AF.ofForestShavedOf_facts P f _ _).1
  peak := ⟨fun _ _ => 0, (AF.ofForestShavedOf_facts P f _ _).2.1, (AF.ofForestShavedOf_facts P f _ _).2.2.1⟩

theorem ofTreeShaved_angleFree (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AngleFree (ofTreeShaved P t) :=
  (AF.ofTreeShavedOf_facts P t _ _).2.2.2

theorem ofForestShaved_angleFree (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    AngleFree (ofForestShaved P f) :=
  (AF.ofForestShavedOf_facts P f _ _).2.2.2

/-- The 2n count of the closed tree lowerer. -/
theorem ofTreeShaved_signedPhaseProductQubits (P : ShorLoweringPolicy) (t : ShorLoweringTree) (phi : Angle)
    (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) :
    ((ofTreeShaved P t).lowerSignedPhaseProd phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width :=
  AF.treeSignedPhaseProductQubits P t _ _ phi x z hxz

section consumers

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- Order finding through the all-shave tree lowerer. -/
theorem ofTreeShaved_evalL_lowerGate_circuit (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hP : P.Admissible) {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (h : LoweredShorReady qs (ofTreeShaved P t) η a N x y work scratch flag b0)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs) ((ofTreeShaved P t).lowerGate h.circuit hws) (qs.ket b0)
      = qs.eval h.circuit (qs.ket b0) :=
  LoweredShorReady.evalL_lowerGate_circuit hP h hws

end consumers

/-- The QFT through the all-shave tree lowerer. -/
theorem ofTreeShaved_lowerQFT_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree) (r : ExtReg) :
    (ofTreeShaved P t).LowerQFTCorrect qs r :=
  lowerQFT_correct qs (ofTreeShaved P t) r

/-- The reference certificate at the all-shave tree lowerer. -/
theorem ofTreeShaved_referenceSuccessAt (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hP : P.Admissible) (m : ℕ) :
    Reference.ReferenceSuccessAt qs (ofTreeShaved P t) m :=
  Reference.referenceSuccessAt qs (ofTreeShaved P t) hP m

/-- The reference certificate at the all-shave forest lowerer. -/
theorem ofForestShaved_referenceSuccessAt (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hP : P.Admissible) (m : ℕ) :
    Reference.ReferenceSuccessAt qs (ofForestShaved P f) m :=
  Reference.referenceSuccessAt qs (ofForestShaved P f) hP m

end PhaseProductLowerer

end Shor
