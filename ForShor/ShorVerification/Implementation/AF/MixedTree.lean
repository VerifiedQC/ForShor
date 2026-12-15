import ForShor.ShorVerification.Implementation.AF.Tree
import ForShor.ShorVerification.Implementation.PhaseProduct.TreeControlled
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreePeak
import ForShor.ShorVerification.Implementation.AF.Census
import ForShor.ShorVerification.Implementation.Lowerer.Facts

/-!
# Mixed grow/shave trees (J2b, M7; package P-AF10)

A tree whose nodes each say how they lower (BUILD_SCOPE A §3):

* `grow`: ForShor's tree node (`Tree.nodePlan`). The growing Toom–Cook step lays its slots out with
  the largest of the children's reserves.
* `shave`: the ancilla-free node (`AF.body`). Its children are the products on the residues, as in
  `AF.treeSignedPlanOf`.

`bands .grow` / `bands .shave` hand a subtree to the policy's grow (`Policy.signedPlanOf`) or
ancilla-free (`AF.signedPlanOf`) dispatcher, and `leaf` is the naive leaf. `MixedTree` is a new type
beside `ShorLoweringTree`, which is unchanged. `MixedTree.ofTree` reads a tree as all-grow, and
`MixedTree.ofTreeShaved` reads it as all-shave.

**Reserve threading** (A §3, shave → grow). A shaved node owns no workspace, but a grow child needs
`reserveNeed` clean qubits. The shaved node lends the child **its own operands' reserves**: the child of
point `l` runs on `withReserve X x.reserve` and `withReserve Z z.reserve` (through `signedVia`, the
active bits unchanged). The children run one after another and each returns its reserve clean, so one
reserve serves them all.

The tree's need is therefore the **path maximum**: `mixedReserveNeed`
- adds nothing for a shaved node and takes the componentwise maximum over its children at their native
  widths (`shaveChildWidth`);
- is `Tree.nodeNeed` at a grow node (immediate `+ k ·` max);
- is the policy's need for `bands .grow`, and `0` for `bands .shave` and `leaf`.

`mixedPeakNeed` is the same recursion for the peak (`Tree.peakNeed` at grow nodes). So an all-shave tree
peaks at `2n` (`mixedPeakNeed_allShave`, proved), and a mixed tree at `2n` plus its path-maximum grow
peak.

The claims are `Prop` definitions for P-AF10: readiness (`MixedPlanReadyStmt`, controlled twin),
footprint, the walk at `mixedPeakNeed`, and agreement with the all-grow and all-shave trees.
-/

namespace Shor
namespace AF

open Operations RecursivePhaseWorkspace QubitCount

/-- How a node lowers. -/
inductive Mode where
  | grow
  | shave
  deriving DecidableEq, Repr

/-- A tree with a mode per node (`ShorLoweringTree` plus modes). -/
inductive MixedTree where
  | leaf : MixedTree
  | bands (mode : Mode) : MixedTree
  | node (mode : Mode) (band arity : ℕ) (children : Fin arity → MixedTree) : MixedTree

namespace MixedTree

/-- A tree as an all-grow mixed tree. -/
def ofTree : ShorLoweringTree → MixedTree
  | .leaf => .leaf
  | .bands => .bands .grow
  | .node b a ch => .node .grow b a fun l => ofTree (ch l)

/-- A tree as an all-shave mixed tree. -/
def ofTreeShaved : ShorLoweringTree → MixedTree
  | .leaf => .leaf
  | .bands => .bands .shave
  | .node b a ch => .node .shave b a fun l => ofTreeShaved (ch l)

/-- Every node shaves (and every `bands` is the AF dispatcher). -/
def AllShave : MixedTree → Prop
  | .leaf => True
  | .bands m => m = .shave
  | .node m _ a ch => m = .shave ∧ ∀ l : Fin a, AllShave (ch l)

end MixedTree

/-- The operand widths of a shaved node's child at point `l` (`AF.evalPP`): a single `±1` row calls
the limb pair, a planned row the two residues (one bit shorter than the destination limbs). -/
def shaveChildWidth (T : ToomCookTable) (wx wz l : ℕ) : ℕ × ℕ :=
  let W := min (wx / T.k) (wz / T.k)
  let wsx := Rec.limbWidths wx T.k W
  let wsz := Rec.limbWidths wz T.k W
  let r := row T.k (T.pts.getD l (.int 0))
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then (wsx.getD j 0, wsz.getD j 0)
      else match planRow r (limbFlags T.k true) with
        | some rp => (wsx.getD rp.d 0 - 1, wsz.getD rp.d 0 - 1)
        | none => (0, 0)
  | _ =>
      match planRow r (limbFlags T.k true) with
      | some rp => (wsx.getD rp.d 0 - 1, wsz.getD rp.d 0 - 1)
      | none => (0, 0)

/-- **The reserve a mixed tree needs**, `(x side, z side)`: the path maximum of the grow reserves. -/
def mixedReserveNeed (P : ShorLoweringPolicy) : MixedTree → ℕ → ℕ → ℕ × ℕ
  | .leaf, _, _ => (0, 0)
  | .bands .grow, wx, wz => Policy.reserveNeed P wx wz
  | .bands .shave, _, _ => (0, 0)
  | .node .grow band arity children, wx, wz =>
      Tree.nodeNeed P.widthRule arity (fun l w => mixedReserveNeed P (children l) w w) wx wz
        (P.tableAt band)
  | .node .shave band arity children, wx, wz =>
      match P.tableAt band with
      | none => (0, 0)
      | some T =>
          if arity = q T.k ∧ shaveable T wx wz = true then
            Tree.maxNeed arity fun l =>
              mixedReserveNeed P (children l) (shaveChildWidth T wx wz l.val).1
                (shaveChildWidth T wx wz l.val).2
          else (0, 0)

/-- **The peak extra qubits of a mixed tree**: `Tree.peakNeed` at grow nodes, the largest child's at a
shaved node (which itself adds none), `0` at a shaved `bands` and a leaf. -/
def mixedPeakNeed (P : ShorLoweringPolicy) : MixedTree → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .bands .grow, wx, wz => Rec.peakReserve P wx wz
  | .bands .shave, _, _ => 0
  | .node .grow band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          if h : arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz then
            immediateXNeedBy P.widthRule T.ops wx wz + immediateZNeedBy P.widthRule T.ops wx wz
              + max (QubitCount.annMax (fun l => mixedPeakNeed P (children (Fin.cast h.1.symm l))
                        (Shor.checkpointWidth P.widthRule T wx wz l.val)
                        (Shor.checkpointWidth P.widthRule T wx wz l.val))
                      (annotatePhaseTermsAux T.k 0 T.ops))
                  (Policy.opsScratch P.negation T.ops (nextWidthBy P.widthRule T.ops wx wz))
          else 0
  | .node .shave band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          if arity = q T.k ∧ shaveable T wx wz = true then
            ((List.finRange arity).map fun l =>
              mixedPeakNeed P (children l) (shaveChildWidth T wx wz l.val).1
                (shaveChildWidth T wx wz l.val).2).foldr max 0
          else 0

theorem foldr_max_replicate_zero (n : ℕ) : (List.replicate n 0).foldr max 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- **An all-shave tree adds no qubit** at any width (`2n` for `n`-bit operands). -/
theorem mixedPeakNeed_allShave (P : ShorLoweringPolicy) :
    ∀ (t : MixedTree), t.AllShave → ∀ wx wz, mixedPeakNeed P t wx wz = 0
  | .leaf, _, _, _ => rfl
  | .bands .shave, _, _, _ => rfl
  | .bands .grow, h, _, _ => by simp [MixedTree.AllShave] at h
  | .node .grow _ _ _, h, _, _ => by simp [MixedTree.AllShave] at h
  | .node .shave band arity children, h, wx, wz => by
      simp only [mixedPeakNeed]
      cases P.tableAt band with
      | none => rfl
      | some T =>
          simp only
          split
          · have hz : ∀ l : Fin arity, mixedPeakNeed P (children l) (shaveChildWidth T wx wz l.val).1
                (shaveChildWidth T wx wz l.val).2 = 0 :=
              fun l => mixedPeakNeed_allShave P (children l) (h.2 l) _ _
            simp [hz, foldr_max_replicate_zero]
          · rfl

/-- **An all-shave tree needs no reserve.** -/
theorem mixedReserveNeed_allShave (P : ShorLoweringPolicy) :
    ∀ (t : MixedTree), t.AllShave → ∀ wx wz, mixedReserveNeed P t wx wz = (0, 0)
  | .leaf, _, _, _ => rfl
  | .bands .shave, _, _, _ => rfl
  | .bands .grow, h, _, _ => by simp [MixedTree.AllShave] at h
  | .node .grow _ _ _, h, _, _ => by simp [MixedTree.AllShave] at h
  | .node .shave band arity children, h, wx, wz => by
      simp only [mixedReserveNeed]
      cases P.tableAt band with
      | none => rfl
      | some T =>
          simp only
          split
          · have hz : ∀ l : Fin arity, mixedReserveNeed P (children l) (shaveChildWidth T wx wz l.val).1
                (shaveChildWidth T wx wz l.val).2 = (0, 0) :=
              fun l => mixedReserveNeed_allShave P (children l) (h.2 l) _ _
            simp [Tree.maxNeed, hz, foldr_max_replicate_zero]
          · rfl

/-! ## The plans -/

local instance (a b : Reg) : Decidable (Disjoint a b) := by
  unfold Disjoint List.Disjoint
  infer_instance

/-- Lend a shaved node's operand reserves to a child on `X`, `Z` (when they are disjoint from the
reserves, which holds for every child of a node on disjoint operands; otherwise the child runs on the
bare registers). -/
def lend (θ : Angle) (X Z : Reg) (x z : ExtReg) {P : ShorLoweringPolicy} (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.SignedPhaseProd θ x' z')) :
    PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) :=
  if hx : Disjoint X x.reserve then
    if hz : Disjoint Z z.reserve then
      PhaseLoweringPlan.signedVia θ (ExtReg.ofReg X) (ExtReg.ofReg Z) (ExtReg.withReserve X x.reserve hx)
        (ExtReg.withReserve Z z.reserve hz) (k _ _)
    else k _ _
  else k _ _

/-- The controlled twin of `lend`. -/
def cLend (c : ℕ) (θ : Angle) (X Z : Reg) (x z : ExtReg) {P : ShorLoweringPolicy} (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ x' z')) :
    PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) :=
  if hx : Disjoint X x.reserve then
    if hz : Disjoint Z z.reserve then
      PhaseLoweringPlan.cSignedVia c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) (ExtReg.withReserve X x.reserve hx)
        (ExtReg.withReserve Z z.reserve hz) (k _ _)
    else k _ _
  else k _ _

/-- **The plan of a mixed tree.** -/
def mixedSignedPlanOf (P : ShorLoweringPolicy) :
    MixedTree → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ), PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.signedBase phi x z
  | .bands .grow, phi, x, z, n => Policy.signedPlanOf P phi x z n _ rfl
  | .bands .shave, phi, x, z, n => signedPlanOf P phi x z n _ rfl
  | .node .grow band arity children, phi, x, z, n =>
      Tree.nodePlan P phi x z n arity (fun l w => mixedReserveNeed P (children l) w w)
        (fun l theta x' z' n' => mixedSignedPlanOf P (children l) theta x' z' n') (P.tableAt band)
  | .node .shave band arity children, phi, x, z, n =>
      match P.tableAt band with
      | none => PhaseLoweringPlan.signedBase phi x z
      | some T =>
          if arity = q T.k ∧ shaveable T x.width z.width = true then
            PhaseLoweringPlan.signedBy phi x z (body T phi x z)
              (opsPlan P n (phaseInputSize x z)
                (fun l θ X Z _ =>
                  if hl : l < arity then
                    lend θ X Z x z n fun x' z' => mixedSignedPlanOf P (children ⟨l, hl⟩) θ x' z' n
                  else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (bodyOps T phi x z))
          else PhaseLoweringPlan.signedBase phi x z

/-- The controlled plan of a mixed tree. -/
def mixedCSignedPlanOf (P : ShorLoweringPolicy) (ctrl : ℕ) :
    MixedTree → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ),
      PhaseLoweringPlan P n (Gate.CSignedPhaseProd ctrl phi x z)
  | .leaf, phi, x, z, _ => PhaseLoweringPlan.cSignedBase ctrl phi x z
  | .bands .grow, phi, x, z, n => Policy.cSignedPlanOf P ctrl phi x z n _ rfl
  | .bands .shave, phi, x, z, n => cSignedPlanOf P ctrl phi x z n _ rfl
  | .node .grow band arity children, phi, x, z, n =>
      Tree.cNodePlan P ctrl phi x z n arity (fun l w => mixedReserveNeed P (children l) w w)
        (fun l theta x' z' n' => mixedCSignedPlanOf P ctrl (children l) theta x' z' n') (P.tableAt band)
  | .node .shave band arity children, phi, x, z, n =>
      match P.tableAt band with
      | none => PhaseLoweringPlan.cSignedBase ctrl phi x z
      | some T =>
          if arity = q T.k ∧ shaveable T x.width z.width = true then
            PhaseLoweringPlan.cSignedBy ctrl phi x z (cBody T ctrl phi x z)
              (opsPlan P n (phaseInputSize x z)
                (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (fun l c θ X Z _ =>
                  if hl : l < arity then
                    cLend c θ X Z x z n fun x' z' => mixedCSignedPlanOf P c (children ⟨l, hl⟩) θ x' z' n
                  else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
                (cBodyOps T ctrl phi x z))
          else PhaseLoweringPlan.cSignedBase ctrl phi x z

def mixedSignedPlan (P : ShorLoweringPolicy) (t : MixedTree) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.SignedPhaseProd phi x z) :=
  mixedSignedPlanOf P t phi x z (phaseInputSize x z)

def mixedCSignedPlan (P : ShorLoweringPolicy) (t : MixedTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    PhaseLoweringPlan P (phaseInputSize x z) (Gate.CSignedPhaseProd ctrl phi x z) :=
  mixedCSignedPlanOf P ctrl t phi x z (phaseInputSize x z)

/-! ## Statements (package P-AF10) -/

/-- The need function of a mixed tree, as a lowerer's. -/
def mixedNeed (P : ShorLoweringPolicy) (t : MixedTree) : ℕ → ℕ → ℕ × ℕ := mixedReserveNeed P t

/-- **Statement (P-AF10).** The mixed plan is ready on every state whose operands have the path-maximum
reserve, clean (the type of `PhaseProductLowerer.ready` at `need := mixedNeed P t`). -/
def MixedPlanReadyStmt (P : ShorLoweringPolicy) (t : MixedTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf (mixedNeed P t) x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (mixedSignedPlan P t phi x z) ψ

/-- **Statement (P-AF10).** The controlled twin. -/
def MixedCPlanReadyStmt (P : ShorLoweringPolicy) (t : MixedTree) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf (mixedNeed P t) ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (mixedCSignedPlan P t ctrl phi x z) ψ

end AF

namespace PhaseProductLowerer

/-- The mixed-tree lowerer, given its readiness proofs. -/
def ofMixedTreeOf (P : ShorLoweringPolicy) (t : AF.MixedTree) (hr : AF.MixedPlanReadyStmt P t)
    (hc : AF.MixedCPlanReadyStmt P t) : PhaseProductLowerer where
  policy := P
  need := AF.mixedNeed P t
  plan := AF.mixedSignedPlan P t
  cplan := fun ctrl => AF.mixedCSignedPlan P t ctrl
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

end PhaseProductLowerer

namespace AF

/-- **Statement (P-AF10).** The mixed lowerer's footprint: its circuits name only their gate's qubits
(reserves included; a grow child under a shaved node runs inside its ancestors' reserves). -/
def MixedFootprintStmt (P : ShorLoweringPolicy) (t : MixedTree) : Prop :=
  ∀ hr hc, PhaseProductLowerer.Footprint (PhaseProductLowerer.ofMixedTreeOf P t hr hc)

/-- **Statement (P-AF10).** The mixed lowerer walks at `mixedPeakNeed`: the live set returns, and the peak
is the live set plus the path-maximum grow peak (`2n` for an all-shave tree,
`mixedPeakNeed_allShave`). -/
def MixedWalkStmt (P : ShorLoweringPolicy) (t : MixedTree) : Prop :=
  ∀ hr hc, PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofMixedTreeOf P t hr hc)
      (fun wx wz => mixedPeakNeed P t wx wz) ∧
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofMixedTreeOf P t hr hc)
      (fun wx wz => mixedPeakNeed P t wx wz)

/-- **Statement (P-AF10).** An all-grow mixed tree is ForShor's tree, plan for plan. -/
def MixedOfTreeStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg),
    lowerGateRec (mixedSignedPlan P (MixedTree.ofTree t) phi x z) = Tree.lowerSignedPhaseProd P t phi x z

/-- **Statement (P-AF10).** An all-shave mixed tree on reserve-free operands is the AF tree (J2a). -/
def MixedOfTreeShavedStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (t : ShorLoweringTree) (phi : Angle) (X Z : Reg),
    lowerGateRec (mixedSignedPlan P (MixedTree.ofTreeShaved t) phi (ExtReg.ofReg X) (ExtReg.ofReg Z)) =
      lowerGateRec (treeSignedPlan P t phi (ExtReg.ofReg X) (ExtReg.ofReg Z))

end AF
end Shor
