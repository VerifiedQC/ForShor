import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintNamed
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PhaseProduct
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreePeak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeCPeak
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintTree
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# What a consumer reads from a phase-product lowerer

`PhaseProductLowerer` (`Statement.lean`) is the seam between the phase product and everything that
uses it: its reserve function `need`, its plans `plan`/`cplan` and their readiness. A band policy
(`ofPolicy`) and a tree (`ofTree`) are two implementations of it. The consumers built on a concrete
policy read two further kinds of fact from it, and this file states them over the interface:

| Fact | Where a policy consumer reads it | `ofPolicy` | `ofTree` |
|---|---|---|---|
| `Footprint.low`, `.clow` | `Readout.lowerGateRec_lowFootprint` (the lowered circuit names only its gate's qubits) | proved | proved (`Readout.lowerGateRec_lowFootprint_of`) |
| `Footprint.owned`, `.cowned` | `Readout.lowerGateRec_ownedFoot` | proved | proved (`Readout.lowerGateRec_ownedFoot_of`) |
| `Peak.need`, `Peak.walk` | `QubitCount.signedPhaseProductPeak` (live set returned, peak = live + `need`, well formed) | proved (`Rec.peakReserve`) | proved (`Tree.peakNeed`, `Tree.signedPhaseProductPeak`) |
| `Peak.cwalk` | `QubitCount.cSignedPhaseProductPeak` | proved | proved (`Tree.cSignedPhaseProductPeak`) |

Every `ofPolicy` fact is the existing upstream lemma at the policy's own plans, so no statement of an
existing theorem changes. The upstream policy lemmas are proved by induction over valid plans; a
tree's plans are not `Valid` (they choose their tables per call and narrow their children,
`signedVia`), so the footprint facts are the same induction over plans whose steps satisfy `StepsOK`
and whose narrowings keep the child's operands inside the slot's (`ViaOK`), and the controlled walk is
the uncontrolled one's recursion on the tree with the control live. `TreeObligations` (what a
consumer of a tree reads beyond the interface) holds for every tree (`treeObligations`), so
`treeFacts` needs no hypothesis.
-/

namespace Shor

open Gate Operations QubitCount

namespace PhaseProductLowerer

/-- The lowered circuits of `L` name only their gates' qubits. -/
structure Footprint (L : PhaseProductLowerer) : Prop where
  low : ∀ (phi : Angle) (x z : ExtReg), L.WorkspaceOK x z →
    ∀ p ∈ (L.lowerSignedPhaseProd phi x z).lowFootprint, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport
  clow : ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), L.CWorkspaceOK ctrl x z →
    ∀ p ∈ (L.lowerCSignedPhaseProd ctrl phi x z).lowFootprint,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport
  owned : ∀ (phi : Angle) (x z : ExtReg), L.WorkspaceOK x z →
    ∀ p ∈ (L.lowerSignedPhaseProd phi x z).ownedFoot, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport
  cowned : ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), L.CWorkspaceOK ctrl x z →
    ∀ p ∈ (L.lowerCSignedPhaseProd ctrl phi x z).ownedFoot,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport

namespace Footprint

/-- The qubits a lowered signed phase product uses are owned by its operands. -/
theorem used {L : PhaseProductLowerer} (hF : Footprint L) (phi : Angle) (x z : ExtReg)
    (hws : L.WorkspaceOK x z) :
    ∀ p ∈ (L.lowerSignedPhaseProd phi x z).usedQubits, p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits :=
  fun _ hp => hF.low phi x z hws _
    (LowGate.usedQubits_subset_lowFootprint _ hp)

/-- The controlled form: the control or a qubit owned by an operand. -/
theorem cused {L : PhaseProductLowerer} (hF : Footprint L) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hws : L.CWorkspaceOK ctrl x z) :
    ∀ p ∈ (L.lowerCSignedPhaseProd ctrl phi x z).usedQubits,
      p = ctrl ∨ p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits :=
  fun _ hp => hF.clow ctrl phi x z hws _
    (LowGate.usedQubits_subset_lowFootprint _ hp)

end Footprint

/-- The live-set walk of one lowered signed phase product, with `need` extra qubits at its peak:
started from any live set holding the operands and none of their reserves, it returns that set, peaks
at its size plus `need x.width z.width` (scratch included), and never misuses a qubit. -/
abbrev PlanWalk (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) : Prop :=
  L.policy.Admissible → ∀ (phi : Angle) (x z : ExtReg), L.WorkspaceOK x z → ∀ (Ls : Finset ℕ),
    regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
    _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    after (L.lowerSignedPhaseProd phi x z) true Ls = Ls ∧
    (L.lowerSignedPhaseProd phi x z).peakQubitsFor L.policy.negation Ls = Ls.card + need x.width z.width ∧
    WellFormed (L.lowerSignedPhaseProd phi x z) true Ls

/-- `PlanWalk` for the controlled product, with the control live. -/
abbrev CPlanWalk (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) : Prop :=
  L.policy.Admissible → ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), L.CWorkspaceOK ctrl x z →
    ∀ (Ls : Finset ℕ), ctrl ∈ Ls → regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
    _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    after (L.lowerCSignedPhaseProd ctrl phi x z) true Ls = Ls ∧
    (L.lowerCSignedPhaseProd ctrl phi x z).peakQubitsFor L.policy.negation Ls =
      Ls.card + need x.width z.width ∧
    WellFormed (L.lowerCSignedPhaseProd ctrl phi x z) true Ls

/-- The peak facts: the extra qubits of one product at its peak, and both walks. -/
structure Peak (L : PhaseProductLowerer) where
  need : ℕ → ℕ → ℕ
  walk : PlanWalk L need
  cwalk : CPlanWalk L need

/-- Everything a consumer of `L` reads beyond the interface itself. -/
structure Facts (L : PhaseProductLowerer) where
  footprint : Footprint L
  peak : Peak L

/-! ## The band policy: every fact is the existing upstream lemma -/

theorem ofPolicy_footprint (P : ShorLoweringPolicy) : Footprint (ofPolicy P) where
  low phi x z hws := Readout.lowerGateRec_lowFootprint (Policy.signedPlan P phi x z)
    (Policy.signedPlan_valid P phi x z (workspaceOKOf_policy_iff (P := P).mp hws))
  clow ctrl phi x z hws := Readout.lowerGateRec_lowFootprint (Policy.cSignedPlan P ctrl phi x z)
    (Policy.cSignedPlan_valid P ctrl phi x z (cWorkspaceOKOf_policy_iff (P := P).mp hws))
  owned phi x z hws := Readout.lowerGateRec_ownedFoot (Policy.signedPlan P phi x z)
    (Policy.signedPlan_valid P phi x z (workspaceOKOf_policy_iff (P := P).mp hws))
  cowned ctrl phi x z hws := Readout.lowerGateRec_ownedFoot (Policy.cSignedPlan P ctrl phi x z)
    (Policy.cSignedPlan_valid P ctrl phi x z (cWorkspaceOKOf_policy_iff (P := P).mp hws))

theorem ofPolicy_walk (P : ShorLoweringPolicy) :
    PlanWalk (ofPolicy P) (QubitCount.Rec.peakReserve P) :=
  fun hP phi x z hws Ls hx hz hres =>
    QubitCount.signedPhaseProductPeak P hP phi x z (workspaceOKOf_policy_iff (P := P).mp hws) Ls hx hz hres

theorem ofPolicy_cwalk (P : ShorLoweringPolicy) :
    CPlanWalk (ofPolicy P) (QubitCount.Rec.peakReserve P) :=
  fun hP ctrl phi x z hws Ls hc hx hz hres =>
    QubitCount.cSignedPhaseProductPeak P hP ctrl phi x z (cWorkspaceOKOf_policy_iff (P := P).mp hws) Ls hc hx hz hres

/-- The band policy's facts. -/
def ofPolicyFacts (P : ShorLoweringPolicy) : Facts (ofPolicy P) where
  footprint := ofPolicy_footprint P
  peak := ⟨QubitCount.Rec.peakReserve P, ofPolicy_walk P, ofPolicy_cwalk P⟩

/-! ## The tree: what is proved, and what a consumer must be handed -/

theorem ofTree_walk (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    PlanWalk (ofTree P t) (Tree.peakNeed P t) :=
  fun hP phi x z hws Ls hx hz hres =>
    Tree.signedPhaseProductPeak P hP t phi x z (workspaceOKOf_tree_iff (P := P) (t := t).mp hws) Ls hx hz hres

/-- The facts of `ofTree P t` beyond its walk. Each is the tree counterpart of an upstream policy
lemma (see the module docstring); every tree has them (`treeObligations`). -/
structure TreeObligations (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop where
  /-- `Readout.lowerGateRec_lowFootprint` / `lowerGateRec_ownedFoot` for the tree's plans. -/
  footprint : Footprint (ofTree P t)
  /-- `QubitCount.cSignedPhaseProductPeak` for the tree's controlled plans. -/
  cwalk : CPlanWalk (ofTree P t) (Tree.peakNeed P t)

/-- The tree's facts, given its obligations. -/
def ofTreeFacts (P : ShorLoweringPolicy) (t : ShorLoweringTree) (h : TreeObligations P t) :
    Facts (ofTree P t) where
  footprint := h.footprint
  peak := ⟨Tree.peakNeed P t, ofTree_walk P t, h.cwalk⟩

theorem ofTree_footprint (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Footprint (ofTree P t) where
  low phi x z hws := Readout.lowerGateRec_lowFootprint_of (Tree.signedPlan P t phi x z)
    (Tree.signedPlanOf_stepsOK P t phi x z _ (workspaceOKOf_tree_iff (P := P) (t := t).mp hws))
    (Tree.signedPlanOf_viaOK P t phi x z _ (workspaceOKOf_tree_iff (P := P) (t := t).mp hws))
  clow ctrl phi x z hws := Readout.lowerGateRec_lowFootprint_of (Tree.cSignedPlan P t ctrl phi x z)
    (Tree.cSignedPlanOf_stepsOK P ctrl t phi x z _ (cWorkspaceOKOf_tree_iff (P := P) (t := t).mp hws))
    (Tree.cSignedPlanOf_viaOK P ctrl t phi x z _ (cWorkspaceOKOf_tree_iff (P := P) (t := t).mp hws))
  owned phi x z hws := Readout.lowerGateRec_ownedFoot_of (Tree.signedPlan P t phi x z)
    (Tree.signedPlanOf_stepsOK P t phi x z _ (workspaceOKOf_tree_iff (P := P) (t := t).mp hws))
    (Tree.signedPlanOf_viaOK P t phi x z _ (workspaceOKOf_tree_iff (P := P) (t := t).mp hws))
  cowned ctrl phi x z hws := Readout.lowerGateRec_ownedFoot_of (Tree.cSignedPlan P t ctrl phi x z)
    (Tree.cSignedPlanOf_stepsOK P ctrl t phi x z _ (cWorkspaceOKOf_tree_iff (P := P) (t := t).mp hws))
    (Tree.cSignedPlanOf_viaOK P ctrl t phi x z _ (cWorkspaceOKOf_tree_iff (P := P) (t := t).mp hws))

theorem ofTree_cwalk (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    CPlanWalk (ofTree P t) (Tree.peakNeed P t) :=
  fun hP ctrl phi x z hws Ls hc hx hz hres =>
    Tree.cSignedPhaseProductPeak P hP t ctrl phi x z (cWorkspaceOKOf_tree_iff (P := P) (t := t).mp hws)
      Ls hc hx hz hres

/-- **Every tree has its obligations**: the footprint and the controlled walk. -/
theorem treeObligations (P : ShorLoweringPolicy) (t : ShorLoweringTree) : TreeObligations P t :=
  ⟨ofTree_footprint P t, ofTree_cwalk P t⟩

/-- A tree's facts, with no hypothesis. -/
def treeFacts (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Facts (ofTree P t) :=
  ofTreeFacts P t (treeObligations P t)

/-- The tree `bands` is the band policy. -/
theorem ofTree_bands_eq_ofPolicy (P : ShorLoweringPolicy) : ofTree P .bands = ofPolicy P := rfl

theorem peakNeed_bands (P : ShorLoweringPolicy) :
    Tree.peakNeed P .bands = QubitCount.Rec.peakReserve P := by
  funext wx wz; rfl

/-- At the tree `bands` the obligations are the policy's own facts (`Tree.peakNeed P .bands` is
`Rec.peakReserve P` by definition). -/
theorem bands_obligations (P : ShorLoweringPolicy) : TreeObligations P .bands where
  footprint := by rw [ofTree_bands_eq_ofPolicy]; exact ofPolicy_footprint P
  cwalk := by rw [ofTree_bands_eq_ofPolicy, peakNeed_bands]; exact ofPolicy_cwalk P

end PhaseProductLowerer

end Shor
