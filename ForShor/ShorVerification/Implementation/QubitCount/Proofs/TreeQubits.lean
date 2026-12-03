import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreePeak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Arith

/-!
# Qubit count of a tree submission's phase product, as a number

`Tree.signedPhaseProductQubits`: started with its two operands live and nothing else, the
phase product a tree lowers peaks, scratch included, at the operands' widths plus
`Tree.peakNeed`. That is the live-peak qubit count the PP board ranks.

`Tree.peakNeedD` is `peakNeed` with the `bands` chains on compiled tables by fuel, upstream's
`peakReserveD`, so that the kernel can evaluate it at a board width: a submission's count is
the numeral `Tree.peakNeedD … n n = e` closed by `decide +kernel`, and `Tree.peakNeedD_eq`
makes it a statement about `peakNeed`.
-/

namespace Shor
namespace Tree

open QubitCount
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy)

/-- `peakNeed` with the `bands` chains by fuel on the compiled tables `D`. -/
def peakNeedD (P : ShorLoweringPolicy) (D : List (ℕ × TableData)) : ShorLoweringTree → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .bands, wx, wz => peakReserveD P.negation P.widthRule D wx wz
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          if h : arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz then
            immediateXNeedBy P.widthRule T.ops wx wz + immediateZNeedBy P.widthRule T.ops wx wz
              + max (annMax (fun l => peakNeedD P D (children (Fin.cast h.1.symm l))
                        (checkpointWidth P.widthRule T wx wz l.val)
                        (checkpointWidth P.widthRule T wx wz l.val))
                      (annotatePhaseTermsAux T.k 0 T.ops))
                  (Policy.opsScratch P.negation T.ops (nextWidthBy P.widthRule T.ops wx wz))
          else 0

theorem peakNeedD_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ∀ wx wz, peakNeedD P (Policy.compile P) t wx wz = peakNeed P t wx wz := by
  induction t with
  | leaf => intro _ _; rfl
  | bands => intro wx wz; simp only [peakNeedD, peakNeed, peakReserveD_eq]
  | node band arity children ih =>
      intro wx wz
      simp only [peakNeedD, peakNeed]
      cases P.tableAt band with
      | none => rfl
      | some T => simp only [ih]

/-- The qubits of the two operands, live and disjoint, number their widths' sum. -/
lemma card_operands {x z : ExtReg} (h : ExtReg.OwnedDisjoint x z) :
    (regQubitSet x.active ∪ regQubitSet z.active).card = x.width + z.width := by
  have hd : _root_.Disjoint (regQubitSet x.active) (regQubitSet z.active) := by
    rw [Finset.disjoint_left]
    intro q hx hz
    simp only [regQubitSet, List.mem_toFinset] at hx hz
    exact h (List.mem_append_left _ hx) (List.mem_append_left _ hz)
  rw [Finset.card_union_of_disjoint hd]
  simp only [regQubitSet, List.toFinset_card_of_nodup x.active.nodup,
    List.toFinset_card_of_nodup z.active.nodup]
  rfl

/-- With only the operands live, neither operand's reserve is. -/
lemma operands_reserve_disjoint {x z : ExtReg} (h : ExtReg.OwnedDisjoint x z) :
    _root_.Disjoint (regQubitSet x.active ∪ regQubitSet z.active)
      (regQubitSet x.reserve ∪ regQubitSet z.reserve) := by
  have hx := x.active_reserve_disjoint
  have hz := z.active_reserve_disjoint
  rw [Finset.disjoint_left]
  intro q hq hr
  simp only [regQubitSet, Finset.mem_union, List.mem_toFinset] at hq hr
  rcases hq with hq | hq <;> rcases hr with hr | hr
  · exact hx hq hr
  · exact h (List.mem_append_left _ hq) (List.mem_append_right _ hr)
  · exact h (List.mem_append_right _ hr) (List.mem_append_left _ hq)
  · exact hz hq hr

/-- **The live-peak qubit count of one signed phase product lowered through a tree**: started
with the two operands live and nothing else, its peak, scratch included, is their widths plus
`peakNeed`. For every admissible policy, tree, angle and operand pair with the reserve the
tree needs. -/
theorem signedPhaseProductQubits (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (hws : WorkspaceOK P t x z) :
    (lowerSignedPhaseProd P t phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active)
      = x.width + z.width + peakNeed P t x.width z.width := by
  rw [(signedPhaseProductPeak P hP t phi x z hws _ Finset.subset_union_left Finset.subset_union_right
    (operands_reserve_disjoint hws.owned_disjoint)).2.1, card_operands hws.owned_disjoint]

/-- The same count with `peakNeedD`, the form a submission's numeral is about. -/
theorem signedPhaseProductQubitsD (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (hws : WorkspaceOK P t x z) :
    (lowerSignedPhaseProd P t phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active)
      = x.width + z.width + peakNeedD P (Policy.compile P) t x.width z.width := by
  rw [peakNeedD_eq]; exact signedPhaseProductQubits P hP t phi x z hws

/-- The `bands` tree is the policy (`Tree.lowerSignedPhaseProd_bands`), so this is the policy
count of `QubitCount.signedPhaseProductPeak` (`QubitCount/Proofs/PhaseProduct.lean`) reached
through the tree theorem: a consistency check between the two walks. -/
theorem policy_signedPhaseProductQubits (P : ShorLoweringPolicy) (hP : P.Admissible) (phi : Angle)
    (x z : ExtReg) (hws : Policy.WorkspaceOK P x z) :
    (Policy.lowerSignedPhaseProd P phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active)
      = x.width + z.width + QubitCount.Rec.peakReserve P x.width z.width := by
  rw [← lowerSignedPhaseProd_bands]
  exact signedPhaseProductQubits P hP .bands phi x z (workspaceOK_bands_iff.mpr hws)

end Tree
end Shor

#print axioms Shor.Tree.peakNeedD_eq
#print axioms Shor.Tree.signedPhaseProductQubits
#print axioms Shor.Tree.signedPhaseProductQubitsD
#print axioms Shor.Tree.policy_signedPhaseProductQubits
