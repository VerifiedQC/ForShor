import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Framework.PhaseLeaf

/-!
# The PhaseTripleProduct `uniform` leaf form (`node_sound_ptp_leaf_uniform`)

The `uniform` leaf form declares `PhaseLeaf.uniform`, whose effective standalone
primitive is `catalyticB2` (`PhaseLeaf.effectivePrimitive p .uniform = .catalyticB2`),
and on the uniform-width sandwich shell runs `Shor.PTP.ptpLeafSandwich φ x y z t u`
(`Implementation/PhaseTripleProduct/Statement.lean:314`) on three registers of
equal width `w`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The leaf-form rule, as a parameter named after `Shor.OptIn.ptpLeafForm`. -/
abbrev LeafFormRule := Shor.PhaseLeaf → Bool

/-- `PhaseLeaf.uniform` selects the `catalyticB2` standalone primitive. -/
theorem uniform_effectivePrimitive_eq_catalyticB2 (p : Shor.PrimitiveSynthesis) :
    Shor.PhaseLeaf.effectivePrimitive p .uniform = .catalyticB2 := rfl

/-- What the generic leaf-form provider delivers at the `uniform` form. -/
structure UniformLeafFormSound (E : CostEnv) (c : CoreContract) (w : ℕ) : Prop where
  honours : Honours E c
  toffoli_eq : c.toffoli = (Shor.PTP.leafCensus w).toffoli
  rotations_card : Multiset.card c.rotations = (Shor.PTP.leafCensus w).rz
  peak_eq : c.peak c.inLive = 3 * w + 2

set_option linter.unusedVariables false in
/-- **`node_sound_ptp_leaf_uniform`.** For every width in range, the PTP `uniform`
leaf lowers to the sandwich leaf on the uniform shell, its receipt row is the
library's leaf census with the two sandwich ancillas in the peak, and it is
`TreeNodeReady`. -/
theorem node_sound_ptp_leaf_uniform
    (E : CostEnv) (n : ℕ) (hn : inRange n)
    (leafFormRule : LeafFormRule)
    (hadmits : leafFormRule Shor.PhaseLeaf.uniform = true)
    (w : ℕ) (φ : Angle) (x y z : ExtReg) (tq uq : ℕ)
    (hwx : x.width = w) (hwy : y.width = w) (hwz : z.width = w)
    (hshell : w ≤ n)
    (hanc : Shor.PTP.SandwichAnc x y z tq uq)
    (hdis : Shor.PTP.LeafActiveDisjoint x y z)
    (eps : ℚ) (c : CoreContract) (R : Receipt)
    (hform : UniformLeafFormSound E c w)
    (hden : c.den = .unitary (Shor.PTP.ptpLeafSandwich φ x y z tq uq))
    (hlive : c.inLive =
      regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active ∪ {tq, uq})
    (hclean : c.clean = true)
    (heps : c.err = [⟨"leaf:uniform", ErrUnit.OperatorNorm, eps⟩])
    (hR : MatchesReceipt c R) :
    Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = (Shor.PTP.leafCensus w).toffoli ∧
      Multiset.card c.rotations = (Shor.PTP.leafCensus w).rz ∧
      R.peakQubits = 3 * w + 2 ∧
      R.errorItems = [⟨"leaf:uniform", ErrUnit.OperatorNorm, eps⟩] := by
  refine ⟨hform.honours, ⟨hform.honours, hclean, hform.honours.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans hform.toffoli_eq,
    hform.rotations_card,
    hR.peak_eq.symm.trans hform.peak_eq,
    hR.err_eq.symm.trans heps⟩

end ForShor.Lowering.Tree
