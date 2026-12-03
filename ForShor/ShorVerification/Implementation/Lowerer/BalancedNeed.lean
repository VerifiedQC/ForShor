import ForShor.ShorVerification.Implementation.Reference.Balanced.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Statement

/-!
# The reserve a lowerer's balanced split needs

`Balanced.planNeed` and `Balanced.siteNeed` with a lowerer's `L.need` in place of
`Policy.reserveNeed P` (`Balanced.planNeedOf L.need`, `Balanced.siteNeedOf L.need`): what a site's
default-rule split asks of its operands' reserves when every block product is lowered through `L`. The reference layout over a lowerer sizes each site with it
(`Reference.referenceSiteReserve`), as upstream's layout does with `Balanced.siteNeed P`; at
`ofPolicy P` the two are the same term (`siteNeed_ofPolicy`, by `rfl`). `Balanced.lean` uses them for the pass.
-/

namespace Shor

namespace PhaseProductLowerer

namespace Balanced

open _root_.Shor.Balanced (Block Rule)

/-- `Balanced.planNeed` with `L.need`. -/
def planNeed (L : PhaseProductLowerer) : List Block → ℕ → ℕ → ℕ → ℕ × ℕ :=
  _root_.Shor.Balanced.planNeedOf L.need

/-- `Balanced.siteNeed` with `L.need`. -/
def siteNeed (L : PhaseProductLowerer) (R : Rule) (wx wz : ℕ) : ℕ × ℕ :=
  _root_.Shor.Balanced.siteNeedOf L.need R wx wz

theorem planNeed_ofPolicy (P : ShorLoweringPolicy) :
    ∀ (bs : List Block) (t xw zw : ℕ),
      planNeed (ofPolicy P) bs t xw zw = _root_.Shor.Balanced.planNeed P bs t xw zw :=
  fun _ _ _ _ => rfl

theorem siteNeed_ofPolicy (P : ShorLoweringPolicy) (R : Rule) (wx wz : ℕ) :
    siteNeed (ofPolicy P) R wx wz = _root_.Shor.Balanced.siteNeed P R wx wz := rfl

end Balanced

end PhaseProductLowerer

end Shor
