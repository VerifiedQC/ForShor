import ForShor.ShorVerification.Implementation.AF.KickLower

/-!
# An adaptive-B3 primitive kicks the full run

`KScopes.ofDecl` reads the AF-B3 form of an `adaptiveB3` primitive on every board: on a full-run design the
form is the default of every scope the design leaves unowned (the product, the hybrid site, an unset step, a
QFT family that is unset or Ross–Selinger), exactly as on the standalone PP / tree board. The `standalone` flag
no longer changes the scopes.
-/

namespace Shor
namespace AF
namespace KickLower

open KickForm

/-- On a full run, a declaration whose primitive selects AF-B3 kicks the product in AF-B3. -/
theorem KScopes.ofDecl_b3_full (l : PhaseLeaf) (d : FullRunDesign)
    (h : formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 l) l = some .b3) :
    KScopes.ofDecl false .adaptiveB3 l d .product = some .b3 := by
  simp only [KScopes.ofDecl, h]

/-- The board flag does not change the scopes: the standalone board and the full board read the same form. -/
theorem KScopes.ofDecl_standalone_irrelevant {p : PrimitiveSynthesis} {l : PhaseLeaf} {d : FullRunDesign} :
    KScopes.ofDecl true p l d = KScopes.ofDecl false p l d := rfl

-- The default leaf with the empty full-run design: an unset data family takes AF-B3 from the primitive.
#guard (KScopes.ofDecl false .adaptiveB3 .defaultLeaf {} .qftData) == some .b3

end KickLower
end AF
end Shor
