import ForShor.ShorVerification.Implementation.Lowerer.Statement

/-!
# The forest instance of the abstract lowerer

`PhaseProductLowerer.ofTree P t` lowers every phase-product call site through
the one tree `t`. `PhaseProductLowerer.ofForest P f` lowers the call site on
operand registers `x`, `z` through the tree `f x.width z.width`: each site
gets its own tree, selected by the pair of operand widths the reserve function
`need` is keyed on. The controlled product uses the same key; the control
qubit does not enter it.

The tree theorems (`Tree.signedPlanOf_ready`, `Tree.cSignedPlanOf_ready`) hold
for every tree, so readiness of the forest is their pointwise instance and
there is no hypothesis on `f`. Everything proved for an arbitrary
`L : PhaseProductLowerer` (the QFT, the compiler, order finding, the reference
program) therefore holds at a forest.
-/

namespace Shor

open Gate Operations

namespace PhaseProductLowerer

/-- A tree per call site, chosen by the operand widths, as a lowerer. -/
def ofForest (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) : PhaseProductLowerer where
  policy := P
  need := fun wx wz => Tree.reserveNeed P (f wx wz) wx wz
  plan := fun phi x z => Tree.signedPlan P (f x.width z.width) phi x z
  cplan := fun ctrl phi x z => Tree.cSignedPlan P (f x.width z.width) ctrl phi x z
  ready := fun qs _ _ _ hP phi x z ψ hws hclean =>
    Tree.signedPlanOf_ready qs P hP (f x.width z.width) phi x z _ ψ
      ⟨hws.owned_disjoint, hws.x_reserve_sufficient, hws.z_reserve_sufficient⟩ hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean =>
    Tree.cSignedPlanOf_ready qs P hP (f x.width z.width) ctrl phi x z _ ψ
      ⟨⟨hws.owned_disjoint, hws.x_reserve_sufficient, hws.z_reserve_sufficient⟩,
        hws.control_disjoint⟩ hclean

@[simp] theorem ofForest_policy (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    (ofForest P f).policy = P := rfl

@[simp] theorem ofForest_need (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (wx wz : ℕ) : (ofForest P f).need wx wz = Tree.reserveNeed P (f wx wz) wx wz := rfl

/-- **One tree at every site is the tree lowerer.** -/
theorem ofForest_const (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ofForest P (fun _ _ => t) = ofTree P t := rfl

/-- The forest that defers to the bands at every site is the policy lowerer. -/
theorem ofForest_bands_eq_ofPolicy (P : ShorLoweringPolicy) :
    ofForest P (fun _ _ => .bands) = ofPolicy P := rfl

/-- The lowerer depends on the forest only through the trees it selects. -/
theorem ofForest_congr (P : ShorLoweringPolicy) {f g : ℕ → ℕ → ShorLoweringTree}
    (h : ∀ wx wz, f wx wz = g wx wz) : ofForest P f = ofForest P g := by
  have : f = g := funext fun wx => funext fun wz => h wx wz
  rw [this]

/-- The site on `x`, `z` is lowered through the tree of its widths. -/
theorem ofForest_lowerSignedPhaseProd (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) :
    (ofForest P f).lowerSignedPhaseProd phi x z
      = Tree.lowerSignedPhaseProd P (f x.width z.width) phi x z := rfl

/-- The controlled site on `x`, `z` is lowered through the tree of its widths. -/
theorem ofForest_lowerCSignedPhaseProd (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    (ofForest P f).lowerCSignedPhaseProd ctrl phi x z
      = Tree.lowerCSignedPhaseProd P (f x.width z.width) ctrl phi x z := rfl

/-- The workspace a site needs under a forest is what its own tree needs. -/
theorem ofForest_workspaceOK_iff (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (x z : ExtReg) :
    (ofForest P f).WorkspaceOK x z ↔ Tree.WorkspaceOK P (f x.width z.width) x z :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The controlled form of `ofForest_workspaceOK_iff`. -/
theorem ofForest_cWorkspaceOK_iff (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (ctrl : ℕ) (x z : ExtReg) :
    (ofForest P f).CWorkspaceOK ctrl x z ↔ Tree.CWorkspaceOK P (f x.width z.width) ctrl x z :=
  ⟨fun h => ⟨(ofForest_workspaceOK_iff P f x z).mp h.toWorkspaceOKOf, h.control_disjoint⟩,
   fun h => ⟨(ofForest_workspaceOK_iff P f x z).mpr h.toWorkspaceOK, h.control_disjoint⟩⟩

end PhaseProductLowerer

end Shor
