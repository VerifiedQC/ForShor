import ForShor.Lowering.Tree.Node.Template

/-!
# The provider registry `design_sound` takes

`design_sound` is stated over a registry, never over a fixed list of kinds: a
workstream adds a subroutine by registering a provider whose `sound` field is
its Lean validator (owner ruling 2026-12-27 — no subroutine ranks without one).

`Covers R t` is the only hypothesis `design_sound` needs about a tree: every
kind it mentions has a registered, validated provider.
-/

namespace ForShor.Lowering.Tree

/-- A registry: a validated provider per node kind. -/
structure Registry (E : CostEnv) where
  /-- The provider of a kind, if one is registered. -/
  find : NodeKind → Option (NodeProvider E)
  /-- A provider is filed under its own kind. -/
  keyed : ∀ {k pr}, find k = some pr → pr.kind = k

namespace Registry

variable {E : CostEnv}

/-- `k` has a validated provider. -/
def Has (R : Registry E) (k : NodeKind) : Prop := (R.find k).isSome = true

/-- Every kind the tree mentions is registered. This is `design_sound`'s only
hypothesis about the tree. -/
def Covers (R : Registry E) (t : DesignTree) : Prop :=
  ∀ k ∈ t.kinds, R.Has k

theorem covers_node {R : Registry E} {k : NodeKind} {p : Params}
    (h : R.Has k) : R.Covers (.node k p) := by
  intro k' hk'
  simp only [DesignTree.kinds, List.mem_singleton] at hk'
  exact hk' ▸ h

theorem covers_seq_left {R : Registry E} {a b : DesignTree}
    (h : R.Covers (.seq a b)) : R.Covers a := fun k hk =>
  h k (by simp only [DesignTree.kinds, List.mem_append]; exact Or.inl hk)

theorem covers_seq_right {R : Registry E} {a b : DesignTree}
    (h : R.Covers (.seq a b)) : R.Covers b := fun k hk =>
  h k (by simp only [DesignTree.kinds, List.mem_append]; exact Or.inr hk)

/-- The empty registry covers nothing but a tree with no node, and exists so the
`Registry` type is known to be inhabited without assuming any provider. -/
def empty (E : CostEnv) : Registry E where
  find := fun _ => none
  keyed := by intro k pr h; exact absurd h (by simp)

/-- The registry holding only the worked example provider of `Template.lean`.
Non-vacuity of `Covers`: it covers the tree `node (provider "id") p`. -/
def exampleRegistry (E : CostEnv) : Registry E where
  find := fun k => if k = .provider "id" then some (exampleProvider E) else none
  keyed := by
    intro k pr h
    by_cases hk : k = .provider "id"
    · subst hk
      rw [if_pos rfl] at h
      cases h
      rfl
    · rw [if_neg hk] at h
      exact absurd h (by simp)

theorem exampleRegistry_covers (E : CostEnv) (p : Params) :
    (exampleRegistry E).Covers (.node (.provider "id") p) := by
  intro k hk
  simp only [DesignTree.kinds, List.mem_singleton] at hk
  simp [Has, exampleRegistry, hk]

end Registry

end ForShor.Lowering.Tree
