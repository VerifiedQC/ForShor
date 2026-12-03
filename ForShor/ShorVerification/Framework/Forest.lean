import ForShor.ShorVerification.Framework.Policy

/-!
# The fourth kind of submission: a forest

A tree submission (`Framework/Policy.lean`) applies one tree at every
phase-product call site of a program. Order finding has call sites of many
operand widths, and the best tree differs from site to site. A **forest**
gives each call site its own tree, selected by the pair of operand widths
`(wx, wz)` of the site: the widths of the two operand registers of the signed
phase product, the same pair the reserve recurrence is keyed on.

A forest is finite data: a fallback tree and a list of `(wx, wz, tree)`
overrides. The tree for a site is the first override whose widths match, and
the fallback otherwise. Inside a site the chosen tree decides every recursive
call exactly as before; the forest is consulted once per site, never below it.

| | what it is |
|---|---|
| `ShorLoweringForest` | a fallback tree and a list of `(wx, wz, tree)` overrides |
| `ShorLoweringForest.treeAt` | the tree of the site of widths `(wx, wz)` |
| `ShorLoweringForest.wellFormed` | the fallback and every listed tree are `wellFormed` (decidable) |
| `ShorForestSubmission` | a `ShorPolicySubmission` with a well-formed forest over its bands |

A tree submission is the forest with no overrides
(`ShorForestSubmission.ofTree`), so the kinds nest:
table ⊂ policy ⊂ tree ⊂ forest.

Like `Policy.lean`, this file is implementation-free: it imports
`Framework/Policy.lean` and nothing else.
-/

namespace Shor

/-- One tree per phase-product call site, keyed on the operand widths. -/
structure ShorLoweringForest where
  /-- The tree of every site no override names. -/
  fallback : ShorLoweringTree
  /-- `(wx, wz, tree)`: use `tree` at the sites of operand widths `(wx, wz)`.
  The first match wins. -/
  overrides : List (ℕ × ℕ × ShorLoweringTree) := []

namespace ShorLoweringForest

/-- The tree of the call site of operand widths `(wx, wz)`: the first override
that names these widths, else the fallback. -/
def treeAt (F : ShorLoweringForest) (wx wz : ℕ) : ShorLoweringTree :=
  match F.overrides.find? (fun o => decide (o.1 = wx) && decide (o.2.1 = wz)) with
  | some o => o.2.2
  | none => F.fallback

/-- The fallback and every listed tree are well-formed over the policy's
bands. As for a tree, a forest that fails this still lowers correctly; the
check is there so that a submission means what it says. -/
def wellFormed (P : ShorLoweringPolicy) (F : ShorLoweringForest) : Bool :=
  F.fallback.wellFormed P && F.overrides.all fun o => o.2.2.wellFormed P

/-- The forest that uses one tree at every site. -/
def const (t : ShorLoweringTree) : ShorLoweringForest where
  fallback := t

@[simp] theorem const_treeAt (t : ShorLoweringTree) (wx wz : ℕ) :
    (const t).treeAt wx wz = t := rfl

@[simp] theorem const_wellFormed (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    (const t).wellFormed P = t.wellFormed P := by
  simp [const, wellFormed]

/-- Every tree a well-formed forest can select is well-formed. -/
theorem treeAt_wellFormed {P : ShorLoweringPolicy} {F : ShorLoweringForest}
    (h : F.wellFormed P = true) (wx wz : ℕ) : (F.treeAt wx wz).wellFormed P = true := by
  rw [wellFormed, Bool.and_eq_true, List.all_eq_true] at h
  unfold treeAt
  rcases ho : F.overrides.find? (fun o => decide (o.1 = wx) && decide (o.2.1 = wz)) with _ | o
  · rw [ho]; exact h.1
  · rw [ho]; exact h.2 o (List.mem_of_find?_eq_some ho)

end ShorLoweringForest

/-- A forest submission: the bands with their proofs, exactly as in a policy
submission, and the forest that says which tree each call site uses.

The acceptance check adds one decidable fact to a policy submission's:
`wellFormed`. Correctness is proved once, for every forest, in
`Submission/ForestCorrect.lean`. -/
structure ShorForestSubmission where
  /-- The palette, and the rule `bands` nodes follow. -/
  bands : ShorPolicySubmission
  /-- Which tree each call site uses. -/
  forest : ShorLoweringForest
  /-- The fallback and every listed tree are well-formed over the bands. -/
  wellFormed : forest.wellFormed bands.policy = true

namespace ShorForestSubmission

/-- The policy whose bands the trees draw from. -/
def policy (s : ShorForestSubmission) : ShorLoweringPolicy := s.bands.policy

/-- A forest submission's palette is admissible: the per-band records carry
C1–C4. -/
theorem policy_admissible (s : ShorForestSubmission) : s.policy.Admissible :=
  s.bands.policy_admissible

/-- A tree submission is the forest with no overrides. -/
def ofTree (s : ShorTreeSubmission) : ShorForestSubmission where
  bands := s.bands
  forest := .const s.tree
  wellFormed := by rw [ShorLoweringForest.const_wellFormed]; exact s.wellFormed

@[simp] theorem ofTree_policy (s : ShorTreeSubmission) : (ofTree s).policy = s.policy := rfl

@[simp] theorem ofTree_treeAt (s : ShorTreeSubmission) (wx wz : ℕ) :
    (ofTree s).forest.treeAt wx wz = s.tree := rfl

end ShorForestSubmission

end Shor
