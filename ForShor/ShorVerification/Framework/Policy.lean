import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.NegationMethod

/-!
# What a lowering policy is, and what makes one admissible

The second kind of submission. A table submission
(`Framework/ToomCookTable.lean`) is one Toom-Cook table used at every level
of the recursive phase product. A **policy** chooses a table by operand
width — Toom-6 at the top, Toom-3 in the middle, Karatsuba near the leaves,
the schoolbook leaf below an explicit threshold — and each table it can pick
carries its own C1–C4. The score is a gate count at one fixed size, not an
asymptotic exponent, and at a fixed size the optimum is a cascade rather
than a single radix; that is the whole motivation.

Like the file it imports, this one is implementation-free: it imports
`Framework/ToomCookTable.lean` and the import-free `Framework/NegationMethod.lean` and nothing else (not even Mathlib directly),
so each kind of submission can be read on its own. The import rule is
one-directional — `Policy.lean` imports `ToomCookTable.lean`, never the
reverse — because a reader of the single-table specification should not have
to read the policy to understand a table.

The split between data and proof mirrors the one the plan type already
makes. `PhaseLoweringPlan` needs only `(k, hk, pts, hpts, ops)`; C2–C4 are
hypotheses of the correctness theorem, not fields of the object being built.
So:

| | what it is |
|---|---|
| `ToomCookTable` | the data `(k, hk, pts, hpts, ops)`, no side conditions |
| `ToomCookTable.Admissible` | C2–C4 for one table |
| `ShorLoweringPolicy` | a list of `(threshold, table)` bands, strictly decreasing in threshold |
| `ShorLoweringPolicy.Admissible` | every table the policy can pick is admissible |
| `ShorPolicySubmission` | a list of `(threshold, ShorLoweringSetup)`: the bands *with* their proofs |

Three design points, each load-bearing downstream:

- **The policy is keyed on width, not depth.** `choose` is applied to a plan
  node's `initSize` (`= max x.width z.width`). The width at depth 3 depends
  on the choices made at depths 1 and 2, so a depth-indexed policy could not
  be reasoned about without simulating the chain. Width-indexing also makes
  the leaf threshold explicit: `choose n = none` *is* the leaf.
- **The shrink test stays.** Within a band the recursion still falls to the
  leaf when the chosen table does not shrink the width (`Stops`). Termination
  stays free and no fifth side condition is introduced.
- **A table submission is the one-band policy at threshold `0`.**
  `constPolicy` and `ShorPolicySubmission.ofSetup` are what make the existing
  single-table path a special case rather than a parallel one.
- **The width rule is part of the policy, and defaults to the scan.**
  `widthRule` says how the compiler sizes each recursion level's working
  registers: `.scan`, the symbolic scan (one bit per `addScaled`/`negate`),
  or `.exact`, the least width holding every value the tables reach.
  Every policy or policy submission built without naming it, `constPolicy`
  included, uses the scan; `ShorPolicySubmission.policy` copies the
  submission's rule. The correctness theorems are generic in the policy and
  so cover both rules.

## The third kind of submission: a tree

A policy decides by width, so every call of the recursion at one width uses
the same table. A **tree** (`ShorLoweringTree`, last section) decides per
call: a recursive step of a table of arity `k` makes `q k = 2k - 1` calls,
one per phase-product checkpoint, and a tree node has one child per
checkpoint. Its tables are still a policy's bands, each with its own C1–C4,
so the tree adds no obligation about tables; it adds a choice.

| | what it is |
|---|---|
| `ShorLoweringPolicy.Offers` | `T` is one of the policy's tables, at any width |
| `ShorLoweringTree` | `leaf`, `bands`, or `node band arity children` |
| `ShorLoweringTree.wellFormed` | nodes name existing bands and have one child per checkpoint, `q k` of them (decidable) |
| `ShorTreeSubmission` | a `ShorPolicySubmission` with a well-formed tree over its bands |

A policy submission is the tree `bands` (`ShorTreeSubmission.ofPolicy`), so
the three kinds nest: table ⊂ policy ⊂ tree.
-/

namespace Shor

open Operations

/-! =========================================================
    One table: data, and what makes it admissible
========================================================= -/

/-- The data of a Toom-Cook table: what the plan type needs, without C2–C4.

The same five components `ShorLoweringSetup` carries, with the three proof
fields dropped. A policy is built out of these, and admissibility is asked of
them separately (`Admissible`) so that the plan type can be indexed by data
alone. -/
structure ToomCookTable where
  /-- Number of synthesis registers used by the lowering program. -/
  k    : ℕ
  /-- At least two synthesis registers are available. -/
  hk   : 1 < k
  /-- Interpolation points the table is built against. -/
  pts  : List Point
  /-- One point per product coefficient. (C1) -/
  hpts : pts.length = q k
  /-- The table itself. -/
  ops  : Prog k

/-- C2–C4 for one table. The same three conjuncts as `PhaseProductProgramOK`
(`Implementation/PhaseProduct/Statement.lean`), stated here so the
specification does not import the implementation; the two are related by
`ToomCookTable.admissible_iff_programOK` on that side of the import. C1 is
not a conjunct because it is already the field `hpts`. -/
def ToomCookTable.Admissible (T : ToomCookTable) : Prop :=
  GoodToomCookPoints T.k T.pts T.hpts ∧
  ProgConsumesPtsSafe (k := T.k) (by have := T.hk; omega) State.start_state T.ops T.pts ∧
  run? T.ops State.start_state = some State.start_state

/-- The table underlying a submission: a `ShorLoweringSetup` with its proofs
forgotten.

This projection lives here rather than next to the record, because the record
does not need to know that policies exist. -/
def ShorLoweringSetup.table (s : ShorLoweringSetup) : ToomCookTable :=
  ⟨s.k, s.hk, s.pts, s.hpts, s.ops⟩

/-- A submission's table is admissible: that is exactly what its `good`,
`consumes` and `returns` fields say. -/
theorem ShorLoweringSetup.table_admissible (s : ShorLoweringSetup) : s.table.Admissible :=
  ⟨s.good, s.consumes, s.returns⟩

@[simp] theorem ShorLoweringSetup.table_k (s : ShorLoweringSetup) : s.table.k = s.k := rfl

@[simp] theorem ShorLoweringSetup.table_pts (s : ShorLoweringSetup) : s.table.pts = s.pts := rfl

@[simp] theorem ShorLoweringSetup.table_ops (s : ShorLoweringSetup) : s.table.ops = s.ops := rfl

/-! =========================================================
    The policy
========================================================= -/

/-- How the compiler sizes the working registers of a recursive phase
product (`Implementation/PhaseProduct/Compiler/Widths.lean`, `neededWidthsBy`).
`scan` is the original symbolic width scan; `exact` is the least width at
which every value the table reaches fits (`Compiler/ExactWidth.lean`), never
above the scan. -/
inductive WidthRule where
  /-- The symbolic width scan (`scanNeededWidths`). -/
  | scan
  /-- The exact width (`exactSignedWidthOfWidths`). -/
  | exact
  deriving DecidableEq, Repr

/-- One band of a policy: use `table` whenever `threshold ≤ max xw zw`. -/
structure PolicyBand where
  /-- The smallest operand width this band covers. -/
  threshold : ℕ
  /-- The table to use on that band. -/
  table     : ToomCookTable

/-- A width-indexed choice of table.

The bands are a step function, given as a list whose thresholds are
*strictly decreasing*, so that band `i` covers `[tᵢ, tᵢ₋₁)` literally and the
extracted width dispatcher is a clean chain of guards. Widths below the last
threshold take the leaf. `bands = []` is the all-leaf policy: admissible, and
quadratic. -/
structure ShorLoweringPolicy where
  /-- The bands, widest first. -/
  bands  : List PolicyBand
  /-- Thresholds strictly decrease, so the bands partition the widths. -/
  sorted : (bands.map PolicyBand.threshold).IsChain (· > ·)
  /-- How the compiler sizes working registers; the scan unless asked. -/
  widthRule : WidthRule := .scan
  /-- How a negation is built and charged; one qubit unless asked. -/
  negation : NegationMethod := .oneQubit

namespace ShorLoweringPolicy

/-- The table the policy uses at operand width `n`: the first band whose
threshold is `≤ n`. `none` is the leaf. -/
def choose (P : ShorLoweringPolicy) (n : ℕ) : Option ToomCookTable :=
  (P.bands.find? (fun b => decide (b.threshold ≤ n))).map PolicyBand.table

/-- Every table the policy can pick is admissible.

Stated over the bands rather than over the range of `choose` so that a
submission discharges it band by band. `Admissible.of_choose` is the
direction the correctness proof uses. -/
def Admissible (P : ShorLoweringPolicy) : Prop :=
  ∀ b ∈ P.bands, b.table.Admissible

/-- What an admissible policy gives the lowering proof at one node: whatever
table got chosen there satisfies C2–C4. -/
theorem Admissible.of_choose {P : ShorLoweringPolicy} (hP : P.Admissible) {n : ℕ}
    {T : ToomCookTable} (h : P.choose n = some T) : T.Admissible := by
  unfold choose at h
  rcases hb : P.bands.find? (fun b => decide (b.threshold ≤ n)) with _ | b
  · rw [hb] at h; exact absurd h (by simp)
  · rw [hb] at h
    have hT : b.table = T := by simpa using h
    exact hT ▸ hP b (List.mem_of_find?_eq_some hb)

/-- The recursion at `initSize` takes the leaf: either the policy picks no
table there, or the table it picks does not shrink the width.

The next-width function is abstracted because `nextSignedWidth` lives in
`Implementation/`; the plan type instantiates
`nextW := fun T => nextSignedWidthBy P.widthRule x z T.ops`. This is the side condition
`PhaseLoweringPlan.signedBase` carries, and it is a *consequence* of the
width-keyed shape rather than a fifth admissibility condition: no submitter
proves it. -/
def Stops (P : ShorLoweringPolicy) (initSize : ℕ) (nextW : ToomCookTable → ℕ) : Prop :=
  ∀ T, P.choose initSize = some T → ¬ nextW T < initSize

/-! ### The constant policy

A table submission, viewed as a policy. Everything the
single-table path proves is the `constPolicy` case of what the policy path
proves. -/

/-- One table at every width: a table submission, as a policy. -/
def constPolicy (T : ToomCookTable) : ShorLoweringPolicy where
  bands := [⟨0, T⟩]
  sorted := by simp

@[simp] theorem constPolicy_choose (T : ToomCookTable) (n : ℕ) :
    (constPolicy T).choose n = some T := by
  simp [constPolicy, choose]

@[simp] theorem constPolicy_bands (T : ToomCookTable) :
    (constPolicy T).bands = [⟨0, T⟩] := rfl

@[simp] theorem constPolicy_widthRule (T : ToomCookTable) :
    (constPolicy T).widthRule = .scan := rfl

@[simp] theorem constPolicy_negation (T : ToomCookTable) :
    (constPolicy T).negation = .oneQubit := rfl

/-- The same bands under another width rule. -/
def withRule (P : ShorLoweringPolicy) (R : WidthRule) : ShorLoweringPolicy :=
  { P with widthRule := R }

@[simp] theorem withRule_bands (P : ShorLoweringPolicy) (R : WidthRule) :
    (P.withRule R).bands = P.bands := rfl

@[simp] theorem withRule_widthRule (P : ShorLoweringPolicy) (R : WidthRule) :
    (P.withRule R).widthRule = R := rfl

@[simp] theorem withRule_choose (P : ShorLoweringPolicy) (R : WidthRule) (n : ℕ) :
    (P.withRule R).choose n = P.choose n := rfl

theorem withRule_admissible {P : ShorLoweringPolicy} (h : P.Admissible) (R : WidthRule) :
    (P.withRule R).Admissible := h

/-- The same bands under another negation method. -/
def withNegation (P : ShorLoweringPolicy) (m : NegationMethod) : ShorLoweringPolicy :=
  { P with negation := m }

@[simp] theorem withNegation_bands (P : ShorLoweringPolicy) (m : NegationMethod) :
    (P.withNegation m).bands = P.bands := rfl

@[simp] theorem withNegation_widthRule (P : ShorLoweringPolicy) (m : NegationMethod) :
    (P.withNegation m).widthRule = P.widthRule := rfl

@[simp] theorem withNegation_negation (P : ShorLoweringPolicy) (m : NegationMethod) :
    (P.withNegation m).negation = m := rfl

@[simp] theorem withNegation_choose (P : ShorLoweringPolicy) (m : NegationMethod) (n : ℕ) :
    (P.withNegation m).choose n = P.choose n := rfl

theorem withNegation_admissible {P : ShorLoweringPolicy} (h : P.Admissible) (m : NegationMethod) :
    (P.withNegation m).Admissible := h

@[simp] theorem withRule_negation (P : ShorLoweringPolicy) (R : WidthRule) :
    (P.withRule R).negation = P.negation := rfl

theorem constPolicy_admissible {T : ToomCookTable} (h : T.Admissible) :
    (constPolicy T).Admissible := by
  simp [constPolicy, Admissible, h]

end ShorLoweringPolicy

/-! =========================================================
    The submission
========================================================= -/

/-- How a PhaseProduct policy submission reads the exponent at order finding.
This choice does not change the policy's arithmetic or its admissibility. -/
inductive SubmissionReadout where
  | coherent
  | semiclassical
  deriving BEq, Repr

def SubmissionReadout.label : SubmissionReadout → String
  | .coherent => "coherent"
  | .semiclassical => "semiclassical"

/-- Optional full order-finding choices, separate from the arithmetic policy so
existing `ShorPolicySubmission` constructors and patterns keep their shape. -/
structure SubmissionDesign where
  readout : SubmissionReadout := .coherent

/-- The design used when a policy does not opt in. -/
def SubmissionDesign.legacy : SubmissionDesign := {}

/-- A policy submission: each band is a `ShorLoweringSetup`, i.e. a table
*with* its C1–C4, exactly as a table submission is.

The only thing a policy adds on top of the per-band obligations a submitter
already knows how to discharge is `sorted`, which `decide` closes. -/
structure ShorPolicySubmission where
  /-- The bands, widest first: a threshold and the setup to use above it. -/
  bands  : List (ℕ × ShorLoweringSetup)
  /-- Thresholds strictly decrease. -/
  sorted : (bands.map Prod.fst).IsChain (· > ·)
  /-- How the compiler sizes working registers; the scan unless asked. -/
  widthRule : WidthRule := .scan
  /-- How a negation is built and charged; one qubit unless asked. -/
  negation : NegationMethod := .oneQubit

namespace ShorPolicySubmission

/-- The policy a submission denotes: its bands with the proofs forgotten. -/
def policy (s : ShorPolicySubmission) : ShorLoweringPolicy where
  bands := s.bands.map (fun b => ⟨b.1, b.2.table⟩)
  sorted := by simpa [List.map_map, Function.comp_def] using s.sorted
  widthRule := s.widthRule
  negation := s.negation

@[simp] theorem policy_widthRule (s : ShorPolicySubmission) :
    s.policy.widthRule = s.widthRule := rfl

@[simp] theorem policy_negation (s : ShorPolicySubmission) :
    s.policy.negation = s.negation := rfl

@[simp] theorem policy_bands (s : ShorPolicySubmission) :
    s.policy.bands = s.bands.map (fun b => ⟨b.1, b.2.table⟩) := rfl

/-- A policy submission's policy is admissible. This is the whole content of
the acceptance check for a policy: the per-band records already carry C1–C4,
and `sorted` is decidable. -/
theorem policy_admissible (s : ShorPolicySubmission) : s.policy.Admissible := by
  intro b hb
  rw [policy_bands, List.mem_map] at hb
  obtain ⟨a, _, rfl⟩ := hb
  exact a.2.table_admissible

/-- A table submission is the one-band policy submission at threshold `0`. -/
def ofSetup (s : ShorLoweringSetup) : ShorPolicySubmission where
  bands := [(0, s)]
  sorted := by simp

@[simp] theorem ofSetup_policy (s : ShorLoweringSetup) :
    (ofSetup s).policy = ShorLoweringPolicy.constPolicy s.table := rfl

end ShorPolicySubmission

/-! =========================================================
    The tree: a table chosen per call, not per width
========================================================= -/

namespace ShorLoweringPolicy

/-- The table of band number `i`, counted from the widest band. -/
def tableAt (P : ShorLoweringPolicy) (i : ℕ) : Option ToomCookTable :=
  (P.bands[i]?).map PolicyBand.table

/-- `T` is one of the policy's tables, at whatever width it is used.

This is what the per-call readiness of a tree plan (`PhaseLoweringOffersReady`)
asks of the table at a recursive step. A width-keyed choice supplies it
(`offers_of_choose`), and so does the band a tree node names (`offers_of_tableAt`). -/
def Offers (P : ShorLoweringPolicy) (T : ToomCookTable) : Prop :=
  ∃ b ∈ P.bands, b.table = T

theorem offers_of_choose {P : ShorLoweringPolicy} {n : ℕ} {T : ToomCookTable}
    (h : P.choose n = some T) : P.Offers T := by
  unfold choose at h
  rcases hb : P.bands.find? (fun b => decide (b.threshold ≤ n)) with _ | b
  · rw [hb] at h; exact absurd h (by simp)
  · rw [hb] at h
    exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using h⟩

theorem offers_of_tableAt {P : ShorLoweringPolicy} {i : ℕ} {T : ToomCookTable}
    (h : P.tableAt i = some T) : P.Offers T := by
  unfold tableAt at h
  rcases hb : P.bands[i]? with _ | b
  · rw [hb] at h; exact absurd h (by simp)
  · rw [hb] at h
    exact ⟨b, List.mem_of_getElem? hb, by simpa using h⟩

/-- Any table an admissible policy offers satisfies C2–C4. -/
theorem Admissible.of_offers {P : ShorLoweringPolicy} (hP : P.Admissible) {T : ToomCookTable}
    (h : P.Offers T) : T.Admissible := by
  obtain ⟨b, hb, rfl⟩ := h
  exact hP b hb

end ShorLoweringPolicy

/-- A choice of table for every call of the recursive phase product.

A policy answers "which table?" from the operand width, so every call at one
width gets the same answer. A tree answers it per call. One recursive step of
a table of arity `k` makes `q k = 2k - 1` calls, one at each phase-product
*checkpoint* of the table (its `phaseProduct` operations, numbered in program
order); each of them may continue differently, and two calls of equal width
need not agree. Checkpoints, not register slots, index the children: a table
may place all its checkpoints on one slot, as the shipped ones do.

The tables themselves still come from a policy's bands, which serve here as
the palette: a node names a band by its index, and each band carries its own
C1–C4 exactly as before. Nothing new is asked of a table.

* `leaf` stops: this call is the schoolbook grid.
* `bands` hands this call, and everything below it, to the width-keyed rule.
  A policy submission is the tree `bands`.
* `node band arity children` uses band `band`'s table at this call, whatever
  the width, and `children l` for the call at checkpoint `l` of that table.
  `arity` must be that table's number of checkpoints, `q k = 2k - 1`. If the
  band does not exist, the arity is wrong, or the table does not shrink the
  operands here, the call is a leaf: the shrink test stays, so termination
  is free and no side condition is added.

A tree is finite, and it is applied at every operand width. Below its leaves
the recursion has ended; below a `bands` node it continues as the policy
says. -/
inductive ShorLoweringTree where
  | leaf : ShorLoweringTree
  | bands : ShorLoweringTree
  | node (band arity : ℕ) (children : Fin arity → ShorLoweringTree) : ShorLoweringTree

namespace ShorLoweringTree

/-- Every node names an existing band and has one child per checkpoint of that
band's table: `q k = 2k - 1` of them for a table of arity `k`. A tree that
fails this still lowers correctly (the offending call is a leaf); the check is
there so that a submission means what it says. -/
def wellFormed (P : ShorLoweringPolicy) : ShorLoweringTree → Bool
  | leaf => true
  | bands => true
  | node band arity children =>
      (match P.tableAt band with
        | some T => decide (arity = q T.k)
        | none => false) &&
      (List.finRange arity).all fun i => (children i).wellFormed P

/-- Number of `node`s. -/
def nodes : ShorLoweringTree → ℕ
  | leaf => 0
  | bands => 0
  | node _ arity children => 1 + ((List.finRange arity).map fun i => (children i).nodes).sum

/-- Longest chain of `node`s. -/
def depth : ShorLoweringTree → ℕ
  | leaf => 0
  | bands => 0
  | node _ arity children => 1 + ((List.finRange arity).map fun i => (children i).depth).foldr max 0

@[simp] theorem wellFormed_leaf (P : ShorLoweringPolicy) : leaf.wellFormed P = true := rfl

@[simp] theorem wellFormed_bands (P : ShorLoweringPolicy) : bands.wellFormed P = true := rfl

end ShorLoweringTree

/-- A tree submission: the bands with their proofs, exactly as in a policy
submission, and the tree that says which band each call uses.

The acceptance check adds one decidable fact to a policy submission's:
`wellFormed`. Correctness of the lowered circuit is proved once, for every
tree and every operand width, in `Implementation/PhaseProduct/Tree.lean`. -/
structure ShorTreeSubmission where
  /-- The palette, and the rule `bands` nodes follow. -/
  bands : ShorPolicySubmission
  /-- Which band each call uses. -/
  tree : ShorLoweringTree
  /-- Every node names a band and has one child per checkpoint of its table. -/
  wellFormed : tree.wellFormed bands.policy = true

namespace ShorTreeSubmission

/-- The policy whose bands the tree draws from. -/
def policy (s : ShorTreeSubmission) : ShorLoweringPolicy := s.bands.policy

/-- A tree submission's palette is admissible: the per-band records carry
C1–C4. With `wellFormed` this is the whole content of the acceptance check. -/
theorem policy_admissible (s : ShorTreeSubmission) : s.policy.Admissible :=
  s.bands.policy_admissible

/-- A policy submission is the tree that defers to its bands everywhere. -/
def ofPolicy (s : ShorPolicySubmission) : ShorTreeSubmission where
  bands := s
  tree := .bands
  wellFormed := rfl

@[simp] theorem ofPolicy_policy (s : ShorPolicySubmission) : (ofPolicy s).policy = s.policy := rfl

@[simp] theorem ofPolicy_tree (s : ShorPolicySubmission) : (ofPolicy s).tree = .bands := rfl

end ShorTreeSubmission

end Shor
