import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.ShorVerification.Implementation.Readout.Lowering

/-!
# The design grammar (`DesignTree`)

The Lean mirror of the Rust `DesignTree` of Shared Interfaces v2: one `Node`
constructor carrying a kind and its parameters, and the nine connectors
`Seq, Ctrl, Adj, Repeat, Par, TreeNode, WindowStep, Module, Overlay{scope, form}`.

Nothing here is a price or a circuit: `Contract.lean` says what a node lowers
to and what it costs, `Connector/Statements.lean` says how the connectors
compose those facts, and `Registry.lean` collects the per-kind providers that
`design_sound` will quantify over.

Anchors in the existing library (never re-derived here):

* `Shor.AF.KickLower.KScope` (`Implementation/AF/KickLower.lean:238`) is the
  overlay scope;
* `Shor.AF.KickForm.Form` (`Implementation/AF/KickForm.lean:233`) is the
  overlay form;
* `Shor.MLowGate` (`Framework/AbstractMachine/MLowGate.lean:28`) is the target
  language (`Contract.lean`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## Widths -/

/-- The one width window every theorem of this namespace is stated over. -/
def inRange (n : ℕ) : Prop := 128 ≤ n ∧ n ≤ 16384

instance (n : ℕ) : Decidable (inRange n) := inferInstanceAs (Decidable (_ ∧ _))

theorem inRange_min : inRange 128 := by decide
theorem inRange_max : inRange 16384 := by decide
theorem not_inRange_below : ¬ inRange 127 := by decide
theorem not_inRange_above : ¬ inRange 16385 := by decide

/-! ## Grammar pieces -/

/-- The overlay scope of v2's `Overlay{scope, form}`: the library's `KScope`. -/
abbrev KScope := Shor.AF.KickLower.KScope

/-- The overlay form of v2's `Overlay{scope, form}`: the library's kick `Form`. -/
abbrev Form := Shor.AF.KickForm.Form

/-- A provider slot name (`AdderSlot`, `ModMulSlot`, `MultiplierTopologySlot`, …). -/
structure SlotId where
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- A window schedule: how many windows, how wide, over how many exponent bits. -/
structure WindowSpec where
  windows : ℕ
  windowBits : ℕ
  exponentBits : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A node's parameters. Open by design: a provider reads the fields it needs
and its `WellFormed` predicate pins the rest. -/
structure Params where
  nats : List ℕ := []
  rats : List ℚ := []
  flags : List Bool := []
  tag : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- One constructor per node kind, plus `provider` as the open slot for kinds
added by other workstreams. Every kind needs its own `node_sound_<kind>`
(owner ruling 2026-12-27: a Lean validator per subroutine). -/
inductive NodeKind
  | ppLeaf | ppLeafCtrl | bandStep | ptp | shave | adder | negate | qft
  | comparator | lookup | synthesis | overlay | multiplier | leafForm
  | readoutTail | mbQftA | mbQftB
  | provider (id : String)
  deriving DecidableEq, Repr, Inhabited

/-- **The design grammar.** `node` plus the nine v2 connectors. -/
inductive DesignTree
  | node (k : NodeKind) (p : Params)
  | seq (a b : DesignTree)
  | ctrl (a : DesignTree)
  | adj (a : DesignTree)
  | «repeat» (k : ℕ) (a : DesignTree)
  | par (a b : DesignTree)
  | treeNode (own : DesignTree) (cs : List DesignTree)
  | windowStep (w : WindowSpec) (a : DesignTree)
  | «module» (slot : SlotId) (a : DesignTree)
  | overlay (scope : KScope) (f : Form) (a : DesignTree)
  deriving Inhabited

namespace DesignTree

/-- `Repeat` without the keyword quotes. -/
abbrev rep (k : ℕ) (a : DesignTree) : DesignTree := DesignTree.«repeat» k a

/-- `Module` without the keyword quotes. -/
abbrev mod (slot : SlotId) (a : DesignTree) : DesignTree := DesignTree.«module» slot a

mutual

/-- The node kinds a tree mentions. The registry must cover all of them. -/
def kinds : DesignTree → List NodeKind
  | .node k _ => [k]
  | .seq a b => kinds a ++ kinds b
  | .ctrl a => kinds a
  | .adj a => kinds a
  | .«repeat» _ a => kinds a
  | .windowStep _ a => kinds a
  | .«module» _ a => kinds a
  | .overlay _ _ a => kinds a
  | .par a b => kinds a ++ kinds b
  | .treeNode own cs => kinds own ++ kindsList cs

/-- `kinds` over a child list. -/
def kindsList : List DesignTree → List NodeKind
  | [] => []
  | c :: cs => kinds c ++ kindsList cs

end

mutual

/-- Number of constructors, for structural measures. -/
def size : DesignTree → ℕ
  | .node _ _ => 1
  | .seq a b => 1 + size a + size b
  | .ctrl a => 1 + size a
  | .adj a => 1 + size a
  | .«repeat» _ a => 1 + size a
  | .windowStep _ a => 1 + size a
  | .«module» _ a => 1 + size a
  | .overlay _ _ a => 1 + size a
  | .par a b => 1 + size a + size b
  | .treeNode own cs => 1 + size own + sizeList cs

/-- `size` over a child list. -/
def sizeList : List DesignTree → ℕ
  | [] => 0
  | c :: cs => size c + sizeList cs

end

end DesignTree

/-! ## The lowering context -/

/-- What a node is lowered in: the control flag, the live set, the slot
capacities, the error budget split, the multiplicity of the site in the run,
and the width, which is always in range. -/
structure Ctx where
  controlled : Bool := false
  live : Finset ℕ := ∅
  capacity : SlotId → ℕ := fun _ => 0
  eps : ℚ := 0
  delta : ℚ := 1 / 100
  mult : ℕ := 1
  n : ℕ
  hn : inRange n

end ForShor.Lowering.Tree
