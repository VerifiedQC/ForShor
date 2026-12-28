import ForShor.Lowering.Tree.Grammar

/-!
# `NodeContract`: exact construction, exact cost, interface

One node of a `DesignTree` is validated by three things, as the owner ruling of
2026-12-27 requires of every subroutine:

1. **exact construction** — the circuit it lowers to, in the library's own
   target language `Shor.MLowGate`
   (`Framework/AbstractMachine/MLowGate.lean:28`), which extends `Shor.LowGate`
   (`LowGate.lean:23`) by mid-circuit measurement and record-controlled phases;
2. **exact cost** — `Cost`, mirroring the v2 Rust `Cost`: `tExact : ℚ`,
   `toffoli : ℕ`, `peakQubits : ℕ` and `errorItems`, each item carrying
   `unit : OperatorNorm | HalfDiamond` and an exact rational value;
3. **interface** — input/output live registers, clean and dirty borrows, and
   whether a controlled form exists, with its own contract.

Costs are read off the library's own walks, never off a Rust formula:

* qubits: `Shor.MLowGate.peakQubitsFor` (`Implementation/Readout/Lowering.lean:235`),
  which is `QubitCount.peak` (`Implementation/QubitCount/Statement.lean:135`) on
  the unitary parts;
* Toffoli: the `GateResources` walk of `Shor.LowGate.resources` under
  `shorGateResourceModelFor` (`Framework/Gatecount/ResourceModel.lean:83,417`);
* rotations: the angles of the `Phase` gates of the construction
  (`Shor.Angle = ℚ`, `AbstractMachine/Angle.lean:16`), priced by a `CostEnv`.

`CostEnv.tOfAngle` is the **sampled-average** expected T of one rotation at a
precision (owner ruling 2026-12-27); it is an argument, never a literal here,
and the future per-angle certification replaces the instance, not this file.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## Costs -/

/-- The unit of an error item. -/
inductive ErrUnit
  | OperatorNorm
  | HalfDiamond
  deriving DecidableEq, Repr, Inhabited

/-- One ledger item: an exact rational in a stated unit. -/
structure ErrorItem where
  name : String
  unit : ErrUnit
  value : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- The v2 `Cost`. `tExact` is exact and rational: it is rounded up once, at the
root, never per node. -/
structure Cost where
  tExact : ℚ := 0
  toffoli : ℕ := 0
  peakQubits : ℕ := 0
  errorItems : List ErrorItem := []
  deriving DecidableEq, Repr, Inhabited

namespace Cost

/-- Sequential cost: counts add, peak is the max, items concatenate. -/
def seq (a b : Cost) : Cost where
  tExact := a.tExact + b.tExact
  toffoli := a.toffoli + b.toffoli
  peakQubits := max a.peakQubits b.peakQubits
  errorItems := a.errorItems ++ b.errorItems

/-- Disjoint-parallel cost: counts add, and the qubits **add** (the `conn_par`
law: Q = sum over the parallel windows + max over the serial parts; with two
parts and no serial remainder this is the sum). -/
def par (a b : Cost) : Cost where
  tExact := a.tExact + b.tExact
  toffoli := a.toffoli + b.toffoli
  peakQubits := a.peakQubits + b.peakQubits
  errorItems := a.errorItems ++ b.errorItems

/-- `k` repetitions: counts scale, peak is unchanged, the items repeat. -/
def rep (k : ℕ) (a : Cost) : Cost where
  tExact := k * a.tExact
  toffoli := k * a.toffoli
  peakQubits := a.peakQubits
  errorItems := (List.replicate k a.errorItems).flatten

@[simp] theorem seq_tExact (a b : Cost) : (seq a b).tExact = a.tExact + b.tExact := rfl
@[simp] theorem seq_toffoli (a b : Cost) : (seq a b).toffoli = a.toffoli + b.toffoli := rfl
@[simp] theorem seq_peak (a b : Cost) :
    (seq a b).peakQubits = max a.peakQubits b.peakQubits := rfl
@[simp] theorem seq_err (a b : Cost) :
    (seq a b).errorItems = a.errorItems ++ b.errorItems := rfl

/-- Associativity of sequential cost: the fold does not depend on the bracketing. -/
theorem seq_assoc (a b c : Cost) : seq (seq a b) c = seq a (seq b c) := by
  simp [seq, add_assoc, max_assoc, List.append_assoc]

end Cost

/-! ## Walks over the construction -/

/-- The `GateResources` of a measured circuit: the library's `LowGate.resources`
on the unitary parts, nothing for a measure-and-reset, one `rz` for a
record-controlled phase (it is charged exactly as a `Phase`). -/
def resourcesM (M : LowGateResourceModel) : MLowGate → GateResources
  | .unitary g => LowGate.resources M g
  | .seq a b => GateResources.seq (resourcesM M a) (resourcesM M b)
  | .measureReset _ => {}
  | .ffPhase _ _ => { rz := 1 }

/-- The Toffoli count of a construction, under the negation method `m`. -/
def toffoliCount (m : NegationMethod) (g : MLowGate) : ℕ :=
  (resourcesM (shorGateResourceModelFor m) g).toffoli

/-- The multiset of rotation angles of a low-level circuit: one entry per
`Phase`, negated under an adjoint. Arithmetic primitives are not rotations;
their cost is the `GateResources` walk. -/
def rotationAngles : LowGate → Multiset ℚ
  | .Phase _ a => {a}
  | .seq u v => rotationAngles u + rotationAngles v
  | .adj u => (rotationAngles u).map (fun a => -a)
  | _ => 0

/-- **An angle that the target gate set realises exactly**: a multiple of `π/4`
(`Angle` is the coefficient of `π`), i.e. `Z`, `S`, `T` and their adjoints. These are the
phases a Clifford+T target applies with no synthesis error; every other angle is approximated,
and owes an error item. -/
def ExactAngle (a : Angle) : Prop := ∃ k : ℤ, a = (k : ℚ) / 4

theorem exactAngle_iff {a : Angle} : ExactAngle a ↔ ∃ k : ℤ, a = (k : ℚ) / 4 := Iff.rfl

theorem exactAngle_zero : ExactAngle 0 := ⟨0, by norm_num⟩

theorem exactAngle_quarter : ExactAngle (1 / 4) := ⟨1, by norm_num⟩

theorem exactAngle_neg {a : Angle} (h : ExactAngle a) : ExactAngle (-a) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by push_cast; ring⟩

/-- A third of a turn is NOT an exact angle: it is not a multiple of `π/4`, so a target gate set
of `Clifford+T` only approximates it, and it owes an error item. -/
theorem exactAngle_third_false : ¬ ExactAngle (1 / 3) := by
  rintro ⟨k, h⟩
  have h4 : (4 : ℚ) = 3 * (k : ℚ) := by
    field_simp at h
    linarith
  have : (4 : ℤ) = 3 * k := by exact_mod_cast h4
  omega

/-- **An exact low gate**: every leaf it applies is realised exactly by the target gate set.
`H`, `X`, `CNOT`, `Toffoli`, the arithmetic primitives `AddScaled`/`Negate`, the shifts,
extensions, deallocations and `RadixReverse` are all exact — they are costed by the
`GateResources` walk and never synthesised — and a `Phase` is exact exactly when its angle is a
multiple of `π/4` (`ExactAngle`: `Z`, `S`, `T` and their adjoints). An approximated rotation is
NOT in the class: it keeps its error item. These are the unitaries `CostEnv.errSound_exact`
declares exact. -/
def ExactLow : LowGate → Prop
  | .id => True
  | .seq u v => ExactLow u ∧ ExactLow v
  | .adj u => ExactLow u
  | .Phase _ a => ExactAngle a
  | _ => True

theorem exactLow_id : ExactLow .id := trivial

/-- A `T` gate is exact (`π/4`). -/
theorem exactLow_phase_quarter (q : ℕ) : ExactLow (.Phase q (1 / 4)) := exactAngle_quarter

/-- A third-of-a-turn rotation is not. -/
theorem exactLow_phase_third_false (q : ℕ) : ¬ ExactLow (.Phase q (1 / 3)) := exactAngle_third_false

theorem exactLow_seq {u v : LowGate} : ExactLow (.seq u v) ↔ ExactLow u ∧ ExactLow v := Iff.rfl

theorem exactLow_adj {u : LowGate} : ExactLow (.adj u) ↔ ExactLow u := Iff.rfl

/-- A rotation-free gate is exact: it has no `Phase` leaf at all. -/
theorem exactLow_of_rotationAngles_zero : ∀ {u : LowGate}, rotationAngles u = 0 → ExactLow u := by
  intro u
  induction u with
  | seq a b ia ib =>
    intro h
    simp only [rotationAngles] at h
    have h' : rotationAngles a = 0 ∧ rotationAngles b = 0 := by
      constructor <;>
        [exact Multiset.eq_zero_of_subset_zero (h ▸ Multiset.subset_of_le (Multiset.le_add_right _ _));
         exact Multiset.eq_zero_of_subset_zero (h ▸ Multiset.subset_of_le (Multiset.le_add_left _ _))]
    exact ⟨ia h'.1, ib h'.2⟩
  | adj a ia =>
    intro h
    simp only [rotationAngles, Multiset.map_eq_zero] at h
    exact ia h
  | Phase q a =>
    intro h
    simp only [rotationAngles] at h
    exact absurd h (by simp)
  | _ => intro _; trivial

/-- `rotationAngles` for a measured circuit. A record-controlled phase is a
rotation whose angle is only fixed by the record, so it is listed as `0` and
priced by the channel layer, not here. -/
def rotationAnglesM : MLowGate → Multiset ℚ
  | .unitary g => rotationAngles g
  | .seq a b => rotationAnglesM a + rotationAnglesM b
  | .measureReset _ => 0
  | .ffPhase _ _ => {0}

/-- The adjoint of a construction, when it has one: `LowGate.adj` on the unitary
parts, in reverse order. A measured part has none — this is the
`E:adjoint-of-measurement` refusal, as a `none`. -/
def adjM : MLowGate → Option MLowGate
  | .unitary g => some (.unitary (.adj g))
  | .seq a b =>
      match adjM a, adjM b with
      | some a', some b' => some (.seq b' a')
      | _, _ => none
  | .measureReset _ => none
  | .ffPhase _ _ => none

/-- Is the construction free of measurement (so coherent, so controllable)? -/
def coherentM : MLowGate → Bool
  | .unitary _ => true
  | .seq a b => coherentM a && coherentM b
  | .measureReset _ => false
  | .ffPhase _ _ => false

/-- **Well-formedness of the forward qubit walk** from the live set `L`: every
unitary part is `QubitCount.WellFormed` in the forward direction
(`Implementation/QubitCount/Proofs/Walk.lean:26`) — each extension activates
qubits that are not live, each deallocation releases qubits that are, and each
primitive acts on live qubits only. A measured part (`measureReset`, `ffPhase`)
is walked by `insert`, which can never be ill formed, so it carries no condition.

This is the hypothesis of the library's reversal theorem `QubitCount.reverse`
(`Walk.lean:138`). Without it the peak walk is not a qubit count: deallocating a
qubit that is not live and then re-allocating it (the adjoint) makes the
adjoint's peak exceed the body's (`Connector/Refuted.lean`). Every lowering the
library builds is well formed (`TreePeak.lean:43`, `QFT.lean:277`,
`Unsigned.lean:75`, `Lowering.lean:124`), so this is an obligation every real
provider already meets; a dirty-borrowed qubit is live, so it must be in the
entry live set, never re-allocated. -/
def wfM : MLowGate → Finset ℕ → Prop
  | .unitary g, L => QubitCount.WellFormed g true L
  | .seq a b, L => wfM a L ∧ wfM b (MLowGate.after a L)
  | .measureReset _, _ => True
  | .ffPhase _ _, _ => True

/-- `k`-fold repetition of a construction. -/
def repM : ℕ → MLowGate → MLowGate
  | 0, _ => .unitary .id
  | k + 1, g => .seq g (repM k g)

/-! ## The pricing environment -/

/-- What turns a construction into a price, and what makes an error ledger sound
for it. Every field is an argument: this file never names a number.

`errSound` is the hook for the channel layer: the laws
below are exactly what the connector lemmas consume, and its concrete instance must
discharge them. Until that instance exists, every `Sat` fact is relative to a
`CostEnv`, which is an honest S4 statement and never an S5 one. -/
structure CostEnv where
  /-- The negation method the peak and resource walks are taken under. -/
  negation : NegationMethod
  /-- The expected T of one rotation at the given angle: the sampled average of
  the pinned klmpp-fast panel (owner ruling 2026-12-27), as an exact rational. -/
  tOfAngle : ℚ → ℚ
  /-- The T charged per Toffoli (or per AND, in the chosen convention). -/
  tOfToffoli : ℚ
  /-- A rotation and its inverse cost the same. -/
  tOfAngle_neg : ∀ a, tOfAngle (-a) = tOfAngle a
  /-- The error ledger `e` accounts for the construction `g`. -/
  errSound : List ErrorItem → MLowGate → Prop
  /-- An exact circuit carries no item. -/
  errSound_id : errSound [] (.unitary .id)
  /-- An EXACT unitary (`ExactLow`: no leaf is synthesised — every `Phase` it applies is a
  multiple of `π/4`) carries no item: only an approximated rotation can owe an error item.
  This is restricted to `ExactLow`; it does NOT say that every unitary is exact. The channel
  instance (`channelCostEnv`) discharges it from an ideal substitution that fixes every exact
  leaf. -/
  errSound_exact : ∀ {u : LowGate}, ExactLow u → errSound [] (.unitary u)
  /-- Staging concatenates ledgers. -/
  errSound_seq : ∀ {e f : List ErrorItem} {a b : MLowGate},
    errSound e a → errSound f b → errSound (e ++ f) (.seq a b)
  /-- An adjoint carries the same ledger as its body. -/
  errSound_adj : ∀ {e : List ErrorItem} {a h : MLowGate},
    errSound e a → adjM a = some h → errSound e h

/-! ## `Sat`: the exact cost of an exact construction -/

/-- **`Sat E L c g`: the cost `c` is exactly the cost of the construction `g`,
run from the live set `L`.** Peak qubits and Toffolis are the library's walks;
`tExact` is the Toffoli charge plus the sampled-average charge of each rotation
of the construction; the error items account for `g`. -/
structure Sat (E : CostEnv) (L : Finset ℕ) (c : Cost) (g : MLowGate) : Prop where
  peak_eq : c.peakQubits = MLowGate.peakQubitsFor E.negation g L
  toffoli_eq : c.toffoli = toffoliCount E.negation g
  texact_eq :
    c.tExact = E.tOfToffoli * (c.toffoli : ℚ) + ((rotationAnglesM g).map E.tOfAngle).sum
  err_sound : E.errSound c.errorItems g

/-! ## The contract of one node -/

/-- The three parts a node provider must exhibit: construction (`den`), cost
(`toffoli`, `andCount`, `rotations`, `tExact`, `peak`, `err`) and interface
(`inLive`, `outLive`, borrows, control and adjoint flags). -/
structure CoreContract where
  /-- EXACT CONSTRUCTION: the circuit the node lowers to. -/
  den : MLowGate
  /-- Interface: the live registers it is entered with. -/
  inLive : Finset ℕ
  /-- Interface: the live registers it leaves behind. -/
  outLive : Finset ℕ
  /-- Interface: clean ancillas borrowed and returned. -/
  cleanBorrow : ℕ := 0
  /-- Interface: dirty qubits borrowed and restored. -/
  dirtyBorrow : ℕ := 0
  /-- Interface: is this the controlled form? -/
  controlled : Bool := false
  /-- Interface: does it return its workspace clean? -/
  clean : Bool := true
  /-- Interface: are dirty borrows restored? -/
  dirtyRestored : Bool := true
  /-- Interface: is the phase it applies exact (no synthesis error)? -/
  phaseExact : Bool := true
  /-- Interface: measurement-free, so controllable. -/
  coherent : Bool := true
  /-- Interface: has an adjoint. -/
  adjointable : Bool := true
  /-- EXACT COST: peak qubits from a live set. -/
  peak : Finset ℕ → ℕ
  /-- EXACT COST: Toffolis. -/
  toffoli : ℕ := 0
  /-- EXACT COST: AND gates (the uncomputed-measurement form of a Toffoli). -/
  andCount : ℕ := 0
  /-- EXACT COST: the rotation angles charged. -/
  rotations : Multiset ℚ := 0
  /-- EXACT COST: expected T, exact and rational, rounded only at the root. -/
  tExact : ℚ := 0
  /-- EXACT COST: the error ledger items. -/
  err : List ErrorItem := []

/-- A node contract, with the controlled form's own contract when there is one.
(v2 writes this as the field `ctrl? : Option NodeContract`; Lean structures are
not recursive, so the controlled form carries a `CoreContract`, which is the
same data without a further `ctrl?`.) -/
structure NodeContract extends CoreContract where
  ctrl? : Option CoreContract := none

namespace CoreContract

/-- The cost a contract claims, at its own entry live set. -/
def cost (c : CoreContract) : Cost where
  tExact := c.tExact
  toffoli := c.toffoli
  peakQubits := c.peak c.inLive
  errorItems := c.err

end CoreContract

/-- **The validator obligation of one subroutine.** `Honours E c` says the
contract `c` is true of its own construction: the cost is exactly the cost of
`c.den` (`Sat`), the interface facts (live sets, cleanliness, coherence,
adjointability) hold of `c.den`, the peak function is the library's walk, and
that walk is well formed (`wfM`).
This is what `node_sound_<kind>` proves for every provider. -/
structure Honours (E : CostEnv) (c : CoreContract) : Prop where
  /-- exact cost of the exact construction -/
  cost_exact : Sat E c.inLive c.cost c.den
  /-- the peak field is the library's walk, at every live set -/
  peak_def : ∀ L, c.peak L = MLowGate.peakQubitsFor E.negation c.den L
  /-- the declared output live set is the walk's -/
  live_out : MLowGate.after c.den c.inLive = c.outLive
  /-- a coherent node really is measurement-free -/
  coherent_spec : c.coherent = true → coherentM c.den = true
  /-- an adjointable node is coherent and has an adjoint -/
  adjointable_spec : c.adjointable = true → c.coherent = true ∧ (adjM c.den).isSome = true
  /-- a clean node returns the live set it was entered with -/
  clean_spec : c.clean = true → c.outLive = c.inLive
  /-- the construction's qubit walk is well formed from the entry live set, so
  its peak is a qubit count and its adjoint walks back through the same peak
  (`wfM`; see `Connector/Refuted.lean` for the forms that fail without it) -/
  wf_den : wfM c.den c.inLive

end ForShor.Lowering.Tree
