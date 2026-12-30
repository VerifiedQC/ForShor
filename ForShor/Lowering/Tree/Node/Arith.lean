import ForShor.Lowering.Tree.Node.Template
import ForShor.Lowering.Tree.Registry
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.AF.Proofs.Adder

/-!
# Node lemmas for the arithmetic and structural primitives

The `node_sound_*` validators of the adder, the negation (both methods), the op-level Cuccaro
ripple-carry adder and the seven structural families, each instantiating
`Node/Template.lean`'s `NodeSoundStatement` at every width in `inRange`, for every `CostEnv`.

Two levels of adder live in the library and both get a node:

* the **gate-level** adder `LowGate.AddScaled dst src neg sh` and negation `LowGate.Negate r`,
  whose construction is the library's primitive and whose cost is the resource model's own walk
  (`addScaledResources` = one Cuccaro modulo adder of width `w - sh`; `negateResourcesFor` for
  the two negation methods). These are stated conventions of the resource model, so the cost
  claim is exactly "the walk's value", never a re-derived formula, and never a proved
  decomposition: the concrete Gidney increment lives outside this repository;
* the **op-level** Cuccaro halves `AF.majHalf`/`AF.umaHalf`/`AF.addNoCarry`, whose circuit IS
  built in Lean out of CNOT and Toffoli and whose action is proved (`addNoCarry_run`,
  `depart_run`). That node therefore carries a real construction claim and a Toffoli count
  counted from its own op list.

Every construction here is rotation-free, so each node's error half is discharged by the
restricted `CostEnv.errSound_exact` field (`Contract.lean`), never by assuming that every
unitary is exact. Concrete witnesses at `Shor.Model.qs`, including under `channelCostEnv`, are
in `NonVacuity.lean` (`NonVacuityArith`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The contract of a clean, coherent construction `g` entered with live set `L`. -/
def unitaryNodeContract (E : CostEnv) (g : MLowGate) (L : Finset ℕ) : CoreContract where
  den := g
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation g L'
  toffoli := toffoliCount E.negation g
  rotations := rotationAnglesM g
  tExact := E.tOfToffoli * (toffoliCount E.negation g : ℚ) + ((rotationAnglesM g).map E.tOfAngle).sum
  err := []

/-! ## The gate-level shifted adder -/

/-- The operands of a shifted add at each width. -/
structure AddRegs where
  dst : ℕ → ExtReg
  src : ℕ → ExtReg
  negSrc : Bool
  shift : ℕ → ℕ

/-- Admissibility of an adder node: both operands live. -/
def addWf (R : AddRegs) (_p : Params) (ctx : Ctx) : Prop :=
  regQubitSet (R.dst ctx.n).active ⊆ ctx.live ∧ regQubitSet (R.src ctx.n).active ⊆ ctx.live

/-- The adder node: `LowGate.AddScaled`. Its controlled form is the same gate under a control
qubit, which the library does not build, so `ctrl? = none` and the node lemma states that
refusal. -/
def addContract (E : CostEnv) (R : AddRegs) (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (LowGate.AddScaled (R.dst ctx.n) (R.src ctx.n) R.negSrc (R.shift ctx.n)))
      ctx.live with
    ctrl? := none }

/-! ## Negation, both methods -/

/-- The register negated at each width. -/
structure NegRegs where
  r : ℕ → ExtReg

/-- The negation node: `LowGate.Negate`. The cost depends on `E.negation`
(`oneQubit` = Gidney's single-ancilla increment, `scratch` = the Cuccaro adder against a clean
constant-one register), and so does the peak walk's scratch charge. -/
def negContract (E : CostEnv) (R : NegRegs) (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E (.unitary (LowGate.Negate (R.r ctx.n))) ctx.live with
    ctrl? := none }

/-! ## The op-level Cuccaro ripple-carry adder -/

/-- The wires of an op-level Cuccaro adder at each width: two equal-length qubit lists and the
carry-in wire. -/
structure CuccaroWires where
  A : ℕ → List ℕ
  B : ℕ → List ℕ
  cin : ℕ → ℕ

/-- Admissibility: equal, non-empty operand lists, all wires distinct, and all of them live. -/
def cuccaroWf (W : CuccaroWires) (_p : Params) (ctx : Ctx) : Prop :=
  (W.A ctx.n).length = (W.B ctx.n).length ∧ 0 < (W.A ctx.n).length ∧
    (W.cin ctx.n :: (W.A ctx.n ++ W.B ctx.n)).Nodup ∧
    (W.cin ctx.n :: (W.A ctx.n ++ W.B ctx.n)).toFinset ⊆ ctx.live

/-- The op-level adder node: the lowering of `AF.addNoCarry` through `AF.lowerOps`, which is a
Lean-built CNOT/Toffoli circuit. -/
def cuccaroContract (E : CostEnv) (Lw : PhaseProductLowerer) (W : CuccaroWires)
    (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (AF.lowerOps Lw (AF.addNoCarry (W.A ctx.n) (W.B ctx.n) (W.cin ctx.n))))
      ctx.live with
    ctrl? := none }

/-! ## Structural primitives -/

/-- A structural primitive at each width: shift, extension, deallocation or radix reversal. -/
structure StructRegs where
  gate : ℕ → LowGate

/-- The structural node: whatever primitive `gate n` is, with the walk's own peak and the
resource model's own counts. The node lemmas are stated for the seven families the grammar uses
(`ShiftL`, `ShiftR`, `zeroExtend`, `signExtend`, `zeroDealloc`, `signDealloc`,
`RadixReverse`), and for those only: `StructFamily` names them. -/
def structContract (E : CostEnv) (S : StructRegs) (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E (.unitary (S.gate ctx.n)) ctx.live with
    ctrl? := none }



/-! ## The generic core

One lemma turns an EXACT (rotation-free, `ExactLow`) low gate whose qubit walk is well formed
into a node that `Honours` its own contract, under every `CostEnv`. The error half is the
restricted field `CostEnv.errSound_exact`: a rotation-free gate is not synthesised, so it owes
no error item. Nothing here assumes that a rotation is exact. -/

theorem honours_unitary_exact (E : CostEnv) {g : LowGate} (hx : ExactLow g) (L : Finset ℕ)
    (hw : QubitCount.WellFormed g true L) (ha : QubitCount.after g true L = L) :
    Honours E (unitaryNodeContract E (.unitary g) L) where
  cost_exact := ⟨rfl, rfl, rfl, E.errSound_exact hx⟩
  peak_def := fun _ => rfl
  live_out := ha
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := hw

/-- The moving variant: the node leaves the walk's live set behind (`clean := false`), which is
what an extension or a deallocation does. -/
theorem honours_unitary_exact_move (E : CostEnv) {g : LowGate} (hx : ExactLow g) (L : Finset ℕ)
    (hw : QubitCount.WellFormed g true L) :
    Honours E { unitaryNodeContract E (.unitary g) L with
      outLive := MLowGate.after (.unitary g) L, clean := false } where
  cost_exact := ⟨rfl, rfl, rfl, E.errSound_exact hx⟩
  peak_def := fun _ => rfl
  live_out := rfl
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun h => by cases h
  wf_den := hw

/-! ## Each construction of this file is exact

`AddScaled`, `Negate`, the shifts, the extensions, the deallocations and `RadixReverse` apply no
`Phase` at all, and the op-level Cuccaro circuit is built from CNOT and Toffoli alone. So every
node below meets `ExactLow` and uses `CostEnv.errSound_exact`, never a global exactness
assumption. (A synthesised rotation is outside the class and keeps its error item; an exactly
realised Clifford+T phase is inside it, by `ExactAngle`.) -/

theorem exactLow_addScaled (dst src : ExtReg) (ng : Bool) (sh : ℕ) :
    ExactLow (.AddScaled dst src ng sh) := trivial

theorem exactLow_negate (r : ExtReg) : ExactLow (.Negate r) := trivial

theorem exactLow_shiftL (r : ExtReg) (n : ℕ) : ExactLow (.ShiftL r n) := trivial
theorem exactLow_shiftR (r : ExtReg) (n : ℕ) : ExactLow (.ShiftR r n) := trivial
theorem exactLow_zeroExtend (r : ExtReg) (n : ℕ) : ExactLow (.zeroExtend r n) := trivial
theorem exactLow_signExtend (r : ExtReg) (n : ℕ) : ExactLow (.signExtend r n) := trivial
theorem exactLow_zeroDealloc (r : ExtReg) (n : ℕ) : ExactLow (.zeroDealloc r n) := trivial
theorem exactLow_signDealloc (r : ExtReg) (n : ℕ) : ExactLow (.signDealloc r n) := trivial
theorem exactLow_radixReverse (r : Reg) (n : ℕ) : ExactLow (.RadixReverse r n) := trivial

/-! ## The gate-level shifted adder -/

/-- **The adder node, for every `CostEnv`.** `LowGate.AddScaled` is a PRIMITIVE of the target
language: its circuit is not built in Lean, and its gate-level counts
(`addScaledResources` = one Cuccaro modulo adder of width `shiftedAddWidth`) are the resource
model's STATED CONVENTION, not a proved decomposition — the concrete circuit lives outside this
repository. What is proved here is that the contract's cost is exactly the library's own walk
over that model, that the walk is well formed, and that the interface facts hold. When
`shift ≥ dst.width` the model charges `0` Toffoli and one clean ancilla; the statement holds
there too, with no side condition. -/
theorem node_sound_adder (E : CostEnv) (R : AddRegs) :
    NodeSoundStatement E (addWf R) (addContract E R) := by
  intro p ctx hw
  have hs : LowGate.usedQubits (LowGate.AddScaled (R.dst ctx.n) (R.src ctx.n) R.negSrc (R.shift ctx.n)) ⊆ ctx.live :=
    Finset.union_subset hw.1 hw.2
  exact honours_unitary_exact E (exactLow_addScaled ..) _ hs (Finset.union_eq_left.mpr hs)

theorem node_adder_toffoli (E : CostEnv) (R : AddRegs) (p : Params) (ctx : Ctx) :
    (addContract E R p ctx).toffoli =
      2 * shiftedAddWidth (R.dst ctx.n).width (R.shift ctx.n) - 3 := rfl

theorem node_adder_peak (E : CostEnv) (R : AddRegs) (p : Params) (ctx : Ctx)
    (hw : addWf R p ctx) :
    (addContract E R p ctx).peak ctx.live = ctx.live.card + 1 := by
  have hs : LowGate.usedQubits (LowGate.AddScaled (R.dst ctx.n) (R.src ctx.n) R.negSrc (R.shift ctx.n)) ⊆ ctx.live :=
    Finset.union_subset hw.1 hw.2
  show QubitCount.peak (QubitCount.scratchFor E.negation) (LowGate.AddScaled ..) true ctx.live = _
  simp only [QubitCount.peak]
  rw [Finset.union_eq_left.mpr hs]
  rfl

theorem node_adder_ctrl (E : CostEnv) (R : AddRegs) :
    NodeCtrlSoundStatement E (addWf R) (addContract E R) := by
  intro p ctx _ c hc
  exact absurd hc (by simp [addContract])

theorem node_adder_rot_err (E : CostEnv) (R : AddRegs) (p : Params) (ctx : Ctx) :
    (addContract E R p ctx).rotations = 0 ∧ (addContract E R p ctx).err = [] ∧
      (addContract E R p ctx).ctrl? = none := ⟨rfl, rfl, rfl⟩

/-! ## The negation method does not change the adder -/

theorem node_adder_negation_irrelevant (E : CostEnv) (R : AddRegs) (m : NegationMethod)
    (p : Params) (ctx : Ctx) :
    (addContract {E with negation := m} R p ctx).toffoli = (addContract E R p ctx).toffoli := rfl

theorem node_adder_negation_irrelevant_peak (E : CostEnv) (R : AddRegs) (m : NegationMethod)
    (p : Params) (ctx : Ctx) (L : Finset ℕ) :
    (addContract {E with negation := m} R p ctx).peak L = (addContract E R p ctx).peak L := rfl

/-! ## Negation, both methods

The literal Toffoli count under `oneQubit` is a parity split (`12w-28` for even `w`,
`10w-18` for odd), exactly as the resource model states it. -/

/-- Admissibility of the negation node: the negated register is live. -/
def negWf (R : NegRegs) (_p : Params) (ctx : Ctx) : Prop :=
  regQubitSet (R.r ctx.n).active ⊆ ctx.live

/-- **The negation node, for every `CostEnv` and both negation methods at once.** As for the
adder, `LowGate.Negate`'s gate-level counts (`negateResourcesFor`: Gidney's single-ancilla
increment under `oneQubit`, the Cuccaro form under `scratch`) are the resource model's stated
convention, not a proved decomposition. The cost is the walk's value under `E.negation`, and so
is the peak's scratch charge. -/
theorem node_sound_negate (E : CostEnv) (R : NegRegs) :
    NodeSoundStatement E (negWf R) (negContract E R) := by
  intro p ctx hw
  have hs : LowGate.usedQubits (LowGate.Negate (R.r ctx.n)) ⊆ ctx.live := hw
  exact honours_unitary_exact E (exactLow_negate _) _ hs (Finset.union_eq_left.mpr hs)

theorem node_negate_walk_toffoli (E : CostEnv) (R : NegRegs) (p : Params) (ctx : Ctx) :
    (negContract E R p ctx).toffoli = (negateResourcesFor E.negation (R.r ctx.n)).toffoli := rfl

theorem node_negate_peak (E : CostEnv) (R : NegRegs) (p : Params) (ctx : Ctx)
    (hw : negWf R p ctx) :
    (negContract E R p ctx).peak ctx.live =
      ctx.live.card + negationScratch E.negation (R.r ctx.n).width := by
  have hs : LowGate.usedQubits (LowGate.Negate (R.r ctx.n)) ⊆ ctx.live := hw
  show QubitCount.peak (QubitCount.scratchFor E.negation) (LowGate.Negate (R.r ctx.n)) true ctx.live = _
  simp only [QubitCount.peak]
  rw [Finset.union_eq_left.mpr hs, QubitCount.scratchFor_Negate]

theorem node_negate_oneQubit (E : CostEnv) (R : NegRegs) (p : Params) (ctx : Ctx)
    (h : E.negation = .oneQubit) :
    (negContract E R p ctx).toffoli =
      (if (R.r ctx.n).width % 2 = 0 then 12 * (R.r ctx.n).width - 28
        else 10 * (R.r ctx.n).width - 18) ∧
    (negContract E R p ctx).peak ctx.live =
      (ctx.live ∪ extRegActiveQubits (R.r ctx.n)).card + 1 := by
  refine ⟨?_, ?_⟩
  · show (negateResourcesFor E.negation (R.r ctx.n)).toffoli = _
    rw [h]; rfl
  · show QubitCount.peak (QubitCount.scratchFor E.negation) (LowGate.Negate (R.r ctx.n)) true ctx.live = _
    simp only [QubitCount.peak]
    rw [QubitCount.scratchFor_Negate, h]; rfl

theorem node_negate_scratch (E : CostEnv) (R : NegRegs) (p : Params) (ctx : Ctx)
    (h : E.negation = .scratch) :
    (negContract E R p ctx).toffoli = 2 * (R.r ctx.n).width - 3 ∧
    (negContract E R p ctx).peak ctx.live =
      (ctx.live ∪ extRegActiveQubits (R.r ctx.n)).card + ((R.r ctx.n).width + 1) := by
  refine ⟨?_, ?_⟩
  · show (negateResourcesFor E.negation (R.r ctx.n)).toffoli = _
    rw [h]; rfl
  · show QubitCount.peak (QubitCount.scratchFor E.negation) (LowGate.Negate (R.r ctx.n)) true ctx.live = _
    simp only [QubitCount.peak]
    rw [QubitCount.scratchFor_Negate, h]; rfl

theorem node_negate_ctrl (E : CostEnv) (R : NegRegs) :
    NodeCtrlSoundStatement E (negWf R) (negContract E R) := by
  intro p ctx _ c hc
  exact absurd hc (by simp [negContract])

/-! ## The structural primitives

Seven families. `ShiftL`, `ShiftR` and `RadixReverse` keep the live set, so they take the clean
`structContract`; `zeroExtend`, `signExtend`, `zeroDealloc` and `signDealloc` move it, so they
take `structContractMove`, whose `outLive` is the walk's `after` and whose `clean` is `false`.
`node_sound_struct` covers all seven in one statement. -/

/-- The three families that keep the live set. -/
def FixedStruct (g : LowGate) : Prop :=
  (∃ r k, g = .ShiftL r k) ∨ (∃ r k, g = .ShiftR r k) ∨ (∃ r m, g = .RadixReverse r m)

/-- The four families that move the live set: extension and deallocation. -/
def MovingStruct (g : LowGate) : Prop :=
  (∃ r k, g = .zeroExtend r k) ∨ (∃ r k, g = .signExtend r k) ∨
    (∃ r k, g = .zeroDealloc r k) ∨ (∃ r k, g = .signDealloc r k)

/-- All seven structural families the grammar uses. -/
def StructFamily (g : LowGate) : Prop := FixedStruct g ∨ MovingStruct g

theorem exactLow_of_structFamily {g : LowGate} (h : StructFamily g) : ExactLow g := by
  rcases h with (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) |
    (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) <;> trivial

/-- The moving variant of `structContract`. -/
def structContractMove (E : CostEnv) (S : StructRegs) (p : Params) (ctx : Ctx) : NodeContract :=
  { structContract E S p ctx with
    outLive := MLowGate.after (.unitary (S.gate ctx.n)) ctx.live, clean := false }

theorem after_eq_of_fixed {g : LowGate} (hg : FixedStruct g) {L : Finset ℕ}
    (hw : QubitCount.WellFormed g true L) : QubitCount.after g true L = L := by
  rcases hg with ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ <;>
  · simp only [QubitCount.WellFormed] at hw
    simp only [QubitCount.after]
    exact Finset.union_eq_left.mpr hw

/-- The three live-set-preserving families under the clean `structContract`. -/
theorem node_sound_struct_fixed (E : CostEnv) (S : StructRegs)
    (hS : ∀ n, FixedStruct (S.gate n)) :
    NodeSoundStatement E (fun _ ctx => wfM (.unitary (S.gate ctx.n)) ctx.live)
      (structContract E S) := by
  intro p ctx hw
  exact honours_unitary_exact E (exactLow_of_structFamily (Or.inl (hS ctx.n))) _ hw
    (after_eq_of_fixed (hS ctx.n) hw)

/-- The four live-set-moving families under `structContractMove`. -/
theorem node_sound_struct_move (E : CostEnv) (S : StructRegs)
    (hS : ∀ n, MovingStruct (S.gate n)) :
    NodeSoundStatement E (fun _ ctx => wfM (.unitary (S.gate ctx.n)) ctx.live)
      (structContractMove E S) := by
  intro p ctx hw
  exact honours_unitary_exact_move E (exactLow_of_structFamily (Or.inr (hS ctx.n))) _ hw

section structFamily
variable (m : NegationMethod) (r : ExtReg) (rr : Reg) (n : ℕ) (L : Finset ℕ)

theorem struct_toffoli_zero :
    toffoliCount m (.unitary (.ShiftL r n)) = 0 ∧ toffoliCount m (.unitary (.ShiftR r n)) = 0 ∧
    toffoliCount m (.unitary (.zeroExtend r n)) = 0 ∧ toffoliCount m (.unitary (.signExtend r n)) = 0 ∧
    toffoliCount m (.unitary (.zeroDealloc r n)) = 0 ∧ toffoliCount m (.unitary (.signDealloc r n)) = 0 ∧
    toffoliCount m (.unitary (.RadixReverse rr n)) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- sign extension/deallocation are NOT free: `cnot = n`. -/
theorem struct_resources :
    LowGate.resources (shorGateResourceModelFor m) (.signExtend r n) = { cnot := n } ∧
    LowGate.resources (shorGateResourceModelFor m) (.signDealloc r n) = { cnot := n } ∧
    LowGate.resources (shorGateResourceModelFor m) (.RadixReverse rr n) = { cnot := 3 * (n / 2) } ∧
    LowGate.resources (shorGateResourceModelFor m) (.ShiftL r n) = {} ∧
    LowGate.resources (shorGateResourceModelFor m) (.ShiftR r n) = {} ∧
    LowGate.resources (shorGateResourceModelFor m) (.zeroExtend r n) = {} ∧
    LowGate.resources (shorGateResourceModelFor m) (.zeroDealloc r n) = {} := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No structural family lists a rotation. -/
theorem struct_rotations :
    rotationAnglesM (.unitary (.ShiftL r n)) = 0 ∧ rotationAnglesM (.unitary (.ShiftR r n)) = 0 ∧
    rotationAnglesM (.unitary (.zeroExtend r n)) = 0 ∧
    rotationAnglesM (.unitary (.signExtend r n)) = 0 ∧
    rotationAnglesM (.unitary (.zeroDealloc r n)) = 0 ∧
    rotationAnglesM (.unitary (.signDealloc r n)) = 0 ∧
    rotationAnglesM (.unitary (.RadixReverse rr n)) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem struct_after :
    MLowGate.after (.unitary (.zeroExtend r n)) L = L ∪ QubitCount.allocBits r n ∧
    MLowGate.after (.unitary (.signExtend r n)) L = L ∪ QubitCount.allocBits r n ∧
    MLowGate.after (.unitary (.zeroDealloc r n)) L = L \ QubitCount.allocBits r n ∧
    MLowGate.after (.unitary (.signDealloc r n)) L = L \ QubitCount.allocBits r n := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Well-formedness of all seven families. The three non-moving families are well formed iff their used
qubits are live; the four moving ones by the disjoint / contained allocation bits. -/
theorem struct_wf :
    (wfM (.unitary (.zeroExtend r n)) L ↔ _root_.Disjoint (QubitCount.allocBits r n) L) ∧
    (wfM (.unitary (.signExtend r n)) L ↔ _root_.Disjoint (QubitCount.allocBits r n) L) ∧
    (wfM (.unitary (.zeroDealloc r n)) L ↔ QubitCount.allocBits r n ⊆ L) ∧
    (wfM (.unitary (.signDealloc r n)) L ↔ QubitCount.allocBits r n ⊆ L) ∧
    (wfM (.unitary (.ShiftL r n)) L ↔ LowGate.usedQubits (.ShiftL r n) ⊆ L) ∧
    (wfM (.unitary (.ShiftR r n)) L ↔ LowGate.usedQubits (.ShiftR r n) ⊆ L) ∧
    (wfM (.unitary (.RadixReverse rr n)) L ↔ LowGate.usedQubits (.RadixReverse rr n) ⊆ L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wfM, QubitCount.WellFormed, QubitCount.MoveOK]

/-- The peak of all seven families, each the walk's own. -/
theorem struct_peak :
    MLowGate.peakQubitsFor m (.unitary (.zeroExtend r n)) L =
      max L.card (L ∪ QubitCount.allocBits r n).card ∧
    MLowGate.peakQubitsFor m (.unitary (.signExtend r n)) L =
      max L.card (L ∪ QubitCount.allocBits r n).card ∧
    MLowGate.peakQubitsFor m (.unitary (.zeroDealloc r n)) L =
      max L.card (L \ QubitCount.allocBits r n).card ∧
    MLowGate.peakQubitsFor m (.unitary (.signDealloc r n)) L =
      max L.card (L \ QubitCount.allocBits r n).card ∧
    MLowGate.peakQubitsFor m (.unitary (.ShiftL r n)) L = (L ∪ extRegActiveQubits r).card ∧
    MLowGate.peakQubitsFor m (.unitary (.ShiftR r n)) L = (L ∪ extRegActiveQubits r).card ∧
    MLowGate.peakQubitsFor m (.unitary (.RadixReverse rr n)) L = (L ∪ regQubitSet rr).card := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
  · show QubitCount.peak (QubitCount.scratchFor m) _ true L = _
    simp only [QubitCount.peak]
    first
      | rw [QubitCount.scratchFor_ShiftL]
      | rw [QubitCount.scratchFor_ShiftR]
      | rw [QubitCount.scratchFor_RadixReverse]
    rfl
end structFamily

theorem node_struct_ctrl_err (E : CostEnv) (S : StructRegs) (p : Params) (ctx : Ctx) :
    (structContract E S p ctx).ctrl? = none ∧ (structContract E S p ctx).err = [] := ⟨rfl, rfl⟩

theorem struct_toffoli_zero_of_family (m : NegationMethod) {g : LowGate} (h : StructFamily g) :
    toffoliCount m (.unitary g) = 0 := by
  rcases h with (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) |
    (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) <;> rfl

theorem struct_rotations_zero_of_family {g : LowGate} (h : StructFamily g) :
    rotationAnglesM (.unitary g) = 0 := by
  rcases h with (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) |
    (⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩ | ⟨r, k, rfl⟩) <;> rfl

/-- **All seven structural families in one statement.** For a node whose gate is any of
`ShiftL`, `ShiftR`, `RadixReverse`, `zeroExtend`, `signExtend`, `zeroDealloc`, `signDealloc`:
the moving contract is honoured; the clean `structContract` is honoured as soon as the gate is
one of the three live-set-preserving families; and the node charges no Toffoli, lists no
rotation, carries an empty error ledger and offers no controlled form. The peak and the live-set
move are the walk's own (`struct_peak`, `struct_after`); the counts are the resource model's
(`struct_resources`: `RadixReverse` is `3⌊m/2⌋` CNOT, the shifts and the zero extension and
deallocation are free, the sign extension and deallocation cost `n` CNOT). -/
theorem node_sound_struct (E : CostEnv) (S : StructRegs) (hS : ∀ n, StructFamily (S.gate n)) :
    NodeSoundStatement E (fun _ ctx => wfM (.unitary (S.gate ctx.n)) ctx.live)
        (structContractMove E S) ∧
      ((∀ n, FixedStruct (S.gate n)) →
        NodeSoundStatement E (fun _ ctx => wfM (.unitary (S.gate ctx.n)) ctx.live)
          (structContract E S)) ∧
      ∀ (p : Params) (ctx : Ctx),
        (structContract E S p ctx).toffoli = 0 ∧ (structContract E S p ctx).rotations = 0 ∧
          (structContract E S p ctx).err = [] ∧ (structContract E S p ctx).ctrl? = none := by
  refine ⟨?_, fun hF => node_sound_struct_fixed E S hF, fun p ctx => ?_⟩
  · intro p ctx hw
    exact honours_unitary_exact_move E (exactLow_of_structFamily (hS ctx.n)) _ hw
  · exact ⟨struct_toffoli_zero_of_family _ (hS ctx.n),
      struct_rotations_zero_of_family (hS ctx.n), rfl, rfl⟩

/-! ## The negative controls -/

/-- The register on the single wire `q`. -/
def oneWireReg (q : ℕ) : ExtReg := ExtReg.ofReg ⟨[q], by simp⟩

/-- The off-live instance: destination `[0]`, source `[1]`, with only `0` live. -/
def offLiveRegs : AddRegs :=
  { dst := fun _ => oneWireReg 0, src := fun _ => oneWireReg 1, negSrc := false, shift := fun _ => 0 }

def offLiveCtx : Ctx := { n := 128, hn := inRange_min, live := {0} }

theorem offLive_not_wf :
    ¬ wfM (.unitary (LowGate.AddScaled (oneWireReg 0) (oneWireReg 1) false 0)) ({0} : Finset ℕ) := by
  simp [wfM, QubitCount.WellFormed, LowGate.usedQubits, extRegActiveQubits, oneWireReg, ExtReg.ofReg]
  decide

theorem offLive_after_ne :
    MLowGate.after (.unitary (LowGate.AddScaled (oneWireReg 0) (oneWireReg 1) false 0)) ({0} : Finset ℕ)
      ≠ {0} := by
  simp [MLowGate.after, QubitCount.after, LowGate.usedQubits, extRegActiveQubits, oneWireReg,
    ExtReg.ofReg]
  decide

/-- The walk's peak off-live is 3, where the live operands' value would be `live.card + 1 = 2`. -/
theorem offLive_peak (E : CostEnv) :
    (addContract E offLiveRegs {} offLiveCtx).peak offLiveCtx.live = 3 ∧ offLiveCtx.live.card + 1 = 2 := by
  refine ⟨?_, rfl⟩
  show QubitCount.peak (QubitCount.scratchFor E.negation)
    (LowGate.AddScaled (oneWireReg 0) (oneWireReg 1) false 0) true {0} = 3
  simp [QubitCount.peak, LowGate.usedQubits, extRegActiveQubits, oneWireReg, ExtReg.ofReg,
    QubitCount.scratchFor_AddScaled]

/-- The contract an adder provider claims off-live: the cost it would publish if both operands
were live, so a declared peak of `inLive.card + 1` (the live set plus the adder's one clean
ancilla), as `node_adder_peak` gives it on an admissible node. -/
def offLiveClaimed (E : CostEnv) : CoreContract :=
  { unitaryNodeContract E
      (.unitary (LowGate.AddScaled (oneWireReg 0) (oneWireReg 1) false 0)) offLiveCtx.live with
    peak := fun L => L.card + 1 }

/-- **Negative control (a).** With an operand outside `ctx.live`, the walk's peak (`3`) differs
from the peak the contract declares (`2`), so `Sat` fails and the node does not `Honours` its
contract. -/
theorem node_adder_not_sound_off_live (E : CostEnv) :
    MLowGate.peakQubitsFor E.negation (offLiveClaimed E).den offLiveCtx.live = 3 ∧
      (offLiveClaimed E).peak offLiveCtx.live = 2 ∧
      ¬ Sat E offLiveCtx.live (offLiveClaimed E).cost (offLiveClaimed E).den ∧
      ¬ Honours E (offLiveClaimed E) := by
  have hpk : MLowGate.peakQubitsFor E.negation (offLiveClaimed E).den offLiveCtx.live = 3 := by
    show QubitCount.peak (QubitCount.scratchFor E.negation)
      (LowGate.AddScaled (oneWireReg 0) (oneWireReg 1) false 0) true {0} = 3
    simp [QubitCount.peak, LowGate.usedQubits, extRegActiveQubits, oneWireReg, ExtReg.ofReg,
      QubitCount.scratchFor_AddScaled]
  have hcl : (offLiveClaimed E).peak offLiveCtx.live = 2 := rfl
  have hsat : ¬ Sat E offLiveCtx.live (offLiveClaimed E).cost (offLiveClaimed E).den := by
    intro h
    have := h.peak_eq
    rw [show (offLiveClaimed E).cost.peakQubits = 2 from hcl, hpk] at this
    exact absurd this (by decide)
  exact ⟨hpk, hcl, hsat, fun h => hsat h.cost_exact⟩

/-- The same off-live node also fails the walk's own well-formedness, so the live-set half of
`Honours` fails for the walk-peak contract too. -/
theorem node_adder_off_live_not_wf (E : CostEnv) :
    ¬ Honours E (addContract E offLiveRegs {} offLiveCtx).toCoreContract := fun h =>
  offLive_not_wf h.wf_den

/-- For the walk-peak contract, `Sat` alone still holds off-live: `Sat` compares the declared
cost with the walk, and that contract declares the walk. The failure there is the interface
half, not the cost half — which is why control (a) above declares the live operands' peak. -/
theorem offLive_sat_of_walk_peak (E : CostEnv) :
    Sat E offLiveCtx.live (addContract E offLiveRegs {} offLiveCtx).toCoreContract.cost
      (addContract E offLiveRegs {} offLiveCtx).den :=
  ⟨rfl, rfl, rfl, E.errSound_exact (exactLow_addScaled ..)⟩

/-- The register on the wires `0, …, w-1`. -/
def rangeReg (w : ℕ) : ExtReg := ExtReg.ofReg ⟨List.range w, List.nodup_range⟩

theorem negate_methods_differ :
    (negateResourcesFor .oneQubit (rangeReg 8)).toffoli = 68 ∧
    (negateResourcesFor .scratch (rangeReg 8)).toffoli = 13 := by
  decide +kernel

def negRegs8 : NegRegs := ⟨fun _ => rangeReg 8⟩

/-- **Negative control (b).** A contract proved under one negation method is not honoured under
the other: at width 8 the two methods charge 68 and 13 Toffolis. -/
theorem node_negate_method_matters (E : CostEnv) (hm : E.negation = .oneQubit)
    (p : Params) (ctx : Ctx) :
    ¬ Honours {E with negation := .scratch} (negContract E negRegs8 p ctx).toCoreContract := by
  intro h
  have h1 := h.cost_exact.toffoli_eq
  have h2 : (negateResourcesFor E.negation (rangeReg 8)).toffoli =
      (negateResourcesFor .scratch (rangeReg 8)).toffoli := h1
  rw [hm] at h2
  have := negate_methods_differ
  omega


/-! ## The op-level Cuccaro ripple-carry adder

Unlike the gate-level adder, `AF.addNoCarry` IS built in Lean, out of CNOT and Toffoli, so this
node carries a real construction claim (`node_cuccaro_construction`, from `AF.addNoCarry_run`
and `AF.majUma_run`) and a Toffoli count counted from its own op list. -/

section cuccaro
open AF

/-- The number of Toffoli ops in an op list. -/
def tofOps (ops : List Op) : ℕ := ops.countP (fun o => match o with | .tof .. => true | _ => false)

/-- An op is a Toffoli. -/
def isTof : AF.Op → Bool
  | .tof _ _ _ => true
  | _ => false

/-- An op is a CNOT or a Toffoli. -/
def IsCnotTof : AF.Op → Prop
  | .cnot _ _ => True
  | .tof _ _ _ => True
  | _ => False

/-- The low-level gate of a CNOT/Toffoli op (no lowerer involved). -/
def cnotTofLow : AF.Op → LowGate
  | .cnot c t => LowGate.CNOT c t
  | .tof a b t => LowGate.Toffoli a b t
  | _ => LowGate.id

theorem countP_isTof (ops : List Op) : ops.countP isTof = tofOps ops := by
  unfold tofOps
  congr 1

/-- One Toffoli per MAJ step. -/
theorem tofOps_majHalf (A B : List ℕ) (cin : ℕ) : tofOps (majHalf A B cin) = A.length := by
  unfold tofOps majHalf
  rw [List.countP_flatMap]
  simp [Function.comp_def,]

theorem tofOps_umaHalf (A B : List ℕ) (cin : ℕ) : tofOps (umaHalf A B cin) = A.length := by
  unfold tofOps umaHalf
  rw [List.countP_flatMap]
  simp [Function.comp_def,]

theorem tofOps_addNoCarry (A B : List ℕ) (cin : ℕ) :
    tofOps (addNoCarry A B cin) = 2 * (A.length - 1) := by
  unfold addNoCarry
  simp only [tofOps, List.countP_append] 
  have h1 := tofOps_majHalf (A.take (A.length - 1)) (B.take (A.length - 1)) cin
  have h2 := tofOps_umaHalf (A.take (A.length - 1)) (B.take (A.length - 1)) cin
  unfold tofOps at h1 h2
  rw [h1, h2]; simp; omega


theorem isCnotTof_majHalf (A B : List ℕ) (cin : ℕ) : ∀ o ∈ majHalf A B cin, IsCnotTof o := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho <;> trivial

theorem isCnotTof_umaHalf (A B : List ℕ) (cin : ℕ) : ∀ o ∈ umaHalf A B cin, IsCnotTof o := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho <;> trivial

theorem isCnotTof_addNoCarry (A B : List ℕ) (cin : ℕ) : ∀ o ∈ addNoCarry A B cin, IsCnotTof o := by
  intro o ho
  unfold addNoCarry at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (h | rfl | rfl) | h
  · exact isCnotTof_majHalf _ _ _ o h
  · trivial
  · trivial
  · exact isCnotTof_umaHalf _ _ _ o h

theorem toffoliCount_lowerOps (m : NegationMethod) (Lw : PhaseProductLowerer) :
    ∀ ops : List Op, (∀ o ∈ ops, IsCnotTof o) →
      toffoliCount m (.unitary (lowerOps Lw ops)) = tofOps ops := by
  intro ops
  induction ops with
  | nil => intro _; simp [toffoliCount, resourcesM, lowerOps, LowGate.sequence, LowGate.resources, tofOps]
  | cons o os ih =>
    intro h
    have ih' := ih (fun o' h' => h o' (by simp [h']))
    have ho := h o (by simp)
    have : toffoliCount m (.unitary (lowerOps Lw (o :: os))) =
        (match o with | .tof .. => 1 | _ => 0) + toffoliCount m (.unitary (lowerOps Lw os)) := by
      cases o <;> first | exact ho.elim | simp [toffoliCount, resourcesM, lowerOps, LowGate.sequence, LowGate.resources, GateResources.seq, opLow]; try omega
    rw [this, ih']
    cases o <;> first | exact ho.elim | simp [tofOps, List.countP_cons]; try omega

theorem rotationAnglesM_lowerOps (Lw : PhaseProductLowerer) :
    ∀ ops : List Op, (∀ o ∈ ops, IsCnotTof o) → rotationAnglesM (.unitary (lowerOps Lw ops)) = 0 := by
  intro ops
  induction ops with
  | nil => intro _; simp [rotationAnglesM, rotationAngles, lowerOps, LowGate.sequence]
  | cons o os ih =>
    intro h
    have ih' := ih (fun o' h' => h o' (by simp [h']))
    have ho := h o (by simp)
    have e : rotationAnglesM (.unitary (lowerOps Lw (o :: os))) =
        rotationAngles (opLow Lw o) + rotationAnglesM (.unitary (lowerOps Lw os)) := by
      simp [rotationAnglesM, lowerOps, LowGate.sequence, rotationAngles]
    rw [e, ih']
    cases o <;> first | exact ho.elim | simp [opLow, rotationAngles]

def OpIn (S : Finset ℕ) : Op → Prop
  | .cnot c t => c ∈ S ∧ t ∈ S
  | .tof a b t => a ∈ S ∧ b ∈ S ∧ t ∈ S
  | _ => False

theorem wf_after_lowerOps (Lw : PhaseProductLowerer) (L : Finset ℕ) :
    ∀ ops : List Op, (∀ o ∈ ops, OpIn L o) →
      QubitCount.WellFormed (lowerOps Lw ops) true L ∧ QubitCount.after (lowerOps Lw ops) true L = L := by
  intro ops
  induction ops with
  | nil => intro _; simp [lowerOps, LowGate.sequence, QubitCount.WellFormed, QubitCount.after]
  | cons o os ih =>
    intro h
    obtain ⟨ih1, ih2⟩ := ih (fun o' h' => h o' (by simp [h']))
    have ho := h o (by simp)
    have e : lowerOps Lw (o :: os) = opLow Lw o ;; lowerOps Lw os := by
      simp [lowerOps, LowGate.sequence]
    have key : QubitCount.WellFormed (opLow Lw o) true L ∧ QubitCount.after (opLow Lw o) true L = L := by
      cases o with
      | cnot c t =>
        obtain ⟨hc, ht⟩ := ho
        have hs : LowGate.usedQubits (LowGate.CNOT c t) ⊆ L := by
          intro p hp; simp [LowGate.usedQubits] at hp; rcases hp with rfl | rfl <;> assumption
        exact ⟨hs, by simp [opLow, QubitCount.after, Finset.union_eq_left.mpr hs]⟩
      | tof a b t =>
        obtain ⟨ha, hb, ht⟩ := ho
        have hs : LowGate.usedQubits (LowGate.Toffoli a b t) ⊆ L := by
          intro p hp; simp [LowGate.usedQubits] at hp; rcases hp with rfl | rfl | rfl <;> assumption
        exact ⟨hs, by simp [opLow, QubitCount.after, Finset.union_eq_left.mpr hs]⟩
      | tap _ _ _ => exact ho.elim
      | ctap _ _ _ _ => exact ho.elim
      | child _ _ _ _ => exact ho.elim
      | cchild _ _ _ _ _ => exact ho.elim
    rw [e]
    refine ⟨⟨key.1, ?_⟩, ?_⟩
    · rw [key.2]; exact ih1
    · show QubitCount.after (lowerOps Lw os) true (QubitCount.after (opLow Lw o) true L) = L
      rw [key.2]; exact ih2

theorem cuccaro_qAt_mem (A : List ℕ) (i : ℕ) (h : i < A.length) : qAt A i ∈ A := by
  unfold qAt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem cuccaro_carryWire_mem (A : List ℕ) (cin i : ℕ) (h : i < A.length + 1) (hi : i ≤ A.length) :
    carryWire A cin i ∈ cin :: A := by
  unfold carryWire
  split_ifs
  · simp
  · exact List.mem_cons_of_mem _ (cuccaro_qAt_mem A (i-1) (by omega))

theorem opIn_majHalf (A B : List ℕ) (cin : ℕ) (hl : A.length ≤ B.length) :
    ∀ o ∈ majHalf A B cin, OpIn (cin :: (A ++ B)).toFinset o := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at ho
  obtain ⟨i, hi, rfl | rfl | rfl⟩ := ho
  all_goals
    have a1 := cuccaro_qAt_mem A i hi
    have b1 := cuccaro_qAt_mem B i (by omega)
    have c1 := cuccaro_carryWire_mem A cin i (by omega) (by omega)
    simp only [OpIn, List.mem_toFinset, List.mem_cons, List.mem_append] at *
    tauto

theorem opIn_umaHalf (A B : List ℕ) (cin : ℕ) (hl : A.length ≤ B.length) :
    ∀ o ∈ umaHalf A B cin, OpIn (cin :: (A ++ B)).toFinset o := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse, List.mem_range] at ho
  obtain ⟨i, hi, rfl | rfl | rfl⟩ := ho
  all_goals
    have a1 := cuccaro_qAt_mem A i hi
    have b1 := cuccaro_qAt_mem B i (by omega)
    have c1 := cuccaro_carryWire_mem A cin i (by omega) (by omega)
    simp only [OpIn, List.mem_toFinset, List.mem_cons, List.mem_append] at *
    tauto

theorem opIn_addNoCarry (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hpos : 0 < A.length) :
    ∀ o ∈ addNoCarry A B cin, OpIn (cin :: (A ++ B)).toFinset o := by
  intro o ho
  have hsub : ∀ {X : List ℕ} {Y : List ℕ}, (cin :: (X ++ Y)).toFinset ⊆ (cin :: (A ++ B)).toFinset →
      ∀ o, OpIn (cin :: (X ++ Y)).toFinset o → OpIn (cin :: (A ++ B)).toFinset o := by
    intro X Y hs o h
    cases o <;> first | exact h.elim | skip
    · exact ⟨hs h.1, hs h.2⟩
    · exact ⟨hs h.1, hs h.2.1, hs h.2.2⟩
  have hs : (cin :: (A.take (A.length - 1) ++ B.take (A.length - 1))).toFinset ⊆ (cin :: (A ++ B)).toFinset := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hp ⊢
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_of_mem_take h))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h))
  unfold addNoCarry at ho
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  have hl' : (A.take (A.length - 1)).length ≤ (B.take (A.length - 1)).length := by simp [hlen]
  rcases ho with (h | rfl | rfl) | h
  · exact hsub hs _ (opIn_majHalf _ _ _ hl' o h)
  · have a1 := cuccaro_qAt_mem A (A.length - 1) (by omega)
    have b1 := cuccaro_qAt_mem B (A.length - 1) (by omega)
    simp only [OpIn, List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
  · have b1 := cuccaro_qAt_mem B (A.length - 1) (by omega)
    have c1 := cuccaro_carryWire_mem A cin (A.length - 1) (by omega) (by omega)
    simp only [OpIn, List.mem_toFinset, List.mem_cons, List.mem_append] at *; tauto
  · exact hsub hs _ (opIn_umaHalf _ _ _ hl' o h)


theorem cnotTof_step_ket {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Lw : PhaseProductLowerer) (o : Op) (ho : IsCnotTof o) (b : qs.Basis) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (opLow Lw o) (qs.ket b) = qs.ket b' ∧
      ∀ q, RegEncoding.bit q b' = (run o.gate (fun q => RegEncoding.bit q b)).1 q := by
  cases o with
  | cnot c t =>
      refine ⟨cnotBasis c t b, LowerGateClass.evalL_CNOT_ket c t b, ?_⟩
      intro p
      by_cases hpt : p = t
      · subst hpt
        by_cases hct : c = p
        · subst hct; simp [Op.gate, run, cnotBasis]
        · rw [LowerGateClass.bit_cnotBasis_target_of_ne c p b hct]
          by_cases hc : RegEncoding.bit c b = true <;> simp [Op.gate, run, hct, hc, AF.flip]
      · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t p b hpt]
        by_cases hct : c = t
        · simp [Op.gate, run, hct]
        · by_cases hc : RegEncoding.bit c b = true <;>
            simp [Op.gate, run, hct, hc, AF.flip, Function.update_of_ne hpt]
  | tof a c t =>
      refine ⟨toffoliBasis a c t b, LowerGateClass.evalL_Toffoli_ket a c t b, ?_⟩
      intro p
      by_cases hpt : p = t
      · subst hpt
        by_cases hbad : a = c ∨ a = p ∨ c = p
        · have : toffoliBasis a c p b = b := by simp [toffoliBasis, hbad]
          rw [this]; simp [Op.gate, run, hbad]
        · push Not at hbad
          rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p b hbad.1 hbad.2.1 hbad.2.2]
          by_cases h : RegEncoding.bit a b = true ∧ RegEncoding.bit c b = true <;>
            simp [Op.gate, run, hbad, h, AF.flip]
      · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p b hpt]
        by_cases hbad : a = c ∨ a = t ∨ c = t
        · simp [Op.gate, run, hbad]
        · by_cases h : RegEncoding.bit a b = true ∧ RegEncoding.bit c b = true <;>
            simp [Op.gate, run, hbad, h, AF.flip, Function.update_of_ne hpt]
  | tap _ _ _ => exact ho.elim
  | ctap _ _ _ _ => exact ho.elim
  | child _ _ _ _ => exact ho.elim
  | cchild _ _ _ _ _ => exact ho.elim

theorem evalL_lowerOps_cnotTof_ket {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Lw : PhaseProductLowerer) :
    ∀ ops : List Op, (∀ o ∈ ops, IsCnotTof o) → ∀ b : qs.Basis, ∃ b' : qs.Basis,
      LowerGateClass.evalL (qs := qs) (lowerOps Lw ops) (qs.ket b) = qs.ket b' ∧
      ∀ q, RegEncoding.bit q b' = (run (opsGate ops) (fun q => RegEncoding.bit q b)).1 q := by
  intro ops
  induction ops with
  | nil =>
    intro _ b
    exact ⟨b, by simp [lowerOps, LowGate.sequence, LowerGateClass.evalL_id], fun q => by simp [opsGate, run]⟩
  | cons o os ih =>
    intro h b
    obtain ⟨b1, he1, hb1⟩ := cnotTof_step_ket Lw o (h o (by simp)) b
    obtain ⟨b2, he2, hb2⟩ := ih (fun o' h' => h o' (by simp [h'])) b1
    have e : (fun q => RegEncoding.bit q b1) = (run o.gate (fun q => RegEncoding.bit q b)).1 := funext hb1
    refine ⟨b2, ?_, ?_⟩
    · have e1 : lowerOps Lw (o :: os) = opLow Lw o ;; lowerOps Lw os := by
        simp [lowerOps, LowGate.sequence]
      rw [e1, LowerGateClass.evalL_seq, he1, he2]
    · intro q
      rw [e] at hb2
      simpa [opsGate, run] using hb2 q

theorem node_cuccaro_construction {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Lw : PhaseProductLowerer) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hpos : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup)
    (b : qs.Basis) :
    ∃ b' : qs.Basis,
      LowerGateClass.evalL (qs := qs) (lowerOps Lw (addNoCarry A B cin)) (qs.ket b) = qs.ket b' ∧
      (∀ q, q ∉ B → RegEncoding.bit q b' = RegEncoding.bit q b) ∧
      uvalAux (fun q => RegEncoding.bit q b') 0 B =
        (uvalAux (fun q => RegEncoding.bit q b) 0 A + uvalAux (fun q => RegEncoding.bit q b) 0 B +
          (if RegEncoding.bit cin b then 1 else 0)) % 2 ^ A.length := by
  set s : ℕ → Bool := fun q => RegEncoding.bit q b with hs
  obtain ⟨b', he, hb'⟩ := evalL_lowerOps_cnotTof_ket (qs := qs) Lw _ (isCnotTof_addNoCarry A B cin) b
  have hrun := addNoCarry_run A B cin hlen hpos hnd s
  obtain ⟨_, hfix, hval⟩ := majUma_run A B cin hlen hpos hnd s
  refine ⟨b', he, ?_, ?_⟩
  · intro q hq; rw [hb' q, hrun]; exact hfix q hq
  · have : (fun q => RegEncoding.bit q b') = (run (opsGate (addNoCarry A B cin)) s).1 := funext hb'
    rw [this, hrun]; exact hval

theorem lowerOps_cnotTof_aux (Lw : PhaseProductLowerer) :
    ∀ ops : List Op, (∀ o ∈ ops, IsCnotTof o) →
      lowerOps Lw ops = LowGate.sequence (ops.map cnotTofLow) := by
  intro ops
  induction ops with
  | nil => intro _; simp [lowerOps, LowGate.sequence]
  | cons o os ih =>
    intro h
    have ho := h o (by simp)
    have ih' := ih (fun o' h' => h o' (by simp [h']))
    have e1 : lowerOps Lw (o :: os) = opLow Lw o ;; lowerOps Lw os := by
      simp [lowerOps, LowGate.sequence]
    rw [e1, ih']
    have : opLow Lw o = cnotTofLow o := by
      cases o <;> first | exact ho.elim | rfl
    rw [this]; simp [LowGate.sequence]

theorem usedQubits_lowerOps (Lw : PhaseProductLowerer) (L : Finset ℕ) :
    ∀ ops : List Op, (∀ o ∈ ops, OpIn L o) → LowGate.usedQubits (lowerOps Lw ops) ⊆ L := by
  intro ops
  induction ops with
  | nil => intro _; simp [lowerOps, LowGate.sequence, LowGate.usedQubits]
  | cons o os ih =>
    intro h
    have ho := h o (by simp)
    have ih' := ih (fun o' h' => h o' (by simp [h']))
    have e1 : lowerOps Lw (o :: os) = opLow Lw o ;; lowerOps Lw os := by
      simp [lowerOps, LowGate.sequence]
    rw [e1]
    have key : LowGate.usedQubits (opLow Lw o) ⊆ L := by
      cases o with
      | cnot c t =>
        obtain ⟨hc, ht⟩ := ho
        intro p hp; simp [opLow, LowGate.usedQubits] at hp; rcases hp with rfl | rfl <;> assumption
      | tof a b t =>
        obtain ⟨ha, hb, ht⟩ := ho
        intro p hp; simp [opLow, LowGate.usedQubits] at hp; rcases hp with rfl | rfl | rfl <;> assumption
      | tap _ _ _ => exact ho.elim
      | ctap _ _ _ _ => exact ho.elim
      | child _ _ _ _ => exact ho.elim
      | cchild _ _ _ _ _ => exact ho.elim
    simp only [LowGate.usedQubits]
    exact Finset.union_subset key ih'

/-! ### The counts, the lowering and the construction -/

/-- **The Toffoli count of the op-level Cuccaro adder is `2(|A|-1)`**, one per MAJ and one per
UMA. It is not `2|A|`: `AF.addNoCarry` runs the MAJ and UMA halves on `A.take (|A|-1)` and
closes with a CNOT pair, because the top carry is dropped (the adder is modulo `2^|A|`). -/
theorem cuccaro_toffoli_count (A B : List ℕ) (cin : ℕ) :
    (AF.addNoCarry A B cin).countP isTof = 2 * (A.length - 1) := by
  rw [countP_isTof, tofOps_addNoCarry]

/-- A small instance: three bits give four Toffolis. -/
theorem cuccaro_three_bit_count :
    ((AF.addNoCarry [1, 2, 3] [4, 5, 6] 0).countP isTof) = 4 := by
  rw [cuccaro_toffoli_count]; rfl

/-- Every op of the adder is a CNOT or a Toffoli. -/
theorem addNoCarry_cnotTof (A B : List ℕ) (cin : ℕ) :
    ∀ o ∈ AF.addNoCarry A B cin, IsCnotTof o := isCnotTof_addNoCarry A B cin

/-- Lowering a CNOT/Toffoli-only op list (for any lowerer `Lw`) is the plain sequence. -/
theorem lowerOps_cnotTof (Lw : PhaseProductLowerer) (ops : List AF.Op)
    (h : ∀ o ∈ ops, IsCnotTof o) :
    AF.lowerOps Lw ops = LowGate.sequence (ops.map cnotTofLow) :=
  lowerOps_cnotTof_aux Lw ops h

/-- The Toffoli count of the LOWERED circuit is the op-level count. -/
theorem cuccaro_toffoli_count_lowered (m : NegationMethod) (Lw : PhaseProductLowerer)
    (A B : List ℕ) (cin : ℕ) :
    toffoliCount m (.unitary (AF.lowerOps Lw (AF.addNoCarry A B cin))) =
      2 * (A.length - 1) := by
  rw [toffoliCount_lowerOps _ _ _ (isCnotTof_addNoCarry _ _ _), tofOps_addNoCarry]

theorem cuccaro_rotations_zero (Lw : PhaseProductLowerer) (A B : List ℕ) (cin : ℕ) :
    rotationAnglesM (.unitary (AF.lowerOps Lw (AF.addNoCarry A B cin))) = 0 :=
  rotationAnglesM_lowerOps Lw _ (isCnotTof_addNoCarry _ _ _)

/-- Every wire of the lowered circuit lies in `cin :: A ++ B`. -/
theorem cuccaro_used_subset (Lw : PhaseProductLowerer) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hpos : 0 < A.length) :
    LowGate.usedQubits (AF.lowerOps Lw (AF.addNoCarry A B cin)) ⊆ (cin :: (A ++ B)).toFinset :=
  usedQubits_lowerOps Lw _ _ (opIn_addNoCarry A B cin hlen hpos)

/-! ### The node -/

/-- The lowering of a CNOT/Toffoli-only op list is exact: it lists no rotation. -/
theorem exactLow_lowerOps (Lw : PhaseProductLowerer) (ops : List Op)
    (h : ∀ o ∈ ops, IsCnotTof o) : ExactLow (lowerOps Lw ops) :=
  exactLow_of_rotationAngles_zero (rotationAnglesM_lowerOps Lw ops h)

/-- **The op-level Cuccaro node, for every `CostEnv`.** -/
theorem node_sound_cuccaro (E : CostEnv) (Lw : PhaseProductLowerer) (W : CuccaroWires) :
    NodeSoundStatement E (cuccaroWf W) (cuccaroContract E Lw W) := by
  intro p ctx ⟨hlen, hpos, _hnd, hlive⟩
  have hin : ∀ o ∈ addNoCarry (W.A ctx.n) (W.B ctx.n) (W.cin ctx.n), OpIn ctx.live o :=
    fun o ho => by
      have := opIn_addNoCarry _ _ _ hlen hpos o ho
      cases o <;> first | exact this.elim | skip
      · exact ⟨hlive this.1, hlive this.2⟩
      · exact ⟨hlive this.1, hlive this.2.1, hlive this.2.2⟩
  obtain ⟨hw, ha⟩ := wf_after_lowerOps Lw ctx.live _ hin
  exact honours_unitary_exact E
    (exactLow_lowerOps Lw _ (isCnotTof_addNoCarry _ _ _)) _ hw ha

/-- The node's Toffoli charge is the op-list count, `2(|A|-1)`. -/
theorem node_cuccaro_toffoli (E : CostEnv) (Lw : PhaseProductLowerer) (W : CuccaroWires)
    (p : Params) (ctx : Ctx) :
    (cuccaroContract E Lw W p ctx).toffoli = 2 * ((W.A ctx.n).length - 1) := by
  show toffoliCount E.negation _ = _
  rw [toffoliCount_lowerOps _ _ _ (isCnotTof_addNoCarry _ _ _), tofOps_addNoCarry]

theorem node_cuccaro_ctrl (E : CostEnv) (Lw : PhaseProductLowerer) (W : CuccaroWires) :
    NodeCtrlSoundStatement E (cuccaroWf W) (cuccaroContract E Lw W) := by
  intro p ctx _ c hc
  exact absurd hc (by simp [cuccaroContract])

/-- The lowered circuit the node costs is syntactically the CNOT/Toffoli sequence of its ops. -/
theorem node_cuccaro_lowerOps (Lw : PhaseProductLowerer) (A B : List ℕ) (cin : ℕ) :
    AF.lowerOps Lw (AF.addNoCarry A B cin) =
      LowGate.sequence ((AF.addNoCarry A B cin).map cnotTofLow) :=
  lowerOps_cnotTof Lw _ (addNoCarry_cnotTof A B cin)

/-- **Negative control (c)**, linked to the node's admissibility: for wires with `|A| = |B| = 2 > 1`, all live,
that are NOT `Nodup` (`A = B = [1,2]`), `cuccaroWf` fails, and the construction spec of
`node_cuccaro_construction` is genuinely false at the node's op list (so `Nodup` is needed). -/
theorem node_cuccaro_needs_nodup (p : Params) :
    ∃ (W : CuccaroWires) (ctx : Ctx),
      ((W.A ctx.n).length = (W.B ctx.n).length ∧ 1 < (W.A ctx.n).length ∧
        (W.cin ctx.n :: (W.A ctx.n ++ W.B ctx.n)).toFinset ⊆ ctx.live) ∧
      ¬ (W.cin ctx.n :: (W.A ctx.n ++ W.B ctx.n)).Nodup ∧ ¬ cuccaroWf W p ctx ∧
      ∃ s : ℕ → Bool,
        AF.uvalAux (AF.run (AF.opsGate (AF.addNoCarry (W.A ctx.n) (W.B ctx.n) (W.cin ctx.n))) s).1 0
            (W.B ctx.n) ≠
          (AF.uvalAux s 0 (W.A ctx.n) + AF.uvalAux s 0 (W.B ctx.n)
            + (if s (W.cin ctx.n) then 1 else 0)) % 2 ^ (W.A ctx.n).length := by
  have hnd : ¬ ((0 : ℕ) :: ([1, 2] ++ [1, 2])).Nodup := by decide
  refine ⟨⟨fun _ => [1, 2], fun _ => [1, 2], fun _ => 0⟩, { n := 128, hn := inRange_min, live := Finset.range 3 },
    ⟨rfl, by decide, by decide⟩, hnd, fun h => hnd h.2.2.1, fun q => decide (q = 1), ?_⟩
  decide

end cuccaro

/-! ## Registration

Each node is packaged as a `NodeProvider` with its validator attached, and the four are filed
in a `Registry`, which is what `design_sound` consumes: a kind ranks only through a registered,
validated provider. The structural provider takes the moving contract, which covers all seven
families; a design that needs the clean contract for the three live-set-preserving families
uses `node_sound_struct_fixed`. Both `csound` fields are the refusal `ctrl? = none`: the library
does not build a controlled form of these primitives. -/

/-- The adder provider. -/
def adderProvider (E : CostEnv) (R : AddRegs) : NodeProvider E where
  kind := .adder
  wf := addWf R
  lower := addContract E R
  sound := node_sound_adder E R
  csound := node_adder_ctrl E R

/-- The negation provider, uniform in `E.negation`. -/
def negateProvider (E : CostEnv) (R : NegRegs) : NodeProvider E where
  kind := .negate
  wf := negWf R
  lower := negContract E R
  sound := node_sound_negate E R
  csound := node_negate_ctrl E R

/-- The op-level Cuccaro provider. -/
def cuccaroProvider (E : CostEnv) (Lw : PhaseProductLowerer) (W : CuccaroWires) :
    NodeProvider E where
  kind := .provider "cuccaro"
  wf := cuccaroWf W
  lower := cuccaroContract E Lw W
  sound := node_sound_cuccaro E Lw W
  csound := node_cuccaro_ctrl E Lw W

/-- The structural provider, over all seven families. -/
def structProvider (E : CostEnv) (S : StructRegs) (hS : ∀ n, StructFamily (S.gate n)) :
    NodeProvider E where
  kind := .provider "struct"
  wf := fun _ ctx => wfM (.unitary (S.gate ctx.n)) ctx.live
  lower := structContractMove E S
  sound := (node_sound_struct E S hS).1
  csound := by
    intro p ctx _ c hc
    exact absurd hc (by simp [structContractMove, structContract])

/-- The registry holding the four arithmetic and structural providers. -/
def arithRegistry (E : CostEnv) (R : AddRegs) (N : NegRegs) (Lw : PhaseProductLowerer)
    (W : CuccaroWires) (S : StructRegs) (hS : ∀ n, StructFamily (S.gate n)) : Registry E where
  find := fun k =>
    if k = .adder then some (adderProvider E R)
    else if k = .negate then some (negateProvider E N)
    else if k = .provider "cuccaro" then some (cuccaroProvider E Lw W)
    else if k = .provider "struct" then some (structProvider E S hS)
    else none
  keyed := by
    intro k pr h
    by_cases h1 : k = .adder
    · subst h1; rw [if_pos rfl] at h; cases h; rfl
    by_cases h2 : k = .negate
    · subst h2; rw [if_neg h1, if_pos rfl] at h; cases h; rfl
    by_cases h3 : k = .provider "cuccaro"
    · subst h3; rw [if_neg h1, if_neg h2, if_pos rfl] at h; cases h; rfl
    by_cases h4 : k = .provider "struct"
    · subst h4; rw [if_neg h1, if_neg h2, if_neg h3, if_pos rfl] at h; cases h; rfl
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at h; exact absurd h (by simp)

/-- The registry covers every tree built from these four kinds. -/
theorem arithRegistry_covers (E : CostEnv) (R : AddRegs) (N : NegRegs) (Lw : PhaseProductLowerer)
    (W : CuccaroWires) (S : StructRegs) (hS : ∀ n, StructFamily (S.gate n)) (p : Params) :
    (arithRegistry E R N Lw W S hS).Covers (.seq (.node .adder p)
      (.seq (.node .negate p)
        (.seq (.node (.provider "cuccaro") p) (.node (.provider "struct") p)))) := by
  intro k hk
  simp only [DesignTree.kinds, List.mem_append, List.mem_singleton] at hk
  rcases hk with hk | hk | hk | hk <;> subst hk <;> simp [Registry.Has, arithRegistry]

/-! ## The generic core, with an error ledger

`honours_unitaryNodeContract` is the node core above with the ledger `e` as a
parameter: the provider's error obligation is `E.errSound e den`, which is what `CostEnv`
means by a sound ledger. For a construction that is EXACT (`ExactLow`, so every `Phase` it
applies is a multiple of `π/4`) the ledger is empty and the obligation is the library-level
field `CostEnv.errSound_exact` (`honours_unitaryNodeContract_exact`). The QFT is NOT exact: its
synthesised rotations owe items, which is why its node carries `e`. -/

theorem honours_unitaryNodeContract (E : CostEnv) (g : LowGate) (e : List ErrorItem)
    (herr : E.errSound e (.unitary g)) (L : Finset ℕ)
    (hafter : MLowGate.after (.unitary g) L = L) (hwf : wfM (.unitary g) L) :
    Honours E { unitaryNodeContract E (.unitary g) L with err := e } :=
  { cost_exact := ⟨rfl, rfl, rfl, herr⟩
    peak_def := fun _ => rfl
    live_out := hafter
    coherent_spec := fun _ => rfl
    adjointable_spec := fun _ => ⟨rfl, rfl⟩
    clean_spec := fun _ => rfl
    wf_den := hwf }

/-- The exact case: an `ExactLow` construction owes no item, by `CostEnv.errSound_exact`. -/
theorem honours_unitaryNodeContract_exact (E : CostEnv) {g : LowGate} (hx : ExactLow g)
    (L : Finset ℕ) (hafter : MLowGate.after (.unitary g) L = L) (hwf : wfM (.unitary g) L) :
    Honours E (unitaryNodeContract E (.unitary g) L) :=
  honours_unitaryNodeContract E g [] (E.errSound_exact hx) L hafter hwf


end ForShor.Lowering.Tree
