import ForShor.Lowering.Tree.Contract
import ForShor.ShorVerification.Implementation.AF.Quotient.Ops
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf

/-!
# Constructions: the shared classical layer

Gate-level constructions of reversible subroutines are written as lists of `X`, `CNOT` and
`Toffoli` gates over physical qubits, in the library's `Shor.AF.Quotient.QOp` language, and
lowered to `Shor.LowGate` by `Shor.AF.Quotient.toLow` (first gate first). This file proves,
once, the three facts every construction in `ForShor/Lowering/Construct/` reuses:

* **semantics at every `QSemantics`** (`evalL_toLow_ket`, `bits_runQ`): the lowered list maps
  a basis ket to a basis ket, and the bits of the result are the library's classical `run` of
  the list on the bits of the input. The library's `Quotient.lowStmt` states this at the
  standard model only; here it holds for every `LowerGateClass qs`, so a correctness theorem
  proved about `run` transfers to every semantics;
* **exact cost** (`resources_toLow`, `toffoliCount_toLow`, `rotationAngles_toLow`): the
  `GateResources` walk of the lowered list counts its `X`, `CNOT` and `Toffoli` gates and
  nothing else, under every resource model;
* **exact peak and well-formedness** (`peakQubitsFor_toLow`, `after_toLow`,
  `wellFormed_toLow`): a list whose wires are live allocates nothing, so its peak is the size
  of the live set and its walk is well formed.

`classicalContract` packages a list as a `CoreContract` and `honours_classicalContract` is its
validator obligation `Honours`, so every classical construction is compatible with the
connector lemmas (`conn_seq`, `conn_adj`, `conn_repeat`, `conn_tree_node`) as soon as its
wires lie in its live set and the cost environment accepts the empty ledger for it.
-/

namespace ForShor.Lowering.Construct

open Shor Shor.AF.Quotient ForShor.Lowering.Tree

/-! ## Semantics at every `QSemantics` -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- The basis action of one gate at the semantics `qs`: the maps `LowerGateClass` states
for `X`, `CNOT` and `Toffoli`. -/
def QOp.applyQ : QOp → qs.Basis → qs.Basis
  | .x q, b => RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b
  | .cnot c t, b => cnotBasis c t b
  | .tof a c t, b => toffoliBasis a c t b

/-- The basis action of a list, first gate first. -/
def runQ (ops : List QOp) (b : qs.Basis) : qs.Basis :=
  ops.foldl (fun s o => QOp.applyQ o s) b

/-- The bits of a basis state, as a classical assignment. -/
def bits (b : qs.Basis) : ℕ → Bool := fun q => RegEncoding.bit q b

@[simp] theorem runQ_nil (b : qs.Basis) : runQ ([] : List QOp) b = b := rfl

@[simp] theorem runQ_cons (o : QOp) (os : List QOp) (b : qs.Basis) :
    runQ (o :: os) b = runQ os (QOp.applyQ o b) := rfl

theorem runQ_append (l₁ l₂ : List QOp) (b : qs.Basis) :
    runQ (l₁ ++ l₂) b = runQ l₂ (runQ l₁ b) := by
  simp [runQ, List.foldl_append]

/-- **The lowered list acts on kets as `runQ`, at every semantics.** -/
theorem evalL_toLow_ket [LowerGateClass qs] (ops : List QOp) (b : qs.Basis) :
    LowerGateClass.evalL (toLow ops) (qs.ket b) = qs.ket (runQ ops b) := by
  induction ops generalizing b with
  | nil => exact LowerGateClass.evalL_id _
  | cons o os ih =>
    show LowerGateClass.evalL (LowGate.seq o.low (toLow os)) _ = _
    rw [LowerGateClass.evalL_seq]
    have h : LowerGateClass.evalL o.low (qs.ket b) = qs.ket (QOp.applyQ o b) := by
      cases o with
      | x q => exact LowerGateClass.evalL_X_ket q b
      | cnot c t => exact LowerGateClass.evalL_CNOT_ket c t b
      | tof a c t => exact LowerGateClass.evalL_Toffoli_ket a c t b
    rw [h, ih]
    rfl

/-- The bits after one gate are the library's classical `QOp.apply` of the bits before. -/
theorem bits_applyQ (o : QOp) (b : qs.Basis) : bits (QOp.applyQ o b) = o.apply (bits b) := by
  funext p
  cases o with
  | x q =>
    show RegEncoding.bit p (RegEncoding.writeNat (qubitReg q)
        (if RegEncoding.bit q b then 0 else 1) b) = Function.update (bits b) q (!bits b q) p
    by_cases hp : p = q
    · subst hp
      cases h : RegEncoding.bit p b <;> simp [bits, h]
    · have hq : p ∉ (qubitReg q).qubits := by simpa [qubitReg, Reg.singleton] using hp
      rw [RegEncoding.bit_writeNat_out _ _ _ _ hq]
      simp [bits, hp]
  | cnot c t =>
    show RegEncoding.bit p (cnotBasis c t b) = _
    by_cases hct : c = t
    · simp [QOp.apply, cnotBasis, hct, bits]
    · by_cases hp : p = t
      · subst hp
        rw [LowerGateClass.bit_cnotBasis_target_of_ne _ _ _ hct]
        cases h1 : RegEncoding.bit c b <;> cases h2 : RegEncoding.bit p b <;>
          simp [QOp.apply, hct, bits, h1, h2]
      · rw [LowerGateClass.bit_cnotBasis_of_ne_target _ _ _ _ hp]
        simp [QOp.apply, hct, bits, hp]
  | tof a c t =>
    show RegEncoding.bit p (toffoliBasis a c t b) = _
    by_cases hbad : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, toffoliBasis, hbad, bits]
    · have h12 : a ≠ c := fun h => hbad (Or.inl h)
      have h1t : a ≠ t := fun h => hbad (Or.inr (Or.inl h))
      have h2t : c ≠ t := fun h => hbad (Or.inr (Or.inr h))
      by_cases hp : p = t
      · subst hp
        rw [LowerGateClass.bit_toffoliBasis_target_of_distinct _ _ _ _ h12 h1t h2t]
        cases h1 : RegEncoding.bit a b <;> cases h2 : RegEncoding.bit c b <;>
          cases h3 : RegEncoding.bit p b <;> simp [QOp.apply, hbad, bits, h1, h2, h3]
      · rw [LowerGateClass.bit_toffoliBasis_of_ne_target _ _ _ _ _ hp]
        simp [QOp.apply, hbad, bits, hp]

/-- **The bits after a list are the library's classical `run` of the bits before**, so every
theorem about `Quotient.run` is a theorem about the circuit at every semantics. -/
theorem bits_runQ (ops : List QOp) (b : qs.Basis) : bits (runQ ops b) = run ops (bits b) := by
  induction ops generalizing b with
  | nil => rfl
  | cons o os ih =>
    rw [runQ_cons, ih, bits_applyQ]
    rfl

/-- Two basis states with the same bits are equal (`RegEncoding.basis_ext`). -/
theorem eq_of_bits_eq {b₁ b₂ : qs.Basis} (h : bits b₁ = bits b₂) : b₁ = b₂ :=
  RegEncoding.basis_ext _ _ (fun q => congrFun h q)

end Semantics

/-! ## Exact cost -/

/-- Number of `X` gates of a list. -/
def QOp.isX : QOp → Bool
  | .x _ => true
  | _ => false

/-- Number of `CNOT` gates of a list. -/
def QOp.isCnot : QOp → Bool
  | .cnot _ _ => true
  | _ => false

/-- **The `GateResources` walk of a lowered list counts its gates**, under every model: no
Hadamard, no rotation, no clean scratch. -/
theorem resources_toLow (M : LowGateResourceModel) (ops : List QOp) :
    LowGate.resources M (toLow ops) =
      { x := ops.countP QOp.isX, cnot := ops.countP QOp.isCnot,
        toffoli := ops.countP QOp.isTof } := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    show GateResources.seq (LowGate.resources M o.low) (LowGate.resources M (toLow os)) = _
    rw [ih]
    cases o <;>
      simp [QOp.low, LowGate.resources, GateResources.seq, QOp.isX, QOp.isCnot, QOp.isTof,
        List.countP_cons] <;> omega

/-- **Exact Toffoli count**: the library's `toffoliCount` of a lowered list is its number of
`Toffoli` gates, under every negation method. -/
theorem toffoliCount_toLow (m : NegationMethod) (ops : List QOp) :
    toffoliCount m (.unitary (toLow ops)) = ops.countP QOp.isTof := by
  simp [toffoliCount, resourcesM, resources_toLow]

/-- A lowered list has no rotation. -/
theorem rotationAngles_toLow (ops : List QOp) : rotationAngles (toLow ops) = 0 := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    show rotationAngles o.low + rotationAngles (toLow os) = 0
    rw [ih]
    cases o <;> rfl

theorem rotationAnglesM_toLow (ops : List QOp) :
    rotationAnglesM (.unitary (toLow ops)) = 0 := rotationAngles_toLow ops

/-! ## Exact peak and well-formedness -/

/-- The wires of a list. -/
def wiresOf (ops : List QOp) : Finset ℕ := (ops.flatMap QOp.wires).toFinset

theorem usedQubits_low (o : QOp) : LowGate.usedQubits o.low = o.wires.toFinset := by
  cases o <;> simp [QOp.low, QOp.wires, LowGate.usedQubits]

theorem wiresOf_cons (o : QOp) (os : List QOp) :
    wiresOf (o :: os) = o.wires.toFinset ∪ wiresOf os := by
  simp [wiresOf, List.toFinset_append]

theorem after_low (o : QOp) (d : Bool) (L : Finset ℕ) :
    QubitCount.after o.low d L = L ∪ o.wires.toFinset := by
  cases o <;> simp [QOp.low, QubitCount.after, ← usedQubits_low]

/-- A list makes its wires live and nothing else, in either direction. -/
theorem after_toLow (ops : List QOp) (L : Finset ℕ) :
    QubitCount.after (toLow ops) true L = L ∪ wiresOf ops := by
  induction ops generalizing L with
  | nil => simp [toLow, QubitCount.after, wiresOf]
  | cons o os ih =>
    show QubitCount.after (toLow os) true (QubitCount.after o.low true L) = _
    rw [after_low, ih, wiresOf_cons, Finset.union_assoc]

/-- A gate of the classical fragment charges no scratch under any negation method. -/
theorem scratchFor_low (m : NegationMethod) (o : QOp) : QubitCount.scratchFor m o.low = 0 := by
  cases o <;> rfl

theorem peak_low (m : NegationMethod) (o : QOp) (d : Bool) (L : Finset ℕ) :
    QubitCount.peak (QubitCount.scratchFor m) o.low d L = (L ∪ o.wires.toFinset).card := by
  cases o <;>
    simp [QOp.low, QubitCount.peak, ← usedQubits_low]

/-- **Exact peak of a list**: the size of the live set with the list's wires added. -/
theorem peakQubitsFor_toLow (m : NegationMethod) (ops : List QOp) (L : Finset ℕ) :
    LowGate.peakQubitsFor m (toLow ops) L = (L ∪ wiresOf ops).card := by
  unfold LowGate.peakQubitsFor
  induction ops generalizing L with
  | nil => simp [toLow, QubitCount.peak, wiresOf]
  | cons o os ih =>
    show max (QubitCount.peak _ o.low true L)
        (QubitCount.peak _ (toLow os) true (QubitCount.after o.low true L)) = _
    rw [peak_low, after_low, ih, wiresOf_cons, ← Finset.union_assoc]
    exact max_eq_right (Finset.card_le_card (Finset.subset_union_left))

/-- When the wires are live, the peak is the live set's size. -/
theorem peakQubitsFor_toLow_of_subset (m : NegationMethod) (ops : List QOp) (L : Finset ℕ)
    (h : wiresOf ops ⊆ L) : LowGate.peakQubitsFor m (toLow ops) L = L.card := by
  rw [peakQubitsFor_toLow, Finset.union_eq_left.mpr h]

theorem after_toLow_of_subset (ops : List QOp) (L : Finset ℕ) (h : wiresOf ops ⊆ L) :
    QubitCount.after (toLow ops) true L = L := by
  rw [after_toLow, Finset.union_eq_left.mpr h]

/-- A list whose wires are live is well formed from that live set. -/
theorem wellFormed_toLow (ops : List QOp) (L : Finset ℕ) (h : wiresOf ops ⊆ L) :
    QubitCount.WellFormed (toLow ops) true L := by
  induction ops generalizing L with
  | nil => trivial
  | cons o os ih =>
    rw [wiresOf_cons, Finset.union_subset_iff] at h
    refine ⟨?_, ?_⟩
    · cases o <;> simpa [QOp.low, QubitCount.WellFormed, ← usedQubits_low] using h.1
    · rw [after_low, Finset.union_eq_left.mpr h.1]
      exact ih L h.2

/-! ## The contract of a classical construction -/

/-- The `CoreContract` of a classical list run from the live set `L` (its dirty and clean
borrows are among `L`, so it allocates nothing): the construction is the lowered list, the
peak is the library's walk, the Toffolis are counted, the expected T is the Toffoli charge
(no rotation), the ledger is empty, and it is clean, coherent and adjointable. -/
def classicalContract (E : CostEnv) (ops : List QOp) (L : Finset ℕ) : CoreContract where
  den := .unitary (toLow ops)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (toLow ops)) L'
  toffoli := ops.countP QOp.isTof
  tExact := E.tOfToffoli * (ops.countP QOp.isTof : ℚ)
  err := []

/-- The peak of a unitary part is the `LowGate` walk. -/
theorem peakQubitsFor_unitary (m : NegationMethod) (g : LowGate) (L : Finset ℕ) :
    MLowGate.peakQubitsFor m (.unitary g) L = LowGate.peakQubitsFor m g L := rfl

/-- The live set after a unitary part is the `LowGate` walk. -/
theorem after_unitary (g : LowGate) (L : Finset ℕ) :
    MLowGate.after (.unitary g) L = QubitCount.after g true L := rfl

/-- **The validator obligation of a classical construction.** If its wires are live and the
environment accepts the empty ledger for it (true of every exact circuit in the channel
environment, `NonVacuityChannel.EC_errNil`), the contract honours its construction: exact
cost, exact peak (`= L.card`), clean, coherent, adjointable, well formed. -/
theorem honours_classicalContract (E : CostEnv) (ops : List QOp) (L : Finset ℕ)
    (hw : wiresOf ops ⊆ L) (hE : E.errSound [] (.unitary (toLow ops))) :
    Honours E (classicalContract E ops L) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCount_toLow _ _).symm
      texact_eq := by
        simp [classicalContract, CoreContract.cost, rotationAnglesM_toLow]
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := after_toLow_of_subset ops L hw
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := wellFormed_toLow ops L hw

/-- The peak a classical contract claims is the size of its live set. -/
theorem classicalContract_peak (E : CostEnv) (ops : List QOp) (L : Finset ℕ)
    (hw : wiresOf ops ⊆ L) : (classicalContract E ops L).cost.peakQubits = L.card :=
  peakQubitsFor_toLow_of_subset _ ops L hw

end ForShor.Lowering.Construct
