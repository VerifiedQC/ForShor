import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Gates.Node
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel
/-!
# PTP gate census and qubit layout, from the gate-level lowering

The analogue of ForShor's `ResourceModel` / `Workspace.reserveNeed` for PTP,
read off the circuits of `PTP/Leaf.lean` and `PTP/Node.lean` under ForShor's
own structural resource model (Cuccaro adders, shifts as wiring; basis `H, X, CNOT,
Toffoli, Rz` plus peak clean scratch ancillas). The model depends on how a negation is
realised (`NegationMethod`): `Shor.shorGateResourceModelFor m`, which is
`Shor.shorGateResourceModel` for `m = oneQubit` (complement plus a single-ancilla increment)
and charges the pre-swap negation (complement plus a Cuccaro adder against a clean
constant-one register) for `m = scratch`. Every node-level theorem below is stated for an
arbitrary `m`; the policy-level ones use `P.resourceModel`, i.e. the policy's own
`negation` field.

Proved, for one node at working width `C` (all `3k` slots of width `C`), with
`A`, `N`, `P` the numbers of `addScaled`, `negate` and `phaseProduct` operations of
the table (`P = 3k - 2` for a contract-passing table), and `S = shiftSum` the total shift of its `addScaled`
operations. An `addScaled` of shift `sh` into a `C`-bit slot is ONE Cuccaro adder of width `C - sh`
(`addScaledResources`), costing the width-`C` adder minus `(2, 5, 2) · sh` (X, CNOT, Toffoli); so over the node
the adders cost `A (5C - 7) - 5S` CNOT and so on, exactly when every shifted adder has width `≥ 3`
(`ShiftsFit C T.ops`, a hypothesis of the node theorems; `S = 0` is the earlier form).

**Sandwich-leaf children (default; `ptpNode_resources`, `ptpNode_adjToffCount`,
`ptpNode_cleanAnc_le`, `ptpNode_qubits_le`):**

    Rz      = P · C³                                  (exactly one per leaf cell)
    Toffoli = 3 (A (2C - 3) - 2S + N · negToff m C) + P · 2 (C² + C³)     (leaves: P(C² + C³) And + as many And†)
    † Toffoli (uncompute) = P · (C² + C³)
    CNOT    = 3 (A (5C - 7) - 5S + N · negCnot m C)
    X       = 3 (A (2C - 6) - 2S + N · negX m C)
    H       = 0
    model scratch ancillas ≤ nodeCleanAncFor m C A N   (≤ C + 1);  qubits touched ≤ 3 k C + 2 (slots + 2 leaf ancillas)

with `negX m C`, `negCnot m C`, `negToff m C` the `negateXGatesFor m C`, ... of `Statement.lean`: for
`oneQubit` they are `negateXGates C` (`5C - 3` / `5C + 1`), `negateCnotGates C`, `negateToffoliGates C`; for
`scratch` they are `C + (2C - 6) + 2`, `5C - 7` and `2C - 3`, so that for `scratch` the node census is the
pre-swap one `CNOT = 3 ((A + N)(5C - 7) - 5S)`, `Toffoli = 3 ((A + N)(2C - 3) - 2S) + ...`,
`X = 3 (A (2C - 6) - 2S + N (C + (2C - 6) + 2))` (`nodeCensusFor_scratch`; `S = 0`: the formulas before the shifted
adders were charged at width `C - sh`).

**CCPhase-leaf children (documented alternative; `ptpNodeCCPhase_resources`, ...):**
`Rz = P · 5C³`, `CNOT = 3 (A (5C - 7) - 5S + N · negCnot m C) + P · 2C³`,
`Toffoli = 3 (A (2C - 3) - 2S + N · negToff m C) + P · 2C³`, same `X`, `H`; qubits ≤ 3 k C.

Leaves alone (width `w` operands): sandwich `Rz = w³, Toffoli = 2(w² + w³), CNOT = 0`
(`ptpLeafSandwich_resources`, any resource model, no disjointness hypothesis);
CCPhase `Rz = 5 w³, CNOT = 2 w³, Toffoli = 2 w³` (`leafCCPhase_resources`).

`ptpResources P n` (policy level) composes the node formula recursively down
the policy's ladder, with the leaf formula at the bottom; `ptpReserveNeed P n`
is ForShor's `reserveNeed` recursion for three operands. At depth one (the
child width is a leaf width) `ptpResources` is the proved node census
(`ptpResources_depth_one`; `ptpResourcesCCPhase`, `ptpResourcesCCPhase_depth_one` for the CCPhase leaf); deeper levels compose the same node formula, which
is proved per node but whose composition is not yet a gate-level theorem
(`PTP/Node.lean`, residual).
-/

namespace Shor
namespace PTP

open Shor Operations

/-! ## The leaf -/

/-- Resources of one cell (distinct qubits). -/
theorem cell_resources (M : LowGateResourceModel) (φ : Angle) (t : Cell)
    (h : t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1) :
    LowGate.resources M (cellGate φ t) = { rz := 5, cnot := 2, toffoli := 2 } := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [cellGate, LowGate.CCPhase, LowGate.CPhase, h1, h2, h3, LowGate.resources,
    GateResources.seq]

/-- **CCPhase-leaf census**: an additive field of the leaf is `|x||y||z|` times the cell's. -/
theorem leafCCPhase_field (F : AddField) (M : LowGateResourceModel) (φ : Angle) (x y z : ExtReg)
    (h : LeafActiveDisjoint x y z) :
    F.f (LowGate.resources M (ptpLeafCCPhase φ x y z)) =
      F.f { rz := 5, cnot := 2, toffoli := 2 } * (x.width * y.width * z.width) := by
  unfold ptpLeafCCPhase
  rw [field_sequence, List.map_map, ← leafCells_length x y z]
  exact sum_const_of_mem _ _ _ fun t ht => by
    simp only [Function.comp, cell_resources M φ t (cell_distinct' h ht)]

theorem leafCCPhase_resources (M : LowGateResourceModel) (φ : Angle) (x y z : ExtReg)
    (h : LeafActiveDisjoint x y z) :
    let R := LowGate.resources M (ptpLeafCCPhase φ x y z)
    let w3 := x.width * y.width * z.width
    R.rz = 5 * w3 ∧ R.cnot = 2 * w3 ∧ R.toffoli = 2 * w3 ∧ R.x = 0 ∧ R.h = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact leafCCPhase_field fRz M φ x y z h
  · exact leafCCPhase_field fCnot M φ x y z h
  · exact leafCCPhase_field fToff M φ x y z h
  · have := leafCCPhase_field fX M φ x y z h; simpa [fX] using this
  · have := leafCCPhase_field fH M φ x y z h; simpa [fH] using this

/-! ## The node -/

/-- Resources of one operation on one operand at slot width `C` under ForShor's resource model for the
negation method `m` (`shorGateResourceModelFor m`). -/
def opRes (m : NegationMethod) (C : ℕ) {k : ℕ} : valid_ops k → GateResources
  | .addScaled _ _ _ sh => cuccaroModAddResources (shiftedAddWidth C sh)
  | .negate _ =>
      { x := negateXGatesFor m C
        cnot := negateCnotGatesFor m C
        toffoli := negateToffoliGatesFor m C
        cleanAnc := negateCleanAncFor m C }
  | _ => {}

/-- **The negation charge by method, as the closed forms of `Statement.lean`.** For `oneQubit` this is
`negateResources` (swap 001: complement plus the one-ancilla increment); for `scratch` it is the pre-swap
`negateResourcesPreSwap` (a clean constant-one register plus a Cuccaro adder). -/
theorem negateResourcesFor_eq (m : NegationMethod) (r : ExtReg) :
    negateResourcesFor m r =
      { x := negateXGatesFor m (ExtReg.width r)
        cnot := negateCnotGatesFor m (ExtReg.width r)
        toffoli := negateToffoliGatesFor m (ExtReg.width r)
        cleanAnc := negateCleanAncFor m (ExtReg.width r) } := by
  cases m <;> rfl

theorem negateCleanAncFor_pos (m : NegationMethod) (w : ℕ) : 1 ≤ negateCleanAncFor m w := by
  cases m <;> simp [negateCleanAncFor]

theorem opGate_resources (m : NegationMethod) {k : ℕ} (Lay : NodeLayout k) (s : Fin 3)
    (op : valid_ops k) :
    LowGate.resources (shorGateResourceModelFor m) (opGate Lay s op) = opRes m Lay.width op := by
  cases op with
  | shiftL i n => rfl
  | shiftR i n => rfl
  | negate i =>
      simp only [opGate, LowGate.resources, shorGateResourceModelFor_negate, negateResourcesFor_eq,
        opRes, Lay.slot_width]
  | addScaled d src neg sh =>
      simp only [opGate, LowGate.resources, shorGateResourceModelFor, shorGateResourceModel,
        addScaledResources, opRes, Lay.slot_width]
  | phaseProduct i => rfl

/-- The `scratch` node census is the pre-swap closed form (`CNOT = 3 (A + N)(5C - 7)`,
`Toffoli = 3 (A + N)(2C - 3) + ...`, `X = 3 (A (2C - 6) + N (C + (2C - 6) + 2))`) with the shifted adders' savings
`5S`, `2S`, `2S` taken off (`S` the total shift; for `S = 0` it is the pre-swap form exactly). -/
theorem nodeCensusFor_scratch (C A N P S : ℕ) (ch : Census) :
    nodeCensusFor .scratch C A N P S ch =
      ⟨P * ch.h,
       3 * (A * (2 * C - 6) - 2 * S + N * (C + (2 * C - 6) + 2)) + P * ch.x,
       3 * (A * (5 * C - 7) - 5 * S + N * (5 * C - 7)) + P * ch.cnot,
       3 * (A * (2 * C - 3) - 2 * S + N * (2 * C - 3)) + P * ch.toffoli,
       P * ch.rz⟩ := by
  simp only [nodeCensusFor, negateXGatesFor, negateCnotGatesFor, negateToffoliGatesFor]

/-- For `oneQubit` the generic node census is the one of swap 001 (`nodeCensus`). -/
theorem nodeCensusFor_oneQubit (C A N P S : ℕ) (ch : Census) :
    nodeCensusFor .oneQubit C A N P S ch = nodeCensus C A N P S ch := rfl

/-! ### The shifted-adder identity

`cuccaroModAddResources (C - sh)` plus `(2, 5, 2) · sh` (X, CNOT, Toffoli) is `cuccaroModAddResources C` when
`sh + 3 ≤ C` (Cuccaro's formula `2m - 6`, `5m - 7`, `2m - 3`, `m ≥ 3`). -/

/-- What a shift of `s` saves on the adder: `2 s` X, `5 s` CNOT, `2 s` Toffoli. -/
def shiftDelta (s : ℕ) : GateResources := { x := 2 * s, cnot := 5 * s, toffoli := 2 * s }

theorem shiftDelta_add (a b : ℕ) :
    GateResources.seq (shiftDelta a) (shiftDelta b) = shiftDelta (a + b) := by
  simp only [GateResources.seq, shiftDelta]
  congr 1 <;> omega

theorem cuccaro_shift (C sh : ℕ) (h : sh + 3 ≤ C) :
    GateResources.seq (cuccaroModAddResources (shiftedAddWidth C sh)) (shiftDelta sh) =
      cuccaroModAddResources C := by
  simp only [GateResources.seq, shiftDelta, cuccaroModAddResources, shiftedAddWidth]
  congr 1 <;> omega

theorem shiftSum_cons_addScaled {k : ℕ} (d s : Fin k) (neg : Bool) (sh : ℕ) (ops : Prog k) :
    shiftSum (.addScaled d s neg sh :: ops) = sh + shiftSum ops := by
  simp [shiftSum, shiftList]

/-- The total shift of `ops` is at most `A · (C - 3)` when every shifted adder fits. -/
theorem shiftSum_le {k : ℕ} (C : ℕ) (ops : Prog k) (h : ShiftsFit C ops) :
    shiftSum ops ≤ addCount ops * (C - 3) := by
  induction ops with
  | nil => simp [shiftSum, shiftList]
  | cons op ops ih =>
      cases op with
      | addScaled d s neg sh =>
          have hs : sh + 3 ≤ C := h sh (by simp [shiftList])
          have h' : ShiftsFit C ops := fun x hx => h x (by simp [shiftList, hx])
          have := ih h'
          have h3 : sh ≤ C - 3 := by omega
          rw [shiftSum_cons_addScaled]
          simp only [addCount]
          nlinarith [h3, this]
      | shiftL i n => simpa [shiftSum, shiftList, addCount] using ih h
      | shiftR i n => simpa [shiftSum, shiftList, addCount] using ih h
      | negate i => simpa [shiftSum, shiftList, addCount] using ih h
      | phaseProduct i => simpa [shiftSum, shiftList, addCount] using ih h

/-- The three savings fit under the adders' counts: `2 S ≤ A (2C - 6)`, `5 S ≤ A (5C - 7)`, `2 S ≤ A (2C - 3)`. -/
theorem shiftSum_le_fields {k : ℕ} (C : ℕ) (ops : Prog k) (h : ShiftsFit C ops) :
    2 * shiftSum ops ≤ addCount ops * (2 * C - 6) ∧ 5 * shiftSum ops ≤ addCount ops * (5 * C - 7) ∧
      2 * shiftSum ops ≤ addCount ops * (2 * C - 3) := by
  have h1 := shiftSum_le C ops h
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * shiftSum ops ≤ 2 * (addCount ops * (C - 3)) := Nat.mul_le_mul_left _ h1
      _ = addCount ops * (2 * C - 6) := by rw [Nat.mul_left_comm]; congr 1; omega
  · calc 5 * shiftSum ops ≤ 5 * (addCount ops * (C - 3)) := Nat.mul_le_mul_left _ h1
      _ ≤ addCount ops * (5 * C - 7) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  · calc 2 * shiftSum ops ≤ 2 * (addCount ops * (C - 3)) := Nat.mul_le_mul_left _ h1
      _ ≤ addCount ops * (2 * C - 3) := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)

/-- An additive field of the body, operation by operation. -/
def bodyField (F : AddField) (m : NegationMethod) {k : ℕ} (C : ℕ) (childF : ℕ) : Prog k → ℕ
  | [] => 0
  | .phaseProduct _ :: ops => childF + bodyField F m C childF ops
  | op :: ops => 3 * F.f (opRes m C op) + bodyField F m C childF ops

theorem body_field (F : AddField) (m : NegationMethod) {k : ℕ} (Lay : NodeLayout k)
    (child : ℕ → Fin k → LowGate)
    (childF : ℕ)
    (hchild : ∀ t i, F.f (LowGate.resources (shorGateResourceModelFor m) (child t i)) = childF) :
    ∀ (ops : Prog k) (t : ℕ),
      F.f (LowGate.resources (shorGateResourceModelFor m) (body Lay child t ops)) =
        bodyField F m Lay.width childF ops
  | [], t => by simp [body, bodyField, LowGate.resources, F.zero]
  | op :: ops, t => by
      cases op with
      | phaseProduct i =>
          simp only [body, LowGate.resources, F.seq, bodyField, hchild,
            body_field F m Lay child childF hchild ops]
      | _ =>
          simp only [body, opGates, LowGate.resources, F.seq, bodyField, opGate_resources,
            body_field F m Lay child childF hchild ops]
          ring



/-- Arithmetic of the closed forms: if the field plus the saving `d` of the shifted adders is the old closed form,
then the field is the old closed form with `d` taken off the adders' part (`d ≤ a`). -/
theorem census_close {R a d b e : ℕ} (hle : d ≤ a) (h : R + 3 * d = 3 * (a + b) + e) :
    R = 3 * (a - d + b) + e := by omega

/-- **The body field in closed form.** With `S = shiftSum ops` the total shift of the table's adds, the field of
the body plus `3 · F(shiftDelta S)` (the saving of the shifted adders, over the three slots) is the old per-add
closed form `3 (A · F(adder C) + N · F(negation C)) + P · childF`. Needs `ShiftsFit C ops`. -/
theorem bodyField_eq (F : AddField) (m : NegationMethod) {k : ℕ} (C childF : ℕ) :
    ∀ ops : Prog k, ShiftsFit C ops →
      bodyField F m C childF ops + 3 * F.f (shiftDelta (shiftSum ops)) =
        3 * (addCount ops * F.f (cuccaroModAddResources C) +
          negCount ops * F.f (opRes m C (.negate (k := 1) 0))) + cpCount ops * childF
  | [], _ => by
      have : shiftDelta (shiftSum ([] : Prog k)) = {} := by simp [shiftSum, shiftList, shiftDelta]
      simp [bodyField, addCount, negCount, cpCount, this, F.zero]
  | op :: ops, h => by
      have h' : ShiftsFit C ops := fun x hx => h x (by cases op <;> simp_all [shiftList])
      have ih := bodyField_eq F m C childF ops h'
      cases op with
      | addScaled d s neg sh =>
          have hs : sh + 3 ≤ C := h sh (by simp [shiftList])
          have e1 := F.seq (cuccaroModAddResources (shiftedAddWidth C sh)) (shiftDelta sh)
          rw [cuccaro_shift C sh hs] at e1
          have e2 := F.seq (shiftDelta sh) (shiftDelta (shiftSum ops))
          rw [shiftDelta_add] at e2
          simp only [shiftSum_cons_addScaled, bodyField, addCount, negCount, cpCount, opRes] at ih ⊢
          nlinarith [e1, e2, ih]
      | shiftL i n =>
          have hS : shiftSum (.shiftL i n :: ops) = shiftSum ops := rfl
          simp only [bodyField, addCount, negCount, cpCount, opRes, F.zero, hS, mul_zero, zero_add]
          exact ih
      | shiftR i n =>
          have hS : shiftSum (.shiftR i n :: ops) = shiftSum ops := rfl
          simp only [bodyField, addCount, negCount, cpCount, opRes, F.zero, hS, mul_zero, zero_add]
          exact ih
      | negate i =>
          have hS : shiftSum (.negate i :: ops) = shiftSum ops := rfl
          simp only [bodyField, addCount, negCount, cpCount, opRes, hS] at ih ⊢
          nlinarith [ih]
      | phaseProduct i =>
          have hS : shiftSum (.phaseProduct i :: ops) = shiftSum ops := rfl
          simp only [bodyField, addCount, negCount, cpCount, hS]
          nlinarith [ih]

/-- **PTP node census (one node, sandwich-leaf children), proved from the lowering, for negation
method `m`.** Exactly one Rz per leaf cell: `P · C³`. With `S = shiftSum T.ops` the total shift of the table's
adds, the adders cost `A · (5C - 7) - 5S` CNOT (resp. `A (2C - 3) - 2S` Toffoli, `A (2C - 6) - 2S` X): each
`addScaled` of shift `sh` is one Cuccaro adder of width `C - sh`. Needs `ShiftsFit C T.ops` (every shifted adder
of width `≥ 3`). -/
theorem ptpNode_resourcesFor (m : NegationMethod) (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ)
    (φ : Angle) (ta ua : ℕ) (hS : ShiftsFit Lay.width T.ops) :
    let R := LowGate.resources (shorGateResourceModelFor m) (ptpNode T Lay n φ ta ua)
    let C := Lay.width
    let A := addCount T.ops
    let N := negCount T.ops
    let P := cpCount T.ops
    let S := shiftSum T.ops
    R.rz = P * (C * C * C) ∧
    R.cnot = 3 * (A * (5 * C - 7) - 5 * S + N * negateCnotGatesFor m C) ∧
    R.toffoli = 3 * (A * (2 * C - 3) - 2 * S + N * negateToffoliGatesFor m C) +
      P * (2 * (C * C + C * C * C)) ∧
    R.x = 3 * (A * (2 * C - 6) - 2 * S + N * negateXGatesFor m C) ∧
    R.h = 0 := by
  intro R C A N P S
  have hw : ∀ s i, (Lay.slot s i).width = C := Lay.slot_width
  have go : ∀ F : AddField, F.f R + 3 * F.f (shiftDelta S) =
      3 * (A * F.f (cuccaroModAddResources C) + N * F.f (opRes m C (.negate (k := 1) 0))) +
        P * (C * C * (2 * F.f { toffoli := 1 } + C * F.f { toffoli := 2, rz := 1 })) := fun F =>
    (congrArg (· + 3 * F.f (shiftDelta S))
      (body_field F m Lay (fun t i => ptpLeafSandwich (φ * coeffN T n t) (Lay.slot 0 i)
        (Lay.slot 1 i) (Lay.slot 2 i) ta ua)
      (C * C * (2 * F.f { toffoli := 1 } + C * F.f { toffoli := 2, rz := 1 }))
      (fun t i => by rw [leafSandwich_field, hw, hw, hw]) T.ops 0)).trans
      (bodyField_eq F m C _ T.ops hS)
  obtain ⟨hf1, hf2, hf3⟩ := shiftSum_le_fields C T.ops hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := go fRz; simp only [fRz, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.rz = _
    nlinarith [h]
  · have h := go fCnot; simp only [fCnot, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.cnot = _
    have e : A * (5 * C - 7) - 5 * S + 5 * S = A * (5 * C - 7) := Nat.sub_add_cancel hf2
    nlinarith [h, e]
  · have h := go fToff; simp only [fToff, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.toffoli = _
    have e : A * (2 * C - 3) - 2 * S + 2 * S = A * (2 * C - 3) := Nat.sub_add_cancel hf3
    nlinarith [h, e]
  · have h := go fX; simp only [fX, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.x = _
    have e : A * (2 * C - 6) - 2 * S + 2 * S = A * (2 * C - 6) := Nat.sub_add_cancel hf1
    nlinarith [h, e]
  · have h := go fH; simp only [fH, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.h = _
    nlinarith [h]

/-- The `oneQubit` instance of `ptpNode_resourcesFor` (`shorGateResourceModel`). -/
theorem ptpNode_resources (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle) (ta ua : ℕ)
    (hS : ShiftsFit Lay.width T.ops) :
    let R := LowGate.resources shorGateResourceModel (ptpNode T Lay n φ ta ua)
    let C := Lay.width
    let A := addCount T.ops
    let N := negCount T.ops
    let P := cpCount T.ops
    let S := shiftSum T.ops
    R.rz = P * (C * C * C) ∧
    R.cnot = 3 * (A * (5 * C - 7) - 5 * S + N * negateCnotGates C) ∧
    R.toffoli = 3 * (A * (2 * C - 3) - 2 * S + N * negateToffoliGates C) +
      P * (2 * (C * C + C * C * C)) ∧
    R.x = 3 * (A * (2 * C - 6) - 2 * S + N * negateXGates C) ∧
    R.h = 0 :=
  ptpNode_resourcesFor .oneQubit T Lay n φ ta ua hS

/-- Uncomputing Toffolis (`† Toffoli`, the Qualtran And†) of the node: all in the
leaves, `P · (C² + C³)`; the same number of computing Toffolis (And) are in the
leaves, the rest of `R.toffoli` is the Cuccaro arithmetic. -/
theorem ptpNode_adjToffCount (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle)
    (ta ua : ℕ) :
    adjToffCount (ptpNode T Lay n φ ta ua) =
      cpCount T.ops * (Lay.width * Lay.width + Lay.width * Lay.width * Lay.width) := by
  have hw : ∀ s i, (Lay.slot s i).width = Lay.width := Lay.slot_width
  have hleaf : ∀ (θ : Angle) (i : Fin T.k), adjToffCount (ptpLeafSandwich θ (Lay.slot 0 i)
      (Lay.slot 1 i) (Lay.slot 2 i) ta ua) = Lay.width * Lay.width + Lay.width * Lay.width * Lay.width := by
    intro θ i
    have := (ptpLeafSandwich_counts θ (Lay.slot 0 i) (Lay.slot 1 i) (Lay.slot 2 i) ta ua).2.2.1
    rw [this, hw, hw, hw]
  have hop : ∀ (s : Fin 3) (op : valid_ops T.k), adjToffCount (opGate Lay s op) = 0 := by
    intro s op; cases op <;> rfl
  unfold ptpNode
  generalize 0 = t
  induction T.ops generalizing t with
  | nil => simp [body, adjToffCount, cpCount]
  | cons op ops ih =>
      cases op with
      | phaseProduct i =>
          simp only [body, adjToffCount, hleaf, ih, cpCount]; ring
      | _ =>
          simp only [body, opGates, adjToffCount, hop, ih, cpCount]; ring

/-- **PTP node census, CCPhase-leaf children** (documented alternative), for negation method `m`
(shifted adders as in `ptpNode_resourcesFor`; needs `ShiftsFit C T.ops`). -/
theorem ptpNodeCCPhase_resourcesFor (m : NegationMethod) (T : PTPTable) (Lay : NodeLayout T.k)
    (n : ℕ) (φ : Angle) (hS : ShiftsFit Lay.width T.ops) :
    let R := LowGate.resources (shorGateResourceModelFor m) (ptpNodeCCPhase T Lay n φ)
    let C := Lay.width
    let A := addCount T.ops
    let N := negCount T.ops
    let P := cpCount T.ops
    let S := shiftSum T.ops
    R.rz = P * (5 * (C * C * C)) ∧
    R.cnot = 3 * (A * (5 * C - 7) - 5 * S + N * negateCnotGatesFor m C) + P * (2 * (C * C * C)) ∧
    R.toffoli = 3 * (A * (2 * C - 3) - 2 * S + N * negateToffoliGatesFor m C) + P * (2 * (C * C * C)) ∧
    R.x = 3 * (A * (2 * C - 6) - 2 * S + N * negateXGatesFor m C) ∧
    R.h = 0 := by
  intro R C A N P S
  have hw : ∀ s i, (Lay.slot s i).width = C := Lay.slot_width
  have go : ∀ F : AddField, F.f R + 3 * F.f (shiftDelta S) =
      3 * (A * F.f (cuccaroModAddResources C) + N * F.f (opRes m C (.negate (k := 1) 0))) +
        P * (F.f { rz := 5, cnot := 2, toffoli := 2 } * (C * C * C)) := fun F =>
    (congrArg (· + 3 * F.f (shiftDelta S))
      (body_field F m Lay (fun t i => ptpLeafCCPhase (φ * coeffN T n t) (Lay.slot 0 i) (Lay.slot 1 i)
        (Lay.slot 2 i)) (F.f { rz := 5, cnot := 2, toffoli := 2 } * (C * C * C))
      (fun t i => by rw [leafCCPhase_field F _ _ _ _ _ (triple_disjoint Lay i), hw, hw, hw]) T.ops 0)).trans
      (bodyField_eq F m C _ T.ops hS)
  obtain ⟨hf1, hf2, hf3⟩ := shiftSum_le_fields C T.ops hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := go fRz; simp only [fRz, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.rz = _
    nlinarith [h]
  · have h := go fCnot; simp only [fCnot, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.cnot = _
    have e : A * (5 * C - 7) - 5 * S + 5 * S = A * (5 * C - 7) := Nat.sub_add_cancel hf2
    nlinarith [h, e]
  · have h := go fToff; simp only [fToff, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.toffoli = _
    have e : A * (2 * C - 3) - 2 * S + 2 * S = A * (2 * C - 3) := Nat.sub_add_cancel hf3
    nlinarith [h, e]
  · have h := go fX; simp only [fX, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.x = _
    have e : A * (2 * C - 6) - 2 * S + 2 * S = A * (2 * C - 6) := Nat.sub_add_cancel hf1
    nlinarith [h, e]
  · have h := go fH; simp only [fH, shiftDelta, opRes, cuccaroModAddResources] at h
    show R.h = _
    nlinarith [h]

/-- The `oneQubit` instance of `ptpNodeCCPhase_resourcesFor` (`shorGateResourceModel`). -/
theorem ptpNodeCCPhase_resources (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle)
    (hS : ShiftsFit Lay.width T.ops) :
    let R := LowGate.resources shorGateResourceModel (ptpNodeCCPhase T Lay n φ)
    let C := Lay.width
    let A := addCount T.ops
    let N := negCount T.ops
    let P := cpCount T.ops
    let S := shiftSum T.ops
    R.rz = P * (5 * (C * C * C)) ∧
    R.cnot = 3 * (A * (5 * C - 7) - 5 * S + N * negateCnotGates C) + P * (2 * (C * C * C)) ∧
    R.toffoli = 3 * (A * (2 * C - 3) - 2 * S + N * negateToffoliGates C) + P * (2 * (C * C * C)) ∧
    R.x = 3 * (A * (2 * C - 6) - 2 * S + N * negateXGates C) ∧
    R.h = 0 :=
  ptpNodeCCPhase_resourcesFor .oneQubit T Lay n φ hS

/-- **Peak model scratch of a body, tight, for method `m`.** If every child needs at most `c` clean qubits,
the body needs at most `max (nodeCleanAncFor m C A N) c`: one for the Cuccaro carry of an addition, and
`negateCleanAncFor m C` (`1` for `oneQubit`, `C + 1` for `scratch`) for a negation. -/
theorem body_cleanAnc_leFor (m : NegationMethod) {k : ℕ} (Lay : NodeLayout k)
    (child : ℕ → Fin k → LowGate) (c : ℕ)
    (hchild : ∀ t i, (LowGate.resources (shorGateResourceModelFor m) (child t i)).cleanAnc ≤ c) :
    ∀ (ops : Prog k) (t : ℕ),
      (LowGate.resources (shorGateResourceModelFor m) (body Lay child t ops)).cleanAnc ≤
        max (nodeCleanAncFor m Lay.width (addCount ops) (negCount ops)) c := by
  have hpos := negateCleanAncFor_pos m Lay.width
  intro ops
  induction ops with
  | nil => intro t; simp [body, LowGate.resources]
  | cons op ops ih =>
      intro t
      have ih' := ih t
      have ih1 := ih (t + 1)
      cases op with
      | phaseProduct i =>
          simp only [body, LowGate.resources, GateResources.seq, addCount, negCount]
          exact max_le (le_trans (hchild _ i) (le_max_right _ _)) ih1
      | shiftL i n =>
          simp only [body, opGates, LowGate.resources, GateResources.seq, addCount, negCount,
            opGate_resources, opRes]
          simpa using ih'
      | shiftR i n =>
          simp only [body, opGates, LowGate.resources, GateResources.seq, addCount, negCount,
            opGate_resources, opRes]
          simpa using ih'
      | negate i =>
          simp only [body, opGates, LowGate.resources, GateResources.seq, addCount, negCount,
            opGate_resources, opRes]
          simp only [nodeCleanAncFor] at ih' ⊢
          split_ifs at ih' ⊢ <;> simp_all <;> omega
      | addScaled d src neg sh =>
          simp only [body, opGates, LowGate.resources, GateResources.seq, addCount, negCount,
            opGate_resources, opRes, cuccaroModAddResources]
          simp only [nodeCleanAncFor] at ih' ⊢
          split_ifs at ih' ⊢ <;> simp_all <;> omega

/-- Peak model scratch of a body whose children need none: at most `C + 1`.
After modular swap 001 a negation charges one clean ancilla and an addition one, so under `oneQubit` this bound is
loose (the true peak is `1`, `body_cleanAnc_leFor`); under `scratch` it is the negation's constant-one register plus
the Cuccaro carry, and tight. -/
theorem body_cleanAnc_le {k : ℕ} (Lay : NodeLayout k) (child : ℕ → Fin k → LowGate)
    (hchild : ∀ t i, (LowGate.resources shorGateResourceModel (child t i)).cleanAnc = 0) :
    ∀ (ops : Prog k) (t : ℕ),
      (LowGate.resources shorGateResourceModel (body Lay child t ops)).cleanAnc ≤ Lay.width + 1 := by
  intro ops t
  refine (body_cleanAnc_leFor .oneQubit Lay child 0 (fun t i => (hchild t i).le) ops t).trans ?_
  simp only [nodeCleanAncFor, negateCleanAncFor, max_le_iff]
  split_ifs <;> omega

/-- Peak model scratch ancillas of the (sandwich) node under method `m`: at most `nodeCleanAncFor m C A N`.
The two leaf ancillas `ta`, `ua` are explicit qubits, counted in `ptpNode_qubits_le`. -/
theorem ptpNode_cleanAnc_leFor (m : NegationMethod) (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ)
    (φ : Angle) (ta ua : ℕ) :
    (LowGate.resources (shorGateResourceModelFor m) (ptpNode T Lay n φ ta ua)).cleanAnc ≤
      nodeCleanAncFor m Lay.width (addCount T.ops) (negCount T.ops) := by
  refine (body_cleanAnc_leFor m Lay _ 0
    (fun _ _ => (leafSandwich_cleanAnc _ _ _ _ _ _ _).le) T.ops 0).trans ?_
  simp

/-- Peak model scratch ancillas of the (sandwich) node: at most `C + 1`. The two leaf
ancillas `ta`, `ua` are explicit qubits, counted in `ptpNode_qubits_le`. -/
theorem ptpNode_cleanAnc_le (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle)
    (ta ua : ℕ) :
    (LowGate.resources shorGateResourceModel (ptpNode T Lay n φ ta ua)).cleanAnc ≤ Lay.width + 1 :=
  body_cleanAnc_le Lay _ (fun _ _ => leafSandwich_cleanAnc _ _ _ _ _ _ _) T.ops 0

theorem ptpNodeCCPhase_cleanAnc_leFor (m : NegationMethod) (T : PTPTable) (Lay : NodeLayout T.k)
    (n : ℕ) (φ : Angle) :
    (LowGate.resources (shorGateResourceModelFor m) (ptpNodeCCPhase T Lay n φ)).cleanAnc ≤
      nodeCleanAncFor m Lay.width (addCount T.ops) (negCount T.ops) := by
  have hleaf : ∀ (θ : Angle) (x y z : ExtReg),
      (LowGate.resources (shorGateResourceModelFor m) (ptpLeafCCPhase θ x y z)).cleanAnc = 0 := by
    intro θ x y z
    unfold ptpLeafCCPhase
    induction leafCells x y z with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.map_cons, LowGate.sequence, LowGate.resources, GateResources.seq, ih]
        simp only [cellGate, LowGate.CCPhase, LowGate.CPhase]
        split_ifs <;> simp [LowGate.resources, GateResources.seq]
  refine (body_cleanAnc_leFor m Lay _ 0 (fun _ _ => (hleaf _ _ _ _).le) T.ops 0).trans ?_
  simp

theorem ptpNodeCCPhase_cleanAnc_le (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle) :
    (LowGate.resources shorGateResourceModel (ptpNodeCCPhase T Lay n φ)).cleanAnc ≤ Lay.width + 1 := by
  refine (ptpNodeCCPhase_cleanAnc_leFor .oneQubit T Lay n φ).trans ?_
  simp only [nodeCleanAncFor, negateCleanAncFor]
  split_ifs <;> omega

/-! ## Qubits -/

/-- All qubits of the node's slots. -/
def slotQubits {k : ℕ} (Lay : NodeLayout k) : Finset ℕ :=
  Finset.univ.biUnion fun s : Fin 3 => Finset.univ.biUnion fun i : Fin k =>
    (Lay.slot s i).active.qubits.toFinset

theorem mem_slotQubits {k : ℕ} (Lay : NodeLayout k) {s : Fin 3} {i : Fin k} {q : ℕ}
    (h : q ∈ (Lay.slot s i).active.qubits) : q ∈ slotQubits Lay := by
  simp only [slotQubits, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨s, i, h⟩

theorem slotQubits_card_le {k : ℕ} (Lay : NodeLayout k) :
    (slotQubits Lay).card ≤ 3 * k * Lay.width := by
  unfold slotQubits
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : ∀ s : Fin 3, (Finset.univ.biUnion fun i : Fin k =>
      (Lay.slot s i).active.qubits.toFinset).card ≤ k * Lay.width := by
    intro s
    refine (Finset.card_biUnion_le).trans ?_
    have : ∀ i : Fin k, ((Lay.slot s i).active.qubits.toFinset).card ≤ Lay.width := by
      intro i
      refine (List.toFinset_card_le _).trans ?_
      have := Lay.slot_width s i
      simp only [ExtReg.width, regSize, Reg.width] at this
      omega
    calc (∑ i : Fin k, ((Lay.slot s i).active.qubits.toFinset).card)
        ≤ ∑ _i : Fin k, Lay.width := Finset.sum_le_sum fun i _ => this i
      _ = k * Lay.width := by simp
  calc (∑ s : Fin 3, (Finset.univ.biUnion fun i : Fin k =>
        (Lay.slot s i).active.qubits.toFinset).card)
      ≤ ∑ _s : Fin 3, k * Lay.width := Finset.sum_le_sum fun s _ => h1 s
    _ = 3 * k * Lay.width := by simp; ring

theorem usedQubits_CCPhase_subset (a c d : ℕ) (θ : Angle) :
    LowGate.usedQubits (LowGate.CCPhase a c d θ) ⊆ {a, c, d} := by
  intro q hq
  simp only [LowGate.CCPhase, LowGate.CPhase] at hq
  split_ifs at hq <;> simp [LowGate.usedQubits] at hq <;> simp <;> tauto

/-- A body touches only the slots and what its children touch. -/
theorem body_usedQubits_subset {k : ℕ} (Lay : NodeLayout k) (child : ℕ → Fin k → LowGate)
    (S : Finset ℕ) (hS : slotQubits Lay ⊆ S) (hchild : ∀ t i, LowGate.usedQubits (child t i) ⊆ S) :
    ∀ (ops : Prog k) (t : ℕ), LowGate.usedQubits (body Lay child t ops) ⊆ S := by
  have hop : ∀ (s : Fin 3) (op : valid_ops k), LowGate.usedQubits (opGate Lay s op) ⊆ S := by
    intro s op q hq
    apply hS
    cases op with
    | shiftL i n => exact mem_slotQubits Lay (by simpa [opGate, LowGate.usedQubits, extRegActiveQubits] using hq)
    | shiftR i n => exact mem_slotQubits Lay (by simpa [opGate, LowGate.usedQubits, extRegActiveQubits] using hq)
    | negate i => exact mem_slotQubits Lay (by simpa [opGate, LowGate.usedQubits, extRegActiveQubits] using hq)
    | addScaled d src neg sh =>
        simp only [opGate, LowGate.usedQubits, extRegActiveQubits, Finset.mem_union,
          List.mem_toFinset] at hq
        rcases hq with hq | hq
        · exact mem_slotQubits Lay hq
        · exact mem_slotQubits Lay hq
    | phaseProduct i => simp [opGate, LowGate.usedQubits] at hq
  intro ops
  induction ops with
  | nil => intro t; simp [body, LowGate.usedQubits]
  | cons op ops ih =>
      intro t
      cases op with
      | phaseProduct i =>
          simp only [body, LowGate.usedQubits]
          exact Finset.union_subset (hchild _ i) (ih _)
      | _ =>
          simp only [body, opGates, LowGate.usedQubits]
          exact Finset.union_subset (Finset.union_subset (hop _ _)
            (Finset.union_subset (hop _ _) (hop _ _))) (ih _)

/-- **Qubits touched by the (sandwich) node**: the `3k` slots and the two leaf ancillas. -/
theorem ptpNode_usedQubits_subset (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle)
    (ta ua : ℕ) :
    LowGate.usedQubits (ptpNode T Lay n φ ta ua) ⊆ slotQubits Lay ∪ {ta, ua} := by
  refine body_usedQubits_subset Lay _ _ Finset.subset_union_left (fun t i => ?_) T.ops 0
  refine (ptpLeafSandwich_usedQubits_subset _ _ _ _ _ _).trans ?_
  have h : ∀ s, extRegActiveQubits (Lay.slot s i) ⊆ slotQubits Lay := fun s q hq =>
    mem_slotQubits Lay (by simpa [extRegActiveQubits] using hq)
  exact Finset.union_subset_union
    (Finset.union_subset (Finset.union_subset (h 0) (h 1)) (h 2)) (subset_refl _)

theorem ptpNode_qubits_le (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle) (ta ua : ℕ) :
    (LowGate.usedQubits (ptpNode T Lay n φ ta ua)).card ≤ 3 * T.k * Lay.width + 2 :=
  (Finset.card_le_card (ptpNode_usedQubits_subset T Lay n φ ta ua)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (slotQubits_card_le Lay)
      (Finset.card_le_two)))

/-- Qubits touched by the CCPhase node: inside the `3k` slots. -/
theorem ptpNodeCCPhase_usedQubits_subset (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle) :
    LowGate.usedQubits (ptpNodeCCPhase T Lay n φ) ⊆ slotQubits Lay := by
  refine body_usedQubits_subset Lay _ _ (subset_refl _) (fun t i => ?_) T.ops 0
  unfold ptpLeafCCPhase
  have hc : ∀ c ∈ leafCells (Lay.slot 0 i) (Lay.slot 1 i) (Lay.slot 2 i),
      LowGate.usedQubits (cellGate (φ * coeffN T n t) c) ⊆ slotQubits Lay := by
    intro c hc q hq
    obtain ⟨h0, h1, h2⟩ := mem_triples hc
    have := usedQubits_CCPhase_subset _ _ _ _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact mem_slotQubits Lay (LowerGateClass.signedTerms_fst_mem h0)
    · exact mem_slotQubits Lay (LowerGateClass.signedTerms_fst_mem h1)
    · exact mem_slotQubits Lay (LowerGateClass.signedTerms_fst_mem h2)
  have gen : ∀ cs : List Cell, (∀ c ∈ cs, LowGate.usedQubits (cellGate (φ * coeffN T n t) c) ⊆
      slotQubits Lay) → LowGate.usedQubits (LowGate.sequence (cs.map (cellGate (φ * coeffN T n t)))) ⊆
        slotQubits Lay := by
    intro cs
    induction cs with
    | nil => intro _; simp [LowGate.sequence, LowGate.usedQubits]
    | cons c cs ih =>
        intro h
        simp only [List.map_cons, LowGate.sequence, LowGate.usedQubits]
        exact Finset.union_subset (h c (by simp)) (ih fun c' h' => h c' (by simp [h']))
  exact gen _ hc

theorem ptpNodeCCPhase_qubits_le (T : PTPTable) (Lay : NodeLayout T.k) (n : ℕ) (φ : Angle) :
    (LowGate.usedQubits (ptpNodeCCPhase T Lay n φ)).card ≤ 3 * T.k * Lay.width :=
  (Finset.card_le_card (ptpNodeCCPhase_usedQubits_subset T Lay n φ)).trans (slotQubits_card_le Lay)

/-! ## Policy-level census (composition of the proved node formula) -/


def Census.total (c : Census) : ℕ := c.h + c.x + c.cnot + c.toffoli + c.rz


/-- CCPhase-leaf census at width `w` (documented alternative). -/
def leafCensusCCPhase (w : ℕ) : Census :=
  ⟨0, 0, 2 * (w * w * w), 2 * (w * w * w), 5 * (w * w * w)⟩


/-- **Policy-level PTP census** at width `n`: the node formula composed down the
ladder, leaf formula at the bottom. -/
def ptpResources (P : PTPPolicy) (n : ℕ) : Census :=
  match P.choose n with
  | none => leafCensus n
  | some T =>
      if _h : childWidth n T.ops < n then
        nodeCensusFor P.negation (childWidth n T.ops) (addCount T.ops) (negCount T.ops)
          (cpCount T.ops) (shiftSum T.ops) (ptpResources P (childWidth n T.ops))
      else leafCensus n
termination_by n

/-- Policy-level PTP census with CCPhase leaves (documented alternative) at width `n`: the node formula composed down the
ladder, leaf formula at the bottom. -/
def ptpResourcesCCPhase (P : PTPPolicy) (n : ℕ) : Census :=
  match P.choose n with
  | none => leafCensusCCPhase n
  | some T =>
      if _h : childWidth n T.ops < n then
        nodeCensusFor P.negation (childWidth n T.ops) (addCount T.ops) (negCount T.ops)
          (cpCount T.ops) (shiftSum T.ops) (ptpResourcesCCPhase P (childWidth n T.ops))
      else leafCensusCCPhase n
termination_by n




/-- Logical qubits with CCPhase leaves (no leaf ancilla; documented alternative). -/
def ptpQubitsCCPhase (P : PTPPolicy) (n : ℕ) : ℕ :=
  3 * n + 3 * ptpReserveNeed P n + ptpCleanAnc P n

/-- **Depth one is the proved circuit.** When the policy's node at `n` has leaf
children (the child width selects the leaf), every additive field of
`ptpResources` equals the resources of the gate-level node `ptpNode` (sandwich
leaves) at working width `C = childWidth n T.ops`. -/
theorem ptpResources_depth_one (P : PTPPolicy) (n : ℕ) (T : PTPTable) (hc : P.choose n = some T)
    (hlt : childWidth n T.ops < n) (hleaf : P.choose (childWidth n T.ops) = none)
    (Lay : NodeLayout T.k) (hw : Lay.width = childWidth n T.ops) (φ : Angle) (ta ua : ℕ)
    (hS : ShiftsFit (childWidth n T.ops) T.ops) :
    let R := LowGate.resources P.resourceModel (ptpNode T Lay n φ ta ua)
    let c := ptpResources P n
    c.rz = R.rz ∧ c.cnot = R.cnot ∧ c.toffoli = R.toffoli ∧ c.x = R.x ∧ c.h = R.h := by
  intro R c
  have hc' : c = nodeCensusFor P.negation (childWidth n T.ops) (addCount T.ops) (negCount T.ops)
      (cpCount T.ops) (shiftSum T.ops) (leafCensus (childWidth n T.ops)) := by
    simp only [c]
    rw [ptpResources, hc]
    simp only [hlt, ↓reduceDIte]
    rw [ptpResources, hleaf]
  obtain ⟨h1, h2, h3, h4, h5⟩ := ptpNode_resourcesFor P.negation T Lay n φ ta ua (hw ▸ hS)
  rw [hc']
  simp only [R, PTPPolicy.resourceModel] at *
  rw [h1, h2, h3, h4, h5, hw]
  simp [nodeCensusFor, leafCensus]

/-- Depth one, CCPhase leaves (documented alternative). -/
theorem ptpResourcesCCPhase_depth_one (P : PTPPolicy) (n : ℕ) (T : PTPTable)
    (hc : P.choose n = some T) (hlt : childWidth n T.ops < n)
    (hleaf : P.choose (childWidth n T.ops) = none)
    (Lay : NodeLayout T.k) (hw : Lay.width = childWidth n T.ops) (φ : Angle)
    (hS : ShiftsFit (childWidth n T.ops) T.ops) :
    let R := LowGate.resources P.resourceModel (ptpNodeCCPhase T Lay n φ)
    let c := ptpResourcesCCPhase P n
    c.rz = R.rz ∧ c.cnot = R.cnot ∧ c.toffoli = R.toffoli ∧ c.x = R.x ∧ c.h = R.h := by
  intro R c
  have hc' : c = nodeCensusFor P.negation (childWidth n T.ops) (addCount T.ops) (negCount T.ops)
      (cpCount T.ops) (shiftSum T.ops) (leafCensusCCPhase (childWidth n T.ops)) := by
    simp only [c]
    rw [ptpResourcesCCPhase, hc]
    simp only [hlt, ↓reduceDIte]
    rw [ptpResourcesCCPhase, hleaf]
  obtain ⟨h1, h2, h3, h4, h5⟩ := ptpNodeCCPhase_resourcesFor P.negation T Lay n φ (hw ▸ hS)
  rw [hc']
  simp only [R, PTPPolicy.resourceModel] at *
  rw [h1, h2, h3, h4, h5, hw]
  simp [nodeCensusFor, leafCensusCCPhase]

end PTP
end Shor
