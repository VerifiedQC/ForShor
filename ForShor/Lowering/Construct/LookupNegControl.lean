import ForShor.Lowering.Construct.MeasuredX
import ForShor.Lowering.Construct.Lookup
import ForShor.Lowering.Construct.DirtyToffoli
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Deferred measurement and negative control for the table-lookup construction

Proves `measured_agrees` (`measuredAgreesStmt`), its cost corollary `measured_agrees_cost`,
and the negative control `measured_not_agrees_without_correction`: when the `condOnLast (czLow c x)`
phase correction of Gidney's measured AND uncompute is replaced by the identity, a superposition of
two address values produces a branch state that is not a scalar multiple of the coherent lookup state.
-/

namespace ForShor.Lowering.Construct.Lookup

open Shor Shor.AF.Quotient Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct
open ForShor.Lowering.Construct.X ForShor.Lowering.Construct.DirtyToffoli

/-- **The measured lookup is the coherent one on every branch.** Every leaf of the channel run of
`loadXOps` from a basis ket with clean AND ancillas carries the state the coherent lookup produces,
scaled by the Born factor of its measurements. -/
def measuredAgreesStmt : Prop :=
  ∀ {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (addr anc tgt : List ℕ) (T : ℕ → ℕ), LoadWiring addr anc tgt →
    ∀ β : qs.Basis, (∀ q ∈ anc, RegEncoding.bit q β = false) →
      ∀ l ∈ evalChX (qs := qs) (loadXOps addr anc tgt T) [⟨1, [], qs.ket β⟩],
        ∃ z : ℂ,
          l.st = z • LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β) ∧
          ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ measCount (loadXOps addr anc tgt T)

section Generic

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- `CZ` acts on a basis ket by its sign. -/
theorem cz_ket {c x : ℕ} (h : c ≠ x) (b : qs.Basis) :
    LowerGateClass.evalL (czLow c x) (qs.ket b)
      = (if (RegEncoding.bit c b && RegEncoding.bit x b) then (-1 : ℂ) else 1) • qs.ket b := by
  have hH := evalL_H_wset (qs := qs) x b
  have e0 : cnotBasis c x (wset x false b) = wset x (RegEncoding.bit c b) b := by
    rw [cnotBasis_eq_wset h, bit_wset_ne h, bit_wset_self, wset_wset]; simp
  have e1 : cnotBasis c x (wset x true b) = wset x (!RegEncoding.bit c b) b := by
    rw [cnotBasis_eq_wset h, bit_wset_ne h, bit_wset_self, wset_wset]
    cases RegEncoding.bit c b <;> simp
  simp only [czLow, LowerGateClass.evalL_seq]
  have hH' : LowerGateClass.evalL (LowGate.H x) (qs.ket b)
      = (1 / Real.sqrt (2 : ℝ) : ℂ) • ((1 : ℂ) • qs.ket (wset x false b)
          + (if RegEncoding.bit x b then (-1 : ℂ) else 1) • qs.ket (wset x true b)) := by
    rw [hH, one_smul]
  have hC : ∀ z0 z1 : ℂ, LowerGateClass.evalL (LowGate.CNOT c x)
      ((1 / Real.sqrt (2 : ℝ) : ℂ) • (z0 • qs.ket (wset x false b) + z1 • qs.ket (wset x true b)))
      = (1 / Real.sqrt (2 : ℝ) : ℂ) • (z0 • qs.ket (wset x (RegEncoding.bit c b) b)
          + z1 • qs.ket (wset x (!RegEncoding.bit c b) b)) := by
    intro z0 z1
    simp only [LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      LowerGateClass.evalL_CNOT_ket, e0, e1]
  rw [hH', hC]
  cases hc : RegEncoding.bit c b <;> cases hx : RegEncoding.bit x b
  · simp only [Bool.false_and, Bool.not_false, Bool.false_eq_true, ite_false]
    rw [evalL_H_two, wset_eq_self hx]
    match_scalars <;> norm_num
  · simp only [Bool.false_and, Bool.not_false, ite_true]
    rw [evalL_H_two, wset_eq_self hx]
    match_scalars <;> norm_num
  · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [add_comm, evalL_H_two, wset_eq_self hx]
    match_scalars <;> norm_num
  · simp only [Bool.true_and, Bool.not_true, ite_true]
    rw [add_comm, evalL_H_two, wset_eq_self hx]
    match_scalars <;> norm_num

/-- The measured AND uncompute splits into two equal-state branches. -/
theorem unAnd_branch [MeasureClass qs] {c x m : ℕ} (hcx : c ≠ x) (hcm : c ≠ m) (hxm : x ≠ m)
    (b : qs.Basis) (hm : RegEncoding.bit m b = (RegEncoding.bit c b && RegEncoding.bit x b))
    (w : ℚ) (r : Record) (s : ℂ) :
    evalChX (qs := qs) (unAnd c x m) [⟨w, r, s • qs.ket b⟩] =
      [⟨w, r ++ [false], ((1 / Real.sqrt 2 : ℂ) * s) • qs.ket (wset m false b)⟩,
       ⟨w, r ++ [true], ((1 / Real.sqrt 2 : ℂ) * s) • qs.ket (wset m false b)⟩] := by
  have hH : LowerGateClass.evalL (LowGate.H m) (s • qs.ket b)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ) * s) • (qs.ket (wset m false b)
          + (if RegEncoding.bit m b then (-1 : ℂ) else 1) • qs.ket (wset m true b)) := by
    rw [LowerGateClass.evalL_smul, evalL_H_wset, smul_smul, mul_comm]
  have hX : LowerGateClass.evalL (LowGate.X m) (qs.ket (wset m true b)) = qs.ket (wset m false b) := by
    rw [LowerGateClass.evalL_X_ket, bit_wset_self]
    show qs.ket (wset m false (wset m true b)) = _
    rw [wset_wset]
  have hcz : LowerGateClass.evalL (czLow c x) (qs.ket (wset m false b))
      = (if RegEncoding.bit m b then (-1 : ℂ) else 1) • qs.ket (wset m false b) := by
    rw [cz_ket hcx, bit_wset_ne hcm, bit_wset_ne hxm, hm]
  have hneg : ∀ (g : LowGate) (v : qs.State),
      LowerGateClass.evalL g (-v) = -LowerGateClass.evalL g v := by
    intro g v
    rw [← neg_one_smul ℂ v, LowerGateClass.evalL_smul, neg_one_smul]
  simp only [unAnd, evalChX, evalChX_condOnLast, hH, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, measureResetBranchL, List.getLastD_concat, map_add, map_smul,
    Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
  cases hb : RegEncoding.bit m b <;>
    simp [hX, hcz, hb, hneg, LowerGateClass.evalL_smul]

/-- The AND uncompute with the `CZ` correction removed. -/
def unAndNC (_c _x m : ℕ) : MLowGateX := .seq (.unitary (.H m)) (.measureReset m)

/-- `nodeX` with the uncorrected AND uncompute. -/
def nodeXNC : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → ℕ → MLowGateX
  | [], _, tgt, T, c => .unitary (toLow (pfan c tgt (T 0)))
  | _ :: _, [], _, _, _ => .unitary .id
  | x :: rest, m :: anc, tgt, T, c =>
      .seq (.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
        (.seq (nodeXNC rest anc tgt T m)
          (.seq (.unitary (toLow [QOp.cnot c m]))
            (.seq (nodeXNC rest anc tgt (fun v => T (2 ^ rest.length + v)) m)
              (unAndNC c x m))))

/-- `loadXOps` with the uncorrected AND uncompute. -/
def loadXOpsNC : List ℕ → List ℕ → List ℕ → (ℕ → ℕ) → MLowGateX
  | [], _, tgt, T => .unitary (toLow (xfan tgt (T 0)))
  | x :: rest, anc, tgt, T =>
      .seq (.unitary (toLow [QOp.x x]))
        (.seq (nodeXNC rest anc tgt T x)
          (.seq (.unitary (toLow [QOp.x x]))
            (nodeXNC rest anc tgt (fun v => T (2 ^ rest.length + v)) x)))

/-- The uncorrected branch carries the sign of the measured bit on the outcome-1 leaf. -/
theorem unAndNC_branch [MeasureClass qs] {c x m : ℕ}
    (b : qs.Basis) (w : ℚ) (r : Record) (s : ℂ) :
    evalChX (qs := qs) (unAndNC c x m) [⟨w, r, s • qs.ket b⟩] =
      [⟨w, r ++ [false], ((1 / Real.sqrt 2 : ℂ) * s) • qs.ket (wset m false b)⟩,
       ⟨w, r ++ [true], ((1 / Real.sqrt 2 : ℂ) * s * (if RegEncoding.bit m b then -1 else 1)) •
          qs.ket (wset m false b)⟩] := by
  have hX : ∀ (q : ℕ) (b : qs.Basis),
      LowerGateClass.evalL (LowGate.X q) (qs.ket (wset q true b)) = qs.ket (wset q false b) := by
    intro q b
    rw [LowerGateClass.evalL_X_ket, bit_wset_self]
    show qs.ket (wset q false (wset q true b)) = _
    rw [wset_wset]
  have hF : ∀ (m : ℕ) (b : qs.Basis),
      Shor.measureResetBranchL m false (LowerGateClass.evalL (LowGate.H m) (qs.ket b))
        = (1 / Real.sqrt 2 : ℂ) • qs.ket (wset m false b) := by
    intro m b
    rw [evalL_H_wset]
    simp only [Shor.measureResetBranchL, map_smul, map_add,
      Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
    simp
  have hT : ∀ (m : ℕ) (b : qs.Basis),
      Shor.measureResetBranchL m true (LowerGateClass.evalL (LowGate.H m) (qs.ket b))
        = ((1 / Real.sqrt 2 : ℂ) * (if RegEncoding.bit m b then (-1 : ℂ) else 1)) •
            qs.ket (wset m false b) := by
    intro m b
    rw [evalL_H_wset]
    simp only [Shor.measureResetBranchL, ite_true, map_smul, map_add,
      Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
    have hneg : ∀ φ : qs.State, LowerGateClass.evalL (LowGate.X m) (-φ)
        = -LowerGateClass.evalL (LowGate.X m) φ := fun φ => by
      rw [← neg_one_smul ℂ φ, LowerGateClass.evalL_smul, neg_one_smul]
    cases hb : RegEncoding.bit m b <;>
      simp [hneg, LowerGateClass.evalL_smul, hX]
  have hS : ∀ (p : ℕ) (c : Bool) (a : ℂ) (φ : qs.State),
      Shor.measureResetBranchL p c (a • φ) = a • Shor.measureResetBranchL p c φ := by
    intro p c a φ
    cases c <;> simp [Shor.measureResetBranchL, map_smul, LowerGateClass.evalL_smul]
  unfold unAndNC
  simp only [evalChX, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, LowerGateClass.evalL_smul, hS, hF, hT]
  have e1 : ∀ k : ℂ, s * (1 / (Real.sqrt 2 : ℂ) * k) = 1 / (Real.sqrt 2 : ℂ) * s * k :=
    fun k => by ring
  simp only [smul_smul, e1, mul_comm s]

/-- Two-term version of `unAndNC_branch`. -/
theorem unAndNC_branch2 [MeasureClass qs] {c x m : ℕ}
    (b₁ b₂ : qs.Basis) (w : ℚ) (r : Record) (s₁ s₂ : ℂ) :
    evalChX (qs := qs) (unAndNC c x m) [⟨w, r, s₁ • qs.ket b₁ + s₂ • qs.ket b₂⟩] =
      [⟨w, r ++ [false], ((1 / Real.sqrt 2 : ℂ) * s₁) • qs.ket (wset m false b₁)
          + ((1 / Real.sqrt 2 : ℂ) * s₂) • qs.ket (wset m false b₂)⟩,
       ⟨w, r ++ [true],
          ((1 / Real.sqrt 2 : ℂ) * s₁ * (if RegEncoding.bit m b₁ then -1 else 1)) •
            qs.ket (wset m false b₁)
          + ((1 / Real.sqrt 2 : ℂ) * s₂ * (if RegEncoding.bit m b₂ then -1 else 1)) •
            qs.ket (wset m false b₂)⟩] := by
  have hX : ∀ (q : ℕ) (b : qs.Basis),
      LowerGateClass.evalL (LowGate.X q) (qs.ket (wset q true b)) = qs.ket (wset q false b) := by
    intro q b
    rw [LowerGateClass.evalL_X_ket, bit_wset_self]
    show qs.ket (wset q false (wset q true b)) = _
    rw [wset_wset]
  have hF : ∀ (m : ℕ) (b : qs.Basis),
      Shor.measureResetBranchL m false (LowerGateClass.evalL (LowGate.H m) (qs.ket b))
        = (1 / Real.sqrt 2 : ℂ) • qs.ket (wset m false b) := by
    intro m b
    rw [evalL_H_wset]
    simp only [Shor.measureResetBranchL, map_smul, map_add,
      Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
    simp
  have hT : ∀ (m : ℕ) (b : qs.Basis),
      Shor.measureResetBranchL m true (LowerGateClass.evalL (LowGate.H m) (qs.ket b))
        = ((1 / Real.sqrt 2 : ℂ) * (if RegEncoding.bit m b then (-1 : ℂ) else 1)) •
            qs.ket (wset m false b) := by
    intro m b
    rw [evalL_H_wset]
    simp only [Shor.measureResetBranchL, ite_true, map_smul, map_add,
      Shor.Readout.measProj_qubitReg_ket, bit_wset_self]
    have hneg : ∀ φ : qs.State, LowerGateClass.evalL (LowGate.X m) (-φ)
        = -LowerGateClass.evalL (LowGate.X m) φ := fun φ => by
      rw [← neg_one_smul ℂ φ, LowerGateClass.evalL_smul, neg_one_smul]
    cases hb : RegEncoding.bit m b <;>
      simp [hneg, LowerGateClass.evalL_smul, hX]
  have hS : ∀ (p : ℕ) (c : Bool) (a : ℂ) (φ : qs.State),
      Shor.measureResetBranchL p c (a • φ) = a • Shor.measureResetBranchL p c φ := by
    intro p c a φ
    cases c <;> simp [Shor.measureResetBranchL, map_smul, LowerGateClass.evalL_smul]
  have hA : ∀ (p : ℕ) (c : Bool) (φ χ : qs.State),
      Shor.measureResetBranchL p c (φ + χ)
        = Shor.measureResetBranchL p c φ + Shor.measureResetBranchL p c χ := by
    intro p c φ χ
    cases c <;> simp [Shor.measureResetBranchL, map_add, LowerGateClass.evalL_add]
  unfold unAndNC
  simp only [evalChX, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, LowerGateClass.evalL_smul,
    LowerGateClass.evalL_add, hA, hS, hF, hT, smul_smul]
  have e1 : ∀ (s k : ℂ), s * (1 / (Real.sqrt 2 : ℂ) * k) = 1 / (Real.sqrt 2 : ℂ) * s * k :=
    fun s k => by ring
  simp only [e1, mul_comm _ (1 / (Real.sqrt 2 : ℂ))]

omit [LowerGateClass qs] in
/-- A node acts classically as the controlled payload write. -/
theorem runQ_node (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ)
    (hw : Wiring addr anc tgt c) (ht : tgt.Nodup) (b : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q b = false) :
    runQ (node addr anc tgt T c) b =
      if RegEncoding.bit c b then runQ (xfan tgt (T (val addr (bits b)))) b else b := by
  apply eq_of_bits_eq
  rw [bits_runQ, run_node addr anc tgt T c hw ht (bits b) hanc]
  by_cases hc : RegEncoding.bit c b = true
  · have hc' : bits b c = true := hc
    rw [ite_eq_left hc', ite_eq_left hc, bits_runQ]
  · have hc' : ¬ bits b c = true := hc
    rw [ite_eq_right hc', ite_eq_right hc]

/-- Before the closing Toffoli, the AND wire holds `c ∧ x`; the closing Toffoli clears it. -/
theorem runQ_node_cons (x m : ℕ) (rest anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ)
    (hw : Wiring (x :: rest) (m :: anc) tgt c) (ht : tgt.Nodup) (b : qs.Basis)
    (hanc : ∀ q ∈ m :: anc, RegEncoding.bit q b = false) :
    let pre : List QOp :=
      [QOp.x x, QOp.tof c x m, QOp.x x] ++ node rest anc tgt T m ++ [QOp.cnot c m] ++
        node rest anc tgt (fun v => T (2 ^ rest.length + v)) m
    RegEncoding.bit m (runQ pre b) = (RegEncoding.bit c b && RegEncoding.bit x b) ∧
    RegEncoding.bit c (runQ pre b) = RegEncoding.bit c b ∧
    RegEncoding.bit x (runQ pre b) = RegEncoding.bit x b ∧
    runQ (node (x :: rest) (m :: anc) tgt T c) b = wset m false (runQ pre b) := by
  intro pre
  have hcx : c ≠ x := fun h => hw.cAddr (by simp [h])
  have hcm : c ≠ m := fun h => hw.cAnc (by simp [h])
  have hxm : x ≠ m := fun h =>
    hw.addrAnc (show x ∈ x :: rest by simp) (show x ∈ m :: anc by simp [h])
  have hmanc : m ∉ anc := (List.nodup_cons.1 hw.ancNodup).1
  have hxanc : x ∉ anc := fun h =>
    hw.addrAnc (show x ∈ x :: rest by simp) (show x ∈ m :: anc by simp [h])
  have hmtgt : m ∉ tgt := hw.ancTgt (show m ∈ m :: anc by simp)
  have hxtgt : x ∉ tgt := hw.addrTgt (show x ∈ x :: rest by simp)
  have hctgt : c ∉ tgt := hw.cTgt
  have hbm : RegEncoding.bit m b = false := hanc m (by simp)
  have hwsub : Wiring rest anc tgt m :=
    { cAddr := fun h => hw.addrAnc (show m ∈ x :: rest by simp [h]) (show m ∈ m :: anc by simp)
      cAnc := hmanc
      cTgt := hmtgt
      addrAnc := fun q hq hq' =>
        hw.addrAnc (show q ∈ x :: rest by simp [hq]) (show q ∈ m :: anc by simp [hq'])
      addrTgt := fun q hq => hw.addrTgt (show q ∈ x :: rest by simp [hq])
      ancTgt := fun q hq => hw.ancTgt (show q ∈ m :: anc by simp [hq])
      ancNodup := (List.nodup_cons.1 hw.ancNodup).2
      len := by have h := hw.len; simpa using h }
  have hframe : ∀ (T0 : ℕ → ℕ) (b' : qs.Basis), (∀ q ∈ anc, RegEncoding.bit q b' = false) →
      ∀ q, q ∉ tgt →
        RegEncoding.bit q (runQ (node rest anc tgt T0 m) b') = RegEncoding.bit q b' := by
    intro T0 b' hb' q hq
    rw [runQ_node rest anc tgt T0 m hwsub ht b' hb']
    split_ifs
    · have h := congrFun (bits_runQ (xfan tgt (T0 (val rest (bits b')))) b') q
      have h2 := run_xfan_frame (payloadTargets_nodup ht (T0 (val rest (bits b')))) (bits b')
        (q := q) (fun h => hq (payloadTargets_subset h))
      simp only [bits] at h h2
      rw [h]; exact h2
    · rfl
  set T' : ℕ → ℕ := fun v => T (2 ^ rest.length + v) with hT'
  set b1 := runQ [QOp.x x, QOp.tof c x m, QOp.x x] b with hb1
  set b2 := runQ (node rest anc tgt T m) b1 with hb2
  set b3 := runQ [QOp.cnot c m] b2 with hb3
  set b4 := runQ (node rest anc tgt T' m) b3 with hb4
  have hb1m : RegEncoding.bit m b1 = (RegEncoding.bit c b && !RegEncoding.bit x b) := by
    have h := congrFun (bits_runQ [QOp.x x, QOp.tof c x m, QOp.x x] b) m
    simp only [bits] at h
    rw [hb1, h]
    simp [bits, run, QOp.apply, hcx, hcm, hxm, hxm.symm, hbm]
  have hb1o : ∀ q, q ≠ m → RegEncoding.bit q b1 = RegEncoding.bit q b := by
    intro q hq
    have h := congrFun (bits_runQ [QOp.x x, QOp.tof c x m, QOp.x x] b) q
    simp only [bits] at h
    rw [hb1, h]
    by_cases hqx : q = x
    · subst hqx; simp [bits, run, QOp.apply, hcx, hcm, hxm, Function.update_apply]
    · simp [bits, run, QOp.apply, hcx, hcm, hxm, hq, hqx, Function.update_apply]
  have hanc1 : ∀ q ∈ anc, RegEncoding.bit q b1 = false := fun q hq => by
    rw [hb1o q (fun h => hmanc (h ▸ hq))]; exact hanc q (List.mem_cons_of_mem _ hq)
  have hancTgt : ∀ q ∈ anc, q ∉ tgt := fun q hq => hw.ancTgt (List.mem_cons_of_mem _ hq)
  have hanc2 : ∀ q ∈ anc, RegEncoding.bit q b2 = false := fun q hq => by
    rw [hb2, hframe T b1 hanc1 q (hancTgt q hq)]; exact hanc1 q hq
  have hb2m : RegEncoding.bit m b2 = (RegEncoding.bit c b && !RegEncoding.bit x b) := by
    rw [hb2, hframe T b1 hanc1 m hmtgt, hb1m]
  have hb2c : RegEncoding.bit c b2 = RegEncoding.bit c b := by
    rw [hb2, hframe T b1 hanc1 c hctgt, hb1o c hcm]
  have hb2x : RegEncoding.bit x b2 = RegEncoding.bit x b := by
    rw [hb2, hframe T b1 hanc1 x hxtgt, hb1o x hxm]
  have hb3o : ∀ q, q ≠ m → RegEncoding.bit q b3 = RegEncoding.bit q b2 := by
    intro q hq
    have h := congrFun (bits_runQ [QOp.cnot c m] b2) q
    simp only [bits] at h
    rw [hb3, h]
    simp [bits, run, QOp.apply, hcm, hq]
  have hb3m : RegEncoding.bit m b3 = (RegEncoding.bit c b && RegEncoding.bit x b) := by
    have h := congrFun (bits_runQ [QOp.cnot c m] b2) m
    simp only [bits] at h
    rw [hb3, h]
    simp only [bits, run, List.foldl_cons, List.foldl_nil, QOp.apply, ite_eq_right hcm,
      Function.update_self]
    rw [hb2m, hb2c]
    cases RegEncoding.bit c b <;> cases RegEncoding.bit x b <;> simp
  have hanc3 : ∀ q ∈ anc, RegEncoding.bit q b3 = false := fun q hq => by
    rw [hb3o q (fun h => hmanc (h ▸ hq))]; exact hanc2 q hq
  have hm4 : RegEncoding.bit m b4 = (RegEncoding.bit c b && RegEncoding.bit x b) := by
    rw [hb4, hframe T' b3 hanc3 m hmtgt, hb3m]
  have hc4 : RegEncoding.bit c b4 = RegEncoding.bit c b := by
    rw [hb4, hframe T' b3 hanc3 c hctgt, hb3o c hcm, hb2c]
  have hx4 : RegEncoding.bit x b4 = RegEncoding.bit x b := by
    rw [hb4, hframe T' b3 hanc3 x hxtgt, hb3o x hxm, hb2x]
  have hpre : runQ pre b = b4 := by
    simp only [pre, runQ_append, hb4, hb3, hb2, hb1]
    rfl
  refine ⟨by rw [hpre]; exact hm4, by rw [hpre]; exact hc4, by rw [hpre]; exact hx4, ?_⟩
  have hnode : node (x :: rest) (m :: anc) tgt T c = pre ++ [QOp.tof c x m] := rfl
  rw [hnode, runQ_append, hpre]
  show toffoliBasis c x m b4 = wset m false b4
  rw [toffoliBasis_eq_wset hcx hcm hxm, hm4, hc4, hx4]
  simp

theorem wiring_sub {x m : ℕ} {rest anc tgt : List ℕ} {c : ℕ}
    (hw : Wiring (x :: rest) (m :: anc) tgt c) : Wiring rest anc tgt m :=
  { cAddr := fun h => hw.addrAnc (show m ∈ x :: rest by simp [h]) (show m ∈ m :: anc by simp)
    cAnc := (List.nodup_cons.1 hw.ancNodup).1
    cTgt := hw.ancTgt (show m ∈ m :: anc by simp)
    addrAnc := fun q hq hq' =>
      hw.addrAnc (show q ∈ x :: rest by simp [hq]) (show q ∈ m :: anc by simp [hq'])
    addrTgt := fun q hq => hw.addrTgt (show q ∈ x :: rest by simp [hq])
    ancTgt := fun q hq => hw.ancTgt (show q ∈ m :: anc by simp [hq])
    ancNodup := (List.nodup_cons.1 hw.ancNodup).2
    len := by have h := hw.len; simpa using h }

theorem wiring_top {x : ℕ} {rest anc tgt : List ℕ}
    (hw : LoadWiring (x :: rest) anc tgt) : Wiring rest anc tgt x :=
  { cAddr := (List.nodup_cons.1 hw.addrNodup).1
    cAnc := hw.addrAnc (show x ∈ x :: rest by simp)
    cTgt := hw.addrTgt (show x ∈ x :: rest by simp)
    addrAnc := fun q hq hq' => hw.addrAnc (show q ∈ x :: rest by simp [hq]) hq'
    addrTgt := fun q hq => hw.addrTgt (show q ∈ x :: rest by simp [hq])
    ancTgt := hw.ancTgt
    ancNodup := hw.ancNodup
    len := by have h := hw.len; simpa using h }

omit [LowerGateClass qs] in
theorem bit_xfan_frame (tgt : List ℕ) (ht : tgt.Nodup) (w : ℕ) (b : qs.Basis) {q : ℕ}
    (hq : q ∉ tgt) : RegEncoding.bit q (runQ (xfan tgt w) b) = RegEncoding.bit q b := by
  have h := congrFun (bits_runQ (xfan tgt w) b) q
  have h2 := run_xfan_frame (payloadTargets_nodup ht w) (bits b)
    (q := q) (fun h => hq (payloadTargets_subset h))
  simp only [bits] at h h2
  rw [h]; exact h2

omit [LowerGateClass qs] in
theorem bit_node_frame (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ)
    (hw : Wiring addr anc tgt c) (ht : tgt.Nodup) (b : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q b = false) {q : ℕ} (hq : q ∉ tgt) :
    RegEncoding.bit q (runQ (node addr anc tgt T c) b) = RegEncoding.bit q b := by
  rw [runQ_node addr anc tgt T c hw ht b hanc]
  split_ifs
  · exact bit_xfan_frame _ ht _ b hq
  · rfl

omit [LowerGateClass qs] in
theorem bit_head_frame {c x m q : ℕ} (hqm : q ≠ m) (hqx : q ≠ x) (b : qs.Basis) :
    RegEncoding.bit q (runQ [QOp.x x, QOp.tof c x m, QOp.x x] b) = RegEncoding.bit q b := by
  have h := congrFun (bits_runQ [QOp.x x, QOp.tof c x m, QOp.x x] b) q
  simp only [bits] at h
  rw [h]
  by_cases hd : c = x ∨ c = m ∨ x = m
  · simp [bits, run, QOp.apply, hd, hqx]
  · simp [bits, run, QOp.apply, hd, hqx, hqm, Function.update_apply]

omit [LowerGateClass qs] in
theorem bit_cnot_frame {c m q : ℕ} (hqm : q ≠ m) (b : qs.Basis) :
    RegEncoding.bit q (runQ [QOp.cnot c m] b) = RegEncoding.bit q b := by
  have h := congrFun (bits_runQ [QOp.cnot c m] b) q
  simp only [bits] at h
  rw [h]
  by_cases hd : c = m
  · simp [bits, run, QOp.apply, hd]
  · simp [bits, run, QOp.apply, hd, hqm]

theorem unitary_branch_inv [MeasureClass qs] {j : ℕ} {b : qs.Basis} {B : Branch qs} (ops : List QOp)
    (hB : ∀ l ∈ B, l.st = (((Real.sqrt 2 : ℂ))⁻¹ ^ j) • qs.ket b) :
    ∀ l ∈ evalChX (qs := qs) (MLowGateX.unitary (toLow ops)) B,
      l.st = (((Real.sqrt 2 : ℂ))⁻¹ ^ j) • qs.ket (runQ ops b) := by
  intro l hl
  simp only [evalChX, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  simp only [hB l0 hl0, LowerGateClass.evalL_smul, evalL_toLow_ket]

theorem evalChX_append [MeasureClass qs] (g : MLowGateX) (A B : Branch qs) :
    evalChX g (A ++ B) = evalChX g A ++ evalChX g B := by
  induction g generalizing A B with
  | unitary u => simp [evalChX]
  | seq a c iha ihc => simp [evalChX, iha, ihc]
  | measureReset q => simp [evalChX]
  | ffPhase q j => simp [evalChX]
  | ffLow f => simp [evalChX]

theorem evalChX_nil [MeasureClass qs] (g : MLowGateX) : evalChX (qs := qs) g [] = [] := by
  have h := evalChX_append g ([] : Branch qs) []
  simpa using h

theorem mem_evalChX [MeasureClass qs] (g : MLowGateX) (B : Branch qs) (l : Leaf qs)
    (hl : l ∈ evalChX g B) : ∃ l0 ∈ B, l ∈ evalChX g [l0] := by
  induction B with
  | nil => rw [evalChX_nil] at hl; simp at hl
  | cons l0 B ih =>
    rw [← List.singleton_append, evalChX_append, List.mem_append] at hl
    rcases hl with h | h
    · exact ⟨l0, by simp, h⟩
    · obtain ⟨l1, h1, h2⟩ := ih h
      exact ⟨l1, List.mem_cons_of_mem _ h1, h2⟩

theorem amp_succ (j : ℕ) :
    (1 / Real.sqrt 2 : ℂ) * (((Real.sqrt 2 : ℂ))⁻¹ ^ j) = ((Real.sqrt 2 : ℂ))⁻¹ ^ (j + 1) := by
  rw [one_div, pow_succ']

theorem nodeX_ket_cons (x m : ℕ) (rest anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ) :
    nodeX (x :: rest) (m :: anc) tgt T c =
      .seq (.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
        (.seq (nodeX rest anc tgt T m)
          (.seq (.unitary (toLow [QOp.cnot c m]))
            (.seq (nodeX rest anc tgt (fun v => T (2 ^ rest.length + v)) m) (unAnd c x m)))) := rfl

/-- Invariant of the induction: every leaf is the same scalar times one basis ket. -/
def BranchKetInv (j : ℕ) (b : qs.Basis) (B : Branch qs) : Prop :=
  ∀ l ∈ B, l.st = (((Real.sqrt 2 : ℂ))⁻¹ ^ j) • qs.ket b

/-- The measured node keeps the invariant, advancing the ket by the coherent node. -/
theorem nodeX_ket [MeasureClass qs] (addr anc tgt : List ℕ) (T : ℕ → ℕ) (c : ℕ)
    (hw : Wiring addr anc tgt c) (ht : tgt.Nodup) (b : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q b = false) (j : ℕ) (B : Branch qs)
    (hB : BranchKetInv j b B) :
    BranchKetInv (j + measCount (nodeX addr anc tgt T c)) (runQ (node addr anc tgt T c) b)
      (evalChX (nodeX addr anc tgt T c) B) := by
  induction addr generalizing anc c T b B j with
  | nil =>
    intro l hl
    have h0 : measCount (nodeX [] anc tgt T c) = 0 := rfl
    rw [h0, Nat.add_zero]
    exact unitary_branch_inv (pfan c tgt (T 0)) hB l hl
  | cons x rest ih =>
    cases anc with
    | nil => exact absurd hw.len (by simp)
    | cons m anc =>
      have hcx : c ≠ x := fun h => hw.cAddr (by simp [h])
      have hcm : c ≠ m := fun h => hw.cAnc (by simp [h])
      have hxm : x ≠ m := fun h =>
        hw.addrAnc (show x ∈ x :: rest by simp) (show x ∈ m :: anc by simp [h])
      have hwsub := wiring_sub hw
      have hmanc : m ∉ anc := (List.nodup_cons.1 hw.ancNodup).1
      have hxanc : x ∉ anc := fun h =>
        hw.addrAnc (show x ∈ x :: rest by simp) (show x ∈ m :: anc by simp [h])
      have hanc' : ∀ q ∈ anc, RegEncoding.bit q b = false := fun q hq =>
        hanc q (List.mem_cons_of_mem _ hq)
      obtain ⟨hm4, hc4, hx4, hrun⟩ := runQ_node_cons x m rest anc tgt T c hw ht b hanc
      set T' : ℕ → ℕ := fun v => T (2 ^ rest.length + v) with hT'
      set b1 := runQ [QOp.x x, QOp.tof c x m, QOp.x x] b with hb1
      set b2 := runQ (node rest anc tgt T m) b1 with hb2
      set b3 := runQ [QOp.cnot c m] b2 with hb3
      set b4 := runQ (node rest anc tgt T' m) b3 with hb4
      have hanc1 : ∀ q ∈ anc, RegEncoding.bit q b1 = false := fun q hq => by
        rw [hb1, bit_head_frame (by rintro rfl; exact hmanc hq) (by rintro rfl; exact hxanc hq)]
        exact hanc' q hq
      have hanc2 : ∀ q ∈ anc, RegEncoding.bit q b2 = false := fun q hq => by
        rw [hb2, bit_node_frame rest anc tgt T m hwsub ht b1 hanc1
          (fun h => hw.ancTgt (show q ∈ m :: anc by simp [hq]) h)]
        exact hanc1 q hq
      have hanc3 : ∀ q ∈ anc, RegEncoding.bit q b3 = false := fun q hq => by
        rw [hb3, bit_cnot_frame (by rintro rfl; exact hmanc hq)]
        exact hanc2 q hq
      have hpre : runQ ([QOp.x x, QOp.tof c x m, QOp.x x] ++ node rest anc tgt T m ++
          [QOp.cnot c m] ++ node rest anc tgt T' m) b = b4 := by
        simp [runQ_append, hb4, hb3, hb2, hb1]
      rw [hpre] at hm4 hc4 hx4 hrun
      have h1 := unitary_branch_inv (qs := qs) [QOp.x x, QOp.tof c x m, QOp.x x] hB
      have h2 := ih anc T m hwsub b1 hanc1 j _ h1
      have h3 := unitary_branch_inv (qs := qs) [QOp.cnot c m] h2
      have h4 := ih anc T' m hwsub b3 hanc3 _ _ h3
      have hmc : measCount (nodeX (x :: rest) (m :: anc) tgt T c) =
          measCount (nodeX rest anc tgt T m) +
            measCount (nodeX rest anc tgt T' m) + 1 := by
        simp only [nodeX_ket_cons, measCount, measCount_unAnd, hT']; omega
      intro l hl
      rw [nodeX_ket_cons] at hl
      change l ∈ evalChX (unAnd c x m) (evalChX (nodeX rest anc tgt T' m)
        (evalChX (MLowGateX.unitary (toLow [QOp.cnot c m])) (evalChX (nodeX rest anc tgt T m)
          (evalChX (MLowGateX.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x])) B)))) at hl
      obtain ⟨l0, hl0, hl1⟩ := mem_evalChX _ _ _ hl
      have hst := h4 l0 hl0
      obtain ⟨w, r, s⟩ := l0
      simp only at hst
      rw [hst, unAnd_branch hcx hcm hxm b4 (by rw [hm4, hc4, hx4]) w r _] at hl1
      rw [hmc, hrun]
      have hcalc : j + (measCount (nodeX rest anc tgt T m) + measCount (nodeX rest anc tgt T' m)
          + 1) = (j + measCount (nodeX rest anc tgt T m) + measCount (nodeX rest anc tgt T' m))
            + 1 := by omega
      rw [hcalc, ← amp_succ]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl1
      rcases hl1 with rfl | rfl <;> rfl

omit [LowerGateClass qs] in
theorem bit_x_frame {x q : ℕ} (hq : q ≠ x) (b : qs.Basis) :
    RegEncoding.bit q (runQ [QOp.x x] b) = RegEncoding.bit q b := by
  have h := congrFun (bits_runQ [QOp.x x] b) q
  simp only [bits] at h
  rw [h]
  simp [bits, run, QOp.apply, hq]

/-- The measured lookup keeps the invariant, ending on the coherent lookup's ket. -/
theorem loadX_ket [MeasureClass qs] (addr anc tgt : List ℕ) (T : ℕ → ℕ)
    (hw : LoadWiring addr anc tgt) (β : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q β = false) :
    BranchKetInv (measCount (loadXOps addr anc tgt T)) (runQ (loadOps addr anc tgt T) β)
      (evalChX (loadXOps addr anc tgt T) [⟨1, [], qs.ket β⟩]) := by
  have hB0 : BranchKetInv 0 β ([⟨1, [], qs.ket β⟩] : Branch qs) := by
    intro l hl
    simp only [List.mem_singleton] at hl
    subst hl; simp
  cases addr with
  | nil =>
    intro l hl
    have h0 : measCount (loadXOps [] anc tgt T) = 0 := rfl
    rw [h0]
    exact unitary_branch_inv (xfan tgt (T 0)) hB0 l hl
  | cons x rest =>
    have hwsub := wiring_top hw
    have hxanc : x ∉ anc := hw.addrAnc (show x ∈ x :: rest by simp)
    set T' : ℕ → ℕ := fun v => T (2 ^ rest.length + v) with hT'
    set b1 := runQ [QOp.x x] β with hb1
    set b2 := runQ (node rest anc tgt T x) b1 with hb2
    set b3 := runQ [QOp.x x] b2 with hb3
    set b4 := runQ (node rest anc tgt T' x) b3 with hb4
    have hanc1 : ∀ q ∈ anc, RegEncoding.bit q b1 = false := fun q hq => by
      rw [hb1, bit_x_frame (by rintro rfl; exact hxanc hq)]
      exact hanc q hq
    have hanc2 : ∀ q ∈ anc, RegEncoding.bit q b2 = false := fun q hq => by
      rw [hb2, bit_node_frame rest anc tgt T x hwsub hw.tgtNodup b1 hanc1
        (fun h => hw.ancTgt hq h)]
      exact hanc1 q hq
    have hanc3 : ∀ q ∈ anc, RegEncoding.bit q b3 = false := fun q hq => by
      rw [hb3, bit_x_frame (by rintro rfl; exact hxanc hq)]
      exact hanc2 q hq
    have h1 := unitary_branch_inv (qs := qs) [QOp.x x] hB0
    have h2 := nodeX_ket rest anc tgt T x hwsub hw.tgtNodup b1 hanc1 0 _ h1
    have h3 := unitary_branch_inv (qs := qs) [QOp.x x] h2
    have h4 := nodeX_ket rest anc tgt T' x hwsub hw.tgtNodup b3 hanc3 _ _ h3
    have hrun : runQ (loadOps (x :: rest) anc tgt T) β = b4 := by
      simp [loadOps, runQ_append, hb4, hb3, hb2, hb1, hT']
    have hmc : measCount (loadXOps (x :: rest) anc tgt T) =
        measCount (nodeX rest anc tgt T x) + measCount (nodeX rest anc tgt T' x) := by
      simp only [loadXOps, measCount, hT']; omega
    intro l hl
    rw [hrun, hmc]
    have := h4 l hl
    rw [this]
    congr 2
    omega

/-- Strong form of the agreement: the scalar is exactly `(√2)⁻¹ ^ measCount`, independent of the
record and of the basis ket. -/
theorem measured_agrees_strong [MeasureClass qs] (addr anc tgt : List ℕ) (T : ℕ → ℕ)
    (hw : LoadWiring addr anc tgt) (β : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q β = false) :
    ∀ l ∈ evalChX (qs := qs) (loadXOps addr anc tgt T) [⟨1, [], qs.ket β⟩],
      l.st = (((Real.sqrt 2 : ℂ))⁻¹ ^ measCount (loadXOps addr anc tgt T)) •
        LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β) := by
  intro l hl
  have h := loadX_ket addr anc tgt T hw β hanc l hl
  rw [h, evalL_toLow_ket]

theorem amp_norm_sq (k : ℕ) :
    ‖(((Real.sqrt 2 : ℂ))⁻¹ ^ k)‖ ^ 2 = (1 / 2 : ℝ) ^ k := by
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]

theorem unitary_two [MeasureClass qs] (ops : List QOp) (w : ℚ) (r : Record) (s₁ s₂ : ℂ)
    (b₁ b₂ : qs.Basis) :
    evalChX (qs := qs) (MLowGateX.unitary (toLow ops)) [⟨w, r, s₁ • qs.ket b₁ + s₂ • qs.ket b₂⟩]
      = [⟨w, r, s₁ • qs.ket (runQ ops b₁) + s₂ • qs.ket (runQ ops b₂)⟩] := by
  simp [evalChX, LowerGateClass.evalL_add, LowerGateClass.evalL_smul, evalL_toLow_ket]

/-- The unitary prefix of a one-AND node, as one basis map. -/
def chain1 (x m c : ℕ) (tgt : List ℕ) (T : ℕ → ℕ) (b : qs.Basis) : qs.Basis :=
  runQ (pfan m tgt (T (2 ^ ([] : List ℕ).length + 0))) (runQ [QOp.cnot c m]
    (runQ (pfan m tgt (T 0)) (runQ [QOp.x x, QOp.tof c x m, QOp.x x] b)))

theorem chain1_facts (x m c : ℕ) (tgt : List ℕ) (T : ℕ → ℕ)
    (hw : Wiring [x] [m] tgt c) (ht : tgt.Nodup) (b : qs.Basis)
    (hb : RegEncoding.bit m b = false) :
    RegEncoding.bit m (chain1 x m c tgt T b) = (RegEncoding.bit c b && RegEncoding.bit x b) ∧
    RegEncoding.bit c (chain1 x m c tgt T b) = RegEncoding.bit c b ∧
    RegEncoding.bit x (chain1 x m c tgt T b) = RegEncoding.bit x b ∧
    runQ (node [x] [m] tgt T c) b = wset m false (chain1 x m c tgt T b) := by
  have hanc : ∀ q ∈ [m], RegEncoding.bit q b = false := by
    intro q hq; simp at hq; subst hq; exact hb
  obtain ⟨hm, hc, hx, hr⟩ := runQ_node_cons x m [] [] tgt T c hw ht b hanc
  have hp : runQ ([QOp.x x, QOp.tof c x m, QOp.x x] ++ node [] [] tgt T m ++ [QOp.cnot c m] ++
      node [] [] tgt (fun v => T (2 ^ ([] : List ℕ).length + v)) m) b = chain1 x m c tgt T b := by
    simp only [runQ_append]; rfl
  rw [hp] at hm hc hx hr
  exact ⟨hm, hc, hx, hr⟩

theorem nodeXNC1_two [MeasureClass qs] (x m c : ℕ) (tgt : List ℕ) (T : ℕ → ℕ)
    (hw : Wiring [x] [m] tgt c) (ht : tgt.Nodup) (b₁ b₂ : qs.Basis)
    (h₁ : RegEncoding.bit m b₁ = false) (h₂ : RegEncoding.bit m b₂ = false)
    (w : ℚ) (r : Record) (s₁ s₂ : ℂ) :
    evalChX (qs := qs) (nodeXNC [x] [m] tgt T c)
        [⟨w, r, s₁ • qs.ket b₁ + s₂ • qs.ket b₂⟩] =
      [⟨w, r ++ [false], ((1 / Real.sqrt 2 : ℂ) * s₁) • qs.ket (runQ (node [x] [m] tgt T c) b₁)
          + ((1 / Real.sqrt 2 : ℂ) * s₂) • qs.ket (runQ (node [x] [m] tgt T c) b₂)⟩,
       ⟨w, r ++ [true],
          ((1 / Real.sqrt 2 : ℂ) * s₁ *
              (if (RegEncoding.bit c b₁ && RegEncoding.bit x b₁) then -1 else 1)) •
            qs.ket (runQ (node [x] [m] tgt T c) b₁)
          + ((1 / Real.sqrt 2 : ℂ) * s₂ *
              (if (RegEncoding.bit c b₂ && RegEncoding.bit x b₂) then -1 else 1)) •
            qs.ket (runQ (node [x] [m] tgt T c) b₂)⟩] := by
  obtain ⟨hm1, _, _, hr1⟩ := chain1_facts x m c tgt T hw ht b₁ h₁
  obtain ⟨hm2, _, _, hr2⟩ := chain1_facts x m c tgt T hw ht b₂ h₂
  have e : nodeXNC [x] [m] tgt T c =
      .seq (.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
        (.seq (.unitary (toLow (pfan m tgt (T 0))))
          (.seq (.unitary (toLow [QOp.cnot c m]))
            (.seq (.unitary (toLow (pfan m tgt (T (2 ^ ([] : List ℕ).length + 0)))))
              (unAndNC c x m)))) := rfl
  rw [e]
  show evalChX (unAndNC c x m)
    (evalChX (MLowGateX.unitary (toLow (pfan m tgt (T (2 ^ ([] : List ℕ).length + 0)))))
      (evalChX (MLowGateX.unitary (toLow [QOp.cnot c m]))
        (evalChX (MLowGateX.unitary (toLow (pfan m tgt (T 0))))
          (evalChX (MLowGateX.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
            [⟨w, r, s₁ • qs.ket b₁ + s₂ • qs.ket b₂⟩])))) = _
  rw [unitary_two, unitary_two, unitary_two, unitary_two]
  have hbr := unAndNC_branch2 (qs := qs) (c := c) (x := x) (m := m)
    (chain1 x m c tgt T b₁) (chain1 x m c tgt T b₂) w r s₁ s₂
  change evalChX (unAndNC c x m)
    [⟨w, r, s₁ • qs.ket (chain1 x m c tgt T b₁) + s₂ • qs.ket (chain1 x m c tgt T b₂)⟩] = _
  rw [hbr, hr1, hr2, hm1, hm2]

omit [LowerGateClass qs] in
theorem bit_x_self (x : ℕ) (b : qs.Basis) :
    RegEncoding.bit x (runQ [QOp.x x] b) = !RegEncoding.bit x b := by
  have h := congrFun (bits_runQ [QOp.x x] b) x
  simp only [bits] at h
  rw [h]
  simp [bits, run, QOp.apply]

theorem load2_leaf [MeasureClass qs] (tgt : List ℕ) (T : ℕ → ℕ)
    (hw : LoadWiring [0, 1] [10] tgt) (β₁ β₂ : qs.Basis)
    (h0₁ : RegEncoding.bit 0 β₁ = false) (h0₂ : RegEncoding.bit 0 β₂ = false)
    (h1₁ : RegEncoding.bit 1 β₁ = false) (h1₂ : RegEncoding.bit 1 β₂ = true)
    (h10₁ : RegEncoding.bit 10 β₁ = false) (h10₂ : RegEncoding.bit 10 β₂ = false) :
    ∃ l ∈ evalChX (qs := qs) (loadXOpsNC [0, 1] [10] tgt T) [⟨1, [], qs.ket β₁ + qs.ket β₂⟩],
      l.st = (1 / 2 : ℂ) • qs.ket (runQ (loadOps [0, 1] [10] tgt T) β₁)
        + (-1 / 2 : ℂ) • qs.ket (runQ (loadOps [0, 1] [10] tgt T) β₂) := by
  have hwsub : Wiring [1] [10] tgt 0 := wiring_top hw
  have ht := hw.tgtNodup
  have ht10 : 10 ∉ tgt := fun h => hw.ancTgt (show 10 ∈ [10] by simp) h
  have h10ne0 : (10 : ℕ) ≠ 0 := by decide
  have h1ne0 : (1 : ℕ) ≠ 0 := by decide
  have fx10 : ∀ b : qs.Basis, RegEncoding.bit 10 b = false →
      RegEncoding.bit 10 (runQ [QOp.x 0] b) = false := by
    intro b hb; rw [bit_x_frame h10ne0]; exact hb
  have fn10 : ∀ (T0 : ℕ → ℕ) (b : qs.Basis), RegEncoding.bit 10 b = false →
      RegEncoding.bit 10 (runQ (node [1] [10] tgt T0 0) b) = false := by
    intro T0 b hb
    rw [bit_node_frame [1] [10] tgt T0 0 hwsub ht b
      (by intro q hq; simp at hq; subst hq; exact hb) ht10]
    exact hb
  set T' : ℕ → ℕ := fun v => T (2 ^ [1].length + v) with hT'
  have hrun : ∀ β : qs.Basis, runQ (loadOps [0, 1] [10] tgt T) β =
      runQ (node [1] [10] tgt T' 0)
        (runQ [QOp.x 0] (runQ (node [1] [10] tgt T 0) (runQ [QOp.x 0] β))) := by
    intro β
    have hl : loadOps [0, 1] [10] tgt T =
        [QOp.x 0] ++ node [1] [10] tgt T 0 ++ [QOp.x 0] ++
          node [1] [10] tgt T' 0 := rfl
    rw [hl, runQ_append, runQ_append, runQ_append]
  have hsplit : (qs.ket β₁ + qs.ket β₂ : qs.State)
      = (1 : ℂ) • qs.ket β₁ + (1 : ℂ) • qs.ket β₂ := by simp
  have hg : loadXOpsNC [0, 1] [10] tgt T =
      .seq (.unitary (toLow [QOp.x 0]))
        (.seq (nodeXNC [1] [10] tgt T 0)
          (.seq (.unitary (toLow [QOp.x 0]))
            (nodeXNC [1] [10] tgt T' 0))) := rfl
  have key : ∀ (g' : MLowGateX) (lf1 lf2 : Leaf qs),
      evalChX g' [lf1, lf2] = evalChX g' [lf1] ++ evalChX g' [lf2] :=
    fun g' lf1 lf2 => evalChX_append g' [lf1] [lf2]
  have hb1 := fx10 _ (fn10 T _ (fx10 _ h10₁))
  have hb2 := fx10 _ (fn10 T _ (fx10 _ h10₂))
  have hc1 : RegEncoding.bit 0 (runQ [QOp.x 0] β₁) = true := by rw [bit_x_self, h0₁]; rfl
  have hx1 : RegEncoding.bit 1 (runQ [QOp.x 0] β₁) = false := by rw [bit_x_frame h1ne0, h1₁]
  have hc2 : RegEncoding.bit 0 (runQ [QOp.x 0] β₂) = true := by rw [bit_x_self, h0₂]; rfl
  have hx2 : RegEncoding.bit 1 (runQ [QOp.x 0] β₂) = true := by rw [bit_x_frame h1ne0, h1₂]
  have hsq : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := invSqrt2_sq
  have e1 : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 * 1 * 1) = 1 / 2 := by
    linear_combination hsq
  have e2 : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 * 1 * -1) = -1 / 2 := by
    linear_combination -hsq
  have hch : evalChX (qs := qs) (loadXOpsNC [0, 1] [10] tgt T) [⟨1, [], qs.ket β₁ + qs.ket β₂⟩] =
      evalChX (nodeXNC [1] [10] tgt T' 0)
        (evalChX (MLowGateX.unitary (toLow [QOp.x 0]))
          (evalChX (nodeXNC [1] [10] tgt T 0)
            (evalChX (MLowGateX.unitary (toLow [QOp.x 0]))
              [⟨1, [], (1 : ℂ) • qs.ket β₁ + (1 : ℂ) • qs.ket β₂⟩]))) := by
    rw [← hsplit, hg]; rfl
  rw [hch, unitary_two,
    nodeXNC1_two 1 10 0 tgt T hwsub ht _ _ (fx10 _ h10₁) (fx10 _ h10₂),
    key, evalChX_append, unitary_two, unitary_two,
    nodeXNC1_two 1 10 0 tgt T' hwsub ht _ _ hb1 hb2,
    nodeXNC1_two 1 10 0 tgt T' hwsub ht _ _ hb1 hb2]
  refine ⟨_, List.mem_append_right _ (List.mem_cons_self), ?_⟩
  dsimp only
  rw [hrun β₁, hrun β₂, hc1, hx1, hc2, hx2]
  simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
  rw [e1, e2]

end Generic

/-- **Claim 1:** the measured lookup is the coherent one on every branch. -/
theorem measured_agrees : measuredAgreesStmt := by
  intro qs _ _ _ addr anc tgt T hw β hanc l hl
  exact ⟨_, measured_agrees_strong addr anc tgt T hw β hanc l hl, amp_norm_sq _⟩

/-- **Claim 1a:** the measured contract acts as the coherent one on every branch, at its measured
Toffoli count `2^a - 2` against the coherent `2^(a+1) - 4`, with `2^a - 2` measurements. -/
theorem measured_agrees_cost
    {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (E : CostEnvX) (addr anc tgt : List ℕ) (T : ℕ → ℕ) (L : Finset ℕ)
    (hw : LoadWiring addr anc tgt) (ha : addr ≠ [])
    (hlen : addr.length ≤ anc.length + 1)
    (β : qs.Basis) (hanc : ∀ q ∈ anc, RegEncoding.bit q β = false) :
    (∀ l ∈ evalChX (qs := qs) (loadXContract E addr anc tgt T L).den [⟨1, [], qs.ket β⟩],
      ∃ z : ℂ,
        l.st = z • LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β) ∧
        ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ measCount (loadXOps addr anc tgt T)) ∧
    toffoliCountX E.negation (loadXContract E addr anc tgt T L).den = 2 ^ addr.length - 2 ∧
    (loadContract E.toCostEnv addr anc tgt T L).toffoli = 2 ^ (addr.length + 1) - 4 ∧
    measCount (loadXContract E addr anc tgt T L).den = 2 ^ addr.length - 2 := by
  refine ⟨?_, loadX_toffoli (m := E.negation) addr anc tgt T hlen ha,
    loadContract_toffoli E.toCostEnv addr anc tgt T L hlen,
    loadX_meas addr anc tgt T hlen ha⟩
  intro l hl
  exact ⟨_, measured_agrees_strong addr anc tgt T hw β hanc l hl, amp_norm_sq _⟩

/-- Two basis kets that disagree at qubit `q` cannot satisfy
`(1 / 2) • ket b₁ + (-1 / 2) • ket b₂ = z • (ket b₁ + ket b₂)` for any scalar `z`. -/
theorem half_minus_half_ne_smul_add
    {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (b₁ b₂ : qs.Basis)
    (h1 : RegEncoding.bit q b₁ = false) (h2 : RegEncoding.bit q b₂ = true) (z : ℂ) :
    (1 / 2 : ℂ) • qs.ket b₁ + (-1 / 2 : ℂ) • qs.ket b₂ ≠ z • (qs.ket b₁ + qs.ket b₂) := by
  intro heq
  have hp0 := congrArg (MeasureClass.measProj (qubitReg q) 0) heq
  have hp1 := congrArg (MeasureClass.measProj (qubitReg q) 1) heq
  simp [map_add, map_smul, Shor.Readout.measProj_qubitReg_ket, h1, h2] at hp0 hp1
  have hz1 : ((2 : ℂ)⁻¹ - z) • qs.ket b₁ = 0 := by
    rw [sub_smul, sub_eq_zero]; exact hp0
  have hz2 : (-1 / 2 - z : ℂ) • qs.ket b₂ = 0 := by
    rw [sub_smul, sub_eq_zero]; exact hp1
  rcases smul_eq_zero.1 hz1 with h01 | hk1
  · rcases smul_eq_zero.1 hz2 with h02 | hk2
    · have : (1 : ℂ) = 0 := by
        have h2 : ((2 : ℂ)⁻¹ : ℂ) = 1 / 2 := by ring
        rw [h2] at h01
        linear_combination h01 - h02
      exact one_ne_zero this
    · exact Shor.QSemantics.ket_ne_zero qs b₂ hk2
  · exact Shor.QSemantics.ket_ne_zero qs b₁ hk1

/-- **Negative control** (`addr = [0,1]`, `anc = [10]`, `tgt = [20,21]`): on the superposition of
two address values, some branch of the uncorrected circuit is not a multiple of the coherent state. -/
theorem measured_not_agrees_without_correction_superposition (T : ℕ → ℕ)
    (β : Shor.Model.qs.Basis)
    (h0 : RegEncoding.bit 0 β = false) (h1 : RegEncoding.bit 1 β = false)
    (h10 : RegEncoding.bit 10 β = false) :
    ∃ l ∈ evalChX (qs := Shor.Model.qs)
        (loadXOpsNC [0, 1] [10] [20, 21] T)
        [⟨1, [], Shor.Model.qs.ket β + Shor.Model.qs.ket (wset 1 true β)⟩],
      ∀ z : ℂ, l.st ≠ z • LowerGateClass.evalL (toLow (loadOps [0, 1] [10] [20, 21] T))
        (Shor.Model.qs.ket β + Shor.Model.qs.ket (wset 1 true β)) := by
  have hw : LoadWiring [0, 1] [10] [20, 21] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [List.Disjoint]
  have h0₂ : RegEncoding.bit 0 (wset 1 true β) = false := by
    rw [bit_wset_ne (by decide)]; exact h0
  have h1₂ : RegEncoding.bit 1 (wset 1 true β) = true := bit_wset_self 1 true β
  have h10₂ : RegEncoding.bit 10 (wset 1 true β) = false := by
    rw [bit_wset_ne (by decide)]; exact h10
  obtain ⟨l, hl, hst⟩ := load2_leaf (qs := Shor.Model.qs) [20, 21] T hw β (wset 1 true β)
    h0 h0₂ h1 h1₂ h10 h10₂
  refine ⟨l, hl, fun z => ?_⟩
  rw [hst, LowerGateClass.evalL_add, evalL_toLow_ket, evalL_toLow_ket]
  have hbit1 : ∀ b : Shor.Model.qs.Basis, RegEncoding.bit 10 b = false →
      RegEncoding.bit 1 (runQ (loadOps [0, 1] [10] [20, 21] T) b) = RegEncoding.bit 1 b := by
    intro b hb
    have hwsub : Wiring [1] [10] [20, 21] 0 := wiring_top hw
    have ht := hw.tgtNodup
    have ht1 : 1 ∉ ([20, 21] : List ℕ) := by decide
    have ht10 : 10 ∉ ([20, 21] : List ℕ) := by decide
    have fx10 : ∀ b' : Shor.Model.qs.Basis, RegEncoding.bit 10 b' = false →
        RegEncoding.bit 10 (runQ [QOp.x 0] b') = false := by
      intro b' hb'; rw [bit_x_frame (by decide)]; exact hb'
    have fn10 : ∀ (T0 : ℕ → ℕ) (b' : Shor.Model.qs.Basis), RegEncoding.bit 10 b' = false →
        RegEncoding.bit 10 (runQ (node [1] [10] [20, 21] T0 0) b') = false := by
      intro T0 b' hb'
      rw [bit_node_frame [1] [10] [20, 21] T0 0 hwsub ht b'
        (by intro q hq; simp at hq; subst hq; exact hb') ht10]
      exact hb'
    have hrun : runQ (loadOps [0, 1] [10] [20, 21] T) b =
        runQ (node [1] [10] [20, 21] (fun v => T (2 ^ [1].length + v)) 0)
          (runQ [QOp.x 0] (runQ (node [1] [10] [20, 21] T 0) (runQ [QOp.x 0] b))) := by
      have hl : loadOps [0, 1] [10] [20, 21] T =
          [QOp.x 0] ++ node [1] [10] [20, 21] T 0 ++ [QOp.x 0] ++
            node [1] [10] [20, 21] (fun v => T (2 ^ [1].length + v)) 0 := rfl
      rw [hl, runQ_append, runQ_append, runQ_append]
    rw [hrun,
      bit_node_frame [1] [10] [20, 21] _ 0 hwsub ht _
        (by intro q hq; simp at hq; subst hq; exact fx10 _ (fn10 T _ (fx10 _ hb))) ht1,
      bit_x_frame (by decide),
      bit_node_frame [1] [10] [20, 21] T 0 hwsub ht _
        (by intro q hq; simp at hq; subst hq; exact fx10 _ hb) ht1,
      bit_x_frame (by decide)]
  exact half_minus_half_ne_smul_add (qs := Shor.Model.qs) 1
    (runQ (loadOps [0, 1] [10] [20, 21] T) β)
    (runQ (loadOps [0, 1] [10] [20, 21] T) (wset 1 true β))
    (by rw [hbit1 β h10, h1]) (by rw [hbit1 (wset 1 true β) h10₂, h1₂]) z

/-- Existential negative control at the concrete standard model `Shor.Model.qs`: with the
`condOnLast (czLow c x)` correction replaced by the identity, there exist concrete wires, a
table and a clean-ancilla input state for which a branch of the uncorrected lookup is not a
scalar multiple of the coherent lookup state. -/
theorem measured_not_agrees_without_correction :
    ∃ (T : ℕ → ℕ) (β : Shor.Model.qs.Basis)
      (l : Leaf Shor.Model.qs),
      l ∈ evalChX (qs := Shor.Model.qs)
        (loadXOpsNC [0, 1] [10] [20, 21] T)
        [⟨1, [], Shor.Model.qs.ket β + Shor.Model.qs.ket (wset 1 true β)⟩] ∧
      ∀ z : ℂ, l.st ≠ z • LowerGateClass.evalL (toLow (loadOps [0, 1] [10] [20, 21] T))
        (Shor.Model.qs.ket β + Shor.Model.qs.ket (wset 1 true β)) := by
  obtain ⟨l, hl, hne⟩ :=
    measured_not_agrees_without_correction_superposition (fun _ => 0) (fun _ => false) rfl rfl rfl
  exact ⟨fun _ => 0, fun _ => false, l, hl, hne⟩

#print axioms measured_agrees
#print axioms measured_agrees_cost
#print axioms measured_not_agrees_without_correction_superposition
#print axioms measured_not_agrees_without_correction

end ForShor.Lowering.Construct.Lookup
