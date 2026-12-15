import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Statement
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.AF.Proofs.Node
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Values.Semantics
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Gates.Leaf
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Gates.LeafSandwich
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Surface
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Table.Contract
import ForShor.ShorVerification.Submission.Policies.AfPtp2048
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# The ancilla-free PhaseTripleProduct: leaf, lowering, 3n (package P-AF6, A13/A14)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF6/run1` (`lean/Final.lean`; CHECK 11/11,
FIDELITY faithful, reference judge 6/6 faithful, non-vacuity witnessed). Run declarations verbatim (namespace
`Shor.PTP.AF`; its `leaf_ket` already has the reference name, with `Operands` before the flags); the last section adds
the other reference names of `build_scope/packages/P-AF6/_judge/Reference.lean`.

Original run header:

# Skeleton P-AF6: ancilla-free PhaseTripleProduct (leaf, node, qubits)

Sketch nodes N1..N23 (dependency order, all proved), then the six source claims.
Only the proof-internal helpers `valf`, `Vz`, `runStep`, `runSteps`, `DisjOK`, `StepOK`, `PtHyp`,
`TapSpec` are new definitions; everything else is a workbench constant.
-/

namespace Shor
namespace PTP
namespace AF

open Operations Shor.AF Matrix

/-! ## Helper definitions (proof-internal) -/

/-- The source's `val_f(R)`. -/
def valf {B : Type*} [RegEncoding B] (f : Bool) (R : Reg) (b : B) : ℤ :=
  if f then extToInt (ExtReg.ofReg R) b else ((RegEncoding.toNat R b : ℕ) : ℤ)

/-- Bit-level value of a register read with flag `f`. -/
def Vz (f : Bool) (R : Reg) (s : ℕ → Bool) : ℤ := Lam (lin (.reg R f)) s

/-- Bit-level action of a step (children are only *specified*). -/
def runStep : Step → (ℕ → Bool) → (ℕ → Bool) × ℚ
  | .op o, s => Shor.AF.run o.gate s
  | .child3 θ X Y Z fx fy fz, s => (s, θ * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ))

/-- Bit-level action of a step list (sequential, phases add). -/
def runSteps : List Step → (ℕ → Bool) → (ℕ → Bool) × ℚ
  | [], s => (s, 0)
  | st :: rest, s =>
      let r1 := runStep st s
      let r2 := runSteps rest r1.1
      (r2.1, r1.2 + r2.2)

/-- Well-formedness of an op for the child transport: children's operands are disjoint, a
controlled child's control is outside both. -/
def DisjOK : Shor.AF.Op → Prop
  | .child _ _ X Z => Disjoint X Z
  | .cchild _ c _ X Z => Disjoint X Z ∧ c ∉ X.qubits ∧ c ∉ Z.qubits
  | _ => True

/-- Well-formedness of a step. -/
def StepOK : Step → Prop
  | .op o => DisjOK o
  | .child3 _ X Y Z _ _ _ => Operands X Y Z

/-- Well-formedness of the three limb lists of a point (rows of length `r.length`, nodup,
nonempty limbs, the three operands' limb qubits pairwise disjoint). -/
def PtHyp (r : List ℤ) (Xl Yl Zl : List Reg) : Prop :=
  (Xl.length = r.length ∧ Yl.length = r.length ∧ Zl.length = r.length) ∧
  ((Xl.flatMap Reg.qubits).Nodup ∧ (Yl.flatMap Reg.qubits).Nodup ∧ (Zl.flatMap Reg.qubits).Nodup) ∧
  ((∀ R ∈ Xl, 0 < R.width) ∧ (∀ R ∈ Yl, 0 < R.width) ∧ (∀ R ∈ Zl, 0 < R.width)) ∧
  List.Disjoint (Xl.flatMap Reg.qubits) (Yl.flatMap Reg.qubits) ∧
  List.Disjoint (Xl.flatMap Reg.qubits) (Zl.flatMap Reg.qubits) ∧
  List.Disjoint (Yl.flatMap Reg.qubits) (Zl.flatMap Reg.qubits)

/-- The abstract tap callback of N6: bits of `Lq` are fixed by `T b γ`, whose phase is
`[s b] γ K(s)`, and `K` ignores the bits of `Lq`. -/
def TapSpec (Lq : List ℕ) (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ) : Prop :=
  (∀ b ∈ Lq, ∀ γ, AlgFix (T b γ)) ∧
  (∀ b ∈ Lq, ∀ γ s, (Shor.AF.run (opsGate (T b γ)) s).2 = (if s b then 1 else 0) * (γ : ℚ) * K s) ∧
  (∀ s s', (∀ q, q ∉ Lq → s q = s' q) → K s = K s')

/-! ## Leaf (thm:leaf) -/

/-! ## Helpers (diagonal sequences) -/

private theorem leaf_qAt_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : qAt l i ∈ l := by
  unfold qAt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

private theorem leaf_seq_append {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (l1 l2 : List LowGate) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (LowGate.sequence (l1 ++ l2)) ψ =
      LowerGateClass.evalL (qs := qs) (LowGate.sequence l2)
        (LowerGateClass.evalL (qs := qs) (LowGate.sequence l1) ψ) := by
  induction l1 generalizing ψ with
  | nil => simp [LowGate.sequence, LowerGateClass.evalL_id]
  | cons g gs ih =>
      simp only [List.cons_append, LowGate.sequence, LowerGateClass.evalL_seq]
      exact ih _

private def LDiag {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (b : qs.Basis) (gs : List LowGate) (e : ℂ) : Prop :=
  LowerGateClass.evalL (qs := qs) (LowGate.sequence gs) (qs.ket b) = Complex.exp e • qs.ket b

private theorem LDiag_append {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {b : qs.Basis} {g1 g2 : List LowGate} {e1 e2 : ℂ}
    (h1 : LDiag b g1 e1) (h2 : LDiag b g2 e2) : LDiag b (g1 ++ g2) (e1 + e2) := by
  unfold LDiag at *
  rw [leaf_seq_append, h1, LowerGateClass.evalL_smul, h2, smul_smul, Complex.exp_add]

private theorem LDiag_nil {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (b : qs.Basis) : LDiag b [] 0 := by
  simp [LDiag, LowGate.sequence, LowerGateClass.evalL_id]

private theorem LDiag_single {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {b : qs.Basis} {g : LowGate} {e : ℂ}
    (h : LowerGateClass.evalL (qs := qs) g (qs.ket b) = Complex.exp e • qs.ket b) :
    LDiag b [g] e := by
  simp [LDiag, LowGate.sequence, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, h]

private theorem LDiag_flatMap_range {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {b : qs.Basis} (G : ℕ → List LowGate) (e : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n, LDiag b (G i) (e i)) :
    LDiag b ((List.range n).flatMap G) (∑ i ∈ Finset.range n, e i) := by
  induction n with
  | zero => simpa using LDiag_nil b
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ]
      refine LDiag_append (ih fun i hi => h i (by omega)) ?_
      simpa using h n (by omega)

private theorem LDiag_map_range {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {b : qs.Basis} (g : ℕ → LowGate) (e : ℕ → ℂ) (n : ℕ)
    (h : ∀ i < n, LowerGateClass.evalL (qs := qs) (g i) (qs.ket b) = Complex.exp (e i) • qs.ket b) :
    LDiag b ((List.range n).map g) (∑ i ∈ Finset.range n, e i) := by
  have : ∀ l : List ℕ, l.map g = l.flatMap fun i => [g i] := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have := this (List.range n)
  rw [this]
  exact LDiag_flatMap_range _ _ n fun i hi => LDiag_single (h i hi)

/-! ## Leaf (thm:leaf) -/

/-- N1: one CNOT-sandwiched row of the leaf is diagonal with the XOR-weighted phases. -/
theorem leaf_row {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (xi yj : ℕ) (hxy : xi ≠ yj) (n : ℕ) (zq : ℕ → ℕ) (hz : ∀ d < n, zq d ≠ yj)
    (c : ℕ → Angle) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs)
      (LowGate.sequence ([LowGate.CNOT xi yj] ++
        (List.range n).map (fun d => LowGate.CPhase yj (zq d) (c d)) ++ [LowGate.CNOT xi yj]))
      (qs.ket b) =
    Complex.exp (∑ d ∈ Finset.range n, ((Angle.toReal (c d) : ℝ) : ℂ) * Complex.I *
      ((((LowerGateClass.basisBitInt xi b + LowerGateClass.basisBitInt yj b
          - 2 * LowerGateClass.basisBitInt xi b * LowerGateClass.basisBitInt yj b : ℤ) : ℂ)) *
        ((LowerGateClass.basisBitInt (zq d) b : ℤ) : ℂ))) • qs.ket b := by
  set b1 := cnotBasis xi yj b with hb1
  have hy : LowerGateClass.basisBitInt yj b1 =
      LowerGateClass.basisBitInt xi b + LowerGateClass.basisBitInt yj b
          - 2 * LowerGateClass.basisBitInt xi b * LowerGateClass.basisBitInt yj b := by
    rw [hb1]
    unfold LowerGateClass.basisBitInt
    rw [LowerGateClass.bit_cnotBasis_target_of_ne xi yj b hxy]
    cases RegEncoding.bit xi b <;> cases RegEncoding.bit yj b <;> simp
  have hdiag : LDiag b1 ((List.range n).map (fun d => LowGate.CPhase yj (zq d) (c d)))
      (∑ d ∈ Finset.range n, ((Angle.toReal (c d) : ℝ) : ℂ) * Complex.I *
      ((((LowerGateClass.basisBitInt xi b + LowerGateClass.basisBitInt yj b
          - 2 * LowerGateClass.basisBitInt xi b * LowerGateClass.basisBitInt yj b : ℤ) : ℂ)) *
        ((LowerGateClass.basisBitInt (zq d) b : ℤ) : ℂ))) := by
    refine LDiag_map_range _ _ n fun d hd => ?_
    rw [LowerGateClass.evalL_CPhase_ket, hy.symm]
    have : LowerGateClass.basisBitInt (zq d) b1 = LowerGateClass.basisBitInt (zq d) b := by
      unfold LowerGateClass.basisBitInt
      rw [hb1, LowerGateClass.bit_cnotBasis_of_ne_target xi yj (zq d) b (hz d hd)]
    rw [this]
  have hC : ∀ ψ : qs.State, LowerGateClass.evalL (qs := qs) (LowGate.sequence [LowGate.CNOT xi yj]) ψ
      = LowerGateClass.evalL (qs := qs) (LowGate.CNOT xi yj) ψ := by
    intro ψ
    simp [LowGate.sequence, LowerGateClass.evalL_seq, LowerGateClass.evalL_id]
  unfold LDiag at hdiag
  rw [List.append_assoc, leaf_seq_append, hC, LowerGateClass.evalL_CNOT_ket, ← hb1,
    leaf_seq_append, hdiag, LowerGateClass.evalL_smul, hC, LowerGateClass.evalL_CNOT_ket, hb1,
    LowerGateClass.cnotBasis_involutive]

/-- N2: the leaf's pure arithmetic identity (`x y = (x + y - x ⊕ y)/2`). -/
theorem leaf_alg (a : ℚ) (nx ny nz : ℕ) (wx wy wz x y z : ℕ → ℚ)
    (_hx : ∀ i, x i = 0 ∨ x i = 1) (_hy : ∀ j, y j = 0 ∨ y j = 1) (_hz : ∀ d, z d = 0 ∨ z d = 1) :
    (∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        (-(a * wx i * wy j * wz d / 2)) * (x i + y j - 2 * x i * y j) * z d) +
      (∑ i ∈ Finset.range nx, ∑ d ∈ Finset.range nz,
        a * wx i * wz d * (∑ j ∈ Finset.range ny, wy j) / 2 * x i * z d) +
      (∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        a * wy j * wz d * (∑ i ∈ Finset.range nx, wx i) / 2 * y j * z d) =
    a * (∑ i ∈ Finset.range nx, wx i * x i) * (∑ j ∈ Finset.range ny, wy j * y j) *
      (∑ d ∈ Finset.range nz, wz d * z d) := by
  clear _hx _hy _hz
  have hR : a * (∑ i ∈ Finset.range nx, wx i * x i) * (∑ j ∈ Finset.range ny, wy j * y j) *
      (∑ d ∈ Finset.range nz, wz d * z d) =
      ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        a * (wx i * x i) * (wy j * y j) * (wz d * z d) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ d ∈ Finset.range nz, ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny,
          a * (wx i * x i) * (wy j * y j) * (wz d * z d) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ i ∈ Finset.range nx, ∑ d ∈ Finset.range nz, ∑ j ∈ Finset.range ny,
          a * (wx i * x i) * (wy j * y j) * (wz d * z d) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : (∑ i ∈ Finset.range nx, ∑ d ∈ Finset.range nz,
        a * wx i * wz d * (∑ j ∈ Finset.range ny, wy j) / 2 * x i * z d) =
      ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        a * wx i * wy j * wz d / 2 * x i * z d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have h3 : (∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        a * wy j * wz d * (∑ i ∈ Finset.range nx, wx i) / 2 * y j * z d) =
      ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        a * wx i * wy j * wz d / 2 * y j * z d := by
    calc _ = ∑ j ∈ Finset.range ny, ∑ i ∈ Finset.range nx, ∑ d ∈ Finset.range nz,
          a * wx i * wy j * wz d / 2 * y j * z d := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
      _ = _ := Finset.sum_comm
  rw [hR, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- N2b: `val_f` as a weighted bit sum over the register's qubits. -/
theorem leaf_val {B : Type*} [RegEncoding B] (f : Bool) (R : Reg) (b : B) :
    valf f R b = ∑ i ∈ Finset.range R.width,
      (wts R.width f).getD i 0 * LowerGateClass.basisBitInt (qAt R.qubits i) b := by
  have hlen : (wts R.width f).length = R.qubits.length := by simp [wts, Reg.width]
  have key : Lam (lin (.reg R f)) (fun q => RegEncoding.bit q b) =
      ∑ i ∈ Finset.range R.width,
        (wts R.width f).getD i 0 * LowerGateClass.basisBitInt (qAt R.qubits i) b := by
    show Wt (fun q => RegEncoding.bit q b) (R.qubits.zip (wts R.width f)) = _
    rw [pl_Wt_zip _ _ _ hlen]
    simp only [Reg.width, Finset.sum]
    simp [LowerGateClass.basisBitInt, mul_ite]
    rfl
  rw [← key]
  cases f
  · rw [(lin_facts).1, uval_bits_eq_toNat]; rfl
  · rw [(lin_facts).2.1, sval_bits_eq_extToInt]; rfl

private theorem leaf_sum_getD (l : List ℤ) : l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

private theorem leaf_ne {X Y : Reg} (h : Disjoint X Y) {i j : ℕ} (hi : i < X.width)
    (hj : j < Y.width) : qAt X.qubits i ≠ qAt Y.qubits j := by
  intro e
  exact h (leaf_qAt_mem _ _ hi) (by rw [e]; exact leaf_qAt_mem _ _ hj)

/-- Abstract-weights copy of the leaf's gate list. -/
private def leafG (a : ℚ) (X Y Z : Reg) (wx wy wz : ℕ → ℚ) (sx sy : ℚ) : LowGate :=
  LowGate.sequence (
    ((List.range X.width).flatMap fun i => (List.range Y.width).flatMap fun j =>
      let t : ℚ := a * wx i * wy j
      [LowGate.CNOT (qAt X.qubits i) (qAt Y.qubits j)] ++
        ((List.range Z.width).map fun d =>
          LowGate.CPhase (qAt Y.qubits j) (qAt Z.qubits d) (-t * wz d / 2)) ++
        [LowGate.CNOT (qAt X.qubits i) (qAt Y.qubits j)]) ++
    ((List.range X.width).flatMap fun i => (List.range Z.width).map fun d =>
      LowGate.CPhase (qAt X.qubits i) (qAt Z.qubits d) (a * wx i * wz d * sy / 2)) ++
    ((List.range Y.width).flatMap fun j => (List.range Z.width).map fun d =>
      LowGate.CPhase (qAt Y.qubits j) (qAt Z.qubits d) (a * wy j * wz d * sx / 2)))

private theorem leafG_diag {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (a : ℚ) (X Y Z : Reg) (hO : Operands X Y Z) (wx wy wz : ℕ → ℚ) (sx sy : ℚ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (leafG a X Y Z wx wy wz sx sy) (qs.ket b) =
      Complex.exp (
        (∑ i ∈ Finset.range X.width, ∑ j ∈ Finset.range Y.width, ∑ d ∈ Finset.range Z.width,
          ((Angle.toReal (-(a * wx i * wy j) * wz d / 2) : ℝ) : ℂ) * Complex.I *
          ((((LowerGateClass.basisBitInt (qAt X.qubits i) b + LowerGateClass.basisBitInt (qAt Y.qubits j) b
            - 2 * LowerGateClass.basisBitInt (qAt X.qubits i) b *
              LowerGateClass.basisBitInt (qAt Y.qubits j) b : ℤ) : ℂ)) *
            ((LowerGateClass.basisBitInt (qAt Z.qubits d) b : ℤ) : ℂ))) +
        (∑ i ∈ Finset.range X.width, ∑ d ∈ Finset.range Z.width,
          ((Angle.toReal (a * wx i * wz d * sy / 2) : ℝ) : ℂ) * Complex.I *
          (((LowerGateClass.basisBitInt (qAt X.qubits i) b : ℤ) : ℂ) *
            ((LowerGateClass.basisBitInt (qAt Z.qubits d) b : ℤ) : ℂ))) +
        (∑ j ∈ Finset.range Y.width, ∑ d ∈ Finset.range Z.width,
          ((Angle.toReal (a * wy j * wz d * sx / 2) : ℝ) : ℂ) * Complex.I *
          (((LowerGateClass.basisBitInt (qAt Y.qubits j) b : ℤ) : ℂ) *
            ((LowerGateClass.basisBitInt (qAt Z.qubits d) b : ℤ) : ℂ)))) • qs.ket b := by
  unfold leafG
  refine LDiag_append (LDiag_append ?_ ?_) ?_
  · refine LDiag_flatMap_range _ _ _ (fun i hi => ?_)
    refine LDiag_flatMap_range _ _ _ (fun j hj => ?_)
    exact leaf_row (qs := qs) _ _ (leaf_ne hO.1 hi hj) Z.width (fun d => qAt Z.qubits d)
      (fun d hd => (leaf_ne hO.2.2 hj hd).symm) _ b
  · refine LDiag_flatMap_range _ _ _ (fun i hi => ?_)
    refine LDiag_map_range _ _ _ (fun d hd => ?_)
    exact LowerGateClass.evalL_CPhase_ket _ _ _ b
  · refine LDiag_flatMap_range _ _ _ (fun i hi => ?_)
    refine LDiag_map_range _ _ _ (fun d hd => ?_)
    exact LowerGateClass.evalL_CPhase_ket _ _ _ b

private theorem leaf_fin (a : ℚ) (nx ny nz : ℕ) (wx wy wz xb yb zb : ℕ → ℤ) (Sx Sy : ℤ)
    (hxb : ∀ i, xb i = 0 ∨ xb i = 1) (hyb : ∀ i, yb i = 0 ∨ yb i = 1)
    (hzb : ∀ i, zb i = 0 ∨ zb i = 1)
    (hSx : Sx = ∑ i ∈ Finset.range nx, wx i) (hSy : Sy = ∑ j ∈ Finset.range ny, wy j) :
    (∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        ((Angle.toReal (-(a * (wx i : ℚ) * (wy j : ℚ)) * (wz d : ℚ) / 2) : ℝ) : ℂ) * Complex.I *
        ((((xb i + yb j - 2 * xb i * yb j : ℤ) : ℂ)) * ((zb d : ℤ) : ℂ))) +
      (∑ i ∈ Finset.range nx, ∑ d ∈ Finset.range nz,
        ((Angle.toReal (a * (wx i : ℚ) * (wz d : ℚ) * (Sy : ℚ) / 2) : ℝ) : ℂ) * Complex.I *
        (((xb i : ℤ) : ℂ) * ((zb d : ℤ) : ℂ))) +
      (∑ j ∈ Finset.range ny, ∑ d ∈ Finset.range nz,
        ((Angle.toReal (a * (wy j : ℚ) * (wz d : ℚ) * (Sx : ℚ) / 2) : ℝ) : ℂ) * Complex.I *
        (((yb j : ℤ) : ℂ) * ((zb d : ℤ) : ℂ))) =
    ((Angle.toReal a : ℝ) : ℂ) * Complex.I *
      ((((∑ i ∈ Finset.range nx, wx i * xb i : ℤ)) : ℂ) *
        (((∑ j ∈ Finset.range ny, wy j * yb j : ℤ)) : ℂ) *
        (((∑ d ∈ Finset.range nz, wz d * zb d : ℤ)) : ℂ)) := by
  have bit01 : ∀ n : ℤ, n = 0 ∨ n = 1 → ((n : ℚ) = 0 ∨ (n : ℚ) = 1) := by
    rintro n (h | h) <;> simp [h]
  have key := leaf_alg a nx ny nz (fun i => (wx i : ℚ)) (fun i => (wy i : ℚ)) (fun i => (wz i : ℚ))
    (fun i => (xb i : ℚ)) (fun i => (yb i : ℚ)) (fun i => (zb i : ℚ))
    (fun i => bit01 _ (hxb i)) (fun i => bit01 _ (hyb i)) (fun i => bit01 _ (hzb i))
  have hc := congrArg (fun q : ℚ => (q : ℂ)) key
  subst hSx hSy
  simp only [Angle.toReal]
  push_cast at hc ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun z => (Real.pi : ℂ) * Complex.I * z) hc) ?_)
  · rw [mul_add, mul_add]
    simp only [Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun d _ => ?_
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
        ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
      ring
  · ring

/-- N3 / thm:leaf (A13): the leaf is exact on every ket. -/
theorem leaf_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (a : Angle) (X Y Z : Reg) (hO : Operands X Y Z) (fx fy fz : Bool) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (leaf a X Y Z fx fy fz) (qs.ket b) =
      Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
        (((if fx then extToInt (ExtReg.ofReg X) b else (RegEncoding.toNat X b : ℤ) : ℤ) : ℂ) *
         ((if fy then extToInt (ExtReg.ofReg Y) b else (RegEncoding.toNat Y b : ℤ) : ℤ) : ℂ) *
         ((if fz then extToInt (ExtReg.ofReg Z) b else (RegEncoding.toNat Z b : ℤ) : ℤ) : ℂ))) •
        qs.ket b := by
  have hL : leaf a X Y Z fx fy fz = leafG a X Y Z
      (fun i => (((wts X.width fx).getD i 0 : ℤ) : ℚ))
      (fun i => (((wts Y.width fy).getD i 0 : ℤ) : ℚ))
      (fun i => (((wts Z.width fz).getD i 0 : ℤ) : ℚ))
      (((wts X.width fx).sum : ℤ) : ℚ) (((wts Y.width fy).sum : ℤ) : ℚ) := rfl
  rw [hL, leafG_diag a X Y Z hO]
  have hvX : (if fx then extToInt (ExtReg.ofReg X) b else (RegEncoding.toNat X b : ℤ) : ℤ) =
      valf fx X b := rfl
  have hvY : (if fy then extToInt (ExtReg.ofReg Y) b else (RegEncoding.toNat Y b : ℤ) : ℤ) =
      valf fy Y b := rfl
  have hvZ : (if fz then extToInt (ExtReg.ofReg Z) b else (RegEncoding.toNat Z b : ℤ) : ℤ) =
      valf fz Z b := rfl
  rw [hvX, hvY, hvZ, leaf_val fx X b, leaf_val fy Y b, leaf_val fz Z b]
  have hsx : ((wts X.width fx).sum : ℤ) = ∑ i ∈ Finset.range X.width, (wts X.width fx).getD i 0 := by
    rw [leaf_sum_getD]; simp [wts]
  have hsy : ((wts Y.width fy).sum : ℤ) = ∑ i ∈ Finset.range Y.width, (wts Y.width fy).getD i 0 := by
    rw [leaf_sum_getD]; simp [wts]
  have hbit : ∀ q : ℕ, LowerGateClass.basisBitInt q b = 0 ∨ LowerGateClass.basisBitInt q b = 1 := by
    intro q; unfold LowerGateClass.basisBitInt; split_ifs <;> simp
  congr 2
  exact leaf_fin a X.width Y.width Z.width (fun i => (wts X.width fx).getD i 0)
    (fun i => (wts Y.width fy).getD i 0) (fun i => (wts Z.width fz).getD i 0)
    (fun i => LowerGateClass.basisBitInt (qAt X.qubits i) b)
    (fun i => LowerGateClass.basisBitInt (qAt Y.qubits i) b)
    (fun i => LowerGateClass.basisBitInt (qAt Z.qubits i) b) _ _
    (fun i => hbit _) (fun i => hbit _) (fun i => hbit _) hsx hsy

/-! ## Bit-level combinatorics -/

/-- N4a: `runSteps` of an append. -/
theorem runSteps_append (l1 l2 : List Step) (s : ℕ → Bool) :
    runSteps (l1 ++ l2) s =
      ((runSteps l2 (runSteps l1 s).1).1, (runSteps l1 s).2 + (runSteps l2 (runSteps l1 s).1).2) := by
  induction l1 generalizing s with
  | nil => simp [runSteps]
  | cons st rest ih =>
    simp only [List.cons_append, runSteps]
    rw [ih]
    simp [add_assoc]

/-- N4b: op steps run as `AF.run` of the op list. -/
theorem runSteps_ops (ops : List Shor.AF.Op) (s : ℕ → Bool) :
    runSteps (ops.map Step.op) s = Shor.AF.run (opsGate ops) s := by
  induction ops generalizing s with
  | nil => simp [runSteps, opsGate, Shor.AF.run]
  | cons o os ih =>
    simp only [List.map_cons, runSteps, runStep, opsGate, Shor.AF.run, ih]

/-- N4c: the step-level sandwich (copy of `AF.sandwich`). -/
theorem sandwich_steps (D M Ret : List Step) (hM : ∀ s, (runSteps M s).1 = s)
    (hDR : ∀ s, runSteps (D ++ Ret) s = (s, (runSteps D s).2)) :
    ∀ s, runSteps (D ++ M ++ Ret) s = (s, (runSteps D s).2 + (runSteps M (runSteps D s).1).2) := by
  intro s
  have h := hDR s
  rw [runSteps_append] at h
  have h1 : (runSteps Ret (runSteps D s).1).1 = s := congrArg Prod.fst h
  have h2 : (runSteps D s).2 + (runSteps Ret (runSteps D s).1).2 = (runSteps D s).2 :=
    congrArg Prod.snd h
  have h3 : (runSteps Ret (runSteps D s).1).2 = 0 := by linarith
  rw [runSteps_append, runSteps_append, hM]
  refine Prod.ext ?_ ?_
  · simpa [hM] using h1
  · simp [h3]

/-- N4d: `departWith` commutes with lifting to `Step`. -/
theorem departWith_step (sp : SidePlan) (g : ℕ → ℤ → List Shor.AF.Op) :
    departWith Step.op sp (fun b γ => (g b γ).map Step.op) =
      (departWith id sp g).map Step.op := by
  unfold departWith
  simp only [List.map_append, List.map_flatMap]
  congr 1
  congr 1
  funext ad
  split_ifs <;> simp [List.map_reverse]

/-- N5: every row of every point has a plan (a `±1` entry), for every flag list. -/
theorem planRow_isSome (k : ℕ) (hk : 1 ≤ k) (pt : Point) (flags : List Bool) :
    (planRow (row k pt) flags).isSome = true := by
  have hlen : (Shor.AF.row k pt).length = k := by simp [Shor.AF.row]
  have hget : ∀ j (hj : j < k), (Shor.AF.row k pt).getD j 0 = expectedRow (k := k) pt ⟨j, hj⟩ := by
    intro j hj
    simp [Shor.AF.row, List.getD_eq_getElem?_getD, hj]
  have hex : ∃ j, j < k ∧ (Shor.AF.row k pt).getD j 0 = 1 := by
    cases pt with
    | int z =>
      refine ⟨0, by omega, ?_⟩
      rw [hget 0 (by omega)]; simp [expectedRow]
    | frac m =>
      refine ⟨k - 1, by omega, ?_⟩
      rw [hget (k - 1) (by omega)]; simp [expectedRow]
  obtain ⟨j, hjk, hj1⟩ := hex
  have hj1' : (Shor.AF.row k pt)[j]?.getD 0 = 1 := by
    simpa [List.getD_eq_getElem?_getD] using hj1
  have hcand : ((support (Shor.AF.row k pt)).filter
      fun j => ((Shor.AF.row k pt).getD j 0).natAbs = 1) ≠ [] := by
    apply List.ne_nil_of_mem (a := j)
    refine List.mem_filter.mpr ⟨?_, by simp [hj1']⟩
    unfold support
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [hlen]; exact hjk), by simp [hj1']⟩
  have hd : (dest? (Shor.AF.row k pt) flags).isSome = true := by
    simp only [dest?]
    generalize ((support (Shor.AF.row k pt)).filter
      fun j => ((Shor.AF.row k pt).getD j 0).natAbs = 1) = cand at hcand ⊢
    split
    · rfl
    · cases cand with
      | nil => exact absurd rfl hcand
      | cons x xs => rfl
  unfold planRow
  rcases hdd : dest? (Shor.AF.row k pt) flags with _ | d
  · rw [hdd] at hd; simp at hd
  · rfl

theorem cc_adder_summary' (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup)
    (T : List Shor.AF.Op) (hT : AlgFix T)
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    let mid : ℕ → Bool :=
      if 0 < sg then (Shor.AF.run (opsGate (majHalf A B cin)) s).1
      else (Shor.AF.run (opsGate (umaHalf A B cin).reverse) s).1
    let dep : List Shor.AF.Op :=
      if 0 < sg then majHalf A B cin ++ T ++ umaHalf A B cin
      else (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse
    let res := Shor.AF.run (opsGate dep) s
    (∀ q, q ∉ B → res.1 q = s q) ∧
    res.2 = (Shor.AF.run (opsGate T) mid).2 ∧
    (∀ q, q ∉ cin :: (A ++ B) → mid q = s q) ∧
    uvalAux res.1 0 B =
      uvalAux s 0 B + sg * (uvalAux s 0 A + (if s cin then 1 else 0)) -
        sg * 2 ^ A.length * (if mid (qAt A (A.length - 1)) then 1 else 0) := by
  intro mid dep res
  have hTb : ∀ z, (Shor.AF.run (opsGate T) z).1 = z := hT
  by_cases hp : 0 < sg
  · have hs1 : sg = 1 := by omega
    have e1 : mid = (Shor.AF.run (opsGate (majHalf A B cin)) s).1 := by simp only [mid, hp, ite_true]
    have e2 : dep = majHalf A B cin ++ T ++ umaHalf A B cin := ite_eq_left hp
    have hres : res = Shor.AF.run (opsGate (majHalf A B cin ++ T ++ umaHalf A B cin)) s := by
      simp only [res, e2]
    rw [e1, hres, cc_sandwich _ _ _ (fun z => (cc_core A B cin hlen hm hnd z).1)
      (fun z => by rw [cc_run_uma A B cin hlen hnd]) hTb]
    obtain ⟨-, h2, h3, h4, h5⟩ := cc_core A B cin hlen hm hnd s
    refine ⟨h4, rfl, h2, ?_⟩
    subst hs1
    have hb := h5
    linarith
  · have hs1 : sg = -1 := by omega
    have e1 : mid = (Shor.AF.run (opsGate (umaHalf A B cin).reverse) s).1 := by
      simp only [mid, hp, ite_false]
    have e2 : dep = (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse := by
      simp only [dep, hp, ite_false]
    have hres : res = Shor.AF.run (opsGate ((umaHalf A B cin).reverse ++ T ++
        (majHalf A B cin).reverse)) s := by
      simp only [res, e2]
    rw [e1, hres, cc_sandwich _ _ _
      (fun z => by rw [cc_bridge _ (cc_O0_reverse (cc_uma_O0 A B cin))
        (cc_valid_rev (cc_valid_uma A B cin hlen hnd))])
      (fun z => by rw [cc_bridge _ (cc_O0_reverse (cc_maj_O0 A B cin))
        (cc_valid_rev (cc_valid_maj A B cin hlen hnd))]) hTb]
    obtain ⟨-, h2, h5, h6⟩ := cc_sub_core A B cin s hlen hm hnd
    refine ⟨h2, rfl, h6, ?_⟩
    subst hs1
    linarith

/-- N6a: the Cuccaro adder summary with only `AlgFix T` for the middle block. -/
theorem sd_summaryK (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup)
    (T : List Shor.AF.Op) (hT : AlgFix T)
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) (ops : List Shor.AF.Op)
    (hops : ops = if 0 < sg then majHalf A B cin ++ T ++ umaHalf A B cin
      else (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse) :
    ∃ mid : ℕ → Bool,
      (∀ q, q ∉ B → (Shor.AF.run (opsGate ops) s).1 q = s q) ∧
      (Shor.AF.run (opsGate ops) s).2 = (Shor.AF.run (opsGate T) mid).2 ∧
      (∀ q, q ∉ cin :: (A ++ B) → mid q = s q) ∧
      uvalAux (Shor.AF.run (opsGate ops) s).1 0 B =
        uvalAux s 0 B + sg * (uvalAux s 0 A + (if s cin then 1 else 0)) -
          sg * 2 ^ A.length * (if mid (qAt A (A.length - 1)) then 1 else 0) := by
  subst hops
  exact ⟨_, cc_adder_summary' A B cin s hlen hm hnd T hT sg hsg⟩

/-- N6b: one adder step of the departure with the abstract callback `(T, K)`. -/
theorem sd_stepK (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ) (hTK : TapSpec (L.flatMap Reg.qubits) T K)
    (s s' : ℕ → Bool) (t : Term) (ht : t ∈ rp.terms) (h1 : 1 ≤ plA L (plMd L rp) t)
    (hInv : ∀ q, q ∉ (sidePlan L f rp).R.qubits → s' q = s q) :
    let sp := sidePlan L f rp
    let ad := plAdderOf L sp.R (plMd L rp) t
    let res := Shor.AF.run (opsGate (algDep sp.cin T ad)) s'
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = K s * ((t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s sp.cin then 1 else 0)) -
        (uval sp.R res.1 - uval sp.R s') : ℤ) : ℚ) := by
  intro sp ad res
  obtain ⟨hfix, hph, hK⟩ := hTK
  have hres : res = Shor.AF.run (opsGate (algDep sp.cin T ad)) s' := rfl
  obtain ⟨hAl, hBl, hnd', hAR, hcinR, hBR, hs, hk⟩ := pl_adder_ok L f r rp hrp hlen hnd t ht h1
  obtain ⟨hAL, hRL, hcinL⟩ := sd_mem L f r rp hrp hlen hw t ht
  obtain ⟨_, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨_, _, hts⟩ := hterms t ht
  have hsg : ad.s = 1 ∨ ad.s = -1 := by rw [hs]; exact hts
  have hAl' : ad.A.length = plA L (plMd L rp) t := hAl
  have hBl' : ad.B.length = plA L (plMd L rp) t := hBl
  have hm : 0 < ad.A.length := by omega
  have hlenAB : ad.A.length = ad.B.length := by omega
  have hbA : qAt ad.A (ad.A.length - 1) ∈ L.flatMap Reg.qubits :=
    hAL _ (AFP3.qAt_mem _ _ (by omega))
  obtain ⟨mid, ha, hb, hcm, hd⟩ := sd_summaryK ad.A ad.B sp.cin s' hlenAB hm hnd' _
    (hfix _ hbA ad.kappa) ad.s hsg
    (algDep sp.cin T ad) (by simp only [algDep, List.map_id])
  rw [← hres] at ha hb hd
  have hfar : ∀ q, q ∉ L.flatMap Reg.qubits → mid q = s q := by
    intro q hq
    rw [hcm q, hInv q]
    · exact fun h => hq (hRL q h)
    · simp only [List.mem_cons, List.mem_append, not_or]
      refine ⟨fun h => hq (h ▸ hcinL), fun h => hq (hAL q h), fun h => hq (hRL q (hBR q h))⟩
  have hKm : K mid = K s := hK mid s hfar
  have hframe : ∀ q, q ∉ sp.R.qubits → res.1 q = s q := by
    intro q hq
    rw [ha q (fun h => hq (hBR q h))]
    exact hInv q hq
  refine ⟨hframe, ?_⟩
  have hBe : ad.B = ((sp.R.qubits).drop t.h).take (plA L (plMd L rp) t) := rfl
  have hhh : t.h ≤ sp.R.qubits.length := by
    have := hBl
    rw [hBe] at this
    simp only [List.length_take, List.length_drop] at this
    omega
  have hsl := sd_slice sp.R.qubits sp.R.nodup t.h (plA L (plMd L rp) t) hhh s' res.1
    (fun q hq => ha q hq)
  have hA' : uvalAux s' 0 ad.A = uvalAux s 0 ad.A :=
    cc_uval_congr s' s ad.A 0 (fun q hq => hInv q (hAR q hq))
  have hc' : s' sp.cin = s sp.cin := hInv _ hcinR
  rw [hA', hc', hs] at hd
  have hZ : t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s sp.cin then 1 else 0)) -
      (uval sp.R res.1 - uval sp.R s') =
      ad.kappa * (if mid (qAt ad.A (ad.A.length - 1)) then 1 else 0) := by
    rw [hk]
    have hsl' : uval sp.R res.1 - uval sp.R s' =
        2 ^ t.h * (uvalAux res.1 0 ad.B - uvalAux s' 0 ad.B) := hsl
    rw [hsl']
    rw [hd, hAl', pow_add]
    ring
  rw [hZ, hb, hph _ hbA ad.kappa mid, hKm]
  by_cases hmt : mid (qAt ad.A (ad.A.length - 1)) = true
  · simp only [hmt, ite_true, mul_one]; ring
  · simp only [hmt, ite_false, Bool.false_eq_true]; push_cast; ring

/-- N6b': the fold of the adders (copy of `sd_fold` with `(T, K)`). -/
theorem sd_foldK (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ) (hTK : TapSpec (L.flatMap Reg.qubits) T K)
    (s : ℕ → Bool) (ts : List Term) (hts : ∀ t ∈ ts, t ∈ rp.terms) :
    ∀ s' : ℕ → Bool, (∀ q, q ∉ (sidePlan L f rp).R.qubits → s' q = s q) →
    let sp := sidePlan L f rp
    let res := Shor.AF.run (opsGate ((ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
      (algDep sp.cin T))) s'
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = K s *
      (((ts.map fun t => if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L sp.R (plMd L rp) t).A +
            (if s sp.cin then 1 else 0)) else 0).sum -
        (uval sp.R res.1 - uval sp.R s') : ℤ) : ℚ) := by
  induction ts with
  | nil =>
    intro s' hInv sp res
    have hres : res = (s', 0) := by
      show Shor.AF.run (opsGate ([].flatMap (algDep sp.cin T))) s' = _
      simp [alg_run_nil]
    rw [hres]
    refine ⟨hInv, ?_⟩
    simp
  | cons t ts ih =>
    intro s' hInv sp res
    have hts' : ∀ t' ∈ ts, t' ∈ rp.terms := fun t' h => hts t' (List.mem_cons_of_mem _ h)
    have htt : t ∈ rp.terms := hts t (List.mem_cons_self)
    by_cases h1 : 1 ≤ plA L (plMd L rp) t
    · have hfm : (t :: ts).filterMap (plAdder L sp.R (plMd L rp)) =
          plAdderOf L sp.R (plMd L rp) t :: ts.filterMap (plAdder L sp.R (plMd L rp)) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = Shor.AF.run (opsGate (algDep sp.cin T
          (plAdderOf L sp.R (plMd L rp) t) ++
          (ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
            (algDep sp.cin T))) s' := by
        show Shor.AF.run (opsGate (((t :: ts).filterMap (plAdder L sp.R (plMd L rp))).flatMap _)) s' = _
        rw [hfm, List.flatMap_cons]
      obtain ⟨hf1, hp1⟩ := sd_stepK L f r rp hrp hlen hnd hw T K hTK s s' t htt h1 hInv
      obtain ⟨hf2, hp2⟩ := ih hts' (Shor.AF.run (opsGate (algDep sp.cin T
          (plAdderOf L sp.R (plMd L rp) t))) s').1 hf1
      rw [hres, alg_run_append]
      refine ⟨hf2, ?_⟩
      simp only [] at hp1 hp2 ⊢
      rw [hp1, hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_true]
      push_cast
      ring
    · have hfm : (t :: ts).filterMap (plAdder L sp.R (plMd L rp)) =
          ts.filterMap (plAdder L sp.R (plMd L rp)) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = Shor.AF.run (opsGate ((ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
            (algDep sp.cin T))) s' := by
        show Shor.AF.run (opsGate (((t :: ts).filterMap (plAdder L sp.R (plMd L rp))).flatMap _)) s' = _
        rw [hfm]
      obtain ⟨hf2, hp2⟩ := ih hts' s' hInv
      rw [hres]
      refine ⟨hf2, ?_⟩
      rw [hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_false, zero_add]
      rfl

theorem sd_static_fixK (Lq : List ℕ) (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ)
    (hTK : TapSpec Lq T K) (st : List (ℕ × ℤ)) (hst : ∀ e ∈ st, e.1 ∈ Lq) :
    AlgFix (st.flatMap fun e => T e.1 e.2) := by
  induction st with
  | nil => simpa using alg_fix_nil
  | cons e st ih =>
    rw [List.flatMap_cons]
    exact alg_fix_append (hTK.1 e.1 (hst e List.mem_cons_self) e.2)
      (ih (fun e' h => hst e' (List.mem_cons_of_mem _ h)))

theorem sd_static_phaseK (Lq : List ℕ) (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ)
    (hTK : TapSpec Lq T K) (s : ℕ → Bool) (st : List (ℕ × ℤ)) (hst : ∀ e ∈ st, e.1 ∈ Lq) :
    (Shor.AF.run (opsGate (st.flatMap fun e => T e.1 e.2)) s).2 = K s * ((Wt s st : ℤ) : ℚ) := by
  obtain ⟨hfix, hph, hK⟩ := hTK
  induction st with
  | nil => simp [alg_run_nil, Wt]
  | cons e st ih =>
    have he : e.1 ∈ Lq := hst e (List.mem_cons_self)
    have ih' := ih (fun e' h => hst e' (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons, alg_run_append, hfix e.1 he e.2 s, ih', hph e.1 he e.2 s]
    unfold Wt at *
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s e.1 <;> simp [h]; ring

/-- N6c: `AF.side_gen` with an abstract tap callback (static bits, adders, assembly). -/
theorem side_genK (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (T : ℕ → ℤ → List Shor.AF.Op) (K : (ℕ → Bool) → ℚ) (hTK : TapSpec (L.flatMap Reg.qubits) T K)
    (s : ℕ → Bool) :
    let sp := sidePlan L f rp
    let res := Shor.AF.run (opsGate (departWith id sp T)) s
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = K s * ((rp.sigma * Lam (lin (.row r L f)) s - uval sp.R res.1 : ℤ) : ℚ) := by
  intro sp res
  have hres : res = Shor.AF.run (opsGate ((sp.static.flatMap fun e => T e.1 e.2) ++
      sp.adders.flatMap (algDep sp.cin T))) s := by
    show Shor.AF.run (opsGate (departWith id sp _)) s = _
    rw [alg_departWith_eq]
  have hadd : sp.adders = rp.terms.filterMap (plAdder L sp.R (plMd L rp)) :=
    pl_sidePlan_adders L f rp
  rw [hadd] at hres
  have hstk : ∀ e ∈ sp.static, e.1 ∈ L.flatMap Reg.qubits :=
    (AFP3.sidePlan_ok (L.flatMap Reg.qubits) L f r rp hrp hlen hnd hw (fun q hq => hq)).static
  have hst : AlgFix (sp.static.flatMap fun e => T e.1 e.2) :=
    sd_static_fixK _ T K hTK _ hstk
  obtain ⟨hf, hp⟩ := sd_foldK L f r rp hrp hlen hnd hw T K hTK s rp.terms (fun t h => h) s
    (fun _ _ => rfl)
  have htot := pl_total L f r rp hrp hlen hw s
  rw [hres, alg_run_append, hst]
  refine ⟨hf, ?_⟩
  rw [sd_static_phaseK _ T K hTK s _ hstk]
  rw [hp]
  have e : Lam (lin (.row r L f)) s = Wt s (lin (.row r L f)) := rfl
  rw [e]
  generalize hS : (rp.terms.map fun t => if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L sp.R (plMd L rp) t).A +
            (if s sp.cin then 1 else 0)) else 0).sum = S at *
  generalize hW : Wt s sp.static = W at *
  generalize hU : uval sp.R (Shor.AF.run (opsGate ((rp.terms.filterMap (plAdder L sp.R (plMd L rp))).flatMap
      (algDep sp.cin T))) s).1 = U' at *
  generalize hU0 : uval sp.R s = U0 at *
  have hZ : W + (S - (U' - U0)) = rp.sigma * Wt s (lin (.row r L f)) - U' := by linarith
  have hQ : ((W + (S - (U' - U0)) : ℤ) : ℚ) = ((rp.sigma * Wt s (lin (.row r L f)) - U' : ℤ) : ℚ) := by
    rw [hZ]
  push_cast at hQ ⊢
  linear_combination (K s) * hQ

/-! ### N7: evaluated products with two flag lists -/

theorem n7_norm (r : List ℤ) (L : List Reg) (f : List Bool) (a : Angle)
    (hsupp : ∀ j, support r ≠ [j]) : Shor.AF.norm (.row r L f) a = (.row r L f, a) := by
  simp only [Shor.AF.norm]

theorem n7_R_mem (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length) :
    ∀ q ∈ (sidePlan L f rp).R.qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  exact sd_mem_flat L _ (pl_dest_mem L r f rp hp hlen) q (List.mem_of_mem_take hq)

theorem n7_ctrl (ctrl : Option ℕ) (s s' : ℕ → Bool) (h : ∀ c, ctrl = some c → s' c = s c) :
    sdCtrl ctrl s' = sdCtrl ctrl s := by
  cases ctrl with
  | none => rfl
  | some c => simp only [sdCtrl, h c rfl]

/-- N7a: the z half of an evaluated product against a register `X` (the y-stage callback). -/
theorem evalPPz_run (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X : Reg) (sx : Bool)
    (r : List ℤ) (L : List Reg) (f : List Bool) (rp : RowPlan) (hrp : planRow r f = some rp)
    (hlen : L.length = r.length) (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (hX : ∀ q ∈ X.qubits, q ∉ L.flatMap Reg.qubits)
    (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits) (s : ℕ → Bool) :
    Shor.AF.run (opsGate (evalPPz l ctrl a (.reg X sx) (.row r L f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.reg X sx)) s : ℚ) * (Lam (lin (.row r L f)) s : ℚ)) := by
  have e : evalPPz l ctrl a (.reg X sx) (.row r L f) =
      departWith id (sidePlan L f rp) (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.reg X sx))) ++
        callChild l ctrl (a * (rp.sigma : ℚ)) X (sidePlan L f rp).R sx false ++
        retOps (sidePlan L f rp) := by
    simp only [evalPPz, hrp]
  rw [e]
  obtain ⟨-, -, -, hsig, -⟩ := pl_planRow r f rp hrp
  obtain ⟨hlin_u, -, -, hlin_reg, hlin_row⟩ := lin_facts
  have hRL := n7_R_mem L f r rp hrp hlen
  have hP : ∀ pw ∈ lin (.reg X sx), pw.1 ∉ L.flatMap Reg.qubits :=
    fun pw h => hX _ (hlin_reg X sx pw h)
  have hDR := departRet_run L f r rp hrp hlen hnd hw _ hP ctrl hc (a * (rp.sigma : ℚ))
  have hC := call_child l ctrl (a * (rp.sigma : ℚ)) X (sidePlan L f rp).R sx false
  obtain ⟨hin, -⟩ := sandwich _ _ _ hC.1 hDR
  rw [hin s]
  have gx := side_gen L f r rp hrp hlen hnd hw _ hP (a * (rp.sigma : ℚ)) ctrl hc s
  dsimp only at gx
  obtain ⟨hx1, hx2⟩ := gx
  generalize hs1 : (Shor.AF.run (opsGate (departWith id (sidePlan L f rp)
    (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.reg X sx))))) s).1 = s1 at hx1 hx2 ⊢
  rw [hx2, hC.2 s1]
  have hs1x : ∀ q, q ∉ L.flatMap Reg.qubits → s1 q = s q :=
    fun q hq => hx1 q (fun h => hq (hRL q h))
  have hc1 : sdCtrl ctrl s1 = sdCtrl ctrl s := n7_ctrl ctrl s s1 (fun c h => hs1x c (hc c h))
  have hLP : Lam (lin (.reg X sx)) s1 = Lam (lin (.reg X sx)) s :=
    sd_lam_congr _ _ _ (fun pw h => hs1x _ (hP pw h))
  rw [hc1, hLP, hlin_u (sidePlan L f rp).R s1]
  have hsigQ : (rp.sigma : ℚ) * (rp.sigma : ℚ) = 1 := by exact_mod_cast hsig
  refine Prod.ext rfl ?_
  dsimp only
  push_cast
  linear_combination (sdCtrl ctrl s * a * (Lam (lin (.reg X sx)) s : ℚ) *
      (Lam (lin (.row r L f)) s : ℚ)) * hsigQ

/-- N7b: `AF.point_A` with different flag lists on the two operands. -/
theorem evalPP_run2 (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (fx fz : List Bool)
    (Lx Lz : List Reg) (rpx rpz : RowPlan) (hpx : planRow r fx = some rpx)
    (hpz : planRow r fz = some rpz) (hsupp : ∀ j, support r ≠ [j])
    (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (hndx : (Lx.flatMap Reg.qubits).Nodup) (hndz : (Lz.flatMap Reg.qubits).Nodup)
    (hwx : ∀ R ∈ Lx, 0 < R.width) (hwz : ∀ R ∈ Lz, 0 < R.width)
    (hdisj : List.Disjoint (Lx.flatMap Reg.qubits) (Lz.flatMap Reg.qubits))
    (hc : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (s : ℕ → Bool) :
    Shor.AF.run (opsGate (evalPP l ctrl a (.row r Lx fx) (.row r Lz fz))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx fx)) s : ℚ) * (Lam (lin (.row r Lz fz)) s : ℚ)) := by
  have e : evalPP l ctrl a (.row r Lx fx) (.row r Lz fz) =
      departWith id (sidePlan Lx fx rpx)
          (tapsAgainst ctrl (a * (rpx.sigma : ℚ)) (lin (.row r Lz fz))) ++
        (departWith id (sidePlan Lz fz rpz)
            (tapsAgainst ctrl (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ))
              (lin (.reg (sidePlan Lx fx rpx).R false))) ++
          callChild l ctrl (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ))
            (sidePlan Lx fx rpx).R (sidePlan Lz fz rpz).R false false ++
          retOps (sidePlan Lz fz rpz)) ++
        retOps (sidePlan Lx fx rpx) := by
    simp only [evalPP, n7_norm r Lx fx a hsupp, n7_norm r Lz fz a hsupp, hpx, hpz, evalPPz]
  rw [e]
  obtain ⟨-, -, -, hsigx, -⟩ := pl_planRow r fx rpx hpx
  obtain ⟨-, -, -, hsigz, -⟩ := pl_planRow r fz rpz hpz
  obtain ⟨hlin_u, -, -, hlin_reg, hlin_row⟩ := lin_facts
  have hRx := n7_R_mem Lx fx r rpx hpx hLx
  have hRz := n7_R_mem Lz fz r rpz hpz hLz
  have hPZ : ∀ pw ∈ lin (.row r Lz fz), pw.1 ∉ Lx.flatMap Reg.qubits :=
    fun pw h hx => hdisj hx (hlin_row r Lz fz pw h)
  have hPX : ∀ pw ∈ lin (.reg (sidePlan Lx fx rpx).R false), pw.1 ∉ Lz.flatMap Reg.qubits :=
    fun pw h hz => hdisj (hRx _ (hlin_reg _ _ pw h)) hz
  have hcx : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits := fun c h => (hc c h).1
  have hcz : ∀ c, ctrl = some c → c ∉ Lz.flatMap Reg.qubits := fun c h => (hc c h).2
  have hDRx := departRet_run Lx fx r rpx hpx hLx hndx hwx _ hPZ ctrl hcx (a * (rpx.sigma : ℚ))
  have hDRz := departRet_run Lz fz r rpz hpz hLz hndz hwz _ hPX ctrl hcz
    (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ))
  have hC := call_child l ctrl (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ))
    (sidePlan Lx fx rpx).R (sidePlan Lz fz rpz).R false false
  obtain ⟨hzin, hzfix⟩ := sandwich _ _ _ hC.1 hDRz
  obtain ⟨hout, -⟩ := sandwich _ _ _ hzfix hDRx
  rw [hout s, hzin]
  have gx := side_gen Lx fx r rpx hpx hLx hndx hwx _ hPZ (a * (rpx.sigma : ℚ)) ctrl hcx s
  dsimp only at gx
  obtain ⟨hx1, hx2⟩ := gx
  generalize hs1 : (Shor.AF.run (opsGate (departWith id (sidePlan Lx fx rpx)
    (tapsAgainst ctrl (a * (rpx.sigma : ℚ)) (lin (.row r Lz fz))))) s).1 = s1 at hx1 hx2 ⊢
  have gz := side_gen Lz fz r rpz hpz hLz hndz hwz _ hPX
    (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ)) ctrl hcz s1
  dsimp only at gz
  obtain ⟨hz1, hz2⟩ := gz
  generalize hs2 : (Shor.AF.run (opsGate (departWith id (sidePlan Lz fz rpz)
    (tapsAgainst ctrl (a * (rpx.sigma : ℚ) * (rpz.sigma : ℚ))
      (lin (.reg (sidePlan Lx fx rpx).R false))))) s1).1 = s2 at hz1 hz2 ⊢
  rw [hx2, hz2, hC.2 s2]
  have hs1x : ∀ q, q ∉ Lx.flatMap Reg.qubits → s1 q = s q :=
    fun q hq => hx1 q (fun h => hq (hRx q h))
  have hs2z : ∀ q, q ∉ Lz.flatMap Reg.qubits → s2 q = s1 q :=
    fun q hq => hz1 q (fun h => hq (hRz q h))
  have hc1 : sdCtrl ctrl s1 = sdCtrl ctrl s := n7_ctrl ctrl s s1 (fun c h => hs1x c (hcx c h))
  have hc2 : sdCtrl ctrl s2 = sdCtrl ctrl s := by
    rw [n7_ctrl ctrl s1 s2 (fun c h => hs2z c (hcz c h)), hc1]
  have hLZ : Lam (lin (.row r Lz fz)) s1 = Lam (lin (.row r Lz fz)) s :=
    sd_lam_congr _ _ _ (fun pw h => hs1x _ (hPZ pw h))
  have hX2 : Lam (lin (.reg (sidePlan Lx fx rpx).R false)) s2 =
      Lam (lin (.reg (sidePlan Lx fx rpx).R false)) s1 :=
    sd_lam_congr _ _ _ (fun pw h => hs2z _ (hPX pw h))
  rw [hc1, hc2, hLZ, hX2, hlin_u (sidePlan Lx fx rpx).R s1, hlin_u (sidePlan Lz fz rpz).R s2]
  have hσx : (rpx.sigma : ℚ) * (rpx.sigma : ℚ) = 1 := by exact_mod_cast hsigx
  have hσz : (rpz.sigma : ℚ) * (rpz.sigma : ℚ) = 1 := by exact_mod_cast hsigz
  refine Prod.ext rfl ?_
  dsimp only
  push_cast
  linear_combination (sdCtrl ctrl s * a * (Lam (lin (.row r Lx fx)) s : ℚ) *
      (Lam (lin (.row r Lz fz)) s : ℚ)) * hσx +
    (sdCtrl ctrl s * a * (rpx.sigma : ℚ) * (uval (sidePlan Lx fx rpx).R s1 : ℚ) *
      (Lam (lin (.row r Lz fz)) s : ℚ)) * hσz

/-! ### Unconditional bit-preservation of the evaluated products -/

theorem alg_evalPPz_fix (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) :
    AlgFix (evalPPz l ctrl a xs zs) := by
  unfold evalPPz
  split
  · rename_i X sx r L f
    split
    · exact alg_fix_nil
    · rename_i rp hp
      exact (sandwich _ _ _ (call_child _ _ _ _ _ _ _).1
        (alg_depart_ret _ _ (fun b γ => alg_tapsAgainst_fix ctrl _ _ b γ)
          (alg_sidePlan_adders_pos L f rp))).2
  · exact (call_child _ _ _ _ _ _ _).1
  · exact alg_fix_nil

theorem alg_evalPP_fix (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) :
    AlgFix (evalPP l ctrl a xs zs) := by
  unfold evalPP
  dsimp only
  split
  · split
    · exact alg_fix_nil
    · rename_i rp hp
      exact (sandwich _ _ _ (alg_evalPPz_fix _ _ _ _ _)
        (alg_depart_ret _ _ (fun b γ => alg_tapsAgainst_fix ctrl _ _ b γ)
          (alg_sidePlan_adders_pos _ _ _))).2
  · exact alg_evalPPz_fix _ _ _ _ _

theorem alg_callChild_fix (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    AlgFix (callChild l ctrl a X Z sx sz) := (call_child l ctrl a X Z sx sz).1
/-! ### Local helpers (copies of private workbench lemmas) -/

theorem pt_norm_row (r : List ℤ) (L : List Reg) (f : List Bool) (a : Angle)
    (hsupp : ∀ j, support r ≠ [j]) : Shor.AF.norm (.row r L f) a = (.row r L f, a) := by
  rcases h : support r with _ | ⟨j, _ | ⟨k, t⟩⟩
  · simp [Shor.AF.norm, h]
  · exact absurd h (hsupp j)
  · simp [Shor.AF.norm, h]

theorem pt_R_mem (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length) :
    ∀ q ∈ (sidePlan L f rp).R.qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  exact sd_mem_flat L _ (pl_dest_mem L r f rp hp hlen) q (List.mem_of_mem_take hq)

theorem pt_row_lam (r : List ℤ) (L : List Reg) (f : List Bool) (j : ℕ)
    (hj : support r = [j]) (s : ℕ → Bool) :
    Lam (lin (.row r L f)) s = r.getD j 0 * Lam (lin (.reg (L.getD j Reg.empty) (f.getD j false))) s := by
  rw [(lin_facts).2.2.1]
  have hjm : j ∈ support r := by rw [hj]; simp
  have hjl : j < r.length := by
    simp only [support, List.mem_filter, List.mem_range] at hjm; exact hjm.1
  apply Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjl)
  intro k hk hkj
  have : r.getD k 0 = 0 := by
    by_contra hne
    have : k ∈ support r := by
      simp only [support, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Finset.mem_range.1 hk, hne⟩
    rw [hj] at this
    simp at this
    exact hkj this
  rw [this]; simp

theorem pt_lam_row_congr (r : List ℤ) (L : List Reg) (f : List Bool) (Q : List ℕ)
    (hQ : List.Disjoint Q (L.flatMap Reg.qubits)) (s s' : ℕ → Bool)
    (h : ∀ q, q ∉ Q → s q = s' q) :
    Lam (lin (.row r L f)) s = Lam (lin (.row r L f)) s' :=
  sd_lam_congr _ _ _ (fun pw hpw => h _ (fun hq => hQ hq ((lin_facts).2.2.2.2 r L f pw hpw)))

theorem pt_uval_congr (R : Reg) (Q : List ℕ) (hQ : ∀ q ∈ R.qubits, q ∉ Q) (s s' : ℕ → Bool)
    (h : ∀ q, q ∉ Q → s q = s' q) : uval R s = uval R s' := by
  unfold uval
  exact cc_uval_congr s s' _ 0 (fun q hq => h q (hQ q hq))

/-! ### N8 -/

theorem single_run (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool) (j : ℕ)
    (hj : support r = [j]) (s : ℕ → Bool) :
    runSteps (pointSteps a r Xl Yl Zl gx gy gz) s =
      (s, a * (Lam (lin (.row r Xl gx)) s : ℚ) * (Lam (lin (.row r Yl gy)) s : ℚ) *
        (Lam (lin (.row r Zl gz)) s : ℚ)) := by
  simp only [pointSteps, hj, runSteps, runStep, Vz, add_zero]
  rw [pt_row_lam r Xl gx j hj, pt_row_lam r Yl gy j hj, pt_row_lam r Zl gz j hj]
  refine Prod.ext rfl ?_
  push_cast
  ring

/-! ### N9 -/

theorem stage_x (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (px py pz : RowPlan) (hpx : planRow r gx = some px) (hpy : planRow r gy = some py)
    (hpz : planRow r gz = some pz) (hsupp : ∀ j, support r ≠ [j]) (hP : PtHyp r Xl Yl Zl)
    (s : ℕ → Bool) :
    let ax := a * (px.sigma : ℚ)
    let spx := sidePlan Xl gx px
    let res := Shor.AF.run (opsGate (departWith id spx (fun b γ =>
      evalPP 0 (some b) (ax * γ) (.row r Yl gy) (.row r Zl gz)))) s
    (∀ q, q ∉ spx.R.qubits → res.1 q = s q) ∧
    res.2 = ax * (Lam (lin (.row r Yl gy)) s : ℚ) * (Lam (lin (.row r Zl gz)) s : ℚ) *
      ((px.sigma * Lam (lin (.row r Xl gx)) s - uval spx.R res.1 : ℤ) : ℚ) := by
  intro ax spx res
  obtain ⟨⟨hlX, hlY, hlZ⟩, ⟨hndX, hndY, hndZ⟩, ⟨hwX, hwY, hwZ⟩, hXY, hXZ, hYZ⟩ := hP
  have hTK : TapSpec (Xl.flatMap Reg.qubits)
      (fun b γ => evalPP 0 (some b) (ax * γ) (.row r Yl gy) (.row r Zl gz))
      (fun s => ax * (Lam (lin (.row r Yl gy)) s : ℚ) * (Lam (lin (.row r Zl gz)) s : ℚ)) := by
    refine ⟨fun b _ γ => alg_evalPP_fix _ _ _ _ _, fun b hb γ t => ?_, fun t t' h => ?_⟩
    · have hc : ∀ c, some b = some c →
          c ∉ Yl.flatMap Reg.qubits ∧ c ∉ Zl.flatMap Reg.qubits := by
        intro c hc
        obtain rfl := Option.some.inj hc
        exact ⟨fun h => hXY hb h, fun h => hXZ hb h⟩
      rw [evalPP_run2 0 (some b) (ax * γ) r gy gz Yl Zl py pz hpy hpz hsupp hlY hlZ hndY hndZ
        hwY hwZ hYZ hc t]
      simp only [sdCtrl]
      ring
    · dsimp only
      rw [pt_lam_row_congr r Yl gy _ hXY t t' h, pt_lam_row_congr r Zl gz _ hXZ t t' h]
  exact side_genK Xl gx r px hpx hlX hndX hwX _ _ hTK s

theorem stage_y (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (px py pz : RowPlan) (hpx : planRow r gx = some px) (hpy : planRow r gy = some py)
    (hpz : planRow r gz = some pz) (hsupp : ∀ j, support r ≠ [j]) (hP : PtHyp r Xl Yl Zl)
    (s : ℕ → Bool) :
    let ax := a * (px.sigma : ℚ)
    let ay := ax * (py.sigma : ℚ)
    let spx := sidePlan Xl gx px
    let spy := sidePlan Yl gy py
    let res := Shor.AF.run (opsGate (departWith id spy (fun b γ =>
      evalPP 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz)))) s
    (∀ q, q ∉ spy.R.qubits → res.1 q = s q) ∧
    res.2 = ay * (uval spx.R s : ℚ) * (Lam (lin (.row r Zl gz)) s : ℚ) *
      ((py.sigma * Lam (lin (.row r Yl gy)) s - uval spy.R res.1 : ℤ) : ℚ) := by
  intro ax ay spx spy res
  obtain ⟨⟨hlX, hlY, hlZ⟩, ⟨hndX, hndY, hndZ⟩, ⟨hwX, hwY, hwZ⟩, hXY, hXZ, hYZ⟩ := hP
  have hRx := pt_R_mem Xl gx r px hpx hlX
  have hTK : TapSpec (Yl.flatMap Reg.qubits)
      (fun b γ => evalPP 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz))
      (fun s => ay * (uval spx.R s : ℚ) * (Lam (lin (.row r Zl gz)) s : ℚ)) := by
    refine ⟨fun b _ γ => alg_evalPP_fix _ _ _ _ _, fun b hb γ t => ?_, fun t t' h => ?_⟩
    · have he : evalPP 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz) =
          evalPPz 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz) := by
        simp only [evalPP, Shor.AF.norm]
      have hX : ∀ q ∈ spx.R.qubits, q ∉ Zl.flatMap Reg.qubits :=
        fun q hq hz => hXZ (hRx q hq) hz
      have hc : ∀ c, some b = some c → c ∉ Zl.flatMap Reg.qubits := by
        intro c hc
        obtain rfl := Option.some.inj hc
        exact fun h => hYZ hb h
      beta_reduce
      rw [he, evalPPz_run 0 (some b) (ay * γ) spx.R false r Zl gz pz hpz hlZ hndZ hwZ hX hc t,
        (lin_facts).1]
      simp only [sdCtrl]
      ring
    · dsimp only
      rw [pt_lam_row_congr r Zl gz _ hYZ t t' h,
        pt_uval_congr spx.R _ (fun q hq hy => hXY (hRx q hq) hy) t t' h]
  exact side_genK Yl gy r py hpy hlY hndY hwY _ _ hTK s

theorem stage_z (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (px py pz : RowPlan) (hpx : planRow r gx = some px) (hpy : planRow r gy = some py)
    (hpz : planRow r gz = some pz) (_hsupp : ∀ j, support r ≠ [j]) (hP : PtHyp r Xl Yl Zl)
    (s : ℕ → Bool) :
    let ax := a * (px.sigma : ℚ)
    let ay := ax * (py.sigma : ℚ)
    let az := ay * (pz.sigma : ℚ)
    let spx := sidePlan Xl gx px
    let spy := sidePlan Yl gy py
    let spz := sidePlan Zl gz pz
    let res := Shor.AF.run (opsGate (departWith id spz (fun b γ =>
      callChild 0 (some b) (az * γ) spx.R spy.R false false))) s
    (∀ q, q ∉ spz.R.qubits → res.1 q = s q) ∧
    res.2 = az * (uval spx.R s : ℚ) * (uval spy.R s : ℚ) *
      ((pz.sigma * Lam (lin (.row r Zl gz)) s - uval spz.R res.1 : ℤ) : ℚ) := by
  intro ax ay az spx spy spz res
  obtain ⟨⟨hlX, hlY, hlZ⟩, ⟨hndX, hndY, hndZ⟩, ⟨hwX, hwY, hwZ⟩, hXY, hXZ, hYZ⟩ := hP
  have hRx := pt_R_mem Xl gx r px hpx hlX
  have hRy := pt_R_mem Yl gy r py hpy hlY
  have hTK : TapSpec (Zl.flatMap Reg.qubits)
      (fun b γ => callChild 0 (some b) (az * γ) spx.R spy.R false false)
      (fun s => az * (uval spx.R s : ℚ) * (uval spy.R s : ℚ)) := by
    refine ⟨fun b _ γ => (call_child _ _ _ _ _ _ _).1, fun b _ γ t => ?_, fun t t' h => ?_⟩
    · rw [(call_child 0 (some b) (az * γ) spx.R spy.R false false).2 t, (lin_facts).1,
        (lin_facts).1]
      simp only [sdCtrl]
      ring
    · dsimp only
      rw [pt_uval_congr spx.R _ (fun q hq hz => hXZ (hRx q hq) hz) t t' h,
        pt_uval_congr spy.R _ (fun q hq hz => hYZ (hRy q hq) hz) t t' h]
  exact side_genK Zl gz r pz hpz hlZ hndZ hwZ _ _ hTK s

theorem point_frame (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (px py pz : RowPlan) (hpx : planRow r gx = some px) (hpy : planRow r gy = some py)
    (hpz : planRow r gz = some pz) (hsupp : ∀ j, support r ≠ [j]) (_hP : PtHyp r Xl Yl Zl)
    (s : ℕ → Bool) :
    let ax := a * (px.sigma : ℚ)
    let ay := ax * (py.sigma : ℚ)
    let az := ay * (pz.sigma : ℚ)
    let spx := sidePlan Xl gx px
    let spy := sidePlan Yl gy py
    let spz := sidePlan Zl gz pz
    let Dx := departWith id spx (fun b γ => evalPP 0 (some b) (ax * γ) (.row r Yl gy) (.row r Zl gz))
    let Dy := departWith id spy (fun b γ => evalPP 0 (some b) (ay * γ) (.reg spx.R false) (.row r Zl gz))
    let Dz := departWith id spz (fun b γ => callChild 0 (some b) (az * γ) spx.R spy.R false false)
    let s1 := (Shor.AF.run (opsGate Dx) s).1
    let s2 := (Shor.AF.run (opsGate Dy) s1).1
    let s3 := (Shor.AF.run (opsGate Dz) s2).1
    runSteps (pointSteps a r Xl Yl Zl gx gy gz) s =
      (s, (Shor.AF.run (opsGate Dx) s).2 + (Shor.AF.run (opsGate Dy) s1).2 +
        (Shor.AF.run (opsGate Dz) s2).2 +
        az * (uval spx.R s3 : ℚ) * (uval spy.R s3 : ℚ) * (uval spz.R s3 : ℚ)) := by
  intro ax ay az spx spy spz Dx Dy Dz s1 s2 s3
  have hshape : pointSteps a r Xl Yl Zl gx gy gz =
      Dx.map Step.op ++
        (Dy.map Step.op ++
          (Dz.map Step.op ++ [Step.child3 az spx.R spy.R spz.R false false false] ++
            (retOps spz).map Step.op) ++
          (retOps spy).map Step.op) ++
        (retOps spx).map Step.op := by
    unfold pointSteps
    split
    · next j hj => exact absurd hj (hsupp j)
    · simp only [hpx, hpy, hpz, departWith_step, List.map_append, List.append_assoc]
      rfl
  have hDR : ∀ (sp : SidePlan) (T : ℕ → ℤ → List Shor.AF.Op), (∀ b γ, AlgFix (T b γ)) →
      (∀ ad ∈ sp.adders, 0 < ad.A.length) → ∀ t,
      runSteps ((departWith id sp T).map Step.op ++ (retOps sp).map Step.op) t =
        (t, (runSteps ((departWith id sp T).map Step.op) t).2) := by
    intro sp T hT hA t
    rw [← List.map_append, runSteps_ops, runSteps_ops, alg_depart_ret sp T hT hA t]
  have hDRz : ∀ t, runSteps (Dz.map Step.op ++ (retOps spz).map Step.op) t =
      (t, (runSteps (Dz.map Step.op) t).2) :=
    hDR spz _ (fun b γ => (call_child _ _ _ _ _ _ _).1) (alg_sidePlan_adders_pos Zl gz pz)
  have hDRy : ∀ t, runSteps (Dy.map Step.op ++ (retOps spy).map Step.op) t =
      (t, (runSteps (Dy.map Step.op) t).2) :=
    hDR spy _ (fun b γ => alg_evalPP_fix _ _ _ _ _) (alg_sidePlan_adders_pos Yl gy py)
  have hDRx : ∀ t, runSteps (Dx.map Step.op ++ (retOps spx).map Step.op) t =
      (t, (runSteps (Dx.map Step.op) t).2) :=
    hDR spx _ (fun b γ => alg_evalPP_fix _ _ _ _ _) (alg_sidePlan_adders_pos Xl gx px)
  have hcfix : ∀ t, (runSteps [Step.child3 az spx.R spy.R spz.R false false false] t).1 = t := by
    intro t; simp [runSteps, runStep]
  have hZ := sandwich_steps _ _ _ hcfix hDRz
  have hZfix : ∀ t, (runSteps (Dz.map Step.op ++ [Step.child3 az spx.R spy.R spz.R false false false] ++
      (retOps spz).map Step.op) t).1 = t := fun t => by rw [hZ t]
  have hY := sandwich_steps _ _ _ hZfix hDRy
  have hYfix : ∀ t, (runSteps (Dy.map Step.op ++
      (Dz.map Step.op ++ [Step.child3 az spx.R spy.R spz.R false false false] ++
        (retOps spz).map Step.op) ++ (retOps spy).map Step.op) t).1 = t := fun t => by rw [hY t]
  have hX := sandwich_steps _ _ _ hYfix hDRx
  rw [hshape, hX s, hY, hZ]
  simp only [runSteps_ops]
  refine Prod.ext rfl ?_
  simp only [runSteps, runStep, Vz, (lin_facts).1, add_zero]
  ring

theorem point_arith (a sx sy sz Lx Ly Lz ux1 ux2 uy2 ux3 uy3 uz3 : ℚ)
    (hx : sx ^ 2 = 1) (hy : sy ^ 2 = 1) (hz : sz ^ 2 = 1)
    (h1 : ux2 = ux1) (h2 : ux3 = ux2) (h3 : uy3 = uy2) :
    (a * sx) * Ly * Lz * (sx * Lx - ux1) +
      (a * sx * sy) * ux2 * Lz * (sy * Ly - uy2) +
      (a * sx * sy * sz) * ux3 * uy3 * (sz * Lz - uz3) +
      (a * sx * sy * sz) * ux3 * uy3 * uz3 = a * Lx * Ly * Lz := by
  rw [h2, h1, h3]
  linear_combination (a * Lx * Ly * Lz) * hx + (a * sx * ux1 * Ly * Lz) * hy +
    (a * sx * sy * ux1 * uy2 * Lz) * hz

theorem multi_run (a : Angle) (r : List ℤ) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (px py pz : RowPlan) (hpx : planRow r gx = some px) (hpy : planRow r gy = some py)
    (hpz : planRow r gz = some pz) (hsupp : ∀ j, support r ≠ [j]) (hP : PtHyp r Xl Yl Zl)
    (s : ℕ → Bool) :
    runSteps (pointSteps a r Xl Yl Zl gx gy gz) s =
      (s, a * (Lam (lin (.row r Xl gx)) s : ℚ) * (Lam (lin (.row r Yl gy)) s : ℚ) *
        (Lam (lin (.row r Zl gz)) s : ℚ)) := by
  obtain ⟨⟨hlX, hlY, hlZ⟩, -, -, hXY, hXZ, hYZ⟩ := id hP
  have hRx := pt_R_mem Xl gx r px hpx hlX
  have hRy := pt_R_mem Yl gy r py hpy hlY
  have hRz := pt_R_mem Zl gz r pz hpz hlZ
  have hf := point_frame a r Xl Yl Zl gx gy gz px py pz hpx hpy hpz hsupp hP s
  have hx := stage_x a r Xl Yl Zl gx gy gz px py pz hpx hpy hpz hsupp hP s
  dsimp only at hf hx
  set Dx := departWith id (sidePlan Xl gx px)
    (fun b γ => evalPP 0 (some b) (a * (px.sigma : ℚ) * γ) (.row r Yl gy) (.row r Zl gz)) with hDx
  set s1 := (Shor.AF.run (opsGate Dx) s).1 with hs1
  have hy := stage_y a r Xl Yl Zl gx gy gz px py pz hpx hpy hpz hsupp hP s1
  dsimp only at hy
  set Dy := departWith id (sidePlan Yl gy py) (fun b γ => evalPP 0 (some b)
    (a * (px.sigma : ℚ) * (py.sigma : ℚ) * γ) (.reg (sidePlan Xl gx px).R false) (.row r Zl gz))
    with hDy
  set s2 := (Shor.AF.run (opsGate Dy) s1).1 with hs2
  have hz := stage_z a r Xl Yl Zl gx gy gz px py pz hpx hpy hpz hsupp hP s2
  dsimp only at hz
  set Dz := departWith id (sidePlan Zl gz pz) (fun b γ => callChild 0 (some b)
    (a * (px.sigma : ℚ) * (py.sigma : ℚ) * (pz.sigma : ℚ) * γ) (sidePlan Xl gx px).R
      (sidePlan Yl gy py).R false false) with hDz
  set s3 := (Shor.AF.run (opsGate Dz) s2).1 with hs3
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  rw [hf, hx2, hy2, hz2]
  refine Prod.ext rfl ?_
  dsimp only
  -- frame facts on the operand qubits
  have f1 : ∀ q, q ∉ Xl.flatMap Reg.qubits → s q = s1 q := fun q hq => (hx1 q (fun h => hq (hRx q h))).symm
  have f2 : ∀ q, q ∉ Yl.flatMap Reg.qubits → s1 q = s2 q := fun q hq => (hy1 q (fun h => hq (hRy q h))).symm
  have f3 : ∀ q, q ∉ Zl.flatMap Reg.qubits → s2 q = s3 q := fun q hq => (hz1 q (fun h => hq (hRz q h))).symm
  have eY1 := pt_lam_row_congr r Yl gy _ hXY s s1 f1
  have eZ1 := pt_lam_row_congr r Zl gz _ hXZ s s1 f1
  have eZ2 := pt_lam_row_congr r Zl gz _ hYZ s1 s2 f2
  have ux2 := pt_uval_congr (sidePlan Xl gx px).R _ (fun q hq hy => hXY (hRx q hq) hy) s1 s2 f2
  have ux3 := pt_uval_congr (sidePlan Xl gx px).R _ (fun q hq hz => hXZ (hRx q hq) hz) s2 s3 f3
  have uy3 := pt_uval_congr (sidePlan Yl gy py).R _ (fun q hq hz => hYZ (hRy q hq) hz) s2 s3 f3
  rw [← eY1, ← eZ2, ← eZ1, ← ux3, ← uy3, ← ux2]
  obtain ⟨-, -, -, hsx, -⟩ := pl_planRow r gx px hpx
  obtain ⟨-, -, -, hsy, -⟩ := pl_planRow r gy py hpy
  obtain ⟨-, -, -, hsz, -⟩ := pl_planRow r gz pz hpz
  have qx : (px.sigma : ℚ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hsx
  have qy : (py.sigma : ℚ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hsy
  have qz : (pz.sigma : ℚ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hsz
  push_cast
  exact point_arith a _ _ _ _ _ _ _ _ _ _ _ _ qx qy qz rfl rfl rfl

/-! ### N10 -/

theorem point_run (a : Angle) (k : ℕ) (hk : 1 ≤ k) (pt : Point) (Xl Yl Zl : List Reg)
    (gx gy gz : List Bool) (hP : PtHyp (row k pt) Xl Yl Zl) (s : ℕ → Bool) :
    runSteps (pointSteps a (row k pt) Xl Yl Zl gx gy gz) s =
      (s, a * (Lam (lin (.row (row k pt) Xl gx)) s : ℚ) * (Lam (lin (.row (row k pt) Yl gy)) s : ℚ) *
        (Lam (lin (.row (row k pt) Zl gz)) s : ℚ)) := by
  by_cases h : ∃ j, support (row k pt) = [j]
  · obtain ⟨j, hj⟩ := h
    exact single_run a _ Xl Yl Zl gx gy gz j hj s
  · push Not at h
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp (planRow_isSome k hk pt gx)
    obtain ⟨py, hpy⟩ := Option.isSome_iff_exists.mp (planRow_isSome k hk pt gy)
    obtain ⟨pz, hpz⟩ := Option.isSome_iff_exists.mp (planRow_isSome k hk pt gz)
    exact multi_run a _ Xl Yl Zl gx gy gz px py pz hpx hpy hpz h hP s

/-! ## Node value identity -/

private theorem v_limbs_succ (x : Reg) (k W : ℕ) (hk : 1 ≤ k) :
    Shor.AF.limbs x (k+1) W = x.take W :: Shor.AF.limbs (x.drop W) k W := by
  unfold Shor.AF.limbs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h1 : ¬ (0 + 1 = k + 1) := by omega
  simp only [h1, ite_false, Nat.zero_mul]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.add_right_cancel_iff]
  simp only [Reg.drop, Reg.take]
  split_ifs <;> simp [List.drop_drop, Nat.add_mul, Nat.add_comm]

private theorem v_unshift (s : ℕ → Bool) (m : ℕ) (l : List ℕ) (i : ℕ) :
    uvalAux s (m + i) l = 2 ^ m * uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [uvalAux]
  | cons a l ih =>
    simp only [uvalAux]
    have e : m + i + 1 = m + (i + 1) := by omega
    rw [e, ih (i+1), mul_add]
    split_ifs <;> simp [pow_add]

private theorem v_ucore (s : ℕ → Bool) (W : ℕ) : ∀ (k : ℕ), 1 ≤ k → ∀ (x : Reg),
    k * W ≤ x.width →
    uval x s = ∑ j ∈ Finset.range k, (2 : ℤ) ^ (j * W) * uval ((Shor.AF.limbs x k W).getD j Reg.empty) s := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x _
    simp [Shor.AF.limbs, Reg.drop]
  | succ k hk ih =>
    intro x hx
    have hxw : (k+1) * W ≤ x.qubits.length := hx
    rw [Finset.sum_range_succ']
    have hrec : ∀ j, (Shor.AF.limbs x (k+1) W).getD (j+1) Reg.empty = (Shor.AF.limbs (x.drop W) k W).getD j Reg.empty := by
      intro j; rw [v_limbs_succ x k W hk]; simp
    have h0 : (Shor.AF.limbs x (k+1) W).getD 0 Reg.empty = x.take W := by
      rw [v_limbs_succ x k W hk]; simp
    simp only [hrec, h0]
    have hdw : (x.drop W).width = x.width - W := by simp [Reg.width, Reg.drop]
    have hk1 : (k+1)*W = k*W + W := by ring
    have hW1 : W ≤ k * W + W := by omega
    have ih' := ih (x.drop W) (by rw [hdw]; show k * W ≤ x.qubits.length - W; omega)
    have e : ∀ j : ℕ, (2:ℤ) ^ ((j + 1) * W) = 2 ^ W * 2 ^ (j * W) := by
      intro j; rw [← pow_add]; congr 1; ring
    simp only [e, mul_assoc, ← Finset.mul_sum]
    rw [← ih']
    have hq : x.qubits = x.qubits.take W ++ x.qubits.drop W := (List.take_append_drop W _).symm
    have hlen : (x.qubits.take W).length = W := by simp; omega
    have hsplit : uval x s = uvalAux s 0 (x.qubits.take W) + 2 ^ W * uvalAux s 0 (x.qubits.drop W) := by
      unfold uval
      conv_lhs => rw [hq]
      have hu := v_unshift s W (x.qubits.drop W) 0
      rw [add_zero] at hu
      rw [sd_uvalAux_append, hlen, zero_add, hu]
    rw [hsplit]
    simp [uval, Reg.take, Reg.drop]
    ring

private theorem v_flags_false (k j : ℕ) : (Shor.AF.limbFlags k false).getD j false = false := by
  unfold Shor.AF.limbFlags
  rw [List.getD_eq_getElem?_getD]
  simp

/-- N11a: the Toom-Cook identity for free limb values. -/
theorem node_identity_free (T : PTPTable) (hT : T.contract = true) (W : ℕ)
    (A : Fin 3 → Fin T.k → ℤ) :
    ∑ l ∈ Finset.range T.pts.length, weight T W l *
        ∏ s : Fin 3, ((∑ j : Fin T.k, expectedRow (k := T.k) (T.pts.getD l (.int 0)) j * A s j : ℤ) : ℚ)
      = ∏ s : Fin 3, ((∑ j : Fin T.k, A s j * 2 ^ ((j : ℕ) * W) : ℤ) : ℚ) := by
  classical
  obtain ⟨hk, ⟨hlen, hnodup⟩, _⟩ := (PTPTable.contract_iff T).mp hT
  have hk0 : 0 < T.k := by omega
  have hlen' : T.pts.length = 3 * (T.k - 1) + 1 := by
    rw [hlen]; simp only [pointCount]; omega
  have hd := pairwise_distinct_of_nodup hnodup
  have key := toomCook_exact 3 T.k hk0 T.pts hlen' hd ((2 : ℚ) ^ W) (fun s => A s)
  rw [Fin.prod_univ_three] at key
  rw [Finset.sum_range]
  refine Eq.trans ?_ (key.trans ?_)
  swap
  · rw [Fin.prod_univ_three]; push_cast; simp only [pow_mul']
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw : weight T W (t : ℕ) = ToomCookMath.interpCoeff (pointRowQ T.pts.length)
      (fun i : Fin T.pts.length => T.pts.get i) ((2 : ℚ) ^ W) t := by
    simp only [weight, t.isLt, dite_eq_left]
    rfl
  rw [hw]
  have hg : T.pts.getD (t : ℕ) (.int 0) = T.pts.get t := by
    rw [List.getD_eq_getElem _ _ t.isLt]; rfl
  rw [hg]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  push_cast
  simp only [expectedRow_cast]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem vz_limbs (k W : ℕ) (hk : 1 ≤ k) (hW : 1 ≤ W) (R : Reg) (hkW : k * W ≤ R.width)
    (f : Bool) (s : ℕ → Bool) :
    Vz f R s = ∑ j ∈ Finset.range k, 2 ^ (j * W) *
      Vz ((Shor.AF.limbFlags k f).getD j false) ((Shor.AF.limbs R k W).getD j Reg.empty) s := by
  cases f
  · simp only [Vz, v_flags_false, lin_facts.1]
    exact v_ucore s W k hk R hkW
  · simp only [Vz, lin_facts.2.1]
    exact sval_limbs (ExtReg.ofReg R) k W hk hW hkW s


/-! ## N11 helpers -/

private theorem v_append (l1 l2 : List Step) (s : ℕ → Bool) :
    runSteps (l1 ++ l2) s =
      ((runSteps l2 (runSteps l1 s).1).1, (runSteps l1 s).2 + (runSteps l2 (runSteps l1 s).1).2) := by
  induction l1 generalizing s with
  | nil => simp [runSteps]
  | cons st rest ih =>
    simp only [List.cons_append, runSteps, ih]
    ext <;> simp [add_assoc]

private theorem v_flatMap (L : List ℕ) (f : ℕ → List Step) (c : ℕ → ℚ) (s : ℕ → Bool)
    (h : ∀ l ∈ L, runSteps (f l) s = (s, c l)) :
    runSteps (L.flatMap f) s = (s, (L.map c).sum) := by
  induction L with
  | nil => simp [runSteps]
  | cons l L ih =>
    rw [List.flatMap_cons, v_append, h l (by simp), ih (fun l' hl' => h l' (by simp [hl']))]
    simp

private theorem v_row_getD (k : ℕ) (pt : Point) (j : Fin k) :
    (Shor.AF.row k pt).getD j 0 = expectedRow (k := k) pt j := by
  have hj : (j : ℕ) < (Shor.AF.row k pt).length := by simp [Shor.AF.row]
  rw [List.getD_eq_getElem _ _ hj]
  simp [Shor.AF.row]

private theorem v_row_sum (k : ℕ) (pt : Point) (G : ℕ → ℤ) :
    ∑ j ∈ Finset.range (Shor.AF.row k pt).length, (Shor.AF.row k pt).getD j 0 * G j =
      ∑ j : Fin k, expectedRow (k := k) pt j * G j := by
  have hl : (Shor.AF.row k pt).length = k := by simp [Shor.AF.row]
  rw [hl, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [v_row_getD]

/-- N11: the node program restores the bits with phase `a·Vx·Vy·Vz` (Layer A). -/
theorem node_run (T : PTPTable) (hT : T.contract = true) (W : ℕ) (hW : 1 ≤ W) (a : Angle)
    (X Y Z : Reg) (fx fy fz : Bool) (hO : Operands X Y Z)
    (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width) (hZ : T.k * W ≤ Z.width) (s : ℕ → Bool) :
    runSteps (nodeSteps T W a X Y Z fx fy fz) s =
      (s, a * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ)) := by
  classical
  obtain ⟨hk, _⟩ := (PTPTable.contract_iff T).mp hT
  have hk1 : 1 ≤ T.k := by omega
  have hW' : 0 < W := hW
  obtain ⟨hOXY, hOXZ, hOYZ⟩ := hO
  obtain ⟨lx1, lx2, lx3, lx4, _⟩ := limbs_struct X T.k W hk1 hW' hX
  obtain ⟨ly1, ly2, ly3, ly4, _⟩ := limbs_struct Y T.k W hk1 hW' hY
  obtain ⟨lz1, lz2, lz3, lz4, _⟩ := limbs_struct Z T.k W hk1 hW' hZ
  set Gx : Fin T.k → ℤ := fun j =>
    Vz ((Shor.AF.limbFlags T.k fx).getD j false) ((Shor.AF.limbs X T.k W).getD j Reg.empty) s with hGx
  set Gy : Fin T.k → ℤ := fun j =>
    Vz ((Shor.AF.limbFlags T.k fy).getD j false) ((Shor.AF.limbs Y T.k W).getD j Reg.empty) s with hGy
  set Gz : Fin T.k → ℤ := fun j =>
    Vz ((Shor.AF.limbFlags T.k fz).getD j false) ((Shor.AF.limbs Z T.k W).getD j Reg.empty) s with hGz
  have hV : ∀ (R : Reg) (f : Bool) (hR : T.k * W ≤ R.width) (G : Fin T.k → ℤ)
      (hG : ∀ j : Fin T.k, G j = Vz ((Shor.AF.limbFlags T.k f).getD j false)
        ((Shor.AF.limbs R T.k W).getD j Reg.empty) s),
      Vz f R s = ∑ j : Fin T.k, G j * 2 ^ ((j : ℕ) * W) := by
    intro R f hR G hG
    rw [vz_limbs T.k W hk1 hW R hR f s, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [hG j, mul_comm]
  have hVx := hV X fx hX Gx (fun _ => rfl)
  have hVy := hV Y fy hY Gy (fun _ => rfl)
  have hVz := hV Z fz hZ Gz (fun _ => rfl)
  have key := node_identity_free T hT W ![Gx, Gy, Gz]
  rw [Fin.prod_univ_three] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  have hrowL : ∀ (L : List Reg) (g : List Bool) (pt : Point) (G : Fin T.k → ℤ)
      (hG : ∀ j : Fin T.k, G j = Vz (g.getD j false) (L.getD j Reg.empty) s),
      Lam (lin (.row (Shor.AF.row T.k pt) L g)) s = ∑ j : Fin T.k, expectedRow (k := T.k) pt j * G j := by
    intro L g pt G hG
    rw [lin_facts.2.2.1]
    have := v_row_sum T.k pt (fun j => Vz (g.getD j false) (L.getD j Reg.empty) s)
    exact this.trans (Finset.sum_congr rfl fun j _ => by rw [hG j])
  have hpt : ∀ l : ℕ, PtHyp (Shor.AF.row T.k (T.pts.getD l (.int 0)))
      (Shor.AF.limbs X T.k W) (Shor.AF.limbs Y T.k W) (Shor.AF.limbs Z T.k W) := by
    intro l
    have hl : (Shor.AF.row T.k (T.pts.getD l (.int 0))).length = T.k := by simp [Shor.AF.row]
    refine ⟨⟨by rw [hl, lx1], by rw [hl, ly1], by rw [hl, lz1]⟩, ⟨lx3, ly3, lz3⟩,
      ⟨lx4, ly4, lz4⟩, ?_, ?_, ?_⟩
    · rw [lx2, ly2]; exact hOXY
    · rw [lx2, lz2]; exact hOXZ
    · rw [ly2, lz2]; exact hOYZ
  let c : ℕ → ℚ := fun l => a * weight T W l *
      ((∑ j : Fin T.k, expectedRow (k := T.k) (T.pts.getD l (.int 0)) j * Gx j : ℤ) : ℚ) *
      ((∑ j : Fin T.k, expectedRow (k := T.k) (T.pts.getD l (.int 0)) j * Gy j : ℤ) : ℚ) *
      ((∑ j : Fin T.k, expectedRow (k := T.k) (T.pts.getD l (.int 0)) j * Gz j : ℤ) : ℚ)
  have hc : ∀ l ∈ List.range T.pts.length,
      runSteps (pointSteps (a * weight T W l) (Shor.AF.row T.k (T.pts.getD l (.int 0)))
        (Shor.AF.limbs X T.k W) (Shor.AF.limbs Y T.k W) (Shor.AF.limbs Z T.k W)
        (Shor.AF.limbFlags T.k fx) (Shor.AF.limbFlags T.k fy) (Shor.AF.limbFlags T.k fz)) s
        = (s, c l) := by
    intro l _
    rw [point_run _ T.k hk1 _ _ _ _ _ _ _ (hpt l) s,
      hrowL _ _ _ Gx (fun _ => rfl), hrowL _ _ _ Gy (fun _ => rfl),
      hrowL _ _ _ Gz (fun _ => rfl)]
  unfold nodeSteps
  simp only []
  rw [v_flatMap _ _ c s hc]
  congr 1
  have hs : (List.map c (List.range T.pts.length)).sum = ∑ l ∈ Finset.range T.pts.length, c l := by
    simp [Finset.sum, Multiset.range]
  rw [hs, hVx, hVy, hVz]
  calc ∑ l ∈ Finset.range T.pts.length, c l
      = a * ∑ l ∈ Finset.range T.pts.length, weight T W l *
          ∏ s : Fin 3, ((∑ j : Fin T.k, expectedRow (k := T.k) (T.pts.getD l (.int 0)) j *
            ![Gx, Gy, Gz] s j : ℤ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Fin.prod_univ_three]
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = _ := by
        rw [key]
        push_cast
        ring

/-! ## Well-formedness of the node steps -/

theorem disj_mono {A B A' B' : Reg} (h : Disjoint A B) (hA : ∀ q ∈ A'.qubits, q ∈ A.qubits)
    (hB : ∀ q ∈ B'.qubits, q ∈ B.qubits) : Disjoint A' B' :=
  fun _ hq hq' => h (hA _ hq) (hB _ hq')

theorem disj_symm {A B : Reg} (h : Disjoint A B) : Disjoint B A :=
  fun _ h1 h2 => h h2 h1

theorem operands_mono {X Y Z X' Y' Z' : Reg} (h : Operands X Y Z)
    (hX : ∀ q ∈ X'.qubits, q ∈ X.qubits) (hY : ∀ q ∈ Y'.qubits, q ∈ Y.qubits)
    (hZ : ∀ q ∈ Z'.qubits, q ∈ Z.qubits) : Operands X' Y' Z' :=
  ⟨disj_mono h.1 hX hY, disj_mono h.2.1 hX hZ, disj_mono h.2.2 hY hZ⟩

theorem getD_limb_sub (L : List Reg) (j : ℕ) :
    ∀ q ∈ (L.getD j Reg.empty).qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj] at hq
    exact List.mem_flatMap.2 ⟨_, List.getElem_mem hj, hq⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hq
    simp [Reg.empty] at hq

/-- Per-step invariant: well-formed, and contained in the three operands. -/
def StepGood (X Y Z : Reg) : Step → Prop
  | .op o => (Operands X Y Z → DisjOK o) ∧
      Shor.AFP3.OpInS (X.qubits ++ Y.qubits ++ Z.qubits).toFinset o
  | .child3 _ X' Y' Z' _ _ _ => (Operands X Y Z → Operands X' Y' Z') ∧
      (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Y'.qubits, q ∈ Y.qubits) ∧
      ∀ q ∈ Z'.qubits, q ∈ Z.qubits

theorem opOK_empty_good (xs : Reg) (U : Finset ℕ) (hxs : ∀ q ∈ xs.qubits, q ∈ U)
    (o : Shor.AF.Op) (h : Shor.AFP3.OpOK xs Reg.empty none o) :
    DisjOK o ∧ Shor.AFP3.OpInS U o := by
  refine ⟨?_, Shor.AFP3.opInS_of_opOK U xs Reg.empty none hxs (by simp [Reg.empty])
    (by simp) o h⟩
  cases o with
  | cnot c t => trivial
  | tof a b t => trivial
  | tap _ a b => trivial
  | ctap _ c a b => trivial
  | child _ _ R S =>
      exfalso
      have := h.2.2.2
      simp [Reg.width, Reg.empty] at this
  | cchild _ c _ R S => exact absurd h.1 (by simp)

theorem opOK_disj (xs zs : Reg) (ctrl : Option ℕ) (hd : Disjoint xs zs)
    (hc : ∀ c, ctrl = some c → c ∉ xs.qubits ∧ c ∉ zs.qubits) (o : Shor.AF.Op)
    (h : Shor.AFP3.OpOK xs zs ctrl o) : DisjOK o := by
  cases o with
  | cnot c t => trivial
  | tof a b t => trivial
  | tap _ a b => trivial
  | ctap _ c a b => trivial
  | child _ _ R S => exact disj_mono hd h.1 h.2.1
  | cchild _ c _ R S =>
      exact ⟨disj_mono hd h.2.1 h.2.2.1, fun hq => (hc c h.1).1 (h.2.1 _ hq),
        fun hq => (hc c h.1).2 (h.2.2.1 _ hq)⟩

theorem departWith_ok2 (xs : Reg) (sp : SidePlan) (onBit : ℕ → ℤ → List Shor.AF.Op)
    (Q : ℕ → Shor.AF.Op → Prop)
    (hsp : Shor.AFP3.SideOK xs.qubits sp)
    (hon : ∀ b γ, b ∈ xs.qubits → ∀ o ∈ onBit b γ, Q b o) :
    ∀ o ∈ departWith id sp onBit,
      Shor.AFP3.OpOK xs Reg.empty none o ∨ ∃ b ∈ xs.qubits, Q b o := by
  intro o ho
  have hsp' : Shor.AFP3.SideOK (xs.qubits ++ Reg.empty.qubits) sp := by
    simpa [Reg.empty] using hsp
  unfold departWith at ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 ho
    exact Or.inr ⟨_, hsp.static e he, hon _ _ (hsp.static e he) o ho⟩
  · obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
    have hA' : ∀ q ∈ ad.A, q ∈ xs.qubits ++ Reg.empty.qubits := fun q hq => by
      simpa [Reg.empty] using hA q hq
    have hB' : ∀ q ∈ ad.B, q ∈ xs.qubits ++ Reg.empty.qubits := fun q hq => by
      simpa [Reg.empty] using hB q hq
    have hq : qAt ad.A (ad.A.length - 1) ∈ xs.qubits :=
      hA _ (Shor.AFP3.qAt_mem _ _ (by omega))
    split_ifs at ho with hs
    · simp only [List.mem_append, List.mem_map] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact Or.inl (Shor.AFP3.majHalf_ok xs Reg.empty none _ _ _ hl hA' hB' hsp'.cin o' ho')
      · exact Or.inr ⟨_, hq, hon _ _ hq o ho⟩
      · exact Or.inl (Shor.AFP3.umaHalf_ok xs Reg.empty none _ _ _ hl hA' hB' hsp'.cin o' ho')
    · simp only [List.mem_append, List.mem_map, List.mem_reverse] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact Or.inl (Shor.AFP3.umaHalf_ok xs Reg.empty none _ _ _ hl hA' hB' hsp'.cin o' ho')
      · exact Or.inr ⟨_, hq, hon _ _ hq o ho⟩
      · exact Or.inl (Shor.AFP3.majHalf_ok xs Reg.empty none _ _ _ hl hA' hB' hsp'.cin o' ho')

theorem stage_good (A B C : Reg) (U : Finset ℕ)
    (hA : ∀ q ∈ A.qubits, q ∈ U) (hB : ∀ q ∈ B.qubits, q ∈ U) (hC : ∀ q ∈ C.qubits, q ∈ U)
    (sp : SidePlan) (hsp : Shor.AFP3.SideOK A.qubits sp) (onBit : ℕ → ℤ → List Shor.AF.Op)
    (hon : ∀ b γ, b ∈ A.qubits → ∀ o ∈ onBit b γ, Shor.AFP3.OpOK B C (some b) o) :
    ∀ o ∈ departWith id sp onBit,
      (Disjoint A B → Disjoint A C → Disjoint B C → DisjOK o) ∧ Shor.AFP3.OpInS U o := by
  intro o ho
  rcases departWith_ok2 A sp onBit (fun b o => Shor.AFP3.OpOK B C (some b) o) hsp hon o ho with
    h | ⟨b, hb, h⟩
  · exact ⟨fun _ _ _ => (opOK_empty_good A U hA o h).1, (opOK_empty_good A U hA o h).2⟩
  · refine ⟨fun hAB hAC hBC => opOK_disj B C (some b) hBC (fun c e => ?_) o h,
      Shor.AFP3.opInS_of_opOK U B C (some b) hB hC (fun c e => ?_) o h⟩
    · have e' := Option.some.inj e
      subst e'
      exact ⟨fun h => hAB hb h, fun h => hAC hb h⟩
    · have e' := Option.some.inj e
      subst e'
      exact hA _ hb

theorem retOps_ok (sp : SidePlan) : ∀ o ∈ retOps sp, DisjOK o := by
  intro o ho
  simp only [retOps, addNoCarry, majHalf, umaHalf, List.mem_flatMap, List.mem_reverse] at ho
  obtain ⟨ad, _, ho⟩ := ho
  split_ifs at ho <;>
  · simp only [List.mem_reverse, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.mem_range, List.not_mem_nil, or_false] at ho
    rcases ho with (⟨i, _, ho⟩ | ho) | ⟨i, _, ho⟩ <;>
    first
    | (rcases ho with rfl | rfl | rfl <;> trivial)

theorem departWith_op_eq (sp : SidePlan) (g : ℕ → ℤ → List Shor.AF.Op) :
    departWith Step.op sp (fun b γ => (g b γ).map Step.op) =
      (departWith id sp g).map Step.op := by
  simp [departWith, List.map_append, List.map_flatMap, List.map_reverse,
    apply_ite (List.map Step.op)]

theorem support_nil_of (r : List ℤ) (hr : r.length ≤ 1) (h : ∀ j, support r ≠ [j]) :
    support r = [] := by
  match r, hr with
  | [], _ => rfl
  | [x], _ =>
      by_cases hx : x = 0
      · simp [support, hx]
      · exact absurd (by simp [support, hx]) (h 0)

theorem planRow_none_of (r : List ℤ) (f : List Bool) (h : support r = []) : planRow r f = none := by
  simp [planRow, dest?, h]

/-- N12 (point): every step of a point program is good (well-formed and contained). -/
theorem pointSteps_good (a : Angle) (r : List ℤ) (X Y Z : Reg) (Xl Yl Zl : List Reg)
    (gx gy gz : List Bool)
    (hXc : ∀ q ∈ Xl.flatMap Reg.qubits, q ∈ X.qubits)
    (hYc : ∀ q ∈ Yl.flatMap Reg.qubits, q ∈ Y.qubits)
    (hZc : ∀ q ∈ Zl.flatMap Reg.qubits, q ∈ Z.qubits)
    (hS : 2 ≤ r.length → Shor.AFP3.SpecOK X (.row r Xl gx) ∧ Shor.AFP3.SpecOK Y (.row r Yl gy) ∧
      Shor.AFP3.SpecOK Z (.row r Zl gz)) :
    ∀ st ∈ pointSteps a r Xl Yl Zl gx gy gz, StepGood X Y Z st := by
  intro st hst
  unfold pointSteps at hst
  split at hst
  · rename_i j hj
    simp only [List.mem_singleton] at hst
    subst hst
    have h1 := fun q hq => hXc q (getD_limb_sub Xl j q hq)
    have h2 := fun q hq => hYc q (getD_limb_sub Yl j q hq)
    have h3 := fun q hq => hZc q (getD_limb_sub Zl j q hq)
    exact ⟨fun hO => operands_mono hO h1 h2 h3, h1, h2, h3⟩
  · rename_i hns
    have hns' : ∀ j, support r ≠ [j] := fun j hj => hns j hj
    have hlen : 2 ≤ r.length := by
      by_contra hlt
      have h0 := support_nil_of r (by omega) hns'
      simp [planRow_none_of r gx h0] at hst
    obtain ⟨hXs, hYs, hZs⟩ := hS hlen
    rcases hpx : planRow r gx with _ | px
    · simp [hpx] at hst
    rcases hpy : planRow r gy with _ | py
    · simp [hpx, hpy] at hst
    rcases hpz : planRow r gz with _ | pz
    · simp [hpx, hpy, hpz] at hst
    simp only [hpx, hpy, hpz, departWith_op_eq] at hst
    have hspx : Shor.AFP3.SideOK X.qubits (sidePlan Xl gx px) :=
      Shor.AFP3.sidePlan_ok X.qubits Xl gx r px hpx hXs.1 hXs.2.1
        (fun R hR => (hXs.2.2.1 R hR).1) hXs.2.2.2
    have hspy : Shor.AFP3.SideOK Y.qubits (sidePlan Yl gy py) :=
      Shor.AFP3.sidePlan_ok Y.qubits Yl gy r py hpy hYs.1 hYs.2.1
        (fun R hR => (hYs.2.2.1 R hR).1) hYs.2.2.2
    have hspz : Shor.AFP3.SideOK Z.qubits (sidePlan Zl gz pz) :=
      Shor.AFP3.sidePlan_ok Z.qubits Zl gz r pz hpz hZs.1 hZs.2.1
        (fun R hR => (hZs.2.2.1 R hR).1) hZs.2.2.2
    have hwx := Shor.AFP3.sidePlan_R_width X Xl gx r px hpx hXs.1 (fun R hR => (hXs.2.2.1 R hR).2)
    have hwy := Shor.AFP3.sidePlan_R_width Y Yl gy r py hpy hYs.1 (fun R hR => (hYs.2.2.1 R hR).2)
    have hRx : Shor.AFP3.SpecOK X (.reg (sidePlan Xl gx px).R false) := ⟨hspx.R, hwx⟩
    set U : Finset ℕ := (X.qubits ++ Y.qubits ++ Z.qubits).toFinset with hU
    have hUX : ∀ q ∈ X.qubits, q ∈ U := fun q hq => by simp [hU, hq]
    have hUY : ∀ q ∈ Y.qubits, q ∈ U := fun q hq => by simp [hU, hq]
    have hUZ : ∀ q ∈ Z.qubits, q ∈ U := fun q hq => by simp [hU, hq]
    have hx := stage_good X Y Z U hUX hUY hUZ _ hspx
      (fun b γ => evalPP 0 (some b) (a * (px.sigma : ℚ) * γ) (.row r Yl gy) (.row r Zl gz))
      (fun b γ hb => Shor.AFP3.evalPP_ok Y Z (some b) 0 _ _ _ hYs hZs)
    have hy := stage_good Y X Z U hUY hUX hUZ _ hspy
      (fun b γ => evalPP 0 (some b) (a * (px.sigma : ℚ) * (py.sigma : ℚ) * γ)
        (.reg (sidePlan Xl gx px).R false) (.row r Zl gz))
      (fun b γ hb => Shor.AFP3.evalPP_ok X Z (some b) 0 _ _ _ hRx hZs)
    have hz := stage_good Z X Y U hUZ hUX hUY _ hspz
      (fun b γ => callChild 0 (some b) (a * (px.sigma : ℚ) * (py.sigma : ℚ) * (pz.sigma : ℚ) * γ)
        (sidePlan Xl gx px).R (sidePlan Yl gy py).R false false)
      (fun b γ hb => Shor.AFP3.callChild_ok X Y (some b) 0 _ _ _ false false hspx.R hspy.R hwx hwy)
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hst
    rcases hst with ((((⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩) | ⟨o, ho, rfl⟩) | rfl) | ⟨o, ho, rfl⟩)
    · exact ⟨fun hO => (hx o ho).1 hO.1 hO.2.1 hO.2.2, (hx o ho).2⟩
    · exact ⟨fun hO => (hy o ho).1 (disj_symm hO.1) hO.2.2 hO.2.1, (hy o ho).2⟩
    · exact ⟨fun hO => (hz o ho).1 (disj_symm hO.2.1) (disj_symm hO.2.2) hO.1, (hz o ho).2⟩
    · exact ⟨fun hO => operands_mono hO hspx.R hspy.R hspz.R, hspx.R, hspy.R, hspz.R⟩
    · rcases ho with (ho | ho) | ho
      · have := opOK_empty_good Z U hUZ o
          (Shor.AFP3.retOps_ok Z Reg.empty none _ (by simpa [Reg.empty] using hspz) o ho)
        exact ⟨fun _ => this.1, this.2⟩
      · have := opOK_empty_good Y U hUY o
          (Shor.AFP3.retOps_ok Y Reg.empty none _ (by simpa [Reg.empty] using hspy) o ho)
        exact ⟨fun _ => this.1, this.2⟩
      · have := opOK_empty_good X U hUX o
          (Shor.AFP3.retOps_ok X Reg.empty none _ (by simpa [Reg.empty] using hspx) o ho)
        exact ⟨fun _ => this.1, this.2⟩

/-- Limb specs for a table's limbs. -/
theorem specOK_limbs (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (R : Reg) (hR : k * W ≤ R.width)
    (r : List ℤ) (hr : r.length = k) (f : List Bool) :
    Shor.AFP3.SpecOK R (.row r (Shor.AF.limbs R k W) f) := by
  have hs := Shor.AF.limbs_struct R k W (by omega) (by omega) hR
  refine ⟨by rw [hr, hs.1], hs.2.2.1, fun S hS => ?_, fun q hq => ?_⟩
  · exact ⟨hs.2.2.2.1 S hS, (Shor.AFP3.limbs_ok R k W hk hW hR S hS).2⟩
  · rw [hs.2.1] at hq; exact hq

theorem limbs_sub (k W : ℕ) (hW : 1 ≤ W) (R : Reg) (hR : k * W ≤ R.width) :
    ∀ q ∈ (Shor.AF.limbs R k W).flatMap Reg.qubits, q ∈ R.qubits := by
  intro q hq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Shor.AF.limbs] at hq
  · have hs := Shor.AF.limbs_struct R k W hk (by omega) hR
    rw [hs.2.1] at hq; exact hq

/-- N12 + N20 (steps part): every step of the node program is good. -/
theorem nodeSteps_good (T : PTPTable) (W : ℕ) (hW : 1 ≤ W) (a : Angle) (X Y Z : Reg)
    (fx fy fz : Bool) (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width)
    (hZ : T.k * W ≤ Z.width) :
    ∀ st ∈ nodeSteps T W a X Y Z fx fy fz, StepGood X Y Z st := by
  intro st hst
  unfold nodeSteps at hst
  simp only [List.mem_flatMap, List.mem_range] at hst
  obtain ⟨l, _, hst⟩ := hst
  have hrow : (Shor.AF.row T.k (T.pts.getD l (.int 0))).length = T.k := by simp [Shor.AF.row]
  refine pointSteps_good _ _ X Y Z _ _ _ _ _ _ (limbs_sub T.k W hW X hX)
    (limbs_sub T.k W hW Y hY) (limbs_sub T.k W hW Z hZ) (fun h2 => ?_) st hst
  rw [hrow] at h2
  exact ⟨specOK_limbs T.k W h2 hW X hX _ hrow _, specOK_limbs T.k W h2 hW Y hY _ hrow _,
    specOK_limbs T.k W h2 hW Z hZ _ hrow _⟩

theorem steps_ok (T : PTPTable) (W : ℕ) (hW : 1 ≤ W) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hO : Operands X Y Z) (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width)
    (hZ : T.k * W ≤ Z.width) :
    ∀ st ∈ nodeSteps T W a X Y Z fx fy fz, StepOK st := by
  intro st hst
  have := nodeSteps_good T W hW a X Y Z fx fy fz hX hY hZ st hst
  cases st with
  | op o => exact this.1 hO
  | child3 _ X' Y' Z' _ _ _ => exact this.1 hO

/-! ## Transport and main induction -/

theorem Vz_bits {B : Type*} [RegEncoding B] (f : Bool) (R : Reg) (b : B) :
    Vz f R (fun q => RegEncoding.bit q b) = valf f R b := by
  cases f
  · simp [Vz, valf, Shor.AF.lin_facts.1, Shor.AF.uval_bits_eq_toNat]
  · simp [Vz, valf, Shor.AF.lin_facts.2.1, Shor.AF.sval_bits_eq_extToInt]

theorem fresh_ofReg {B : Type*} [RegEncoding B] (R : Reg) (b : B) :
    ExtReg.FreshFor (ExtReg.ofReg R) (ExtReg.ofReg R).capacity b := by
  unfold ExtReg.FreshFor FreshZero
  have h := RegEncoding.toNat_lt_ASize ((ExtReg.ofReg R).newBits (ExtReg.ofReg R).capacity) b
  have hw : regSize ((ExtReg.ofReg R).newBits (ExtReg.ofReg R).capacity) = 0 := by
    simp [regSize, Reg.width, ExtReg.newBits, ExtReg.ofReg, Reg.empty, Reg.take]
  simp only [ASize, hw] at h
  omega

theorem ofReg_owned (R : Reg) : (ExtReg.ofReg R).ownedQubits = R.qubits := by
  simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty]

/-- N13: a `DisjOK` op lowers (at need `0`, admissible policy) to its gate, on kets. -/
theorem opLow_eval (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) (hL : L.need = fun _ _ => (0, 0))
    (hA : L.policy.Admissible) (o : Shor.AF.Op) (ho : DisjOK o) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (opLow L o) (qs.ket b) = qs.eval o.gate (qs.ket b) := by
  have hws : ∀ X Z : Reg, Disjoint X Z → L.WorkspaceOK (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
    intro X Z h
    refine ⟨?_, ?_, ?_⟩
    · unfold ExtReg.OwnedDisjoint
      rw [ofReg_owned, ofReg_owned]
      exact h
    · simp [hL]
    · simp [hL]
  have hcl : ∀ X Z : Reg, RecursiveWorkspaceCleanState qs (ExtReg.ofReg X) (ExtReg.ofReg Z)
      (qs.ket b) := fun X Z =>
    CleanClosure.ket b ⟨fresh_ofReg X b, fresh_ofReg Z b⟩
  cases o with
  | cnot c t => exact LowerGateClass.evalL_CNOT (qs := qs) c t _
  | tof a c t => exact LowerGateClass.evalL_Toffoli (qs := qs) a c t _
  | tap θ a c => exact LowerGateClass.evalL_naive_signedPhaseProd (qs := qs) θ _ _ _
  | ctap θ k a c => exact LowerGateClass.evalL_naive_csignedPhaseProd (qs := qs) k θ _ _ _
  | child l θ X Z =>
    exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs L hA θ _ _ _ (hws X Z ho) (hcl X Z)
  | cchild l c θ X Z =>
    obtain ⟨hd, hcX, hcZ⟩ := ho
    refine PhaseProductLowerer.lowerCSignedPhaseProd_correct qs L hA c θ _ _ _ ⟨hws X Z hd, ?_⟩
      (hcl X Z)
    unfold ExtReg.CtrlDisjoint
    rw [ofReg_owned, ofReg_owned]
    exact ⟨hcX, hcZ⟩

/-- N14: transport of a well-formed step list on kets (bits follow `runSteps`, phase is its
phase), given the exact ket action of the child lowering. -/
theorem steps_transport (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) (hL : L.need = fun _ _ => (0, 0))
    (hA : L.policy.Admissible)
    (ch : Angle → Reg → Reg → Reg → Bool → Bool → Bool → LowGate) (steps : List Step)
    (hok : ∀ st ∈ steps, StepOK st)
    (hch : ∀ θ X Y Z fx fy fz, Step.child3 θ X Y Z fx fy fz ∈ steps → ∀ b : qs.Basis,
      LowerGateClass.evalL (qs := qs) (ch θ X Y Z fx fy fz) (qs.ket b) =
        Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I *
          (((valf fx X b : ℤ) : ℂ) * ((valf fy Y b : ℤ) : ℂ) * ((valf fz Z b : ℤ) : ℂ))) • qs.ket b)
    (b : qs.Basis) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (runSteps steps (fun q => RegEncoding.bit q b)).1 q) ∧
      LowerGateClass.evalL (qs := qs)
        (LowGate.sequence (steps.map fun
          | .op o => opLow L o
          | .child3 θ X Y Z gx gy gz => ch θ X Y Z gx gy gz)) (qs.ket b) =
        Complex.exp (((Angle.toReal (runSteps steps (fun q => RegEncoding.bit q b)).2 : ℝ) : ℂ) *
          Complex.I) • qs.ket b' := by
  induction steps generalizing b with
  | nil =>
    refine ⟨b, fun q => rfl, ?_⟩
    simp [runSteps, LowGate.sequence, LowerGateClass.evalL_id]
  | cons st rest ih =>
    have hok' : ∀ st' ∈ rest, StepOK st' := fun st' h => hok st' (List.mem_cons_of_mem _ h)
    have hch' : ∀ θ X Y Z fx fy fz, Step.child3 θ X Y Z fx fy fz ∈ rest → ∀ b : qs.Basis,
      LowerGateClass.evalL (qs := qs) (ch θ X Y Z fx fy fz) (qs.ket b) =
        Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I *
          (((valf fx X b : ℤ) : ℂ) * ((valf fy Y b : ℤ) : ℂ) * ((valf fz Z b : ℤ) : ℂ))) • qs.ket b :=
      fun θ X Y Z fx fy fz h => hch θ X Y Z fx fy fz (List.mem_cons_of_mem _ h)
    cases st with
    | op o =>
      have hF : Frag o.gate := by cases o <;> simp [Shor.AF.Op.gate, Frag]
      obtain ⟨b1, hb1, he1⟩ := Shor.AF.eval_frag_ket (qs := qs) o.gate hF b
      obtain ⟨b2, hb2, he2⟩ := ih hok' hch' b1
      have e : (fun q => RegEncoding.bit q b1) =
          (Shor.AF.run o.gate (fun q => RegEncoding.bit q b)).1 := funext hb1
      rw [e] at he2 hb2
      refine ⟨b2, ?_, ?_⟩
      · intro q
        have := hb2 q
        simpa [runSteps, runStep] using this
      · simp only [List.map_cons, LowGate.sequence]
        rw [LowerGateClass.evalL_seq, opLow_eval qs L hL hA o (hok _ (List.mem_cons_self ..)) b,
          he1, LowerGateClass.evalL_smul, he2, smul_smul, ← Complex.exp_add]
        simp only [runSteps, runStep, Angle.toReal_add]
        congr 2
        push_cast
        ring
    | child3 θ X Y Z fx fy fz =>
      obtain ⟨b2, hb2, he2⟩ := ih hok' hch' b
      refine ⟨b2, ?_, ?_⟩
      · intro q
        simpa [runSteps, runStep] using hb2 q
      · simp only [List.map_cons, LowGate.sequence]
        rw [LowerGateClass.evalL_seq,
          hch θ X Y Z fx fy fz (List.mem_cons_self ..) b, LowerGateClass.evalL_smul]
        simp only [runSteps, runStep, Vz_bits, Angle.toReal_add, Angle.toReal_mul_rat]
        rw [he2, smul_smul, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-! ## Main induction -/

/-- N15: the three leaf cases of `lowerFuel` (fuel `0`, no table, limb width `< 1`). -/
theorem lowerFuel_leaf_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (Pt : PTPPolicy) (L : PhaseProductLowerer) (fuel : ℕ) (a : Angle) (X Y Z : Reg)
    (fx fy fz : Bool) (hO : Operands X Y Z)
    (hcase : fuel = 0 ∨ Pt.choose (max X.width (max Y.width Z.width)) = none ∨
      ∃ T, Pt.choose (max X.width (max Y.width Z.width)) = some T ∧
        limbWidth3 ![X.width, Y.width, Z.width] T.k < 1)
    (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (lowerFuel Pt L fuel a X Y Z fx fy fz) (qs.ket b) =
      Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
        (((valf fx X b : ℤ) : ℂ) * ((valf fy Y b : ℤ) : ℂ) * ((valf fz Z b : ℤ) : ℂ))) • qs.ket b := by
  have hl : lowerFuel Pt L fuel a X Y Z fx fy fz = leaf a X Y Z fx fy fz := by
    rcases hcase with h | h | ⟨T, hT, hW⟩
    · subst h; rfl
    · cases fuel <;> simp [lowerFuel, h]
    · cases fuel <;> simp [lowerFuel, hT, hW]
  rw [hl]
  exact leaf_ket qs a X Y Z hO fx fy fz b

/-- N16: `lowerFuel` is exact on every ket at every fuel, for arbitrary flags. -/
theorem lowerFuel_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Pt : PTPPolicy) (hPt : Pt.check = true) (L : PhaseProductLowerer)
    (hL : L.need = fun _ _ => (0, 0)) (hA : L.policy.Admissible) :
    ∀ (fuel : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool), Operands X Y Z → ∀ b : qs.Basis,
      LowerGateClass.evalL (qs := qs) (lowerFuel Pt L fuel a X Y Z fx fy fz) (qs.ket b) =
        Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
          (((valf fx X b : ℤ) : ℂ) * ((valf fy Y b : ℤ) : ℂ) * ((valf fz Z b : ℤ) : ℂ))) •
          qs.ket b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a X Y Z fx fy fz hO b
    exact lowerFuel_leaf_ket qs Pt L 0 a X Y Z fx fy fz hO (Or.inl rfl) b
  | succ fuel ih =>
    intro a X Y Z fx fy fz hO b
    by_cases hnone : Pt.choose (max X.width (max Y.width Z.width)) = none
    · exact lowerFuel_leaf_ket qs Pt L (fuel + 1) a X Y Z fx fy fz hO (Or.inr (Or.inl hnone)) b
    obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hnone
    by_cases hW : limbWidth3 ![X.width, Y.width, Z.width] T.k < 1
    · exact lowerFuel_leaf_ket qs Pt L (fuel + 1) a X Y Z fx fy fz hO
        (Or.inr (Or.inr ⟨T, hT, hW⟩)) b
    have hlow : lowerFuel Pt L (fuel + 1) a X Y Z fx fy fz =
        LowGate.sequence ((nodeSteps T (limbWidth3 ![X.width, Y.width, Z.width] T.k) a X Y Z fx fy fz).map
          fun
          | .op o => opLow L o
          | .child3 θ X' Y' Z' gx gy gz => lowerFuel Pt L fuel θ X' Y' Z' gx gy gz) := by
      simp only [lowerFuel, hT]
      rw [ite_eq_right_of_eq_false _ _ (by simpa using hW)]
      rfl
    obtain ⟨bd, hbd, hbT⟩ := PTPPolicy.choose_mem hT
    have hcon : T.contract = true := hbT ▸ PTPPolicy.check_tables hPt bd hbd
    obtain ⟨hk2, -⟩ := (PTPTable.contract_iff T).mp hcon
    generalize hWdef : limbWidth3 ![X.width, Y.width, Z.width] T.k = W at hlow hW
    have hW1 : 1 ≤ W := by omega
    have hXw : T.k * W ≤ X.width := by
      have : W ≤ X.width / T.k := hWdef ▸ min_le_left _ _
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
    have hYw : T.k * W ≤ Y.width := by
      have : W ≤ Y.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_left _ _)
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
    have hZw : T.k * W ≤ Z.width := by
      have : W ≤ Z.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_right _ _)
      exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
    have hrun := node_run T hcon W hW1 a X Y Z fx fy fz hO hXw hYw hZw
      (fun q => RegEncoding.bit q b)
    have hok := steps_ok T W hW1 a X Y Z fx fy fz hO hXw hYw hZw
    obtain ⟨b', hb', he⟩ := steps_transport qs L hL hA
      (fun θ X' Y' Z' gx gy gz => lowerFuel Pt L fuel θ X' Y' Z' gx gy gz)
      (nodeSteps T W a X Y Z fx fy fz) hok
      (fun θ X' Y' Z' gx gy gz hmem b => ih θ X' Y' Z' gx gy gz (hok _ hmem) b) b
    rw [hrun] at hb' he
    have hbb : b' = b := RegEncoding.basis_ext _ _ (fun q => by rw [hb' q])
    subst hbb
    rw [hlow, he]
    simp only [Vz_bits, Angle.toReal_mul_rat]
    congr 2
    push_cast
    ring

theorem ptpKet (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Pt : PTPPolicy) (hPt : Pt.check = true) (L : PhaseProductLowerer)
    (hL : L.need = fun _ _ => (0, 0)) (hA : L.policy.Admissible)
    (X Y Z : Reg) (hO : Operands X Y Z) (φ : Angle) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (lower Pt L φ X Y Z) (qs.ket b) =
      ptpEigenphase φ (regs3 X Y Z) b • qs.ket b := by
  unfold lower
  rw [lowerFuel_ket qs Pt hPt L hL hA _ φ X Y Z true true true hO b]
  simp [ptpEigenphase, regs3, valf]

theorem ptpCorrect (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Pt : PTPPolicy) (L : PhaseProductLowerer) :
    LowerCorrectStmt qs Pt L := by
  intro hPt hL hA X Y Z hO φ U ψ
  have e0 : LowerGateClass.evalL (qs := qs) (lower Pt L φ X Y Z) 0 = 0 := by
    simp
  have u0 : U.op 0 = 0 := by
    have := U.op_smul 0 (0 : qs.State)
    simpa using this
  refine QSemantics.state_induction
    (fun ψ => LowerGateClass.evalL (qs := qs) (lower Pt L φ X Y Z) ψ = U.op ψ) ?_ ?_ ?_ ?_ ψ
  · rw [e0, u0]
  · intro ψ χ h1 h2
    rw [LowerGateClass.evalL_add, U.op_add, h1, h2]
  · intro a ψ h1
    rw [LowerGateClass.evalL_smul, U.op_smul, h1]
  · intro b
    rw [ptpKet qs Pt hPt L hL hA X Y Z hO φ b, U.op_ket]

/-! ## Qubits -/

theorem used_sequence (S : Finset ℕ) : ∀ l : List LowGate,
    (∀ g ∈ l, LowGate.usedQubits g ⊆ S) → LowGate.usedQubits (LowGate.sequence l) ⊆ S
  | [], _ => by simp [LowGate.sequence, LowGate.usedQubits]
  | g :: gs, h => by
      simp only [LowGate.sequence, LowGate.usedQubits]
      exact Finset.union_subset (h g (by simp))
        (used_sequence S gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')))

theorem used_CPhase (S : Finset ℕ) (c t : ℕ) (θ : Angle) (hc : c ∈ S) (ht : t ∈ S) :
    LowGate.usedQubits (LowGate.CPhase c t θ) ⊆ S := by
  unfold LowGate.CPhase
  split_ifs <;> simp [LowGate.usedQubits, Finset.insert_subset_iff, hc, ht]

/-- N19: the leaf touches only the three operands. -/
theorem qubits_leaf (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    LowGate.usedQubits (leaf a X Y Z fx fy fz) ⊆ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset := by
  have hx : ∀ i, i < X.width → qAt X.qubits i ∈ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset :=
    fun i hi => by
      simp only [List.mem_toFinset, List.mem_append]
      exact Or.inl (Or.inl (Shor.AFP3.qAt_mem _ _ hi))
  have hy : ∀ i, i < Y.width → qAt Y.qubits i ∈ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset :=
    fun i hi => by
      simp only [List.mem_toFinset, List.mem_append]
      exact Or.inl (Or.inr (Shor.AFP3.qAt_mem _ _ hi))
  have hz : ∀ i, i < Z.width → qAt Z.qubits i ∈ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset :=
    fun i hi => by
      simp only [List.mem_toFinset, List.mem_append]
      exact Or.inr (Shor.AFP3.qAt_mem _ _ hi)
  unfold leaf
  apply used_sequence
  intro g hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_singleton] at hg
  rcases hg with (⟨i, hi, j, hj, hg⟩ | ⟨i, hi, d, hd, rfl⟩) | ⟨j, hj, d, hd, rfl⟩
  · rcases hg with (rfl | ⟨d, hd, rfl⟩) | rfl
    · simp only [LowGate.usedQubits]
      exact Finset.insert_subset_iff.2 ⟨hx i hi, Finset.singleton_subset_iff.2 (hy j hj)⟩
    · exact used_CPhase _ _ _ _ (hy j hj) (hz d hd)
    · simp only [LowGate.usedQubits]
      exact Finset.insert_subset_iff.2 ⟨hx i hi, Finset.singleton_subset_iff.2 (hy j hj)⟩
  · exact used_CPhase _ _ _ _ (hx i hi) (hz d hd)
  · exact used_CPhase _ _ _ _ (hy j hj) (hz d hd)

theorem opLow_used (L : PhaseProductLowerer)
    (hL1 : ∀ (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerSignedPhaseProd θ x z) ⊆
        (x.active.qubits ++ z.active.qubits).toFinset)
    (hL2 : ∀ (c : ℕ) (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerCSignedPhaseProd c θ x z) ⊆
        (c :: (x.active.qubits ++ z.active.qubits)).toFinset)
    (S : Finset ℕ) (o : Shor.AF.Op) (h : Shor.AFP3.OpInS S o) :
    LowGate.usedQubits (opLow L o) ⊆ S := by
  have hb : ∀ q, q ∈ S → regQubitSet (Shor.AF.bitReg q).active ⊆ S := fun q hq =>
    (Shor.AFP3.regQubitSet_subset_iff S _).2 (by
      intro p hp
      simp [Shor.AF.bitReg, ExtReg.ofReg, Reg.singleton] at hp
      subst hp; exact hq)
  cases o with
  | cnot c t =>
      simp only [Shor.AFP3.OpInS] at h
      simp [opLow, LowGate.usedQubits, Finset.insert_subset_iff, h.1, h.2]
  | tof a b t =>
      simp only [Shor.AFP3.OpInS] at h
      simp [opLow, LowGate.usedQubits, Finset.insert_subset_iff, h.1, h.2.1, h.2.2]
  | tap θ a b =>
      simp only [Shor.AFP3.OpInS] at h
      exact Shor.AFP3.used_of_touchIn S _ (QubitCount.touchIn_naive θ (hb a h.1) (hb b h.2))
  | ctap θ c a b =>
      simp only [Shor.AFP3.OpInS] at h
      exact Shor.AFP3.used_of_touchIn S _
        (QubitCount.touchIn_cnaive θ h.1 (hb a h.2.1) (hb b h.2.2))
  | child l θ R Z =>
      refine (hL1 θ (ExtReg.ofReg R) (ExtReg.ofReg Z)).trans ?_
      intro p hp
      simp only [List.mem_toFinset, List.mem_append] at hp
      rcases hp with hp | hp
      · exact h.1 p hp
      · exact h.2 p hp
  | cchild l c θ R Z =>
      refine (hL2 c θ (ExtReg.ofReg R) (ExtReg.ofReg Z)).trans ?_
      intro p hp
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact h.1
      · exact h.2.1 p hp
      · exact h.2.2 p hp

/-- N20: every step of the node program stays inside the operands (any table, `W ≥ 1`). -/
theorem qubits_node (L : PhaseProductLowerer)
    (hL1 : ∀ (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerSignedPhaseProd θ x z) ⊆
        (x.active.qubits ++ z.active.qubits).toFinset)
    (hL2 : ∀ (c : ℕ) (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerCSignedPhaseProd c θ x z) ⊆
        (c :: (x.active.qubits ++ z.active.qubits)).toFinset)
    (T : PTPTable) (W : ℕ) (hW : 1 ≤ W) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width) (hZ : T.k * W ≤ Z.width) :
    ∀ st ∈ nodeSteps T W a X Y Z fx fy fz,
      (match st with
        | .op o => LowGate.usedQubits (opLow L o) ⊆ (X.qubits ++ Y.qubits ++ Z.qubits).toFinset
        | .child3 _ X' Y' Z' _ _ _ =>
            (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Y'.qubits, q ∈ Y.qubits) ∧
              ∀ q ∈ Z'.qubits, q ∈ Z.qubits) := by
  intro st hst
  have := nodeSteps_good T W hW a X Y Z fx fy fz hX hY hZ st hst
  cases st with
  | op o => exact opLow_used L hL1 hL2 _ o this.2
  | child3 _ X' Y' Z' _ _ _ => exact this.2

/-- N21: `lowerFuel` touches only the three operands, at every fuel. -/
theorem lowerFuel_qubits (Pt : PTPPolicy) (L : PhaseProductLowerer)
    (hL1 : ∀ (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerSignedPhaseProd θ x z) ⊆
        (x.active.qubits ++ z.active.qubits).toFinset)
    (hL2 : ∀ (c : ℕ) (θ : Angle) (x z : ExtReg),
      LowGate.usedQubits (L.lowerCSignedPhaseProd c θ x z) ⊆
        (c :: (x.active.qubits ++ z.active.qubits)).toFinset) :
    ∀ (fuel : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool),
      LowGate.usedQubits (lowerFuel Pt L fuel a X Y Z fx fy fz) ⊆
        (X.qubits ++ Y.qubits ++ Z.qubits).toFinset := by
  intro fuel
  induction fuel with
  | zero => intro a X Y Z fx fy fz; exact qubits_leaf a X Y Z fx fy fz
  | succ n ih =>
    intro a X Y Z fx fy fz
    rw [lowerFuel]
    split
    · exact qubits_leaf a X Y Z fx fy fz
    · rename_i T hT
      dsimp only
      split
      · exact qubits_leaf a X Y Z fx fy fz
      · rename_i hW
        have hW' : 1 ≤ limbWidth3 ![X.width, Y.width, Z.width] T.k := by omega
        have hk : ∀ m, limbWidth3 ![X.width, Y.width, Z.width] T.k ≤ m / T.k → 
            T.k * limbWidth3 ![X.width, Y.width, Z.width] T.k ≤ m := fun m hm =>
          (Nat.mul_le_mul_left _ hm).trans (Nat.mul_div_le m T.k)
        have hX := hk X.width (by simp [limbWidth3])
        have hY := hk Y.width (by simp [limbWidth3])
        have hZ := hk Z.width (by simp [limbWidth3])
        apply used_sequence
        intro g hg
        obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hg
        have h := qubits_node L hL1 hL2 T _ hW' a X Y Z fx fy fz hX hY hZ st hst
        cases st with
        | op o => exact h
        | child3 θ X' Y' Z' gx gy gz =>
            refine (ih θ X' Y' Z' gx gy gz).trans ?_
            intro p hp
            simp only [List.mem_toFinset, List.mem_append] at hp ⊢
            rcases hp with (hp | hp) | hp
            · exact Or.inl (Or.inl (h.1 p hp))
            · exact Or.inl (Or.inr (h.2.1 p hp))
            · exact Or.inr (h.2.2 p hp)

/-- thm:ptpQubits (from N21 at fuel `|X|+|Y|+|Z|+1`). -/
theorem ptpQubits (Pt : PTPPolicy) (L : PhaseProductLowerer) : QubitsStmt Pt L :=
  fun hL1 hL2 φ X Y Z => lowerFuel_qubits Pt L hL1 hL2 _ φ X Y Z true true true

/-! ## Corollary at the ancilla-free phase-product lowerer -/

/-- N22 / cor:shaved, ket form: thm:ptpKet at `L := ofPolicyShaved P`. -/
theorem shaved_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible)
    (Pt : PTPPolicy) (hPt : Pt.check = true)
    (X Y Z : Reg) (hO : Operands X Y Z) (φ : Angle) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z)
        (qs.ket b) = ptpEigenphase φ (regs3 X Y Z) b • qs.ket b :=
  ptpKet qs Pt hPt (PhaseProductLowerer.ofPolicyShaved P) rfl hP X Y Z hO φ b

/-- N22 / cor:shaved, qubit form (no hypotheses). -/
theorem shaved_qubits (P : ShorLoweringPolicy) (Pt : PTPPolicy) (φ : Angle) (X Y Z : Reg) :
    LowGate.usedQubits (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z) ⊆
      (X.qubits ++ Y.qubits ++ Z.qubits).toFinset := by
  refine ptpQubits Pt (PhaseProductLowerer.ofPolicyShaved P) ?_ ?_ φ X Y Z
  · intro θ x z p hp
    exact (Shor.AFP3.n7_shape P θ x z _ _ rfl).2.2.2 ((x.active.qubits ++ z.active.qubits).toFinset)
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq]))
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq])) p hp
  · intro c θ x z p hp
    exact (Shor.AFP3.n7_cshape P c θ x z _ _ rfl).2.2.2 ((c :: (x.active.qubits ++ z.active.qubits)).toFinset)
      (by simp)
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq]))
      ((Shor.AFP3.regQubitSet_subset_iff _ _).2 (fun q hq => by simp [hq])) p hp

/-- N22 / cor:shaved, count: at most `3n` qubits for `n`-bit operands. -/
theorem shaved_card (P : ShorLoweringPolicy) (Pt : PTPPolicy) (φ : Angle) (X Y Z : Reg) :
    (LowGate.usedQubits (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z)).card ≤
      X.width + Y.width + Z.width := by
  refine (Finset.card_le_card (shaved_qubits P Pt φ X Y Z)).trans
    ((List.toFinset_card_le _).trans ?_)
  simp [Reg.width]; omega

/-! ## Non-vacuity (lem:nv, N23) -/

theorem nv_check : PolicySubmission.Policies.AfPtp2048.policy.check = true :=
  PolicySubmission.Policies.AfPtp2048.check

theorem nv_choose : PolicySubmission.Policies.AfPtp2048.policy.choose 2048 =
    some PolicySubmission.Policies.AfPtp2048.tbl0 := by
  rfl

theorem nv_limb :
    1 ≤ limbWidth3 ![2048, 2048, 2048] PolicySubmission.Policies.AfPtp2048.tbl0.k := by
  decide +kernel

theorem nv_operands : Operands (Reg.interval 0 8) (Reg.interval 8 8) (Reg.interval 16 8) := by
  unfold Operands
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold Shor.Disjoint
    intro x h1 h2
    simp [Reg.interval] at h1 h2
    omega

end AF
end PTP
end Shor

/-! ## Reference-name aliases (P-AF6 `_judge/Reference.lean`) -/

namespace Shor
namespace PTP
namespace AF

/-- `thm:ptpKet`. -/
theorem lower_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (Pt : PTPPolicy) (L : PhaseProductLowerer) (hPt : Pt.check = true)
    (hL : L.need = fun _ _ => (0, 0)) (hLP : L.policy.Admissible)
    (X Y Z : Reg) (hops : Operands X Y Z) (φ : Angle) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (lower Pt L φ X Y Z) (qs.ket b) =
      ptpEigenphase φ (regs3 X Y Z) b • qs.ket b :=
  ptpKet qs Pt hPt L hL hLP X Y Z hops φ b

/-- `thm:ptpCorrect`. -/
theorem lowerCorrect (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (Pt : PTPPolicy) (L : PhaseProductLowerer) : LowerCorrectStmt qs Pt L :=
  ptpCorrect qs Pt L

/-- `thm:ptpQubits`. -/
theorem qubits (Pt : PTPPolicy) (L : PhaseProductLowerer) : QubitsStmt Pt L := ptpQubits Pt L

/-- `cor:shaved` (ket). -/
theorem lower_ket_shaved (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (Pt : PTPPolicy) (P : ShorLoweringPolicy) (hPt : Pt.check = true)
    (hP : P.Admissible) (X Y Z : Reg) (hops : Operands X Y Z) (φ : Angle) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z) (qs.ket b) =
      ptpEigenphase φ (regs3 X Y Z) b • qs.ket b :=
  shaved_ket qs P hP Pt hPt X Y Z hops φ b

/-- `cor:qubits3n`. -/
theorem qubits3n_shaved (Pt : PTPPolicy) (P : ShorLoweringPolicy) (φ : Angle) (X Y Z : Reg) :
    LowGate.usedQubits (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z) ⊆
        (X.qubits ++ Y.qubits ++ Z.qubits).toFinset ∧
      (LowGate.usedQubits (lower Pt (PhaseProductLowerer.ofPolicyShaved P) φ X Y Z)).card ≤
        X.width + Y.width + Z.width :=
  ⟨shaved_qubits P Pt φ X Y Z, shaved_card P Pt φ X Y Z⟩

/-- `lem:nv`. -/
theorem ptp_nonvacuous :
    PolicySubmission.Policies.AfPtp2048.policy.check = true ∧
    PolicySubmission.Policies.AfPtp2048.policy.choose 2048 = some PolicySubmission.Policies.AfPtp2048.tbl0 ∧
    1 ≤ limbWidth3 ![2048, 2048, 2048] PolicySubmission.Policies.AfPtp2048.tbl0.k ∧
    Operands (Reg.interval 0 8) (Reg.interval 8 8) (Reg.interval 16 8) :=
  ⟨nv_check, nv_choose, nv_limb, nv_operands⟩

end AF
end PTP
end Shor
