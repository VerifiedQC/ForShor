import ForShor.Extensions.VE2.BorrowedArithmetic
import ForShor.Extensions.VE2.BorrowedGrid
import ForShor.Extensions.VE2.D4Selected

/-! Selected31 conditional lowering. The compact program is fixed by the
selected interpolation plans. Each physical occurrence has to supply a
reversible encoder and an integer addend certificate, not a phase premise. -/
namespace Shor.VE2.Native.Borrowed
open D4 Leaf Grad

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {cat : Reg} {Q : qs.Basis → Prop} {α : Type} {read : qs.Basis → α}

def realized (c : Row α) (v : α) :=
  leafTurn c.r.τ c.r.wx c.r.wz c.r.A c.r.b (c.x v) (c.z v)

/-- Sufficient contract for a physical compute/add/uncompute implementation.
`u` can use the scratch specified in Q; `f` describes the computed labels. -/
def Encoded (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (cat : Reg) (Q : qs.Basis → Prop) {α : Type} (read : qs.Basis → α)
    (n : LowGate) (c : Row α) : Prop :=
  ∃ (src : ExtReg) (xs : List (ℕ × Bool)) (u : LowGate) (f : qs.Basis → qs.Basis),
    n = (u ;; additions (ExtReg.ofReg cat) src xs ;; LowGate.adj u) ∧
    cat.qubits.Disjoint src.active.qubits ∧
    (∀ b, RegEncoding.toNat cat b = 0 → Q b → ∀ k < 2 ^ cat.width,
      LowerGateClass.evalL u (qs.ket (RegEncoding.writeNat cat k b)) =
        qs.ket (RegEncoding.writeNat cat k (f b))) ∧
    ∀ b, RegEncoding.toNat cat b = 0 → Q b →
      rowsWeight xs * extToInt src (f b) ≡ word cat.width (realized c (read b)) [ZMOD (2 : ℤ)^cat.width]

variable [GateSemanticsFacts qs]

theorem Encoded.kick {n : LowGate} {c : Row α} (enc : Encoded qs cat Q read n c)
    (hw : cat.width = c.r.b + 1) : RowKick qs cat Q read n c := by
  obtain ⟨src, xs, u, f, rfl, hd, compute, value⟩ := enc
  refine rowKick (ExtReg.ofReg cat) src hd xs u f c compute fun b hb hq => ?_
  have grid : Grid cat.width (realized c (read b)) := by
    rw [hw]
    exact leaf_grid _ _ _ _ _ _ _
  exact kick_word grid (value b hb hq)

theorem encoded_rows {target : qs.Basis → ℚ} {role : ℕ} {ns : List LowGate}
    (a : Arithmetic read target role) (hw : cat.width = 33)
    (h : List.Forall₂ (Encoded qs cat Q read) ns a.rows) :
    List.Forall₂ (RowKick qs cat Q read) ns a.rows := by
  have prec (c : Row α) (hc : c ∈ a.rows) : cat.width = c.r.b + 1 := by
    have hm := a.ledger.mem_iff.mp (List.mem_map_of_mem (f := Row.r) hc)
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hm
    have eq : c.r = r := (List.mem_replicate.mp hm).2
    rw [hw, eq, selected_precision r (List.mem_filter.mp hr).1]
  generalize a.rows = cs at h prec ⊢
  induction h with
  | nil => exact .nil
  | cons enc _ ih =>
    exact .cons (enc.kick (prec _ List.mem_cons_self))
      (ih fun c hc => prec c (List.mem_cons_of_mem _ hc))

end Shor.VE2.Native.Borrowed

namespace Shor.VE2.Native.RunLayout
open D4 Borrowed

/-- `e1,e2,e5` are the first three fields of VE-layout's `SelectedSyntax`.
No second U1 swap: `read1` is (L1,data,workR), `args1` in `D4Selected`
already builds the IF arguments (data,L1,workR). -/
theorem Linked.borrowedSelected {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
    {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [GateSemanticsFacts qs] [MeasureClass qs]
    (h : R.Linked S) (hi : i < R.sched.length) (Q : qs.Basis → Prop) (n1 n2 n5 : List LowGate) :
    let a := h.selectedArithmetic hi qs
    let p := a.plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    (S i).site1 = circuit p.u1.cells → (S i).site2 = circuit p.u2.cells →
    (S i).site5 = circuit p.u5.cells →
    List.Forall₂ (Encoded qs R.cat Q (read1 (S i))) n1 a.u1.rows →
    List.Forall₂ (Encoded qs R.cat Q (read2 (S i))) n2 a.u2.rows →
    List.Forall₂ (Encoded qs R.cat Q (read5 (S i))) n5 a.u5.rows →
    R.PhaseInputs S qs i ∧ OnGrad qs R.cat Q (chain n1) (S i).site1 ∧
      OnGrad qs R.cat Q (chain n2) (S i).site2 ∧ OnGrad qs R.cat Q (chain n5) (S i).site5 := by
  intro a p e1 e2 e5 h1 h2 h5
  exact h.borrowedArithmetic hi a Q n1 n2 n5 (encoded_rows a.u1 h.shape.cat h1)
    (encoded_rows a.u2 h.shape.cat h2) (encoded_rows a.u5 h.shape.cat h5) e1 e2 e5

end Shor.VE2.Native.RunLayout
