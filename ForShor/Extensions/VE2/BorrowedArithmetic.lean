import ForShor.Extensions.VE2.BorrowedLayout
import ForShor.Extensions.VE2.D4Reference

/-! Adapter for the `SiteArithmetic` interface. `BorrowedSelected` supplies
the selected interpolation witness. -/
namespace Shor.VE2.Native.Borrowed
open Grad D4 GradFrame Leaf LowerGateClass

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {cat : Reg} {Q : qs.Basis → Prop} {α : Type} {read : qs.Basis → α}

def chain (ns : List LowGate) : LowGate := ns.foldr LowGate.seq LowGate.id

/-- One occurrence, with the scalars determined by the actual arithmetic
row. `read` is in VE order; the supplied row encoders already adapt IF order. -/
def RowKick (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (cat : Reg) (Q : qs.Basis → Prop) {α : Type} (read : qs.Basis → α)
    (n : LowGate) (c : Row α) : Prop :=
  ∀ b, RegEncoding.toNat cat b = 0 → Q b → evalL n (gradState cat b) =
    Complex.exp (2 * Real.pi * Complex.I *
      ((leafTurn c.r.τ c.r.wx c.r.wz c.r.A c.r.b (c.x (read b)) (c.z (read b)) : ℝ) : ℂ)) •
        gradState cat b

/-- VE-P8 construction for one compute/additions/uncompute occurrence. -/
theorem rowKick [GateSemanticsFacts qs] (B src : ExtReg) (hd : ExtReg.ActiveDisjoint B src)
    (xs : List (ℕ × Bool)) (u : LowGate) (f : qs.Basis → qs.Basis) (c : Row α)
    (enc : ∀ b, RegEncoding.toNat B.active b = 0 → Q b → ∀ k < 2 ^ B.active.width,
      evalL u (qs.ket (RegEncoding.writeNat B.active k b)) = qs.ket (RegEncoding.writeNat B.active k (f b)))
    (angle : ∀ b, RegEncoding.toNat B.active b = 0 → Q b →
      kick B.active.width (rowsWeight xs * extToInt src (f b)) = Complex.exp (2 * Real.pi * Complex.I *
        ((leafTurn c.r.τ c.r.wx c.r.wz c.r.A c.r.b (c.x (read b)) (c.z (read b)) : ℝ) : ℂ))) :
    RowKick qs B.active Q read (u ;; additions B src xs ;; LowGate.adj u) c := by
  intro b hb hq
  rw [← angle b hb hq]
  exact compute_kick u _ f b _ (enc b hb hq) (rows B src hd xs (f b))

private theorem match_rows {ns : List LowGate} {cs : List (Row α)}
    {W : Finset ℕ} (hw : W.Nonempty) (hd : Depends W read)
    (steps : List.Forall₂ (RowKick qs cat Q read) ns cs) (b : qs.Basis)
    (hb : RegEncoding.toNat cat b = 0) (hq : Q b) :
    ∃ z : ℂ, evalL (chain ns) (gradState cat b) = z • gradState cat b ∧
      evalL (circuit (cs.map (referenceCell hw hd))) (qs.ket b) = z • qs.ket b := by
  induction steps with
  | nil => exact ⟨1, by rw [show chain [] = LowGate.id from rfl, evalL_id, one_smul],
      by simp [circuit, evalL_id]⟩
  | @cons n c ns cs head _ ih =>
    obtain ⟨w, en, er⟩ := ih
    let cell : Cell qs read := referenceCell hw hd c
    let z := phase cell.leaf.gate b
    have hn : evalL n (gradState cat b) = z • gradState cat b := head b hb hq
    have hr : evalL cell.gate (qs.ket b) = z • qs.ket b := cell.ket b
    refine ⟨z * w, ?_, ?_⟩
    · change evalL (n ;; chain ns) _ = _
      rw [evalL_seq, hn, evalL_smul, en, smul_smul]
    · change evalL (cell.gate ;; circuit (cs.map (referenceCell hw hd))) _ = _
      rw [evalL_seq, hr, evalL_smul, er, smul_smul]

theorem from_arithmetic {target : qs.Basis → ℚ} {role : ℕ} {W : Finset ℕ} {ns : List LowGate}
    (a : Arithmetic read target role) (hw : W.Nonempty) (hd : Depends W read)
    (steps : List.Forall₂ (RowKick qs cat Q read) ns a.rows)
    {r : LowGate} (er : r = circuit (a.plan hw hd).cells)
    {D : DiagPhase qs} (e : ∀ ψ, evalL r ψ = D.op ψ) (ind : Independent cat D) :
    OnGrad qs cat Q (chain ns) r := by
  refine of_phase e ind fun b hb hq => ?_
  obtain ⟨z, hn, hr⟩ := match_rows hw hd steps b hb hq
  have eq : z = phase D b := by
    apply smul_left_injective ℂ (qs.ket_ne_zero b)
    change evalL (circuit (a.plan hw hd).cells) (qs.ket b) = _ at hr
    rw [← er, e, D.op_ket] at hr
    exact hr.symm
  rw [hn, eq]

end Shor.VE2.Native.Borrowed

namespace Shor.VE2.Native.RunLayout
open Borrowed D4

/-- Plug in `a := h.selectedArithmetic hi qs` for selected31.
The U1 decoder is `(L1,data,workR)`; `args1` in that witness swaps the first
two arguments exactly once. The physical rows must use those same words. -/
theorem Linked.borrowedArithmetic {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
    {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h : R.Linked S) (hi : i < R.sched.length) (a : SiteArithmetic (S i) qs)
    (Q : qs.Basis → Prop) (n1 n2 n5 : List LowGate)
    (k1 : List.Forall₂ (RowKick qs R.cat Q (read1 (S i))) n1 a.u1.rows)
    (k2 : List.Forall₂ (RowKick qs R.cat Q (read2 (S i))) n2 a.u2.rows)
    (k5 : List.Forall₂ (RowKick qs R.cat Q (read5 (S i))) n5 a.u5.rows) :
    let p := a.plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    (S i).site1 = circuit p.u1.cells → (S i).site2 = circuit p.u2.cells →
    (S i).site5 = circuit p.u5.cells → R.PhaseInputs S qs i ∧
      OnGrad qs R.cat Q (chain n1) (S i).site1 ∧ OnGrad qs R.cat Q (chain n2) (S i).site2 ∧
      OnGrad qs R.cat Q (chain n5) (S i).site5 := by
  intro p e1 e2 e5
  have d := h.referenceInputs hi a e1 e2 e5
  have same := (h.siteFrame hi d).same
  refine ⟨d, ?_, ?_, ?_⟩
  · obtain ⟨_, e, ind⟩ := d.catalyst (g := (S i).site1) (by rw [same]; simp)
    exact from_arithmetic a.u1 _ _ k1 e1 e ind
  · obtain ⟨_, e, ind⟩ := d.catalyst (g := (S i).site2) (by rw [same]; simp)
    exact from_arithmetic a.u2 _ _ k2 e2 e ind
  · obtain ⟨_, e, ind⟩ := d.catalyst (g := (S i).site5) (by rw [same]; simp)
    exact from_arithmetic a.u5 _ _ k5 e5 e ind

end Shor.VE2.Native.RunLayout
