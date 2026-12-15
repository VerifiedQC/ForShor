import ForShor.Extensions.VE2.BorrowedSite
import ForShor.Extensions.VE2.LoweredGradSites

/-! `R.site*` and `(S i).site*` remain compact references. A physical site
is an additional program, never identified syntactically with either one. -/
namespace Shor.VE2.Native.RunLayout
open Borrowed Grad GradFrame
open LowerGateClass (evalL)

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {Q P : qs.Basis → Prop} {n r : LowGate}

/-- The remaining scalar check is against the *realized* compact phase,
not the ideal turn or its approximation allowance. -/
theorem Linked.borrowed_rows (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hr : r ∈ [(S i).site1, (S i).site2, (S i).site5])
    (src : ExtReg) (hd : R.cat.qubits.Disjoint src.active.qubits)
    (xs : List (ℕ × Bool)) (u : LowGate) (f : qs.Basis → qs.Basis)
    (enc : ∀ b, RegEncoding.toNat R.cat b = 0 → Q b → ∀ k < 2 ^ R.cat.width,
      evalL u (qs.ket (RegEncoding.writeNat R.cat k b)) = qs.ket (RegEncoding.writeNat R.cat k (f b)))
    (angle : ∀ b, RegEncoding.toNat R.cat b = 0 → Q b → evalL r (qs.ket b) =
      kick R.cat.width (rowsWeight xs * extToInt src (f b)) • qs.ket b) :
    OnGrad qs R.cat Q (u ;; additions (ExtReg.ofReg R.cat) src xs ;; LowGate.adj u) r := by
  rw [← (h.siteFrame hi d).same] at hr
  obtain ⟨D, e, ind⟩ := d.catalyst hr
  refine of_rows (ExtReg.ofReg R.cat) src hd xs u f e ind enc ?_
  intro b hb hq
  exact smul_left_injective ℂ (qs.ket_ne_zero b)
    ((angle b hb hq).symm.trans ((e _).trans (D.op_ket b)))

/-- Exact witness for the next QFT: the clean preimage is advanced by the
compact operator. The physical state is advanced by the borrowing program. -/
theorem Linked.borrowed_step (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hr : r ∈ [(S i).site1, (S i).site2, (S i).site5]) (a : OnGrad qs R.cat Q n r)
    (sub : ∀ b, P b → Q b) {χ : qs.State}
    (hc : CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ P b) χ) :
    CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ P b) (evalL r χ) ∧
    evalL n (evalL (prepGrad R.cat) χ) = evalL (prepGrad R.cat) (evalL r χ) := by
  obtain ⟨clean, eq⟩ := h.site_step hi d hr hc
  exact ⟨clean, (a.transport sub ⟨χ, hc, rfl⟩).1.trans eq⟩

end Shor.VE2.Native.RunLayout
