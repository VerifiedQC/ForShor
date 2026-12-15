import ForShor.Extensions.VE2.LoweredGradFrame
import ForShor.Extensions.VE2.LoweredSiteFrame
import ForShor.Extensions.VE2.LoweredHelperFrame

namespace Shor.VE2.Native.RunLayout

open GradFrame Leaf
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {g : LowGate}

/-- Compact support includes the declared private wires, but no catalyst. -/
theorem Linked.compact_cat (h : R.Linked S) (hi : i < R.sched.length) {G : Gate}
    (hs : G.support ⊆ compactWires (S i)) : R.cat.qubits.Disjoint G.support :=
  fun _ hq hw => h.separation hi (List.mem_append_left _ hq) (hs hw)

theorem Linked.compact_comm (h : R.Linked S) (hi : i < R.sched.length) {G : Gate}
    (hg : G.noIdeal = true) (hs : G.support ⊆ compactWires (S i)) (χ : qs.State) :
    qs.eval G (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat) (qs.eval G χ) :=
  gate_comm hg (h.compact_cat hi hs) χ

/-- Instantiate `piece_GH`, its adjoint, and `piece_G3` at the owned flag.
An arbitrary control could itself be a catalyst wire. -/
theorem Linked.piece_cat (h : R.Linked S) (hi : i < R.sched.length) {G : Gate}
    (hg : (S i).w.piece (S i).w.flag G) : R.cat.qubits.Disjoint G.support := by
  intro q hq hs
  apply h.not_own hi (List.mem_append_left _ hq)
  rcases W1.Pieces.Piece.support hg q hs with ho | rfl
  · exact ho
  · exact W1.Pieces.own_f

theorem Linked.piece_comm (h : R.Linked S) (hi : i < R.sched.length) {G : Gate}
    (hg : (S i).w.piece (S i).w.flag G) (χ : qs.State) :
    qs.eval G (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat) (qs.eval G χ) :=
  gate_comm hg.1 (h.piece_cat hi hg) χ

/-- The actual D4 witnesses: `off` includes the catalyst, unlike `WinStepClaim` alone. -/
theorem PhaseInputs.catalyst (d : R.PhaseInputs S qs i)
    (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) :
    ∃ D : DiagPhase qs, (∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) ∧ Independent R.cat D := by
  have off : Compose.SiteOff qs g R.cat.qubits := by
    intro q hq
    exact d.off g hg q (by simp only [List.mem_append]; exact .inl (.inl (.inr hq)))
  obtain ⟨D1, D2, D5, e1, e2, e5, _⟩ := d.diagonal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨D1, e1, independent_of_siteOff e1 off⟩
  · exact ⟨D2, e2, independent_of_siteOff e2 off⟩
  · exact ⟨D5, e5, independent_of_siteOff e5 off⟩

theorem PhaseInputs.prepared (d : R.PhaseInputs S qs i)
    (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) {Q : qs.Basis → Prop} {ψ : qs.State}
    (h : GradFrame.Prepared R.cat Q ψ) : GradFrame.Prepared R.cat Q (LowerGateClass.evalL g ψ) := by
  obtain ⟨_, e, hi⟩ := d.catalyst hg
  exact h.site e hi

/-- Thread the actual setup-site preimage into the next `qft_agree`. -/
theorem Linked.site_step (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hg : g ∈ [(S i).site1, (S i).site2, (S i).site5]) {Q : qs.Basis → Prop} {χ : qs.State}
    (hc : CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b) χ) :
    CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b) (LowerGateClass.evalL g χ) ∧
    LowerGateClass.evalL g (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat) (LowerGateClass.evalL g χ) := by
  have f := h.siteFrame hi d
  refine ⟨f.preserves g hg hc, ?_⟩
  rw [← f.same] at hg
  obtain ⟨_, e, ind⟩ := d.catalyst hg
  exact (GradFrame.site_step e ind hc).2

end Shor.VE2.Native.RunLayout
