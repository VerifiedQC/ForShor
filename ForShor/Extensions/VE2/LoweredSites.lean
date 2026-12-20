import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.LeafRecords
import ForShor.Extensions.VE2.ParticipantPulseLink

/-! D4 semantic inputs, on the very gates checked by `MatchWindow`. The allowance
is determined by role, not supplied as an arbitrary tolerance by the caller. -/
namespace Shor.VE2.Native.RunLayout
open Leaf

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

def allowanceFor (role : ℕ) := siteAllowance selected31Records role

def offFrame (s : Setup η) := s.w.flag :: s.fq :: (s.bank.qubits.drop s.Wd ++
  s.acc.qubits ++ s.pad.qubits ++ s.car.qubits)

structure PhaseInputs (i : ℕ) : Prop where
  diagonal : ∃ D1 D2 D5 : DiagPhase qs,
    (∀ ψ, LowerGateClass.evalL (R.site1 i) ψ = D1.op ψ) ∧
    (∀ ψ, LowerGateClass.evalL (R.site2 i) ψ = D2.op ψ) ∧
    (∀ ψ, LowerGateClass.evalL (R.site5 i) ψ = D5.op ψ) ∧
    PhaseSiteWithin D1 (ptpTurn (S i).w.L1 (S i).w.env.data.active (S i).workR
      (1 / (S i).w.env.N)) (allowanceFor 1) ∧
    PhaseSiteWithin D2 (ppTurn (S i).w.env.work.active (S i).dcR
      ((S i).w.env.N / 2 ^ (regSize (S i).w.env.work.active + regSize (S i).w.env.data.active + 1)))
      (allowanceFor 2) ∧
    PhaseSiteWithin D5 (ptpTurn ((S i).w.env.data.grow 1).active (S i).w.L5 (S i).workR
      (-1 / (S i).w.env.N)) (allowanceFor 5)
  off : ∀ g ∈ [R.site1 i, R.site2 i, R.site5 i], Compose.SiteOff qs g
    (offFrame (S i) ++ R.hp.qubits ++ R.cat.qubits ++ R.pool.qubits ++ (S i).w.anc.qubits)

variable {R S qs} {i : ℕ}

omit [GateSemanticsFacts qs] [MeasureClass qs] in
private theorem diag_preserves {g : LowGate} {D : DiagPhase qs}
    (e : ∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) {P : qs.Basis → Prop} {φ : qs.State}
    (h : CleanClosure (qs := qs) P φ) : CleanClosure P (LowerGateClass.evalL g φ) := by
  induction h with
  | zero => rw [MGate.lowGate_evalL_zero_state]; exact .zero
  | ket b hb => rw [e, D.op_ket]; exact .smul _ (.ket b hb)
  | add _ _ a b => rw [LowerGateClass.evalL_add]; exact .add a b
  | smul z _ a => rw [LowerGateClass.evalL_smul]; exact .smul z a

/-- In particular choose `P b := RegEncoding.toNat R.hp b = 0`. This is a
    preservation lemma, not a claim that the preceding native block cleaned hp. -/
theorem PhaseInputs.preserves (d : R.PhaseInputs S qs i) {g : LowGate}
    (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) {P : qs.Basis → Prop} {φ : qs.State}
    (h : CleanClosure (qs := qs) P φ) : CleanClosure P (LowerGateClass.evalL g φ) := by
  obtain ⟨_, _, _, e1, e2, e5, _⟩ := d.diagonal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact diag_preserves e1 h
  · exact diag_preserves e2 h
  · exact diag_preserves e5 h

/-- Consume the existing window implication with the selected allowances. -/
theorem PulseLink.step (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (step : (S i).WinStepClaim qs) {ε : ℝ}
    (ok : W1.Sharp.WinOK ε (S i).w.env.data.active (S i).w.env.work.active)
    (u : U4.SignedU4Spec qs (S i).sU4 (S i).w.env.N (regSize (S i).w.env.work.active)
      (S i).g ((S i).w.env.data.grow 1) (S i).w.env.work (S i).w.flag ((S i).U4Clean qs))
    (k : ℕ) (ψ : MState qs) (support : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (valid : ∀ r, ψ r ∈ (S i).ValidSpan qs) (mass : Compose.Mass qs ψ) :
    Compose.mnorm qs (((S i).winX).eval ψ - ((S i).idealX).eval ψ) ≤
      (S i).winBudget ε (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) * Compose.mnorm qs ψ := by
  have w := h.link.window i hi
  obtain ⟨D1, D2, D5, e1, e2, e5, a1, a2, a5⟩ := d.diagonal
  rw [w.site1] at e1
  rw [w.site2] at e2
  rw [w.site5] at e5
  refine step ε ok _ _ _ D1 D2 D5 e1 e2 e5 a1 a2 a5 u ?_ ?_ ?_ k ψ support valid mass
  · rw [← w.modulus, show R.N = ifN from h.fixed.N]
    exact ifN_bits.2.le
  · rw [← w.guardBits, show R.g = 14 from h.fixed.g]
  · rw [← w.site1, ← w.site2, ← w.site5]
    intro g hg q hq
    exact d.off g hg q (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl hq))))

theorem Linked.step (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (step : (S i).WinStepClaim qs) {ε : ℝ}
    (ok : W1.Sharp.WinOK ε (S i).w.env.data.active (S i).w.env.work.active)
    (u : U4.SignedU4Spec qs (S i).sU4 (S i).w.env.N (regSize (S i).w.env.work.active)
      (S i).g ((S i).w.env.data.grow 1) (S i).w.env.work (S i).w.flag ((S i).U4Clean qs))
    (k : ℕ) (ψ : MState qs) (support : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (valid : ∀ r, ψ r ∈ (S i).ValidSpan qs) (mass : Compose.Mass qs ψ) :
    Compose.mnorm qs (((S i).winX).eval ψ - ((S i).idealX).eval ψ) ≤
      (S i).winBudget ε (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) * Compose.mnorm qs ψ :=
  h.pulseLink.step hi d step ok u k ψ support valid mass

#print axioms PhaseInputs.preserves
#print axioms Linked.step
end Shor.VE2.Native.RunLayout
