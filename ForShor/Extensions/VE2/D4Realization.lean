import ForShor.Extensions.VE2.D4Leaves
import ForShor.Extensions.VE2.D4Operands

namespace Shor.VE2.Native.RunLayout
open D4 Leaf

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- All three leaf lists are indexed by the actual setup operands, turns and roles. -/
structure SitePlans (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] where
  u1 : Plan qs (read1 s) (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) 1
  u2 : Plan qs (read2 s) (ppTurn s.w.env.work.active s.dcR
    (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) 2
  u5 : Plan qs (read5 s) (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N)) 5

/-- No arbitrary site operator, tolerance, or frame is supplied. These are
syntactic identities of the compact gates, transported by `MatchWindow`. -/
theorem Linked.phaseInputs [GateSemanticsFacts qs] [MeasureClass qs]
    (h : R.Linked S) (hi : i < R.sched.length) (p : SitePlans (S i) qs)
    (e1 : (S i).site1 = circuit p.u1.cells) (e2 : (S i).site2 = circuit p.u2.cells)
    (e5 : (S i).site5 = circuit p.u5.cells) : R.PhaseInputs S qs i := by
  have w := h.window i hi
  constructor
  · rw [w.site1, w.site2, w.site5, e1, e2, e5]
    exact ⟨diagonal p.u1.cells, diagonal p.u2.cells, diagonal p.u5.cells,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, p.u1.within, p.u2.within, p.u5.within⟩
  · rw [w.site1, w.site2, w.site5, e1, e2, e5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact circuit_off _ _ fun _ hq b => (h.d4_reads hi hq b).1
    · exact circuit_off _ _ fun _ hq b => (h.d4_reads hi hq b).2.1
    · exact circuit_off _ _ fun _ hq b => (h.d4_reads hi hq b).2.2

end Shor.VE2.Native.RunLayout
