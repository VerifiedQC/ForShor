import ForShor.Extensions.VE2.ScratchReadout
import ForShor.Extensions.VE2.CatalystBody

/-! Compact actual-prefix support, independently of ideal-prefix validity or
    native simulation. Only the local `WinHyp` invariants are needed; the
    compact erase uses `erase_inv`, not a native erase implementation. -/
namespace Shor.VE2.Native.RunLayout
open Compose Words

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

private def untilFlag (s : Setup η) : MGateX :=
  .seq (.unitary (H_reg s.w.A)) <| .seq (.unitary s.w.GH) <| .seq (.unitary s.qroamG) <|
  .seq (lowX s.site1) <| .seq (lowX (LowGate.adj (GradQFT.pgQFT s.workQ s.p))) <|
  .seq (lowX (GradQFT.pgQFT s.dcQ s.p)) <| .seq (lowX s.site2) <|
  .seq (lowX (LowGate.adj (GradQFT.pgQFT s.dcQ s.p))) <| .unitary s.w.G3

private def untilErase (s : Setup η) : MGateX :=
  .seq (untilFlag s) <| .seq (u4X s.L s.w.flag s.sU4 s.sU4_classical) <|
  .seq (lowX (GradQFT.pgQFT s.workQ s.p)) (lowX s.site5)

private theorem to_erase {s : Setup η} {K : ℕ} {π : List Bool}
    (H : WinHyp (qs := qs) R i s K π) (Φ : MState qs) (hb : ∀ y, H.I 0 (Φ y)) :
    ∀ y, H.I 11 ((untilErase s).eval Φ y) := by
  have h8 : ∀ y, H.I 8 ((untilFlag s).eval Φ y) := fun y =>
    H.p7 _ (H.p6 _ (H.p5 _ (H.p4 _ (H.p3 _ (H.p2 _ (H.p1 _ (H.p0 _ (hb y))))))))
  let χ := (MGateX.unitary (Gate.H s.w.flag)).eval ((untilFlag s).eval Φ)
  have h9 (y : Record) : H.I 9 ((u4X s.L s.w.flag s.sU4 s.sU4_classical).eval ((untilFlag s).eval Φ) y) := by
    have hb' := branch_last s.w.flag χ H.Ib H.p8z (fun r z => H.p8m _ z (H.p8 _ (h8 r))) y
    change H.I 9 (LowerGateClass.evalL (if y.getLastD false then u4G s else LowGate.id)
      ((MGateX.measureReset s.w.flag).eval χ y))
    split
    next e => rw [e] at hb'; exact H.p8t _ hb'
    next e =>
      rw [Bool.eq_false_iff.mpr e] at hb'
      rw [LowerGateClass.evalL_id]
      exact H.p8f _ hb'
  exact fun y => H.p10 _ (H.p9 _ (h9 y))

theorem actual_body_boundary {K k : ℕ} {π : List Bool}
    (H : WinHyp (qs := qs) R i (S i) K π) (enter : H.I 0 = R.Boundary qs S i)
    (exit : H.I 13 = R.Boundary qs S i) {Φ : MState qs} (hs : ∀ r : Record, r.length ≠ k → Φ r = 0)
    (hb : ∀ y, R.Boundary qs S i (Φ y)) : ∀ y, R.Boundary qs S i ((Run.pre S false i).eval Φ y) := by
  have h11 := to_erase H Φ (by rw [enter]; exact hb)
  have h12 := erase_inv (S i) _ _ (eval_support (untilErase (S i)) hs)
    (fun y => W1.Step.cc_mono (fun _ hx => hx.1) (H.aE _ (h11 y))) _ _ h11 H.p11 H.p11z
  rw [← exit]
  exact fun y => H.p12 _ (h12 y)

/-- The slot map uses all M windows even when only the first n have run. -/
noncomputable def pulsePrefix (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics)
    [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (b : qs.Basis) (n : ℕ) :=
  runSteps qs (pulseRounds (Run.pos S R.sched.length) (Run.addr S) n (Run.pre S false))
    (MState.init (Grad.gradState R.cat b))

/-- On every in-range actual compact prefix, for arbitrary work/data amplitudes.
    `K` and `π` can in particular be 0 and the Q1 native slot pattern. -/
theorem SharedScratch.actual_prefix (shared : R.SharedScratch S) (h : R.Linked S)
    {b : qs.Basis} (p : R.Prepared S qs b)
    (windows : ∀ j < R.sched.length, ∃ K π, ∃ H : WinHyp (qs := qs) R j (S j) K π,
      H.I 0 = R.Boundary qs S j ∧ H.I 13 = R.Boundary qs S j)
    (hi : i < R.sched.length) : ∀ y, R.Boundary qs S i (R.pulsePrefix S qs b i y) := by
  induction i with
  | zero =>
    intro y
    change R.Boundary qs S 0 (MState.init (Grad.gradState R.cat b) y)
    by_cases hy : y = []
    · refine ⟨qs.ket b, .ket b ⟨p.cat, p.scratch hi⟩, ?_⟩
      simp [MState.init, hy, Reference.ve_p8_prep qs R.cat b p.cat]
    · rw [MState.init, ite_eq_right hy]
      exact Boundary.zero R S 0
  | succ i ih =>
    have prev : i < R.sched.length := by omega
    obtain ⟨K, π, H, enter, exit⟩ := windows i prev
    let steps := pulseRounds (Run.pos S R.sched.length) (Run.addr S) i (Run.pre S false)
    have hs : ∀ r : Record, r.length ≠ (Run.chain steps).numMeas → R.pulsePrefix S qs b i r = 0 := by
      change ∀ r : Record, r.length ≠ (Run.chain steps).numMeas →
        runSteps qs steps (MState.init (Grad.gradState R.cat b)) r = 0
      rw [← Run.eval_chain]
      exact eval_init_support _ _
    have hb := actual_body_boundary H enter exit hs (ih prev)
    rw [pulsePrefix, pulseRounds, List.range_succ, List.map_append, Catalyst.run_append]
    exact shared.readout_next h i hi _ hb

#print axioms actual_body_boundary
#print axioms SharedScratch.actual_prefix
end Shor.VE2.Native.RunLayout
