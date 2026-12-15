import ForShor.Extensions.VE2.LoweredWinInv
import ForShor.Extensions.VE2.LoweredGradSites
import ForShor.Extensions.VE2.LoweredPGFrame

/-! Exact compact propagation of the three phase sites and four QFTs in Q1's
canonical window. The flag-free invariant at index 8 is deliberately excluded. -/
namespace Shor.VE2.Native.RunLayout
open GradQFT LowerGateClass

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis]

/-- The flag is last in the canonical loaded predicate, third in `pgScratch`. -/
theorem winJ_flag_eq_pgScratch (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) =
      R.pgScratch (S i) qs (S i).B := by
  funext b
  apply propext
  unfold winJ pgScratch
  tauto

variable [LowerGateClass qs]

/-- Bank clean: before lookup (0,1) and after erase (12,13). -/
theorem winInv_empty (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (j : Fin 14)
    (hj : j.val ≤ 1 ∨ 12 ≤ j.val) :
    R.winInv qs S i j = GradFrame.Prepared R.cat (R.pgScratch (S i) qs (fun _ => 0)) := by
  rw [winInv, ite_eq_left hj]
  rfl

/-- Bank loaded: lookup output (2) through the last pre-U3 step (7), and
post-reset (9) through erase input (11). -/
theorem winInv_loaded (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (j : Fin 14)
    (hj : 2 ≤ j.val ∧ j.val ≤ 11 ∧ j.val ≠ 8) :
    R.winInv qs S i j = GradFrame.Prepared R.cat (R.pgScratch (S i) qs (S i).B) := by
  rw [winInv, ite_eq_right (by omega), ite_eq_right hj.2.2, winJ_flag_eq_pgScratch]
  rfl

variable [GateSemanticsFacts qs] [MeasureClass qs]

private theorem win_site (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {g : LowGate} (hg : g ∈ [(S i).site1, (S i).site2, (S i).site5]) :
    ∀ φ, Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) φ →
      Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) (evalL g φ) := by
  rintro _ ⟨χ, hc, rfl⟩
  exact ⟨evalL g χ, h.site_step hi d hg hc⟩

private theorem win_pg (h : R.Linked S) (hi : i < R.sched.length) {g : LowGate}
    (hg : g ∈ pgSteps (S i)) :
    ∀ φ, Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) φ →
      Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) (evalL g φ) := by
  rw [winJ_flag_eq_pgScratch]
  exact fun _ hc => h.pg_prepared hi hg (bankValue := (S i).B) hc

theorem Linked.win_p2 (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 2 φ → R.winInv qs S i 3 (evalL (S i).site1 φ) :=
  win_site h hi d (g := (S i).site1) (by simp)

theorem Linked.win_p3 (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 3 φ → R.winInv qs S i 4 (evalL (.adj (pgQFT (S i).workQ (S i).p)) φ) :=
  win_pg h hi (g := .adj (pgQFT (S i).workQ (S i).p)) (by simp [pgSteps])

theorem Linked.win_p4 (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 4 φ → R.winInv qs S i 5 (evalL (pgQFT (S i).dcQ (S i).p) φ) :=
  win_pg h hi (g := pgQFT (S i).dcQ (S i).p) (by simp [pgSteps])

theorem Linked.win_p5 (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 5 φ → R.winInv qs S i 6 (evalL (S i).site2 φ) :=
  win_site h hi d (g := (S i).site2) (by simp)

theorem Linked.win_p6 (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 6 φ → R.winInv qs S i 7 (evalL (.adj (pgQFT (S i).dcQ (S i).p)) φ) :=
  win_pg h hi (g := .adj (pgQFT (S i).dcQ (S i).p)) (by simp [pgSteps])

theorem Linked.win_p9 (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 9 φ → R.winInv qs S i 10 (evalL (pgQFT (S i).workQ (S i).p) φ) :=
  win_pg h hi (g := pgQFT (S i).workQ (S i).p) (by simp [pgSteps])

theorem Linked.win_p10 (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 10 φ → R.winInv qs S i 11 (evalL (S i).site5 φ) :=
  win_site h hi d (g := (S i).site5) (by simp)

end Shor.VE2.Native.RunLayout
