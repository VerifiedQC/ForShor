/-
Handoff (lane ve, uncommitted): the generic state-level telescope for VE-P25's approximation layer.
Intended path: ForShor/Extensions/VE2/Telescope.lean. Pure functional analysis: no QSemantics needed.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Telescoping a chain of approximations with phases

A chain of steps `(A i, E i, c i, δ i)`: `A i` is the actual map (norm-preserving and additive-homogeneous), `E i`
the exact map, `c i` a unit phase. If on the exact path `x₀ = ψ`, `x_{i+1} = E i x_i`, every step satisfies
`‖A i x_i − c i • E i x_i‖ ≤ δ i · ‖x_i‖` and the exact path keeps the norm, then the actual chain is within
`(Σ δ)·‖ψ‖` of `(Π c)` times the exact chain. `δ` may differ per step; the exact steps need not be linear.
-/

namespace Shor.VE2.Tele

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- One step of the chain. -/
structure Step (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  A : V → V
  E : V → V
  c : ℂ
  δ : ℝ

/-- Run the actual maps, head first. -/
def runA : List (Step V) → V → V
  | [], ψ => ψ
  | s :: l, ψ => runA l (s.A ψ)

/-- Run the exact maps, head first. -/
def runE : List (Step V) → V → V
  | [], ψ => ψ
  | s :: l, ψ => runE l (s.E ψ)

/-- The product of the phases. -/
def phase : List (Step V) → ℂ
  | [] => 1
  | s :: l => s.c * phase l

/-- The sum of the step errors. -/
def err : List (Step V) → ℝ
  | [] => 0
  | s :: l => s.δ + err l

/-- The hypotheses along the exact path from `ψ`. -/
def Good : List (Step V) → V → Prop
  | [], _ => True
  | s :: l, ψ =>
    (∀ x y : V, s.A (x + y) = s.A x + s.A y) ∧ (∀ (a : ℂ) (x : V), s.A (a • x) = a • s.A x) ∧
      (∀ x : V, ‖s.A x‖ = ‖x‖) ∧ ‖s.c‖ = 1 ∧ ‖s.E ψ‖ = ‖ψ‖ ∧
      ‖s.A ψ - s.c • s.E ψ‖ ≤ s.δ * ‖ψ‖ ∧ Good l (s.E ψ)

theorem runA_lin (l : List (Step V)) (hl : ∀ s ∈ l, (∀ x y : V, s.A (x + y) = s.A x + s.A y) ∧
    (∀ (a : ℂ) (x : V), s.A (a • x) = a • s.A x) ∧ (∀ x : V, ‖s.A x‖ = ‖x‖)) :
    (∀ x y : V, runA l (x - y) = runA l x - runA l y) ∧ (∀ (a : ℂ) (x : V), runA l (a • x) = a • runA l x) ∧
      (∀ x : V, ‖runA l x‖ = ‖x‖) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨ha, hs, hn⟩ := hl s List.mem_cons_self
    obtain ⟨ia, is, inn⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have hsub : ∀ x y : V, s.A (x - y) = s.A x - s.A y := by
      intro x y
      have := ha (x - y) y
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    refine ⟨fun x y => ?_, fun a x => ?_, fun x => ?_⟩
    · show runA l (s.A (x - y)) = runA l (s.A x) - runA l (s.A y)
      rw [hsub, ia]
    · show runA l (s.A (a • x)) = a • runA l (s.A x)
      rw [hs, is]
    · show ‖runA l (s.A x)‖ = ‖x‖
      rw [inn, hn]

theorem good_props {l : List (Step V)} {ψ : V} (h : Good l ψ) :
    ∀ s ∈ l, (∀ x y : V, s.A (x + y) = s.A x + s.A y) ∧ (∀ (a : ℂ) (x : V), s.A (a • x) = a • s.A x) ∧
      (∀ x : V, ‖s.A x‖ = ‖x‖) := by
  induction l generalizing ψ with
  | nil => intro s hs; simp at hs
  | cons t l ih =>
    intro s hs
    obtain ⟨ha, hsm, hn, -, -, -, hg⟩ := h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨ha, hsm, hn⟩
    · exact ih hg s hs

theorem runE_norm {l : List (Step V)} {ψ : V} (h : Good l ψ) : ‖runE l ψ‖ = ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨-, -, -, -, hE, -, hg⟩ := h
    show ‖runE l (s.E ψ)‖ = ‖ψ‖
    rw [ih hg, hE]

theorem phase_norm {l : List (Step V)} {ψ : V} (h : Good l ψ) : ‖phase l‖ = 1 := by
  induction l generalizing ψ with
  | nil => simp [phase]
  | cons s l ih =>
    obtain ⟨-, -, -, hc, -, -, hg⟩ := h
    show ‖s.c * phase l‖ = 1
    rw [norm_mul, hc, ih hg, one_mul]

/-- **The telescope.** -/
theorem telescope {l : List (Step V)} {ψ : V} (h : Good l ψ) :
    ‖runA l ψ - phase l • runE l ψ‖ ≤ err l * ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => simp [runA, runE, phase, err]
  | cons s l ih =>
    obtain ⟨ha, hs, hn, hc, hE, hstep, hg⟩ := h
    obtain ⟨lsub, lsmul, lnorm⟩ := runA_lin l (good_props hg)
    show ‖runA l (s.A ψ) - (s.c * phase l) • runE l (s.E ψ)‖ ≤ (s.δ + err l) * ‖ψ‖
    have e1 : runA l (s.A ψ) - (s.c * phase l) • runE l (s.E ψ) =
        runA l (s.A ψ - s.c • s.E ψ) + s.c • (runA l (s.E ψ) - phase l • runE l (s.E ψ)) := by
      rw [lsub, lsmul, smul_sub, mul_smul]
      abel
    rw [e1]
    calc ‖runA l (s.A ψ - s.c • s.E ψ) + s.c • (runA l (s.E ψ) - phase l • runE l (s.E ψ))‖
        ≤ ‖runA l (s.A ψ - s.c • s.E ψ)‖ + ‖s.c • (runA l (s.E ψ) - phase l • runE l (s.E ψ))‖ :=
          norm_add_le _ _
      _ = ‖s.A ψ - s.c • s.E ψ‖ + ‖runA l (s.E ψ) - phase l • runE l (s.E ψ)‖ := by
          rw [lnorm, norm_smul, hc, one_mul]
      _ ≤ s.δ * ‖ψ‖ + err l * ‖s.E ψ‖ := add_le_add hstep (ih hg)
      _ = (s.δ + err l) * ‖ψ‖ := by rw [hE]; ring

end Shor.VE2.Tele
