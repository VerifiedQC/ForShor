import ForShor.Lowering.Tree.Channel

/-!
# Operator-norm error up to a global phase

A synthesised `Clifford+T` word has determinant a power of `ω = e^{iπ/4}`. So for an angle that
is not a multiple of `π/4`, no word is close to the ideal rotation in operator norm with a FIXED
phase. It is close only up to a global phase. A global phase is unobservable: it cancels in every
outcome probability. This module states the up-to-phase error (`OpNormErrUpToPhase`) and proves
that it gives the same channel-level ledger item as the fixed-phase one
(`errSound_of_opNorm_phase`, next to `errSound_of_opNorm`).

The single definition here is shared: every rotation item in the lowering tree is stated
against it.
-/

namespace ForShor.Lowering.Tree
open Shor

section Phase
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

variable (qs) in
/-- Operator-norm error up to a global phase: some unit scalar `z` with
`‖u ψ - z • û ψ‖ ≤ ε‖ψ‖` for every `ψ`. -/
def OpNormErrUpToPhase (ε : ℚ) (u û : LowGate) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : qs.State,
    ‖LowerGateClass.evalL u ψ - z • LowerGateClass.evalL û ψ‖ ≤ ε * ‖ψ‖

/-- A fixed-phase bound is an up-to-phase bound (phase `1`). -/
theorem OpNormErr.upToPhase {ε : ℚ} {u û : LowGate} (h : OpNormErr qs ε u û) :
    OpNormErrUpToPhase qs ε u û :=
  ⟨1, by simp, fun ψ => by simpa using h ψ⟩

/-- A gate is within `0` of itself times any unit phase it carries: if `u` acts as `z • û`, the
up-to-phase error is zero. -/
theorem opNormErrUpToPhase_of_eq_smul {u û : LowGate} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ ψ : qs.State, LowerGateClass.evalL u ψ = z • LowerGateClass.evalL û ψ) :
    OpNormErrUpToPhase qs 0 u û :=
  ⟨z, hz, fun ψ => by simp [h ψ]⟩

theorem eval_smul_phase (P : MLowGate) (a : ℂ) (ψ : MState qs) :
    P.eval (a • ψ) = a • P.eval ψ := by
  induction P generalizing ψ with
  | unitary g => funext r; exact LowerGateClass.evalL_smul g a (ψ r)
  | seq p q ihp ihq => simp only [MLowGate.eval]; rw [ihp, ihq]
  | measureReset p =>
    funext r
    simp only [MLowGate.eval, Pi.smul_apply]
    split
    · simp
    · exact sf_mrb_smul p _ _ _
  | ffPhase p j => funext r; exact LowerGateClass.evalL_smul _ _ _

theorem delta_smul_phase (ρ : Record) (a : ℂ) (φ : qs.State) :
    sf_delta ρ (a • φ) = a • sf_delta ρ φ := by
  funext r; by_cases h : r = ρ <;> simp [sf_delta, h]

/-- The record readout is linear, so a global phase on the input is a global phase on every
component. -/
theorem C_smul_phase (c : MLowGate) (ρ r : Record) (a : ℂ) (φ : qs.State) :
    sf_C c ρ r (a • φ) = a • sf_C c ρ r φ := by
  rw [sf_C_eq, sf_C_eq, delta_smul_phase, eval_smul_phase]; rfl

theorem norm_C_phase (c : MLowGate) (ρ r : Record) {z : ℂ} (hz : ‖z‖ = 1) (φ : qs.State) :
    ‖sf_C c ρ r (z • φ)‖ = ‖sf_C c ρ r φ‖ := by
  rw [C_smul_phase, norm_smul, hz, one_mul]

theorem uni_claim_phase (U : LowUnitary qs) {ε : ℚ} {u û : LowGate}
    (h : OpNormErrUpToPhase qs ε u û) (c : MLowGate) (T : Finset Record) :
    ∀ (b : Branch qs), b.Nn →
    ∑ r ∈ T, |(evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r|
      ≤ 2 * ε * b.mass := by
  obtain ⟨z, hz, hb⟩ := h
  intro b
  induction b with
  | nil => intro _; simp [evalCh, sf_evalCh_nil, sf_pr_nil, Branch.mass]
  | cons l b ih =>
    intro hbn
    have hl := hbn l (by simp)
    have ih' := ih (fun x hx => hbn x (by simp [hx]))
    have e1 : ∀ v : LowGate, evalCh (.unitary v) (l :: b)
        = ⟨l.w, l.rcd, LowerGateClass.evalL v l.st⟩ :: evalCh (.unitary v) b := fun v => rfl
    have key : ∀ v : LowGate, evalCh c (evalCh (.unitary v) (l :: b))
        = evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL v l.st⟩] ++ evalCh c (evalCh (.unitary v) b) :=
      fun v => by rw [e1 v]; exact sf_evalCh_cons c _ _
    simp only [key, sf_pr_append]
    have hhead : ∑ r ∈ T, |(evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r|
        ≤ l.w * (2 * ε * ‖l.st‖ ^ 2) := by
      simp_rw [sf_pr_leaf, ← norm_C_phase c l.rcd _ hz (LowerGateClass.evalL û l.st), ← mul_sub,
        abs_mul, abs_of_nonneg (Rat.cast_nonneg.2 hl : (0:ℝ) ≤ l.w)]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.2 hl)
      have hn : ‖z • LowerGateClass.evalL (qs := qs) û l.st‖ ≤ ‖l.st‖ := by
        rw [norm_smul, hz, one_mul, U.norm_eval]
      have := sf_leaf_est U c l.rcd (LowerGateClass.evalL u l.st)
        (z • LowerGateClass.evalL û l.st) ‖l.st‖ (ε * ‖l.st‖) (U.norm_eval _ _).le hn
        (hb l.st) T
      linarith
    have hsum : ∑ r ∈ T, |((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          + (evalCh c (evalCh (.unitary u) b)).pr r)
          - ((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r
          + (evalCh c (evalCh (.unitary û) b)).pr r)|
        ≤ ∑ r ∈ T, (|(evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r|
          + |(evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r|) := by
      apply Finset.sum_le_sum; intro r _
      calc _ = |((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r)
          + ((evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [Finset.sum_add_distrib] at hsum
    rw [sf_mass_cons]
    have : (l.w : ℝ) * (2 * ε * ‖l.st‖ ^ 2) + 2 * ε * Branch.mass b
        = 2 * ε * ((l.w : ℝ) * ‖l.st‖ ^ 2 + Branch.mass b) := by ring
    linarith

theorem uni_step_phase (U : LowUnitary qs) {ε : ℚ} {u û : LowGate}
    (h : OpNormErrUpToPhase qs ε u û) (b : Branch qs) (hb : b.Nn) (c : MLowGate) :
    tvB (evalCh c (evalCh (.unitary u) b)) (evalCh c (evalCh (.unitary û) b)) ≤ ε * b.mass := by
  unfold tvB
  have := uni_claim_phase U h c
    ((evalCh c (evalCh (.unitary u) b)).map (·.rcd)
      ++ (evalCh c (evalCh (.unitary û) b)).map (·.rcd)).toFinset b hb
  linarith

/-- **The rotation item, up to phase.** An operator-norm bound against the ideal that holds only
up to a global phase gives the same `OperatorNorm` item at the channel cost environment as a
fixed-phase bound: the phase cancels in every outcome probability. -/
theorem errSound_of_opNorm_phase (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) {u : LowGate} (h : OpNormErrUpToPhase qs ε u (idealLow f u)) :
    (channelCostEnv E₀ U f fm hf).errSound [⟨name, ErrUnit.OperatorNorm, ε⟩] (.unitary u) := by
  show Close qs (ledgerTV [⟨name, ErrUnit.OperatorNorm, ε⟩]) (.unitary u) (idealM f fm (.unitary u))
  intro x c hx
  have h1 := uni_step_phase U h x hx c
  have hl : ledgerTV [⟨name, ErrUnit.OperatorNorm, ε⟩] = 2 * ε := by simp [ledgerTV]
  rw [hl]
  have := mul_nonneg (show (0:ℝ) ≤ ε by exact_mod_cast hε) (sf_mass_nonneg hx)
  simp only [idealM] at h1 ⊢
  push_cast
  nlinarith

end Phase
end ForShor.Lowering.Tree
