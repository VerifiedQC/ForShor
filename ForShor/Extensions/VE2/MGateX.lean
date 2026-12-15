/-
Provenance (VE-2, D1 = extension-local MGateX, minimal design; by hand). ForShor's `MGate` / `MLowGate`
(`Framework/AbstractMachine/{MGate,MLowGate}.lean`, semantics `Framework/Semantics/MSemantics.lean`,
`Implementation/Readout/Lowering.lean`) plus ONE constructor.
-/
import ForShor.Extensions.W1.Proofs.RunLow

/-!
# `MGateX`: ForShor's measurement language plus one record-controlled constructor

`MGateX` is `MGate`'s four constructors plus `ffLow f`: on the branch at record `r` it applies the `LowGate`
`f r`, so its clause is exactly the one `MGate.ffPhase` already has (`fun r => evalL (Phase q (ffAngle j r)) (ψ r)`),
with `f` free. `MLowGateX` is `MLowGate` plus the same `ffLow`. Nothing else is new: the states (`MState`),
`MState.init`, `recordProb`, `measureResetBranch` (and its Born lemmas) are ForShor's.

The constructor takes a `LowGate` rather than a `Gate` because `Gate` has no arbitrary-angle phase: the readout
cutoff's truncated feed-forward angle needs `LowGate.Phase`, as `ffPhase` does. Record-controlled `Gate`
corrections (the measured erase's address phase, the measured U4 fix-up) enter as their classical lowering
`lowC G`, which evaluates as `G` on every state (`evalL_lowC`); with a last-outcome selector this is ForShor's
`Readout.condOnLast` (`ffLow_lowC_last`), so ForShor's `deferred_measurement` applies verbatim.

* `MGate.toX`, `eval_toX`: the embedding is structural and preserves `eval` (`rfl` per constructor).
* `MLowGate.toX`, `evalL_toX`: the same for the lowered language.
* `ffPhase_eq_ffLow`: `ffPhase q j` is `ffLow (fun r => Phase q (ffAngle j r))`.
* `ffAngleWin`: the feed-forward angle over an arbitrary slot window (offset `o`, cutoff `c`); `ffPhaseWin`
  its `ffLow`. With `o = 0` and `c ≥ j` it is `ffAngle` (`ffAngleWin_full`).
-/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

/-- ForShor's `MGate` plus the record-controlled `LowGate` `ffLow`. -/
inductive MGateX : Type
  | unitary (g : Gate) : MGateX
  | seq (a b : MGateX) : MGateX
  | measureReset (q : ℕ) : MGateX
  | ffPhase (q j : ℕ) : MGateX
  | ffLow (f : Record → LowGate) : MGateX

/-- ForShor's `MLowGate` plus `ffLow`. -/
inductive MLowGateX : Type
  | unitary (g : LowGate) : MLowGateX
  | seq (a b : MLowGateX) : MLowGateX
  | measureReset (q : ℕ) : MLowGateX
  | ffPhase (q j : ℕ) : MLowGateX
  | ffLow (f : Record → LowGate) : MLowGateX

/-- The embedding of `MGate`. -/
def _root_.Shor.MGate.toX : MGate → MGateX
  | .unitary g => .unitary g
  | .seq a b => .seq a.toX b.toX
  | .measureReset q => .measureReset q
  | .ffPhase q j => .ffPhase q j

/-- The embedding of `MLowGate`. -/
def _root_.Shor.MLowGate.toX : MLowGate → MLowGateX
  | .unitary g => .unitary g
  | .seq a b => .seq a.toX b.toX
  | .measureReset q => .measureReset q
  | .ffPhase q j => .ffPhase q j

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- Branching semantics: ForShor's `MGate.eval` clauses, plus `ffLow`. -/
noncomputable def MGateX.eval [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] :
    MGateX → MState qs → MState qs
  | .unitary g, ψ => fun r => qs.eval g (ψ r)
  | .seq a b, ψ => MGateX.eval b (MGateX.eval a ψ)
  | .measureReset q, ψ => fun r =>
      if h : r = [] then 0 else measureResetBranch q (r.getLast h) (ψ r.dropLast)
  | .ffPhase q j, ψ => fun r => LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)) (ψ r)
  | .ffLow f, ψ => fun r => LowerGateClass.evalL (f r) (ψ r)

/-- Branching semantics of the lowered language: ForShor's `MLowGate.eval` clauses, plus `ffLow`. -/
noncomputable def MLowGateX.eval [LowerGateClass qs] [MeasureClass qs] : MLowGateX → MState qs → MState qs
  | .unitary g, ψ => fun r => LowerGateClass.evalL g (ψ r)
  | .seq a b, ψ => MLowGateX.eval b (MLowGateX.eval a ψ)
  | .measureReset q, ψ => fun r =>
      if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast)
  | .ffPhase q j, ψ => fun r => LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)) (ψ r)
  | .ffLow f, ψ => fun r => LowerGateClass.evalL (f r) (ψ r)

/-- **The embedding preserves the semantics.** -/
theorem eval_toX [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (g : MGate) (ψ : MState qs) :
    g.toX.eval ψ = g.eval ψ := by
  induction g generalizing ψ with
  | unitary g => rfl
  | seq a b iha ihb =>
    show b.toX.eval (a.toX.eval ψ) = b.eval (a.eval ψ)
    rw [iha, ihb]
  | measureReset q => rfl
  | ffPhase q j => rfl

/-- **The lowered embedding preserves the semantics.** -/
theorem evalL_toX [LowerGateClass qs] [MeasureClass qs] (g : MLowGate) (ψ : MState qs) :
    g.toX.eval ψ = g.eval ψ := by
  induction g generalizing ψ with
  | unitary g => rfl
  | seq a b iha ihb =>
    show b.toX.eval (a.toX.eval ψ) = b.eval (a.eval ψ)
    rw [iha, ihb]
  | measureReset q => rfl
  | ffPhase q j => rfl

variable [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

theorem ffPhase_eq_ffLow (q j : ℕ) (ψ : MState qs) :
    (MGateX.ffPhase q j).eval ψ = (MGateX.ffLow (fun r => LowGate.Phase q (ffAngle j r))).eval ψ := rfl

@[simp] theorem eval_ffLow (f : Record → LowGate) (ψ : MState qs) (r : Record) :
    (MGateX.ffLow f).eval ψ r = LowerGateClass.evalL (f r) (ψ r) := rfl

@[simp] theorem eval_seq (a b : MGateX) (ψ : MState qs) : (MGateX.seq a b).eval ψ = b.eval (a.eval ψ) := rfl

@[simp] theorem eval_unitary (g : Gate) (ψ : MState qs) (r : Record) :
    (MGateX.unitary g).eval ψ r = qs.eval g (ψ r) := rfl

end Semantics

/-! ## Record-controlled `Gate` corrections -/

section Classical

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- A classical `Gate` (X/H/CNOT/Toffoli and their compositions), as a `LowGate`: its lowering through `L`. -/
def lowC (L : PhaseProductLowerer) (G : Gate) (hc : Classical G) : LowGate :=
  L.lowerGate G (classical_ws L G hc)

theorem evalL_lowC {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    {L : PhaseProductLowerer} (hL : L.policy.Admissible) (G : Gate) (hc : Classical G)
    (ψ : qs.State) : LowerGateClass.evalL (qs := qs) (lowC L G hc) ψ = qs.eval G ψ :=
  PhaseProductLowerer.lowerGate_correct qs L hL G _ ψ (classical_clean L G hc _ ψ)

/-- A last-outcome-controlled classical correction is ForShor's `Readout.condOnLast`, so ForShor's
`deferred_measurement` applies to it. -/
theorem ffLow_lowC_last {L : PhaseProductLowerer} (hL : L.policy.Admissible) (U : Bool → Gate)
    (hc : ∀ b, Classical (U b)) (ψ : MState qs) :
    (MGateX.ffLow (fun r => lowC L (U (r.getLastD false)) (hc _))).eval ψ = Readout.condOnLast U ψ := by
  funext r
  exact evalL_lowC hL _ _ _

end Classical

/-! ## Feed-forward angles over a slot window -/

/-- The feed-forward angle of round `j` reading only the slots `o + i` for `max(0, j − c) ≤ i < j` (offset `o`,
cutoff `c`): `−Σ bit(rec (o+i)) / 2^(j−i)`. `ffAngle` is `o = 0`, `c ≥ j`. -/
def ffAngleWin (o c j : ℕ) (rec : Record) : Angle :=
  -(∑ i ∈ Finset.Ico (j - c) j, (if rec.getD (o + i) false then (1 : ℚ) else 0) / 2 ^ (j - i))

theorem ffAngleWin_full {c j : ℕ} (hc : j ≤ c) (rec : Record) : ffAngleWin 0 c j rec = ffAngle j rec := by
  unfold ffAngleWin ffAngle
  rw [show j - c = 0 by omega, Finset.range_eq_Ico]
  simp

/-- The windowed feed-forward phase on qubit `q`. -/
def ffPhaseWin (q o c j : ℕ) : MGateX := .ffLow (fun r => LowGate.Phase q (ffAngleWin o c j r))

end Shor.VE2

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.eval_toX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.eval_toX
