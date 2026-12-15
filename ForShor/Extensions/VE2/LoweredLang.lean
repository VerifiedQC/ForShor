/-
Provenance (VE-2 Q1, lane VE-Q1, owner decision D8: IF-native lowered circuit; by hand). The primitive set is IF's
native one: Qualtran's temporary `And` (4 T) and its measured adjoint (`And().adjoint()`, 0 T, one measurement and
a classically controlled CZ), Clifford gates, dyadic rotation words from IF's `DYADIC_WORD_POOL` (their T counts are
`TCount.wordT`, their accuracy is the labelled hypothesis H_syn, D5), measurements and record-controlled CZ /
rotations. The `MLowGateX` semantics is lane ve's (`VE2/MGateX`).
-/
import ForShor.Extensions.VE2.Setup
import ForShor.Extensions.VE2.TCountData

/-!
# IF's native lowered language (Q1, decision-independent layer)

A native program is a `List NOp`. Every primitive has
* its **measured semantics** `NOp.toX : NOp → MLowGateX` (IF's circuit as executed: a measured AND-adjoint is
  `H t; measure-reset t; CZ(c₁, c₂)` on outcome `1`);
* its **coherent semantics** `NOp.coh : NOp → LowGate` (the measured AND-adjoint read as the Toffoli it undoes);
* its **T cost under IF's convention** `NOp.tcost` (computed AND `4`, measured AND-adjoint `0`, rotation word `j`:
  `TCount.wordT j`, Clifford `0`);
* its **qubits** `NOp.qubits`, for the allocation count.

`When f o` runs `o` only on records with `f r = true`. Guards must read fixed record slots (positions that do not
move as the record grows); a measurement inside a guard is always performed (on a clean qubit when skipped).

**Generic claim.** `PureAndClaim`: on a pure program (no measurement other than AND-adjoints, no record control)
whose AND-adjoints meet their precondition (`AndOK`: before each, the coherent state lies in the span of kets whose
target holds the AND of its controls), every branch of the measured circuit is `2^{-s/2}` times the coherent one,
`s` the number of AND-adjoints: the AND outcome slots are an outcome-independent aux block.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- IF's native primitives. `and c₁ c₂ t v₁ v₂`: `t ⊕= [c₁ = v₁] ∧ [c₂ = v₂]` on a clean `t` (Qualtran `And(v₁, v₂)`). -/
inductive NOp : Type
  | x (q : ℕ)
  | cx (c t : ℕ)
  | cz (a b : ℕ)
  | h (q : ℕ)
  | rot (q j : ℕ) (ng : Bool)
  | and (c₁ c₂ t : ℕ) (v₁ v₂ : Bool)
  | andAdj (c₁ c₂ t : ℕ) (v₁ v₂ : Bool)
  | meas (q : ℕ)
  | ffz (f : Record → Bool) (a b : ℕ)
  | ffrot (f : Record → Bool) (q j : ℕ) (ng : Bool)
  | When (f : Record → Bool) (o : NOp)

/-! ## Low-level building blocks -/

/-- `X q` unless `v` (a control active on value `v`). -/
def xIf (v : Bool) (q : ℕ) : LowGate := if v then LowGate.id else LowGate.X q

/-- `CZ a b`, as the diagonal Clifford `S_a S_b CNOT(a,b) S†_b CNOT(a,b)` (`CP(θ) = P(θ/2)_a P(θ/2)_b CX P(−θ/2)_b CX`
at `θ = π`, IF's gradient docstring). -/
def czL (a b : ℕ) : LowGate :=
  LowGate.Phase a (1 / 2) ;; LowGate.Phase b (1 / 2) ;; LowGate.CNOT a b ;; LowGate.Phase b (-1 / 2) ;;
    LowGate.CNOT a b

/-- The temporary AND as a Toffoli with value-`v` controls. -/
def andL (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) : LowGate :=
  xIf v₁ c₁ ;; xIf v₂ c₂ ;; LowGate.Toffoli c₁ c₂ t ;; xIf v₂ c₂ ;; xIf v₁ c₁

/-- The AND-adjoint's outcome-1 correction: `CZ` on the value-`v` controls. -/
def andFixL (c₁ c₂ : ℕ) (v₁ v₂ : Bool) : LowGate :=
  xIf v₁ c₁ ;; xIf v₂ c₂ ;; czL c₁ c₂ ;; xIf v₂ c₂ ;; xIf v₁ c₁

/-- The rotation word `j`: `Phase(±2/2^j)` (units of `π`), i.e. `e^{±2πi/2^j}` on `|1⟩`. -/
def rotAngle (j : ℕ) (ng : Bool) : Angle := (if ng then -2 else 2) / 2 ^ j

/-- Run an `MLowGateX` only on records with `f r` (every measurement is still performed). -/
def guard (f : Record → Bool) : MLowGateX → MLowGateX
  | .unitary g => .ffLow fun r => if f r then g else LowGate.id
  | .seq a b => .seq (guard f a) (guard f b)
  | .measureReset q => .measureReset q
  | .ffPhase q j => .ffLow fun r => if f r then LowGate.Phase q (ffAngle j r) else LowGate.id
  | .ffLow g => .ffLow fun r => if f r then g r else LowGate.id

/-! ## Semantics -/

/-- **The measured semantics** (IF's circuit as executed). -/
def NOp.toX : NOp → MLowGateX
  | .x q => .unitary (LowGate.X q)
  | .cx c t => .unitary (LowGate.CNOT c t)
  | .cz a b => .unitary (czL a b)
  | .h q => .unitary (LowGate.H q)
  | .rot q j ng => .unitary (LowGate.Phase q (rotAngle j ng))
  | .and c₁ c₂ t v₁ v₂ => .unitary (andL c₁ c₂ t v₁ v₂)
  | .andAdj c₁ c₂ t v₁ v₂ =>
      .seq (.unitary (LowGate.H t)) (.seq (.measureReset t)
        (.ffLow fun r => if r.getLastD false then andFixL c₁ c₂ v₁ v₂ else LowGate.id))
  | .meas q => .measureReset q
  | .ffz f a b => .ffLow fun r => if f r then czL a b else LowGate.id
  | .ffrot f q j ng => .ffLow fun r => if f r then LowGate.Phase q (rotAngle j ng) else LowGate.id
  | .When f o => guard f o.toX

/-- **The coherent semantics**: a measured AND-adjoint is the Toffoli it undoes. Measurements and record-controlled
operations have no coherent reading (identity); they are excluded by `Pure`. -/
def NOp.coh : NOp → LowGate
  | .x q => LowGate.X q
  | .cx c t => LowGate.CNOT c t
  | .cz a b => czL a b
  | .h q => LowGate.H q
  | .rot q j ng => LowGate.Phase q (rotAngle j ng)
  | .and c₁ c₂ t v₁ v₂ => andL c₁ c₂ t v₁ v₂
  | .andAdj c₁ c₂ t v₁ v₂ => andL c₁ c₂ t v₁ v₂
  | .meas _ => LowGate.id
  | .ffz _ _ _ => LowGate.id
  | .ffrot _ _ _ _ => LowGate.id
  | .When _ o => o.coh

/-- No measurement other than AND-adjoints, no record control. -/
def NOp.Pure : NOp → Prop
  | .meas _ => False
  | .ffz _ _ _ => False
  | .ffrot _ _ _ _ => False
  | .When _ _ => False
  | _ => True

/-- Record slots written. -/
def NOp.numMeas : NOp → ℕ
  | .andAdj .. => 1
  | .meas _ => 1
  | .When _ o => o.numMeas
  | _ => 0

/-- **T cost under IF's convention** (`TCount`'s header): computed AND 4, measured AND-adjoint 0, a rotation word or a
record-controlled one (worst case) `wordT j`, Clifford 0. -/
def NOp.tcost : NOp → ℕ
  | .and .. => 4
  | .rot _ j _ => TCount.wordT j
  | .ffrot _ _ j _ => TCount.wordT j
  | .When _ o => o.tcost
  | _ => 0

/-- The qubits an operation acts on. -/
def NOp.qubits : NOp → List ℕ
  | .x q => [q]
  | .cx c t => [c, t]
  | .cz a b => [a, b]
  | .h q => [q]
  | .rot q _ _ => [q]
  | .and c₁ c₂ t _ _ => [c₁, c₂, t]
  | .andAdj c₁ c₂ t _ _ => [c₁, c₂, t]
  | .meas q => [q]
  | .ffz _ a b => [a, b]
  | .ffrot _ q _ _ => [q]
  | .When _ o => o.qubits

/-- A native program. -/
abbrev NProg := List NOp

namespace NProg

/-- Measured semantics of a program. -/
def toX : NProg → MLowGateX
  | [] => .unitary LowGate.id
  | o :: p => .seq o.toX (toX p)

/-- Coherent semantics of a program. -/
def coh : NProg → LowGate
  | [] => LowGate.id
  | o :: p => o.coh ;; coh p

def Pure (p : NProg) : Prop := ∀ o ∈ p, o.Pure

def numMeas (p : NProg) : ℕ := (p.map NOp.numMeas).sum

/-- **T count of a program under IF's convention.** -/
def tcost (p : NProg) : ℕ := (p.map NOp.tcost).sum

/-- The qubits a program touches. -/
def support (p : NProg) : Finset ℕ := (p.flatMap NOp.qubits).toFinset

/-- **Helpers of a component** under IF's convention: the qubits it touches outside its interface (the qubits live in
the caller). -/
def helpers (p : NProg) (iface : Finset ℕ) : ℕ := (p.support \ iface).card

/-- Guard every operation. -/
def when (f : Record → Bool) (p : NProg) : NProg := p.map (NOp.When f)

theorem tcost_append (p q : NProg) : tcost (p ++ q) = tcost p + tcost q := by
  simp [tcost]

theorem tcost_when (f : Record → Bool) (p : NProg) : tcost (when f p) = tcost p := by
  simp [tcost, when, Function.comp_def, NOp.tcost]

theorem numMeas_append (p q : NProg) : numMeas (p ++ q) = numMeas p + numMeas q := by
  simp [numMeas]

theorem support_append (p q : NProg) : support (p ++ q) = support p ∪ support q := by
  simp [support, List.toFinset_append]

end NProg

/-! ## The AND-adjoint precondition and the generic claim -/

section Generic

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- The basis condition under which a (measured) AND-adjoint is valid: the target holds the AND. -/
def AndHolds (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (b : qs.Basis) : Prop :=
  RegEncoding.bit t b = (decide (RegEncoding.bit c₁ b = v₁) && decide (RegEncoding.bit c₂ b = v₂))

/-- Every AND-adjoint of `p` meets its precondition along the coherent run from `φ`: its three qubits are
distinct and the coherent state lies in the span of the kets whose target holds the AND. -/
def AndOK : NProg → qs.State → Prop
  | [], _ => True
  | o :: p, φ =>
      (match o with
        | .andAdj c₁ c₂ t v₁ v₂ =>
            c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ CleanClosure (AndHolds (qs := qs) c₁ c₂ t v₁ v₂) φ
        | _ => True) ∧
      AndOK p (LowerGateClass.evalL o.coh φ)

variable (qs) in
/-- **Generic claim (measured AND-adjoints are an aux block).** For a pure program `p` with `s` AND-adjoints, from a
branching state supported on records of length `k` whose branches satisfy `AndOK p`: the branch at `r ++ z`
(`|r| = k`, `|z| = s`) is `2^{-s/2}` times the coherent run of the branch at `r`, and every other branch is zero. -/
def PureAndClaim : Prop :=
  ∀ (p : NProg), p.Pure → ∀ (k : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ k → ψ r = 0) →
    (∀ r, AndOK p (ψ r)) →
    (∀ r z : Record, r.length = k → z.length = p.numMeas →
      (p.toX).eval ψ (r ++ z) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • LowerGateClass.evalL p.coh (ψ r)) ∧
    (∀ x : Record, x.length ≠ k + p.numMeas → (p.toX).eval ψ x = 0)

end Generic

end Shor.VE2.Native
