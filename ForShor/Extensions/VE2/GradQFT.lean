import ForShor.Extensions.VE2.Budget
import ForShor.ShorVerification.Framework.Semantics.LowGateSemantics
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# VE-2 parity-gradient QFT: the circuit and its truncation bound (statement layer, VE-P18; VE2_STATUS item 4, V5b')

**IF source of truth** (read-only): IF `coherent_qft_search.2026-10-09T081700Z/gradient/gradient_qft.2026-10-09T084000Z.py`
(`GradientQFT(n, b, B)`), `PROOF.2026-10-09T085500Z.md` (Park and Ahn, arXiv:2203.07739, Circuit 1), and the census
`qft_error` (OB:43–48), which is VE2's `Budget.qftCensus`.

**The circuit**, on wires `qs = [q₀, …, q_{n−1}]`:
- `S` on every wire;
- the endpoint negative gradient on the first `b − 1` wires at positions `2, 3, …`;
- for each `i` in order: `H qᵢ`, a CNOT fan-out from `qᵢ` onto the next `b − 2` wires, the negative gradient on those
  wires at positions `3, 4, …`, and the inverse fan-out;
- `S` on every wire, then the endpoint gradient on the last `b − 1` wires, last wire first, at positions `2, 3, …`.

A negative gradient at position `p` is the single-wire phase `P(−2π/2^p)`. In IF it is kicked back exactly by the
shared phase-gradient catalyst (VE-P8, `VE2/Gradient`, `VE2/Proofs/Grad`). Here it is the `LowGate.Phase` it
realises (`Angle` is in units of `π`).

**Convention** (IF, positive Fourier, with the final bit reversal):
- the input register is the wires read with `q₀` as the most significant bit: `revReg R`, LSB first;
- the output register is the wires with `qₖ` as bit `k`: `R`.

`QFTRevOp R` is the specification: `|x⟩_{revReg R} ↦ 2^{−n/2} Σ_y ω^{xy} |y⟩_R`.

**The bound** (PROOF.md): with the centred global phase `e^{iπe}`, `e = qftCensus n b`,
`‖U_b − e^{iπe}·F‖ ≤ π·e`. For `b ≥ n + 1`, `e = 0` and the circuit is exact.

Lane ve2 `sanity/pgqft_check.py` simulates this transcription for `n ≤ 6`, `3 ≤ b ≤ n + 2`. The circuit is exact at
`b ≥ n + 1`, and the centred bound holds in every case (maximum ratio 0.9998, so the bound is tight).
-/

namespace Shor.VE2.GradQFT

open Shor

/-- The negative gradient: `P(−2π/2^p)` on the first wire, `P(−2π/2^(p+1))` on the next, and so on. -/
def negGrad : List ℕ → ℕ → LowGate
  | [], _ => .id
  | q :: qs, p => .Phase q (-(2 : ℚ) / 2 ^ p) ;; negGrad qs (p + 1)

/-- `S = P(π/2)` on every wire. -/
def sLayer : List ℕ → LowGate
  | [] => .id
  | q :: qs => .Phase q (1 / 2) ;; sLayer qs

/-- CNOT fan-out from `c` onto `ts`, in order. -/
def fanout (c : ℕ) : List ℕ → LowGate
  | [] => .id
  | t :: ts => .CNOT c t ;; fanout c ts

/-- The inverse fan-out (reverse order). -/
def unfanout (c : ℕ) : List ℕ → LowGate
  | [] => .id
  | t :: ts => unfanout c ts ;; .CNOT c t

/-- The interior parity rows: for each wire `q` with remaining wires `rest`, `H q`, then fan-out, gradient at 3 and
inverse fan-out on `rest.take (b − 2)`. -/
def rows (b : ℕ) : List ℕ → LowGate
  | [] => .id
  | q :: rest =>
    let js := rest.take (b - 2)
    .H q ;; fanout q js ;; negGrad js 3 ;; unfanout q js ;; rows b rest

/-- **IF's parity-gradient QFT** at precision `b` on wires `qs`. -/
def pgQFT (qs : List ℕ) (b : ℕ) : LowGate :=
  sLayer qs ;; negGrad (qs.take (b - 1)) 2 ;; rows b qs ;; sLayer qs ;; negGrad (qs.reverse.take (b - 1)) 2

/-- The wires read in reverse order (the QFT's input register). -/
def revReg (R : Reg) : Reg := ⟨R.qubits.reverse, List.nodup_reverse.mpr R.nodup⟩

/-- **Specification**: the positive QFT with IF's final bit reversal, `|x⟩_{revReg R} ↦ 2^{−n/2} Σ_y ω^{xy}|y⟩_R`. -/
structure QFTRevOp (qs : QSemantics) [RegEncoding qs.Basis] (R : Reg) where
  op : qs.State → qs.State
  op_add : ∀ ψ χ, op (ψ + χ) = op ψ + op χ
  op_smul : ∀ (a : ℂ) ψ, op (a • ψ) = a • op ψ
  op_ket : ∀ b : qs.Basis, op (qs.ket b) =
    ((1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ)) •
      ∑ y : Fin (2 ^ R.width),
        qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) b) y.1 • qs.ket (RegEncoding.writeNat R y.1 b)

/-- **Specification** of the inverse: `|y⟩_R ↦ 2^{−n/2} Σ_x ω^{−xy}|x⟩_{revReg R}`. -/
structure QFTRevInvOp (qs : QSemantics) [RegEncoding qs.Basis] (R : Reg) where
  op : qs.State → qs.State
  op_add : ∀ ψ χ, op (ψ + χ) = op ψ + op χ
  op_smul : ∀ (a : ℂ) ψ, op (a • ψ) = a • op ψ
  op_ket : ∀ b : qs.Basis, op (qs.ket b) =
    ((1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ)) •
      ∑ x : Fin (2 ^ R.width),
        (starRingEnd ℂ) (qftPhase (2 ^ R.width) x.1 (RegEncoding.toNat R b)) •
          qs.ket (RegEncoding.writeNat (revReg R) x.1 b)

/-- The centred error `e = qftCensus n b` as a real number. -/
noncomputable def census (n b : ℕ) : ℝ := ((Shor.VE2.Budget.qftCensus n b : ℚ) : ℝ)

/-! ## Claims (VE-P18) -/

/-- **C0, the specification is inhabited** (non-vacuity of C1–C2) in ForShor's standard model, for every register. -/
def QFTRevOpModelClaim : Prop := ∀ R : Reg, Nonempty (QFTRevOp Model.qs R)

/-- **C1, exact at full precision.** For `b ≥ max(3, n + 1)` the circuit is the bit-reversed positive QFT. -/
def PgQFTExactClaim : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (R : Reg) (b : ℕ),
    3 ≤ b → R.width + 1 ≤ b → ∀ (U : QFTRevOp qs R) (ψ : qs.State),
      LowerGateClass.evalL (pgQFT R.qubits b) ψ = U.op ψ

/-- **C2, truncation bound (main).** For `b ≥ 3`, with the centred phase `e^{iπe}`, the circuit is within `π·e`
of the specification in operator norm, on every state. -/
def PgQFTTruncClaim : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (R : Reg) (b : ℕ),
    3 ≤ b → ∀ (U : QFTRevOp qs R) (ψ : qs.State),
      ‖LowerGateClass.evalL (pgQFT R.qubits b) ψ
          - Complex.exp (((Real.pi * census R.width b : ℝ) : ℂ) * Complex.I) • U.op ψ‖
        ≤ Real.pi * census R.width b * ‖ψ‖

/-- **C3, the adjoint.** The adjoint circuit is within `π·e` of the inverse specification, with phase `e^{−iπe}`. -/
def PgQFTAdjClaim : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (R : Reg) (b : ℕ),
    3 ≤ b → ∀ (V : QFTRevInvOp qs R) (ψ : qs.State),
      ‖LowerGateClass.evalL (LowGate.adj (pgQFT R.qubits b)) ψ
          - Complex.exp (((-(Real.pi * census R.width b) : ℝ) : ℂ) * Complex.I) • V.op ψ‖
        ≤ Real.pi * census R.width b * ‖ψ‖

end Shor.VE2.GradQFT
