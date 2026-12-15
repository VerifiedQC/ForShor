import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# VE-2 phase leaves: abstract spec and the per-leaf allowance (statement layer, VE-P9)

Owner decision D4 (`scope/VE2_PLAN.md` §0): IF's phase sites U1, U2, U5 are stated **abstractly**, as "phase
`e^{2πiτ·xyz}` within allowance `η_site`", with the allowance table as data and the per-leaf allowance lemma proved.
IF's source tree enters only as data (`LeafRecords.lean`; the qubit count is VE-P10).

**IF source of truth** (read-only; tags of `scope/VARIANT_E_SPEC.md`):
* the leaf construction and its rounding certificate: IF `optimization_round_b.2026-10-09T000100Z/p04_n2/
  REPORT.2026-10-09T002800.md` ("Exact identity, including A<wx", "Deterministic rounding certificate"), candidate
  `candidate.2026-10-09T002100.py` (sha256 `55fe3a60…`);
* the per-leaf allowance and its use in the budget: PR "Deterministic phases, QFT, and catalyst"; OB:58–83
  (`phase_error`); SPEC §4 "Ephase".

**The leaf (arithmetic level).** Inputs: a signed `wx`-bit word `x` and a signed `wz`-bit word `z` (two's
complement, bit `j` has weight `sw w j`). Turn `τ`, encoder accumulator width `A`, row precision `b`.
1. Encoder: `C_j = ⌊2^A·frac(τ·w_j)⌋` (`encC`), `Y = (Σ_j z_j C_j) mod 2^A` (`encY`).
2. N2 rows: `f_i = frac(2^i Y / 2^A)` for `i < A`, else `0` (`fpart`); one half-weight row per `i < min(wx, A)`
   adding `½·s_i·(2x_i − 1)·f_i` (`s_i = −1` for the sign bit `i = wx − 1`), one correction row `−½·f_0`, and the
   parity phase `½·(⊕_{i < wx−1} q_i)` with `q_i = ⌊2 f_i⌋` (Z gates on `Y` bits). A row whose operand has more
   than `b` fractional bits (`A − i > b`) is rounded half up at `b` bits (`rowRound`).
3. The realised turn is `leafTurn`; the owed turn is `τ·X·Z` (`idealTurn`).

**Allowance** (`allowance`, turns): `2^(wx−1)·Σ_j δ_j + [∃ j, C_j ≠ 0]·(r + [A > b]) / 2^(b+2)`, with
`δ_j = frac(τ w_j) − C_j/2^A` and `r = #{i < min(wx, A) : A − i > b}`. The operator allowance is `2π` times it.

**Quantum level.** `DiagPhase qs`: a linear map acting on every basis ket as `exp(2πi·turn b)`. `Within ideal η`:
the turn is within `η` of `ideal` modulo whole turns, on every basis ket. The claims (`Claims` section) are `Prop`s
for the VE-P9 package; nothing here is proved except definitional well-formedness.
-/

namespace Shor.VE2.Leaf

open Shor

/-! ## Arithmetic leaf -/

/-- Signed weight of bit `j` of a `w`-bit two's-complement word: `2^j`, and `−2^(w−1)` for the top bit. -/
def sw (w j : ℕ) : ℤ := if j + 1 = w then -(2 ^ j : ℤ) else 2 ^ j

/-- The value of a `w`-bit two's-complement word with bits `x` (bits at `j ≥ w` are ignored). -/
def sval (w : ℕ) (x : ℕ → Bool) : ℤ := ((List.range w).map fun j => if x j then sw w j else 0).sum

/-- Encoder constant `C_j = ⌊2^A·frac(τ·w_j)⌋`. -/
def encC (τ : ℚ) (wz A j : ℕ) : ℕ := (⌊Int.fract (τ * (sw wz j : ℚ)) * 2 ^ A⌋).toNat

/-- Encoder residual `δ_j = frac(τ·w_j) − C_j / 2^A` (in `[0, 2^-A)`). -/
def encDelta (τ : ℚ) (wz A j : ℕ) : ℚ := Int.fract (τ * (sw wz j : ℚ)) - (encC τ wz A j : ℚ) / 2 ^ A

/-- The encoded word `Y = (Σ_j z_j C_j) mod 2^A`. -/
def encY (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) : ℕ :=
  ((List.range wz).map fun j => if z j then encC τ wz A j else 0).sum % 2 ^ A

/-- `f_i = frac(2^i·Y / 2^A)` for `i < A`, and `0` for `i ≥ A` (absent rows). -/
def fpart (A Y i : ℕ) : ℚ := if i < A then Int.fract ((2 ^ i * Y : ℚ) / 2 ^ A) else 0

/-- `q_i = ⌊2·f_i⌋`, the bit `Y_(A−1−i)`. -/
def qbit (A Y i : ℕ) : ℕ := (⌊2 * fpart A Y i⌋).toNat

/-- A row operand rounded half up at `b` bits when it has more than `b` fractional bits (`A − i > b`), else exact. -/
def rowRound (A b i : ℕ) (f : ℚ) : ℚ := if b < A - i then (⌊f * 2 ^ b + 1 / 2⌋ : ℚ) / 2 ^ b else f

/-- Row sign: `−1` for the sign bit `i = wx − 1`, else `+1`. -/
def rowSign (wx i : ℕ) : ℚ := if i + 1 = wx then -1 else 1

/-- The turn the N2 leaf realises on inputs `x`, `z` (IF p04_n2 "Exact identity"). -/
def leafTurn (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) : ℚ :=
  let Y := encY τ wz A z
  ((List.range (min wx A)).map fun i =>
      (1 / 2) * rowSign wx i * (2 * (if x i then 1 else 0) - 1) * rowRound A b i (fpart A Y i)).sum
    - (1 / 2) * rowRound A b 0 (fpart A Y 0)
    + ((((List.range (wx - 1)).map fun i => qbit A Y i).sum % 2 : ℕ) : ℚ) / 2

/-- The owed turn `τ·X·Z`. -/
def idealTurn (τ : ℚ) (wx wz : ℕ) (x z : ℕ → Bool) : ℚ := τ * (sval wx x : ℚ) * (sval wz z : ℚ)

/-- The number of rounded rows `r + [A > b]` (the correction row included). -/
def roundedRows (wx A b : ℕ) : ℕ :=
  ((List.range (min wx A)).filter fun i => b < A - i).length + if b < A then 1 else 0

/-- Some encoder constant is nonzero (otherwise the row stage is bypassed and has no rounding). -/
def encLive (τ : ℚ) (wz A : ℕ) : Bool := (List.range wz).any fun j => encC τ wz A j ≠ 0

/-- **Per-leaf allowance** in turns (PR "Deterministic phases"; OB:58–83). -/
def allowance (τ : ℚ) (wx wz A b : ℕ) : ℚ :=
  2 ^ (wx - 1) * ((List.range wz).map (encDelta τ wz A)).sum
    + if encLive τ wz A then (roundedRows wx A b : ℚ) / 2 ^ (b + 2) else 0

/-- Distance to the nearest integer (whole turns are invisible). -/
def distZ (q : ℚ) : ℚ := |q - round q|

/-! ## Quantum level: diagonal phase maps and the site spec -/

section Quantum

variable {qs : QSemantics}

/-- A linear map acting on every basis ket as the phase `exp(2πi·turn b)`. -/
structure DiagPhase (qs : QSemantics) where
  op : qs.State → qs.State
  op_add : ∀ ψ χ, op (ψ + χ) = op ψ + op χ
  op_smul : ∀ (a : ℂ) ψ, op (a • ψ) = a • op ψ
  turn : qs.Basis → ℚ
  op_ket : ∀ b, op (qs.ket b) = Complex.exp (2 * Real.pi * Complex.I * ((turn b : ℝ) : ℂ)) • qs.ket b

/-- `U` realises `ideal` within `η` turns on every basis ket, modulo whole turns. -/
def DiagPhase.Within (U : DiagPhase qs) (ideal : qs.Basis → ℚ) (η : ℚ) : Prop :=
  ∀ b, distZ (U.turn b - ideal b) ≤ η

/-- A phase leaf with its owed turn and its allowance. -/
structure LeafGate (qs : QSemantics) where
  gate : DiagPhase qs
  ideal : qs.Basis → ℚ
  eta : ℚ
  within : gate.Within ideal eta

/-- The leaves applied in list order (head first). -/
def opsComp (Ls : List (DiagPhase qs)) : qs.State → qs.State :=
  Ls.foldr (fun L f => f ∘ L.op) id

variable [RegEncoding qs.Basis]

/-- The **unsigned PTP site turn** `τ·x·y·z` (IF U1: τ = +1/N on (data, angle, work); U5: τ = −1/N on
(dc, angle5, work)). -/
def ptpTurn (X Y Z : Reg) (τ : ℚ) (b : qs.Basis) : ℚ :=
  τ * (RegEncoding.toNat X b : ℚ) * (RegEncoding.toNat Y b : ℚ) * (RegEncoding.toNat Z b : ℚ)

/-- The **unsigned PP site turn** `τ·t·j` (IF U2: τ = N/2^(m+n+1) on (work, dc)). -/
def ppTurn (T J : Reg) (τ : ℚ) (b : qs.Basis) : ℚ :=
  τ * (RegEncoding.toNat T b : ℚ) * (RegEncoding.toNat J b : ℚ)

/-- **Abstract phase-site spec** (D4): the site `U` is the phase `e^{2πi·ideal}` within the allowance `η_site`. -/
def PhaseSiteWithin (U : DiagPhase qs) (ideal : qs.Basis → ℚ) (ηsite : ℚ) : Prop := U.Within ideal ηsite

end Quantum

/-! ## Claims (VE-P9 targets; `Prop`s only) -/

/-- **C1, per-leaf allowance.** For every turn `τ`, widths `wx ≥ 1`, `wz`, accumulator `A`, row precision `b`
and all inputs, the realised turn is within `allowance` of `τ·X·Z` modulo whole turns. -/
def LeafAllowanceClaim : Prop :=
  ∀ (τ : ℚ) (wx wz A b : ℕ), 1 ≤ wx → ∀ x z : ℕ → Bool,
    distZ (leafTurn τ wx wz A b x z - idealTurn τ wx wz x z) ≤ allowance τ wx wz A b

/-- **C2, phase from turns.** `|e^{2πit} − e^{2πis}| ≤ 2π·distZ(t − s)`. -/
def PhaseDistClaim : Prop :=
  ∀ t s : ℚ, ‖Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
      - Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))‖ ≤ 2 * Real.pi * (distZ (t - s) : ℝ)

/-- **C3, site from leaves.** If the site acts as its leaves in sequence and the leaves' owed turns sum to the
site's owed turn modulo whole turns on every basis ket (the exact Toom/Karatsuba identity, a hypothesis here,
PR:28), the site is within the sum of the leaf allowances. -/
def SiteFromLeavesClaim (qs : QSemantics) : Prop :=
  ∀ (U : DiagPhase qs) (Ls : List (LeafGate qs)) (ideal : qs.Basis → ℚ),
    (∀ ψ, U.op ψ = opsComp (Ls.map (·.gate)) ψ) →
    (∀ b, ∃ k : ℤ, (Ls.map fun L => L.ideal b).sum = ideal b + k) →
    U.Within ideal (Ls.map (·.eta)).sum

/-- **C4, operator allowance.** Two diagonal phase maps whose turns differ by at most `η` (mod 1) on every basis
ket are within `2π·η` in operator norm, on every state. -/
def DiagNormClaim (qs : QSemantics) : Prop :=
  ∀ (U V : DiagPhase qs) (η : ℚ), (∀ b, distZ (U.turn b - V.turn b) ≤ η) →
    ∀ ψ : qs.State, ‖U.op ψ - V.op ψ‖ ≤ 2 * Real.pi * (η : ℝ) * ‖ψ‖

/-- **C5, against ForShor's PTP spec.** A diagonal site within `η` of the turn `(φ/2)·⟦X₀⟧⟦X₁⟧⟦X₂⟧` is within
`2π·η` of every `PTP.PTPPhaseOp qs X φ` (ForShor's PTP specification operator, phase `exp(iπφ·xyz)`). -/
def PTPSpecClaim (qs : QSemantics) [RegEncoding qs.Basis] : Prop :=
  ∀ (X : Fin 3 → ExtReg) (φ : Angle) (P : PTP.PTPPhaseOp qs X φ) (U : DiagPhase qs) (η : ℚ),
    U.Within (fun b => φ / 2 * (extToInt (X 0) b : ℚ) * (extToInt (X 1) b : ℚ) * (extToInt (X 2) b : ℚ)) η →
    ∀ ψ : qs.State, ‖U.op ψ - P.op ψ‖ ≤ 2 * Real.pi * (η : ℝ) * ‖ψ‖

end Shor.VE2.Leaf
