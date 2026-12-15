/-
Provenance (VE-2, V0 statement layer: setup and the measured window circuit; by hand). IF source: SPEC §1–2
(`scope/VARIANT_E_SPEC.md`; JL:59–60 `FLOW`, JL:86–115 the window, streamed_full:46–66, NX:52–65 `ReadoutReset`,
U4 DERIVATION "measured reset", JD "Why one erase is valid"). Built on W1's `Setup` (registers, tables, the ideal
window `idealWindow`, Algorithm 1's steps) and the VE-2 components: `QROAM.qroam` (VE-P5), `eraseX` (VE-P6),
`GradQFT.pgQFT` (VE-P18), the abstract phase sites of D4 (`Leaf.DiagPhase`, VE-P9), `U4.SignedU4Spec` (V4).
-/
import ForShor.Extensions.VE2.QROAM
import ForShor.Extensions.VE2.U4Glue
import ForShor.Extensions.VE2.GradQFT
import ForShor.Extensions.VE2.LeafAllowance
import ForShor.Extensions.VE2.Compose
import ForShor.Extensions.W1.WindowGate
import ForShor.Extensions.W1.Sharp

/-!
# VE-2 setup and the window circuit (V0)

`VE2.Setup η` extends W1's setup `w` with IF's variant-(e) data: the address split `A = Alo ++ Ahi` (QROAM block
`k = |Alo|`), the bank (word 0 is W1's joint word `Lj = angle ‖ angle5`), the phase-lookup helper qubit `fq`, the
signed-U4 gate `sU4` with guard `g`, the QFT precision `p`, the abstract phase sites `site1, site2, site5` (D4) and
a lowerer `L`.

**The window** `winX` (IF's steps 1–13, SPEC §2) as an `MGateX`:

| # | IF | here |
|---|---|---|
| 1 | prepare_work | `unitary w.GH` |
| 2 | joint lookup (QROAM, block k) | `unitary (qroam Ahi Alo bank anc 2n Tj)` |
| 3 | U1 | `low site1` |
| 4 | F_M† | `low (adj (pgQFT work p))` |
| 5 | F_D | `low (pgQFT dc p)` |
| 6 | U2 | `low site2` |
| 7 | F_D† | `low (adj (pgQFT dc p))` |
| 8 | U3 | `unitary w.G3` (ForShor step 3, exact) |
| 9 | U4, measured reset | `u4X`: H flag, measure+reset, then on outcome 1: X;H flag, `sU4`, H;X flag |
| 10 | F_M | `low (pgQFT work p)` |
| 11 | U5 | `low site5` |
| 12 | joint measured erase | `eraseX L bank fixGate` (phase lookup `fixGate` on the helper `fq`) |
| 13 | unprepare_work | `unitary (adj w.GH)` |

`winC` is the coherent window: step 9 is `unitary sU4` and step 12 is `unitary (adj qroam)`. `auxIdeal` is the ideal
treatment of the auxiliary registers in the same record slots: one `H; measure` on the clean flag and `H_reg;
measureList` on the clean bank. Their outcomes are uniform and independent, as are the actual ones.

**Claims** (`Prop`s; packages or by hand):
* `EraseStepClaim` (V3'): the measured erase equals coherent uncompute, then `auxIdeal`'s bank part, branch by branch,
  on states whose bank holds the junk.
* `U4StepClaim` (V4''): the measured U4 equals `sU4`, then `auxIdeal`'s flag part, on states where `sU4` clears the
  flag.
* `WinCoherentClaim` (V0/V5/V6): the coherent window is within `winBudget` of W1's ideal window on the valid span.
  The phase sites' owed turns read the registers as IF's circuit presents them after the parity-gradient QFTs
  (R-V0-1, `workR`, `dcR`).
* `WinStepClaim` (V0, main): the measured window is within `winBudget` (in `Compose.mnorm`) of `idealWindow ;;
  auxIdeal` on every branching state whose branches lie in the valid span. This is the per-window step bound that
  `Compose.Telescope` (VE-P12) consumes.
-/

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2

/-- A `LowGate` applied whatever the record. -/
def lowX (G : LowGate) : MGateX := .ffLow fun _ => G

/-- The QROAM junk of the full address `v` (block `k`, word width `W`, table `T`). -/
def bankJunk (k W : ℕ) (T : ℕ → ℕ) (v : ℕ) : ℕ := QROAM.qroamJunk k W T (v / 2 ^ k) (v % 2 ^ k)

/-- **The phase-lookup correction** of the erase: on outcome string `z`, the address phase `(−1)^{z·B(v)}`, by an
XOR lookup of the parity bit `z·B(v)` into the helper `fq` prepared in `|−⟩`. -/
def fixGate (A anc : Reg) (fq : ℕ) (B : ℕ → ℕ) (z : Record) : Gate :=
  Gate.X fq ;; Gate.H fq ;;
    Lookup.lookupGate A (qubitReg fq) anc (fun v => if dotParity z (B v) then 1 else 0) ;;
    Gate.H fq ;; Gate.X fq

theorem classical_fixGate (A anc : Reg) (fq : ℕ) (B : ℕ → ℕ) (z : Record) :
    Lowered.Classical (fixGate A anc fq B z) := by
  simp [fixGate, Lowered.Classical, Lowered.classical_lookupGate]

/-- **IF's measured U4 reset** (U4 DERIVATION, "measured reset"): `H flag`, measure and reset; on outcome `1`,
prepare `|−⟩` (X then H), run the XOR `sU4`, then `H` and `X` (the flag returns to `|0⟩`). -/
def u4X (L : PhaseProductLowerer) (flag : ℕ) (sU4 : Gate) (hU : Lowered.Classical sU4) : MGateX :=
  .seq (.unitary (Gate.H flag)) (.seq (.measureReset flag) (.ffLow fun r =>
    if r.getLastD false then
      lowC L (Gate.X flag) trivial ;; LowGate.H flag ;; lowC L sU4 hU ;; LowGate.H flag ;;
        lowC L (Gate.X flag) trivial
    else LowGate.id))

/-- The ideal treatment of a clean auxiliary flag: `H`, measure and reset. -/
def auxFlag (flag : ℕ) : MGateX := .seq (.unitary (Gate.H flag)) (.measureReset flag)

/-- The ideal treatment of a clean auxiliary bank: `H_reg`, measure and reset every qubit. -/
def auxBank (bank : Reg) : MGateX := .seq (.unitary (H_reg bank)) (measureList bank.qubits)

/-- **The VE-2 setup** at error parameter `η`. -/
structure Setup (η : ℝ) where
  /-- W1's setup: registers, tables, Algorithm 1's steps, the ideal window. -/
  w : W1.Setup η
  /-- The address split: low `k` bits `Alo` (swap network), high bits `Ahi` (unary select). -/
  Alo : Reg
  Ahi : Reg
  A_split : w.A.qubits = Alo.qubits ++ Ahi.qubits
  /-- The QROAM bank: `2^k` words of width `2n`; word 0 is W1's joint word `Lj = L1 ++ L5`. -/
  bank : Reg
  bank_width : bank.width = 2 ^ Alo.width * w.Lj.width
  word0 : (QROAM.word bank w.Lj.width 0).qubits = w.Lj.qubits
  /-- The helper qubit of the erase's phase lookup. -/
  fq : ℕ
  /-- The signed-U4 gate (instantiated by the VE-2 signed-U4 circuit) and its guard. -/
  sU4 : Gate
  sU4_classical : Lowered.Classical sU4
  /-- The signed U4's workspace: accumulator, zero pad and carries (clean on the valid inputs). -/
  acc : Reg
  pad : Reg
  car : Reg
  g : ℕ
  /-- The QFT precision. -/
  p : ℕ
  p_ge : 3 ≤ p
  /-- The abstract phase sites (D4): U1, U2, U5 as `LowGate`s. -/
  site1 : LowGate
  site2 : LowGate
  site5 : LowGate
  /-- The lowerer of the classical corrections, and its admissibility. -/
  L : PhaseProductLowerer
  L_adm : L.policy.Admissible
  /-- Layout. -/
  Alo_Ahi : Alo.qubits.Disjoint Ahi.qubits
  bank_A : bank.qubits.Disjoint w.A.qubits
  bank_anc : bank.qubits.Disjoint w.anc.qubits
  bank_own : ∀ q ∈ bank.qubits, ¬ w.own q
  fq_A : fq ∉ w.A.qubits
  fq_anc : fq ∉ w.anc.qubits
  fq_bank : fq ∉ bank.qubits
  fq_own : ¬ w.own fq

namespace Setup

variable {η : ℝ} (s : Setup η)

/-- The joint word width `2n`. -/
abbrev Wd : ℕ := s.w.Lj.width

/-- The junk of the full address. -/
def B (v : ℕ) : ℕ := bankJunk s.Alo.width s.Wd s.w.Tj v

/-- IF's joint lookup (step 2): QROAM select-swap of the joint table. -/
def qroamG : Gate := QROAM.qroam s.Ahi s.Alo s.bank s.w.anc s.Wd s.w.Tj

/-- The work wires of the step-1/5 QFTs, MSB first: `pgQFT`'s input register (`revReg`) is then ForShor's work
register `ws1.zExt.active = work.active`, LSB first. Its output is that register **bit-reversed** (VE-P18's spec). -/
def workQ : List ℕ := s.w.ws1.zExt.active.qubits.reverse

/-- The `dc` wires of the step-2 QFTs, MSB first (input: ForShor's `dc = (data.grow 1).active`). -/
def dcQ : List ℕ := s.w.env.circuit_workspace.step2Workspace.zExt.active.qubits.reverse

/-- **R-V0-1 (lane ve2 R2, resolved).** The work register as the phase sites between the work QFTs read it:
bit-reversed (`GradQFT.revReg`). U1 and U5 read work this way; U2 reads work in ForShor order and `dc` reversed
(`dcR`). `sanity/rv01_bitorder.py` (lane ve2): exactly this choice of the 16 read orders reproduces W1's ideal
chain, up to a final work reversal that is harmless on the valid span (work returns to `|0⟩`). -/
def workR : Reg := GradQFT.revReg s.w.env.work.active

/-- `dc` as U2 reads it between the `dc` QFTs: bit-reversed. -/
def dcR : Reg := GradQFT.revReg (s.w.env.data.grow 1).active

/-- The erase correction. -/
def fix (z : Record) : Gate := fixGate s.w.A s.w.anc s.fq s.B z

/-- **The VE-2 window (measured)**, IF's steps 1–13. -/
def winX : MGateX :=
  .seq (.unitary s.w.GH) <| .seq (.unitary s.qroamG) <| .seq (lowX s.site1) <|
  .seq (lowX (LowGate.adj (GradQFT.pgQFT s.workQ s.p))) <| .seq (lowX (GradQFT.pgQFT s.dcQ s.p)) <|
  .seq (lowX s.site2) <| .seq (lowX (LowGate.adj (GradQFT.pgQFT s.dcQ s.p))) <| .seq (.unitary s.w.G3) <|
  .seq (u4X s.L s.w.flag s.sU4 s.sU4_classical) <| .seq (lowX (GradQFT.pgQFT s.workQ s.p)) <|
  .seq (lowX s.site5) <| .seq (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)) <|
  .unitary (Gate.adj s.w.GH)

/-- **The VE-2 window (coherent)**: step 9 is `sU4`, step 12 the coherent uncompute `†qroam`. -/
def winC : MGateX :=
  .seq (.unitary s.w.GH) <| .seq (.unitary s.qroamG) <| .seq (lowX s.site1) <|
  .seq (lowX (LowGate.adj (GradQFT.pgQFT s.workQ s.p))) <| .seq (lowX (GradQFT.pgQFT s.dcQ s.p)) <|
  .seq (lowX s.site2) <| .seq (lowX (LowGate.adj (GradQFT.pgQFT s.dcQ s.p))) <| .seq (.unitary s.w.G3) <|
  .seq (.unitary s.sU4) <| .seq (lowX (GradQFT.pgQFT s.workQ s.p)) <|
  .seq (lowX s.site5) <| .seq (.unitary (Gate.adj s.qroamG)) <|
  .unitary (Gate.adj s.w.GH)

/-- The ideal window followed by the ideal auxiliary slots (flag slot, then bank slots, as in `winX`). -/
def idealX : MGateX := .seq (.unitary s.w.idealWindow) (.seq (auxFlag s.w.flag) (auxBank s.bank))

/-- The number of auxiliary record slots of one window: `1 + |bank|`. -/
theorem aux_slots : (auxFlag s.w.flag).numMeas + (auxBank s.bank).numMeas = 1 + s.bank.width := by
  simp [auxFlag, auxBank, MGateX.numMeas, numMeas_measureList, Reg.width]

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The signed U4's workspace is clean. -/
def U4Clean (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.acc b = 0 ∧ RegEncoding.toNat s.pad b = 0 ∧ RegEncoding.toNat s.car b = 0

/-- The valid kets of the VE-2 window: W1's valid kets (`Lj = 0`, lookup ancillas zero) with the whole bank and the
helper qubit zero, and the signed U4's workspace clean. -/
def Valid (b : qs.Basis) : Prop :=
  s.w.Valid qs b ∧ RegEncoding.toNat s.bank b = 0 ∧ RegEncoding.bit s.fq b = false ∧ s.U4Clean qs b

/-- The valid span. -/
def ValidSpan : Submodule ℂ qs.State := Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}

/-- The per-window budget (radians): Efin (`winErr ε`), the three phase sites (`2π η_i`, turns) and the four QFTs
(`π · census` each). -/
noncomputable def winBudget (ε : ℝ) (η1 η2 η5 : ℚ) : ℝ :=
  W1.Sharp.winErr ε s.w.env.data.active s.w.env.work.active +
    2 * Real.pi * ((η1 + η2 + η5 : ℚ) : ℝ) +
    2 * Real.pi * (GradQFT.census s.workQ.length s.p + GradQFT.census s.dcQ.length s.p)

/-- **V3', the erase step.** On a branching state supported on records of length `k` whose branches hold the junk
`B(v)` in the bank (helper and lookup ancillas zero), the measured erase is the coherent uncompute followed by the
ideal bank slots, branch by branch. -/
def EraseStepClaim : Prop :=
  ∀ (k : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ k → ψ r = 0) →
    (∀ r, CleanClosure (fun b => RegEncoding.toNat s.bank b = s.B (RegEncoding.toNat s.w.A b) ∧
      RegEncoding.toNat s.w.anc b = 0 ∧ RegEncoding.bit s.fq b = false) (ψ r)) →
    (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval ψ =
      (MGateX.seq (.unitary (Gate.adj s.qroamG)) (auxBank s.bank)).eval ψ

/-- **V4'', the U4 step.** If `sU4` XORs a predicate `f` into the flag on the kets satisfying `Clean` (a condition
not involving the flag), then on a branching state whose branches lie in the span of the `Clean` kets with flag
`= f`, the measured U4 is `sU4` followed by the ideal flag slot, branch by branch. -/
def U4StepClaim : Prop :=
  ∀ (f : qs.Basis → Bool) (Clean : qs.Basis → Prop),
    (∀ b v, Clean b → Clean (RegEncoding.writeNat (qubitReg s.w.flag) v b)) →
    (∀ b v, f (RegEncoding.writeNat (qubitReg s.w.flag) v b) = f b) →
    (∀ b, Clean b → qs.eval s.sU4 (qs.ket b) =
      qs.ket (RegEncoding.writeNat (qubitReg s.w.flag)
        (if RegEncoding.bit s.w.flag b = f b then 0 else 1) b)) →
    ∀ (ψ : MState qs), (∀ r, CleanClosure (fun b => Clean b ∧ RegEncoding.bit s.w.flag b = f b) (ψ r)) →
      (u4X s.L s.w.flag s.sU4 s.sU4_classical).eval ψ =
        (MGateX.seq (.unitary s.sU4) (auxFlag s.w.flag)).eval ψ

/-- **The coherent window bound.** Given the phase sites within their allowances (D4) and the signed U4 meeting its
ket law, the coherent window is within `winBudget` of W1's ideal window on the valid span. -/
def WinCoherentClaim : Prop :=
  ∀ (ε : ℝ), W1.Sharp.WinOK ε s.w.env.data.active s.w.env.work.active →
  ∀ (η1 η2 η5 : ℚ) (D1 D2 D5 : DiagPhase qs),
    (∀ ψ, LowerGateClass.evalL s.site1 ψ = D1.op ψ) → (∀ ψ, LowerGateClass.evalL s.site2 ψ = D2.op ψ) →
    (∀ ψ, LowerGateClass.evalL s.site5 ψ = D5.op ψ) →
    PhaseSiteWithin D1 (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) η1 →
    PhaseSiteWithin D2 (ppTurn s.w.env.work.active s.dcR
      (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) η2 →
    PhaseSiteWithin D5 (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N)) η5 →
    U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g (s.w.env.data.grow 1) s.w.env.work
      s.w.flag (s.U4Clean qs) →
    s.w.env.N ≤ 2 ^ 2048 → 14 ≤ s.g →
    ∀ ψ ∈ s.ValidSpan qs,
      ‖(s.winC).eval (MState.init ψ) [] - qs.eval s.w.idealWindow ψ‖ ≤ s.winBudget ε η1 η2 η5 * ‖ψ‖

/-- **V0, the window step (main).** Under the hypotheses of `WinCoherentClaim`, and with the phase sites acting off
the flag, the erase helper, the junk words and the U4 workspace (IF's sites touch only their own registers), on every branching state supported
on records of length `k` whose branches lie in the valid span, the measured window is within `winBudget · mnorm ψ`
of `idealX`. -/
def WinStepClaim : Prop :=
  ∀ (ε : ℝ), W1.Sharp.WinOK ε s.w.env.data.active s.w.env.work.active →
  ∀ (η1 η2 η5 : ℚ) (D1 D2 D5 : DiagPhase qs),
    (∀ ψ, LowerGateClass.evalL s.site1 ψ = D1.op ψ) → (∀ ψ, LowerGateClass.evalL s.site2 ψ = D2.op ψ) →
    (∀ ψ, LowerGateClass.evalL s.site5 ψ = D5.op ψ) →
    PhaseSiteWithin D1 (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) η1 →
    PhaseSiteWithin D2 (ppTurn s.w.env.work.active s.dcR
      (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) η2 →
    PhaseSiteWithin D5 (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N)) η5 →
    U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g (s.w.env.data.grow 1) s.w.env.work
      s.w.flag (s.U4Clean qs) →
    s.w.env.N ≤ 2 ^ 2048 → 14 ≤ s.g →
    (∀ site ∈ [s.site1, s.site2, s.site5], Compose.SiteOff qs site
      (s.w.flag :: s.fq :: (s.bank.qubits.drop s.Wd ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits))) →
    ∀ (k : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ k → ψ r = 0) → (∀ r, ψ r ∈ s.ValidSpan qs) →
      Compose.Mass qs ψ →
      Compose.mnorm qs ((s.winX).eval ψ - (s.idealX).eval ψ) ≤ s.winBudget ε η1 η2 η5 * Compose.mnorm qs ψ

end Setup

end Shor.VE2
