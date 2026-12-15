import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Kick
import ForShor.ShorVerification.Implementation.AF.KickCert
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Proofs

/-!
# The kick-form PhaseTripleProduct: certificate statements (package P-AF18; lane B), on the restated interface

`Prop` definitions only, in the shape of lane K's restated interface (P-AF16r: `KickLower.ProdDiagStmt`). Lane K's
P-AF15 / P-AF15a statements (`ProdOpsRunStmt`, `LeafRunStmt`, `GadgetTransportStmt`, `GadgetTransportLowStmt`,
`RoundingGStmt`) are promoted theorems on the workbench, so they are no longer hypotheses here. The PTP stream is
child-free (the PP children are expanded through K's `prodOps`), so it is one gadget stream.

* `PTPKickRunStmt` (bit level, kicks exact): every wire and the transient restored, `φ·⟦X⟧⟦Y⟧⟦Z⟧` added.
* `PTPKickExactKetStmt` (gate level, exact phases): the exact-phase circuit acts on kets as the PTP phase.
* `PTPKickDiagStmt` (ε, diagonal/transport form): on `catState b` the kick-form circuit acts as `exp(iπα)` for a
  rational `α` within `allowance` of the PTP phase (mod 2). An equality on each `catState b`, so by linearity it bounds
  the circuit on every superposition (the per-basis-state norm form it replaces does not). AF-B2u: every operand
  below `bigMstar` (T1: no register kick appears, so the low gadget applies; `B2uWidths3OK`).
* `PTPKickPeakStmt` (qubits): `|X| + |Y| + |Z| + 1 + |cat| + |car|` (no idle flag on the PTP board); AF-B2u under
  `B2uWidths3OK`.

The transient is a **fresh** qubit `tc` (`PTPPolicyMainShared`: `layout n` puts it above the carries), clean at entry
(`bit tc b = false`); no register hosts it, so P-AF16's T2 / T5 (flag hosting) do not arise.
-/

namespace Shor
namespace PTP
namespace AF
namespace PTPKick

open Shor.AF Shor.AF.KickForm Shor.AF.KickLower

/-- The PTP operands, transient and control hypotheses (`ProdHyps`' PTP form). -/
def PTPHyps (cfg : Cfg) (X Y Z : Reg) : Prop :=
  Operands X Y Z ∧ cfg.t ∉ X.qubits ∧ cfg.t ∉ Y.qubits ∧ cfg.t ∉ Z.qubits

/-- The PTP phase on bits (units of `π`). -/
def phase3 (φ : Angle) (X Y Z : Reg) (s : ℕ → Bool) : ℚ :=
  φ * (sval (ExtReg.ofReg X) s : ℚ) * (sval (ExtReg.ofReg Y) s : ℚ) * (sval (ExtReg.ofReg Z) s : ℚ)

/-- **Statement (`thm:run`).** The kick-form PTP stream with exact kicks restores every wire (the transient, which
starts at `0`, included) and adds the PTP phase. -/
def PTPKickRunStmt : Prop :=
  ∀ (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) (φ : Angle) (X Y Z : Reg),
    Pt.check = true → Pp.Admissible → PTPHyps cfg X Y Z →
    ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (lowerK Pt Pp cfg φ X Y Z) s = (s, phase3 φ X Y Z s)

/-- **Statement (`thm:ket`).** The exact-phase circuit acts on every ket as the PTP phase. -/
def PTPKickExactKetStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg) (φ : Angle) (X Y Z : Reg) (b : qs.Basis),
    Pt.check = true → Pp.Admissible → PTPHyps cfg X Y Z → RegEncoding.bit cfg.t b = false →
      LowerGateClass.evalL (qs := qs) (circuitK .exact Pt Pp cfg φ X Y Z) (qs.ket b) =
        Complex.exp (((Angle.toReal (phase3 φ X Y Z (RegEncoding.bit · b)) : ℝ) : ℂ) * Complex.I) • qs.ket b

/-- T1 on the PTP board: under AF-B2u every operand is below the register-kick threshold `bigMstar` (every register
the stream kicks is at most the widest operand: cells `KickTests.lean`, and the census at 2048 and 4096). -/
def B2uWidths3OK (f : Form) (X Y Z : Reg) : Prop :=
  f = .b2u → X.width < bigMstar ∧ Y.width < bigMstar ∧ Z.width < bigMstar

/-- The PTP circuit's qubits (operands) and the configuration's transient `tc` avoid the catalyst and the carries
(`ApartT`'s PTP form). -/
def ApartPTPT (lay : KLayout) (tc : ℕ) (X Y Z : Reg) : Prop :=
  ∀ q, (q ∈ X.qubits ∨ q ∈ Y.qubits ∨ q ∈ Z.qubits ∨ q = tc) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits

/-- **Statement (`thm:diag`, T1–T3).** The lowered kick-form PTP multiplies `catState b` by `exp(iπα)` for a rational
`α` within `allowance` (`boundG` of the stream; AF-B3: `0`) of the exact PTP phase, mod 2. Every policy pair, form,
layout and transient index. -/
def PTPKickDiagStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ) (φ : Angle)
    (X Y Z : Reg) (b : qs.Basis),
    Pt.check = true → Pp.Admissible → LayoutFits f p lay → B2uWidths3OK f X Y Z → PTPHyps (f.config p tc) X Y Z →
    ApartPTPT lay tc X Y Z → RegEncoding.bit tc b = false → (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) →
      let ops := lowerK Pt Pp (f.config p tc) φ X Y Z
      ∃ α : Angle,
        LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
        circDist α (phase3 φ X Y Z (RegEncoding.bit · b)) ≤ allowance f p ops

/-- The PTP circuit's qubits (operands, transient) avoid the catalyst and the carries. -/
def ApartPTP (lay : KLayout) (X Y Z : Reg) : Prop :=
  ∀ q, (q ∈ X.qubits ∨ q ∈ Y.qubits ∨ q ∈ Z.qubits ∨ q = lay.t) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits

/-- **Statement (`thm:peak`).** Given lane K's product peak statement (P-AF17r), the kick-form PTP circuit (AF-B2u /
AF-B2r) peaks at most at the three operands, the transient, the catalyst and the carries, counted from the operands
and the resident catalyst: `|X| + |Y| + |Z| + 1 + |cat| + |car|`. (`PPKickPeakStmt` is uncontrolled; the PTP's
controlled slices are covered through the flat stream, not through it.) AF-B2u takes `B2uWidths3OK` (P-AF18 run 1: an
operand at least `bigMstar` wide makes a register kick whose gadget names qubit `0` outside the counted set, one more
than the bound). -/
def PTPKickPeakStmt : Prop :=
  PPKickPeakStmt →
    ∀ (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (f : Form) (p : KParams) (lay : KLayout) (φ : Angle) (X Y Z : Reg),
      Pt.check = true → Pp.Admissible → f ≠ .b3 → LayoutFits f p lay → B2uWidths3OK f X Y Z →
      PTPHyps (f.config p lay.t) X Y Z →
      ApartPTP lay X Y Z →
        (opsLow (f.realisation p lay) (lowerK Pt Pp (f.config p lay.t) φ X Y Z)).peakQubitsFor Pp.negation
            (regQubitSet X ∪ regQubitSet Y ∪ regQubitSet Z ∪ regQubitSet lay.cat) ≤
          X.width + Y.width + Z.width + 1 + lay.cat.width + lay.car.width

end PTPKick
end AF
end PTP
end Shor
