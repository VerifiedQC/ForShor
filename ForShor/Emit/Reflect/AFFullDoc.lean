import ForShor.Emit.Reflect.AFSymbolic
import ForShor.Emit.Reflect.AFRecords
import ForShor.ShorVerification.Implementation.QubitCount.Statement

/-!
# The `.shave` full-board document: its certificate and its qubit label

`forshor_policy_submission` prints this document for `submittedOverflow := .shave` (`forshor.shave/v2`): the
symbolic `shave_ir` (`AFSymbolic.lean`), the census at the board's top calls, and

* `certificate` / `certificate_status`: the certificate of **the printed full-board circuit** (`certificateFor`):
  J5 coherent or semiclassical (`Submission/ShaveJ5.lean`, P-AF12), the AF hybrid coherent or measured
  (`Extensions/HRSHybrid/ShaveCertificate.lean`, P-AF13). All four are proved (`Submission/Proofs/ShaveJ5.lean`,
  `HRSHybrid/Proofs/ShaveCertificate.lean`), and the status names the theorem. `pp_certificate` names what covers the PhaseProduct board's product;
* `bands` (`AFRecords.bandsJson`): the bands `ofPolicyShaved P` lowers with, in the policy-JSON shape;
* `pp_qubit_label` (`AFRecords.productLabel`): the PhaseProduct board's figure (2n), for the leaf's method only
  (`ppRm`: the PP board is priced without the full-run design);
* `qubit_label` (`fullBoardLabel`): the board-convention figure with its theorem, the mixed-fallback ancilla
  (4,400 for the measured hybrid) and the strict count.

Agreement cells: `Extensions/HRSHybrid/ShaveCertificateTests.lean`.
-/

namespace Shor
namespace AFSym

open IR

/-- `⌈log₂ (m + 1)⌉`, as `AF.Quotient.indexWidth`. -/
def indexWidthQ (m : ℕ) : ℕ := Nat.log2 m + 1

open Lean (Json toJson) in
/-- The Lean qubit label of the full-board ancilla-free design (`AFRecords.labelJson`; `BUILD_SCOPE.md` §1b):
* J5 (scratch comparator, square+strip sites): coherent on the AF reference layout (`ReferenceAF.j5CoherentPeak2048`,
  every admissible policy), semiclassical on the upstream reference layout (`ReferenceAF.j5Semiclassical_peak2048`, the
  printed circuit's registers);
* the HRS-PP-hybrid (`Hybrid.AFProvider.afProvider`): measured (`ShaveCert.afHybrid_measured_peak2048`, the printed
  circuit) and coherent (`ShaveCert.afHybrid_coherent_peak2048_printed`, P-AF14 at the printed circuit).

`lean_qubits` is the board figure under Ross–Selinger; under the mixed-fallback leaf `qubits` adds the one measured
ancilla where the peak window rotates (the hybrids; J5's peak window does not), derived. Every figure is a live-qubit
peak: allocated but idle reserve qubits are not counted. -/
def fullBoardLabel (negm : NegationMethod) (hybrid semiclassical : Bool) (rm : RotationBackend)
    (scopedM : Bool := false) (quotient : Bool := false) : Json :=
  let s3 := _root_.Shor.step3Peak negm 4398
  -- Lean models no mixed-fallback ancilla. The MF figure is derived: the ancilla is live only while a rotation is
  -- synthesized. J5's peak is the Step-3 comparator's +3 window, which has no rotation, and every rotating window
  -- reaches at most +3 (AF sites 0 + 1, QFT twiddles 2 + 1, feed-forward 1), in both readouts: J5 under MF is the RS
  -- figure. The hybrid core peaks at +0 over its base with rotations live there: MF adds one (4,400). The coherent
  -- hybrid peaks in the inverse exponent QFT's +2 twiddle window, rotations live: MF adds one (8,496).
  let mfExtra : ℕ := if hybrid then 1 else 0
  let mfArg : String := if hybrid then
      (if semiclassical then "the measured synthesis ancilla (fallback, mixed fallback) is live only during rotations; the hybrid core's peak is +0 over its base and has rotations live, so it adds one qubit: 4,400"
       else "the measured synthesis ancilla (fallback, mixed fallback) is live only during rotations; the coherent hybrid's peak is the inverse exponent QFT's +2 twiddle window, which has rotations live, so it adds one qubit: 8,496")
      else "the measured synthesis ancilla (fallback, mixed fallback) is live only during rotations; J5's peak is the Step-3 comparator's +3 window, which has no rotations, and rotating windows reach at most +3 (AF sites 0+1, QFT twiddles 2+1, feed-forward 1) in both readouts, so it adds none: the RS figure"
  -- the exponent register beside Q: the coherent readouts keep all 4,095 exponent qubits live (4,096 at the 2048-bit
  -- moduli with log₂(2N²) = 4096, one qubit more); the semiclassical readouts recycle one control over 4,095 rounds
  let expJson : Json := Json.mkObj [("exponent_bits", toJson (4095 : ℕ)),
    ("register_width", toJson (if semiclassical then 1 else (4095 : ℕ))),
    ("rule", Json.str (if semiclassical then
      "semiclassical readout: register_width 1 (one recycled control), exponent_bits = log2(2N^2) = 4,095 rounds (4,096 at some 2048-bit N, same Q)"
      else "coherent readout: register_width = exponent_bits = log2(2N^2) = 4,095 qubits live (4,096 at some 2048-bit N: Q + 1)"))]
  let conv := "board: a Toffoli takes no extra qubit; live-qubit peak (allocated but idle reserve qubits are not counted)"
  let certified := "Lean-certified: the theorem's value"
  let mk (design : String) (lean : ℕ) (status scope thm : String) : Json :=
    labelJson design "ancilla-free PhaseProduct arithmetic" conv lean mfExtra rm status scope thm mfArg
      [("exponent", expJson)] scopedM
  if quotient then
    -- W1 (lane Q): the base 1 + 2049 + 2347 + 1; Step 4's window holds valid, greater and the 12-bit index (+14) and
    -- has no rotation, every rotating window is at most +2 + 1, so the MF figure is the RS figure (mfExtra 0).
    labelJson "quotient-stream multiplier (W1: dirty-borrowed Steps 3 and 4, no scratch register), square+strip sites, semiclassical readout"
      "ancilla-free PhaseProduct arithmetic" conv (4398 + 2 + indexWidthQ 2347) 0 rm
      "Lean-certified: Shor.AF.Quotient.quotientPeak2048 : QuotientPeak2048Stmt P (P-Q4), every policy, every 2048-bit odd N"
      "the semiclassical circuit's peak at n = 2048, exponent_bits 4,095, register_width 1: base 1 + 2049 + 2347 + 1, the Step-4 window + 2 + indexWidth 2347 = +14; AF sites +0, QFT twiddles +2"
      "Shor.AF.Quotient.quotientPeak2048"
      "the measured synthesis ancilla is live only during rotations; the quotient board's peak is Step 4's +14 window, which has no rotations, and rotating windows reach at most +3, so it adds none: the RS figure"
      [("exponent", expJson)] scopedM
  else if hybrid then
    if semiclassical then
      mk "HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFProvider.afProvider), semiclassical readout" 4399
        "Lean-certified (the printed measured circuit): Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_peak2048 : AFHybridMeasuredPeak2048Stmt P, every policy"
        "the printed measured circuit's peak at n = 2048, exponent_bits 4,095, register_width 1: from its base (control, flag, data, carry, work, Step-4 helper), every round's core returns to the base at +0"
        "Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_peak2048"
    else
      mk "HRS-PP-hybrid comparator, ancilla-free sites (Hybrid.AFProvider.afProvider), coherent readout" (4095 + 4398 + 2)
        "Lean-certified (P-AF14, the printed circuit): Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_peak2048_printed : AFHybridCoherentPeak2048PrintedStmt P, every policy, odd N"
        "the printed coherent circuit's peak at n = 2048, exponent_bits 4,095, register_width 4,095: the live set register_width + 2048 + 2347 + 3 (flag, carry, Step-4 helper), each AF core +0, the inverse exponent QFT +2"
        "Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_peak2048_printed"
  else if semiclassical then
    mk "scratch comparator, upstream reference layout (padding reserves allocated, never live), square+strip sites, semiclassical readout" (8796 + s3)
      certified
      "the printed semiclassical circuit's peak at n = 2048, exponent_bits 4,095, register_width 1 (1 + 2049 + 2347 + 4398 + 1 + step3Peak)"
      "Shor.PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048"
  else
    mk "scratch comparator, ancilla-free reference layout, square+strip sites, coherent readout" (4095 + 8795 + s3)
      certified
      "the order-finding circuit's peak at n = 2048, exponent_bits 4,095, register_width 4,095 (register_width + 8795 + step3Peak)"
      "Shor.PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048"

/-- **The certificate of each printed full-board circuit**, and its status: all four are proved, the AF hybrid's by
P-AF13 (`HRSHybrid/Proofs/ShaveCertificate.lean`; the coherent one at the printed circuit, `Proofs/ShavePrinted.lean`)
and the J5 circuits' by P-AF12 (`Submission/Proofs/ShaveJ5.lean`). `correct_shave` is not named: it covers the
upstream reference program, not these circuits. -/
def certificateFor (hybrid semiclassical : Bool) (quotient : Bool := false) : String × String :=
  if quotient then ("Shor.AF.Quotient.quotientSemiclassicalCorrect",
      "certified: Shor.AF.Quotient.quotientSemiclassicalCorrect : QuotientSemiclassicalCorrectStmt P (P-Q4; Steps 3 and 4 by P-Q2, their support by P-Q3, the W1 arithmetic by P-Q1a / P-Q1b; Steps 1, 2 and 5 are J5's sites), every policy, odd N, every QSemantics")
  else if hybrid then
    if semiclassical then ("Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_correct",
      "proved (P-AF13): Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_correct : AFHybridMeasuredCorrectStmt P, every policy; odd N, the hybrid's model semantics (Model.qs)")
    else ("Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_correct_printed",
      "proved (P-AF13, at the printed circuit): Shor.IR.HRSHybrid.ShaveCert.afHybrid_coherent_correct_printed : AFHybridCoherentCorrectPrintedStmt P, every policy; odd N, the hybrid's model semantics (Model.qs)")
  else if semiclassical then
    ("Shor.PhaseProductLowerer.ReferenceAF.j5_semiclassical_correct",
      "proved (P-AF12): Shor.PhaseProductLowerer.ReferenceAF.j5_semiclassical_correct : J5SemiclassicalCorrectStmt P, every policy, every QSemantics")
  else ("Shor.PhaseProductLowerer.ReferenceAF.j5_coherent_correct",
      "proved (P-AF12): Shor.PhaseProductLowerer.ReferenceAF.j5_coherent_correct : J5CoherentCorrectStmt P, every policy, every QSemantics")

open Lean (Json toJson) in
/-- The `.shave` document with the symbolic `shave_ir` (`forshor.shave/v2`), the census at the roots, the
certificate of the printed full-board circuit (`certificateFor`) and the design's qubit label. `pp_certificate`
names what covers the PhaseProduct board's product (the census rows). -/
def fullBoardDocumentJson (P : ShorLoweringPolicy) (roots croots : List (ℕ × ℕ))
    (hybrid semiclassical : Bool := false) (rm : RotationBackend := .rossSelinger) (d? : Option Doc := none)
    (scopedM : Bool := false) (ppRm : Option RotationBackend := none) (quotient : Bool := false) : Json :=
  let calls : List AFIR.Sig :=
    roots.map (fun p => ⟨false, p.1, p.2⟩) ++ croots.map (fun p => ⟨true, p.1, p.2⟩)
  let census := calls.map fun s =>
    let r := AFIR.censusOf P s
    Json.mkObj [("controlled", toJson s.ctrl), ("wx", toJson s.wx), ("wz", toJson s.wz),
      ("h", toJson r.h), ("x", toJson r.x), ("cnot", toJson r.cnot), ("toffoli", toJson r.toffoli),
      ("rz", toJson r.rz)]
  let cert := certificateFor hybrid semiclassical quotient
  Json.mkObj [
    ("schema", Json.str "forshor.shave/v2"),
    ("submitted_overflow", Json.str "shave"),
    ("certificate", Json.str cert.1),
    ("certificate_status", Json.str cert.2),
    ("pp_certificate", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved (ready: Shor.AF.signedPlan_ready, Shor.AF.cSignedPlan_ready; 2n: Shor.PhaseProductLowerer.ofPolicyShaved_signedPhaseProductQubits)"),
    ("lowerer", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved"),
    ("bands", bandsJson P),
    ("coeff_convention", Json.str "coeff(phi, l, W): l indexes the bands' concatenated points (policy-document offsets), W the node's limb width; pow(b, e) = b^e"),
    ("shave_census", Json.arr census.toArray),
    ("qubit_label", fullBoardLabel P.negation hybrid semiclassical rm scopedM quotient),
    ("pp_qubit_label", match ppRm with | some m => productLabel false m | none => productLabel false rm scopedM),
    ("shave_ir", IR.docJson (d?.getD (doc P)))] |>.mergeObj (if quotient then Json.mkObj [("quotient_stream", Json.mkObj [
      ("construction", Json.str "W1 (build_scope/lanes/Q): Steps 3 and 4 = AF.Quotient.step3 / step4, every temporary borrowed dirty from the work register"),
      ("shave_ir", Json.str "the quotient-stream document (AFSym.Quotient.quotientDoc): entry shave_quotient_readout_round = J5's Steps 1, 2, 5 nodes with Steps 3-4 the W1 templates shave_q_step3 / shave_q_step4; no shave_shor, no scratch register, no Step-4 phase product (cells: Emit/Tests/ShaveQuotient.lean)"),
      ("persistent_clean", toJson (2 + indexWidthQ 2347)),
      ("census", Json.str "AF.Quotient.Census.step3 / step4 (Toffolis per round), modulus-free bounds step3UB 2049 = 178,276, step4UB 2049 2347 = 836,740,653")])] else Json.mkObj [])

end AFSym
end Shor
