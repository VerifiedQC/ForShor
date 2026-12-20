import ForShor.Extensions.VE2.Windowed.TernaryRecovery
import ForShor.Extensions.VE2.Windowed.WordAccuracyCert
import ForShor.Extensions.VE2.Windowed.DecoderSpec

/-!
# W05 / W11 / R02 · Operational Executable Decoder Bound to Exact Physical Execution (`DecoderBinding`)

Binds the computable Euclidean continued-fraction order decoder `Decoder.execCFDecode`
and the kernel-proved `Words.WordAccuracy Model.qs` (`KernelCert.wordAccuracy_proved`)
directly to the exact physical measurement distribution `P.runLaw R S` of:
1. `Installed.Recovery56Result` (`RecoverySites.lean`),
2. `ExactCertificate.recovery_of_exactCuts` (`ExactCertificate.lean`), and
3. `Ternary.recovery` (`TernaryRecovery.lean`).

Every theorem enforces ONE single normalized physical execution `(P, R, S)`:
* `HasSum (P.runLaw R S) 1` (single shot, no postselection or copied-shot scaling),
* `TV(P.runLaw R S, ideal) ≤ 0.005` (`ℓ¹ ≤ δ = 0.01`),
* `0.0086 ≤ weightedSuccess (2 ^ 4096) (execHitWeight fixture (2 ^ 4096)) (P.runLaw R S)`,
* `∀ i < R.sched.length, R.site1 i ≠ .id` (non-identity sites),
* `27 ≤ (S 0).w.anc.width` (27-wire live pool),
* exact same-run `tcount` ledger on `P.run (P.retime R)`.
-/

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native Shor.VE2.Native.Installed
open Shor.VE2.Native.RunLayout Shor.VE2.Native.LayoutNV Shor.VE2.Native.M1
open Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Shor.VE2.Native.Decoder Shor.VE2.Native.Words.KernelCert
open Shor.Reference W1.RunENV

namespace Shor.VE2.Native.Installed.ExecDecoder

/-- One-shot operational recovery certificate on ONE installed physical execution `(P, R, S)`
using the executable continued-fraction decoder `execCFDecode`. -/
def InstalledExecRecovery (ws : List ℕ) (S : ℕ → Setup (referencePrecision ℓe))
    (R : RunLayout) (P : Installed) : Prop :=
  Participant.Tape.EraseFits R ∧
  P.privateMask R = P.spliceMask R R.sched.length ∧
  RunInputs ws S R ∧
  R.Slots ∧
  Run.offset S R.sched.length = 4096 ∧
  (∀ i < R.sched.length, R.site1 i ≠ .id) ∧
  27 ≤ (S 0).w.anc.width ∧
  P.EntryComparison R S ∧
  HasSum (P.runLaw R S) 1 ∧
  (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
    ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
  (∑' o, |P.runLaw R S o - W1.scLaw Model.qs (Run.addr S) (Run.idealG S)
    ws.length (R.dataOne Model.qs) o|) ≤ 0.01 ∧
  0.0086 ≤ weightedSuccess (2 ^ 4096) (execHitWeight fixture (2 ^ 4096)) (P.runLaw R S)

/-- Upgrade any `Recovery56Result` to the executable-decoder one-shot recovery certificate
on the very same installed run `d.install R`, preserving its exact T-count ledger. -/
theorem exec_of_recovery56 {ws : List ℕ} {S : ℕ → Setup (referencePrecision ℓe)}
    {R : RunLayout} {d : Parts56} (h : Recovery56Result ws S R d) :
    InstalledExecRecovery ws S R (d.install R) ∧
    ((d.install R).run ((d.install R).retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map fun i =>
        (d.u1 i).tcost + ((d.before i).tcost + (physical56 R (d.extras i)).tcost +
          (d.after i).tcost) + (d.u5 i).tcost).sum := by
  obtain ⟨eraseFit, maskEq, inputs, slots, off, comp, mass, tv, tcount, _, cfAll⟩ := h
  have hQ : 0 < (2 ^ 4096 : ℕ) := by positivity
  have hexec : 0.0086 ≤ weightedSuccess (2 ^ 4096) (execHitWeight fixture (2 ^ 4096))
      ((d.install R).runLaw R S) := by
    rw [weightedSuccess_execHitWeight_eq fixture hQ cfBound_complete ((d.install R).runLaw R S)]
    exact cfAll cfBound cfBound_complete
  refine ⟨⟨eraseFit, maskEq, inputs, slots, off, fun i hi => (inputs.sites i hi).2,
    inputs.capacity, comp, mass, tv, by linarith, hexec⟩, tcount⟩

/-- **ExactCertificate binding (no `WordAccuracy` premise):**
Discharges `Words.WordAccuracy Model.qs` via `wordAccuracy_proved` and binds `execCFDecode`
to `P.runLaw R S` on the exact same retimed execution. -/
theorem exactCuts_exec_recovery {P : Installed} {R : RunLayout}
    {S : ℕ → Setup (referencePrecision ℓe)} {ws : List ℕ}
    (fit : FitsWindows ws) (hlen : ws.length ≤ 158) (inputs : RunInputs ws S R)
    (cuts : ∀ i < R.sched.length, P.ExactCuts R i)
    (shared : ∀ i < R.sched.length, P.ExactShared R i)
    (replay : ∀ i < R.sched.length, P.ExactReplay R i) :
    InstalledExecRecovery ws S R P ∧
    (P.run (P.retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map P.insertedT).sum := by
  have eligible : CertifiedCount ws.length := (certifiedCount_iff ws.length).mpr hlen
  obtain ⟨eraseFit, maskEq, inputs', slots, off, comp, mass, tv, tcount, _, cfAll⟩ :=
    recovery_of_exactCuts fit eligible wordAccuracy_proved inputs cuts shared replay
  have hQ : 0 < (2 ^ 4096 : ℕ) := by positivity
  have hexec : 0.0086 ≤ weightedSuccess (2 ^ 4096) (execHitWeight fixture (2 ^ 4096))
      (P.runLaw R S) := by
    rw [weightedSuccess_execHitWeight_eq fixture hQ cfBound_complete (P.runLaw R S)]
    exact cfAll cfBound cfBound_complete
  exact ⟨⟨eraseFit, maskEq, inputs', slots, off, fun i hi => (inputs'.sites i hi).2,
    inputs'.capacity, comp, mass, tv, by linarith, hexec⟩, tcount⟩

/-- **TernaryRecovery binding (no `WordAccuracy` premise):**
Discharges `Words.WordAccuracy Model.qs` internally and binds the executable CF decoder
directly to `Ternary.recovery`. Only the local site contexts (`outer`, `legs`) remain as
parametric inputs (unified across all 155 leaves by `GeneralLeafContext`). -/
theorem ternary_exec_recovery (p : Ternary.Parts) {R : RunLayout}
    {S : ℕ → Setup (referencePrecision ℓe)} {ws : List ℕ}
    (fit : FitsWindows ws) (hlen : ws.length ≤ 158) (inputs : RunInputs ws S R)
    (outer : ∀ j < R.sched.length, ∀ g r, Ternary.Context p R S j g r)
    (legs : ∀ j < R.sched.length, ∀ r, Context56 (Ternary.parts56 p R S) R S j r) :
    let d := Ternary.parts56 p R S
    InstalledExecRecovery ws S R (d.install R) ∧
    ((d.install R).run ((d.install R).retime R)).tcount + ws.length * removedT =
      scheduleT ws + ((List.range ws.length).map fun i =>
        (d.u1 i).tcost + ((d.before i).tcost + (physical56 R (d.extras i)).tcost +
          (d.after i).tcost) + (d.u5 i).tcost).sum := by
  have eligible : CertifiedCount ws.length := (certifiedCount_iff ws.length).mpr hlen
  exact exec_of_recovery56
    (Ternary.recovery p fit eligible wordAccuracy_proved inputs outer legs)

#print axioms exec_of_recovery56
#print axioms exactCuts_exec_recovery
#print axioms ternary_exec_recovery

end Shor.VE2.Native.Installed.ExecDecoder
