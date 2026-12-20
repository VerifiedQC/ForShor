import ForShor.ShorVerification.Submission.WindowedPolicyResolve
import ForShor.Extensions.VE2.Windowed.VariableWindowCert
import ForShor.Extensions.VE2.Windowed.DecoderBinding
import ForShor.Extensions.VE2.Windowed.Lookup44Bridge
import ForShor.Extensions.VE2.Windowed.SiblingCleanReturn
import ForShor.Extensions.VE2.Windowed.GeneralLeafContextV2
import ForShor.Extensions.VE2.Windowed.WindowedSubmission

/-!
# The acceptance check for a windowed order-finding submission (`WindowedPolicyCheck.lean`)

`lean_lib WindowedPolicySubmission` is rooted here, so **building this file is the check**.
Nothing in it is edited by a submitter; everything it reads comes from
[`WindowedPolicyTemplate.lean`](WindowedPolicyTemplate.lean) via
[`WindowedPolicyResolve.lean`](WindowedPolicyResolve.lean).

Because `WindowedPolicySubmission` is a `lean_lib` (`.olean` only) while
`forshor_windowed_policy_submission` (`WindowedPolicyMain.lean`) imports only the zero-Mathlib
`WindowedPolicyResolve.lean`, CI checks all six Mathlib-backed `Windowed/*` kernel certificates
without compiling thousands of Mathlib `.c.o` object files into the printer binary.
-/

namespace Shor.WindowedPolicy

private theorem sum_replicate_nat (k w : Nat) : (List.replicate k w).sum = k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem expandWindows_sum (runs : List (Nat × Nat)) :
    (expandWindows runs).sum = runSum runs := by
  induction runs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [expandWindows, runSum, List.sum_append, sum_replicate_nat, ih]

theorem expandWindows_length (runs : List (Nat × Nat)) :
    (expandWindows runs).length = runCount runs := by
  induction runs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [expandWindows, runCount, List.length_append, List.length_replicate, ih]

theorem expandWindows_mem_bounds (runs : List (Nat × Nat))
    (h : runsValid runs = true) :
    ∀ c ∈ expandWindows runs, 9 ≤ c ∧ c ≤ 27 := by
  induction runs with
  | nil =>
    intro c hc
    simp only [expandWindows] at hc
    cases hc
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [runsValid, Bool.and_eq_true] at h
    have hkw := of_decide_eq_true h.1
    intro c hc
    simp only [expandWindows] at hc
    rcases List.mem_append.mp hc with hleft | hright
    · have hcw : c = w := (List.mem_replicate.mp hleft).2
      rw [hcw]
      exact hkw.2
    · exact ih h.2 c hright

/-- Kernel proof that the zero-Mathlib `scheduleT` used by `WindowedPolicyMain` is
    equal to `Shor.VE2.Native.scheduleT`. -/
theorem scheduleT_eq_native (ws : List Nat) :
    scheduleT ws = _root_.Shor.VE2.Native.scheduleT ws := by
  simp only [scheduleT, _root_.Shor.VE2.Native.scheduleT, compactWindowT, _root_.Shor.VE2.Native.compactWindowT]

end Shor.WindowedPolicy

namespace WindowedSubmission

open Shor.Audit

/-! ## Kernel-checked schedule & design acceptance theorems -/

/-- Every submitted `(count, width)` run has `0 < count` and `9 ≤ width ≤ 27`. -/
theorem submitted_runs_valid :
    _root_.Shor.WindowedPolicy.runsValid _root_.WindowedSubmission.submittedWindows = true := by
  decide +kernel

/-- Submitted runs cover exactly `4096` exponent bits. -/
theorem submitted_runs_sum :
    _root_.Shor.WindowedPolicy.runSum _root_.WindowedSubmission.submittedWindows = 4096 := by
  decide +kernel

/-- Submitted window count satisfies the certified recovery ceiling `≤ 158`
    (admitting `152..158` and rejecting `159` and `256×16` at compile time). -/
theorem submitted_runs_count_le :
    _root_.Shor.WindowedPolicy.runCount _root_.WindowedSubmission.submittedWindows ≤ 158 := by
  decide +kernel

/-- **Hardware feasibility (`FitsWindows`):** expanded submitted widths sum to `4096`
    and every width lies in `[9, 27]`. -/
theorem submitted_fits :
    _root_.Shor.VE2.Native.FitsWindows
      (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows) :=
  ⟨(_root_.Shor.WindowedPolicy.expandWindows_sum _root_.WindowedSubmission.submittedWindows).trans
      _root_.WindowedSubmission.submitted_runs_sum,
   _root_.Shor.WindowedPolicy.expandWindows_mem_bounds _root_.WindowedSubmission.submittedWindows
      _root_.WindowedSubmission.submitted_runs_valid⟩

/-- **Certified window count (`CertifiedCount`):** accepts `152..158` (`TV ≤ 0.005` and
    exact-order floor `≥ 0.0086`), rejecting `159` and `256×16` at compile time. -/
theorem submitted_certified_count :
    _root_.Shor.VE2.Native.RunLayout.CertifiedCount
      (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows).length := by
  rw [_root_.Shor.VE2.Native.RunLayout.certifiedCount_iff,
      _root_.Shor.WindowedPolicy.expandWindows_length]
  exact _root_.WindowedSubmission.submitted_runs_count_le

/-- Derived certified count range (`152 ≤ m ≤ 158`). -/
theorem submitted_count_range :
    152 ≤ (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows).length ∧
    (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows).length ≤ 158 :=
  ⟨(_root_.Shor.VE2.Native.VariableWindow.fitsWindows_count_range
      _root_.WindowedSubmission.submitted_fits).1,
   (_root_.Shor.VE2.Native.RunLayout.certifiedCount_iff _).mp
      _root_.WindowedSubmission.submitted_certified_count⟩

/-- **Unconditional one-shot recovery with executable Euclidean continued-fraction decoder:**
    discharges `Words.WordAccuracy Model.qs` internally via `WordAccuracyCert.wordAccuracy_proved`
    (zero open `WordAccuracy` premise). -/
theorem submitted_recovers :
    _root_.Shor.VE2.Native.VariableWindow.RecoversWithExecDecoder
      (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows) :=
  _root_.Shor.VE2.Native.VariableWindow.recovers_with_exec_decoder
    (_root_.Shor.WindowedPolicy.expandWindows _root_.WindowedSubmission.submittedWindows)
    _root_.WindowedSubmission.submitted_fits
    ((_root_.Shor.VE2.Native.RunLayout.certifiedCount_iff _).mp
      _root_.WindowedSubmission.submitted_certified_count)

/-- **Composable design selector validation:** verifies provider identifiers, synthesis
    backend, and readout mode at compile time via `decide +kernel`. -/
theorem submitted_design_valid :
    _root_.Shor.WindowedPolicy.designSelectorsValid
      _root_.WindowedSubmission.resolvedPPProvider
      _root_.WindowedSubmission.resolvedPTPProvider
      _root_.WindowedSubmission.resolvedSynthesis
      _root_.WindowedSubmission.resolvedReadout = true := by
  decide +kernel

/-! ## Complete foundation audits (`#assert_axioms` + explicit `#print axioms`) -/

#assert_axioms _root_.WindowedSubmission.submitted_runs_valid
#assert_axioms _root_.WindowedSubmission.submitted_runs_sum
#assert_axioms _root_.WindowedSubmission.submitted_runs_count_le
#assert_axioms _root_.WindowedSubmission.submitted_fits
#assert_axioms _root_.WindowedSubmission.submitted_certified_count
#assert_axioms _root_.WindowedSubmission.submitted_count_range
#assert_axioms _root_.WindowedSubmission.submitted_recovers
#assert_axioms _root_.WindowedSubmission.submitted_design_valid
#assert_axioms _root_.Shor.WindowedPolicy.scheduleT_eq_native

#assert_axioms _root_.Shor.VE2.Native.Words.KernelCert.wordAccuracy_proved
#assert_axioms _root_.Shor.VE2.Native.VariableWindow.recovers_with_exec_decoder
#assert_axioms _root_.Shor.VE2.Native.PrefixLookup.lookup44_all_certified
#assert_axioms _root_.Shor.VE2.Native.Siblings.sibling_families_semantic_closure
#assert_axioms _root_.Shor.VE2.Native.GeneralContext.exactCuts_of_leafChains
#assert_axioms _root_.Shor.VE2.Native.Installed.ExecDecoder.ternary_exec_recovery

#print axioms _root_.WindowedSubmission.submitted_fits
#print axioms _root_.WindowedSubmission.submitted_certified_count
#print axioms _root_.WindowedSubmission.submitted_count_range
#print axioms _root_.WindowedSubmission.submitted_recovers
#print axioms _root_.WindowedSubmission.submitted_design_valid

end WindowedSubmission
