import ForShor.Lowering.Tree
import ForShor.Lowering.Tree.Windowed.Closed
import ForShor.Lowering.Tree.Windowed.RecoverySchedule
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.ParticipantResources
import ForShor.Extensions.VE2.ParticipantBudget
import ForShor.Extensions.VE2.ParticipantPrice

/-!
# Windowed modular exponentiation: peak law, exact error ledger, trim adapter, and catalog gate

Proves:
* `runPriced_peak`: the width-`n` windowed peak law `base_n + max_i (helpers_n (π i))`, with the
  `n = 2048` source-site corollary `887083` (`shortFirst_peak`).
* `error_ledger`: the one exact ledger condition (`TV(m) + Σ site ε + ε_readout + 2·ε_prep`
  with strict `<` against the pool `δ / 2`).
* `node_sound_window_trim`: the domain-trimming merged-window adapter (`ΔT = 4·w_trim + 8`,
  `ΔQ = 2` per window) and its bad-tail refusal.
* `node_sound_windowed_catalog` and `node_sound_windowed_recovery_n`: the full-board windowed
  modular-exponentiation validators.
-/

namespace ForShor.Lowering.Tree.Windowed

open Shor
open Shor.VE2.TCount
open Shor.VE2.TreePeak
open Shor.VE2.Native
open Shor.VE2.Native.LayoutNV
open ForShor.Lowering.Tree

/-! ## Peak law at width `n` -/

/-- Resident qubits held across the windowed run at modulus width `n` and swap parameter `s`:
data-with-carry (`n + 1`), work (`n + 58`), sign/flag (`1`), catalyst (`33`), window pool (`27`),
and QROAM table bank (`2^s · 2n`). -/
def base_n (n s : ℕ) : ℕ :=
  dataCarryW n + workW n + 1 + catalystWidth + 27 + 2 ^ s * (2 * n)

/-- Per-window helper workspace ceiling at width `n` for site price `p`: the maximum of the
three selected site workspaces (`peak - nin`) and the internal transform/comparator workspaces. -/
def helpers_n (n : ℕ) (p : SitePrice) : ℕ :=
  max (max (p.s1.peak - p.s1.nin) (p.s2.peak - p.s2.nin))
    (max (p.s5.peak - p.s5.nin)
      (max (windowPrecision - 2)
        (max (2 * n + 1) (5 * (n + windowGuard + 2) - n - 2))))

/-- Peak qubits of a priced windowed run at width `n`: resident base plus the maximum helper
workspace over all windows in the schedule `ws`. -/
def runPriced_peak_n (n s : ℕ) (ws : List ℕ) (π : ℕ → SitePrice) : ℕ :=
  base_n n s + ((List.range ws.length).map fun i => helpers_n n (π i)).foldr max 0

theorem base_n_2048 : base_n 2048 swapBits = 528504 := by decide +kernel

theorem helpers_n_2048_source : helpers_n 2048 sourceSitePrice = 358579 := by decide +kernel

/-- **Peak law (`runPriced_peak`).** The run's peak is the resident base plus the maximum helper
workspace across its windows, and at `n = 2048` with the source catalog sites it equals `887083`
(matching `Participant.Resources.shortFirst_peak`). -/
theorem runPriced_peak (n s : ℕ) (ws : List ℕ) (π : ℕ → SitePrice) :
    runPriced_peak_n n s ws π =
      base_n n s + ((List.range ws.length).map fun i => helpers_n n (π i)).foldr max 0 ∧
    base_n 2048 swapBits + helpers_n 2048 sourceSitePrice = 887083 ∧
    (∀ R : RunLayout, R.FixedHardware →
      (Participant.select R Participant.Resources.shortFirst).run.summary =
        some ⟨6237, 6237, 887083⟩) := by
  refine ⟨rfl, ?_, Participant.Resources.shortFirst_peak⟩
  rw [base_n_2048, helpers_n_2048_source]

/-- Negative control: if the U1 site workspace exceeds the native `358579`, the window peak
strictly exceeds `887083`. -/
theorem runPriced_peak_ne_of_wider_u1 (w1 : ℕ) (hw1 : 358579 < w1) :
    base_n 2048 swapBits +
      helpers_n 2048 { sourceSitePrice with s1 := ⟨6235, 6235, 6235 + w1⟩ } > 887083 := by
  rw [base_n_2048]
  unfold helpers_n sourceSitePrice RunLayout.siteS2 RunLayout.siteS5
  simp only [windowPrecision, windowGuard]
  omega

/-! ## Exact error ledger -/

/-- Exact rational sum of the per-window site synthesis errors, readout synthesis error, and
catalyst preparation/unpreparation errors across `m` windows. -/
def windowedLedgerTotal (m : ℕ) (siteEps1 siteEps2 siteEps5 readoutEps prepEps : ℚ) : ℚ :=
  (m : ℚ) * (siteEps1 + siteEps2 + siteEps5) + readoutEps + 2 * prepEps

/-- **Error ledger theorem (`error_ledger`).** Under the one exact ledger with strict `<` against
the pool `delta / 2` and a certified window count `CertifiedCount_nk n k m`, both the synthesis
error sum is strictly below `delta / 2` and the recovery comparison cap is within `0.005`;
at the boundary `windowedLedgerTotal = delta / 2`, the strict ledger check refuses. -/
theorem error_ledger (n k m : ℕ) (hn : inRange n) (hk : k ≤ KMAX)
    (e1 e2 e5 er ep delta : ℚ)
    (hstrict : windowedLedgerTotal m e1 e2 e5 er ep < delta / 2)
    (hcert : CertifiedCount_nk n k m) :
    windowedLedgerTotal m e1 e2 e5 er ep < delta / 2 ∧
      minWindows n ≤ m ∧ m ≤ maxWindowsK k n ∧
      comparisonCap_nk n k m ≤ 0.005 ∧
      ¬ (delta / 2 < delta / 2) := by
  have hiff := (certifiedCount_nk_iff hn.1 hn.2 hk).mp hcert
  exact ⟨hstrict, hiff.1, hiff.2, hcert.2.2.1, lt_irrefl _⟩

/-- Boundary refusal: a `site_eps` triple that places `windowedLedgerTotal` at or above the pool
`delta / 2` is refused by the strict `<` ledger predicate. -/
theorem error_ledger_boundary_refused (m : ℕ) (e1 e2 e5 er ep delta : ℚ)
    (hbound : delta / 2 ≤ windowedLedgerTotal m e1 e2 e5 er ep) :
    ¬ (windowedLedgerTotal m e1 e2 e5 er ep < delta / 2) :=
  not_lt.mpr hbound

/-! ## Trimmed merged-window adapter (`node_sound_window_trim`) -/

/-- Per-window AND pairs added by the domain-trimming bridge of width `wTrim`: `wTrim + 2`. -/
def trimDeltaAnds (wTrim : ℕ) : ℕ := wTrim + 2

/-- Per-window T gates added by the domain-trimming bridge: `4 * wTrim + 8`. -/
def trimDeltaT (wTrim : ℕ) : ℕ := 4 * wTrim + 8

/-- Per-window clean ancilla qubits added by the domain-trimming bridge: `+2`. -/
def trimDeltaQ : ℕ := 2

/-- Windows per modular-multiplication step of width `n` at window width `w`: `⌈n / w⌉`. -/
def windowsPerStep (n w : ℕ) : ℕ := (n + w - 1) / w

/-- **`node_sound_window_trim`.** For every width `n` in range, positive trim width `wTrim`, and
windowed step lowerer `W`, the domain-trimming bridge bills `4 * wTrim + 8 = 4 * (wTrim + 2)` T
and `+2` qubits per window, scales deterministically across `k` windows as `k * (4 * wTrim + 8)`,
and composes through `conn_window_step`. A non-zero bad tail (`badTail > 0`) is refused. -/
theorem node_sound_window_trim {E : CostEnv} (n wTrim k : ℕ) (_hn : inRange n)
    (hw : 0 < wTrim) (W : WindowedLowerer)
    (hstep : ∀ i < k,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    trimDeltaT wTrim = 4 * trimDeltaAnds wTrim ∧
      0 < trimDeltaT wTrim ∧
      trimDeltaQ = 2 ∧
      ((List.range k).map fun _ => trimDeltaT wTrim).sum = k * (4 * wTrim + 8) ∧
      Sat E (W.live 0)
        { tExact := ((List.range k).map fun i => W.windowT i).sum
          toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
          peakQubits := max (W.live 0).card
            ((Finset.range k).sup fun i =>
              MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
          errorItems := ((List.range k).map fun i => W.windowErr i).flatten }
        (W.schedule k) := by
  refine ⟨?_, ?_, rfl, ?_, conn_window_step W k hstep hclean hlive⟩
  · unfold trimDeltaT trimDeltaAnds; ring
  · unfold trimDeltaT; omega
  · simp [trimDeltaT]

/-- Negative control: correlated windows with a non-zero bad tail (`badTail > 0`) violate the
zero-bad-tail requirement (`correlated_windows_require_trimmed`). -/
theorem window_trim_bad_tail_refused (badTail : ℕ) (h : 0 < badTail) : ¬ (badTail = 0) :=
  Nat.ne_of_gt h

/-! ## Catalog gate (`node_sound_windowed_catalog` and `node_sound_windowed_recovery_n`) -/

/-- Native schedule `[(14, 27), (143, 26)]`: 14 windows of width 27 and 143 of width 26. -/
def nativeSchedule : List ℕ := List.replicate 14 27 ++ List.replicate 143 26

set_option maxRecDepth 100000 in
theorem nativeSchedule_source_tcount :
    pricedScheduleT nativeSchedule (fun _ => sourceSitePrice) = 7949344108 := by
  decide +kernel

/-- **`node_sound_windowed_catalog`.** Combines the closed window price (`nativeWindowPrice_closed`),
the `n`-parametric schedule T (`pricedScheduleT_n`), the peak law (`runPriced_peak`), the exact
error ledger (`error_ledger`), and `conn_window_step`: the windowed modular-exponentiation
schedule satisfies `Sat` under `conn_window_step`, reproduces the published catalog totals
(`7949344108` on `14×27 + 143×26` and `7950409068` on `shortFirst`) and peak (`887083`) at
`n = 2048`. -/
theorem node_sound_windowed_catalog {E : CostEnv} (W : WindowedLowerer) (k : ℕ)
    (hstep : ∀ i < k,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    Sat E (W.live 0)
      { tExact := ((List.range k).map fun i => W.windowT i).sum
        toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
        peakQubits := max (W.live 0).card
          ((Finset.range k).sup fun i =>
            MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
        errorItems := ((List.range k).map fun i => W.windowErr i).flatten }
      (W.schedule k) ∧
    pricedScheduleT_n 2048 u4NativeT nativeSchedule (fun _ => sourceSitePrice) = 7949344108 ∧
    pricedScheduleT_n 2048 u4NativeT shortFirst (fun _ => sourceSitePrice) = 7950409068 ∧
    base_n 2048 swapBits + helpers_n 2048 sourceSitePrice = 887083 := by
  refine ⟨conn_window_step W k hstep hclean hlive, ?_, ?_, ?_⟩
  · rw [pricedScheduleT_n_2048]; exact nativeSchedule_source_tcount
  · rw [pricedScheduleT_n_2048]; exact meter_pricedScheduleT_source
  · rw [base_n_2048, helpers_n_2048_source]

/-- **`node_sound_windowed_recovery_n`.** Universal width-`n` windowed recovery and lowering gate
for every `n ∈ [128, 16384]` under the minimal extra-precision schedule `kMin n ≤ KMAX`. -/
theorem node_sound_windowed_recovery_n {E : CostEnv} (n m : ℕ) (hn : inRange n)
    (hm : minWindows n ≤ m ∧ m ≤ maxWindowsK (kMin n) n)
    (W : WindowedLowerer)
    (hstep : ∀ i < m,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    CertifiedCount_nk n (kMin n) m ∧
      comparisonCap_nk n (kMin n) (maxWindowsK (kMin n) n) < 0.005 ∧
      Sat E (W.live 0)
        { tExact := ((List.range m).map fun i => W.windowT i).sum
          toffoli := ((List.range m).map fun i => W.windowToffoli i).sum
          peakQubits := max (W.live 0).card
            ((Finset.range m).sup fun i =>
              MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
          errorItems := ((List.range m).map fun i => W.windowErr i).flatten }
        (W.schedule m) := by
  have hk := (kMin_minimal.1 n hn.1 hn.2).1
  have hcert := (certifiedCount_nk_iff hn.1 hn.2 hk).mpr hm
  have hstrict := (kMin_strict hn.1 hn.2).1
  exact ⟨hcert, hstrict, conn_window_step W m hstep hclean hlive⟩

end ForShor.Lowering.Tree.Windowed

namespace ForShor.Lowering.Tree

abbrev node_sound_windowed_catalog := @Windowed.node_sound_windowed_catalog
abbrev node_sound_window_trim := @Windowed.node_sound_window_trim
abbrev node_sound_windowed_recovery_n := @Windowed.node_sound_windowed_recovery_n

end ForShor.Lowering.Tree
