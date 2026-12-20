import ForShor.Extensions.VE2.M1Recovery
import ForShor.Extensions.VE2.Windowed.WordAccuracyCert
import ForShor.Extensions.VE2.Windowed.DecoderSpec

/-!
# W06 / R02 · Variable Window Counts (`156 / 157 / 158`), 304-Count Trichotomy & Dual Refusals (`159`, `256×16`)

Certifies:
1. **304-count feasibility range:** every `FitsWindows ws` schedule satisfies `152 ≤ ws.length ≤ 455`.
2. **Exact certificate trichotomy:**
   * `152 ≤ m ≤ 158`: passes BOTH `TV ≤ 0.005` and recovery `0.0086 ≤ 0.01328 - comparisonCap m`.
   * `159 ≤ m ≤ 170`: passes `TV ≤ 0.005`, FAILS recovery (`< 0.0086`).
   * `171 ≤ m ≤ 455`: FAILS BOTH `TV` and recovery.
3. **Unconditional one-shot executable-decoder recovery** (discharging `Words.WordAccuracy Model.qs`
   internally via `KernelCert.wordAccuracy_proved` and binding `Decoder.execCFDecode`) on:
   `schedule156`, `reference157`, `shortFirst` (25-first 157), `schedule158`, and `schedule158Balanced`.
4. **Explicit dual refusals** on `schedule159` (recovery refusal) and `256×16` (dual TV + recovery refusal).
-/

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native Shor.VE2.Native.RunLayout
open Shor.VE2.Native.M1 Shor.VE2.Native.LayoutNV Shor.VE2.Native.Decoder
open Shor.VE2.Native.Words.KernelCert Shor.Reference W1.RunENV

namespace Shor.VE2.Native.VariableWindow

/-! ## 1. Exact 304-count feasibility range (`152 .. 455`) -/

private theorem list_sum_bounds {lo hi : ℕ} (ws : List ℕ) (h : ∀ c ∈ ws, lo ≤ c ∧ c ≤ hi) :
    lo * ws.length ≤ ws.sum ∧ ws.sum ≤ hi * ws.length := by
  induction ws with
  | nil => simp
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have hcs := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.sum_cons]
    constructor <;> nlinarith

/-- Every hardware-feasible schedule (`ws.sum = 4096`, widths in `[9, 27]`) has between
`152` and `455` windows inclusive (`455 - 152 + 1 = 304` feasible window counts). -/
theorem fitsWindows_count_range {ws : List ℕ} (fit : FitsWindows ws) :
    152 ≤ ws.length ∧ ws.length ≤ 455 := by
  obtain ⟨hlo, hhi⟩ := list_sum_bounds ws fit.2
  rw [fit.1] at hlo hhi
  omega

/-! ## 2. Exact TV and recovery boundary trichotomy -/

theorem tv_cap_iff (m : ℕ) : comparisonCap m ≤ 0.005 ↔ m ≤ 170 := by
  unfold comparisonCap
  constructor
  · intro h
    by_contra hn
    have hlo : (171 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 171 ≤ m by omega)
    linarith only [h, hlo]
  · intro h
    have hhi : (m : ℝ) ≤ 170 := by exact_mod_cast h
    linarith only [hhi]

theorem recovery_floor_iff (m : ℕ) :
    0.0086 ≤ 0.01328 - comparisonCap m ↔ m ≤ 158 := by
  unfold comparisonCap
  constructor
  · intro h
    by_contra hn
    have hlo : (159 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 159 ≤ m by omega)
    linarith only [h, hlo]
  · intro h
    have hhi : (m : ℝ) ≤ 158 := by exact_mod_cast h
    linarith only [hhi]

/-- Complete 3-way classification of all window counts under `comparisonCap`. -/
theorem window_count_trichotomy (m : ℕ) :
    (m ≤ 158 →
      comparisonCap m ≤ 0.005 ∧ 0.0086 ≤ 0.01328 - comparisonCap m ∧ CertifiedCount m) ∧
    (159 ≤ m → m ≤ 170 →
      comparisonCap m ≤ 0.005 ∧ 0.01328 - comparisonCap m < 0.0086 ∧ ¬ CertifiedCount m) ∧
    (171 ≤ m →
      0.005 < comparisonCap m ∧ 0.01328 - comparisonCap m < 0.0086 ∧ ¬ CertifiedCount m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    exact ⟨(tv_cap_iff m).mpr (by omega), (recovery_floor_iff m).mpr hm,
      (certifiedCount_iff m).mpr hm⟩
  · intro hlo hhi
    have hfail : ¬ (0.0086 ≤ 0.01328 - comparisonCap m) := by
      rw [recovery_floor_iff]; omega
    exact ⟨(tv_cap_iff m).mpr hhi, lt_of_not_ge hfail, fun hc => hfail hc.2⟩
  · intro hlo
    have htv : ¬ (comparisonCap m ≤ 0.005) := by rw [tv_cap_iff]; omega
    have hrec : ¬ (0.0086 ≤ 0.01328 - comparisonCap m) := by rw [recovery_floor_iff]; omega
    exact ⟨lt_of_not_ge htv, lt_of_not_ge hrec, fun hc => htv hc.1⟩

/-! ## 3. Unconditional same-run recovery with computable executable decoder -/

/-- One-shot physical recovery with the executable Euclidean CF decoder `execCFDecode`,
strictly on ONE shared witness `(S, R)` with non-identity sites, 27-wire pool, normalized
unit mass, `TV ≤ 0.005` (`δ = 0.01`), and exact-order probability `≥ 0.0086`.
NO `WordAccuracy` hypothesis remains open. -/
def RecoversWithExecDecoder (ws : List ℕ) : Prop :=
  ∃ (S : ℕ → VE2.Setup (referencePrecision ℓe)) (R : RunLayout),
    R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
    (∀ i < ws.length, R.T i = Participant.table ws i) ∧
    (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
    R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧
    27 ≤ (S 0).w.anc.width ∧ DistributionComparison R S Model.qs ∧
    HasSum (physicalLaw R S Model.qs) 1 ∧
    (∑' o, |physicalLaw R S Model.qs o -
      W1.scLaw Model.qs (Run.addr S) (Run.idealG S) ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    0.0086 ≤ weightedSuccess (2 ^ 4096) (execHitWeight fixture (2 ^ 4096)) (physicalLaw R S Model.qs)

/-- Generic unconditional recovery theorem for ANY schedule with `FitsWindows ws` and `ws.length ≤ 158`. -/
theorem recovers_with_exec_decoder (ws : List ℕ) (fit : FitsWindows ws)
    (hlen : ws.length ≤ 158) : RecoversWithExecDecoder ws := by
  have eligible : CertifiedCount ws.length := (certifiedCount_iff ws.length).mpr hlen
  obtain ⟨S, R, hw, f, sched, table, sites, prep, shared, cap, comparison, tv, _, cfBound_rec⟩ :=
    installed_recovery ws fit eligible wordAccuracy_proved
  refine ⟨S, R, hw, f, sched, table, sites, prep, shared, cap, comparison,
    comparison.physical_mass, tv, ?_⟩
  have hrec := cfBound_rec cfBound cfBound_complete
  have hQ : 0 < (2 ^ 4096 : ℕ) := by positivity
  rwa [weightedSuccess_execHitWeight_eq fixture hQ cfBound_complete (physicalLaw R S Model.qs)]

/-! ## 4. Concrete named positive schedules (`156`, `ref-157`, `25-first 157`, `158`) -/

def reference157 : List ℕ := List.replicate 14 27 ++ List.replicate 143 26
def schedule158Balanced : List ℕ := List.replicate 146 26 ++ List.replicate 12 25

set_option maxRecDepth 100000 in
theorem reference157_fits : FitsWindows reference157 := by
  unfold FitsWindows reference157; decide +kernel

set_option maxRecDepth 100000 in
theorem schedule156_fits : FitsWindows schedule156 := by
  unfold FitsWindows schedule156; decide +kernel

set_option maxRecDepth 100000 in
theorem schedule158_fits : FitsWindows schedule158 := by
  unfold FitsWindows schedule158; decide +kernel

set_option maxRecDepth 100000 in
theorem schedule158Balanced_fits : FitsWindows schedule158Balanced := by
  unfold FitsWindows schedule158Balanced; decide +kernel

theorem recovers_exec_156 : RecoversWithExecDecoder schedule156 :=
  recovers_with_exec_decoder schedule156 schedule156_fits (by simp [schedule156])

theorem recovers_exec_ref157 : RecoversWithExecDecoder reference157 :=
  recovers_with_exec_decoder reference157 reference157_fits (by simp [reference157])

theorem recovers_exec_shortFirst157 : RecoversWithExecDecoder shortFirst :=
  recovers_with_exec_decoder shortFirst shortFirst_fits (by rw [shortFirst_length]; decide)

theorem recovers_exec_158 : RecoversWithExecDecoder schedule158 :=
  recovers_with_exec_decoder schedule158 schedule158_fits (by simp [schedule158])

theorem recovers_exec_158_balanced : RecoversWithExecDecoder schedule158Balanced :=
  recovers_with_exec_decoder schedule158Balanced schedule158Balanced_fits
    (by simp [schedule158Balanced])

/-! ## 5. Explicit Dual Refusals (`159` and `256×16`) -/

/-- `159` windows: hardware-feasible and passes `TV ≤ 0.005`, but FAILS recovery (`< 0.0086`). -/
theorem refusal_159 :
    FitsWindows schedule159 ∧
    schedule159.length = 159 ∧
    comparisonCap schedule159.length ≤ 0.005 ∧
    0.01328 - comparisonCap schedule159.length < 0.0086 ∧
    ¬ CertifiedCount schedule159.length := by
  have hlen : schedule159.length = 159 := by
    have h0 : schedule159.length =
        (List.replicate 38 (25 : ℕ)).length + (List.replicate 121 (26 : ℕ)).length :=
      List.length_append (as := List.replicate 38 (25 : ℕ)) (bs := List.replicate 121 (26 : ℕ))
    have h1 : (List.replicate 38 (25 : ℕ)).length = 38 := List.length_replicate
    have h2 : (List.replicate 121 (26 : ℕ)).length = 121 := List.length_replicate
    have h3 : (38 + 121 : ℕ) = 159 := rfl
    exact h0.trans ((congrArg (fun x : ℕ => x + (List.replicate 121 (26 : ℕ)).length) h1).trans
      ((congrArg (fun x : ℕ => (38 : ℕ) + x) h2).trans h3))
  obtain ⟨htv, hrec, hnc⟩ := (window_count_trichotomy 159).2.1 (by decide) (by decide)
  exact ⟨fitted_refusals.1, hlen, hlen ▸ htv, hlen ▸ hrec, hlen ▸ hnc⟩

/-- `256×16`: hardware-feasible, but FAILS BOTH `TV ≤ 0.005` AND recovery `≥ 0.0086` (dual refusal). -/
theorem refusal_256x16 :
    FitsWindows Participant.Resources.changedCount ∧
    Participant.Resources.changedCount.length = 256 ∧
    0.005 < comparisonCap Participant.Resources.changedCount.length ∧
    0.01328 - comparisonCap Participant.Resources.changedCount.length < 0.0086 ∧
    ¬ CertifiedCount Participant.Resources.changedCount.length := by
  have hlen : Participant.Resources.changedCount.length = 256 := by
    rw [Participant.Resources.changedCount, List.length_replicate]
  obtain ⟨htv, hrec, hnc⟩ := (window_count_trichotomy 256).2.2 (by decide)
  exact ⟨Participant.Resources.changedCount_fits, hlen, hlen ▸ htv, hlen ▸ hrec, hlen ▸ hnc⟩

#print axioms fitsWindows_count_range
#print axioms window_count_trichotomy
#print axioms recovers_with_exec_decoder
#print axioms recovers_exec_156
#print axioms recovers_exec_ref157
#print axioms recovers_exec_shortFirst157
#print axioms recovers_exec_158
#print axioms recovers_exec_158_balanced
#print axioms refusal_159
#print axioms refusal_256x16

end Shor.VE2.Native.VariableWindow
