import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Support.Language
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Values.Exact
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Threshold

/-!
# The PhaseProduct board's check of a policy, for any interpolation points

The PhaseProduct board admits a policy when every band's table passes STO's per-table contract
(`TableGeneration/RecursiveCost/BandedPolicy/Defs.lean`, `PolicyTable.check`) and the policy obeys the
exact-width threshold rule (`Threshold.lean`, `chainContractsTight`) at the board width. STO's mirror
decides both for a policy whose points are all dyadic: `PolicyTable.check` has the conjunct
`pts.all validPoint?` (`0`, `∞` and signed powers of two and their reciprocals). That conjunct is the
only place STO looks at what a point is. No proof in STO's mirror uses it: every proof that starts from
`check` keeps the length, the normalised distinctness, the consumption, the safety and the round trip,
and discards the point clause; the exact width (`Tight.lean`) reads only the program. So for a table
with any other point (3, 1/3, 5, ...) the same contract without that conjunct, and the same width rule,
are what the board needs, and this file states and decides them here, in ForShor, which builds every
submission.

## What is here

* `tableCheckGeneral T`: STO's per-table contract without `validPoint?` (`2 ≤ k`, `2k - 1` points,
  pairwise distinct after normalisation, ordered consumption, no `addScaled` onto itself, the program
  returns to the start). `tableCheckGeneral_iff` unfolds it; `tableCheckGeneral_iff_framework` says it
  in the Framework's language (`ProgConsumesPtsSafe`, `run? … = some …`). The Boolean checkers are the
  PhaseTripleProduct development's (`PTP.progConsumesPts?`, `PTP.safeProg?`, `PTP.returnsToStartCheck`),
  which are generic in the arity and already proved equal to the Framework's propositions.
* `tightWidth T n`: the exact width (STO's `PolicyTable.tightWidth`: the least signed width holding
  every register value the program reaches, over the floor-limb box of an operand of width `n`). It is
  `PTP.ptpTightWidth` on the same arity and program: both are defined on one operand's box and read
  nothing else. `tightWidth_le_iff` (soundness and minimality) holds for every table whose program
  returns to the start state, whatever its points (`PTP.tight_le_iff_of_run`, the PhaseTripleProduct
  theorem with its contract hypothesis narrowed to the round trip, which is all its proof uses).
* `ladder P n` and `chainContractsTight P n`: the exact-width ladder and the threshold rule (every band
  chosen on the exact-width recursion from `n` strictly shrinks the width and is applied at a width
  `≥ k`), on `boardPolicy P`, the policy's bands read as width-keyed tables.
  `chainContractsTight_iff_reach` is the PhaseTripleProduct theorem of the same name at that policy;
  `chainContractsTight_choose` restates it for the tables `ShorLoweringPolicy.choose` picks.
* `widthsAgree P n`: at every recursing rung of the ladder, the exact width the compiler lowers at
  (`exactSignedWidthOfWidths`, the width rule `.exact` that `Shor.policy_submission_correct` covers) is
  this exact width, so the ladder the board prices is the recursion the correctness theorem is about.
* `tableObligation P`: the per-table part alone, on every band whatever its points, for a route without a
  width-keyed chain (a tree's palette, dyadic or not).
* `obligation P`: `true` when every point is dyadic (that policy is checked by STO's mirror, as
  before); otherwise `generalCheck P boardWidth` (the three checks above at the board width).
  `Submission/PolicyCheck.lean` decides it for the submitted policy with `decide +kernel`, so the
  submission's own build discharges it; `obligation_iff` and `generalCheck_iff` say what that gives.

Nothing here is a hypothesis of a correctness theorem; correctness of the lowered circuit is
`Shor.policy_submission_correct`, generic in the policy and in the width rule, for any admissible
policy, whatever its points.
-/

namespace Shor
namespace PTP

open Operations Finset

/-! ## Exact widths without the point clause

The PhaseTripleProduct exact-width theorems (`Proofs/Values/Exact.lean`) take the PTP table contract,
which includes `validPoint?` and the PTP point count, but their proofs use only that the arity is
positive and that the program returns to the start state. These are the same theorems under exactly
those two hypotheses; the proofs are the originals with the hypothesis narrowed. -/

theorem opTrace_eq_of_run (T : PTPTable)
    (hrun : run? T.ops State.start_state = some State.start_state) (n : ℕ) (x : ℤ) :
    opTrace T n x = (reachRows State.start_state T.ops).map
      (fun r => regVal r (limbsAt T.k (n / T.k) x)) := by
  have h := trace_reach (limbsAt T.k (limbWidth n T.k) x) T.ops _ _ hrun
  rw [valOf_start] at h
  unfold opTrace
  rw [h, limbWidth_eq]

/-- **Soundness of the exact width.** For any `W ≥ ptpTightWidth T n` and any
operand fitting `n`, every reachable register value fits `W`. -/
theorem tight_fits_of_run (T : PTPTable) (hk : 0 < T.k)
    (hrun : run? T.ops State.start_state = some State.start_state) {n W : ℕ}
    (hW : ptpTightWidth T n ≤ W) (x : ℤ) (hx : Shor.FitsSignedWidth n x) :
    ∀ v ∈ opTrace T n x, Shor.FitsSignedWidth W v := by
  intro v hv
  rw [opTrace_eq_of_run T hrun] at hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  have hd : rowDemand T.k n r ≤ 2 ^ (W - 1) :=
    le_trans (le_maxDemand n hr) (le_trans (ptpTightWidth_spec T n).1
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨hlo, hhi⟩ := row_bounds n r (limbs_box hk hx)
  exact fits_of_demand (by have := ptpTightWidth_pos T n; omega) hlo hhi hd

/-- **Minimality of the exact width.** At `ptpTightWidth T n - 1` some operand
fitting `n` bits has a reachable register value that does not fit. -/
theorem tight_minimal_of_run (T : PTPTable) (hk : 0 < T.k)
    (hrun : run? T.ops State.start_state = some State.start_state) {n : ℕ} (hn : 0 < n) :
    ∃ x, Shor.FitsSignedWidth n x ∧ ∃ v ∈ opTrace T n x,
      ¬ Shor.FitsSignedWidth (ptpTightWidth T n - 1) v := by
  obtain ⟨_, hmin⟩ := ptpTightWidth_spec T n
  by_cases he : ptpTightWidth T n - 1 = 0
  · refine ⟨0, ⟨hn, ?_, ?_⟩, ?_⟩
    · simp [Shor.signedMin]
    · simp [Shor.signedMax]
    · rw [opTrace_eq_of_run T hrun]
      have hne : reachRows State.start_state T.ops ≠ [] := by
        cases T.ops <;> simp [reachRows, List.ofFn_eq_nil_iff] <;> omega
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, fun h => by rw [he] at h; exact absurd h.1 (Nat.lt_irrefl 0)⟩
  · set e := ptpTightWidth T n - 1 with he'
    have hnot : ¬ ptpDemand T n ≤ 2 ^ (e - 1) := hmin (e - 1) (by omega)
    have hpos : 0 < ptpDemand T n := by
      rcases Nat.eq_zero_or_pos (ptpDemand T n) with h | h
      · rw [h] at hnot; exact absurd (Nat.zero_le _) hnot
      · exact h
    obtain ⟨r, hr, hrd⟩ := exists_maxDemand n hpos
    have hgt : 2 ^ (e - 1) < rowDemand T.k n r := by
      unfold ptpDemand at hnot; rw [← hrd] at hnot; omega
    unfold rowDemand at hgt
    rcases lt_max_iff.mp hgt with hlo | hhi
    · obtain ⟨x, hx, hl⟩ := box_surj hk hn (cornerLo T.k n r) (cornerLo_box n r)
      refine ⟨x, hx, regVal r (limbsAt T.k (n / T.k) x), ?_, fun hf => ?_⟩
      · rw [opTrace_eq_of_run T hrun]; exact List.mem_map.mpr ⟨r, hr, rfl⟩
      · obtain ⟨-, hf1, -⟩ := hf
        rw [show limbsAt T.k (n / T.k) x = cornerLo T.k n r from funext hl, regVal_cornerLo] at hf1
        unfold Shor.signedMin at hf1
        have := Int.lt_toNat.mp hlo
        push_cast at hf1 this
        omega
    · obtain ⟨x, hx, hl⟩ := box_surj hk hn (cornerHi T.k n r) (cornerHi_box n r)
      refine ⟨x, hx, regVal r (limbsAt T.k (n / T.k) x), ?_, fun hf => ?_⟩
      · rw [opTrace_eq_of_run T hrun]; exact List.mem_map.mpr ⟨r, hr, rfl⟩
      · obtain ⟨-, -, hf2⟩ := hf
        rw [show limbsAt T.k (n / T.k) x = cornerHi T.k n r from funext hl, regVal_cornerHi] at hf2
        unfold Shor.signedMax at hf2
        have := Int.lt_toNat.mp hhi
        push_cast at hf2 this
        omega

/-- **The exact width is the least width holding every reachable value.** -/
theorem tight_le_iff_of_run (T : PTPTable) (hk : 0 < T.k)
    (hrun : run? T.ops State.start_state = some State.start_state) {n : ℕ} (hn : 0 < n) (W : ℕ) :
    ptpTightWidth T n ≤ W ↔
      ∀ x, Shor.FitsSignedWidth n x → ∀ v ∈ opTrace T n x, Shor.FitsSignedWidth W v := by
  refine ⟨fun h x hx => tight_fits_of_run T hk hrun h x hx, fun h => ?_⟩
  by_contra hlt
  obtain ⟨x, hx, v, hv, hnf⟩ := tight_minimal_of_run T hk hrun hn
  exact hnf (Shor.FitsSignedWidth_mono (by omega) (h x hx v hv))

end PTP

namespace Board

open Operations

/-- The width the PhaseProduct board checks and prices a policy at. -/
def boardWidth : ℕ := 2048

/-- A table as the width rules read it: the arity, the points (unused by the widths) and the program. -/
def tableData (T : ToomCookTable) : PTP.PTPTable := ⟨T.k, T.pts, T.ops⟩

@[simp] theorem tableData_k (T : ToomCookTable) : (tableData T).k = T.k := rfl

/-! ## The points -/

/-- Every point of the table is one STO's `validPoint?` admits (`0`, `∞`, `±2^e`, `±1/2^e`). -/
def tableDyadic (T : ToomCookTable) : Bool := T.pts.all PTP.validPoint?

/-- Every point of every band is dyadic: the policy is checked by STO's mirror. -/
def allDyadic (P : ShorLoweringPolicy) : Bool := P.bands.all fun b => tableDyadic b.table

/-- The admission path a policy takes, as the boards name it. -/
def pointRuleLabel (P : ShorLoweringPolicy) : String :=
  if allDyadic P then "dyadic-sto" else "general-kernel"

/-! ## The per-table contract -/

/-- **STO's per-table contract without its point clause**: `2 ≤ k`, `2k - 1` points, pairwise distinct
after normalisation, ordered consumption, no `addScaled` onto itself, and the program returns to the
start state. STO's `PolicyTable.check .PhaseProduct` is this and `tableDyadic` (`stoContract_iff`). -/
def tableCheckGeneral (T : ToomCookTable) : Bool :=
  if hk : 2 ≤ T.k then
    decide (T.pts.length = q T.k) &&
    decide ((T.pts.map PTP.normalizePoint).Nodup) &&
    PTP.progConsumesPts? (k := T.k) (PTP.positive_of_ge_two hk) State.start_state T.ops T.pts &&
    PTP.safeProg? T.ops &&
    PTP.returnsToStartCheck T.ops State.start_state
  else false

/-- `tableCheckGeneral` is exactly: `k ≥ 2`, the point count, normalised distinctness, and a program
that passes the three Boolean checks (consumption, safety, round trip). -/
theorem tableCheckGeneral_iff (T : ToomCookTable) :
    tableCheckGeneral T = true ↔
      ∃ hk : 2 ≤ T.k, T.pts.length = q T.k ∧ (T.pts.map PTP.normalizePoint).Nodup ∧
        PTP.CheckedProg (PTP.positive_of_ge_two hk) State.start_state T.ops T.pts := by
  unfold tableCheckGeneral
  split
  · rename_i hk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨hl, hn⟩, hc⟩, hs⟩, hr⟩
      exact ⟨hk, hl, hn, ⟨hc, hs, hr⟩⟩
    · rintro ⟨_, hl, hn, ⟨hc, hs, hr⟩⟩
      exact ⟨⟨⟨⟨hl, hn⟩, hc⟩, hs⟩, hr⟩
  · rename_i hk
    simp [hk]

/-- `tableCheckGeneral` in the Framework's language: `ProgConsumesPtsSafe` and the round trip. -/
theorem tableCheckGeneral_iff_framework (T : ToomCookTable) :
    tableCheckGeneral T = true ↔
      ∃ hk : 2 ≤ T.k, T.pts.length = q T.k ∧ (T.pts.map PTP.normalizePoint).Nodup ∧
        ProgConsumesPtsSafe (PTP.positive_of_ge_two hk) State.start_state T.ops T.pts ∧
        run? T.ops State.start_state = some State.start_state := by
  rw [tableCheckGeneral_iff]
  refine exists_congr fun hk => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact PTP.checkedProg_iff_framework _ _ _ _

/-- STO's per-table contract, conjunct for conjunct: the general contract and the point clause. -/
def stoContract (T : ToomCookTable) : Bool := tableCheckGeneral T && tableDyadic T

theorem stoContract_iff (T : ToomCookTable) :
    stoContract T = true ↔ tableCheckGeneral T = true ∧ tableDyadic T = true := by
  simp [stoContract]

/-! ## The exact width -/

/-- **The exact width** of a table at operand width `n` (STO's `PolicyTable.tightWidth`). -/
def tightWidth (T : ToomCookTable) (n : ℕ) : ℕ := PTP.ptpTightWidth (tableData T) n

/-- **Soundness and minimality of the exact width, for any points**: for a table whose program
returns to the start state, `tightWidth T n ≤ W` iff every register value the program reaches, for
every operand fitting signed `n` bits, fits signed `W` bits. -/
theorem tightWidth_le_iff (T : ToomCookTable)
    (hrun : run? T.ops State.start_state = some State.start_state) {n : ℕ} (hn : 0 < n) (W : ℕ) :
    tightWidth T n ≤ W ↔
      ∀ x, Shor.FitsSignedWidth n x → ∀ v ∈ PTP.opTrace (tableData T) n x, Shor.FitsSignedWidth W v :=
  PTP.tight_le_iff_of_run (tableData T) (by show 0 < T.k; have := T.hk; omega) hrun hn W

/-! ## The ladder and the threshold rule -/

/-- The policy's bands as width-keyed tables (the widths read only the arity and the program). -/
def boardPolicy (P : ShorLoweringPolicy) : PTP.PTPPolicy where
  bands := P.bands.map fun b => ⟨b.threshold, tableData b.table⟩
  negation := P.negation

theorem choose_boardPolicy (P : ShorLoweringPolicy) (n : ℕ) :
    (boardPolicy P).choose n = (P.choose n).map tableData := by
  simp only [boardPolicy, PTP.PTPPolicy.choose, ShorLoweringPolicy.choose, List.find?_map,
    Option.map_map]
  all_goals rfl

/-- The exact-width ladder from `n`: each width and the arity chosen there, the last rung the leaf. -/
def ladder (P : ShorLoweringPolicy) (n : ℕ) : List (ℕ × Option ℕ) := (boardPolicy P).ladderX n

/-- **The threshold rule at exact widths**: every band chosen on the exact-width recursion from `n`
strictly shrinks the width and is applied at a width `≥ k`. -/
def chainContractsTight (P : ShorLoweringPolicy) (n : ℕ) : Bool := (boardPolicy P).chainContractsTight n

/-- The rule without the ladder (`PTP.PTPPolicy.chainContractsTight_iff_reach` at `boardPolicy P`). -/
theorem chainContractsTight_iff_reach (P : ShorLoweringPolicy) (n : ℕ) :
    chainContractsTight P n = true ↔
      ∀ (m : ℕ) (T : PTP.PTPTable), (boardPolicy P).ExactReach n m → (boardPolicy P).choose m = some T →
        T.k ≤ m ∧ PTP.ptpTightWidth T m < m :=
  PTP.PTPPolicy.chainContractsTight_iff_reach (boardPolicy P) n

/-- The rule for the tables the policy itself chooses: at every width the exact recursion from `n`
reaches, the chosen table has `k ≤ m` and strictly shrinks the width. -/
theorem chainContractsTight_choose (P : ShorLoweringPolicy) (n : ℕ) (h : chainContractsTight P n = true)
    {m : ℕ} {T : ToomCookTable} (hr : (boardPolicy P).ExactReach n m) (hc : P.choose m = some T) :
    T.k ≤ m ∧ tightWidth T m < m :=
  (chainContractsTight_iff_reach P n).mp h m (tableData T) hr (by simp [choose_boardPolicy, hc])

/-- At every recursing rung of the ladder, the compiler's exact width (`exactSignedWidthOfWidths`, the
width rule `.exact`) equals the board's exact width. -/
def widthsAgree (P : ShorLoweringPolicy) (n : ℕ) : Bool :=
  (ladder P n).all fun r =>
    match r.2, P.choose r.1 with
    | some _, some T => decide (exactSignedWidthOfWidths T.ops r.1 r.1 = tightWidth T r.1)
    | _, _ => true

/-! ## The board's obligation -/

/-- **The board's check of a policy on any points** at operand width `n`: every band's table passes
the general contract, the threshold rule holds, and the compiler's widths are the board's. -/
def generalCheck (P : ShorLoweringPolicy) (n : ℕ) : Bool :=
  P.bands.all (fun b => tableCheckGeneral b.table) && chainContractsTight P n && widthsAgree P n

theorem generalCheck_iff (P : ShorLoweringPolicy) (n : ℕ) :
    generalCheck P n = true ↔
      (∀ b ∈ P.bands, tableCheckGeneral b.table = true) ∧ chainContractsTight P n = true ∧
        widthsAgree P n = true := by
  simp only [generalCheck, Bool.and_eq_true, List.all_eq_true]
  exact and_assoc

/-- **What a policy submission's build decides** (`PolicySubmission.board_check`): a policy on dyadic
points owes nothing here (STO's mirror checks it); any other owes `generalCheck` at the board width. -/
def obligation (P : ShorLoweringPolicy) : Bool := allDyadic P || generalCheck P boardWidth

theorem obligation_iff (P : ShorLoweringPolicy) :
    obligation P = true ↔ allDyadic P = true ∨ generalCheck P boardWidth = true := by
  simp [obligation]

/-- **The per-table obligation alone**, for a route whose bands are not a width-keyed chain (a tree submission
chooses its band per call, so the threshold rule and the ladder above do not apply to it): STO's per-table contract
without its point clause for every band, dyadic or not (a dyadic table satisfies it as it satisfies STO's full
contract). A tree check decides it for its palette (`ShorTreeSubmission.policy`) by `decide +kernel`, as
`PolicySubmission.board_check` decides `obligation`, so no tree is checked against the band ladder's threshold rule. -/
def tableObligation (P : ShorLoweringPolicy) : Bool :=
  P.bands.all (fun b => tableCheckGeneral b.table)

theorem tableObligation_iff (P : ShorLoweringPolicy) :
    tableObligation P = true ↔ ∀ b ∈ P.bands, tableCheckGeneral b.table = true := by
  simp [tableObligation]

/-- A policy with a non-dyadic point that passes the obligation passes the general check. -/
theorem generalCheck_of_obligation {P : ShorLoweringPolicy} (h : obligation P = true)
    (hnd : allDyadic P = false) : generalCheck P boardWidth = true := by
  rcases (obligation_iff P).mp h with h1 | h2
  · rw [hnd] at h1; exact absurd h1 Bool.false_ne_true
  · exact h2

end Board
end Shor
