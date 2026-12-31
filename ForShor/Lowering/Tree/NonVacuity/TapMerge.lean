import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.TapMerge
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform

/-!
# Concrete witnesses and negative controls for `TapMerge`

* Concrete phase-sum equivalence on all basis values `(b, z) ∈ Bool × Bool`.
* Concrete non-empty tap schedules on `L = {0, 1, 2}`:
  `siteTaps = [(0, 1, 1/8), (0, 1, 1/8), (0, 2, 1/4)]` (`3` taps = `9` rotations)
  merged to `mergedTaps = [(0, 1, 1/4), (0, 2, 1/4)]` (`2` merged pairs > `0`,
  `6 < 9` rotations).
* Concrete basis-ket equivalence `evalL` on `Shor.Model.qs` and concrete
  instantiation of `node_sound_tapMerge` at `NV.E0` for `n = 128`, `n = 2048`,
  and `n = 16384`.
* Concrete negative control: `tapMergeAdmissible false true = false`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Non-empty 3-wire live set `L = {0, 1, 2}`. -/
def nvTapLive : Finset ℕ := {0, 1, 2}

/-- Per-site tap schedule with 3 taps (sharing wire pair `(0, 1)` twice), 9 rotations. -/
def nvSiteTaps : List (ℕ × ℕ × ℚ) :=
  [(0, 1, 1 / 8), (0, 1, 1 / 8), (0, 2, 1 / 4)]

/-- Merged tap schedule with 2 merged pairs (`> 0`), 6 rotations (`< 9`). -/
def nvMergedTaps : List (ℕ × ℕ × ℚ) :=
  [(0, 1, 1 / 4), (0, 2, 1 / 4)]

/-- Receipt row for `nvMergedTaps` on `nvTapLive` under `NV.E0`. -/
def nvMergedReceipt : Receipt where
  tExact := 0
  toffoli := 0
  andCount := 0
  peakQubits := 3
  errorItems := []

theorem nv_matches_mergedTapContract :
    MatchesReceipt (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps) nvMergedReceipt :=
  { tExact_eq := by
      show NV.E0.tOfToffoli *
          (toffoliCount NV.E0.negation (.unitary (tapScheduleCircuit nvMergedTaps)) : ℚ) +
        ((rotationAnglesM (.unitary (tapScheduleCircuit nvMergedTaps))).map NV.E0.tOfAngle).sum = 0
      rw [toffoliCount_tapScheduleCircuit]
      simp [NV.E0, nvMergedTaps, tapScheduleCircuit, cPhaseTap, rotationAnglesM, rotationAngles]
    toffoli_eq := toffoliCount_tapScheduleCircuit NV.E0.negation nvMergedTaps
    and_eq := rfl
    peak_eq := by
      change MLowGate.peakQubitsFor NV.E0.negation (.unitary (tapScheduleCircuit nvMergedTaps))
        nvTapLive = 3
      rw [peak_tapScheduleCircuit NV.E0.negation nvMergedTaps nvTapLive (by decide)]
      decide
    err_eq := rfl }

/-- Concrete phase-sum equivalence on a 3-site angle list `[1/8, 1/4, -1/8]`. -/
theorem nv_tapMerge_phase_sum :
    ∀ b z : Bool,
      (([(1/8 : ℚ), (1/4 : ℚ), -(1/8 : ℚ)]).map (controlledTapPhase b z)).sum =
        controlledTapPhase b z (1/4) := by
  intro b z
  rw [tapMerge_phase_sum_eq]
  congr 1
  norm_num

/-- Concrete rotation savings at `n = 128`, `n = 2048` (`1625714 < 3931308`),
and `n = 16384`. -/
theorem nv_tapMerge_rotations_128_2048_16384 :
    inRange 128 ∧ inRange 2048 ∧ inRange 16384 ∧
    tapMergeRotations 128 < tapMergeRotations 256 ∧
    tapMergeRotations 541904 < tapMergeRotations 1310436 ∧
    tapMergeRotations 16384 < tapMergeRotations 32768 ∧
    tapMergeAdmissible true true = true ∧
    tapMergeAdmissible false true = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, rfl, rfl⟩
  · exact tapMerge_rotations_lt (by decide)
  · exact tapMerge_rotations_lt (by decide)
  · exact tapMerge_rotations_lt (by decide)

/-- Concrete ket-level semantic equivalence on `Shor.Model.qs`: the 2-pair
merged schedule `nvMergedTaps` (6 rotations) and the 3-tap per-site schedule
`nvSiteTaps` (9 rotations) evaluate to the exact same state on every basis ket
`Shor.Model.qs.ket v`. -/
theorem nv_tapMerge_evalL_model_ket (v : Shor.Model.qs.Basis) :
    LowerGateClass.evalL (qs := Shor.Model.qs) (tapScheduleCircuit nvMergedTaps)
        (Shor.Model.qs.ket v) =
      LowerGateClass.evalL (qs := Shor.Model.qs) (tapScheduleCircuit nvSiteTaps)
        (Shor.Model.qs.ket v) := by
  rw [evalL_tapScheduleCircuit_ket nvMergedTaps (by decide) v,
    evalL_tapScheduleCircuit_ket nvSiteTaps (by decide) v]
  congr 2
  have h14 :
      controlledTapPhase (RegEncoding.bit 0 v) (RegEncoding.bit 1 v) (1 / 8) +
        controlledTapPhase (RegEncoding.bit 0 v) (RegEncoding.bit 1 v) (1 / 8) =
      controlledTapPhase (RegEncoding.bit 0 v) (RegEncoding.bit 1 v) (1 / 4) := by
    rw [controlledTapPhase_add]
    norm_num
  dsimp [nvMergedTaps, nvSiteTaps, tapSchedulePhase] at h14 ⊢
  linarith

/-- Concrete instantiation of `node_sound_tapMerge` at `Shor.Model.qs` (`NV.E0`)
on the non-empty circuit `nvMergedTaps` (`2` merged pairs, `6` rotations) vs
`nvSiteTaps` (`3` site taps, `9` rotations) on `nvTapLive = {0, 1, 2}`. -/
theorem nv_node_sound_tapMerge_128_2048_16384
    (shave : Bool) (h : tapMergeAdmissible shave true = true) :
    0 < nvMergedTaps.length ∧
    nvMergedTaps.length < nvSiteTaps.length ∧
    shave = true ∧
    Honours NV.E0 (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps) ∧
    TreeNodeReady NV.E0 (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps) ∧
    Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps).rotations = 6 ∧
    Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvSiteTaps).rotations = 9 ∧
    Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps).rotations <
      Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvSiteTaps).rotations ∧
    nvMergedReceipt.peakQubits = 3 ∧
    nvMergedReceipt.peakQubits =
      (tapMergeContract NV.E0 nvTapLive [] nvSiteTaps).peak
        (tapMergeContract NV.E0 nvTapLive [] nvSiteTaps).inLive ∧
    (∀ v : Shor.Model.qs.Basis,
      LowerGateClass.evalL (qs := Shor.Model.qs) (tapScheduleCircuit nvMergedTaps)
          (Shor.Model.qs.ket v) =
        LowerGateClass.evalL (qs := Shor.Model.qs) (tapScheduleCircuit nvSiteTaps)
          (Shor.Model.qs.ket v)) := by
  have hs := node_sound_tapMerge NV.E0 2048 (by decide) shave h
    nvTapLive [] [] nvMergedTaps nvSiteTaps (by decide) (by decide) trivial (by decide)
    nvMergedReceipt nv_matches_mergedTapContract
  have hrot6 : Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvMergedTaps).rotations = 6 := by
    rw [hs.2.2.2.2.2.2.1]
    decide
  have hrot9 : Multiset.card (tapMergeContract NV.E0 nvTapLive [] nvSiteTaps).rotations = 9 := by
    rw [hs.2.2.2.2.2.2.2.1]
    decide
  exact ⟨by decide, by decide, hs.2.1, hs.2.2.1, hs.2.2.2.1, hrot6, hrot9,
    hs.2.2.2.2.2.2.2.2.1, rfl, hs.2.2.2.2.2.2.2.2.2.2.1, nv_tapMerge_evalL_model_ket⟩

end ForShor.Lowering.Tree.NonVacuity
