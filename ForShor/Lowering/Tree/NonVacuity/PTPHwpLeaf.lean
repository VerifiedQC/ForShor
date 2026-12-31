import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.PTPHwpLeaf
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform

/-!
# Concrete witnesses and negative controls for `PTPHwpLeaf`

* Concrete chunk AND, rotation, and scratch counts at `m = 4, 8, 16`.
* Concrete coherent (`8 T/AND`) vs measured (`4 T/AND`) site T counts under a
  sampled-mean table witness at `n = 128`, `n = 2048`, and `n = 16384`.
* Concrete instantiations of `node_sound_leafForm_hwp` and
  `node_sound_ptp_hwp_leaf` on the non-empty circuit
  `ands = [(0, 1, 3), (2, 3, 4)]`, `w = [true, false, true]`,
  `L = {0, 1, 2, 3, 4, 5}` at `Shor.Model.qs`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Concrete `SampledMeanTable` witness (`meanT k = 3k + 1`, so `meanT 8 = 25`). -/
def sampledMeanWitness : SampledMeanTable where
  meanT := fun k => 3 * (k : ℚ) + 1
  pos := by intro k; positivity

/-- Concrete `CostEnv` witness pricing each Toffoli at `4` T and each rotation
at `sampledMeanWitness.meanT 8 = 25` T. -/
def nvHwpEnv : CostEnv where
  negation := .oneQubit
  tOfAngle := fun _ => sampledMeanWitness.meanT 8
  tOfToffoli := 4
  tOfAngle_neg := fun _ => rfl
  errSound := fun _ _ => True
  errSound_id := trivial
  errSound_exact := fun _ => trivial
  errSound_seq := fun _ _ => trivial
  errSound_adj := fun _ _ => trivial

/-- Non-empty 2-gate AND tree `[(0, 1, 3), (2, 3, 4)]`. -/
def nvHwpAnds : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 3), (2, 3, 4)]

/-- Non-empty 3-bit measured word `[true, false, true]` (Hamming weight `2`). -/
def nvHwpWord : Record :=
  [true, false, true]

/-- Non-empty 6-qubit live set `{0, 1, 2, 3, 4, 5}`. -/
def nvHwpLive : Finset ℕ :=
  {0, 1, 2, 3, 4, 5}

/-- Receipt for the measured (`measured = true`) HWP leaf on `nvHwpAnds` and `nvHwpWord`
(`2` Toffolis = `8` T, `2` rotations at `25` T = `50` T, total `58` T, peak `6` qubits). -/
def nvHwpMeasuredReceipt : Receipt where
  tExact := 58
  toffoli := 2
  andCount := 2
  peakQubits := 6
  errorItems := []

/-- Receipt for the coherent (`measured = false`) HWP leaf on `nvHwpAnds` and `nvHwpWord`
(`4` Toffolis = `16` T, `2` rotations at `25` T = `50` T, total `66` T, peak `6` qubits). -/
def nvHwpCoherentReceipt : Receipt where
  tExact := 66
  toffoli := 4
  andCount := 2
  peakQubits := 6
  errorItems := []

theorem nv_matches_hwpMeasured :
    MatchesReceipt
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive [])
      nvHwpMeasuredReceipt :=
  { tExact_eq := by
      have h := tExact_hwpLeafGate nvHwpEnv sampledMeanWitness true nvHwpAnds 5 (1 / 8)
        nvHwpWord nvHwpLive 8 rfl rfl
      change (exactNodeContract nvHwpEnv (hwpLeafGate true nvHwpAnds 5 (1 / 8) nvHwpWord)
        nvHwpLive).tExact = 58
      rw [h]
      unfold hwpSiteTExact hwpTotalUnits sampledMeanWitness nvHwpAnds nvHwpWord
      norm_num
    toffoli_eq := by
      have h := toffoliCount_hwpLeafGate nvHwpEnv.negation true nvHwpAnds 5 (1 / 8) nvHwpWord
      change toffoliCount nvHwpEnv.negation
        (.unitary (hwpLeafGate true nvHwpAnds 5 (1 / 8) nvHwpWord)) = 2
      rw [h]
      decide
    and_eq := rfl
    peak_eq := by
      have h := peak_hwpLeafGate nvHwpEnv.negation true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive
        (by decide) (by decide)
      change MLowGate.peakQubitsFor nvHwpEnv.negation
        (.unitary (hwpLeafGate true nvHwpAnds 5 (1 / 8) nvHwpWord)) nvHwpLive = 6
      rw [h]
      decide
    err_eq := rfl }

theorem nv_matches_hwpCoherent :
    MatchesReceipt
      (hwpLeafContract nvHwpEnv false nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive [])
      nvHwpCoherentReceipt :=
  { tExact_eq := by
      have h := tExact_hwpLeafGate nvHwpEnv sampledMeanWitness false nvHwpAnds 5 (1 / 8)
        nvHwpWord nvHwpLive 8 rfl rfl
      change (exactNodeContract nvHwpEnv (hwpLeafGate false nvHwpAnds 5 (1 / 8) nvHwpWord)
        nvHwpLive).tExact = 66
      rw [h]
      unfold hwpSiteTExact hwpTotalUnits sampledMeanWitness nvHwpAnds nvHwpWord
      norm_num
    toffoli_eq := by
      have h := toffoliCount_hwpLeafGate nvHwpEnv.negation false nvHwpAnds 5 (1 / 8) nvHwpWord
      change toffoliCount nvHwpEnv.negation
        (.unitary (hwpLeafGate false nvHwpAnds 5 (1 / 8) nvHwpWord)) = 4
      rw [h]
      decide
    and_eq := rfl
    peak_eq := by
      have h := peak_hwpLeafGate nvHwpEnv.negation false nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive
        (by decide) (by decide)
      change MLowGate.peakQubitsFor nvHwpEnv.negation
        (.unitary (hwpLeafGate false nvHwpAnds 5 (1 / 8) nvHwpWord)) nvHwpLive = 6
      rw [h]
      decide
    err_eq := rfl }

/-- Concrete chunk counts for `m = 4, 8, 16`. -/
theorem nv_hwp_chunks :
    (hwpChunkAnds 4 = 3 ∧ hwpChunkRotations 4 = 3 ∧ hwpChunkScratch 4 = 7) ∧
    (hwpChunkAnds 8 = 7 ∧ hwpChunkRotations 8 = 4 ∧ hwpChunkScratch 8 = 15) ∧
    (hwpChunkAnds 16 = 15 ∧ hwpChunkRotations 16 = 5 ∧ hwpChunkScratch 16 = 31) := by
  decide

/-- Coherent (`measured = false`, 8 T/AND) vs measured (`measured = true`, 4 T/AND)
unit and T counts at `n = 128, 2048, 16384`. -/
theorem nv_hwp_coherent_vs_measured_128_2048_16384 :
    inRange 128 ∧ inRange 2048 ∧ inRange 16384 ∧
    hwpTotalUnits false 16 7 = 46 ∧
    hwpTotalUnits true 16 7 = 23 ∧
    hwpSiteTExact sampledMeanWitness false 16 7 13 8 = 509 ∧
    hwpSiteTExact sampledMeanWitness true 16 7 13 8 = 417 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    (unfold hwpSiteTExact hwpTotalUnits sampledMeanWitness; norm_num)

/-- Concrete instantiation of `node_sound_leafForm_hwp` on `Shor.Model.qs`
for both `measured = true` (`2` Toffolis, `58` T) and `measured = false`
(`4` Toffolis, `66` T) on the non-empty circuit `nvHwpAnds = [(0, 1, 3), (2, 3, 4)]`,
`nvHwpWord = [true, false, true]`, and `nvHwpLive = {0, 1, 2, 3, 4, 5}`. -/
theorem nv_node_sound_leafForm_hwp_model :
    Honours nvHwpEnv
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    TreeNodeReady nvHwpEnv
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    Honours nvHwpEnv
      (hwpLeafContract nvHwpEnv false nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    TreeNodeReady nvHwpEnv
      (hwpLeafContract nvHwpEnv false nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    nvHwpMeasuredReceipt.toffoli = 2 ∧
    nvHwpCoherentReceipt.toffoli = 4 ∧
    Multiset.card
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []).rotations = 2 ∧
    nvHwpMeasuredReceipt.tExact = 58 ∧
    nvHwpCoherentReceipt.tExact = 66 ∧
    nvHwpMeasuredReceipt.peakQubits = 6 ∧
    (∀ b : Shor.Model.qs.Basis,
      LowerGateClass.evalL (qs := Shor.Model.qs) (hwpChain 5 (1 / 8) nvHwpWord)
          (Shor.Model.qs.ket b) =
        LowerGateClass.evalL (qs := Shor.Model.qs)
          (LowGate.Phase 5 ((1 / 8) * (nvHwpWord.count true))) (Shor.Model.qs.ket b)) := by
  have hm := node_sound_leafForm_hwp (qs := Shor.Model.qs)
    nvHwpEnv sampledMeanWitness true 2048 (by decide)
    nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive 8 [] nvHwpMeasuredReceipt
    (by decide) (by decide) rfl rfl trivial nv_matches_hwpMeasured
  have hc := node_sound_leafForm_hwp (qs := Shor.Model.qs)
    nvHwpEnv sampledMeanWitness false 2048 (by decide)
    nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive 8 [] nvHwpCoherentReceipt
    (by decide) (by decide) rfl rfl trivial nv_matches_hwpCoherent
  have hrot2 :
      Multiset.card
        (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []).rotations = 2 := by
    rw [hm.2.2.2.2.2.2.1]
    decide
  exact ⟨hm.2.1, hm.2.2.1, hc.2.1, hc.2.2.1, rfl, rfl, hrot2, rfl, rfl, rfl,
    hm.2.2.2.2.2.2.2.2.2.2⟩

def nvPtpRegX : ExtReg := ExtReg.ofReg ⟨[0], by decide⟩
def nvPtpRegY : ExtReg := ExtReg.ofReg ⟨[1], by decide⟩
def nvPtpRegZ : ExtReg := ExtReg.ofReg ⟨[2], by decide⟩

/-- Concrete instantiation of `node_sound_ptp_hwp_leaf` on `Shor.Model.qs`
at `n = 2048` over `(nvPtpRegX, nvPtpRegY, nvPtpRegZ)`. -/
theorem nv_node_sound_ptp_hwp_leaf_model :
    (regQubitSet nvPtpRegX.active ∪ regQubitSet nvPtpRegY.active ∪
      regQubitSet nvPtpRegZ.active).card ≤ nvHwpMeasuredReceipt.peakQubits ∧
    Honours nvHwpEnv
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    TreeNodeReady nvHwpEnv
      (hwpLeafContract nvHwpEnv true nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive []) ∧
    (∀ b : Shor.Model.qs.Basis,
      LowerGateClass.evalL (qs := Shor.Model.qs) (hwpChain 5 (1 / 8) nvHwpWord)
          (Shor.Model.qs.ket b) =
        LowerGateClass.evalL (qs := Shor.Model.qs)
          (LowGate.Phase 5 ((1 / 8) * (nvHwpWord.count true))) (Shor.Model.qs.ket b)) := by
  have hp := node_sound_ptp_hwp_leaf (qs := Shor.Model.qs)
    nvHwpEnv sampledMeanWitness true 2048 (by decide)
    nvPtpRegX nvPtpRegY nvPtpRegZ ⟨by decide, by decide, by decide⟩
    nvHwpAnds 5 (1 / 8) nvHwpWord nvHwpLive 8 [] nvHwpMeasuredReceipt
    (by decide) (by decide) (by decide) rfl rfl trivial nv_matches_hwpMeasured
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩

end ForShor.Lowering.Tree.NonVacuity
