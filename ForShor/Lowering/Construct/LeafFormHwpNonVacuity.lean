import ForShor.Lowering.Construct.LeafFormHwpProofs
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.NonVacuity

namespace ForShor.Lowering.Construct.LeafFormNV

open Shor Shor.VE2 Shor.Model ForShor.Lowering.Tree
open ForShor.Lowering.Construct ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.LeafForm

def projM : MLowGateX → MLowGate
  | .unitary g => .unitary g
  | .seq a b => .seq (projM a) (projM b)
  | .measureReset q => .measureReset q
  | .ffPhase q j => .ffPhase q j
  | .ffLow _ => .unitary .id

theorem projM_toX (g : MLowGate) : projM g.toX = g := by
  induction g with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, projM, iha, ihb]
  | measureReset => rfl
  | ffPhase => rfl

/-- Extension of `ForShor.Lowering.Tree.NonVacuityChannel.EC` to `CostEnvX`. -/
noncomputable def ECX : CostEnvX where
  toCostEnv := NonVacuityChannel.EC
  errSoundX := fun e g => NonVacuityChannel.EC.errSound e (projM g)
  errSoundX_toX := fun e g => by rw [projM_toX]
  errSoundX_seq := fun ha hb => NonVacuityChannel.EC.errSound_seq ha hb

theorem ECX_errNil (g : MLowGateX) : ECX.errSoundX [] g :=
  NonVacuityChannel.EC_errNil (projM g)

/-- S1 table of `hwpLeafCost` 4-tuples `(cell_ands, tree_toffolis, rotations, peak_scratch)`. -/
theorem witness_hwpLeafCost_table :
    hwpLeafCost 1 1 none = (1, 0, 1, 1) ∧
    hwpLeafCost 2 2 none = (4, 1, 4, 3) ∧
    hwpLeafCost 3 3 none = (9, 3, 8, 4) ∧
    hwpLeafCost 4 4 none = (16, 7, 13, 7) ∧
    hwpLeafCost 2 5 none = (10, 4, 10, 3) ∧
    hwpLeafCost 8 8 none = (64, 39, 38, 15) ∧
    hwpLeafCost 4 4 (some 2) = (16, 6, 16, 3) := by
  decide +kernel

/-- Canonical disjoint site/ancilla lists for chunk size `m`. -/
def Qm (m : ℕ) : List ℕ := List.range m
def Am (m : ℕ) : List ℕ := (List.range (hwpChunkToffoli m)).map (m + ·)
def Lm (m : ℕ) : Finset ℕ := (Qm m ++ Am m).toFinset

theorem Qm_nodup (m : ℕ) : (Qm m).Nodup := List.nodup_range

theorem Am_nodup (m : ℕ) : (Am m).Nodup := by
  unfold Am
  exact List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range

theorem Qm_Am_disj (m : ℕ) : ∀ q ∈ Qm m, q ∉ Am m := by
  intro q hq ha
  simp only [Qm, Am, List.mem_range, List.mem_map] at hq ha
  rcases ha with ⟨i, _, hq_eq⟩
  omega

theorem Qm_len (m : ℕ) : (Qm m).length = m := List.length_range
theorem Am_len (m : ℕ) : (Am m).length = hwpChunkToffoli (Qm m).length := by
  simp [Qm, Am]

def bZero : Shor.Model.ModelBasis := fun _ => false

theorem zero_on_Am (m : ℕ) : ∀ a ∈ Am m, bZero a = false :=
  fun _ _ => rfl

/-- Bundled ground witness for any chunk size `m ≥ 1` at `Shor.Model.qs` and `NonVacuityChannel.EC` / `ECX`. -/
theorem witness_chunk_at_model (m : ℕ) (hm : 1 ≤ m) (θ : ℚ) :
    WeightTree (hwpTree (Qm m) (Am m)) (Qm m) (Am m) (hwpWout (Qm m) (Am m)) ∧
    (Lm m).card = hwpChunkScratch m ∧
    ((hwpTree (Qm m) (Am m) ++ Shor.AF.Quotient.inv (hwpTree (Qm m) (Am m))).countP
        Shor.AF.Quotient.QOp.isTof = 2 * hwpChunkToffoli m) ∧
    measCount (measuredUncompute (hwpTree (Qm m) (Am m))) = hwpChunkToffoli m ∧
    toffoliCountX .oneQubit (measuredUncompute (hwpTree (Qm m) (Am m))) = 0 ∧
    Honours NonVacuityChannel.EC
      (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm m) (Am m)) (Am m) (hwpWout (Qm m) (Am m)) θ (Lm m)) ∧
    (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm m) (Am m)) (Am m) (hwpWout (Qm m) (Am m)) θ (Lm m)).toffoli
      = 2 * hwpChunkToffoli m ∧
    Multiset.card (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm m) (Am m)) (Am m) (hwpWout (Qm m) (Am m)) θ (Lm m)).rotations
      = hwpChunkRot m ∧
    HonoursX ECX
      (hwpChunkContractX ECX (hwpTree (Qm m) (Am m)) (hwpWout (Qm m) (Am m)) θ (Lm m)) ∧
    (hwpChunkContractX ECX (hwpTree (Qm m) (Am m)) (hwpWout (Qm m) (Am m)) θ (Lm m)).toffoli
      = hwpChunkToffoli m ∧
    (hwpChunkContractX ECX (hwpTree (Qm m) (Am m)) (hwpWout (Qm m) (Am m)) θ (Lm m)).measurements
      = hwpChunkToffoli m ∧
    Shor.Model.evalLG
        (hwpChunkLow (hwpTree (Qm m) (Am m)) (hwpWout (Qm m) (Am m)) θ)
        (Shor.Model.qs.ket bZero)
      = Shor.Model.evalLG
          (phaseRow (hwpRow (Qm m) θ))
          (Shor.Model.qs.ket bZero) := by
  have hwt := hwpTree_spec (Qm m) (Am m) (Qm_nodup m) (Am_nodup m) (Qm_Am_disj m) (Am_len m)
  have hnodup : (Qm m ++ Am m).Nodup :=
    List.nodup_append.mpr ⟨Qm_nodup m, Am_nodup m, fun q hq a ha hqa => Qm_Am_disj m q hq (hqa ▸ ha)⟩
  have hcard : (Lm m).card = hwpChunkScratch m := by
    unfold Lm
    rw [List.toFinset_card_of_nodup hnodup, List.length_append, Qm_len, Am_len, Qm_len]
    unfold hwpChunkScratch
    by_cases h1 : m ≤ 1
    · have heq1 : m = 1 := by omega
      rw [ite_eq_left h1, heq1, hwpChunk_one.1]
    · rw [ite_eq_right h1]
  have hprice := hwp_restoring_price .oneQubit _ (Qm m) (Am m) _ hwt
  have hcoh := node_sound_hwp_chunk_coherent NonVacuityChannel.EC _ (Qm m) (Am m) _ θ (Lm m)
    hwt (Finset.Subset.refl _) (NonVacuityChannel.EC_errNil _)
  have hmeas := node_sound_hwp_chunk_measured ECX _ (Qm m) (Am m) _ θ (Lm m)
    hwt (Finset.Subset.refl _) (ECX_errNil _)
  have hph := hwp_chunk_phase Shor.Model.qs _ (Qm m) (Am m) _ θ
    bZero hwt (zero_on_Am m)
  rw [Qm_len] at hprice hcoh hmeas
  exact ⟨hwt, hcard, hprice.1, hprice.2.1, hprice.2.2,
    hcoh.1, hcoh.2.1, hcoh.2.2.2.1,
    hmeas.1, hmeas.2.1, hmeas.2.2.1, hph⟩

/-- 1. Degenerate chunk `m = 1`: 0 Toffolis, 1 rotation, scratch 1. -/
theorem witness_m1 :
    hwpChunkToffoli 1 = 0 ∧ hwpChunkRot 1 = 1 ∧ hwpChunkScratch 1 = 1 ∧
    WeightTree (hwpTree (Qm 1) (Am 1)) (Qm 1) (Am 1) (hwpWout (Qm 1) (Am 1)) :=
  ⟨hwpChunk_one.1, hwpChunk_one.2.1, hwpChunk_one.2.2,
    (witness_chunk_at_model 1 (by decide +kernel) (1 / 8)).1⟩

/-- 2. Smallest chunk with an AND (`m = 2`): 1 AND, 2 weight wires, 3 wires in all, plus negative control. -/
theorem witness_m2 :
    hwpChunkToffoli 2 = 1 ∧ hwpChunkRot 2 = 2 ∧ hwpChunkScratch 2 = 3 ∧
    WeightTree (hwpTree (Qm 2) (Am 2)) (Qm 2) (Am 2) (hwpWout (Qm 2) (Am 2)) ∧
    coherentX (hwpChunkDenX (hwpTree (Qm 2) (Am 2)) (hwpWout (Qm 2) (Am 2)) (1 / 8)) = false ∧
    measCount (hwpChunkDenX (hwpTree (Qm 2) (Am 2)) (hwpWout (Qm 2) (Am 2)) (1 / 8)) = 1 := by
  have ht2 : hwpChunkToffoli 2 = 1 := by decide +kernel
  have h := witness_chunk_at_model 2 (by decide +kernel) (1 / 8)
  have hneg := hwp_measured_not_coherent _ (Qm 2) (Am 2) _ (1 / 8) h.1 (by decide +kernel)
  rw [Qm_len, ht2] at hneg
  exact ⟨ht2, by decide +kernel, by decide +kernel, h.1, hneg.1, hneg.2.1⟩

/-- 3. `n = 128` (`m = 4`), `n = 2048` (`m = 8`), and `n = 16384` (`m = 16`) chunks at `Shor.Model.qs`. -/
theorem witness_128_2048_16384 :
    (hwpChunkToffoli 4 = 3 ∧ 2 * hwpChunkToffoli 4 = 6 ∧ hwpChunkRot 4 = 3 ∧ hwpChunkScratch 4 = 7) ∧
    (hwpChunkToffoli 8 = 7 ∧ 2 * hwpChunkToffoli 8 = 14 ∧ hwpChunkRot 8 = 4 ∧ hwpChunkScratch 8 = 15) ∧
    (hwpChunkToffoli 16 = 15 ∧ 2 * hwpChunkToffoli 16 = 30 ∧ hwpChunkRot 16 = 5 ∧ hwpChunkScratch 16 = 31) ∧
    Honours NonVacuityChannel.EC
      (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm 4) (Am 4)) (Am 4) (hwpWout (Qm 4) (Am 4)) (1 / 16) (Lm 4)) ∧
    Honours NonVacuityChannel.EC
      (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm 8) (Am 8)) (Am 8) (hwpWout (Qm 8) (Am 8)) (1 / 32) (Lm 8)) ∧
    Honours NonVacuityChannel.EC
      (hwpChunkContract NonVacuityChannel.EC (hwpTree (Qm 16) (Am 16)) (Am 16) (hwpWout (Qm 16) (Am 16)) (1 / 64) (Lm 16)) ∧
    HonoursX ECX
      (hwpChunkContractX ECX (hwpTree (Qm 16) (Am 16)) (hwpWout (Qm 16) (Am 16)) (1 / 64) (Lm 16)) ∧
    coherentX (hwpChunkDenX (hwpTree (Qm 16) (Am 16)) (hwpWout (Qm 16) (Am 16)) (1 / 64)) = false := by
  have h4 := witness_chunk_at_model 4 (by decide +kernel) (1 / 16)
  have h8 := witness_chunk_at_model 8 (by decide +kernel) (1 / 32)
  have h16 := witness_chunk_at_model 16 (by decide +kernel) (1 / 64)
  have hneg16 := hwp_measured_not_coherent _ (Qm 16) (Am 16) _ (1 / 64) h16.1 (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h4.2.2.2.2.2.1, h8.2.2.2.2.2.1,
    h16.2.2.2.2.2.1, h16.2.2.2.2.2.2.2.2.1, hneg16.1⟩

end ForShor.Lowering.Construct.LeafFormNV
