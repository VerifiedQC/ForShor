import ForShor.Extensions.VE2.M1Recovery
import ForShor.Extensions.VE2.ParticipantPrice
import ForShor.Extensions.VE2.ParticipantRun

namespace Shor.VE2.Native.LayoutNV
open W1 W1.F0 RunLayout M1 Shor.Reference W1.RunENV

/-- Ordered design identity on live windows. There is no claim that a table
alone identifies a schedule, or that unused table entries are canonical. -/
theorem ordered_design_iff (R : RunLayout) (ws : List ℕ) (sched : R.sched = ws)
    (tables : ∀ i < ws.length, R.T i = Participant.table ws i) (other : List ℕ) :
    other = ws ↔
      R.sched.length = other.length ∧
      ∀ i < R.sched.length,
        R.sched.getD i 0 = other.getD i 0 ∧
        R.sched.sum - R.offset i - R.sched.getD i 0 = (other.drop (i + 1)).sum ∧
        R.T i = Participant.table other i := by
  constructor
  · intro h
    subst other
    rw [← sched] at tables ⊢
    exact ⟨rfl, fun i hi => ⟨rfl, R.provider_suffix i hi, tables i hi⟩⟩
  · rintro ⟨len, live⟩
    have same : R.sched = other := by
      apply List.ext_getElem len
      intro i hi hj
      have width := (live i hi).1
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at width
      exact width
    exact same.symm.trans sched

/-- One installed witness for the physical shot, order test and source tariff.
The annotations do not certify a gate-body expansion. -/
theorem installed_same_run (ws : List ℕ) (fit : FitsWindows ws)
    (eligible : CertifiedCount ws.length) (syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → VE2.Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧ R.Slots ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ other : List ℕ, other = ws ↔
        R.sched.length = other.length ∧
        ∀ i < R.sched.length,
          R.sched.getD i 0 = other.getD i 0 ∧
          R.sched.sum - R.offset i - R.sched.getD i 0 = (other.drop (i + 1)).sum ∧
          R.T i = Participant.table other i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧
      27 ≤ (S 0).w.anc.width ∧ DistributionComparison R S Model.qs ∧
      PulseAgreement R S Model.qs ∧
      HasSum (recordProb (fun y => executeOn R y Model.qs)) 1 ∧
      HasSum (physicalLaw R S Model.qs) 1 ∧
      (∑' o, |physicalLaw R S Model.qs o -
        W1.scLaw Model.qs (Run.addr S) (Run.idealG S) ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
      R.run.tcount = scheduleT ws ∧ R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      runPriced R (fun _ => sourceSitePrice) = R.run ∧
      ¬ D4ExpansionObligation R (fun _ _ => True) ∧
      (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
        0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (physicalLaw R S Model.qs) := by
  obtain ⟨S, R, hw, f, sched, tables, sites, prep, shared, cap, cmp⟩ :=
    installed_distribution ws fit syn
  have gates : CertifiedCount R.sched.length := by rw [sched]; exact eligible
  have fitsR : FitsWindows R.sched := by rw [sched]; exact fit
  have slices := f.slices hw fit cap
  refine ⟨S, R, hw, f, sched, f.linked.slots, tables,
    ordered_design_iff R ws sched tables, sites, prep, shared, cap, cmp,
    cmp.agreement, cmp.agreement.physical_mass, cmp.physical_mass, ?_, ?_,
    R.schedule_peak hw fitsR, runPriced_source R, not_D4ExpansionObligation_true R,
    W1.RunNV.exists_cf, ?_⟩
  · rw [← sched]
    exact cmp.tv.trans gates.1
  · exact (R.schedule_tcount hw fitsR).trans (congrArg scheduleT sched)
  · intro T complete
    exact gates.2.trans (slices.physical_cf prep cmp T complete)

-- Discard the upper word symbolically, before evaluating any fixture arithmetic.
private theorem joint_low16 (x y : ℕ) : (x + 2 ^ 2048 * y) % 65536 = x % 65536 := by
  have split : (2 : ℕ) ^ 2048 = 65536 * 2 ^ 2032 := by
    rw [show (2048 : ℕ) = 16 + 2032 by decide, pow_add, show (2 : ℕ)^16 = 65536 by decide]
  rw [split, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem address_one_low16 (ws : List ℕ) (s : ℕ)
    (width : ws.getD 156 0 = 11) (suffix : (ws.drop 157).sum = s) :
    Participant.table ws 156 1 % 65536 =
      ((Participant.bitPower s % ifN + ifN - 1) % ifN) % 65536 := by
  have bits : (Finset.range 11).filter (fun j => (1 : ℕ).testBit j) = {0} := by
    decide +kernel
  have tail : (ws.drop (156 + 1)).sum = s := suffix
  simp only [Participant.table, W1.Lookup.jointTable, joint_low16]
  simp only [Participant.multiplier, width, bits, Finset.prod_singleton, Nat.add_zero, tail]

set_option maxRecDepth 100000 in
/-- A collision in width histograms and source charges, with a different joint
word at the same valid address in a window of unchanged width. -/
theorem histogram_collision :
    let prefixWidths := List.replicate 36 27 ++ List.replicate 119 26
    let a := prefixWidths ++ [10, 11, 9]
    let b := prefixWidths ++ [9, 11, 10]
    FitsWindows a ∧ FitsWindows b ∧ CertifiedCount a.length ∧ CertifiedCount b.length ∧
    a.Perm b ∧ a ≠ b ∧ scheduleT a = scheduleT b ∧
    156 < a.length ∧ 156 < b.length ∧ a.getD 156 0 = 11 ∧ b.getD 156 0 = 11 ∧
    (a.drop 157).sum = 9 ∧ (b.drop 157).sum = 10 ∧
    Participant.table a 156 1 % 65536 = 11027 ∧
    Participant.table b 156 1 % 65536 = 62616 ∧
    Participant.table a 156 1 ≠ Participant.table b 156 1 := by
  intro prefixWidths a b
  have facts : FitsWindows a ∧ FitsWindows b ∧ a.length = 158 ∧ b.length = 158 ∧
      a.getD 156 0 = 11 ∧ b.getD 156 0 = 11 ∧
      (a.drop 157).sum = 9 ∧ (b.drop 157).sum = 10 := by
    unfold FitsWindows
    dsimp only [a, b, prefixWidths]
    decide +kernel
  obtain ⟨fitA, fitB, lenA, lenB, widthA, widthB, suffixA, suffixB⟩ := facts
  have perm : a.Perm b :=
    List.Perm.append_left prefixWidths (List.reverse_perm [10, 11, 9]).symm
  have lowA : Participant.table a 156 1 % 65536 = 11027 :=
    (address_one_low16 a 9 widthA suffixA).trans (by decide +kernel)
  have lowB : Participant.table b 156 1 % 65536 = 62616 :=
    (address_one_low16 b 10 widthB suffixB).trans (by decide +kernel)
  refine ⟨fitA, fitB, ?_, ?_, perm, ?_, ?_, ?_, ?_, widthA, widthB, suffixA, suffixB,
    lowA, lowB, ?_⟩
  · exact (certifiedCount_iff _).mpr lenA.le
  · exact (certifiedCount_iff _).mpr lenB.le
  · intro eq
    have h := congrArg (fun xs : List ℕ => (xs.drop 157).sum) eq
    exact (by decide : (9 : ℕ) ≠ 10) (suffixA.symm.trans (h.trans suffixB))
  · unfold scheduleT
    rw [(perm.map compactWindowT).sum_eq]
  · rw [lenA]; decide
  · rw [lenB]; decide
  · intro eq
    have h := congrArg (fun n : ℕ => n % 65536) eq
    exact (by decide : (11027 : ℕ) ≠ 62616) (lowA.symm.trans (h.trans lowB))

end Shor.VE2.Native.LayoutNV
