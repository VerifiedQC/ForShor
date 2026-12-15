import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandMerge
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftPeak
import AqftArithScratch

/-!
# Kicked J5 driver: the work-band rewrite and the separate scratch-entry walk

Only a work band is used in the PP-19bk peak transfer. A scratch band does
not have the same gate syntax: its table must consume the pre-live bit itself.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft.KickWalk

open Shor Shor.QubitCount ArithmeticAQFT PhaseProductLowerer Shor.AF.KickLower

def withWorkBand (ch : Role → FourierChoice) (t : ℕ) : Role → FourierChoice
  | .work => .arithmeticCT t
  | .dataCarry => ch .dataCarry
  | .scratch => ch .scratch

/-- The work band preserves the scratch release, so D2tree's gate agreement applies. -/
theorem core_work_band (P : ShorLoweringPolicy) (k : KRun) (cls : Classifier)
    (ch : Role → FourierChoice) (hw : ch .work = .exact) (t : ℕ) (ctx : ArithmeticContext)
    (h : (ofPolicyShaved P).GateWorkspaceOK ctx.coreGate) :
    j5AqftCoreRKB P k cls ch [("work", t)] ctx h = j5AqftCoreRK P k cls (withWorkBand ch t) ctx h := by
  have e : BandMerge.merged ch [("work", t)] = withWorkBand ch t := by
    funext r
    cases r with
    | work => simp only [BandMerge.merged, hw, withWorkBand]; rfl
    | dataCarry => simp only [BandMerge.merged, withWorkBand]; cases ch .dataCarry <;> rfl
    | scratch => simp only [BandMerge.merged, withWorkBand]; cases ch .scratch <;> rfl
  rw [← e]
  exact (BandMerge.kicked_core P k cls ch [("work", t)] ctx h).gates (fun _ => rfl)

/-- Independent scratch check: the banded table starts from Step 3's output,
without an explicit deallocation. No semantic or ledger equality is used here. -/
theorem scratch_band_entry (P : ShorLoweringPolicy) (hp : P.Admissible) (t : ℕ) (r : ExtReg)
    (h : (ofPolicyShaved P).QFTReserveOK r) (h2 : 2 ≤ r.width) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    let g := QftBand.bandedQFT (ofPolicyShaved P) t r h
    after g true (L ∪ allocBits r 1) = L ∧
      peak (scratchFor P.negation) g true (L ∪ allocBits r 1) =
        L.card + approxQftPeak (ofPolicyShavedFacts P) t r.width := by
  dsimp only
  rw [BandMerge.banded_eq_arithmeticCT _ rfl]
  exact AqftPeak.tableCT_reserve_prelive hp (ofPolicyShavedFacts P)
    ((tableReserveOK_shaved P t r).mpr h) h2 hr hres

end Hybrid.J5Aqft.KickWalk
