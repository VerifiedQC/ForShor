import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutDriver

/-! The HRS hybrid work family has two unsigned CT calls per round. This
    bridge is for an unoccupied work family, not the signed J5 twiddle. -/

namespace Shor.AF.SF17h

open KickLower IR.HRSHybrid IR.HRSHybrid.ShaveKick Hybrid Hybrid.AFCut Hybrid.AFProvider ArithmeticAQFT

/-- One resolved AF work band on the two available work slots. -/
def workCuts (a : Shor.HybridApproxCT) (c : ℕ) : Shor.HybridApproxCT :=
  { a with t1 := some (.truncated c), t5 := some (.truncated c) }

/-- Preserve all previously declared cuts. The two empty slots are essential:
    a work band may not replace an existing work cut. -/
theorem work_merge (a : Shor.HybridApproxCT) (c : ℕ) (h1 : a.t1 = none) (h5 : a.t5 = none) :
    AqftDriver.mergeInto (some { work := .arithmeticCT c }) (HybridApproxCT.canon (some a)) =
      some (workCuts a c) := by
  obtain ⟨t1, t2, t5, wide, carry, accum, low⟩ := a
  change t1 = none at h1
  change t5 = none at h5
  subst t1 t5
  cases t2 <;> cases wide <;> cases carry <;> cases accum <;> cases low <;> rfl

theorem work_as_explicit (a : Shor.HybridApproxCT) (c : ℕ) (h1 : a.t1 = none) (h5 : a.t5 = none) :
    AqftDriver.mergeInto none (HybridApproxCT.canon (some (workCuts a c))) = some (workCuts a c) :=
  merged_cut_as_explicit _ _ (work_merge a c h1 h5)

/-- The actual kick provider with the resolved work band, in any mode. The
    data, comparator, scaled member and all roots come from the old provider. -/
theorem work_provider_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer)
    (k : KRun) (ctx : ArithmeticContext) (a : Shor.HybridApproxCT) (c : ℕ) (hs : k.σ .qftWork = none) :
    let S := afCutProviderK P t L k ctx a
    afCutProviderK P t L k ctx (workCuts a c) =
      S.withQFT (approxCTWith (afMiddle L) c) S.qft2 (approxCTWith (afMiddle L) c) := by
  have hm : middleK P t L k .qftWork = afMiddle L := by rw [middleK, hs]
  dsimp only [afCutProviderK, workCuts, SiteProvider.withQFT, SiteProvider.withCmp, afCutSlotK]
  rw [hm]

/-- The printed policy or tree provider has the same two unsigned banded transforms. -/
theorem work_printed_eq (L : PhaseProductLowerer) (ctx : ArithmeticContext) (a : Shor.HybridApproxCT) (c : ℕ) :
    let S := afCutProvider L ctx a
    afCutProvider L ctx (workCuts a c) =
      S.withQFT (approxCTWith (afMiddle L) c) S.qft2 (approxCTWith (afMiddle L) c) := rfl

/-- The original declaration's ledger plus exactly one work-family bound. -/
theorem work_ledger (a : Shor.HybridApproxCT) (c : ℕ) (h1 : a.t1 = none) (h5 : a.t5 = none)
    (flag : Bool) (d w rounds : ℕ) :
    (rounds : ℚ) * cutAllowanceW (workCuts a c) flag d w =
      rounds * cutAllowanceW a flag d w + QftBand.familyBound [(w, 2 * rounds)] c := by
  simp only [workCuts, cutAllowanceW, h1, h5, cutBound, QftBand.familyBound, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- If pricing reserves the ceiling, only its unused slack is added to the
    merged ledger. In particular the effective declaration is covered. -/
theorem work_charge (a : Shor.HybridApproxCT) (c : ℕ) (h1 : a.t1 = none) (h5 : a.t5 = none)
    (flag : Bool) (ε : ℚ) (fit : QftBand.familyBound [(Shave.ledgerW, 2 * Shave.ledgerRounds)] c ≤ ε) :
    Shave.cutLedger (workCuts a c) flag ≤ Shave.cutLedger a flag + ε := by
  unfold Shave.cutLedger
  rw [work_ledger a c h1 h5]
  exact add_le_add le_rfl fit

end Shor.AF.SF17h
