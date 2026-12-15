import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybPartial
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Cells

/-!
# The partially kicked measured hybrid cells K-3, HS1 and HD at their printed `(W, g)` (lane K2)

The scope maps are the cells' declarations through `KScopes.ofDecl false` (`ShaveMenuPilot`); every other scope is
plain (the leaf is Ross–Selinger):
* **K-3**, `{ shD { comparator := catalytic exact } with comparator := .hrsPPHybrid }`: `qftComparator ↦ b2r 0`;
* **HS1**, the same with `shD { step1 := catalytic ceil25e5 (some 13) }`: `step1 ↦ b2r 13` (K-2's map, `k2σK2`);
* **HD**, the same with `shD { data := catalytic exact }`: `qftData ↦ b2r 0` (F-8's map, `k2σF8`).

The printer's choices are `W = 48, g = 4`, `W = 44, g = 3` and `W = 45, g = 4` (`lanes/K2/chk/w/H1.lean`, locked in
`lanes/K2/PREDICT_20e.md`). The run's layout is AF-B2r in each case, so `cat = W` and `car = W − 2`.

* `hyb_K3_peak`: `4447 ≤ peak ≤ 4493`. The printed 4,493 is a **proved upper bound**, not an equality.
* `hyb_HS1_peak`: `peak = 4486`, **exact**, equal to the printed figure.
* `hyb_HD_peak`: `4444 ≤ peak ≤ 4487`. The printed 4,487 is a **proved upper bound**.

All three hold for every admissible policy and every 2048-bit instance.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid

/-- K-3's scope map. -/
def k2σK3 : KScopes := fun s => if s = .qftComparator then some (.b2r 0) else none

theorem k2σK3_ofDecl (l : PhaseLeaf) (hl : l = .rotations) :
    KScopes.ofDecl false .rossSelinger l { comparator := some ⟨.catalytic, .exact⟩ } = k2σK3 := by
  subst hl
  funext s
  cases s <;> rfl

/-- **K-3 at its printed `W = 48, g = 4`**: the peak lies in `[4447, 4493]`; the printed 4,493 is its upper bound. -/
theorem hyb_K3_peak (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨48, 4⟩
    let Q := MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P k2σK3 p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P k2σK3 p inst Reference.m2048).lay.cat)
    4447 ≤ Q ∧ Q ≤ 4493 := by
  intro p Q
  have e : (hybridRun P k2σK3 p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048)) 48 46 none := rfl
  have hc1 : regSize (hybridRun P k2σK3 p inst Reference.m2048).lay.cat = 48 := by rw [e]; exact regSize_interval _ _
  have hc2 : (hybridRun P k2σK3 p inst Reference.m2048).lay.car.width = 46 := by rw [e]; exact sf_width_interval_lk _ _
  obtain ⟨lo, hi⟩ := hybrid_measured_partial P hP k2σK3 p (.b2r 0) .qftComparator rfl
    (fun s g h => by unfold k2σK3 at h; split at h <;> first | exact (Option.some.inj h).symm | cases h)
    (fun h => by cases h) (by decide) (by decide) inst hN
  have hE : k2hE k2σK3 46 = 46 := by decide
  have hL : (if (k2σK3 .step1).isSome then 46 + 1 else 0) = 0 := by decide
  rw [hc1, hc2, hL] at lo
  rw [hc1, hc2, hE] at hi
  exact ⟨lo, hi⟩

/-- **HS1 at its printed `W = 44, g = 3`**: exactly 4,486, the printed figure. -/
theorem hyb_HS1_peak (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨44, 3⟩
    MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P k2σK2 p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P k2σK2 p inst Reference.m2048).lay.cat) =
      4486 := by
  intro p
  have e : (hybridRun P k2σK2 p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048)) 44 42 none := rfl
  have hc1 : regSize (hybridRun P k2σK2 p inst Reference.m2048).lay.cat = 44 := by rw [e]; exact regSize_interval _ _
  have hc2 : (hybridRun P k2σK2 p inst Reference.m2048).lay.car.width = 42 := by rw [e]; exact sf_width_interval_lk _ _
  obtain ⟨lo, hi⟩ := hybrid_measured_partial P hP k2σK2 p (.b2r 13) .step1 rfl
    (fun s g h => by unfold k2σK2 at h; split at h <;> first | exact (Option.some.inj h).symm | cases h)
    (fun h => by cases h) (by decide) (by decide) inst hN
  have hE : k2hE k2σK2 42 = 43 := by decide
  have hL : (if (k2σK2 .step1).isSome then 42 + 1 else 0) = 43 := by decide
  rw [hc1, hc2, hL] at lo
  rw [hc1, hc2, hE] at hi
  omega

/-- **HD at its printed `W = 45, g = 4`**: the peak lies in `[4444, 4487]`; the printed 4,487 is its upper bound. -/
theorem hyb_HD_peak (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨45, 4⟩
    let Q := MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P k2σF8 p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P k2σF8 p inst Reference.m2048).lay.cat)
    4444 ≤ Q ∧ Q ≤ 4487 := by
  intro p Q
  have e : (hybridRun P k2σF8 p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048)) 45 43 none := rfl
  have hc1 : regSize (hybridRun P k2σF8 p inst Reference.m2048).lay.cat = 45 := by rw [e]; exact regSize_interval _ _
  have hc2 : (hybridRun P k2σF8 p inst Reference.m2048).lay.car.width = 43 := by rw [e]; exact sf_width_interval_lk _ _
  obtain ⟨lo, hi⟩ := hybrid_measured_partial P hP k2σF8 p (.b2r 0) .qftData rfl
    (fun s g h => by unfold k2σF8 at h; split at h <;> first | exact (Option.some.inj h).symm | cases h)
    (fun h => by cases h) (by decide) (by decide) inst hN
  have hE : k2hE k2σF8 43 = 43 := by decide
  have hL : (if (k2σF8 .step1).isSome then 43 + 1 else 0) = 0 := by decide
  rw [hc1, hc2, hL] at lo
  rw [hc1, hc2, hE] at hi
  exact ⟨lo, hi⟩

end Shor.AF.SF17p
