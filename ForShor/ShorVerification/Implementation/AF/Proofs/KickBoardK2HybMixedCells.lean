import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybMixed

/-!
# The mixed measured hybrid cell HMx at its printed `(W, g)` (lane K2)

**HMx** is `{ shD { comparator := catalytic exact } with comparator := .hrsPPHybrid, leaf := .uniform }`. Through
`KScopes.ofDecl false`, its scope map sends `qftComparator ↦ b2r 0` and every other scope to `b2u`
(`k2σHMx_ofDecl`). The printer's choice is `W = 49, g = 4` (`lanes/K2/chk/w/H1.lean`, locked in
`lanes/K2/PREDICT_20e.md`). The run is AF-B2r (`anyB2r`), so `cat = W = 49` and `car = W − 2 = 47`. The AF-B2u scopes
fit only loosely.

* `hyb_HMx_peak`: `peak = 4496`, **exact**, equal to the printed figure. The lower bound is the kicked load's
  window; the upper bound is `k2hE = max 47 48`.

The result holds for every admissible policy and every 2048-bit instance.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid

/-- HMx's scope map. -/
def k2σHMx : KScopes := fun s => if s = .qftComparator then some (.b2r 0) else some .b2u

theorem k2σHMx_ofDecl :
    KScopes.ofDecl false .rossSelinger .uniform { comparator := some ⟨.catalytic, .exact⟩ } = k2σHMx := by
  funext s
  cases s <;> rfl

/-- **HMx at its printed `W = 49, g = 4`**: exactly 4,496, the printed figure. -/
theorem hyb_HMx_peak (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨49, 4⟩
    MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P k2σHMx p inst Reference.m2048)
      (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P k2σHMx p inst Reference.m2048).lay.cat) =
      4496 := by
  intro p
  have e : (hybridRun P k2σHMx p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048)) 49 47 none := rfl
  have hc1 : regSize (hybridRun P k2σHMx p inst Reference.m2048).lay.cat = 49 := by rw [e]; exact regSize_interval _ _
  have hc2 : (hybridRun P k2σHMx p inst Reference.m2048).lay.car.width = 47 := by rw [e]; exact sf_width_interval_lk _ _
  obtain ⟨lo, hi⟩ := hybrid_measured_mixed P hP k2σHMx p .qftComparator (.b2r 0) rfl
    (fun s g h => by
      unfold k2σHMx at h
      split at h <;> (obtain rfl := Option.some.inj h; exact fun e => by cases e))
    (by decide) (by decide) inst hN
  have hE : k2hE k2σHMx 47 = 48 := by decide
  have hL : (if (k2σHMx .step1).isSome then 47 + 1 else 0) = 48 := by decide
  rw [hc1, hc2, hL] at lo
  rw [hc1, hc2, hE] at hi
  omega

end Shor.AF.SF17p
