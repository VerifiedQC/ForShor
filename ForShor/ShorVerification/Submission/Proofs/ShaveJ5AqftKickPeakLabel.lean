import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickWorkBandRun
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftRun
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Label
import ForShor.Emit.Reflect.AFKickBoardDoc

/-!
# Matching the mixed policy J5 peak to G20's full-board choice

`σ` is the declaration's original map. Only `choose` drops the replaced families.
As in K2's bridges, the printer checks the statement RHS against the selected Q.
The proofs work at the selected `k.p` and use the reference workspaces and driver
parameter rule. They do not assert a rounding or price theorem.
-/

set_option autoImplicit false

namespace Shor.AF.KickBoardQ

open Hybrid.J5Aqft Hybrid.J5Aqft.KickWalk PhaseProductLowerer KickForm KickLower KickBoards
open Shor.QubitCount ArithmeticAQFT Shor.AFSym.Driver

variable (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (a : AqftDriver)
  (ha : OptIn.aqftParameter (some a) = true) (claimed : ℚ) (k : FullKick) (f : Form)
  (hσ : stmtForm P .j5 false σ = some f) (h4 : 4 ≤ k.p.W) (h64 : k.p.W ≤ 64)
  (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)

include hP ha hσ h4 h64 hN

/-- Policy J5, no additional band: the exponent transform attains the coherent bound. -/
theorem j5DriverCoh_printed
    (_hk : choose P .bands "j5-coherent" σ (KickBoardDoc.driverScopes (some a)) claimed = some k)
    (hQ : stmtQ .j5Coh f k.p.W = k.Q) (hx : Shor.Reference.referenceXWidth inst = rounds) :
    let m := Shor.Reference.m2048
    let live := ReferenceAF.baseSet (ofPolicyShaved P) inst m ∪ regQubitSet (j5CoherentRun P σ k.p inst m).lay.cat
    (j5AqftCoherentK P σ k.p (roleChoice a) inst m (coIqft_wsOK P inst m) (coCtx_wsOK P inst m)).peakQubitsFor
      P.negation live = k.Q := by
  obtain ⟨hs, hf, hn⟩ := k2_stmtForm_spec hσ
  have h := j5AqftK_coherent_peak2048 P hP (hn rfl) σ f k.p hs hf h4 h64 (roleChoice a) inst hN
    (coIqft_wsOK P inst _) (coCtx_wsOK P inst _) (fun e q hq => fits_of_param P a
      (params_of_aqftParameter a ha) _ (core_qftReserveOK _ _ (coCtx_wsOK P inst _ e q hq)))
  rw [hx] at h
  exact h.trans hQ

/-- Policy J5, no additional band: exact data-carry gives equality on measured readout. -/
theorem j5DriverSemi_printed
    (_hk : choose P .bands "j5-semiclassical" σ (KickBoardDoc.driverScopes (some a)) claimed = some k)
    (hQ : stmtQ .j5Semi f k.p.W = k.Q) (hd : (roleChoice a) .dataCarry = .exact) :
    let m := Shor.Reference.m2048
    let live := scBase P inst m ∪ regQubitSet (j5SemiclassicalRun P σ k.p inst m).lay.cat
    (j5AqftSemiclassicalK P σ k.p (roleChoice a) inst m (scCtx_wsOK P inst m)).peakQubitsFor P.negation live = k.Q := by
  obtain ⟨hs, hf, hn⟩ := k2_stmtForm_spec hσ
  have h := j5AqftK_semiclassical_peak2048 P hP (hn rfl) σ f k.p hs hf h4 h64 (roleChoice a) inst hN
    (scCtx_wsOK P inst _) (fun j => fits_of_param P a (params_of_aqftParameter a ha) _
      (core_qftReserveOK _ _ (scCtx_wsOK P inst _ j)))
  exact (h.2.2 hd).trans hQ

/-- Measured policy J5 with a separate work band. The cut may be any positive cut;
the exact data-carry QFT still attains the bound. -/
theorem j5DriverWorkBand_printed
    (_hk : choose P .bands "j5-semiclassical" σ (KickBoardDoc.driverScopes (some a) ++ [.qftWork]) claimed = some k)
    (hQ : stmtQ .j5Semi f k.p.W = k.Q) (hd : (roleChoice a) .dataCarry = .exact)
    (hw : (roleChoice a) .work = .exact) (t : ℕ) (ht : 0 < t) :
    let m := Shor.Reference.m2048
    let live := scBase P inst m ∪ regQubitSet (j5SemiclassicalRun P σ k.p inst m).lay.cat
    (j5AqftSemiclassicalKWorkBand P σ k.p (roleChoice a) t inst m (scCtx_wsOK P inst m)).peakQubitsFor
      P.negation live = k.Q := by
  obtain ⟨hs, hf, hn⟩ := k2_stmtForm_spec hσ
  refine (j5AqftK_workBand_peak2048 P hP (hn rfl) σ f k.p hs hf h4 h64 (roleChoice a) hw hd t inst hN
    (scCtx_wsOK P inst _) ?_).trans hQ
  intro j s
  have hres := core_qftReserveOK _ _ (scCtx_wsOK P inst Shor.Reference.m2048 j)
  have fit := fits_of_param P a (params_of_aqftParameter a ha) _ hres s
  cases hr : siteRole s with
  | work => exact arithmeticCT_fits_shaved P ht (hres s)
  | dataCarry | scratch => rw [hr] at fit; exact fit

end Shor.AF.KickBoardQ
