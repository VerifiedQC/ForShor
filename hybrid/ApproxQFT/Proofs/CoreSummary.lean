import ApproxQFT.Proofs.CoreAtoms
import ApproxQFT.Proofs.DirectSummary
import ApproxQFT.Step5Residue
import ApproxQFT.Submission.Adapter

namespace ArithmeticAQFT
open Shor SignedPhaseSummary

/-- Exact uses the upstream compiler's middle and the caller's selected policy. -/
def FourierChoice.summary (P : ShorLoweringPolicy) (n : ℕ) : FourierChoice → SignedPhaseSummary
  | .exact => policyQFTSummary P n
  | .classic m => classicQFTSummary m n
  | .directCT t => directCTSummary t n
  | .arithmeticCT t => arithmeticCTSummary P t n

theorem FourierChoice.summary_models (P : ShorLoweringPolicy) (r : ExtReg)
    (hw : Policy.QFTReserveOK P r) (c : FourierChoice) (hf : c.ReserveFits P r) :
    Models (c.summary P r.width) P (c.circuit P r hw) := by
  cases c with
  | exact => exact policyQFT_models P r hw
  | classic m => exact classicQFT_models P m r.active
  | directCT t => exact directCT_models P t r.active
  | arithmeticCT t => exact arithmeticCT_models P t hf.explicitWorkspace

namespace CoreSummary

/-- One forward/inverse pair at work and carry, and two pairs at scratch. -/
def qftSubtotal (work carry scratch : SignedPhaseSummary) :=
  let scratchPair := scratch.seq scratch.adjoint
  (work.adjoint.seq work).seq ((carry.seq carry.adjoint).seq (scratchPair.seq scratchPair))

def qft (A : ArithmeticPolicy) (ctx : ArithmeticContext) :=
  let role (r : Role) := (A.choice r).summary A.compiler (roleWidth ctx r)
  qftSubtotal (role .work) (role .dataCarry) (role .scratch)

/-- The four different arithmetic-product kernels. Comparator multiplication occurs twice. -/
structure Products where
  load : SignedPhaseSummary
  transfer : SignedPhaseSummary
  compareMul : SignedPhaseSummary
  cleanup : SignedPhaseSummary

def products (P : ShorLoweringPolicy) (c : ArithmeticContext) : Products :=
  let w := c.work.width
  let d := (c.data.grow 1).width
  let s := c.scratch.width
  let N : ℚ := c.N
  { load := unsignedProductSummary P true (2 * (((c.c+c.N-1)%c.N : ℕ) : ℚ) / N) c.data.width w
    transfer := unsignedProductSummary P false (2 * N / 2^(w+d)) w d
    compareMul := unsignedProductSummary P false (2 * N / (ASize c.hstep4.mulWorkspace.zExt.active : ℚ)) w s
    cleanup := unsignedProductSummary P true (2 * (step5Residue c.c c.N : ℚ) / N) d w }

def Products.subtotal (p : Products) :=
  p.load.seq (p.transfer.seq (p.compareMul.seq (p.compareMul.adjoint.seq p.cleanup.adjoint)))

/-- One register H block per end, constant comparison/subtraction, and comparator flag work. -/
def residual (P : ShorLoweringPolicy) (c : ArithmeticContext) :=
  let h := priced {h := c.work.width}
  let step3 := priced (CoreAtoms.step3Price P c.N (c.data.grow 1) c.scratch)
  let diff := priced (CoreAtoms.differencePrice P c.scratch)
  h.seq (step3.seq (diff.seq ((priced {cnot := 1}).seq (diff.adjoint.seq h.adjoint))))

def overhead (P : ShorLoweringPolicy) (c : ArithmeticContext) :=
  ((products P c).subtotal).seq (residual P c)

def total (A : ArithmeticPolicy) (c : ArithmeticContext) :=
  (qft A c).seq (overhead A.compiler c)

/-- Summary with the literal parenthesization and adjoint scopes of the five tagged steps. -/
private def inCircuitOrder (w d s h k diff flag : SignedPhaseSummary) (p : Products) :=
  let mul := s.seq (p.compareMul.seq s.adjoint)
  (h.seq (p.load.seq w.adjoint)).seq ((d.seq (p.transfer.seq d.adjoint)).seq
    (k.seq ((mul.seq (diff.seq (flag.seq (diff.adjoint.seq mul.adjoint)))).seq
      ((h.seq (p.cleanup.seq w.adjoint)).adjoint))))

private theorem seqAssoc (a b c : GateResources) : (a.seq b).seq c = a.seq (b.seq c) := by
  simp [GateResources.seq, Nat.add_assoc, max_assoc]
private theorem seqComm (a b : GateResources) : a.seq b = b.seq a := by
  simp [GateResources.seq, Nat.add_comm, max_comm]
private theorem seqLeftComm (a b c : GateResources) : a.seq (b.seq c) = b.seq (a.seq c) := by
  rw [← seqAssoc, seqComm a b, seqAssoc]

private def invertAngles (m : Multiset Angle) := m.map Neg.neg

private theorem inverseHistogram (f : PhaseFrequency) :
    f.inverse.histogram = invertAngles f.histogram := PhaseFrequency.histogram_inverse f

private theorem invertAdd (a b : Multiset Angle) :
    invertAngles (a+b) = invertAngles a + invertAngles b := Multiset.map_add ..

private theorem invertTwice (a : Multiset Angle) : invertAngles (invertAngles a) = a := by
  simp [invertAngles, Multiset.map_map]

set_option maxHeartbeats 1000000 in
private theorem regroup {P g} (w d s h k diff flag : SignedPhaseSummary) (p : Products)
    (ordered : Models (inCircuitOrder w d s h k diff flag p) P g) :
    Models ((qftSubtotal w d s).seq (p.subtotal.seq
      (h.seq (k.seq (diff.seq (flag.seq (diff.adjoint.seq h.adjoint))))))) P g := by
  refine ⟨?_, ?_⟩
  · rw [← ordered.resources]
    simp only [qftSubtotal, Products.subtotal, inCircuitOrder, SignedPhaseSummary.seq,
      SignedPhaseSummary.adjoint, seqLeftComm, seqComm]
  · rw [← ordered.histogram]
    simp only [qftSubtotal, Products.subtotal, inCircuitOrder, SignedPhaseSummary.seq,
      SignedPhaseSummary.adjoint, PhaseFrequency.histogram_union, inverseHistogram, invertAdd, invertTwice]
    ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem models (A : ArithmeticPolicy) (c : ArithmeticContext)
    (fits : ∀ s, (A.choice (siteRole s)).ReserveFits A.compiler (siteRegister c s))
    (hw : Policy.GateWorkspaceOK A.compiler c.coreGate) (hN : 1 < c.N) (hc : c.c.Coprime c.N) :
    Models (total A c) A.compiler (buildCore A c hw) := by
  let P := A.compiler
  have site (s : Site) (hs : Policy.QFTReserveOK P (siteRegister c s)) :
      Models ((A.choice (siteRole s)).summary P (roleWidth c (siteRole s))) P
        ((A.choice (siteRole s)).circuit P (siteRegister c s) hs) := by
    rw [← siteRegister_width c s]
    exact FourierChoice.summary_models P _ hs _ (fits s)
  have h1 := hw.1
  have h2 := hw.2.1
  have h3 := hw.2.2.1
  have h4 := hw.2.2.2.1
  have h5 := hw.2.2.2.2
  have load := CoreAtoms.controlledProduct_models P c.ctrl _ c.hworkspace.step1Workspace h1.2.1
  have transfer := CoreAtoms.product_models P _ c.hworkspace.step2Workspace h2.2.1
  have mul := CoreAtoms.product_models P _ c.hstep4.mulWorkspace h4.1.2.1
  have cleanup : Models (products P c).cleanup P (Policy.lowerGate P _ h5.2.1) := by
    unfold products
    dsimp only
    rw [step5Residue_eq _ _ hN hc]
    exact CoreAtoms.controlledProduct_models P c.ctrl _ c.hworkspace.step5Workspace h5.2.1
  have H := CoreAtoms.hadamards_models P c.work.active h1.1
  have consts := CoreAtoms.step3_models P c.N (c.data.grow 1) c.scratch c.flag h3
  have diff := CoreAtoms.difference_models P (c.data.grow 1) c.work c.scratch c.hstep4.data_can_grow h4.2.1
  have flag (q : ℕ) : Models (priced {cnot := 1}) P (.CNOT q c.flag) := ⟨rfl,rfl⟩
  apply regroup
  exact (H.seq (load.seq (site .step1 h1.2.2).adjoint)).seq
    (((site .step2Enter h2.1).seq (transfer.seq (site .step2Exit h2.2.2).adjoint)).seq
    (consts.seq ((((site .step4ComputeEnter h4.1.1).seq
      (mul.seq (site .step4ComputeExit h4.1.2.2).adjoint)).seq
      (diff.seq ((flag _).seq (diff.adjoint.seq (((site .step4UncomputeExit h4.2.2.2.2.1).seq
        (mul.seq (site .step4UncomputeEnter h4.2.2.2.2.2.2).adjoint)).adjoint))))).seq
      (H.seq (cleanup.seq (site .step5 h5.2.2).adjoint)).adjoint)))

end CoreSummary

namespace Submission
theorem Registered.summary_models (r : Registered) :
    Models (CoreSummary.total r.template.policy r.template.ctx) r.template.policy.compiler r.circuit := by
  rw [Registered.circuit_eq_buildCore]
  obtain ⟨a⟩ := r.certificate
  apply CoreSummary.models _ _ (fun s => (a.fits s).2)
  · rw [← a.sameContext]; exact a.cfg.env.modulus_gt_one
  · rw [← a.sameContext]; exact a.cfg.coprime

theorem Registered.baseline_models (r : Registered) :
    Models (CoreSummary.total (.baseline r.template.policy.compiler) r.template.ctx)
      r.template.policy.compiler (Policy.lowerGate r.template.policy.compiler r.template.ctx.coreGate r.capacity) := by
  obtain ⟨a⟩ := r.certificate
  rw [← buildCore_baseline]
  apply CoreSummary.models (.baseline r.template.policy.compiler) r.template.ctx (fun _ => trivial)
  · rw [← a.sameContext]; exact a.cfg.env.modulus_gt_one
  · rw [← a.sameContext]; exact a.cfg.coprime
end Submission
end ArithmeticAQFT
