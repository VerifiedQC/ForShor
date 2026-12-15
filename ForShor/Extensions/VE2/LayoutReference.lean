import ForShor.Extensions.VE2.LayoutInstall
import ForShor.Extensions.VE2.LayoutWitness

/-! Conditional selected31 nonvacuity for the abstract D4 sites. The pending
    interpolation interface is the only argument. No quantum leaf hypotheses,
    synthesis accuracy, hardware realization, or cost for the oracle. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunENV

theorem reference (arithmetic : ∀ s : Setup (referencePrecision ℓe),
    s.w.env.N = ifN → s.w.env.data.active.width = 2048 → s.w.env.work.active.width = 2106 →
      SiteArithmetic s Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis),
      R.ForInstance S fixture ∧ R.Prepared S Model.qs b ∧
      ∀ i < R.sched.length, R.PhaseInputs S Model.qs i := by
  obtain ⟨S, R, b, f, init⟩ := structural
  have l := f.linked
  let a : R.ArithmeticAt S Model.qs := fun i hi =>
    arithmetic (S i) ((l.window i hi).modulus.symm.trans l.shape.N)
      (by rw [← (l.window i hi).data, l.shape.data]) (by rw [← (l.window i hi).work, l.shape.work])
  let T := referenceSetup l a
  exact ⟨T, R.withSites T, b, f.install_reference a, init.install_reference l a, l.reference_phases a⟩

#print axioms reference
end Shor.VE2.Native.LayoutNV
