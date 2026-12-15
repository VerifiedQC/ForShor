import ForShor.Extensions.VE2.LayoutInstall
import ForShor.Extensions.VE2.LayoutWitness
import ForShor.Extensions.VE2.D4Use
import ForShor.Extensions.VE2.IdealPrefix
import ForShor.Extensions.VE2.LayoutIdentityControl

/-! A closed selected31 witness in the D4 reference model. The rows are
    constructed from the fixture and widths before choosing the gates. We
    check their syntax against the plans computed on the updated setup too.
    There is no implementation cost assertion for these reference circuits. -/
namespace Shor.VE2.Native.RunLayout
open D4

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
  (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

def selectedRows (l : R.Linked S) : R.ArithmeticAt S qs := fun _ hi => l.selectedArithmetic hi qs

private def Matches (s : Setup η) : Prop :=
  ∀ hn : s.w.env.N = ifN, ∀ hd : s.w.env.data.active.width = 2048,
  ∀ hw : s.w.env.work.active.width = 2106,
    let p := (selectedArithmetic s qs hn hd hw).plans (by rw [hw]; decide)
    s.site1 = circuit p.u1.cells ∧ s.site2 = circuit p.u2.cells ∧ s.site5 = circuit p.u5.cells

/-- Updates to the three gates leave the operands, interpolation rows and
    oracle choices definitionally unchanged. The equations are syntactic. -/
private theorem matches_after (l : R.Linked S) (i : ℕ) (hi : i < R.sched.length) :
    Matches qs (referenceSetup l (selectedRows qs l) i) := by
  rw [referenceSetup_eq l _ i hi]
  intro hn hd hw
  exact ⟨rfl, rfl, rfl⟩

def SelectedSyntax (l : R.Linked S) (i : ℕ) (hi : i < R.sched.length) : Prop :=
  let p := (l.selectedArithmetic hi qs).plans (by rw [← (l.window i hi).work, l.shape.work]; decide)
  (S i).site1 = circuit p.u1.cells ∧ (S i).site2 = circuit p.u2.cells ∧
    (S i).site5 = circuit p.u5.cells ∧ R.site1 i = circuit p.u1.cells ∧
    R.site2 i = circuit p.u2.cells ∧ R.site5 i = circuit p.u5.cells

theorem selected_syntax (l : R.Linked S) (i : ℕ) (hi : i < R.sched.length) :
    SelectedSyntax qs (l.install_reference (selectedRows qs l)) i hi := by
  have h := l.install_reference (selectedRows qs l)
  have w := h.window i hi
  obtain ⟨e1, e2, e5⟩ := matches_after qs l i hi (w.modulus.symm.trans h.shape.N)
    (by rw [← w.data, h.shape.data]) (by rw [← w.work, h.shape.work])
  exact ⟨e1, e2, e5, w.site1.trans e1, w.site2.trans e2, w.site5.trans e5⟩

theorem SharedScratch.install_reference (shared : R.SharedScratch S) (l : R.Linked S)
    (a : R.ArithmeticAt S qs) :
    (R.withSites (referenceSetup l a)).SharedScratch (referenceSetup l a) := by
  intro i hi
  have hnext : i + 1 < R.sched.length := hi
  rw [scratchWires, scratchWires, referenceSetup_eq l a _ hnext,
    referenceSetup_eq l a i (by omega)]
  exact shared i hnext

end Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunENV

/-- No arithmetic or site hypotheses. One layout, one prepared basis, and
    selected interpolation syntax plus `PhaseInputs` at every ideal entry. -/
theorem selected31_shared : ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
    (b : Model.qs.Basis) (f : R.ForInstance S fixture),
    R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
    ∀ (i : ℕ) (hi : i < R.sched.length), SelectedSyntax Model.qs f.linked i hi ∧
      R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i := by
  obtain ⟨S, R, b, f, init, shared, _⟩ := structural_shared
  let a := selectedRows Model.qs f.linked
  let T := referenceSetup f.linked a
  have fit := f.install_reference a
  have prep := init.install_reference f.linked a
  refine ⟨T, R.withSites T, b, fit, prep, shared.install_reference Model.qs f.linked a, ?_, ?_⟩
  · rw [fit.linked.shape.sched]; simp [sched31]
  intro i hi
  have syntaxMatch := selected_syntax Model.qs f.linked i hi
  refine ⟨syntaxMatch, ?_⟩
  obtain ⟨e1, e2, e5, _⟩ := syntaxMatch
  have d : (R.withSites T).PhaseInputs T Model.qs i :=
    fit.linked.selectedReferenceInputs hi e1 e2 e5
  exact ⟨d, fun bad => reject_identity fit.linked hi bad d, fit.linked.round_ready prep hi⟩

theorem selected31 : ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
    (b : Model.qs.Basis) (f : R.ForInstance S fixture),
    R.Prepared S Model.qs b ∧ R.sched.length = 157 ∧
    ∀ (i : ℕ) (hi : i < R.sched.length), SelectedSyntax Model.qs f.linked i hi ∧
      R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i := by
  obtain ⟨S, R, b, f, init, _, len, windows⟩ := selected31_shared
  exact ⟨S, R, b, f, init, len, windows⟩

#print axioms RunLayout.selected_syntax
#print axioms selected31_shared
#print axioms selected31
end Shor.VE2.Native.LayoutNV
