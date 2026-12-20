import ForShor.Extensions.VE2.Windowed.EmitLedger
import ForShor.Extensions.VE2.Windowed.SiteCut
import ForShor.Extensions.VE2.Windowed.ObserveMass

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
noncomputable section

variable {R : RunLayout} {extras : List ℕ}

def shiftedKet (R : RunLayout) (b : Model.qs.Basis) (y : ℕ) :=
  Model.qs.ket (RegEncoding.writeNat R.cat y b)

def Middle56 (R : RunLayout) (extras : List ℕ) (b : Model.qs.Basis)
    (y : ℕ) (u : ℂ) : Prop :=
  let t := sf_runB (gatherP R extras) b
  MeasuredAction (mapped (place R extras) (GeneralLeaf.program 77 117 heap56))
    (Model.qs.ket t) (u • shiftedKet R t y)

private theorem measuredRun {p : NProg} {x z : Model.qs.Basis}
    (hp : p.Pure) (run : EncodeY.Runs Model.qs p x z) :
    MeasuredAction p (Model.qs.ket x) (Model.qs.ket z) := by
  exact ⟨hp, run.adjoints, run.computes, run.ket,
    Fused60.catalyst_records p hp _ _ run.adjoints run.computes run.ket⟩

theorem copyLegs56 {b : Model.qs.Basis} (hw : R.FixedHardware)
    (hz : Clean R extras b) (y : ℕ) (u : ℂ) :
    let g := gatherP R extras
    let t := sf_runB g b
    MeasuredAction g (Model.qs.ket b) (Model.qs.ket t) ∧
    MeasuredAction (NProg.adj g) (u • shiftedKet R t y) (u • shiftedKet R b y) := by
  intro g t
  obtain ⟨cl, run, _⟩ := copies_run 144 _ _ b (copy_layout hw hz)
  have hp : g.Pure := by
    intro o ho
    have hc := cl o ho
    cases o <;> simp [sf_Cl, NOp.Pure] at hc ⊢
  refine ⟨measuredRun hp run, ?_⟩
  have back := (cleanup_after_action hw hz (physical_branch R b t y)).1
  have undo := measuredRun (pure_adj hp) back
  simpa only [Finset.range_one, Finset.sum_singleton] using
    measuredAction_linear (n := 1) (by decide) (fun _ => u)
      (fun _ => shiftedKet R t y) (fun _ => shiftedKet R b y) (fun _ _ => undo)

theorem physical56_term {b : Model.qs.Basis} {y : ℕ} {u : ℂ}
    (hw : R.FixedHardware) (hz : Clean R extras b) (hm : Middle56 R extras b y u) :
    MeasuredAction (physical56 R extras) (Model.qs.ket b) (u • shiftedKet R b y) := by
  obtain ⟨hg, hi⟩ := copyLegs56 hw hz y u
  exact (measuredAction_append (measuredAction_append hg hm).1 hi).1

theorem physical56_span {n : ℕ} (hw : R.FixedHardware) (hn : 0 < n)
    (a u : ℕ → ℂ) (b : ℕ → Model.qs.Basis) (y : ℕ → ℕ)
    (hz : ∀ j < n, Clean R extras (b j))
    (hm : ∀ j < n, Middle56 R extras (b j) (y j) (u j)) :
    let p := physical56 R extras
    let φ := ∑ j ∈ Finset.range n, a j • Model.qs.ket (b j)
    let χ := ∑ j ∈ Finset.range n, a j • (u j • shiftedKet R (b j) (y j))
    MeasuredAction p φ χ ∧ ∀ F, MassObservation F → ∀ h c,
      publicMass F p (prefixInput h c φ) = F (c • χ) := by
  intro p φ χ
  have action := measuredAction_linear hn a (fun j => Model.qs.ket (b j))
    (fun j => u j • shiftedKet R (b j) (y j))
    (fun j hj => physical56_term hw (hz j hj) (hm j hj))
  exact ⟨action, fun _ hF h c => (hasSum_observed action hF h c).tsum_eq⟩

theorem physical56_cut (hw : R.FixedHardware) (i : ℕ) (Φ : MState Model.qs)
    (terms : ∀ r : Record, ∃ (n : ℕ) (a u : ℕ → ℂ) (b : ℕ → Model.qs.Basis) (y : ℕ → ℕ),
      0 < n ∧ (∀ j < n, Clean R extras (b j) ∧ Middle56 R extras (b j) (y j) (u j)) ∧
      Φ r = ∑ j ∈ Finset.range n, a j • Model.qs.ket (b j) ∧
      LowerGateClass.evalL (qs := Model.qs) (R.site2 i) (Φ r) =
        ∑ j ∈ Finset.range n, a j • (u j • shiftedKet R (b j) (y j))) :
    Installed.CutTerms (physical56 R extras) (R.site2 i) Φ := by
  intro r
  obtain ⟨n, a, u, b, y, hn, valid, input, output⟩ := terms r
  refine ⟨n, a, fun j => Model.qs.ket (b j), fun j => u j • shiftedKet R (b j) (y j),
    hn, ?_, input, output⟩
  intro j hj
  exact physical56_term hw (valid j hj).1 (valid j hj).2

#print axioms measuredRun
#print axioms copyLegs56
#print axioms physical56_term
#print axioms physical56_span
#print axioms physical56_cut

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
