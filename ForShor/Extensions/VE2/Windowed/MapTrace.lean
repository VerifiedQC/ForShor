import ForShor.Extensions.VE2.Windowed.MapSteps

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open BasisTrace

variable {ρ : ℕ → ℕ} {S : Finset ℕ} {o : NOp} {p : NProg} {α : ℂ}
variable {B D : Type*} [RegEncoding B] [RegEncoding D] {x y : B} {u : D}

theorem mapped_trace (ht : Trace p x y α) (hw : Within (· ∈ S) p)
    (hi : Set.InjOn ρ ↑S) (ha : MapAgree ρ S x u) :
    ∃ v, Trace (mapped ρ p) u v α ∧ MapAgree ρ S y v ∧ MapFrame ρ S u v := by
  induction ht generalizing u with
  | nil => exact ⟨u, Trace.nil u, ha, fun _ _ => rfl⟩
  | @bit o x hr =>
    exact ⟨sf_stepB (relabel ρ o) u, Trace.bit (mapped_ready hr hw hi ha),
      mapped_bit_step hw hi ha, mapped_step_frame hw ρ u⟩
  | rot x q j ng =>
    have hq : q ∈ S := hw (.rot q j ng) (by simp) q (by simp [NOp.qubits])
    refine ⟨u, ?_, ha, fun _ _ => rfl⟩
    rw [← mapped_rotPhase hq ha j ng]
    exact Trace.rot u (ρ q) j ng
  | @append p q x y z α β left right ih₁ ih₂ =>
    have hp : Within (· ∈ S) p := fun o ho => hw o (List.mem_append.mpr (.inl ho))
    have hq : Within (· ∈ S) q := fun o ho => hw o (List.mem_append.mpr (.inr ho))
    obtain ⟨v, tp, av, fv⟩ := ih₁ (u := u) hp ha
    obtain ⟨w, tq, aw, fw⟩ := ih₂ (u := v) hq av
    refine ⟨w, ?_, aw, fun i h => (fw i h).trans (fv i h)⟩
    rw [mapped, List.map_append]
    exact Trace.append tp tq

theorem mapped_measured {u : Model.qs.Basis} (ht : Trace p x y α)
    (hw : Within (· ∈ S) p) (hi : Set.InjOn ρ ↑S) (ha : MapAgree ρ S x u) :
    ∃ v, MeasuredAction (mapped ρ p) (Model.qs.ket u) (α • Model.qs.ket v) ∧
      MapAgree ρ S y v ∧ MapFrame ρ S u v := by
  obtain ⟨v, tv, av, fv⟩ := mapped_trace ht hw hi ha
  obtain ⟨hp, he, hadj, hcoh⟩ := Trace.sound (qs := Model.qs) tv
  exact ⟨v, ⟨hp, hadj, hcoh, he, Trace.measured_at (qs := Model.qs) tv⟩, av, fv⟩

#print axioms mapped_trace
#print axioms mapped_measured

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
