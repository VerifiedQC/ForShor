import ForShor.Extensions.VE2.Windowed.MapDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open BasisTrace

variable {ρ : ℕ → ℕ} {S : Finset ℕ} {o : NOp} {p : NProg} {α : ℂ}
variable {B D : Type*} [RegEncoding B] [RegEncoding D] {x y : B} {u : D}

theorem mapped_ready (hr : Ready x o) (hw : Within (· ∈ S) [o])
    (hi : Set.InjOn ρ ↑S) (ha : MapAgree ρ S x u) :
    Ready u (relabel ρ o) := by
  have hm := hw o (by simp)
  have eqOn (a b : ℕ) (ha' : a ∈ S) (hb' : b ∈ S) : ρ a = ρ b ↔ a = b :=
    ⟨fun h => hi ha' hb' h, congrArg ρ⟩
  unfold MapAgree at ha
  cases o with
  | x q => trivial
  | cx c t =>
    exact fun h => hr (hi (hm c (by simp [NOp.qubits])) (hm t (by simp [NOp.qubits])) h)
  | and a b t v w | andAdj a b t v w =>
    cases v <;> cases w <;> try exact False.elim hr
    simpa (disch := apply hm; simp [NOp.qubits]) only
      [relabel, Ready, Forward.Separate, ne_eq, eqOn, ha] using hr
  | _ => exact False.elim hr

theorem mapped_bit_step (hw : Within (· ∈ S) [o])
    (hi : Set.InjOn ρ ↑S) (ha : MapAgree ρ S x u) :
    MapAgree ρ S (sf_stepB o x) (sf_stepB (relabel ρ o) u) := by
  intro i hmem
  have hm := hw o (by simp)
  have eqTarget (t : ℕ) (ht : t ∈ S) : ρ i = ρ t ↔ i = t :=
    ⟨fun h => hi hmem ht h, congrArg ρ⟩
  unfold MapAgree at ha
  cases o <;>
    simp (disch := first | assumption | apply hm; simp [NOp.qubits]) only
      [relabel, sf_bit_stepB, sf_stepF, Function.update_apply, sf_bits_apply, eqTarget, ha] <;> congr

theorem mapped_step_frame (hw : Within (· ∈ S) [o]) (ρ : ℕ → ℕ) (u : D) :
    MapFrame ρ S u (sf_stepB (relabel ρ o) u) := by
  intro i hout
  have hm := hw o (by simp)
  have outside (t : ℕ) (ht : t ∈ S) : i ≠ ρ t :=
    fun h => hout (Finset.mem_image.mpr ⟨t, ht, h.symm⟩)
  cases o <;>
    simp (disch := apply hm; simp [NOp.qubits]) only
      [relabel, sf_bit_stepB, sf_stepF, Function.update_apply, outside, if_false, sf_bits_apply]

theorem mapped_rotPhase {q : ℕ} (hq : q ∈ S) (ha : MapAgree ρ S x u)
    (j : ℕ) (ng : Bool) : rotPhase u (ρ q) j ng = rotPhase x q j ng := by
  unfold rotPhase
  rw [ha q hq]

#print axioms mapped_ready
#print axioms mapped_bit_step
#print axioms mapped_step_frame
#print axioms mapped_rotPhase

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
