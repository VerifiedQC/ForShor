import ForShor.Extensions.VE2.Windowed.HeapSteps

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.HeapState
open Borrowed Leaf NativeBody BasisTrace

theorem directTrace (τ : ℚ) (w wz A : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A)
    (x z : ℕ → Bool) (s : Model.qs.Basis) (L : ℕ)
    (hs : Live w wz (direct τ wz A) x z s)
    (hl : Low (view w A (direct τ wz A) 0) s L) :
    let H := direct τ wz A
    let u := sf_runB H.prog s
    let v := sf_runB (body w A H) u
    Trace H.prog s u 1 ∧
    Trace (NProg.adj H.prog) v (sf_runB (NProg.adj H.prog) v) 1 ∧
    Trace (program w A H) s (sf_runB (program w A H) s)
      (bodyFactor w A (encY τ wz A z) L x) := by
  intro H u v
  have hr : Realized τ wz A H := (direct_realized τ wz A (by omega)).1
  obtain ⟨run, _, reads, low⟩ := live_forward τ w wz A H hr x z s L hs hl
  have forward : Trace H.prog s u 1 :=
    forwardTrace (qs := Model.qs) (s := s) (directSyntax τ wz A) hr.cl run.computes
  obtain ⟨middle, frame, _⟩ :=
    body_trace w A H (encY τ wz A z) L x u hw hA hr.ports reads low
  have agree : Agree (fun q => q < H.next) v u := by
    intro q hq
    apply frame q
    intro d hd
    rw [low_port w A H 0 d hd, catStart]
    omega
  have undo := (reverseTrace (S := fun q => q < H.next) forward hr.cl hr.bound v agree).1
  refine ⟨forward, undo, ?_⟩
  unfold program
  rw [sf_runB_append, sf_runB_append]
  simpa only [one_mul, mul_one] using (forward.append middle).append undo

#print axioms directTrace

end Shor.VE2.Native.GeneralLeaf.HeapState
