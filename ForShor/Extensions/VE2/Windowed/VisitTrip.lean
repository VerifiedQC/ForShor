import ForShor.Extensions.VE2.Windowed.VisitStep

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf ChunkProgram

variable (source : Source) (τ : ℚ) (wz A n δ bound : ℕ)

private theorem runs_suffix {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {p q : NProg} {x y z : qs.Basis}
    (prefixRun : EncodeY.Runs qs p x y) (whole : EncodeY.Runs qs (p ++ q) x z) :
    EncodeY.Runs qs q y z := by
  obtain ⟨ket, adjoints, computes⟩ := whole
  rw [sf_coh_append, prefixRun.ket] at ket
  rw [sf_andOK_append, prefixRun.ket] at adjoints
  rw [Forward.coh_append, prefixRun.ket] at computes
  exact ⟨ket, adjoints.2, computes.2⟩

theorem trip (bs : List Block) (h : Good source wz A n δ bound bs)
    (t : Model.qs.Basis) (ready : Ready source A t bs) :
    EncodeY.Runs Model.qs (Q source τ wz A bs ++ U source τ wz A bs) t t := by
  induction bs generalizing t with
  | nil =>
    change EncodeY.Runs Model.qs [] t t
    refine ⟨?_, trivial, trivial⟩
    rw [NProg.coh, LowerGateClass.evalL_id]
  | cons b bs ih =>
    rw [Good] at h
    rw [Ready] at ready
    obtain ⟨hb, sep, goodTail⟩ := h
    obtain ⟨zero, readyTail⟩ := ready
    obtain ⟨y, forward, _, frame⟩ := visit_run source τ wz A n δ bound b hb t zero
    have pair : EncodeY.Runs Model.qs
        (visit source τ wz A b b.fwd ++ visit source τ wz A b b.rev) t t := by
      apply requery_cancel (zWire wz b.first) (b.rest.map (zWire wz)) b.fwd b.rev
        (R source A b) (table τ wz A b.B) hb.forward.distinct hb.forward.enough
        hb.reverse.distinct hb.reverse.enough t
      · intro i hi
        exact zero i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hi))))
      · intro i hi
        exact zero i (List.mem_append.mpr (.inr hi))
    have back := runs_suffix forward pair
    have middle := ih goodTail y (ready_tail source A b bs sep t y readyTail frame)
    rw [Q, U]
    simpa only [List.append_assoc] using
      EncodeY.Runs.append forward (EncodeY.Runs.append middle back)

end Shor.VE2.Native.Visit
