import ForShor.Extensions.VE2.Windowed.CopyRun
import ForShor.Extensions.VE2.Windowed.GatherLayout

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf.Rec56

theorem gather_live (H : Wired.Heap) (work dcR : Wires) (b out : Model.qs.Basis)
    (h : Inputs H work dcR b) (e : Effect 144 (src work dcR) (dst H) b out) :
    Live 77 77 H (operand b work) (operand b dcR) out := by
  have hm := h.mono
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hj72 : j < 72
    · simpa only [dst, src, operand, if_pos hj72] using e.read j (by omega)
    · rw [operand, if_neg hj72]
      refine (e.frame _ ?_).trans (h.control j hj)
      intro i hi
      simp only [dst, xWire, zWire]
      split <;> omega
  · intro j hj
    by_cases hj72 : j < 72
    · have hidx : ¬ j + 72 < 72 := by omega
      simpa only [dst, src, operand, if_neg hidx, Nat.add_sub_cancel, if_pos hj72]
        using e.read (j + 72) (by omega)
    · rw [operand, if_neg hj72]
      refine (e.frame _ ?_).trans (h.source j hj)
      intro i hi
      simp only [dst, xWire, zWire]
      split <;> omega
  · intro q hlo hhi
    refine (e.frame q ?_).trans (h.clean q hlo hhi)
    intro i hi
    simp only [dst, xWire, zWire]
    split <;> omega
  · intro d hd
    refine (e.frame _ ?_).trans (h.scratch d hd)
    intro i hi
    simp only [dst, xWire, zWire, catStart]
    split <;> omega

theorem gather_ready (H : Wired.Heap) (work dcR : Wires) (b : Model.qs.Basis)
    (h : Inputs H work dcR b) :
    let p := gather H work dcR
    let out := sf_runB p b
    EncodeY.Runs Model.qs p b out ∧
      Live 77 77 H (operand b work) (operand b dcR) out ∧
      Frame 144 (dst H) b out ∧ EncodeY.Runs Model.qs (NProg.adj p) out b := by
  obtain ⟨cl, run, e⟩ := copies_run 144 _ _ b (gather_layout H work dcR b h)
  exact ⟨run, gather_live H work dcR b _ h e, e.frame, EncodeY.inverse_runs Model.qs cl run⟩

#print axioms gather_live
#print axioms gather_ready

end Shor.VE2.Native.GeneralLeaf.Rec56
