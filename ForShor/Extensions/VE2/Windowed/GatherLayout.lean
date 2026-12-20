import ForShor.Extensions.VE2.Windowed.GatherDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf.Rec56

theorem gather_layout (H : Wired.Heap) (work dcR : Wires) (b : Model.qs.Basis)
    (h : Inputs H work dcR b) : Layout 144 (src work dcR) (dst H) b := by
  have hmono := h.mono
  constructor
  · intro i hi j hj heq
    unfold dst xWire zWire at heq
    split_ifs at heq <;> omega
  · intro i hi j hj heq
    have hout := h.outside i hi
    unfold catStart at hout
    unfold dst xWire zWire at heq
    split_ifs at heq <;> omega
  · intro i hi
    unfold dst
    split
    · exact h.control i (by omega)
    · exact h.source (i - 72) (by omega)

#print axioms gather_layout

end Shor.VE2.Native.GeneralLeaf.Rec56
