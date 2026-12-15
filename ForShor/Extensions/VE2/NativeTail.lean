import ForShor.Extensions.VE2.NativeRaw
import ForShor.Extensions.VE2.NativeProject
import ForShor.Extensions.VE2.LoweredWinSim

namespace Shor.VE2.Native.Slots
variable {R : RunLayout} {i : ℕ}

theorem tail_eq (h : R.Shape) (hi : i < R.sched.length) :
    pattern i ++ winTail R i = back i := by
  have hc : R.u4B.numMeas = 1437149 := correction_count h
  have hjoin : R.u4B.numMeas + (R.qftP R.workQ).numMeas = 1497845 := by rw [hc,(fourier h).1]
  have b : R.bank.width = 524288 := h.bank
  have he := (recovery_count h hi).2.2
  have hp := pre_count h hi
  unfold RunLayout.beforeFlag at hp
  unfold RunLayout.u4B at hjoin
  unfold winTail back middle front
  dsimp only
  rw [← hp,← hjoin,he,b]
  simp only [List.replicate_add,List.append_assoc]

theorem sim_step (h : R.Shape) (hi : i < R.sched.length) :
    pattern i ++ winTail R i ++ List.replicate (R.sched.getD i 0) false = pattern (i+1) := by
  rw [tail_eq h hi,width_at h hi,pattern_succ]
  simp only [back,middle,front,block,List.append_assoc]

theorem win_offsets (h : R.Shape) (s : R.Slots) (hi : i < R.sched.length) :
    R.oFlag i = 0 + (pattern i).length + R.beforeFlag i ∧
    R.oErase i = 0 + (pattern i).length + (R.beforeFlag i + 1 + R.u4B.numMeas +
      (R.qftP R.workQ).numMeas) := by
  have hc : R.u4B.numMeas = 1437149 := correction_count h
  rw [s.flag i hi,s.erase i hi,(raw h hi).1,(raw h hi).2.1,(pattern_size i).1,pre_count h hi,
    hc,(fourier h).1,erase,flag]
  constructor <;> omega

#print axioms tail_eq
#print axioms sim_step
#print axioms win_offsets
end Shor.VE2.Native.Slots
