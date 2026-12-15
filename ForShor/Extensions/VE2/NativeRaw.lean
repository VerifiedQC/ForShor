import ForShor.Extensions.VE2.NativeTrace
import ForShor.Extensions.VE2.NativeSlots
import ForShor.Extensions.VE2.LoweredWrites

namespace Shor.VE2.Native.Slots
open RunLayout
variable {R : RunLayout} {i : ℕ}

def correction (R : RunLayout) := u4Block R.n R.m R.N R.g R.dc R.work.qubits R.flag
  (R.hp.qubits.take R.wc) ((R.hp.qubits.drop R.wc).take (R.wc-R.n-1))
  ((R.hp.qubits.drop (2*R.wc-R.n-1)).take (3*R.wc-1))
def recovery (R : RunLayout) (i c : ℕ) := fix (R.A c) R.bank (R.hp.take (2^(c/2+1)-2))
  ((R.hp.drop (2^(c/2+1)-2)).take (c-c/2-1)) (R.B i) (R.oErase i)

theorem lookup_count (h : R.Shape) (hi : i < R.sched.length) :
    (R.lookupP i (R.sched.getD i 0)).numMeas = if i < 14 then 1568766 else 1044478 := by
  rw [width_at h hi, lookupP,pure_count (pure_lookupN _ _ _ _ _ _),lookup]
  · simp only [Ahi,Alo,A,width_drop,width_take,h.pool,h.k,W,h.n,width]
    split <;> decide +kernel
  · simp only [Ahi,A,width_drop,width_take,h.pool,h.k,width]; split <;> decide
  · have hp := h.hp
    simp only [Ahi,A,width_drop,width_take,h.pool,h.k,width]; split <;> omega
  · simp only [Alo,A,width_take,h.pool,h.k,h.bank,W,h.n,width]; split <;> decide

theorem fourier (h : R.Shape) :
    (R.qftP R.workQ).numMeas = 60696 ∧ (R.qftP R.workQ).adj.numMeas = 60696 ∧
    (R.qftP R.dcQ).numMeas = 59043 ∧ (R.qftP R.dcQ).adj.numMeas = 59043 := by
  have cat : R.p ≤ R.cat.qubits.reverse.length := by
    rw [h.p,List.length_reverse,← Reg.width,h.cat]; decide
  have pair (l : List ℕ) : (R.qftP l).numMeas = qcount l.length 31 ∧
      (R.qftP l).adj.numMeas = qcount l.length 31 := by
    rw [qftP,pure_count (pure_qftN ..).1,pure_count (pure_qftN ..).2,← h.p]
    exact qft _ _ _ _ (by rw [h.p]; decide) cat
  have a := pair R.workQ
  have b := pair R.dcQ
  rw [workQ,List.length_reverse,← Reg.width,h.work,qcounts.1] at a
  rw [dcQ,List.length_reverse,dc,List.length_append,List.length_singleton,← Reg.width,h.data,qcounts.2] at b
  exact ⟨a.1,a.2,b⟩

theorem u3_count (h : R.Shape) : R.u3P.numMeas = 4097 := by
  have len : R.dc.length = R.n + 1 := by rw [dc,List.length_append,← Reg.width,h.data,h.n]; rfl
  rw [u3P,pure_count (pure_u3N _ _ _ _ _),u3 _ _ _ _ _ len, h.n]
  have bound : R.N < 2^R.n := h.N.symm ▸ h.n.symm ▸ ifN_bits.2
  rw [len]; exact lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem correction_count (h : R.Shape) : (correction R).numMeas = 1437149 := by
  have hw : R.wc = 2064 := by rw [wc,h.n,h.m,h.N,h.g,u4Wc_fixture]
  have len : (R.hp.qubits.take R.wc).length = 2064 := by
    rw [List.length_take,hw,← Reg.width]; have := h.hp; omega
  rw [correction,pure_count (pure_u4Block _ _ _ _ _ _ _ _ _ _),u4Block,cnt_append,cnt_append]
  have e := body R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
    ((R.hp.qubits.drop R.wc).take (R.wc-R.n-1)) ((R.hp.qubits.drop (2*R.wc-R.n-1)).take (3*R.wc-1))
    (by intro r hr; rw [len]; rw [h.n,h.m,h.N,h.g] at hr; exact (u4Rows_fixture r hr).2)
    (by rw [len,← wc,hw]) (by rw [← wc,hw]; decide)
  conv_rhs at e => rw [h.n,h.m,h.N,h.g,u4T_fixture,TCount.u4NativeT]
  simp only [cnt_cons,cnt_nil,NOp.nAdj]; omega

theorem guarded_count (h : R.Shape) (f : Record → Bool) :
    (wires (NProg.when f (correction R)).toX).length = 1437149 := by
  rw [when_wires,wire_count,correction_count h]

theorem u4_wires (R : RunLayout) (i : ℕ) :
    wires (R.u4P i).toX = [R.flag] ++ wires (correction R).toX := by
  rw [u4P,u4MeasN_eq,append,when_wires]; rfl

theorem u4_count (h : R.Shape) (i : ℕ) : (R.u4P i).numMeas = 1437150 := by
  rw [← wire_count,u4_wires,List.length_append,List.length_singleton,wire_count,correction_count h]

theorem recovery_count (h : R.Shape) (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    (recovery R i c).numMeas = after i ∧ cnt NOp.nAdj (recovery R i c) = after i ∧
    eraseAndSlots (R.A c).width = after i := by
  dsimp only
  have hp := h.hp
  have hw : (R.A (R.sched.getD i 0)).width = width i := by
    rw [A,width_take,h.pool,width_at h hi]; unfold width; split <;> decide
  have e : eraseAndSlots (R.A (R.sched.getD i 0)).width = after i := by
    rw [hw]; unfold width after; split <;> decide
  refine ⟨?_,?_,e⟩
  all_goals
    rw [recovery,← e]
    first | apply (fix_count _ _ _ _ _ _ ?_ ?_).1 | apply (fix_count _ _ _ _ _ _ ?_ ?_).2
    all_goals rw [hw]; simp only [width_take,width_drop,width_at h hi,width]; split_ifs <;> omega

theorem erase_stream (R : RunLayout) (i c : ℕ) :
    wires (R.eraseP i c).toX = R.bank.qubits ++ wires (recovery R i c).toX := erase_wires ..

theorem erase_count (h : R.Shape) (hi : i < R.sched.length) :
    (R.eraseP i (R.sched.getD i 0)).numMeas = 524288 + after i := by
  rw [← wire_count,erase_stream,List.length_append,wire_count,(recovery_count h hi).1,← Reg.width,h.bank]; rfl

theorem pre_count (h : R.Shape) (hi : i < R.sched.length) : R.beforeFlag i = before i := by
  obtain ⟨_,a,b,c⟩ := fourier h
  rw [beforeFlag,lookup_count h hi,a,b,c,u3_count h]; unfold before; split <;> rfl

theorem raw_start (h : R.Shape) (hi : i ≤ R.sched.length) : R.rawStart i = start i := by
  induction i with
  | zero => simp [rawStart,start]
  | succ i ih =>
    rw [rawStart_succ,rawBits,ih (by omega),beforeBits,beforeErase,pre_count h hi,u4_count h,
      (fourier h).1,erase_count h hi,width_at h hi,next,read,erase,flag]
    omega

theorem raw (h : R.Shape) (hi : i < R.sched.length) :
    R.rawFlag i = flag i ∧ R.rawErase i = erase i ∧ R.rawBits i = read i := by
  simp only [rawFlag,rawErase,rawBits,raw_start h hi.le,beforeBits,beforeErase,pre_count h hi,
    u4_count h,(fourier h).1,erase_count h hi,read,erase,flag,true_and]
  constructor <;> omega

theorem route_iff (h : R.Shape) : R.Slots ↔ Routed R := by
  constructor
  · intro s
    refine ⟨fun i hi => (s.flag i hi).trans (raw h hi).1,
      fun i hi => (s.erase i hi).trans (raw h hi).2.1,fun t ht => ?_⟩
    have locate : ∀ m, t < offset m → ∃ i < m, ∃ j < width i, t = offset i+j := by
      intro m
      induction m with
      | zero => simp [offset]
      | succ m ih =>
        rw [next_offset]; intro he
        by_cases e : t < offset m
        · obtain ⟨i,hi,j,hj,eq⟩ := ih e; exact ⟨i,by omega,j,hj,eq⟩
        · exact ⟨m,by omega,t-offset m,by omega,by omega⟩
    obtain ⟨i,hi,j,hj,rfl⟩ := locate _ ht
    rw [bit_at hj,← offset_at h hi.le,s.bit i hi j (by rwa [width_at h hi]),(raw h hi).2.2]
  · intro s
    refine ⟨fun i hi => (s.oFlag i hi).trans (raw h hi).1.symm,
      fun i hi => (s.oErase i hi).trans (raw h hi).2.1.symm,fun i hi j hj => ?_⟩
    rw [width_at h hi] at hj
    rw [offset_at h hi.le,s.slot _ (in_range hi hj),bit_at hj,(raw h hi).2.2]
end Shor.VE2.Native.Slots
