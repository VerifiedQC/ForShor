import ForShor.Extensions.VE2.NativeRaw
import ForShor.Extensions.VE2.NativeProject
import ForShor.Extensions.VE2.LoweredJoin

namespace Shor.VE2.Native.Slots
variable {R : RunLayout} {η : ℝ} {S : ℕ → Setup η} {i : ℕ}

theorem writes_eq (g : MLowGateX) : wires g = RunLayout.writes g := by
  induction g <;> simp_all [wires,RunLayout.writes]

def first (R : RunLayout) (i : ℕ) :=
  wires (R.lookupP i (R.sched.getD i 0)).toX ++ wires (R.qftP R.workQ).adj.toX ++
  wires (R.qftP R.dcQ).toX ++ wires (R.qftP R.dcQ).adj.toX ++ wires R.u3P.toX
def second (R : RunLayout) := wires (correction R).toX ++ wires (R.qftP R.workQ).toX

theorem first_length (h : R.Shape) (hi : i < R.sched.length) : (first R i).length = before i := by
  simp only [first,List.length_append,wire_count]
  exact pre_count h hi
theorem second_length (h : R.Shape) : (second R).length = 1497845 := by
  rw [second,List.length_append,wire_count,wire_count,correction_count h,(fourier h).1]

theorem h_empty (l : List ℕ) : wires (NProg.toX (l.map NOp.h)) = [] := by
  induction l <;> simp_all [NProg.toX,NOp.toX,wires]

theorem fold (gs : List MLowGateX) :
    wires (gs.foldr MLowGateX.seq (.unitary LowGate.id)) = gs.flatMap wires := by
  induction gs <;> simp_all [wires]

theorem body_wires (R : RunLayout) (i : ℕ) :
    wires (R.window i).bodyX = first R i ++ [R.flag] ++ second R ++ R.bank.qubits ++
      wires (recovery R i (R.sched.getD i 0)).toX := by
  simp only [RunLayout.window,NWindow.bodyX,wires,h_empty,fold,RunLayout.comps,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,NComp.toX,List.nil_append,List.append_nil,u4_wires,erase_stream,
    first,second,List.append_assoc]

theorem window_trace (h : R.Shape) (a : Run.Aligned S R) (hi : i < R.sched.length) :
    Trace (wires (R.window i).toX) (block i) (Run.writes (Run.round S R.sched.length false i)) := by
  let c := R.sched.getD i 0
  let l := (List.range c).map (fun j => W1.Lookup.qAt (R.A c) (c-1-j))
  have er : (wires (recovery R i c).toX).length = after i := by rw [wire_count]; exact (recovery_count h hi).1
  have bank := Trace.keepAll R.bank.qubits
  rw [← Reg.width,h.bank,show 2^7*4096 = 524288 by decide] at bank
  have bits := Trace.keepAll l
  have len : l.length = width i := by rw [List.length_map,List.length_range]; exact width_at h hi
  rw [len] at bits
  have w : wires (R.window i).readout.toX = l := readout_wires R c (R.offset i) (List.range c)
  rw [NWindow.toX,wires,body_wires,w,Run.window_trace a hi]
  have e := (((((Trace.aux (first_length h hi)).join (.keep R.flag .nil)).join
    (Trace.aux (second_length h))).join bank).join (Trace.aux er)).join bits
  simp only [List.nil_append,List.append_nil,List.cons_append] at e
  exact e

theorem prep_empty (R : RunLayout) : wires R.prepP.toX = [] ∧ wires R.prepP.adj.toX = [] := by
  constructor <;> apply List.eq_nil_of_length_eq_zero <;> rw [wire_count]
  · change cnt NOp.numMeas R.prepP = 0
    simp [RunLayout.prepP,cnt_flatMap,NOp.numMeas]
  · change cnt NOp.numMeas R.prepP.adj = 0
    rw [cnt_adj]; simp [RunLayout.prepP,cnt_flatMap,NOp.adjOp,NOp.numMeas]

theorem run_trace (h : R.Shape) (a : Run.Aligned S R) (L : LowGate) :
    Trace (RunLayout.writes R.run.toX) (pattern R.sched.length)
      (Run.writes (Run.runX S R.sched.length L)) := by
  rw [← writes_eq]
  simp only [RunLayout.run,NRun.toX,wires,(prep_empty R).1,(prep_empty R).2,List.nil_append,List.append_nil,
    fold,List.map_map,List.flatMap_map,Function.comp_def,Run.runX,Run.frame,lowX,Run.writes,Run.writes_chain,
    Run.actualBody,Run.body,pattern]
  generalize hl : List.range R.sched.length = l
  have all : ∀ i ∈ l, i < R.sched.length := by rw [← hl]; exact fun i => List.mem_range.mp
  clear hl
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    simp only [List.flatMap_cons]
    exact (window_trace h a (all i (by simp))).join (ih (fun j hj => all j (by simp [hj])))

theorem physical_count (h : R.Shape) : (wires R.run.toX).length = 520200563 := by
  simp only [RunLayout.run,NRun.toX,wires,(prep_empty R).1,(prep_empty R).2,List.nil_append,List.append_nil,
    fold,List.map_map,List.flatMap_map,Function.comp_def]
  simp only [writes_eq]
  rw [RunLayout.prefix_length,raw_start h le_rfl,h.sched,sched31_length]
  rfl

theorem selected31 (h : R.Linked S) (L : LowGate) :
    let w := RunLayout.writes R.run.toX
    let m := Run.writes (Run.runX S R.sched.length L)
    Trace w (pattern 157) m ∧ w.length = 520200563 ∧ m.length = 82317469 ∧
    w.length - m.length = 437883094 := by
  dsimp only
  have tr := run_trace h.shape h.aligned L
  have eq : R.sched.length = 157 := by rw [h.shape.sched,sched31_length]
  rw [eq] at tr ⊢
  refine ⟨tr,?_,?_,?_⟩
  all_goals simp only [tr.lengths.1,tr.lengths.2,(pattern_size 157).1,(pattern_size 157).2]; rfl

theorem eval_length {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (g : MLowGateX) {ψ : MState qs} {k : ℕ} (h : ∀ r : Record, r.length ≠ k → ψ r = 0) :
    ∀ r : Record, r.length ≠ k + (wires g).length → g.eval ψ r = 0 := by
  induction g generalizing ψ k with
  | seq a b ih jh =>
    intro r hr; exact jh (ih h) r (by simpa [wires,Nat.add_assoc] using hr)
  | measureReset q =>
    intro r hr
    simp only [wires,List.length_singleton] at hr
    simp only [MLowGateX.eval]; split
    · rfl
    · rename_i hn
      have hp : 0 < r.length := List.length_pos_of_ne_nil hn
      rw [h r.dropLast (by rw [List.length_dropLast]; omega),measureResetBranchL_zero]
  | _ =>
    intro r hr
    simp only [MLowGateX.eval,h r (by simpa [wires] using hr),MGate.lowGate_evalL_zero_state]

theorem initial_support {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (h : R.Shape) (ψ : qs.State) (x : Record) (hx : x.length ≠ 520200563) :
    R.run.toX.eval (MState.init ψ) x = 0 := by
  apply eval_length _ (k := 0) _ x (by simpa [physical_count h] using hx)
  intro r hr
  cases r with
  | nil => contradiction
  | cons => rfl

end Shor.VE2.Native.Slots
