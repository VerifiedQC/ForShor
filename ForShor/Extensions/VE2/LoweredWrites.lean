import ForShor.Extensions.VE2.LoweredSlots

/-! Check raw offsets against the actual measurement nodes of `R.run.toX`. -/
namespace Shor.VE2.Native.RunLayout

def writes : MLowGateX → List ℕ
  | .measureReset q => [q]
  | .seq a b => writes a ++ writes b
  | _ => []

private theorem guarded (f : Record → Bool) (p : MLowGateX) : writes (guard f p) = writes p := by
  induction p <;> simp_all [guard, writes]

private theorem single (o : NOp) : (writes o.toX).length = o.numMeas := by
  induction o <;> simp_all [NOp.toX, writes, guarded, NOp.numMeas]

theorem progWrites (p : NProg) : (writes p.toX).length = p.numMeas := by
  induction p with
  | nil => rfl
  | cons o p ih => simp only [NProg.toX, writes, List.length_append, single, ih, NProg.numMeas,
      List.map_cons, List.sum_cons]

private theorem appendWrites (p q : NProg) : writes (NProg.toX (p ++ q)) = writes p.toX ++ writes q.toX := by
  induction p <;> simp_all [NProg.toX, writes]

private theorem hWrites (l : List ℕ) : writes (NProg.toX (l.map NOp.h)) = [] := by
  induction l <;> simp_all [NProg.toX, NOp.toX, writes]

private theorem mWrites (l : List ℕ) : writes (NProg.toX (l.map NOp.meas)) = l := by
  induction l <;> simp_all [NProg.toX, NOp.toX, writes]

private theorem foldWrites (l : List MLowGateX) :
    writes (l.foldr MLowGateX.seq (.unitary LowGate.id)) = l.flatMap writes := by
  induction l <;> simp_all [writes]

variable (R : RunLayout)

private theorem noPrep (l : List ℕ) : writes (NProg.toX (l.flatMap fun i =>
    [NOp.h (W1.Lookup.qAt R.cat i), NOp.rot (W1.Lookup.qAt R.cat i) (R.cat.width - i) true])) = [] := by
  induction l <;> simp_all [NProg.toX, NOp.toX, writes]

def readWire (c j : ℕ) := W1.Lookup.qAt (R.A c) (c - 1 - j)

private theorem readWrites (c P : ℕ) : writes (R.readoutP c P).toX = (List.range c).map (R.readWire c) := by
  have ff (l : List ℕ) (q t : ℕ) : writes (NProg.toX (l.map fun d =>
      NOp.ffrot (fun r => r.getD (R.slot (t - (d + 1))) false) q (d + 2) true)) = [] := by
    induction l <;> simp_all [NProg.toX, NOp.toX, writes]
  unfold readoutP
  generalize List.range c = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, appendWrites, ih, appendWrites, ff]
    rfl

theorem body_length (i : ℕ) : (writes (R.window i).bodyX).length = R.beforeBits i := by
  simp only [window, NWindow.bodyX, writes, hWrites, foldWrites, comps, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, NComp.toX, List.length_append, List.length_nil, progWrites,
    beforeBits, beforeErase, beforeFlag, zero_add, add_zero, add_assoc]

theorem window_length (i : ℕ) :
    (writes (R.window i).toX).length = R.beforeBits i + R.sched.getD i 0 := by
  rw [NWindow.toX, writes, List.length_append, body_length]
  simp only [window, readWrites, List.length_map, List.length_range]

theorem prefix_length (i : ℕ) :
    ((List.range i).flatMap fun k => writes (R.window k).toX).length = R.rawStart i := by
  induction i with
  | zero => simp [rawStart]
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, rawStart_succ]
    simp [rawBits, window_length, add_assoc]

theorem from_start {i : ℕ} (hi : i < R.sched.length) :
    ∃ tail, (writes R.run.toX).drop (R.rawStart i) = writes (R.window i).toX ++ tail := by
  let f := fun k => writes (R.window k).toX
  have e : List.range R.sched.length = List.range i ++ i :: (List.range R.sched.length).drop (i+1) := by
    calc
      _ = (List.range R.sched.length).take (i+1) ++ (List.range R.sched.length).drop (i+1) :=
        (List.take_append_drop ..).symm
      _ = _ := by rw [List.take_range, min_eq_left hi, List.range_succ, List.append_assoc]; rfl
  refine ⟨((List.range R.sched.length).drop (i+1)).flatMap f ++ writes R.run.unprep.toX, ?_⟩
  simp only [run, NRun.toX, writes, prepP, noPrep, List.nil_append, foldWrites, List.map_map,
    List.flatMap_map, Function.comp_def]
  conv_lhs => rw [e, List.flatMap_append, List.flatMap_cons, List.append_assoc, ← prefix_length]
  simp [f]

theorem from_bits {i : ℕ} (hi : i < R.sched.length) :
    ∃ tail, (writes R.run.toX).drop (R.rawBits i) =
      (List.range (R.sched.getD i 0)).map (R.readWire (R.sched.getD i 0)) ++ tail := by
  obtain ⟨tail, h⟩ := R.from_start hi
  refine ⟨tail, ?_⟩
  rw [rawBits, ← List.drop_drop, h, NWindow.toX, writes, List.append_assoc, ← body_length]
  simp only [List.drop_left, window, readWrites]

theorem Slots.readout {R : RunLayout} (h : R.Slots) {i j : ℕ} (hi : i < R.sched.length)
    (hj : j < R.sched.getD i 0) :
    (writes R.run.toX)[R.slot (R.offset i + j)]? = some (R.readWire (R.sched.getD i 0) j) := by
  obtain ⟨tail, ht⟩ := R.from_bits hi
  rw [h.bit i hi j hj, ← List.getElem?_drop, ht, List.getElem?_append_left (by simpa using hj)]
  rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_map, List.getElem_range]

private theorem at_component {i : ℕ} (hi : i < R.sched.length) (k : ℕ) (p : NProg)
    (he : (R.window i).comps[k]? = some (.native p R.iface)) :
    ∃ tail, (writes R.run.toX).drop (R.rawStart i +
        (((R.window i).comps.take k).flatMap fun a => writes a.toX).length) = writes p.toX ++ tail := by
  obtain ⟨tail, h⟩ := R.from_start hi
  rw [NWindow.toX, writes, NWindow.bodyX, writes, writes, foldWrites, List.flatMap_map,
      show writes (R.window i).pre.toX = [] from hWrites _, List.nil_append] at h
  obtain ⟨hk, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc := List.take_append_drop (k + 1) (R.window i).comps
  rw [List.take_succ_eq_append_getElem hk, he', List.append_assoc] at hc
  rw [← hc, List.flatMap_append, List.singleton_append, List.flatMap_cons] at h
  rw [← List.drop_drop, h]
  simp only [List.append_assoc, List.drop_left, NComp.toX]
  exact ⟨_, rfl⟩

theorem Slots.flag_write {R : RunLayout} (h : R.Slots) {i : ℕ} (hi : i < R.sched.length) :
    (writes R.run.toX)[R.oFlag i]? = some R.flag := by
  obtain ⟨tail, ht⟩ := R.at_component hi 7 (R.u4P i) rfl
  have he : (((R.window i).comps.take 7).flatMap fun a => writes a.toX).length = R.beforeFlag i := by
    simp only [window, comps, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil,
      NComp.toX, writes, List.length_append, List.length_nil, progWrites,
      beforeFlag, zero_add, add_zero, add_assoc]
  rw [he, u4P, u4MeasN, appendWrites] at ht
  rw [h.flag i hi, rawFlag, ← Nat.add_zero (R.rawStart i + R.beforeFlag i), ← List.getElem?_drop, ht]
  rfl

theorem Slots.bank_writes {R : RunLayout} (h : R.Slots) {i : ℕ} (hi : i < R.sched.length) :
    ((writes R.run.toX).drop (R.oErase i)).take R.bank.width = R.bank.qubits := by
  obtain ⟨tail, ht⟩ := R.at_component hi 10 (R.eraseP i (R.sched.getD i 0)) rfl
  have he : (((R.window i).comps.take 10).flatMap fun a => writes a.toX).length = R.beforeErase i := by
    simp only [window, comps, List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil,
      NComp.toX, writes, List.length_append, List.length_nil, progWrites,
      beforeErase, beforeFlag, zero_add, add_zero, add_assoc]
  rw [he, eraseP, eraseN] at ht
  simp only [appendWrites, hWrites, mWrites, List.nil_append, List.append_assoc] at ht
  rw [h.erase i hi, rawErase, ht]
  exact List.take_left

#print axioms Slots.readout
#print axioms Slots.flag_write
#print axioms Slots.bank_writes
end Shor.VE2.Native.RunLayout
