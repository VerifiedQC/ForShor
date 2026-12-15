/- VE-2 §9. Structural interface to the native schedule. No claim about native
branch equivalence: raw native records include AND-adjoint measurements. -/
import ForShor.Extensions.VE2.RunX
import ForShor.Extensions.VE2.LoweredDag
import ForShor.Extensions.VE2.LoweredWindow

namespace Shor.VE2.Run

open Native

variable {η : ℝ} (S : ℕ → Setup η) (R : RunLayout)

/-- Wires needed for the outer skeleton only. Arithmetic, sites, tables and
native-internal outcomes are separate obligations for the component bridge. -/
structure Aligned : Prop where
  fit : ∀ i < R.sched.length, R.sched.getD i 0 ≤ R.pool.width
  addr_eq : ∀ i < R.sched.length, addr S i = R.A (R.sched.getD i 0)
  work_eq : ∀ i < R.sched.length, (S i).w.env.work.active = R.work
  flag_eq : ∀ i < R.sched.length, (S i).w.flag = R.flag
  bank_eq : ∀ i < R.sched.length, bank S i = R.bank

variable {S R} (h : Aligned S R) {i t : ℕ}
include h

theorem width_eq (hi : i < R.sched.length) : (addr S i).width = R.sched.getD i 0 := by
  rw [h.addr_eq i hi]
  exact (List.length_take_of_le (h.fit i hi))

theorem offset_eq (hi : i ≤ R.sched.length) : offset S i = R.offset i := by
  induction i with
  | zero => simp [offset, W1.windowOffset, RunLayout.offset]
  | succ i ih =>
    rw [offset_succ, ih (by omega), width_eq h hi, RunLayout.offset, RunLayout.offset,
      List.take_succ_eq_append_getElem hi]
    simp [List.getD_eq_getElem?_getD, show i < R.sched.length from hi]

theorem flag_eq (hi : i ≤ R.sched.length) :
    flag S i = R.offset i + i * (1 + R.bank.width) := by
  have hb : ∀ u ∈ Finset.range i, 1 + (bank S u).width = 1 + R.bank.width := by
    intro u hu
    rw [h.bank_eq u (lt_of_lt_of_le (Finset.mem_range.mp hu) hi)]
  unfold flag Readout.flagSlot
  rw [← offset, offset_eq h hi, Finset.sum_congr rfl hb]
  simp

theorem slot_eq (hi : i < R.sched.length) (ht : t < R.sched.getD i 0) :
    pos S R.sched.length (R.offset i + t) = R.offset i + (i + 1) * (1 + R.bank.width) + t := by
  rw [← offset_eq h hi.le, pos_at S hi (by rwa [width_eq h hi]), erase,
    flag_eq h hi.le, h.bank_eq i hi, offset_eq h hi.le, Nat.add_mul, one_mul]
  omega

omit h in
/-- The native and measured lists select the same index, not the reversed schedule. -/
theorem window_at (S : ℕ → Setup η) (hi : i < R.sched.length) (ideal : Bool) :
    R.run.windows[i]? = some (R.window i) ∧
    (body S R.sched.length ideal)[i]? = some (round S R.sched.length ideal i) := by
  simp [RunLayout.run, body, hi]

theorem window_wires (hi : i < R.sched.length) :
    (R.window i).pre = ((addr S i).qubits ++ (S i).w.env.work.active.qubits).map NOp.h ∧
    (R.window i).post = (S i).w.env.work.active.qubits.map NOp.h ∧
    (R.window i).readout = R.readoutP (addr S i).width (offset S i) ∧
    (S i).w.GH = H_reg R.work := by
  rw [width_eq h hi, offset_eq h hi.le, h.addr_eq i hi, W1.Setup.GH, h.work_eq i hi]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wire_eq (hi : i < R.sched.length) (ht : t < R.sched.getD i 0) :
    let c := R.sched.getD i 0
    c - 1 - t < (R.A c).width ∧
    wire S i t = W1.Lookup.qAt (R.A c) (c - 1 - t) := by
  dsimp only
  rw [wire, width_eq h hi, ← h.addr_eq i hi, width_eq h hi]
  exact ⟨by omega, rfl⟩

/-- Compact trace in native wire names, for both bodies. -/
theorem window_trace (hi : i < R.sched.length) (ideal : Bool) :
    let c := R.sched.getD i 0
    writes (round S R.sched.length ideal i) = R.flag :: (R.bank.qubits ++
      (List.range c).map fun t => W1.Lookup.qAt (R.A c) (c - 1 - t)) := by
  rw [writes_round, h.flag_eq i hi, h.bank_eq i hi, width_eq h hi]
  unfold wire
  rw [width_eq h hi, h.addr_eq i hi]

/-- The readout count is the sum of the *actual* bit lists' measurement counts. -/
def readouts (S : ℕ → Setup η) (M : ℕ) (look : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, (Readout.readout (addr S) (bank S) M look i).numMeas

theorem selected31 (hs : R.Shape) (look : ℕ → ℕ) (L : LowGate) (ideal : Bool) :
    readouts S R.sched.length look = 4096 ∧
    (frame L (body S R.sched.length ideal)).numMeas = 82317469 := by
  have ho : R.offset R.sched.length = 4096 := by
    rw [RunLayout.offset, List.take_length, hs.sched]
    decide +kernel
  constructor
  · simp only [readouts, Readout.readout, Readout.numMeas_windowBitsAt]
    exact (offset_eq h le_rfl).trans ho
  · rw [count_frame, flag_eq h le_rfl, ho, hs.bank, hs.sched]
    decide +kernel

omit h in
/-- `readoutP` enumerates exactly the logical indices of `ffAngleAt pos 25`,
oldest first. Its negative rotation word for `u` has index `j - u + 1`. -/
theorem distances (u j : ℕ) :
    u ∈ Finset.Ico (j - 25) j ↔
      ∃ d < min 25 j, u = j - (d + 1) ∧ d + 2 = j - u + 1 := by
  rw [Finset.mem_Ico]
  constructor
  · intro hu
    exact ⟨j - u - 1, by omega, by omega, by omega⟩
  · rintro ⟨d, hd, rfl, _⟩
    omega

omit h

/-! ### Raw-record mismatch witness

The very first native select already emits more outcomes than the whole first
compact window. Count its AND-adjoints without expanding the fixture table. -/

private theorem tree_count (L : Reg) (T : ℕ → ℕ) (sel anc : List ℕ) (ctl l : ℕ)
    (ha : sel.length ≤ anc.length) :
    NProg.numMeas (segtree (fanout L T) ctl sel anc l) = 2 ^ sel.length - 1 := by
  induction sel generalizing anc ctl l with
  | nil => simp [segtree, fanout, NProg.numMeas, Function.comp_def, NOp.numMeas]
  | cons q sel ih =>
    cases anc with
    | nil => simp at ha
    | cons a anc =>
      have le : sel.length ≤ anc.length := Nat.le_of_succ_le_succ ha
      simp only [segtree, NProg.numMeas_append, ih anc a _ le, List.length_cons, pow_succ]
      have hz : 1 ≤ 2 ^ sel.length := Nat.one_le_two_pow
      simp only [NProg.numMeas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NOp.numMeas]
      omega

private theorem select_count (L : Reg) (T : ℕ → ℕ) (sel anc : List ℕ)
    (hw : sel.length = 20) (ha : anc.length = 19) :
    NProg.numMeas (unaryIter (fanout L T) sel anc) = 1048574 := by
  cases sel with
  | nil => simp at hw
  | cons q sel =>
    have e : sel.length = 19 := Nat.succ.inj hw
    have le : sel.length ≤ anc.length := by omega
    have hx : NProg.numMeas [NOp.x q] = 0 := rfl
    simp only [unaryIter, NProg.numMeas_append, tree_count L T sel anc _ _ le, hx, e]
    decide +kernel

/-- Exact number of raw measurements in the select prefix of lookup #0,
before even the swap network. The compact first flag occupies slot zero. -/
theorem first_select (hs : R.Shape) :
    let c := R.sched.getD 0 0
    let anc := R.hp.take (c - R.k - 1)
    NProg.numMeas (selectN (R.Ahi c) R.bank anc (2 ^ (R.Alo c).width) R.W (R.T 0)) = 1048574 := by
  dsimp only
  rw [selectN]
  apply select_count
  · have hp := hs.pool
    change R.pool.qubits.length = 27 at hp
    simp only [RunLayout.Ahi, RunLayout.A, Reg.drop, Reg.take, List.length_reverse,
      List.length_drop, List.length_take, hp, hs.k, hs.sched]
    rfl
  · have hp := hs.hp
    change 16395 ≤ R.hp.qubits.length at hp
    rw [Reg.take, List.length_take, hs.k, hs.sched]
    change min 19 R.hp.qubits.length = 19
    omega

end Shor.VE2.Run
