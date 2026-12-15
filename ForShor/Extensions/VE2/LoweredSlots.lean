import ForShor.Extensions.VE2.LoweredWindow

/- Raw positions count AND-adjoint writes, including those under `When`.
   Sites are abstract unitaries. No assumed AND counts or schedule constants. -/
namespace Shor.VE2.Native.RunLayout

variable (R : RunLayout)

def beforeFlag (i : ℕ) : ℕ :=
  (R.lookupP i (R.sched.getD i 0)).numMeas + (R.qftP R.workQ).adj.numMeas +
    (R.qftP R.dcQ).numMeas + (R.qftP R.dcQ).adj.numMeas + R.u3P.numMeas

def beforeErase (i : ℕ) : ℕ := R.beforeFlag i + (R.u4P i).numMeas + (R.qftP R.workQ).numMeas

def beforeBits (i : ℕ) : ℕ := R.beforeErase i + (R.eraseP i (R.sched.getD i 0)).numMeas

def rawStart (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, (R.beforeBits k + R.sched.getD k 0)
def rawFlag (i : ℕ) := R.rawStart i + R.beforeFlag i
def rawErase (i : ℕ) := R.rawStart i + R.beforeErase i
def rawBits (i : ℕ) := R.rawStart i + R.beforeBits i

structure Slots : Prop where
  flag : ∀ i < R.sched.length, R.oFlag i = R.rawFlag i
  erase : ∀ i < R.sched.length, R.oErase i = R.rawErase i
  bit : ∀ i < R.sched.length, ∀ j < R.sched.getD i 0, R.slot (R.offset i + j) = R.rawBits i + j

theorem rawStart_succ (i : ℕ) : R.rawStart (i + 1) = R.rawBits i + R.sched.getD i 0 := by
  rw [rawBits, rawStart, rawStart, Finset.sum_range_succ, Nat.add_assoc]

theorem offset_next {i : ℕ} (hi : i < R.sched.length) :
    R.offset (i + 1) = R.offset i + R.sched.getD i 0 := by
  rw [offset, offset, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem offset_le {i k : ℕ} (hik : i ≤ k) : R.offset i ≤ R.offset k := by
  induction hik with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases h : k < R.sched.length
    · rw [R.offset_next h]
      exact ih.trans (Nat.le_add_right _ _)
    · unfold offset at *
      rw [List.take_of_length_le (by omega : R.sched.length ≤ k)] at ih
      rwa [List.take_of_length_le (by omega : R.sched.length ≤ k + 1)]

private theorem segWrites (a b : ℕ → ℕ → NProg)
    (h : ∀ l c, (a l c).numMeas = (b l c).numMeas) (c : ℕ) (s t : List ℕ) (l : ℕ) :
    (segtree a c s t l).numMeas = (segtree b c s t l).numMeas := by
  induction s generalizing c t l with
  | nil => exact h l c
  | cons q s ih => cases t <;> simp only [segtree, NProg.numMeas_append, ih]

private theorem eraseWrites (a b : Reg) (t : ℕ → ℕ) (oh anc : Reg) (x y : ℕ) :
    (eraseN a b oh anc t x).numMeas = (eraseN a b oh anc t y).numMeas := by
  have h : ∀ l c, (eraseLeaf oh (a.width / 2) x b.width t l c).numMeas =
      (eraseLeaf oh (a.width / 2) y b.width t l c).numMeas := by
    intros
    simp only [eraseLeaf, NProg.numMeas, List.map_map, Function.comp_def, NOp.numMeas]
  unfold eraseN
  cases hiBits a <;> simp only [unaryIter, NProg.numMeas_append, segWrites _ _ h, h]

private theorem guardWrites (p : NProg) (a b : Record → Bool) :
    (NProg.when a p).numMeas = (NProg.when b p).numMeas := by
  simp only [NProg.when, NProg.numMeas, List.map_map, Function.comp_def, NOp.numMeas]

def route (f e s : ℕ → ℕ) : RunLayout := { R with oFlag := f, oErase := e, slot := s }

theorem route_beforeErase (f e s : ℕ → ℕ) (i : ℕ) :
    (R.route f e s).beforeErase i = R.beforeErase i := by
  unfold beforeErase
  have hu : ((R.route f e s).u4P i).numMeas = (R.u4P i).numMeas := by
    unfold u4P u4MeasN
    rw [NProg.numMeas_append, NProg.numMeas_append]
    exact congrArg (_ + ·) (guardWrites _ _ _)
  rw [hu]
  rfl

theorem route_beforeBits (f e s : ℕ → ℕ) (i : ℕ) :
    (R.route f e s).beforeBits i = R.beforeBits i := by
  rw [beforeBits, beforeBits, route_beforeErase]
  exact congrArg (_ + ·) (eraseWrites _ _ _ _ _ _ _)

theorem route_start (f e s : ℕ → ℕ) (i : ℕ) : (R.route f e s).rawStart i = R.rawStart i := by
  simp only [rawStart, route_beforeBits]
  rfl

/-- Shift a logical index past every preceding auxiliary block, including the
    block belonging to its own window. No search over the expanded circuit. -/
def routeBit (t : ℕ) := t + ∑ k ∈ Finset.range R.sched.length,
  if R.offset k ≤ t then R.beforeBits k else 0

theorem routeBit_at {i j : ℕ} (hi : i < R.sched.length) (hj : j < R.sched.getD i 0) :
    R.routeBit (R.offset i + j) = R.rawBits i + j := by
  have he : R.rawStart i = (∑ k ∈ Finset.range i, R.beforeBits k) + R.offset i := by
    clear hj
    rw [rawStart, Finset.sum_add_distrib]
    congr 1
    induction i with
    | zero => simp [offset]
    | succ i ih => rw [Finset.sum_range_succ, R.offset_next (by omega), ih (by omega)]
  unfold routeBit rawBits
  rw [he, ← Finset.sum_filter]
  have hf : (Finset.range R.sched.length).filter (fun k => R.offset k ≤ R.offset i + j) =
      Finset.range (i + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases h : k ≤ i
    · have := R.offset_le h
      omega
    · have hx := R.offset_le (show i + 1 ≤ k by omega)
      rw [R.offset_next hi] at hx
      omega
  rw [hf, Finset.sum_range_succ]
  omega

def routed := R.route R.rawFlag R.rawErase R.routeBit

theorem routed_slots : R.routed.Slots := by
  constructor
  · intro i _
    rw [routed, rawFlag, route_start]
    rfl
  · intro i _
    rw [routed, rawErase, route_start, route_beforeErase]
    rfl
  · intro i hi j hj
    rw [routed, rawBits, route_start, route_beforeBits]
    exact R.routeBit_at hi hj

#print axioms routed_slots
end Shor.VE2.Native.RunLayout
