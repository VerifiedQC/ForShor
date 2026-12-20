import ForShor.Extensions.VE2.WireGate

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis} {n : ℕ}

private theorem plan_bounds (wire : ℕ → ℕ) (τ : ℚ) (wz A : ℕ) (ha : 1 ≤ A)
    (hw : ∀ j < wz, wire j < n) :
    ∀ e ∈ plan wire τ wz A, e.1 < n ∧ e.2.1 < A := by
  intro e he
  unfold plan at he
  obtain ⟨j, hj, hrow⟩ := List.mem_flatMap.mp he
  have src := hw j (List.mem_range.mp hj)
  rcases List.mem_append.mp hrow with hp | hn
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact ⟨src, HeapCopies.positions_lt τ wz A j 1 ha d hd⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact ⟨src, HeapCopies.positions_lt τ wz A j (-1) ha d hd⟩

def selected (bits : ℕ → Bool) (i : ℕ) (e : Entry) : List Bool :=
  if e.2.1 = i then [bits e.1 ^^ e.2.2] else []

-- Keep the initial control values fixed while the current basis and frontier change.
theorem run_copies (bits : ℕ → Bool) (es : List Entry)
    (hs : ∀ e ∈ es, e.1 < n ∧ RegEncoding.bit e.1 x = bits e.1) (h : Clean n x) :
    ∃ y, Good qs n (n + es.length) (copies es n) 0 x y ∧
      ∀ i, readBits y (queue es n i) = es.flatMap (selected bits i) := by
  induction es generalizing n x with
  | nil =>
    exact ⟨x, idle (qs := qs) h, fun i => by simp [queue, readBits]⟩
  | cons e es ih =>
    obtain ⟨ha, hv⟩ := hs e List.mem_cons_self
    obtain ⟨u, stepRun, value⟩ := push_ok (qs := qs) e.1 e.2.2 ha h
    have ht : ∀ f ∈ es, f.1 < n+1 ∧ RegEncoding.bit f.1 u = bits f.1 := by
      intro f hf
      obtain ⟨hf', hbit⟩ := hs f (List.mem_cons_of_mem _ hf)
      exact ⟨Nat.lt_succ_of_lt hf', (stepRun.frame f.1 (Or.inl hf')).trans hbit⟩
    obtain ⟨y, rest, reads⟩ := ih (n := n+1) (x := u) ht stepRun.clean
    refine ⟨y, ?_, ?_⟩
    · rw [copies, List.length_cons, show n + (es.length + 1) = n + 1 + es.length by omega]
      exact stepRun.join rest
    · intro i
      have head : RegEncoding.bit n y = (bits e.1 ^^ e.2.2) := by
        rw [rest.frame n (Or.inl (Nat.lt_succ_self n)), value, hv]
      have tail := reads i
      unfold readBits at tail ⊢
      rw [queue, List.map_append, tail, List.flatMap_cons]
      by_cases hit : e.2.1 = i <;> simp [selected, hit, head]

theorem queue_range (es : List Entry) (n i : ℕ) :
    Range n (n + es.length) (queue es n i) := by
  induction es generalizing n with
  | nil => simp [Range, queue]
  | cons e es ih =>
    have head : Range n (n+1) (if e.2.1 = i then [n] else []) := by
      split <;> simp [Range]
    rw [queue, List.length_cons, show n + (es.length + 1) = n + 1 + es.length by omega]
    exact head.join (ih (n+1)) (by omega) (by omega)

-- The new slot contributes once precisely when its destination is among the columns.
private theorem width_step (e : Entry) (es : List Entry) (n : ℕ)
    (cs : List ℕ) (hd : cs.Nodup) :
    (cs.map (fun i => (queue (e :: es) n i).length)).sum =
      (cs.map (fun i => (queue es (n+1) i).length)).sum + (if e.2.1 ∈ cs then 1 else 0) := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, List.sum_cons, ih distinct]
    by_cases hit : e.2.1 = i
    · simp [queue, hit, fresh] <;> omega
    · simp [queue, hit, Nat.add_assoc]

theorem queues_width (es : List Entry) (n A : ℕ) (hd : ∀ e ∈ es, e.2.1 < A) :
    ((queues es n A).map List.length).sum = es.length := by
  unfold queues
  rw [List.map_map]
  change ((List.range A).map (fun i => (queue es n i).length)).sum = es.length
  induction es generalizing n with
  | nil =>
    generalize List.range A = cs
    induction cs with
    | nil => rfl
    | cons i cs ih => rw [List.map_cons, List.sum_cons, ih] <;> rfl
  | cons e es ih =>
    have hit := List.mem_range.mpr (hd e List.mem_cons_self)
    have ht : ∀ f ∈ es, f.2.1 < A := fun f hf => hd f (List.mem_cons_of_mem _ hf)
    rw [width_step e es n _ List.nodup_range, if_pos hit, ih (n := n+1) ht, List.length_cons]

private theorem selected_block (bits : ℕ → Bool) (i a : ℕ) (inv : Bool) (ds : List ℕ) :
    (ds.map (fun d => (a, d, inv))).flatMap (selected bits i) =
      HeapCopies.emit ds (bits a ^^ inv) i := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    by_cases hit : d = i <;> simp [selected, HeapCopies.emit, List.filter_cons, hit]

private theorem selected_plan (bits : ℕ → Bool) (wire : ℕ → ℕ) (τ : ℚ) (wz A i : ℕ) :
    (plan wire τ wz A).flatMap (selected bits i) =
      HeapCopies.entries τ wz A (fun j => bits (wire j)) i := by
  have distribute (xs ys : List Entry) : (xs ++ ys).flatMap (selected bits i) =
      xs.flatMap (selected bits i) ++ ys.flatMap (selected bits i) := by
    induction xs with
    | nil => rfl
    | cons e xs ih => simp only [List.cons_append, List.flatMap_cons, ih, List.append_assoc]
  unfold plan HeapCopies.entries
  generalize List.range wz = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, distribute, selected_block, ih]
    cases bits (wire j) <;> rfl

theorem copies_ok (wire : ℕ → ℕ) (τ : ℚ) (wz A : ℕ) (ha : 1 ≤ A)
    (hw : ∀ j < wz, wire j < n) (h : Clean n x) :
    let es := plan wire τ wz A
    let cols := queues es n A
    ∃ y, Good qs n (n+es.length) (copies es n) 0 x y ∧
      (∀ l ∈ cols, Range 0 (n+es.length) l) ∧ (cols.map List.length).sum = es.length ∧
      cols.map (readBits y) = HeapCopies.columns τ wz A (fun j => RegEncoding.bit (wire j) x) := by
  intro es cols
  have bounds := plan_bounds wire τ wz A ha hw
  obtain ⟨y, run, reads⟩ := run_copies (qs := qs) (fun q => RegEncoding.bit q x) es
    (fun e he => ⟨(bounds e he).1, rfl⟩) h
  refine ⟨y, run, ?_, queues_width es n A (fun e he => (bounds e he).2), ?_⟩
  · intro l hl
    change l ∈ (List.range A).map (queue es n) at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    have hr := queue_range es n i
    exact ⟨hr.1, fun q hq => ⟨Nat.zero_le q, (hr.2 q hq).2⟩⟩
  · change ((List.range A).map (queue es n)).map (readBits y) = _
    rw [List.map_map, HeapCopies.columns]
    apply List.map_congr_left
    intro i _
    exact (reads i).trans (selected_plan (fun q => RegEncoding.bit q x) wire τ wz A i)

end Shor.VE2.Native.Wired
