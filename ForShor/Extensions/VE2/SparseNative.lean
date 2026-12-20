import ForShor.Extensions.VE2.ChunkLaw
import ForShor.Extensions.VE2.WireFinish
import ForShor.Extensions.VE2.OutputPorts
import ForShor.Extensions.VE2.HeapLedger

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

open scoped Classical
noncomputable section

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- The source is indexed by the original chunk and the uncompressed bit index. -/
def sparseRow (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A : ℕ) (B : List ℕ) : List Entry :=
  (List.range A).flatMap fun j =>
    if ChunkLaw.possible τ wz A B j then [(source B j, j, false)] else []

def sparsePlan (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A : ℕ)
    (chunks : List (List ℕ)) : List Entry :=
  chunks.flatMap (sparseRow source τ wz A)

def compileSparse (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ)) : Heap :=
  let es := sparsePlan source τ wz A chunks
  let tail := sweep (queues es n A) [] 0 (n + es.length)
  { tail with prog := copies es n ++ tail.prog }

theorem sparseRow_zero (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A : ℕ) (B : List ℕ)
    (hz : ∀ a : ℕ → Bool, ChunkLaw.lookup τ wz A B a = 0) :
    sparseRow source τ wz A B = [] := by
  have absent (j : ℕ) : ¬ ChunkLaw.possible τ wz A B j := by
    rintro ⟨a, ha⟩
    rw [hz a, Nat.zero_testBit] at ha
    contradiction
  unfold sparseRow
  generalize List.range A = js
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.flatMap_cons, if_neg (absent j), ih, List.nil_append]

theorem sparse_bounds (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ))
    (hs : ∀ B ∈ chunks, ∀ j < A, ChunkLaw.possible τ wz A B j → source B j < n) :
    ∀ e ∈ sparsePlan source τ wz A chunks, e.1 < n ∧ e.2.1 < A ∧ e.2.2 = false := by
  intro e he
  unfold sparsePlan at he
  obtain ⟨B, hB, hrow⟩ := List.mem_flatMap.mp he
  unfold sparseRow at hrow
  obtain ⟨j, hj, hit⟩ := List.mem_flatMap.mp hrow
  have lt := List.mem_range.mp hj
  by_cases hp : ChunkLaw.possible τ wz A B j
  · rw [if_pos hp, List.mem_singleton] at hit
    subst e
    exact ⟨hs B hB j lt hp, lt, rfl⟩
  · simp [hp] at hit

-- There is exactly one position at which a row can contribute to column i.
private theorem select_at (bits : ℕ → Bool) (i A : ℕ) (hi : i < A) (f : ℕ → List Entry)
    (miss : ∀ j, j ≠ i → (f j).flatMap (selected bits i) = []) :
    ((List.range A).flatMap f).flatMap (selected bits i) = (f i).flatMap (selected bits i) := by
  have aux (js : List ℕ) (hd : js.Nodup) :
      (js.flatMap f).flatMap (selected bits i) =
        if i ∈ js then (f i).flatMap (selected bits i) else [] := by
    induction js with
    | nil => simp
    | cons j js ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hd
      rw [List.flatMap_cons, List.flatMap_append, ih tail]
      by_cases h : j = i
      · subst j
        simp [fresh]
      · simp [miss j h, Ne.symm h]
  rw [aux _ List.nodup_range, if_pos (List.mem_range.mpr hi)]

private theorem sparse_selection (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A : ℕ)
    (chunks : List (List ℕ)) (z bits : ℕ → Bool) (i : ℕ) (hi : i < A)
    (live : ∀ B ∈ chunks, ChunkLaw.possible τ wz A B i →
      bits (source B i) = (ChunkLaw.lookup τ wz A B z).testBit i) :
    (sparsePlan source τ wz A chunks).flatMap (selected bits i) =
      ChunkLaw.entries τ wz A chunks z i := by
  induction chunks with
  | nil => rfl
  | cons B bs ih =>
    have row : (sparseRow source τ wz A B).flatMap (selected bits i) =
        (ChunkLaw.entry τ wz A B z i).toList := by
      unfold sparseRow
      rw [select_at bits i A hi]
      · by_cases hp : ChunkLaw.possible τ wz A B i
        · simp [hp, selected, live B List.mem_cons_self hp, ChunkLaw.entry]
        · simp [hp, ChunkLaw.entry]
      · intro j hj
        by_cases hp : ChunkLaw.possible τ wz A B j <;> simp [hp, selected, hj]
    have tail := ih (fun C hC => live C (List.mem_cons_of_mem B hC))
    unfold sparsePlan at tail ⊢
    rw [List.flatMap_cons, List.flatMap_append, row, tail]
    cases h : ChunkLaw.entry τ wz A B z i <;> simp [ChunkLaw.entries, List.filterMap_cons, h]

theorem sparse_copies (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ)) (z : ℕ → Bool) (x : qs.Basis) (h : Clean n x)
    (live : ∀ B ∈ chunks, ∀ j < A, ChunkLaw.possible τ wz A B j →
      source B j < n ∧ RegEncoding.bit (source B j) x = (ChunkLaw.lookup τ wz A B z).testBit j) :
    let es := sparsePlan source τ wz A chunks
    let cols := queues es n A
    ∃ mid, Good qs n (n + es.length) (copies es n) 0 x mid ∧
      (∀ l ∈ cols, Range 0 (n + es.length) l) ∧
      (cols.map List.length).sum = es.length ∧
      cols.map (readBits mid) = ChunkLaw.columns τ wz A chunks z := by
  intro es cols
  let bits := fun q => RegEncoding.bit q x
  have bounds := sparse_bounds source τ wz A n chunks (fun B hB j hj hp => (live B hB j hj hp).1)
  obtain ⟨mid, good, reads⟩ := run_copies (qs := qs) bits es
    (fun e he => ⟨(bounds e he).1, rfl⟩) h
  refine ⟨mid, good, ?_, queues_width es n A (fun e he => (bounds e he).2.1), ?_⟩
  · intro l hl
    change l ∈ (List.range A).map (queue es n) at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    have hr := queue_range es n i
    exact ⟨hr.1, fun q hq => ⟨Nat.zero_le q, (hr.2 q hq).2⟩⟩
  · change ((List.range A).map (queue es n)).map (readBits mid) = _
    rw [List.map_map, ChunkLaw.columns]
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    exact (reads i).trans (sparse_selection source τ wz A chunks z bits i lt
      (fun B hB hp => (live B hB i lt hp).2))

theorem sparse_ports (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ)) :
    let r := compileSparse source τ wz A n chunks
    r.bits.length = A ∧ Range n r.next r.bits := by
  let es := sparsePlan source τ wz A chunks
  let cols := queues es n A
  let m := n + es.length
  have disjoint : cols.Pairwise (fun l r => ∀ q ∈ l, q ∉ r) := by
    dsimp only [cols, queues]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j _ _ hij q hqi hqj
    exact hij ((queue_slot es n i q hqi).2.2 j hqj)
  have slots (l : List ℕ) (hl : l ∈ cols) : Range n m l := by
    change l ∈ (List.range A).map (queue es n) at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact queue_range es n i
  obtain ⟨_, len, nd, ports⟩ := sweep_ports cols [] 0 m disjoint
    (fun l hl q hq => ⟨((slots l hl).2 q hq).2, by simp⟩) (by simp)
  refine ⟨len.trans (by simp [cols, queues]), nd, ?_⟩
  intro q hq
  refine ⟨?_, (ports q hq).1⟩
  rcases (ports q hq).2 with old | empty | fresh
  · obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp old
    exact ((slots l hl).2 q hmem).1
  · simp at empty
  · exact le_trans (Nat.le_add_right n es.length) fresh

/-- SparseNative: from live lookup outputs through the actual copies and zero-offset sweep. -/
theorem sparse_native (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (chunks : List (List ℕ)) (partition : chunks.flatten.Perm (List.range wz))
    (z : ℕ → Bool) (x : qs.Basis) (h : Clean n x)
    (live : ∀ B ∈ chunks, ∀ j < A, ChunkLaw.possible τ wz A B j →
      source B j < n ∧ RegEncoding.bit (source B j) x = (ChunkLaw.lookup τ wz A B z).testBit j) :
    let r := compileSparse source τ wz A n chunks
    let cols := ChunkLaw.columns τ wz A chunks z
    let ref := HeapSweep.sweep cols [] 0
    let counts := Leaf.HeapProfile.census (cols.map List.length) 0
    ∃ y, Good qs n r.next r.prog ref.ands x y ∧
      r.bits.length = A ∧ Range n r.next r.bits ∧
      readBits y r.bits = ref.bits ∧ readBits y r.garbage = ref.garbage ∧
      HeapSweep.value (readBits y r.bits) = Leaf.encY τ wz A z ∧
      (ref.ands, r.garbage.length) = counts ∧
      r.next = n + A + counts.2 ∧
      r.next = n + Leaf.HeapProfile.allocs (cols.map List.length) 0 ∧
      r.prog.tcost = 4 * counts.1 ∧ (NProg.adj r.prog).tcost = 0 ∧
      r.prog.numMeas = 0 ∧ (NProg.adj r.prog).numMeas = counts.1 := by
  intro r cols ref counts
  let es := sparsePlan source τ wz A chunks
  let wires := queues es n A
  obtain ⟨mid, copied, ranges, width, inputs⟩ :=
    sparse_copies (qs := qs) source τ wz A n chunks z x h live
  change (wires.map List.length).sum = es.length at width
  change wires.map (readBits mid) = cols at inputs
  have empty : Range (n + es.length) (n + es.length) [] := by simp [Range]
  obtain ⟨y, swept, bits, garbage, balance⟩ :=
    sweep_ok (qs := qs) wires [] 0 (le_refl _) ranges empty copied.clean
  rw [inputs] at swept bits garbage
  change readBits y r.bits = ref.bits at bits
  change readBits y r.garbage = ref.garbage at garbage
  have good : Good qs n r.next r.prog (0 + ref.ands) x y := copied.join swept
  rw [Nat.zero_add] at good
  obtain ⟨len, ports⟩ := sparse_ports source τ wz A n chunks
  change r.bits.length = A at len
  have glen : r.garbage.length = ref.garbage.length := by
    simpa only [readBits, List.length_map] using congrArg List.length garbage
  have census : (ref.ands, r.garbage.length) = counts := by
    rw [glen]
    exact HeapLedger.sweep_census cols 0
  have k : ref.ands = counts.1 := congrArg Prod.fst census
  have waste : r.garbage.length = counts.2 := congrArg Prod.snd census
  change r.next + (wires.map List.length).sum + (if wires.isEmpty then 0 else 0) =
    n + es.length + r.bits.length + r.garbage.length at balance
  rw [width, ite_self, Nat.add_zero, len, waste] at balance
  have frontier : r.next = n + A + counts.2 := by omega
  have allocation : counts.2 + A = Leaf.HeapProfile.allocs (cols.map List.length) 0 := by
    have length : cols.length = A := ChunkLaw.columns_length τ wz A chunks z
    simpa only [List.length_map, length] using Leaf.HeapProfile.garbage_exact (cols.map List.length) 0
  refine ⟨y, good, len, ports, bits, garbage, ?_, census, frontier, ?_, ?_, good.rev,
    good.meas, good.erase.trans k⟩
  · exact (congrArg HeapSweep.value bits).trans (ChunkLaw.sweep_eq_encY τ wz A chunks partition z).2
  · rw [frontier, ← allocation, Nat.add_assoc, Nat.add_comm A counts.2]
  · exact good.t.trans (congrArg (fun a => 4 * a) k)

theorem sparse_native_witness :
    let chunks : List (List ℕ) := [[0, 1], [2]]
    let source := fun (B : List ℕ) (j : ℕ) => if B = [0, 1] then j else 3 + j
    let z := fun _ : ℕ => true
    let r := compileSparse source (1/3) 3 3 6 chunks
    chunks.flatten.Perm (List.range 3) ∧
      (sparsePlan source (1/3) 3 3 chunks).length = 5 ∧
      ∃ x y : qs.Basis, Clean 6 x ∧
        (∀ B ∈ chunks, ∀ j < 3, ChunkLaw.possible (1/3) 3 3 B j →
          source B j < 6 ∧ RegEncoding.bit (source B j) x =
            (ChunkLaw.lookup (1/3) 3 3 B z).testBit j) ∧
        Good qs 6 r.next r.prog 2 x y ∧ r.next = 16 ∧
        r.bits.length = 3 ∧ Range 6 r.next r.bits ∧
        HeapSweep.value (readBits y r.bits) = 4 := by
  intro chunks source z r
  obtain ⟨partition, shape, _, value⟩ := ChunkLaw.sparse_witness
  change ChunkLaw.columns (1/3) 3 3 chunks z = [[true, true], [true], [true, true]] at shape
  have fill (m : ℕ) : ∃ a : qs.Basis, Clean m a ∧ ∀ q < m, RegEncoding.bit q a = true := by
    induction m with
    | zero => exact ⟨RegEncoding.zero, fun q _ => RegEncoding.bit_zero q, by simp⟩
    | succ m ih =>
      obtain ⟨a, clean, ones⟩ := ih
      let b := RegEncoding.writeNat (qubitReg m) 1 a
      have read (q : ℕ) : RegEncoding.bit q b = if q = m then true else RegEncoding.bit q a :=
        sf_bit_wq m q true a
      refine ⟨b, ?_, ?_⟩
      · intro q hq
        rw [read, if_neg (by omega : q ≠ m), clean q (by omega)]
      · intro q hq
        rw [read]
        split
        · rfl
        · exact ones q (by omega)
  obtain ⟨x, clean, ones⟩ := fill 6
  have allTrue : ∀ l ∈ ChunkLaw.columns (1/3) 3 3 chunks z, ∀ b ∈ l, b = true := by
    rw [shape]
    simp
  have live : ∀ B ∈ chunks, ∀ j < 3, ChunkLaw.possible (1/3) 3 3 B j →
      source B j < 6 ∧ RegEncoding.bit (source B j) x =
        (ChunkLaw.lookup (1/3) 3 3 B z).testBit j := by
    intro B hB j hj hp
    have bound : source B j < 6 := by
      unfold source
      split <;> omega
    refine ⟨bound, (ones _ bound).trans (Eq.symm ?_)⟩
    have column : ChunkLaw.entries (1/3) 3 3 chunks z j ∈ ChunkLaw.columns (1/3) 3 3 chunks z := by
      unfold ChunkLaw.columns
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    apply allTrue _ column
    unfold ChunkLaw.entries
    exact List.mem_filterMap.mpr ⟨B, hB, by rw [ChunkLaw.entry, if_pos hp]⟩
  obtain ⟨mid, _, _, width, inputs⟩ :=
    sparse_copies (qs := qs) source (1/3) 3 3 6 chunks z x clean live
  have lengths (ws : List (List ℕ)) : (ws.map (readBits mid)).map List.length = ws.map List.length := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp [Function.comp_def, readBits]
  have five : (sparsePlan source (1/3) 3 3 chunks).length = 5 := by
    rw [← width, ← lengths, inputs, shape] <;> rfl
  obtain ⟨y, good, len, ports, _, _, result, census, frontier, _⟩ :=
    sparse_native (qs := qs) source (1/3) 3 3 6 chunks partition z x clean live
  have counts : Leaf.HeapProfile.census ((ChunkLaw.columns (1/3) 3 3 chunks z).map List.length) 0 =
      (2, 7) := by
    rw [shape] <;> rfl
  rw [counts] at census frontier
  have k : (HeapSweep.sweep (ChunkLaw.columns (1/3) 3 3 chunks z) [] 0).ands = 2 :=
    congrArg Prod.fst census
  rw [k] at good
  exact ⟨partition, five, x, y, clean, live, good, frontier, len, ports, result.trans value⟩

end
end Shor.VE2.Native.Wired
