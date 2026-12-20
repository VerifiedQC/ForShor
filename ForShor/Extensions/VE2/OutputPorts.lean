import ForShor.Extensions.VE2.PhaseWord
import ForShor.Extensions.VE2.BodyPorts
import ForShor.ShorVerification.Model.Standard.LowGates

open Shor Shor.VE2

namespace Shor.VE2.Native.Wired

theorem queue_slot (es : List Entry) (n i q : ℕ) (h : q ∈ queue es n i) :
    n ≤ q ∧ q < n + es.length ∧ ∀ j, q ∈ queue es n j → i = j := by
  induction es generalizing n i with
  | nil => simp [queue] at h
  | cons e es ih =>
    have slot (k : ℕ) : q ∈ queue (e :: es) n k ↔
        (e.2.1 = k ∧ q = n) ∨ q ∈ queue es (n + 1) k := by
      by_cases hk : e.2.1 = k <;> simp [queue, hk]
    rw [List.length_cons]
    rcases (slot i).mp h with ⟨hei, hqn⟩ | ht
    · refine ⟨by omega, by omega, ?_⟩
      intro j hj
      rcases (slot j).mp hj with ⟨hej, _⟩ | hj'
      · exact hei.symm.trans hej
      · have := (ih (n + 1) j hj').1
        omega
    · obtain ⟨lo, hi, unique⟩ := ih (n + 1) i ht
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      rcases (slot j).mp hj with ⟨_, hqn⟩ | hj'
      · omega
      · exact unique j hj'

-- Both the full adder and the shortcut put n back into the input queue.
-- The optional carry lies strictly between n and the child's frontier.
private theorem prepend_ports (top : Bool) (xs ys : List ℕ) (n : ℕ) (c : Cell)
    (hx : ∀ q ∈ xs, q < n) (hy : ∀ q ∈ ys, q ∈ xs ∨ q = n)
    (child : (∀ q ∈ ys, q < advance top n) →
      advance top n ≤ c.next ∧ (c.sum ∈ ys ∨ advance top n ≤ c.sum) ∧ c.sum < c.next ∧
        c.sum ∉ c.carries ∧ ∀ q ∈ c.carries, advance top n ≤ q ∧ q < c.next) :
    n ≤ c.next ∧ (c.sum ∈ xs ∨ n ≤ c.sum) ∧ c.sum < c.next ∧
      c.sum ∉ carry top n ++ c.carries ∧
      ∀ q ∈ carry top n ++ c.carries, n ≤ q ∧ q < c.next := by
  have step : n < advance top n := by cases top <;> simp [advance] <;> omega
  have first : ∀ q ∈ carry top n, n < q ∧ q < advance top n := by
    cases top <;> simp [carry, advance] <;> omega
  have inputs : ∀ q ∈ ys, q < advance top n := by
    intro q hq
    rcases hy q hq with old | rfl
    · exact lt_trans (hx q old) step
    · exact step
  obtain ⟨mono, origin, bound, sep, later⟩ := child inputs
  refine ⟨le_trans step.le mono, ?_, bound, ?_, ?_⟩
  · rcases origin with h | h
    · rcases hy _ h with old | eq
      · exact .inl old
      · exact .inr (le_of_eq eq.symm)
    · exact .inr (le_trans step.le h)
  · intro h
    rcases List.mem_append.mp h with hfirst | hrest
    · obtain ⟨lo, hi⟩ := first _ hfirst
      rcases origin with h | h
      · rcases hy _ h with old | eq
        · exact (not_lt_of_ge lo.le) (hx _ old)
        · omega
      · exact (not_lt_of_ge h) hi
    · exact sep hrest
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact ⟨(first q h).1.le, lt_of_lt_of_le (first q h).2 mono⟩
    · exact ⟨le_trans step.le (later q h).1, (later q h).2⟩

private theorem compress_ports (top : Bool) (xs : List ℕ) (n : ℕ)
    (hx : ∀ q ∈ xs, q < n) :
    let c := compress top xs n
    n ≤ c.next ∧ (c.sum ∈ xs ∨ n ≤ c.sum) ∧ c.sum < c.next ∧
      c.sum ∉ c.carries ∧ ∀ q ∈ c.carries, n ≤ q ∧ q < c.next := by
  match xs with
  | [] => rw [compress]; simp
  | [a] =>
    rw [compress]
    simp [hx a (by simp)]
  | [a, b] =>
    rw [compress]
    cases top <;> simp [carry, advance] <;> omega
  | a :: b :: c :: rest =>
    have subset : ∀ q ∈ rest ++ [n], q ∈ a :: b :: c :: rest ∨ q = n := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact .inl (by simp [h])
      · exact .inr (List.mem_singleton.mp h)
    rw [compress]
    exact prepend_ports top (a :: b :: c :: rest) (rest ++ [n]) n
      (compress top (rest ++ [n]) (advance top n)) hx subset
      (fun h => compress_ports top (rest ++ [n]) (advance top n) h)
termination_by xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

private theorem column_ports (top u : Bool) (xs : List ℕ) (n : ℕ)
    (hx : ∀ q ∈ xs, q < n) :
    let c := column top u xs n
    n ≤ c.next ∧ (c.sum ∈ xs ∨ n ≤ c.sum) ∧ c.sum < c.next ∧
      c.sum ∉ c.carries ∧ ∀ q ∈ c.carries, n ≤ q ∧ q < c.next := by
  cases xs with
  | nil => simp [column]
  | cons a rest =>
    cases u with
    | false => exact compress_ports top (a :: rest) n hx
    | true =>
      have subset : ∀ q ∈ n :: rest, q ∈ a :: rest ∨ q = n := by
        intro q hq
        rcases List.mem_cons.mp hq with h | h
        · exact .inr h
        · exact .inl (List.mem_cons_of_mem a h)
      exact prepend_ports top (a :: rest) (n :: rest) n
        (compress top (n :: rest) (advance top n)) hx subset
        (compress_ports top (n :: rest) (advance top n))

theorem sweep_ports (cols : List (List ℕ)) (cin : List ℕ) (K n : ℕ)
    (hd : cols.Pairwise (fun l r => ∀ q ∈ l, q ∉ r))
    (hc : ∀ l ∈ cols, ∀ q ∈ l, q < n ∧ q ∉ cin)
    (hi : ∀ q ∈ cin, q < n) :
    let r := sweep cols cin K n
    n ≤ r.next ∧ r.bits.length = cols.length ∧ r.bits.Nodup ∧
      ∀ q ∈ r.bits, q < r.next ∧ (q ∈ cols.flatten ∨ q ∈ cin ∨ n ≤ q) := by
  induction cols generalizing cin K n with
  | nil => simp [sweep]
  | cons es rest ih =>
    obtain ⟨apart, tailPairs⟩ := List.pairwise_cons.mp hd
    let c := column rest.isEmpty (K % 2 == 1) (es ++ cin) n
    let t := sweep rest c.carries (K / 2) c.next
    have inputs : ∀ q ∈ es ++ cin, q < n := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact (hc es (by simp) q h).1
      · exact hi q h
    have cell := column_ports rest.isEmpty (K % 2 == 1) (es ++ cin) n inputs
    change n ≤ c.next ∧ (c.sum ∈ es ++ cin ∨ n ≤ c.sum) ∧ c.sum < c.next ∧
      c.sum ∉ c.carries ∧ ∀ q ∈ c.carries, n ≤ q ∧ q < c.next at cell
    obtain ⟨mono, origin, bound, sep, carries⟩ := cell
    have remaining : ∀ l ∈ rest, ∀ q ∈ l, q < c.next ∧ q ∉ c.carries := by
      intro l hl q hq
      have old := (hc l (List.mem_cons_of_mem es hl) q hq).1
      exact ⟨lt_of_lt_of_le old mono, fun h => (not_lt_of_ge (carries q h).1) old⟩
    have tail := ih c.carries (K / 2) c.next tailPairs remaining (fun q h => (carries q h).2)
    change c.next ≤ t.next ∧ t.bits.length = rest.length ∧ t.bits.Nodup ∧
      ∀ q ∈ t.bits, q < t.next ∧ (q ∈ rest.flatten ∨ q ∈ c.carries ∨ c.next ≤ q) at tail
    obtain ⟨growth, len, nd, ports⟩ := tail
    have fresh : c.sum ∉ t.bits := by
      intro h
      rcases (ports _ h).2 with hrest | hcarry | hnew
      · obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hrest
        obtain ⟨old, outside⟩ := hc l (List.mem_cons_of_mem es hl) _ hmem
        rcases origin with horig | horig
        · rcases List.mem_append.mp horig with hes | hcin
          · exact apart l hl _ hes hmem
          · exact outside hcin
        · exact (not_lt_of_ge horig) old
      · exact sep hcarry
      · exact (not_lt_of_ge hnew) bound
    change n ≤ t.next ∧ (c.sum :: t.bits).length = (es :: rest).length ∧
      (c.sum :: t.bits).Nodup ∧ ∀ q ∈ c.sum :: t.bits,
        q < t.next ∧ (q ∈ (es :: rest).flatten ∨ q ∈ cin ∨ n ≤ q)
    refine ⟨le_trans mono growth, by simp [len], List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
    intro q hq
    rw [List.flatten_cons, List.mem_append]
    rcases List.mem_cons.mp hq with rfl | ht
    · refine ⟨lt_of_lt_of_le bound growth, ?_⟩
      rcases origin with h | h
      · rcases List.mem_append.mp h with he | hi'
        · exact .inl (.inl he)
        · exact .inr (.inl hi')
      · exact .inr (.inr h)
    · refine ⟨(ports q ht).1, ?_⟩
      rcases (ports q ht).2 with h | h | h
      · exact .inl (.inr h)
      · exact .inr (.inr (carries q h).1)
      · exact .inr (.inr (le_trans mono h))

theorem compile_ports (wire : ℕ → ℕ) (τ : ℚ) (wz A n : ℕ) :
    let r := compileHeap wire τ wz A n
    r.bits.length = A ∧ Range n r.next r.bits := by
  let es := plan wire τ wz A
  let cols := queues es n A
  let m := n + es.length
  let K := (HeapCopies.offset τ wz A).toNat
  have hd : cols.Pairwise (fun l r => ∀ q ∈ l, q ∉ r) := by
    dsimp only [cols, queues]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j _ _ hij q hqi hqj
    exact hij ((queue_slot es n i q hqi).2.2 j hqj)
  have slots : ∀ l ∈ cols, ∀ q ∈ l, n ≤ q ∧ q < m := by
    intro l hl q hq
    change l ∈ (List.range A).map (queue es n) at hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    have slot := queue_slot es n i q hq
    exact ⟨slot.1, slot.2.1⟩
  obtain ⟨_, len, nd, ports⟩ := sweep_ports cols [] K m hd
    (fun l hl q hq => ⟨(slots l hl q hq).2, by simp⟩) (by simp)
  refine ⟨len.trans (by simp [cols, queues]), nd, ?_⟩
  intro q hq
  refine ⟨?_, (ports q hq).1⟩
  rcases (ports q hq).2 with old | empty | fresh
  · obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp old
    exact (slots l hl q hmem).1
  · simp at empty
  · exact le_trans (Nat.le_add_right n es.length) fresh

theorem readBits_testBit {B : Type} [RegEncoding B] (s : B) (ys : List ℕ)
    (i : ℕ) (hi : i < ys.length) :
    RegEncoding.bit (ys.getD i 0) s = (HeapSweep.value (readBits s ys)).testBit i := by
  induction ys generalizing i with
  | nil => simp at hi
  | cons q ys ih =>
    change RegEncoding.bit ((q :: ys).getD i 0) s =
      ((RegEncoding.bit q s).toNat + 2 * HeapSweep.value (readBits s ys)).testBit i
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      cases RegEncoding.bit q s <;> simp [Nat.testBit_zero]
    | succ i =>
      have halfValue : ((RegEncoding.bit q s).toNat + 2 * HeapSweep.value (readBits s ys)) / 2 =
          HeapSweep.value (readBits s ys) := by
        cases RegEncoding.bit q s <;> simp <;> omega
      rw [Nat.testBit_succ, halfValue]
      simpa using ih i (by simpa using hi)

end Shor.VE2.Native.Wired

namespace Shor.VE2.Native.Fused60

theorem place_distinct (ys : List ℕ) (hlen : ys.length = 117)
    (hbound : ∀ q ∈ ys, q < 8996) (hnd : ys.Nodup) :
    NativeBody.Distinct (place ys) := by
  have low (a : ℕ) : a < 77 ∨ ys.getD (193 - a) 0 < 8996 := by
    by_cases h : a < 77
    · exact .inl h
    · right
      have ha : 193 - a < ys.length := by omega
      rw [List.getD_eq_getElem _ _ ha]
      exact hbound _ (List.getElem_mem ha)
  intro j hj k hk heq
  have lj := low j
  have lk := low k
  unfold place at heq
  split_ifs at heq <;> try omega
  have ij : 193 - j < ys.length := by omega
  have ik : 193 - k < ys.length := by omega
  rw [List.getD_eq_getElem _ _ ij, List.getD_eq_getElem _ _ ik] at heq
  have indices : 193 - j = 193 - k := hnd.getElem_inj_iff.mp heq
  omega

theorem heap_ports :
    heap.bits.length = 117 ∧ (∀ q ∈ heap.bits, q < 8996) ∧ heap.bits.Nodup ∧
      NativeBody.Distinct (place heap.bits) := by
  obtain ⟨_, _, frontier, _⟩ := Wired.wired60 (qs := Shor.Model.qs) RegEncoding.zero
    (fun q _ => RegEncoding.bit_zero q)
  have endSlot : heap.next = 8996 := frontier
  have ports : heap.bits.length = 117 ∧ Wired.Range 77 heap.next heap.bits :=
    Wired.compile_ports (fun j => 76 - j) Leaf.rec60.τ 77 117 77
  have bound : ∀ q ∈ heap.bits, q < 8996 := fun q hq =>
    lt_of_lt_of_eq (ports.2.2 q hq).2 endSlot
  exact ⟨ports.1, bound, ports.2.1, place_distinct heap.bits ports.1 bound ports.2.1⟩

theorem heap_reads {B : Type} [RegEncoding B] (s : B) (Y : ℕ) (x : ℕ → Bool)
    (hy : HeapSweep.value (Wired.readBits s heap.bits) = Y)
    (hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) s = x i)
    (he : RegEncoding.bit 9106 s = false)
    (hc : ∀ d < 30, RegEncoding.bit (9107 + d) s = false) :
    NativeBody.Reads (place heap.bits) x Y s := by
  suffices reads : ∀ ys : List ℕ, ys.length = 117 → HeapSweep.value (Wired.readBits s ys) = Y →
      NativeBody.Reads (place ys) x Y s from reads heap.bits heap_ports.1 hy
  clear hy
  intro ys len value
  constructor
  · intro i hi
    rw [place, if_pos (by omega : 76 - i < 77)]
    exact hx i hi
  · intro j hj
    rw [place, if_neg (by omega : ¬ 77 + j < 77), if_pos (by omega : 77 + j < 194),
      show 193 - (77 + j) = 116 - j by omega,
      Wired.readBits_testBit s ys (116 - j) (by omega), value]
  · exact he
  · intro d hd
    rw [place, if_neg (by omega : ¬ 228 + d < 77), if_neg (by omega : ¬ 228 + d < 194),
      show 9073 + (228 + d - 194) = 9107 + d by omega]
    exact hc d hd

end Shor.VE2.Native.Fused60
