import ForShor.Extensions.VE2.WireAdder
import ForShor.Extensions.VE2.WireGate

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Wired

private theorem bits_cons {B : Type} [RegEncoding B] (x : B) (a : ℕ) (l : List ℕ) :
    readBits x (a :: l) = RegEncoding.bit a x :: readBits x l := rfl

private theorem bits_append {B : Type} [RegEncoding B] (x : B) (l r : List ℕ) :
    readBits x (l ++ r) = readBits x l ++ readBits x r := by
  simp [readBits]

private theorem split_inputs {n : ℕ} (l r : List ℕ) (h : Range 0 n (l ++ r)) :
    Range 0 n l ∧ Range 0 n r := by
  exact ⟨⟨h.1.sublist (List.sublist_append_left l r),
    fun q hq => h.2 q (List.mem_append.mpr (.inl hq))⟩,
    ⟨h.1.sublist (List.sublist_append_right l r),
    fun q hq => h.2 q (List.mem_append.mpr (.inr hq))⟩⟩

private theorem step_slots (top : Bool) (n : ℕ) :
    n < advance top n ∧ Range n (advance top n) (carry top n) ∧
    advance top n = n + 1 + (carry top n).length := by
  cases top <;> simp [Range, advance, carry] <;> omega

-- The reference drops the entire carry list and resets the full count at top.
private theorem top_tail (v : List Bool) :
    (HeapColumn.compress true v).carries = [] ∧
    (HeapColumn.compress true v).fullAnds = 0 := by
  have law := HeapColumn.compress_spec true v
  simp only [HeapColumn.ColumnLaw, ↓reduceIte] at law
  exact ⟨law.1.2, law.2.1⟩

private theorem step_carries (top f : Bool) (v : List Bool) :
    (if top then [] else [f]) ++ (HeapColumn.compress top v).carries =
      (if top then [] else f :: (HeapColumn.compress top v).carries) := by
  cases top with
  | false => rfl
  | true => exact (top_tail v).1

private theorem step_cost (top : Bool) (v : List Bool) :
    (if top then 0 else 1) +
        ((HeapColumn.compress top v).fullAnds + (HeapColumn.compress top v).halfAnds) =
      (if top then 0 else 1 + (HeapColumn.compress top v).fullAnds) +
        (HeapColumn.compress top v).halfAnds := by
  cases top with
  | false => exact (Nat.add_assoc 1 _ _).symm
  | true => simp [(top_tail v).2]

private theorem step_balance {n d m a b c : ℕ} {rest first later garbage : List ℕ}
    (slots : d = n + 1 + first.length)
    (tail : m + (rest ++ [n]).length = d + 1 + later.length + garbage.length) :
    m + (a :: b :: c :: rest).length =
      n + 1 + (first ++ later).length + (a :: b :: c :: garbage).length := by
  simp only [List.length_append, List.length_cons, List.length_nil] at tail ⊢
  omega

private theorem compress_aux {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
    (top : Bool) (xs : List ℕ) (n : ℕ) (x : qs.Basis) (hd : Range 0 n xs) (h : Clean n x) :
    CellOK qs n xs (compress top xs n) (HeapColumn.compress top (readBits x xs)) x := by
  match xs with
  | [] =>
    obtain ⟨y, g, hy⟩ := pad_ok (qs := qs) false h
    rw [compress, show readBits x [] = [] from rfl, HeapColumn.compress]
    exact ⟨y, g, hy, rfl, rfl, by simp [Range], Nat.lt_succ_self n, by simp, rfl⟩
  | [a] =>
    rw [compress, show readBits x [a] = [RegEncoding.bit a x] from rfl, HeapColumn.compress]
    exact ⟨x, idle (qs := qs) h, rfl, rfl, rfl, by simp [Range],
      (hd.2 a (by simp)).2, by simp, rfl⟩
  | [a,b] =>
    obtain ⟨y, g, hy, hc⟩ := half_ok (qs := qs) top a b hd h
    obtain ⟨lt, region, slots⟩ := step_slots top n
    rw [compress, bits_cons, bits_cons, show readBits x [] = [] from rfl, HeapColumn.compress]
    dsimp only [CellOK]
    refine ⟨y, ?_, hy, hc, ?_, region, lt, ?_, ?_⟩
    · rw [Nat.zero_add]
      exact g
    · exact g.earlier (l := [a,b]) (fun q hq => (hd.2 q hq).2)
    · exact fun q hq => Nat.lt_trans (hd.2 q hq).2 lt
    · rw [slots]
  | a :: b :: c :: rest =>
    obtain ⟨inputs, tail⟩ := split_inputs [a,b,c] rest hd
    obtain ⟨y, g, hy, hc⟩ := full_ok (qs := qs) top a b c inputs h
    obtain ⟨lt, region, slots⟩ := step_slots top n
    have fresh : Range n (advance top n) [n] := by simp [Range, lt]
    have queueRange := tail.join fresh (Nat.zero_le n) g.mono
    have queueBits : readBits y (rest ++ [n]) = readBits x rest ++
        [((RegEncoding.bit a x != RegEncoding.bit b x) != RegEncoding.bit c x)] := by
      rw [bits_append, g.earlier (l := rest) (fun q hq => (tail.2 q hq).2), bits_cons, hy,
        show readBits y [] = [] from rfl]
    have child := compress_aux (qs := qs) top (rest ++ [n]) (advance top n) y queueRange g.clean
    rw [queueBits] at child
    obtain ⟨z, gz, sum, carries, garbage, later, sumLt, garbageLt, balance⟩ := child
    have joined := g.join gz
    have ha := (inputs.2 a (by simp)).2
    have hb := (inputs.2 b (by simp)).2
    have hc' := (inputs.2 c (by simp)).2
    rw [compress, bits_cons, bits_cons, bits_cons, HeapColumn.compress]
    dsimp only [CellOK]
    refine ⟨z, ?_, sum, ?_, ?_, region.join later g.mono gz.mono, sumLt, ?_,
      step_balance (a := a) (b := b) (c := c) slots balance⟩
    · rw [step_cost] at joined
      exact joined
    · rw [bits_append, gz.earlier (l := carry top n) (fun q hq => (region.2 q hq).2),
        hc, carries, step_carries]
    · rw [bits_cons, bits_cons, bits_cons, joined.frame a (.inl ha), joined.frame b (.inl hb),
        joined.frame c (.inl hc'), garbage]
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | hq
      · exact Nat.lt_of_lt_of_le ha joined.mono
      · exact Nat.lt_of_lt_of_le hb joined.mono
      · exact Nat.lt_of_lt_of_le hc' joined.mono
      · exact garbageLt q hq
termination_by xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis} {n : ℕ}

theorem compress_ok (top : Bool) (xs : List ℕ) (hd : Range 0 n xs) (h : Clean n x) :
    CellOK qs n xs (compress top xs n) (HeapColumn.compress top (readBits x xs)) x := by
  exact compress_aux (qs := qs) top xs n x hd h

end Shor.VE2.Native.Wired
