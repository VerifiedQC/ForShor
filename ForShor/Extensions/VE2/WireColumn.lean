import ForShor.Extensions.VE2.WireCompress
import ForShor.Extensions.VE2.WireGate

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis} {n : ℕ}

theorem column_ok (top u : Bool) (xs : List ℕ) (hd : Range 0 n xs) (h : Clean n x) :
    CellOK qs n xs (column top u xs n) (HeapColumn.column top u (readBits x xs)) x := by
  cases xs with
  | nil =>
    obtain ⟨y, g, hy⟩ := pad_ok (qs := qs) u h
    have hr : Range n (n+1) [] := by simp [Range]
    have hg : ∀ q ∈ ([] : List ℕ), q < n+1 := by simp
    exact ⟨y, g, hy, rfl, rfl, hr, Nat.lt_succ_self n, hg, rfl⟩
  | cons a rest =>
    cases u with
    | false => exact compress_ok (qs := qs) top (a :: rest) hd h
    | true =>
      have ha : a < n := (hd.2 a (by simp)).2
      have old : ∀ q ∈ rest, q < n := fun q hq =>
        (hd.2 q (List.mem_cons_of_mem a hq)).2
      obtain ⟨y, g, hy, hc⟩ := shortcut_ok (qs := qs) top a ha h
      have step : advance top n = n + 1 + (carry top n).length := by cases top <;> rfl
      have hn : n < advance top n := by omega
      have fresh : Range 0 (advance top n) (n :: rest) := by
        have absent : n ∉ rest := fun hn' => (Nat.lt_irrefl n) (old n hn')
        refine ⟨List.nodup_cons.mpr ⟨absent, (List.nodup_cons.mp hd.1).2⟩, ?_⟩
        intro q hq
        refine ⟨Nat.zero_le q, ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hn
        · exact lt_trans (old q hq') hn

      -- The new sum replaces the head, rather than joining the end of the queue.
      let bits := (!(RegEncoding.bit a x)) :: readBits x rest
      let r := compress top (n :: rest) (advance top n)
      let ref := HeapColumn.compress top bits
      have input : readBits y (n :: rest) = bits :=
        congrArg₂ List.cons hy (g.earlier old)
      have tail := compress_ok (qs := qs) top (n :: rest) fresh g.clean
      rw [input] at tail
      change CellOK qs (advance top n) (n :: rest) r ref y at tail
      obtain ⟨z, t, hsum, hcarry, hgarbage, hr, hs, hg, balance⟩ := tail
      have joined := g.join t
      rw [Nat.zero_add] at joined
      have prefixRange : Range n (advance top n) (carry top n) := by
        cases top <;> simp [Range, advance, carry]
      have saved := t.earlier (l := carry top n) (fun q hq => (prefixRange.2 q hq).2)
      have carries : readBits z (carry top n ++ r.carries) =
          (if top then [] else RegEncoding.bit a x :: ref.carries) := by
        have append : readBits z (carry top n ++ r.carries) =
            readBits z (carry top n) ++ readBits z r.carries := by
          simp only [readBits, List.map_append]
        rw [append, saved, hc, hcarry]
        by_cases ht : top = true
        · have law := (HeapColumn.compress_spec true bits).1
          simp only [↓reduceIte] at law
          have empty : (HeapColumn.compress true bits).carries = [] := law.2
          simp [ref, ht, empty]
        · simp [ht]
      have garbage : readBits z (a :: r.garbage) = RegEncoding.bit a x :: ref.garbage :=
        congrArg₂ List.cons (joined.frame a (.inl ha)) hgarbage
      have bounds : ∀ q ∈ a :: r.garbage, q < r.next := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact lt_of_lt_of_le (lt_trans ha hn) t.mono
        · exact hg q hq'
      have size : r.next + (a :: rest).length =
          n + 1 + (carry top n ++ r.carries).length + (a :: r.garbage).length := by
        simp only [List.length_cons, List.length_append] at balance ⊢
        omega
      exact ⟨z, joined, hsum, carries, garbage, prefixRange.join hr g.mono t.mono,
        hs, bounds, size⟩

end Shor.VE2.Native.Wired
