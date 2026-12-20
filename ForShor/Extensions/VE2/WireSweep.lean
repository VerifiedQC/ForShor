import ForShor.Extensions.VE2.WireColumn

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis} {n b : ℕ}

-- WireSweep. All unprocessed entry queues lie below b; incoming carries start at b.
theorem sweep_ok (cols : List (List ℕ)) (cin : List ℕ) (K : ℕ) (hb : b ≤ n)
    (hc : ∀ l ∈ cols, Range 0 b l) (hi : Range b n cin) (h : Clean n x) :
    let r := sweep cols cin K n
    let ref := HeapSweep.sweep (cols.map (readBits x)) (readBits x cin) K
    ∃ y, Good qs n r.next r.prog ref.ands x y ∧ readBits y r.bits = ref.bits ∧
      readBits y r.garbage = ref.garbage ∧
      r.next + (cols.map List.length).sum + (if cols.isEmpty then 0 else cin.length) =
        n + r.bits.length + r.garbage.length := by
  induction cols generalizing x n cin K with
  | nil =>
    exact ⟨x, idle (qs := qs) h, rfl, rfl, by simp [sweep]⟩
  | cons es rest ih =>
    let u := K % 2 == 1
    let c := column rest.isEmpty u (es ++ cin) n
    let inputs := readBits x es ++ readBits x cin
    let col := HeapColumn.column rest.isEmpty u inputs
    have read_append (w : qs.Basis) (l r : List ℕ) :
        readBits w (l ++ r) = readBits w l ++ readBits w r := by
      simp [readBits]
    have hd := (hc es (by simp)).join hi (Nat.zero_le b) hb
    have step : CellOK qs n (es ++ cin) c col x := by
      have result := column_ok (qs := qs) rest.isEmpty u (es ++ cin) hd h
      rw [read_append] at result
      exact result
    obtain ⟨y, headRun, hsum, hcarry, hgarbage, hrange, hsumLt, hgarbageLt, hcell⟩ := step
    have hrest (l : List ℕ) (hl : l ∈ rest) : Range 0 b l :=
      hc l (List.mem_cons.mpr (Or.inr hl))
    have incoming : Range b c.next c.carries := by
      refine ⟨hrange.1, ?_⟩
      intro q hq
      obtain ⟨lo, hi'⟩ := hrange.2 q hq
      exact ⟨Nat.le_trans hb lo, hi'⟩
    have preserved : rest.map (readBits y) = rest.map (readBits x) := by
      apply List.map_congr_left
      intro l hl
      exact headRun.earlier (fun q hq => Nat.lt_of_lt_of_le ((hrest l hl).2 q hq).2 hb)
    let t := sweep rest c.carries (K / 2) c.next
    let tail := HeapSweep.sweep (rest.map (readBits x)) col.carries (K / 2)
    have recResult := ih (x := y) (n := c.next) (cin := c.carries) (K := K / 2)
      (Nat.le_trans hb headRun.mono) hrest incoming headRun.clean
    rw [preserved, hcarry] at recResult
    obtain ⟨z, tailRun, hbits, hgarbageTail, htail⟩ := recResult
    have emptyMap : (rest.map (readBits x)).isEmpty = rest.isEmpty := by
      cases rest <;> rfl
    simp only [List.map_cons, sweep, HeapSweep.sweep, emptyMap]
    refine ⟨z, headRun.join tailRun, ?_, ?_, ?_⟩
    · change RegEncoding.bit c.sum z :: readBits z t.bits = col.y :: tail.bits
      rw [tailRun.frame c.sum (Or.inl hsumLt), hsum, hbits]
    · change readBits z (c.garbage ++ t.garbage) = col.garbage ++ tail.garbage
      rw [read_append, tailRun.earlier hgarbageLt, hgarbage, hgarbageTail]
    · -- A zero-width tail ignores its input, but the last column emits no carries.
      have charged : (if rest.isEmpty then 0 else c.carries.length) = c.carries.length := by
        by_cases top : rest.isEmpty = true
        · have len : c.carries.length = col.carries.length := by
            simpa only [readBits, List.length_map] using congrArg List.length hcarry
          rw [if_pos top, len]
          unfold col
          rw [top]
          have zero : (HeapColumn.column true u inputs).carries.length = 0 :=
            (HeapColumn.column_spec true u inputs).2.2.2.2.1
          exact zero.symm
        · exact if_neg top
      change t.next + (rest.map List.length).sum +
        (if rest.isEmpty then 0 else c.carries.length) =
          c.next + t.bits.length + t.garbage.length at htail
      rw [charged] at htail
      rw [List.length_append] at hcell
      change t.next + (es.length :: rest.map List.length).sum + cin.length =
        n + (c.sum :: t.bits).length + (c.garbage ++ t.garbage).length
      rw [List.sum_cons, List.length_cons, List.length_append]
      omega

end Shor.VE2.Native.Wired
