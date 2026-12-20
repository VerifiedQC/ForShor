import ForShor.Extensions.VE2.HeapCompress

namespace Shor.VE2.HeapColumn

/-- HeapColumn: all heights and both top and constant flags. -/
theorem column_spec (top u : Bool) (xs : List Bool) :
    ColumnLaw top u xs (column top u xs) := by
  cases xs with
  | nil => cases top <;> cases u <;> simp [ColumnLaw, column]
  | cons a rest =>
    cases u with
    | false => exact compress_spec top (a :: rest)
    | true =>
      obtain ⟨hv, hf, hh, ht, hc, hg⟩ := compress_spec top ((!a) :: rest)
      -- Complementing the head preserves the height and all three AND counts.
      refine ⟨?_, hf, hh, ht, ?_, ?_⟩
      · have countHead (b : Bool) (bs : List Bool) :
            (b :: bs).count true = bs.count true + b.toNat := by
          cases b <;> simp [List.count_cons]
        have hs := shortcut_value a
        cases top <;> simp [column, countHead] at hv hs ⊢ <;> omega
      · cases top <;> simp [column, hc]
      · simp [column] at hg ⊢
        omega

/-- Physical successor of a non-top column; c increases from least to most significant. -/
theorem next_height (entries incoming nextEntries : List Bool) (u : Bool) :
    let h := entries.length + incoming.length
    let r := column false u (entries ++ incoming)
    (nextEntries ++ r.carries).length =
      nextEntries.length + (h / 2 + (if h = 0 then 0 else u.toNat)) := by
  have hc := (column_spec false u (entries ++ incoming)).2.2.2.2.1
  simpa [List.length_append] using congrArg (fun n => nextEntries.length + n) hc

-- An unabsorbed constant becomes the output, with no shortcut wire.
example : column false true [] = ⟨true, [], [], 0, 0⟩ := by
  rfl

-- The copied head is false, but occupies a wire after the two fresh entries.
example : column false true [false] = ⟨true, [false], [false], 0, 0⟩ := by
  simp [column, compress]

example : ([true, true] ++ (column false true [false]).carries).length = 3 := by
  simpa using next_height [] [false] [true, true] true

-- Queue 100 ++ 101 becomes 000101 after absorption. Its two full groups
-- and final pair leave the same garbage even when top suppresses the carries.
example : column false true [true, false, false, true, false, true] =
    ⟨false, [true, false, true, false],
      [true, false, false, false, true, false, true, false, false], 2, 1⟩ := by
  simp [column, compress, fullCarry]

example : column true true [true, false, false, true, false, true] =
    ⟨false, [], [true, false, false, false, true, false, true, false, false], 0, 0⟩ := by
  simp [column, compress]

example : let q := [false, false, false, true, false, true]
          (compress false q).garbage.take q.length = q := by
  exact compress_garbage_prefix false [false, false, false, true, false, true] (by simp)

example : ([false, false, false] ++
    (column false true ([true, false, false] ++ [true, false, true])).carries).length = 7 := by
  simpa using next_height [true, false, false] [true, false, true] [false, false, false] true

end Shor.VE2.HeapColumn
