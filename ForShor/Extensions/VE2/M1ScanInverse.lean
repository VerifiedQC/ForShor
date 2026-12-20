import Std

namespace Shor.VE2.Native.M1

/-- On padded logs every reconstructed prefix is exact. The stronger statement
for *arbitrary* logs needs live flags, but this inverse does not. -/
theorem scan_padded_inverse
    (skip : List Bool → Nat → Bool) (emit : List Bool → List Bool)
    (readLog : List Bool → Nat → List Bool × Nat)
    (stable : ∀ x t j, j ≤ List.length x → skip (x ++ t) j = skip x j)
    (empty : emit [] = [])
    (snoc : ∀ x v, emit (x ++ [v]) = emit x ++ if skip x x.length then [] else [v])
    (initial : ∀ y, readLog y 0 = ([], 0))
    (step : ∀ y j, readLog y (j + 1) =
      let p := readLog y j
      if skip p.1 j then (p.1 ++ [false], p.2)
      else (p.1 ++ [y.getD p.2 false], p.2 + 1))
    (x tail : List Bool) (valid : ∀ j < x.length, skip x j = true → x.getD j false = false) :
    readLog (emit x ++ tail) x.length = (x, (emit x).length) := by
  let P (v : List Bool) := ∀ t : List Bool,
    (∀ j < v.length, skip v j = true → v.getD j false = false) →
    readLog (emit v ++ t) v.length = (v, (emit v).length)
  have extend (v : List Bool) (bit : Bool) (ih : P v) : P (v ++ [bit]) := by
    intro t padded
    have prefixValid : ∀ j < v.length, skip v j = true → v.getD j false = false := by
      intro j hj drop
      have e := padded j (by simp; omega) (by
        rw [stable v _ _ (Nat.le_of_lt hj)]
        exact drop)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using e
    have last : skip v v.length = true → bit = false := by
      intro drop
      have e := padded v.length (by simp) (by rw [stable v _ _ (Nat.le_refl _)]; exact drop)
      simpa [List.getD_eq_getElem?_getD] using e
    rw [snoc, List.append_assoc, List.length_append, List.length_singleton, step]
    simp only [ih _ prefixValid]
    cases h : skip v v.length with
    | true => simp [last h]
    | false => simp [List.getD_eq_getElem?_getD]
  have rev (xs : List Bool) : P xs.reverse := by
    induction xs with
    | nil =>
      intro t _
      simp [empty, initial]
    | cons bit rest ih =>
      rw [List.reverse_cons]
      exact extend _ bit ih
  have all : P x := by simpa only [List.reverse_reverse] using rev x.reverse
  exact all tail valid

end Shor.VE2.Native.M1
