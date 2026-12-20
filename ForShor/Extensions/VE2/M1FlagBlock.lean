import Std

namespace Shor.VE2.Native.M1

/-- The flag itself is retained; the next `count` slots, but not necessarily
the one after them, are auxiliary. This cut is independent of the window width. -/
theorem flag_block_bits {mask pre tail : List Bool} {flag count : Nat}
    (atFlag : flag = pre.length)
    (block : mask = pre ++ false :: (List.replicate count true ++ tail)) :
    mask[flag]? = some false ∧
      ∀ j, flag + 1 ≤ j → j < flag + 1 + count → mask[j]? = some true := by
  subst flag mask
  constructor
  · rw [List.getElem?_append_right (Nat.le_refl pre.length), Nat.sub_self]
    rfl
  · intro j lo hi
    rw [List.getElem?_append_right (by omega)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j - pre.length ≠ 0 by omega)
    rw [hk, List.getElem?_cons_succ, List.getElem?_append_left (by
      rw [List.length_replicate]; omega), List.getElem?_replicate, ite_eq_left (by omega)]

end Shor.VE2.Native.M1
