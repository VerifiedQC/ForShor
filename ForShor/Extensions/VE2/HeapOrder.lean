import ForShor.Extensions.VE2.HeapCopies
import ForShor.Extensions.VE2.HeapLiterals

namespace Shor.VE2.HeapOrder

open Shor.AF.Kick
open Leaf (rec60)

set_option maxRecDepth 100000

-- Evaluate the rational encoder only here, before enumerating any digits.
set_option maxHeartbeats 4000000 in
theorem encoded60 :
    (List.range rec60.wz).map (Leaf.encC rec60.τ rec60.wz rec60.A) = words60 := by
  decide +kernel

private def pairOfWord : ℕ → List ℕ × List ℕ := fun w =>
  let rows := rowsOfK ((w : ℤ) % (2 : ℤ) ^ rec60.A).toNat rec60.A 0
  ((rows.filter fun r => r.2 == 1).map Prod.fst,
   (rows.filter fun r => r.2 == -1).map Prod.fst)

-- Slice the input *before* mapping. Each check visits seven words and compares
-- against the same slice of the already paired receipt, including inner order.
private abbrev sevenRows (start : ℕ) : Prop :=
  ((words60.drop start).take 7).map pairOfWord = ((pos60.zip neg60).drop start).take 7

section
set_option maxHeartbeats 4000000

private theorem rows00 : sevenRows 0 := by decide +kernel
private theorem rows07 : sevenRows 7 := by decide +kernel
private theorem rows14 : sevenRows 14 := by decide +kernel
private theorem rows21 : sevenRows 21 := by decide +kernel
private theorem rows28 : sevenRows 28 := by decide +kernel
private theorem rows35 : sevenRows 35 := by decide +kernel
private theorem rows42 : sevenRows 42 := by decide +kernel
private theorem rows49 : sevenRows 49 := by decide +kernel
private theorem rows56 : sevenRows 56 := by decide +kernel
private theorem rows63 : sevenRows 63 := by decide +kernel
private theorem rows70 : sevenRows 70 := by decide +kernel

end

private theorem prependSeven {α β : Type} {xs : List α} {ys : List β} {f : α → β}
    (i : ℕ) (front : ((xs.drop i).take 7).map f = (ys.drop i).take 7)
    (rest : (xs.drop (i + 7)).map f = ys.drop (i + 7)) :
    (xs.drop i).map f = ys.drop i := by
  have back : ((xs.drop i).drop 7).map f = (ys.drop i).drop 7 := by
    simpa only [List.drop_drop, Nat.add_comm] using rest
  rw [← List.take_append_drop 7 (xs.drop i), List.map_append, front, back,
    List.take_append_drop]

theorem sparse60 :
    (words60.map fun (w : ℕ) =>
      let rows := rowsOfK ((w : ℤ) % (2 : ℤ) ^ rec60.A).toNat rec60.A 0
      ((rows.filter fun r => r.2 == 1).map Prod.fst,
       (rows.filter fun r => r.2 == -1).map Prod.fst)) = pos60.zip neg60 := by
  have h : (words60.drop 0).map pairOfWord = (pos60.zip neg60).drop 0 := by
    refine prependSeven 0 rows00 ?_
    refine prependSeven 7 rows07 ?_
    refine prependSeven 14 rows14 ?_
    refine prependSeven 21 rows21 ?_
    refine prependSeven 28 rows28 ?_
    refine prependSeven 35 rows35 ?_
    refine prependSeven 42 rows42 ?_
    refine prependSeven 49 rows49 ?_
    refine prependSeven 56 rows56 ?_
    refine prependSeven 63 rows63 ?_
    refine prependSeven 70 rows70 ?_
    rfl
  change words60.map pairOfWord = pos60.zip neg60
  simpa only [List.drop_zero] using h

-- Check conversion at a variable index, not by normalizing a concrete table.
private theorem mapVia {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → β} {g : β → γ} {t : α → γ}
    (h : xs.map f = ys) (ht : ∀ x, t x = g (f x)) : xs.map t = ys.map g := by
  have heq : t = g ∘ f := funext ht
  rw [heq, ← List.map_map, h]

theorem ordered_pairs60 :
    ((List.range rec60.wz).map fun j =>
      (HeapCopies.positions rec60.τ rec60.wz rec60.A j 1,
       HeapCopies.positions rec60.τ rec60.wz rec60.A j (-1))) = pos60.zip neg60 := by
  refine Eq.trans ?_ sparse60
  apply mapVia encoded60
  intro j
  rfl

theorem projections60 :
    (pos60.zip neg60).map Prod.fst = pos60 ∧
    (pos60.zip neg60).map Prod.snd = neg60 := by
  exact ⟨rfl, rfl⟩

theorem signed60 :
    ((List.range rec60.wz).map fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j 1) =
      pos60 ∧
    ((List.range rec60.wz).map fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j (-1)) =
      neg60 := by
  constructor
  · refine Eq.trans ?_ projections60.1
    apply mapVia ordered_pairs60
    intro j
    rfl
  · refine Eq.trans ?_ projections60.2
    apply mapVia ordered_pairs60
    intro j
    rfl

set_option maxHeartbeats 4000000 in
theorem correction60 :
    (-(neg60.map fun xs => (xs.map fun i => (2 : ℤ) ^ i).sum).sum) % (2 : ℤ) ^ rec60.A =
      k60 := by
  decide +kernel

theorem offset60 : HeapCopies.offset rec60.τ rec60.wz rec60.A = k60 := by
  unfold HeapCopies.offset
  refine Eq.trans ?_ correction60
  apply congrArg (fun sums : List ℤ => (-sums.sum) % (2 : ℤ) ^ rec60.A)
  apply mapVia signed60.2
  intro j
  rfl

/-- HeapOrder: U2 definition 117, code[0], program 60. Both axes retain list order. -/
theorem heapOrder60 :
    rec60.role = 2 ∧ rec60.wz = 77 ∧ rec60.A = 117 ∧
    pos60.length = 77 ∧ neg60.length = 77 ∧
    ((List.range rec60.wz).map fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j 1) =
      pos60 ∧
    ((List.range rec60.wz).map fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j (-1)) =
      neg60 ∧
    HeapCopies.offset rec60.τ rec60.wz rec60.A = k60 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, signed60.1, signed60.2, offset60⟩

/-- Exchanging just the first two coefficient pairs changes the observed table. -/
theorem swap01_ne60 :
    let xs := (List.range rec60.wz).map fun j =>
      (HeapCopies.positions rec60.τ rec60.wz rec60.A j 1,
       HeapCopies.positions rec60.τ rec60.wz rec60.A j (-1))
    (xs.take 2).reverse ++ xs.drop 2 ≠ xs := by
  refine (congrArg (fun xs : List (List ℕ × List ℕ) =>
    (xs.take 2).reverse ++ xs.drop 2 ≠ xs) ordered_pairs60).mpr ?_
  decide +kernel

end Shor.VE2.HeapOrder
