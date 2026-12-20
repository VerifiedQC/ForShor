import ForShor.Extensions.VE2.HeapCopies
import ForShor.Extensions.VE2.HeapLiterals
import ForShor.Extensions.VE2.HeapOrder
import ForShor.Extensions.VE2.HeapLedger
import ForShor.Extensions.VE2.HeapSemantic

namespace Shor.VE2.HeapJoint

open Leaf (rec60)

private theorem sum_counts_split (js : List ℕ) (p n : ℕ → List ℕ) (c : ℕ) :
    (js.map fun j => (p j).count c + (n j).count c).sum =
      ((js.map p).map fun xs => xs.count c).sum +
      ((js.map n).map fun xs => xs.count c).sum := by
  induction js with
  | nil => rfl
  | cons j tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact add_add_add_comm _ _ _ _

private theorem entries60 (z : ℕ → Bool) (c : ℕ) :
    (HeapCopies.entries rec60.τ rec60.wz rec60.A z c).length =
      (HeapOrder.pos60.map fun xs => xs.count c).sum +
      (HeapOrder.neg60.map fun xs => xs.count c).sum := by
  refine (HeapCopies.entries_length rec60.τ rec60.wz rec60.A z c).trans ?_
  refine (sum_counts_split (List.range rec60.wz)
    (fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j 1)
    (fun j => HeapCopies.positions rec60.τ rec60.wz rec60.A j (-1)) c).trans ?_
  rw [HeapOrder.signed60.1, HeapOrder.signed60.2]

private def height60 (c : ℕ) : ℕ :=
  (HeapOrder.pos60.map fun xs => xs.count c).sum +
  (HeapOrder.neg60.map fun xs => xs.count c).sum

-- Slice the indices before mapping, so each decision counts only 13 columns.
private abbrev block60 (i : ℕ) : Prop :=
  (((List.range 117).drop i).take 13).map height60 =
    (Leaf.HeapProfile.receipt60.1.drop i).take 13

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem block000 : block60 0 := by decide +kernel
private theorem block013 : block60 13 := by decide +kernel
private theorem block026 : block60 26 := by decide +kernel
private theorem block039 : block60 39 := by decide +kernel
private theorem block052 : block60 52 := by decide +kernel
private theorem block065 : block60 65 := by decide +kernel
private theorem block078 : block60 78 := by decide +kernel
private theorem block091 : block60 91 := by decide +kernel
private theorem block104 : block60 104 := by decide +kernel

end

private theorem prependBlock {xs ys : List ℕ} {f : ℕ → ℕ} (i : ℕ)
    (front : ((xs.drop i).take 13).map f = (ys.drop i).take 13)
    (rest : (xs.drop (i + 13)).map f = ys.drop (i + 13)) :
    (xs.drop i).map f = ys.drop i := by
  have back : ((xs.drop i).drop 13).map f = (ys.drop i).drop 13 := by
    simpa only [List.drop_drop, Nat.add_comm] using rest
  rw [← List.take_append_drop 13 (xs.drop i), List.map_append, front, back,
    List.take_append_drop]

private theorem literal_lengths60 :
    ((List.range 117).map fun c =>
      (HeapOrder.pos60.map fun xs => xs.count c).sum +
      (HeapOrder.neg60.map fun xs => xs.count c).sum) = Leaf.HeapProfile.receipt60.1 := by
  have h : ((List.range 117).drop 0).map height60 = Leaf.HeapProfile.receipt60.1.drop 0 := by
    refine prependBlock 0 block000 ?_
    refine prependBlock 13 block013 ?_
    refine prependBlock 26 block026 ?_
    refine prependBlock 39 block039 ?_
    refine prependBlock 52 block052 ?_
    refine prependBlock 65 block065 ?_
    refine prependBlock 78 block078 ?_
    refine prependBlock 91 block091 ?_
    refine prependBlock 104 block104 ?_
    rfl
  simp only [List.drop_zero] at h
  exact h

theorem shape60 (z : ℕ → Bool) :
    let cols := HeapCopies.columns rec60.τ rec60.wz rec60.A z
    let K := (HeapCopies.offset rec60.τ rec60.wz rec60.A).toNat
    (cols.map List.length, K) = Leaf.HeapProfile.receipt60 := by
  intro cols K
  apply Prod.ext
  · change (HeapCopies.columns rec60.τ rec60.wz rec60.A z).map List.length =
      Leaf.HeapProfile.receipt60.1
    simp only [HeapCopies.columns, List.map_map]
    have lengths : List.length ∘ HeapCopies.entries rec60.τ rec60.wz rec60.A z = height60 :=
      funext (entries60 z)
    refine (congrArg (fun f : ℕ → ℕ => (List.range rec60.A).map f) lengths).trans ?_
    exact (congrArg (fun a : ℕ => (List.range a).map height60)
      Leaf.HeapProfile.rec60_binding.2.2.1).trans literal_lengths60
  · refine (congrArg Int.toNat HeapOrder.offset60).trans ?_
    rfl

/-- HeapJoint: the receipt, arithmetic and both counts refer to one concrete sweep. -/
theorem heapJoint60 (z : ℕ → Bool) :
    let cols := HeapCopies.columns rec60.τ rec60.wz rec60.A z
    let K := (HeapCopies.offset rec60.τ rec60.wz rec60.A).toNat
    let out := HeapSweep.sweep cols [] K
    (cols.map List.length, K) = Leaf.HeapProfile.receipt60 ∧
      out.bits.length = 117 ∧
      HeapSweep.value out.bits = Leaf.encY rec60.τ rec60.wz rec60.A z ∧
      out.ands = 2908 ∧ out.garbage.length = 8802 := by
  intro cols K out
  have shape := shape60 z
  have counts := (HeapLedger.sweep_rec60 cols K
    (congrArg Prod.fst shape) (congrArg Prod.snd shape)).2
  have semantic := HeapSemantic.rec60_sweep_eq_encY z z
  have components := Prod.mk.inj counts
  exact ⟨shape, semantic.1, semantic.2.1, components⟩

end Shor.VE2.HeapJoint
