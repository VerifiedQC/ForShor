import ForShor.Extensions.VE2.HeapSweep
import ForShor.Extensions.VE2.HeapProfile60

namespace Shor.VE2.HeapLedger

open Shor.VE2.Leaf

/-- A top column still consumes inputs and emits garbage, but has no outgoing wires. -/
theorem column_balance (top : Bool) (xs : List Bool) (K : Nat) :
    let col := HeapColumn.column top (K % 2 == 1) xs
    let h := xs.length
    let absorb := if K % 2 = 1 ∧ 0 < h then 1 else 0
    let pad := if h = 0 then 1 else 0
    let fresh := if top then h / 2 + absorb + pad else 2 * (h / 2 + absorb) + pad
    col.fullAnds + col.halfAnds = (if top then 0 else h / 2) ∧
      col.carries.length = (if top then 0 else h / 2 + absorb) ∧
      h + fresh = 1 + col.garbage.length + col.carries.length := by
  have bit : (K % 2 == 1).toNat = K % 2 := by
    have parity : K % 2 = 0 ∨ K % 2 = 1 := by omega
    rcases parity with eq | eq <;> simp [eq]
  have extra : (if xs.length = 0 then 0 else (K % 2 == 1).toNat) =
      (if K % 2 = 1 ∧ 0 < xs.length then 1 else 0) := by
    rw [bit]
    split <;> split <;> omega
  obtain ⟨ha, hc, hg⟩ := (HeapColumn.column_spec top (K % 2 == 1) xs).2.2.2
  rw [extra] at hc hg
  refine ⟨ha, hc, ?_⟩
  -- Padding supplies the output wire even when there were no inputs.
  have height : xs.length + (if xs.length = 0 then 1 else 0) =
      1 + xs.length / 2 + (xs.length - 1) / 2 := by
    split <;> omega
  rw [hg, hc]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- An incoming queue is consumed only when at least one column remains. -/
theorem sweep_scan_balance (cols : List (List Bool)) (incoming : List Bool) (K : Nat) :
    let out := HeapSweep.sweep cols incoming K
    let e := cols.map List.length
    let rows := HeapProfile.scan (fun h => h / 2) e K incoming.length
    out.ands = (rows.map HeapProfile.Column.ands).sum ∧
      out.garbage.length + e.length =
        (if cols.isEmpty then 0 else incoming.length) + e.sum +
          (rows.map HeapProfile.Column.fresh).sum := by
  induction cols generalizing incoming K with
  | nil => simp [HeapSweep.sweep, HeapProfile.scan]
  | cons entries rest ih =>
    let h := entries.length + incoming.length
    let b := h / 2 + (if K % 2 = 1 ∧ 0 < h then 1 else 0)
    let pad := if h = 0 then 1 else 0
    have head := column_balance rest.isEmpty (entries ++ incoming) K
    simp only [List.length_append] at head
    cases rest with
    | nil =>
      let col := HeapColumn.column true (K % 2 == 1) (entries ++ incoming)
      change col.fullAnds + col.halfAnds = 0 ∧ col.carries.length = 0 ∧
        entries.length + incoming.length + (b + pad) =
          1 + col.garbage.length + col.carries.length at head
      obtain ⟨ha, hc, hg⟩ := head
      change col.fullAnds + col.halfAnds + 0 = [0].sum ∧
        (col.garbage ++ []).length + 1 = incoming.length + [entries.length].sum + [b + pad].sum
      simp only [List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact ⟨ha, by omega⟩
    | cons next tail =>
      let col := HeapColumn.column false (K % 2 == 1) (entries ++ incoming)
      change col.fullAnds + col.halfAnds = h / 2 ∧ col.carries.length = b ∧
        entries.length + incoming.length + (2 * b + pad) =
          1 + col.garbage.length + col.carries.length at head
      obtain ⟨ha, hc, hg⟩ := head
      let es := (next :: tail).map List.length
      let out := HeapSweep.sweep (next :: tail) col.carries (K / 2)
      let rows := HeapProfile.scan (fun n => n / 2) es (K / 2) b
      -- Only the scan sees the length; the sweep receives the actual carry bits.
      have step := ih col.carries (K / 2)
      simp only [hc] at step
      change out.ands = (rows.map HeapProfile.Column.ands).sum ∧
        out.garbage.length + es.length = b + es.sum + (rows.map HeapProfile.Column.fresh).sum at step
      change col.fullAnds + col.halfAnds + out.ands =
          (h / 2 :: rows.map HeapProfile.Column.ands).sum ∧
        (col.garbage ++ out.garbage).length + (es.length + 1) =
          incoming.length + (entries.length :: es).sum +
            ((2 * b + pad) :: rows.map HeapProfile.Column.fresh).sum
      constructor
      · rw [List.sum_cons, ha, step.1]
      · have tailBalance := step.2
        simp only [List.length_append, List.sum_cons] at tailBalance ⊢
        omega

/-- HeapLedger: both counts refer to the same sweep with an empty initial queue. -/
theorem sweep_census (cols : List (List Bool)) (K : Nat) :
    let out := HeapSweep.sweep cols [] K
    (out.ands, out.garbage.length) = HeapProfile.census (cols.map List.length) K := by
  have balance := sweep_scan_balance cols [] K
  apply Prod.ext
  · exact balance.1
  · have charge : (if cols.isEmpty then 0 else ([] : List Bool).length) = 0 := by
      cases cols <;> rfl
    have wires := balance.2
    rw [charge, Nat.zero_add] at wires
    exact Nat.add_right_cancel (wires.trans (HeapProfile.garbage_exact (cols.map List.length) K).symm)

/-- The ordered rec60 receipt fixes only the input shape and offset. -/
theorem sweep_rec60 (cols : List (List Bool)) (K : Nat)
    (hcols : cols.map List.length = HeapProfile.receipt60.1)
    (hK : K = HeapProfile.receipt60.2) :
    let out := HeapSweep.sweep cols [] K
    cols.length = 117 ∧ (out.ands, out.garbage.length) = (2908, 8802) := by
  have binding := HeapProfile.rec60_binding
  constructor
  · calc
      cols.length = (cols.map List.length).length := by rw [List.length_map]
      _ = HeapProfile.receipt60.1.length := congrArg List.length hcols
      _ = rec60.A := binding.2.2.2.2.1
      _ = 117 := binding.2.2.1
  · have counts := HeapProfile.rec60_census.1
    rw [binding.2.2.2.1, ← hcols, ← hK] at counts
    exact (sweep_census cols K).trans counts

theorem rec60_inputs_exist :
    ∃ (cols : List (List Bool)) (K : Nat),
      cols.map List.length = HeapProfile.receipt60.1 ∧ K = HeapProfile.receipt60.2 := by
  refine ⟨HeapProfile.receipt60.1.map (fun n => List.replicate n false),
    HeapProfile.receipt60.2, ?_, rfl⟩
  simp [List.map_map, Function.comp_def]

end Shor.VE2.HeapLedger
