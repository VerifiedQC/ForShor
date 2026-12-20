import ForShor.Extensions.VE2.HeapJoint

/- Source-operation multiplicities, before native lowering. -/
namespace Shor.VE2.HeapBudget

open Leaf (rec60)
open Leaf.HeapProfile (Column scan profile)

/-- `padX` is the subset of pads whose output is initialized to one. -/
structure Events where
  full : ℕ
  half : ℕ
  shortcut : ℕ
  pad : ℕ
  padX : ℕ
  deriving DecidableEq

/-- Full and half count sum groups, even when there is no carry destination. -/
def groups (h K : ℕ) : Events :=
  let full := (h - 1) / 2
  let u := K % 2
  ⟨full, h / 2 - full, if h = 0 then 0 else u,
    if h = 0 then 1 else 0, if h = 0 then u else 0⟩

/-- Annotate the existing scan in LSB order. Tag the top before reversing. -/
def rows : List Column → ℕ → List (Bool × Events)
  | [], _ => []
  | c :: cs, K => (cs.isEmpty, groups c.height K) :: rows cs (K / 2)

/-- One row against the actual column in `HeapSweep.sweep`, including top consumption. -/
theorem groups_spec (top : Bool) (xs : List Bool) (K : ℕ) :
    let g := groups xs.length K
    let col := HeapColumn.column top (K % 2 == 1) xs
    col.fullAnds = (if top then 0 else g.full) ∧
    col.halfAnds = (if top then 0 else g.half) ∧
    col.garbage.length = g.shortcut + 3 * g.full + 2 * g.half ∧
    g.shortcut + g.padX = K % 2 ∧ g.padX ≤ g.pad := by
  intro g col
  have bit : (K % 2 == 1).toNat = K % 2 := by
    have parity : K % 2 = 0 ∨ K % 2 = 1 := by omega
    rcases parity with eq | eq <;> simp [eq]
  obtain ⟨hf, hh, _, _, hg⟩ := (HeapColumn.column_spec top (K % 2 == 1) xs).2
  rw [bit] at hg
  refine ⟨hf, hh, hg, ?_⟩
  by_cases empty : xs.length = 0 <;> simp [g, groups, empty] <;> omega

/-- The next row sees precisely the carry queue used by the sweep. -/
theorem rows_step (entries incoming : List Bool) (rest : List (List Bool)) (K : ℕ) :
    let xs := entries ++ incoming
    let col := HeapColumn.column rest.isEmpty (K % 2 == 1) xs
    rows (scan (fun h => h / 2) ((entries :: rest).map List.length) K incoming.length) K =
      (rest.isEmpty, groups xs.length K) ::
        rows (scan (fun h => h / 2) (rest.map List.length) (K / 2) col.carries.length) (K / 2) := by
  cases rest with
  | nil =>
    change [(true, groups (entries.length + incoming.length) K)] =
      [(true, groups (entries ++ incoming).length K)]
    rw [List.length_append]
  | cons next tail =>
    let h := entries.length + incoming.length
    let b := h / 2 + (if K % 2 = 1 ∧ 0 < h then 1 else 0)
    let col := HeapColumn.column false (K % 2 == 1) (entries ++ incoming)
    have carry : col.carries.length = b := by
      have hc := (HeapLedger.column_balance false (entries ++ incoming) K).2.1
      simp only [List.length_append] at hc
      exact hc
    let more := scan (fun n => n / 2) ((next :: tail).map List.length) (K / 2) b
    have tag : more.isEmpty = false := by
      cases tail <;> rfl
    change (more.isEmpty, groups h K) :: rows more (K / 2) =
      (false, groups (entries ++ incoming).length K) ::
        rows (scan (fun n => n / 2) ((next :: tail).map List.length) (K / 2)
          col.carries.length) (K / 2)
    rw [tag, List.length_append, carry] <;> rfl

def total (rs : List (Bool × Events)) (top : Bool) : Events :=
  let es := (rs.filter (fun r => r.1 == top)).map Prod.snd
  ⟨(es.map Events.full).sum, (es.map Events.half).sum,
    (es.map Events.shortcut).sum, (es.map Events.pad).sum, (es.map Events.padX).sum⟩

/-- Observe each input queue before the sweep consumes it. Only the observation
    uses a length; the recursive call receives the actual ordered carry bits. -/
def sweepRows : List (List Bool) → List Bool → ℕ → List (Bool × Events)
  | [], _, _ => []
  | entries :: rest, incoming, K =>
    let xs := entries ++ incoming
    let col := HeapColumn.column rest.isEmpty (K % 2 == 1) xs
    (rest.isEmpty, groups xs.length K) :: sweepRows rest col.carries (K / 2)

private theorem ands_cons (top : Bool) (g : Events) (rs : List (Bool × Events)) :
    (total ((top, g) :: rs) false).full + (total ((top, g) :: rs) false).half =
      (if top then 0 else g.full) + (if top then 0 else g.half) +
        ((total rs false).full + (total rs false).half) := by
  cases top <;> simp [total, List.filter_cons] <;> omega

/-- The entire tagged list agrees, including the uncharged top groups. The AND
    equation follows independently from the two fields of each concrete column. -/
theorem sweep_events (cols : List (List Bool)) (incoming : List Bool) (K : ℕ) :
    let rs := sweepRows cols incoming K
    rs = rows (scan (fun h => h / 2) (cols.map List.length) K incoming.length) K ∧
      (total rs false).full + (total rs false).half = (HeapSweep.sweep cols incoming K).ands := by
  induction cols generalizing incoming K with
  | nil => exact ⟨rfl, rfl⟩
  | cons entries rest ih =>
    let xs := entries ++ incoming
    let col := HeapColumn.column rest.isEmpty (K % 2 == 1) xs
    let tail := sweepRows rest col.carries (K / 2)
    have step := ih col.carries (K / 2)
    constructor
    · exact (congrArg (fun rs => (rest.isEmpty, groups xs.length K) :: rs) step.1).trans
        (rows_step entries incoming rest K).symm
    · have head := groups_spec rest.isEmpty xs K
      change (total ((rest.isEmpty, groups xs.length K) :: tail) false).full +
          (total ((rest.isEmpty, groups xs.length K) :: tail) false).half =
        col.fullAnds + col.halfAnds + (HeapSweep.sweep rest col.carries (K / 2)).ands
      rw [ands_cons]
      exact congrArg₂ Nat.add (congrArg₂ Nat.add head.1 head.2.1).symm step.2

/-- Counts of occurrences, independent of the values carried on the copied wires. -/
def copies60 (sign : ℤ) : ℕ :=
  (((List.range rec60.wz).map fun j =>
    HeapCopies.positions rec60.τ rec60.wz rec60.A j sign).map List.length).sum

section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem signed_copies60 : copies60 1 = 1491 ∧ copies60 (-1) = 1451 := by
  unfold copies60
  rw [HeapOrder.signed60.1, HeapOrder.signed60.2]
  decide +kernel

private theorem receipt_events :
    let input := Leaf.HeapProfile.receipt60
    let rs := rows (profile input.1 input.2) input.2
    total rs false = ⟨2838, 70, 67, 0, 0⟩ ∧ total rs true = ⟨27, 0, 0, 0, 0⟩ := by
  decide +kernel

end

theorem events60 (z : ℕ → Bool) :
    let cols := HeapCopies.columns rec60.τ rec60.wz rec60.A z
    let K := (HeapCopies.offset rec60.τ rec60.wz rec60.A).toNat
    let rs := rows (profile (cols.map List.length) K) K
    copies60 1 + copies60 (-1) = (cols.map List.length).sum ∧
    total rs false = ⟨2838, 70, 67, 0, 0⟩ ∧
    total rs true = ⟨27, 0, 0, 0, 0⟩ := by
  intro cols K rs
  have shape := HeapJoint.shape60 z
  have heights : cols.map List.length = Leaf.HeapProfile.receipt60.1 := congrArg Prod.fst shape
  have offset : K = Leaf.HeapProfile.receipt60.2 := congrArg Prod.snd shape
  constructor
  · rw [signed_copies60.1, signed_copies60.2, heights,
      Leaf.HeapProfile.rec60_binding.2.2.2.2.2.1] <;> rfl
  · dsimp only [rs]
    rw [heights, offset]
    exact receipt_events

structure Counts where
  cx : ℕ
  x : ℕ
  forwardAnd : ℕ
  adjointAnd : ℕ
  deriving DecidableEq

/-- Source multiplicities only. `adj` labels the formal adjoint of each source operation. -/
def price (pos negCount : ℕ) (rs : List (Bool × Events)) (adj : Bool) : Counts :=
  let lo := total rs false
  let hi := total rs true
  let cx := pos + negCount + 8 * lo.full + 3 * hi.full + 2 * (lo.half + hi.half) +
    2 * lo.shortcut + hi.shortcut
  let x := negCount + lo.shortcut + hi.shortcut + lo.padX + hi.padX
  let a := lo.full + lo.half
  ⟨cx, x, if adj then 0 else a, if adj then a else 0⟩

theorem total_reverse (rs : List (Bool × Events)) (top : Bool) :
    total rs.reverse top = total rs top := by
  have field (f : Events → ℕ) (xs : List (Bool × Events)) :
      (((xs.reverse.filter (fun r => r.1 == top)).map Prod.snd).map f).sum =
        (((xs.filter (fun r => r.1 == top)).map Prod.snd).map f).sum := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      simp only [List.reverse_cons, List.filter_append, List.map_append, List.sum_append, ih]
      by_cases keep : (r.1 == top) = true <;>
        simp only [List.filter_cons, keep, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero, Nat.add_comm]
  simp only [total, field]

/-- HeapBudget: both directions on the same signed copies and the same sweep.
    Reverse means formal source adjoint, with no claim about a cleanup implementation. -/
theorem heapBudget60 (z : ℕ → Bool) :
    let cols := HeapCopies.columns rec60.τ rec60.wz rec60.A z
    let K := (HeapCopies.offset rec60.τ rec60.wz rec60.A).toNat
    let out := HeapSweep.sweep cols [] K
    let rs := rows (profile (cols.map List.length) K) K
    let fwd := price (copies60 1) (copies60 (-1)) rs false
    let rev := price (copies60 1) (copies60 (-1)) rs.reverse true
    fwd.forwardAnd = out.ands ∧ rev.adjointAnd = out.ands ∧ out.ands = 2908 ∧
    fwd = ⟨26001, 1518, 2908, 0⟩ ∧ rev = ⟨26001, 1518, 0, 2908⟩ := by
  intro cols K out rs fwd rev
  let actual := sweepRows cols [] K
  have traversal : actual = rs ∧ (total actual false).full + (total actual false).half = out.ands :=
    sweep_events cols [] K
  have counts : total actual false = ⟨2838, 70, 67, 0, 0⟩ ∧
      total actual true = ⟨27, 0, 0, 0, 0⟩ := by
    rw [traversal.1]
    exact (events60 z).2
  have forward : fwd.forwardAnd = out.ands := by
    change (total rs false).full + (total rs false).half = out.ands
    rw [← traversal.1]
    exact traversal.2
  have adjoint : rev.adjointAnd = out.ands := by
    change (total rs.reverse false).full + (total rs.reverse false).half = out.ands
    rw [total_reverse]
    exact forward
  refine ⟨forward, adjoint, (HeapJoint.heapJoint60 z).2.2.2.1, ?_⟩
  dsimp only [fwd, rev, price]
  rw [← traversal.1, total_reverse actual false, total_reverse actual true,
    counts.1, counts.2, signed_copies60.1, signed_copies60.2]
  exact ⟨rfl, rfl⟩

end Shor.VE2.HeapBudget
