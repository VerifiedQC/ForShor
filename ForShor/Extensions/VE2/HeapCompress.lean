import Std

namespace Shor.VE2.HeapColumn

/-- One column, in emission order. `y` is the next LSB-first output bit.
    Carries are appended after the next column's entries. Garbage is not reversed. -/
structure Output where
  y : Bool
  carries : List Bool
  garbage : List Bool
  fullAnds : Nat
  halfAnds : Nat

/-- The single AND and final CNOT of heap.py:237–242; the controls are restored. -/
def fullCarry (a b d : Bool) : Bool :=
  ((a != d) && (b != d)) != d

/-- Lines 298–324 after the constant has been handled. The empty default here is zero. -/
def compress (top : Bool) : List Bool → Output
  | [] => ⟨false, [], [], 0, 0⟩
  | [a] => ⟨a, [], [], 0, 0⟩
  | [a, b] =>
      ⟨a != b, if top then [] else [a && b], [a, b], 0, if top then 0 else 1⟩
  | a :: b :: d :: rest =>
      let s := (a != b) != d
      let r := compress top (rest ++ [s])
      { y := r.y
        carries := if top then [] else fullCarry a b d :: r.carries
        garbage := a :: b :: d :: r.garbage
        fullAnds := if top then 0 else 1 + r.fullAnds
        halfAnds := r.halfAnds }
termination_by xs => xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

/-- Lines 285–297 and 318–324. An unconsumed constant supplies the empty output. -/
def column (top u : Bool) (xs : List Bool) : Output :=
  match xs with
  | [] => ⟨u, [], [], 0, 0⟩
  | a :: rest =>
      if u then
        let r := compress top ((!a) :: rest)
        { r with
          carries := if top then [] else a :: r.carries
          garbage := a :: r.garbage }
      else compress top xs

theorem full_value (a b d : Bool) :
    a.toNat + b.toNat + d.toNat =
      ((a != b) != d).toNat + 2 * (fullCarry a b d).toNat := by
  cases a <;> cases b <;> cases d <;> rfl

theorem half_value (a b : Bool) :
    a.toNat + b.toNat = (a != b).toNat + 2 * (a && b).toNat := by
  cases a <;> cases b <;> rfl

theorem shortcut_value (a : Bool) :
    a.toNat + 1 = (!a).toNat + 2 * a.toNat := by
  cases a <;> rfl

/-- Counts refer to the forward ANDs, not to the number of true carry bits.
    Even at top the XOR groups consume inputs and generate garbage. -/
def ColumnLaw (top u : Bool) (xs : List Bool) (r : Output) : Prop :=
  let h := xs.length
  let n := xs.count true + u.toNat
  let extra := if h = 0 then 0 else u.toNat
  let full := (h - 1) / 2
  let half := h / 2 - full
  (if top then r.y.toNat = n % 2 ∧ r.carries = []
   else n = r.y.toNat + 2 * r.carries.count true) ∧
  r.fullAnds = (if top then 0 else full) ∧
  r.halfAnds = (if top then 0 else half) ∧
  r.fullAnds + r.halfAnds = (if top then 0 else h / 2) ∧
  r.carries.length = (if top then 0 else h / 2 + extra) ∧
  r.garbage.length = extra + 3 * full + 2 * half

private theorem count_bit (a : Bool) (xs : List Bool) :
    (a :: xs).count true = a.toNat + xs.count true := by
  rw [List.count_cons]
  cases a <;> simp <;> omega

theorem compress_spec (top : Bool) (xs : List Bool) :
    ColumnLaw top false xs (compress top xs) := by
  match xs with
  | [] => cases top <;> simp [compress, ColumnLaw]
  | [a] => cases top <;> cases a <;> simp [compress, ColumnLaw]
  | [a, b] =>
      rw [compress]
      have gate := half_value a b
      cases top with
      | false => simpa [ColumnLaw, count_bit] using gate
      | true =>
          have bit : (a != b).toNat < 2 := by cases a <;> cases b <;> decide
          have parity : (a != b).toNat = (a.toNat + b.toNat) % 2 := by omega
          simpa [ColumnLaw, count_bit] using parity
  | a :: b :: d :: rest =>
      -- The queued sum has the same weight as each head; only the carry doubles.
      have ih := compress_spec top (rest ++ [(a != b) != d])
      have gate := full_value a b d
      rw [compress]
      cases top <;>
        simp only [ColumnLaw, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_cons, List.length_nil, List.count_append, count_bit, List.count_nil] at ih ⊢ <;>
        simp at ih gate ⊢ <;> omega
termination_by xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

/-- A prefix ending in the queued sum also witnesses the prefix before that sum. -/
private theorem take_before_sum (rest : List Bool) (s : Bool) (g : List Bool)
    (h : g.take (rest ++ [s]).length = rest ++ [s]) :
    g.take rest.length = rest := by
  induction rest generalizing g with
  | nil => rfl
  | cons a rest ih =>
      cases g with
      | nil => simp at h
      | cons b g =>
          change b :: g.take (rest ++ [s]).length = a :: (rest ++ [s]) at h
          obtain ⟨head, tail⟩ := List.cons.inj h
          change b :: g.take rest.length = a :: rest
          rw [head, ih g tail]

theorem compress_garbage_prefix (top : Bool) (xs : List Bool) (h : 2 ≤ xs.length) :
    (compress top xs).garbage.take xs.length = xs := by
  match xs, h with
  | [], h => simp at h
  | [a], h => simp at h
  | [a, b], _ => simp [compress]
  | a :: b :: d :: rest, _ =>
      rw [compress]
      let s := (a != b) != d
      change a :: b :: d :: (compress top (rest ++ [s])).garbage.take rest.length =
        a :: b :: d :: rest
      -- A triple alone leaves a singleton, outside the induction hypothesis.
      by_cases empty : rest = []
      · subst rest
        rfl
      · have child : 2 ≤ (rest ++ [s]).length := by
          cases rest with
          | nil => exact False.elim (empty rfl)
          | cons x tail => simp <;> omega
        have ih := compress_garbage_prefix top (rest ++ [s]) child
        rw [take_before_sum rest s _ ih]
termination_by xs.length
decreasing_by simp_wf <;> (try simp) <;> omega

end Shor.VE2.HeapColumn
