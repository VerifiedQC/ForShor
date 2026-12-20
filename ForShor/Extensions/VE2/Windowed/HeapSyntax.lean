import ForShor.Extensions.VE2.FamilyLease

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.HeapState
open Borrowed Leaf NativeBody BasisTrace

def Emits (o : NOp) : Prop :=
  match o with
  | .x _ | .cx _ _ | .and _ _ _ true true => True
  | _ => False

private def WordOK (p : NProg) : Prop := ∀ o ∈ p, Emits o

private theorem appendOK {p q : NProg} (hp : WordOK p) (hq : WordOK q) :
    WordOK (p ++ q) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact hp o h
  · exact hq o h

private theorem pushOK (q n : ℕ) (inv : Bool) : WordOK (Wired.push q n inv) := by
  cases inv <;> simp [Wired.push, WordOK, List.forall_mem_cons, Emits]

private theorem copiesOK (es : List Wired.Entry) (n : ℕ) : WordOK (Wired.copies es n) := by
  induction es generalizing n with
  | nil => simp [Wired.copies, WordOK]
  | cons e es ih =>
    rw [Wired.copies]
    exact appendOK (pushOK e.1 n e.2.2) (ih (n+1))

private theorem compressOK (top : Bool) (xs : List ℕ) (n : ℕ) :
    WordOK (Wired.compress top xs n).prog := by
  induction xs, n using Wired.compress.induct top with
  | case1 n => simp [Wired.compress, WordOK]
  | case2 a n => simp [Wired.compress, WordOK]
  | case3 a b n =>
    rw [Wired.compress]
    cases top <;> simp [Wired.half, HeapHalf.word, WordOK, List.forall_mem_cons, Emits]
  | case4 a b c xs n ih =>
    rw [Wired.compress]
    refine appendOK ?_ ih
    cases top <;> simp [Wired.full, HeapFullAdder.program, WordOK, List.forall_mem_cons, Emits]

private theorem columnOK (top u : Bool) (xs : List ℕ) (n : ℕ) :
    WordOK (Wired.column top u xs n).prog := by
  cases xs with
  | nil => cases u <;> simp [Wired.column, Wired.pad, WordOK, List.forall_mem_cons, Emits]
  | cons a rest =>
    cases u with
    | false => exact compressOK top (a :: rest) n
    | true =>
      refine appendOK (p := Wired.shortcut top a n) ?_
        (compressOK top (n :: rest) (Wired.advance top n))
      cases top <;> simp [Wired.shortcut, Wired.push, WordOK, List.forall_mem_cons, Emits]

private theorem sweepOK (cols : List (List ℕ)) (cin : List ℕ) (K n : ℕ) :
    WordOK (Wired.sweep cols cin K n).prog := by
  induction cols generalizing cin K n with
  | nil => simp [Wired.sweep, WordOK]
  | cons es rest ih =>
    let c := Wired.column rest.isEmpty (K%2 == 1) (es ++ cin) n
    rw [Wired.sweep]
    exact appendOK (columnOK rest.isEmpty (K%2 == 1) (es ++ cin) n)
      (ih c.carries (K/2) c.next)

theorem directSyntax (τ : ℚ) (wz A : ℕ) :
    ∀ o ∈ (direct τ wz A).prog, Emits o := by
  let es := Wired.plan (zWire wz) τ wz A
  exact appendOK (copiesOK es wz) (sweepOK (Wired.queues es wz A) []
    (HeapCopies.offset τ wz A).toNat (wz + es.length))

#print axioms directSyntax

end Shor.VE2.Native.GeneralLeaf.HeapState
