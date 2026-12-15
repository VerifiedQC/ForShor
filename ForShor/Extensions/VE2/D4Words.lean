import ForShor.Extensions.VE2.D4ReceiptData
import ForShor.Extensions.VE2.D4Selected

namespace Shor.VE2.Native.D4.Receipt
open Interpolation Leaf

def paths : ℕ → Tree → List (List ℕ)
  | 0, _ => []
  | _+1, .leaf _ _ => [[]]
  | n+1, .node _ es =>
    es.zipIdx.flatMap fun (e,i) => (paths n e.2).map (i :: ·)

abbrev Step := Shape × List ℤ
abbrev Code := Rec × List Step

def Grid.step (g : Grid) (i : ℕ) : Step := (⟨g.k,g.m,g.child⟩, g.forms.getD i [])

def Book.codes (b : Book) : List (Option Code) :=
  b.entries.map fun (path,r) => do
    let a ← selected31Records[r.index]?
    match path with
    | [i] => some (a,[b.outer.step i])
    | [i,j] => some (a,[b.outer.step i,b.inner.step j])
    | _ => none

def codes : ℕ → Tree → List Code
  | 0, _ => []
  | _+1, .leaf r _ => [(r,[])]
  | n+1, .node s es => es.flatMap fun e =>
      (codes n e.2).map fun c => (c.1,(s,e.1.form)::c.2)

abbrev Words (α : Type) := Rec × (α → ℕ → Bool) × (α → ℕ → Bool)

def view {α : Type} (r : Row α) : Words α := (r.r,r.x,r.z)

def evaluate (v : Args) (op : Step) : Args :=
  let f := op.1.eval op.2
  ⟨f v.x,f v.y,f v.z⟩

def interpret {α : Type} (p : Bool) (d : α → Args) (c : Code) : Words α :=
  let v := fun a => c.2.foldl evaluate (d a)
  (c.1, fun a => bits ((v a).left p), fun a => bits ((v a).right p))

theorem interpreted {α : Type} (p : Bool) (n : ℕ) (t : Tree) (d : α → Args) :
    (Tree.rows p n t d).map view = (codes n t).map (interpret p d) := by
  induction n generalizing d t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | leaf => rfl
    | node s es =>
      rw [Tree.rows, codes, List.map_flatMap, List.map_flatMap]
      apply congrArg (fun f => es.flatMap f)
      funext e
      simp only [ih, List.map_map]
      rfl

def Book.expected {α : Type} (b : Book) (d : α → Args) :=
  b.codes.map (Option.map (interpret (b.role != 2) d))

abbrev Triple := ℕ × ℕ × ℕ
abbrev Pair := ℕ × ℕ
def u1 (v : Triple) : Args := ⟨v.2.1,v.1,v.2.2⟩
def u2 (v : Pair) : Args := ⟨v.1,0,v.2⟩
def u5 (v : Triple) : Args := ⟨v.1,v.2.1,v.2.2⟩

def Matches {α : Type} (b : Book) (d : α → Args) (tree : Tree) (rows : List (Row α)) :=
  paths 3 tree = b.entries.map Prod.fst ∧
  rows.map (fun r => some (view r)) = b.expected d

private theorem of_codes {α : Type} (b : Book) (d : α → Args) (t : Tree)
    (hp : paths 3 t = b.entries.map Prod.fst) (hc : (codes 3 t).map some = b.codes) :
    Matches b d t (Tree.rows (b.role != 2) 3 t d) := by
  refine ⟨hp, ?_⟩
  rw [Book.expected, ← hc, List.map_map]
  have e := congrArg (List.map some) (interpreted (b.role != 2) 3 t d)
  simp only [List.map_map] at e
  exact e

section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem words1 : Matches book1 u1 tree1 (Tree.rows true 3 tree1 u1) :=
  of_codes book1 u1 tree1 (by decide +kernel) rfl
theorem words2 : Matches book2 u2 tree2 (Tree.rows false 3 tree2 u2) :=
  of_codes book2 u2 tree2 (by decide +kernel) rfl
theorem words5 : Matches book5 u5 tree5 (Tree.rows true 3 tree5 u5) :=
  of_codes book5 u5 tree5 (by decide +kernel) rfl

theorem ordered_indices : ([book1,book2,book5].flatMap fun b => b.entries.map fun e => e.2.index) =
    List.range selected31Records.length := by decide +kernel

#print axioms interpreted
#print axioms words1
#print axioms words2
#print axioms words5
#print axioms ordered_indices
end
end Shor.VE2.Native.D4.Receipt
