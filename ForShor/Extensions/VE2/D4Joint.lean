import ForShor.Extensions.VE2.D4Words
import ForShor.Extensions.VE2.D4Resource

namespace Shor.VE2.Native.D4.Receipt
open Interpolation TreePeak TCount RunLayout

/-- The two prices, ordered source positions, signed functions and full records
are constrained by the same book. No requirement on a site's gate action. -/
structure Joint {α : Type} (b : Book) (d : α → Args) (tree : Tree) (rows : List (Row α))
    (role q t : ℕ) (s : Summary) (cost : ℕ) : Prop where
  key : (b.role,b.root.q,b.root.t) = (role,q,t)
  annotations : (b.root.s,b.root.cost) = (s,cost)
  valid : b.valid = true
  exactRefs : ∀ x ∈ b.refs, Ref.Exact x
  words : Matches b d tree rows

theorem joint1 : Joint book1 u1 tree1 (Tree.rows true 3 tree1 u1) 1 u1Root tu1Root siteS1 siteT1 :=
  ⟨rfl,rfl,valid1,Book.exact_refs valid1,words1⟩
theorem joint2 : Joint book2 u2 tree2 (Tree.rows false 3 tree2 u2) 2 u2Root tu2Root siteS2 siteT2 :=
  ⟨rfl,rfl,valid2,Book.exact_refs valid2,words2⟩
theorem joint5 : Joint book5 u5 tree5 (Tree.rows true 3 tree5 u5) 5 u5Root tu5Root siteS5 siteT5 :=
  ⟨rfl,rfl,valid5,Book.exact_refs valid5,words5⟩

theorem Joint.root {α : Type} {b : Book} {d : α → Args} {tree : Tree} {rows : List (Row α)}
    {role q t cost : ℕ} {s : Summary} (h : Joint b d tree rows role q t s cost) :
    summary runDag q = some s ∧ tcount tDag t = some cost := by
  have hr := h.exactRefs b.root List.mem_cons_self
  obtain ⟨_,hst⟩ := Prod.mk.inj h.key
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hst
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h.annotations
  exact hr

/-- The projection is from actual window components (including the gate),
not from a second list of summaries. Input footprint cardinality is separate. -/
def sites (R : RunLayout) (i c : ℕ) := (R.comps i c).filterMap fun comp =>
  match comp with
  | .site g _ _ _ => some (g,comp.summ,comp.hlp,comp.tcost)
  | _ => none

def tag (g : LowGate) (b : Book) :=
  (g,b.root.s,b.root.peak-b.root.ports,b.root.cost)

theorem annotations (R : RunLayout) (i c : ℕ) : sites R i c =
    [tag (R.site1 i) book1,tag (R.site2 i) book2,tag (R.site5 i) book5] := rfl

/-- On an existing link the rows are literally those used to build the D4
plans. This theorem does not assert that the chosen gates are those plans. -/
theorem selected {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
    (h : R.Linked S) (hi : i < R.sched.length) (qs : QSemantics) [RegEncoding qs.Basis] :
    let a := h.selectedArithmetic hi qs
    Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
    Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
    Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
    ∀ c, sites R i c = [tag ((S i).site1) book1,tag ((S i).site2) book2,tag ((S i).site5) book5] := by
  refine ⟨joint1,joint2,joint5,?_⟩
  intro c
  rw [annotations,(h.window i hi).site1,(h.window i hi).site2,(h.window i hi).site5]

#print axioms Joint.root
#print axioms selected
#print axioms annotations
end Shor.VE2.Native.D4.Receipt
