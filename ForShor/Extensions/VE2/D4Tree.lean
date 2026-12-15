import ForShor.Extensions.VE2.D4Tensor
import ForShor.Extensions.VE2.D4Reference

namespace Shor.VE2.Native.D4.Interpolation
open Leaf

/-- Each edge carries a *signed integer* interpolation coefficient. The
selected tables at these particular radices all have integral weights. -/
inductive Tree where
  | leaf (r : Rec) (pos : 1 ≤ r.wx)
  | node (s : Shape) (edges : List (Term × Tree))

/-- `true` for PTP. The two-operand case ignores `y` (set to zero). -/
def Tree.check (p : Bool) : ℕ → Tree → ℕ → ℚ → Bool
  | 0, _, _, _ => false
  | _+1, .leaf r _, w, τ =>
    decide (r.wx = w ∧ r.wz = (if p then 2*w else w) ∧ r.τ = Int.fract τ)
  | n+1, .node s es, w, τ =>
    decide (Good p w s (es.map Prod.fst)) &&
      es.all fun e => check p n e.2 s.child (τ * e.1.weight)

def Args.left (v : Args) (p : Bool) := if p then v.z else v.x
def Args.right (v : Args) (p : Bool) := if p then v.x * v.y else v.z

def Tree.rows {α : Type} (p : Bool) : ℕ → Tree → (α → Args) → List (Row α)
  | 0, _, _ => []
  | _+1, .leaf r pos, v =>
    [⟨r, pos, fun a => bits ((v a).left p), fun a => bits ((v a).right p)⟩]
  | n+1, .node s es, v =>
    es.flatMap fun e => rows p n e.2 (fun a => (v a).atForm s e.1)

def owed {α : Type} (a : α) (c : Row α) :=
  idealTurn c.r.τ c.r.wx c.r.wz (c.x a) (c.z a)

private theorem tip {p : Bool} {w : ℕ} {v : Args} (hw : 0 < w) (hv : v.inRange w)
    (τ : ℚ) : ∃ k : ℤ, idealTurn (Int.fract τ) w (if p then 2*w else w)
        (bits (v.left p)) (bits (v.right p)) = τ * (v.prod p : ℚ) + k := by
  have hl : Fits w (v.left p) := by cases p; exact hv.1; exact hv.2.2
  have hr : Fits (if p then 2*w else w) (v.right p) := by
    cases p
    · exact hv.2.2
    · exact fits_product hw hv.1 hv.2.1
  have hp : 0 < (if p then 2*w else w) := by split <;> omega
  refine ⟨-⌊τ⌋ * v.prod p, ?_⟩
  rw [idealTurn, sval_bits hw hl, sval_bits hp hr, Int.fract]
  cases p <;> simp only [Args.left, Args.right, Args.prod, Bool.false_eq_true,
    ↓reduceIte, Int.cast_mul, Int.cast_neg] <;> ring

private theorem join {α β : Type} (es : List β) (rows : β → List (Row α))
    (a : α) (τ : ℚ) (f : β → ℤ)
    (h : ∀ e ∈ es, ∃ k : ℤ, ((rows e).map (owed a)).sum = τ * (f e : ℚ) + k) :
    ∃ k : ℤ, ((es.flatMap rows).map (owed a)).sum = τ * ((es.map f).sum : ℤ) + k := by
  induction es with
  | nil => exact ⟨0, by simp⟩
  | cons e es ih =>
    obtain ⟨k,hk⟩ := h e List.mem_cons_self
    obtain ⟨l,hl⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨k+l, ?_⟩
    rw [List.flatMap_cons, List.map_append, List.sum_append, hk, hl, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem Tree.identity {α : Type} {p : Bool} (n : ℕ) (t : Tree) (v : α → Args)
    (a : α) {w : ℕ} {τ : ℚ} (hc : check p n t w τ = true) (hv : (v a).inRange w) :
    ∃ k : ℤ, ((rows p n t v).map (owed a)).sum = τ * ((v a).prod p : ℚ) + k := by
  induction n generalizing t v w τ with
  | zero => simp [check] at hc
  | succ n ih =>
    cases t with
    | leaf r pos =>
      simp only [check, decide_eq_true_eq] at hc
      obtain ⟨hx,hz,ht⟩ := hc
      have hw : 0 < w := hx ▸ pos
      simpa only [rows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        owed, hx, hz, ht] using (tip (p := p) hw hv τ)
    | node s es =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      have eq := interpolate hc.1 (v a)
      rw [List.map_map] at eq
      change (es.map fun e => e.1.weight * ((v a).atForm s e.1).prod p).sum = _ at eq
      rw [rows, ← eq]
      apply join
      intro e he
      have safe := hc.1.2.1 e.1 (List.mem_map.mpr ⟨e,he,rfl⟩)
      have child : ((v a).atForm s e.1).inRange s.child :=
        ⟨Shape.fits hc.1.1 safe hv.1, Shape.fits hc.1.1 safe hv.2.1,
          Shape.fits hc.1.1 safe hv.2.2⟩
      obtain ⟨k,hk⟩ := ih e.2 (fun b => (v b).atForm s e.1) (hc.2 e he) child
      refine ⟨k, ?_⟩
      rw [hk, Int.cast_mul, mul_assoc]

#print axioms Tree.identity
end Shor.VE2.Native.D4.Interpolation
