import ForShor.Extensions.VE2.D4Digits

namespace Shor.VE2.Native.D4.Interpolation

structure Term where
  form : List ℤ
  weight : ℤ

structure Args where
  x : ℤ
  y : ℤ
  z : ℤ

def Args.inRange (v : Args) (w : ℕ) := Fits w v.x ∧ Fits w v.y ∧ Fits w v.z
def Args.prod (v : Args) (p : Bool) := if p then v.x*v.y*v.z else v.x*v.z
def Args.atForm (v : Args) (s : Shape) (t : Term) : Args :=
  ⟨s.eval t.form v.x, s.eval t.form v.y, s.eval t.form v.z⟩

def tensor2 (s : Shape) (ts : List Term) : Prop :=
  ∀ i j : Fin s.k, (ts.map fun t => t.weight * coeff t.form i * coeff t.form j).sum =
    s.base^i.val * s.base^j.val

def tensor3 (s : Shape) (ts : List Term) : Prop :=
  ∀ i j l : Fin s.k,
    (ts.map fun t => t.weight * coeff t.form i * coeff t.form j * coeff t.form l).sum =
      s.base^i.val * s.base^j.val * s.base^l.val

def Good (p : Bool) (w : ℕ) (s : Shape) (ts : List Term) :=
  s.Room w ∧ (∀ t ∈ ts, s.Safe t.form) ∧ (if p then tensor3 s ts else tensor2 s ts)

instance (p : Bool) (w : ℕ) (s : Shape) (ts : List Term) : Decidable (Good p w s ts) := by
  unfold Good Shape.Room Shape.Safe tensor3 tensor2
  infer_instance

private theorem commute {k : ℕ} (ts : List Term) (f : Term → Fin k → ℤ) :
    (ts.map fun t => ∑ i, f t i).sum = ∑ i, (ts.map fun t => f t i).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Replace one verified coefficient index by all digits of an arbitrary signed word. -/
private theorem contract {s : Shape} {w : ℕ} (hs : s.Room w) (ts : List Term)
    (f : Term → ℤ) (c x : ℤ)
    (h : ∀ i : Fin s.k, (ts.map fun t => f t * coeff t.form i).sum = c * s.base^i.val) :
    (ts.map fun t => f t * s.eval t.form x).sum = c*x := by
  calc
    _ = (ts.map fun t => ∑ i : Fin s.k, s.digit x i * (f t * coeff t.form i)).sum := by
      apply congrArg List.sum
      refine List.map_congr_left fun t _ => ?_
      rw [Shape.eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = ∑ i : Fin s.k, s.digit x i * (c * s.base^i.val) := by
      rw [commute]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.sum_map_mul_left, h]
    _ = c*x := by
      conv_rhs => rw [← Shape.pack hs x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem two {s : Shape} {w : ℕ} (hs : s.Room w) (ts : List Term)
    (f : Term → ℤ) (c x z : ℤ)
    (h : ∀ i j : Fin s.k, (ts.map fun t => f t * coeff t.form i * coeff t.form j).sum =
      c * s.base^i.val * s.base^j.val) :
    (ts.map fun t => f t * s.eval t.form x * s.eval t.form z).sum = c*x*z := by
  refine contract hs ts (fun t => f t * s.eval t.form x) (c*x) z fun i => ?_
  convert contract hs ts (fun t => f t * coeff t.form i) (c*s.base^i.val) x (h i) using 1
  · apply congrArg List.sum
    exact List.map_congr_left fun t _ => mul_right_comm _ _ _
  · exact mul_right_comm _ _ _

theorem interpolate {p : Bool} {s : Shape} {ts : List Term} {w : ℕ} (h : Good p w s ts)
    (v : Args) : (ts.map fun t => t.weight * (v.atForm s t).prod p).sum = v.prod p := by
  obtain ⟨hs, _, ht⟩ := h
  cases p
  · simp only [Args.prod, Args.atForm, Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
    simpa only [one_mul] using two hs ts Term.weight 1 v.x v.z (by simpa [tensor2] using ht)
  · change tensor3 s ts at ht
    simp only [Args.prod, Args.atForm, ↓reduceIte, ← mul_assoc]
    refine contract hs ts (fun t => t.weight * s.eval t.form v.x * s.eval t.form v.y)
      (v.x*v.y) v.z fun i => ?_
    convert two hs ts (fun t => t.weight * coeff t.form i) (s.base^i.val) v.x v.y (ht i) using 1
    · apply congrArg List.sum
      refine List.map_congr_left fun t _ => ?_
      ac_rfl
    · ac_rfl

end Shor.VE2.Native.D4.Interpolation
