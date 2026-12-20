import ForShor.Extensions.VE2.Proofs.Compose

/-! Contract the raw TV estimate under any deterministic deletion of auxiliary
outcomes. The fiber sum is in the form of `Native.Sim.projected_prob`. -/
namespace Shor.VE2.Native.Cat

open Compose

noncomputable def push (p : Record → Record) (f : Record → ℝ) (y : Record) : ℝ :=
  ∑' x, if p x = y then f x else 0

/-- The same fiber sum also applies to a numerical logical selector. -/
noncomputable def pushTo {α : Type} [DecidableEq α] (p : Record → α) (f : Record → ℝ) (y : α) : ℝ :=
  ∑' x, if p x = y then f x else 0

theorem pushTo_sum {α : Type} [DecidableEq α] (p : Record → α) {f : Record → ℝ} {s : ℝ}
    (hf : HasSum f s) : HasSum (pushTo p f) s := by
  refine (hf.tsum_fiberwise p).congr_fun ?_
  intro y
  rw [pushTo, tsum_subtype]
  apply tsum_congr
  intro x
  by_cases h : p x = y <;> simp [Set.indicator, h]

theorem push_sum (p : Record → Record) {f : Record → ℝ} {s : ℝ} (hf : HasSum f s) :
    HasSum (push p f) s := pushTo_sum p hf

theorem pushTo_le {α : Type} [DecidableEq α] (p : Record → α) {f g : Record → ℝ}
    (hu : HasSum f 1) (hv : HasSum g 1) :
    (∑' y, |pushTo p f y - pushTo p g y|) ≤ ∑' x, |f x - g x| := by
  have hd : HasSum (fun x => |f x - g x|) (∑' x, |f x - g x|) :=
    (hu.summable.sub hv.summable).abs.hasSum
  have hs := pushTo_sum p hd
  rw [← hs.tsum_eq]
  apply ((pushTo_sum p hu).summable.sub (pushTo_sum p hv).summable).abs.tsum_le_tsum _ hs.summable
  intro y
  have cut {a : Record → ℝ} (hf : Summable a) :
      HasSum (fun x => if p x = y then a x else 0) (pushTo p a y) := by
    apply Summable.hasSum
    refine (hf.indicator {x | p x = y}).congr ?_
    intro x
    by_cases h : p x = y <;> simp [Set.indicator, h]
  rw [← Real.norm_eq_abs]
  apply ((cut hu.summable).sub (cut hv.summable)).norm_le_of_bounded (cut hd.summable)
  intro x
  by_cases eq : p x = y <;> simp [eq, Real.norm_eq_abs]

variable {qs : QSemantics} {u v w : MState qs}

theorem push_le (p : Record → Record) (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) :
    (∑' y, |push p (recordProb u) y - push p (recordProb v) y|) ≤ lawDist qs u v :=
  pushTo_le p hu hv

/-- The simulation need only match `v` (the exactly prepared raw program) to
`w` (the compact exact-gradient pulse program). -/
theorem push_triangle (p : Record → Record) (hu : HasSum (recordProb u) 1)
    (hv : HasSum (recordProb v) 1) (hw : HasSum (recordProb w) 1)
    (he : push p (recordProb v) = recordProb w) {t : MState qs} (ht : HasSum (recordProb t) 1) :
    (∑' y, |push p (recordProb u) y - recordProb t y|) / 2 ≤
      lawDist qs w t / 2 + lawDist qs u v / 2 := by
  have hp := (push_sum p hu).summable
  have h1 := (hp.sub hw.summable).abs
  have h2 := (hw.summable.sub ht.summable).abs
  have h := (hp.sub ht.summable).abs.tsum_le_tsum
    (fun y => abs_sub_le (push p (recordProb u) y) (recordProb w y) (recordProb t y)) (h1.add h2)
  rw [h1.tsum_add h2] at h
  have hc := push_le p hu hv
  rw [he] at hc
  rw [add_comm, ← add_div]
  exact div_le_div_of_nonneg_right (h.trans (add_le_add hc le_rfl)) (by norm_num)

end Shor.VE2.Native.Cat
