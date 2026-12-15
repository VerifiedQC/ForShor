import ForShor.Extensions.VE2.LoweredSim
import ForShor.Extensions.VE2.MGateXLaws
import ForShor.ShorVerification.Implementation.Readout.Proofs.Approx

/-!
# Projecting the measured AND slots of a native simulation

`Sim` alone leaves the amplitude arbitrary. Carry `FiberNorm` alongside it,
using the same amplitude updates. Testing against a function of the compact
record lets shared measurements append *all* continuations, while an auxiliary
block is summed out separately for each incoming native record.
-/

namespace Shor.VE2.Native

/-- The squared amplitudes push forward to counting measure on compact records.
Only records of the prescribed lengths are counted, including the common prefix. -/
def FiberNorm (K : ℕ) (π : List Bool) (amp : Record → ℂ) : Prop :=
  ∀ f : Record → ℝ,
    (∑ x : List.Vector Bool (K + π.length), ‖amp x.1‖ ^ 2 * f (proj K π x.1)) =
      ∑ y : List.Vector Bool (K + nMain π), f y.1

namespace FiberNorm

variable {K : ℕ} {π : List Bool} {amp : Record → ℂ}

private def splitAt (m n : ℕ) :
    List.Vector Bool m × List.Vector Bool n ≃ List.Vector Bool (m + n) where
  toFun p := ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2]⟩
  invFun x := (⟨x.1.take m, by simp [x.2]⟩, ⟨x.1.drop m, by simp [x.2]⟩)
  left_inv := by
    rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    subst m
    simp
  right_inv x := Subtype.ext (List.take_append_drop m x.1)

private theorem sum_append (m n : ℕ) (f : Record → ℝ) :
    (∑ x : List.Vector Bool (m + n), f x.1) =
      ∑ x : List.Vector Bool m, ∑ z : List.Vector Bool n, f (x.1 ++ z.1) := by
  rw [← (splitAt m n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem init (K : ℕ) : FiberNorm K [] (fun _ => 1) := by
  intro f
  simp only [List.length_nil, nMain_nil, Nat.add_zero, norm_one, one_pow, one_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [proj, keepMain, List.take_of_length_le x.2.le]

theorem map (h : FiberNorm K π amp) : FiberNorm K π amp := h

/-- A shared suffix adds one copy of each compact continuation, with no
auxiliary amplitude factor. This also covers a bank of width zero. -/
theorem shared (h : FiberNorm K π amp) (w : ℕ) {a : Record → ℂ}
    (ha : ∀ x z : Record, x.length = K + π.length → z.length = w → a (x ++ z) = amp x) :
    FiberNorm K (π ++ List.replicate w false) a := by
  intro f
  rw [List.length_append, List.length_replicate, nMain_append, nMain_replicate_false,
    ← Nat.add_assoc, ← Nat.add_assoc,
    sum_append (K + π.length) w (fun x => ‖a x‖ ^ 2 * f (proj K (π ++ List.replicate w false) x)),
    sum_append (K + nMain π) w f,
    ← h (fun y => ∑ z : List.Vector Bool w, f (y ++ z.1))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : keepMain (List.replicate w false) z.1 = z.1 := by
    simpa only [z.2] using keepMain_replicate_false z.1
  rw [ha _ _ x.2 z.2, proj_append x.2, hz]

theorem measure (h : FiberNorm K π amp) :
    FiberNorm K (π ++ [false]) (fun x => amp x.dropLast) := by
  apply h.shared 1
  intro x z _ hz
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hz
  simp

private theorem uniform (n : ℕ) :
    (∑ _ : List.Vector Bool n, ‖((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n‖ ^ 2) = 1 := by
  have h : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    simp
  rw [Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool, nsmul_eq_mul,
    norm_pow, pow_right_comm, h, inv_pow]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

private theorem skipped (n : ℕ) :
    (∑ z : List.Vector Bool n, ‖(if z.1 = List.replicate n false then 1 else 0 : ℂ)‖ ^ 2) = 1 := by
  let zero : List.Vector Bool n := ⟨List.replicate n false, List.length_replicate⟩
  rw [Fintype.sum_eq_single zero]
  · simp [zero]
  · intro z hz
    have hne : z.1 ≠ List.replicate n false := fun e => hz (Subtype.ext e)
    simp [hne]

/-- Sum the deleted suffix conditionally on the *native* prefix. Its distribution
may depend on that prefix, even within one compact fiber. -/
private theorem aux (h : FiberNorm K π amp) (n : ℕ) {a : Record → ℂ}
    (ha : ∀ x : Record, x.length = K + π.length →
      (∑ z : List.Vector Bool n, ‖a (x ++ z.1)‖ ^ 2) = ‖amp x‖ ^ 2) :
    FiberNorm K (π ++ List.replicate n true) a := by
  intro f
  rw [List.length_append, List.length_replicate, nMain_append, nMain_replicate_true,
    Nat.add_zero, ← Nat.add_assoc,
    sum_append (K + π.length) n (fun x => ‖a x‖ ^ 2 * f (proj K (π ++ List.replicate n true) x)), ← h f]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [proj_append x.2, keepMain_replicate_true, List.append_nil]
  rw [← Finset.sum_mul, ha x.1 x.2]

theorem pure (h : FiberNorm K π amp) (n : ℕ) :
    FiberNorm K (π ++ List.replicate n true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n) := by
  apply h.aux n
  intro x hx
  simp only [← hx, List.take_left, norm_mul, mul_pow, ← Finset.mul_sum, uniform, mul_one]

/-- The flag was shared; the guarded AND outcomes are always present. If the
flag is false, just the all-zero record survives, with weight one. -/
theorem guard (h : FiberNorm K (π ++ [false]) amp) (n : ℕ) :
    FiberNorm K (π ++ [false] ++ List.replicate n true)
      (fun x => amp (x.take (K + π.length + 1)) *
        (if x.getD (K + π.length) false then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n
         else if x.drop (K + π.length + 1) = List.replicate n false then 1 else 0)) := by
  apply h.aux n
  intro x hx
  rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at hx
  have hslot : K + π.length < x.length := by omega
  simp only [← hx, List.take_left, List.drop_left, List.getD_append _ _ _ _ hslot,
    norm_mul, mul_pow, ← Finset.mul_sum]
  cases x.getD (K + π.length) false
  · simp only [Bool.false_eq_true, ite_false, skipped, mul_one]
  · simp only [ite_true, uniform, mul_one]

/-- The shared bank bits already occur in the compact branch. Only the trailing
AND slots contribute the inverse square root factors. -/
theorem erase (h : FiberNorm K π amp) (w n : ℕ) :
    FiberNorm K (π ++ List.replicate w false ++ List.replicate n true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n) := by
  have hb := h.shared w (a := fun x => amp (x.take (K + π.length))) (by
    intro x z hx _
    rw [← hx, List.take_left])
  have he := hb.pure n
  have hle : K + π.length ≤ K + (π ++ List.replicate w false).length := by simp
  simpa only [List.take_take, min_eq_left hle] using he

theorem fiber (h : FiberNorm K π amp) (y : Record) (hy : y.length = K + nMain π) :
    (∑ x : List.Vector Bool (K + π.length),
      if proj K π x.1 = y then ‖amp x.1‖ ^ 2 else 0) = 1 := by
  have e := h (fun r => if r = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at e
  let v : List.Vector Bool (K + nMain π) := ⟨y, hy⟩
  rw [e, Fintype.sum_eq_single v]
  · simp [v]
  · intro z hz
    have hne : z.1 ≠ y := fun hzy => hz (Subtype.ext hzy)
    simp [hne]

end FiberNorm

namespace Sim

variable {qs : QSemantics} {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}

/-- Transfer every real function of the compact record. Both sums are finitely
supported by `Sim` itself; neither input state needs to have unit norm. -/
theorem projected_weight (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp) (f : Record → ℝ) :
    (∑' x : Record, f (proj K π x) * recordProb Ψ x) = ∑' y : Record, f y * recordProb Φ y := by
  rw [Shor.Readout.tsum_eq_sum_vector (K + π.length) _ (fun x hx => by simp [recordProb, hs.low x hx]),
    Shor.Readout.tsum_eq_sum_vector (K + nMain π) _ (fun y hy => by simp [recordProb, hs.main y hy]),
    ← hn (fun y => f y * recordProb Φ y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [recordProb, hs.rel x.1 x.2, norm_smul, mul_pow, mul_left_comm]
  rfl

theorem projected_prob (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp) (y : Record) :
    (∑' x : Record, if proj K π x = y then recordProb Ψ x else 0) = recordProb Φ y := by
  have h := hs.projected_weight hn (fun r => if r = y then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h, tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

/-- `sel` may for instance be the compact run's logical readout. -/
theorem projected_law (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp) (sel : Record → ℕ) :
    lawSel (sel ∘ proj K π) Ψ = lawSel sel Φ := by
  funext o
  simpa only [lawSel, Function.comp_apply, ite_mul, one_mul, zero_mul] using
    hs.projected_weight hn (fun r => if sel r = o then 1 else 0)

end Sim
end Shor.VE2.Native

/-- info: 'Shor.VE2.Native.FiberNorm.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.FiberNorm.guard

/-- info: 'Shor.VE2.Native.FiberNorm.fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.FiberNorm.fiber

/-- info: 'Shor.VE2.Native.Sim.projected_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.Sim.projected_prob

/-- info: 'Shor.VE2.Native.Sim.projected_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.Sim.projected_law
