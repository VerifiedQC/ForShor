import ForShor.Extensions.VE2.BodyPorts

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

-- The control and the low register both lie outside the mask image.
private theorem mask_miss {q : ℕ → ℕ} {i j : ℕ} (hq : Distinct q) (hi : i < 77)
    (hj : j ≤ 76 ∨ 197 ≤ j ∧ j ≤ 226) : ¬ Hit q i (q j) := by
  rintro (⟨d, hd, he⟩ | he | he)
  · have := hq j (by omega) (108 + i - d) (by omega) he
    omega
  · have := hq j (by omega) 227 (by omega) he
    omega
  · have := hq j (by omega) (109 + i) (by omega) he
    omega

-- X and CX both write once per target, and the mask is stable along the sweep.
private theorem mask_sweep (c : ℕ) (corr : Bool) (ws : List ℕ) (s : B)
    (hn : ws.Nodup) (hc : c ∉ ws) :
    let gate := if corr then NOp.x else NOp.cx c
    let m := if corr then true else RegEncoding.bit c s
    Trace (ws.map gate) s (sf_runB (ws.map gate) s) 1 ∧
      ∀ r, RegEncoding.bit r (sf_runB (ws.map gate) s) =
        if r ∈ ws then RegEncoding.bit r s ^^ m else RegEncoding.bit r s := by
  let g := if corr then NOp.x else NOp.cx c
  let mask := fun z : B => if corr then true else RegEncoding.bit c z
  have step (t : ℕ) (hne : c ≠ t) (z : B) :
      Ready z (g t) ∧ mask (sf_stepB (g t) z) = mask z ∧
        ∀ r, RegEncoding.bit r (sf_stepB (g t) z) =
          if r = t then RegEncoding.bit t z ^^ mask z else RegEncoding.bit r z := by
    dsimp only [g, mask]
    cases corr <;> simp [Ready, Function.update_apply, hne]
  change Trace (ws.map g) s (sf_runB (ws.map g) s) 1 ∧
    ∀ r, RegEncoding.bit r (sf_runB (ws.map g) s) =
      if r ∈ ws then RegEncoding.bit r s ^^ mask s else RegEncoding.bit r s
  induction ws generalizing s with
  | nil => exact ⟨Trace.nil s, by simp⟩
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hn
    have hne : c ≠ t := fun h => hc (List.mem_cons.mpr (Or.inl h))
    have htail : c ∉ ts := fun h => hc (List.mem_cons.mpr (Or.inr h))
    obtain ⟨hrdy, hmask, hbit⟩ := step t hne s
    obtain ⟨htr, hbits⟩ := ih (sf_stepB (g t) s) hts htail
    rw [List.map_cons, sf_runB_cons]
    constructor
    · simpa only [List.cons_append, List.nil_append, one_mul] using
        (Trace.bit (o := g t) (x := s) hrdy).append htr
    · intro r
      rw [hbits r, hmask, hbit r]
      by_cases he : r = t
      · subst r
        simp [ht]
      · simp [he]

-- Outside the sign row, the two extra Xs negate the control only while CX runs.
private theorem mask_sandwich (c : ℕ) (ws : List ℕ) (s : B)
    (hn : ws.Nodup) (hc : c ∉ ws) :
    let prog := [NOp.x c] ++ ws.map (NOp.cx c) ++ [NOp.x c]
    Trace prog s (sf_runB prog s) 1 ∧
      ∀ r, RegEncoding.bit r (sf_runB prog s) =
        if r ∈ ws then RegEncoding.bit r s ^^ !(RegEncoding.bit c s) else RegEncoding.bit r s := by
  let a := sf_stepB (.x c) s
  let b := sf_runB (ws.map (NOp.cx c)) a
  have hx (z : B) : Trace [.x c] z (sf_stepB (.x c) z) 1 :=
    Trace.bit (o := .x c) (x := z) trivial
  have hxbit (z : B) (r : ℕ) : RegEncoding.bit r (sf_stepB (.x c) z) =
      if r = c then !(RegEncoding.bit c z) else RegEncoding.bit r z := by
    simp only [sf_bit_stepB, sf_stepF_x, Function.update_apply, sf_bits_apply]
  obtain ⟨htr, hbits⟩ := mask_sweep c false ws a hn hc
  have hb (r : ℕ) : RegEncoding.bit r b =
      if r ∈ ws then RegEncoding.bit r a ^^ RegEncoding.bit c a else RegEncoding.bit r a :=
    hbits r
  simp only [sf_runB_append, sf_runB_cons, sf_runB_nil]
  constructor
  · simpa only [one_mul, Bool.false_eq_true, ↓reduceIte, a, b] using ((hx s).append htr).append (hx b)
  · intro r
    change RegEncoding.bit r (sf_stepB (.x c) b) = _
    by_cases hr : r = c
    · subst r
      simp only [hxbit, hb, if_neg hc, a, ↓reduceIte, Bool.not_not]
    · simp only [hxbit, hb, if_neg hr, a, ↓reduceIte]

theorem invert_mask (q : ℕ → ℕ) (i : ℕ) (corr : Bool) (s : B)
    (hq : Distinct q) (hi : i < 77) :
    let b := RegEncoding.bit (q (76 - i)) s
    let m := if corr then true else if i = 76 then b else !b
    let u := sf_runB (Fused60.invert q i corr) s
    Trace (Fused60.invert q i corr) s u 1 ∧ Masked q i m s u := by
  let c := q (76 - i)
  let ws := (List.range 32).map (fun d => q (108 + i - d)) ++ [q 227, q (109 + i)]
  have mem (r : ℕ) : r ∈ ws ↔ Hit q i r := by
    simp only [ws, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Hit]
    exact or_congr (exists_congr fun d => and_congr_right fun _ => eq_comm) Iff.rfl
  have hc : c ∉ ws := fun h => mask_miss (j := 76 - i) hq hi (by omega) ((mem c).mp h)
  have hn : ws.Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro d hd e he heq
      have hd' := List.mem_range.mp hd
      have he' := List.mem_range.mp he
      have := hq (108 + i - d) (by omega) (108 + i - e) (by omega) heq
      omega
    · have hne : q 227 ≠ q (109 + i) := by
        intro he
        have := hq 227 (by omega) (109 + i) (by omega) he
        omega
      simp [hne]
    · intro x hx y hy heq
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have hd' := List.mem_range.mp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · have := hq (108 + i - d) (by omega) 227 (by omega) heq
        omega
      · have := hq (108 + i - d) (by omega) (109 + i) (by omega) heq
        omega
  have liftSweep (p : NProg) (m : Bool)
      (h : Trace p s (sf_runB p s) 1 ∧ ∀ r, RegEncoding.bit r (sf_runB p s) =
        if r ∈ ws then RegEncoding.bit r s ^^ m else RegEncoding.bit r s) :
      Trace p s (sf_runB p s) 1 ∧ Masked q i m s (sf_runB p s) := by
    refine ⟨h.1, ?_⟩
    intro r
    rw [h.2 r]
    by_cases hr : r ∈ ws
    · rw [if_pos hr, if_pos ((mem r).mp hr)]
    · rw [if_neg hr, if_neg (mt (mem r).mpr hr)]
  cases corr with
  | true => exact liftSweep (ws.map NOp.x) true (mask_sweep c true ws s hn hc)
  | false =>
    let sign : NProg := if i = 76 then [] else [.x c]
    have hp : Fused60.invert q i false = sign ++ ws.map (NOp.cx c) ++ sign := rfl
    change Trace (Fused60.invert q i false) s (sf_runB (Fused60.invert q i false) s) 1 ∧
      Masked q i (if i = 76 then RegEncoding.bit c s else !(RegEncoding.bit c s)) s
        (sf_runB (Fused60.invert q i false) s)
    rw [hp]
    by_cases ht : i = 76
    · have he : sign = [] := if_pos ht
      rw [he, List.nil_append, List.append_nil, if_pos ht]
      exact liftSweep _ (RegEncoding.bit c s) (mask_sweep c false ws s hn hc)
    · have he : sign = [.x c] := if_neg ht
      rw [he, if_neg ht]
      exact liftSweep _ (!(RegEncoding.bit c s)) (mask_sandwich c ws s hn hc)

theorem unmask_frame (q : ℕ → ℕ) (i : ℕ) (corr : Bool) (s u v : B)
    (hq : Distinct q) (hi : i < 77)
    (hm : Masked q i (if corr then true else if i = 76 then RegEncoding.bit (q (76-i)) s
      else !(RegEncoding.bit (q (76-i)) s)) s u) (hf : Frame q u v) :
    let t := sf_runB (Fused60.invert q i corr) v
    Trace (Fused60.invert q i corr) v t 1 ∧ Frame q s t ∧
      ∀ d < 30, RegEncoding.bit (q (226-d)) t = RegEncoding.bit (q (226-d)) v := by
  have hc : RegEncoding.bit (q (76-i)) v = RegEncoding.bit (q (76-i)) s := by
    have outside : ∀ d < 30, q (76-i) ≠ q (226-d) := by
      intro d hd he
      have := hq (76-i) (by omega) (226-d) (by omega) he
      omega
    rw [hf _ outside, hm _, if_neg (mask_miss (j := 76-i) hq hi (by omega))]
  obtain ⟨htr, hm'⟩ := invert_mask q i corr v hq hi
  rw [hc] at hm'
  refine ⟨htr, ?_, ?_⟩
  · intro r hr
    rw [hm' r, hf r hr, hm r]
    have undo (b m : Bool) : ((b ^^ m) ^^ m) = b := by cases b <;> cases m <;> rfl
    by_cases hit : Hit q i r
    · rw [if_pos hit, if_pos hit]
      exact undo _ _
    · simp only [if_neg hit]
  · intro d hd
    rw [hm' _, if_neg (mask_miss (j := 226-d) hq hi (by omega))]

end Shor.VE2.Native.NativeBody
