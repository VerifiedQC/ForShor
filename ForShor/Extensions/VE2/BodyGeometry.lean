import ForShor.Extensions.VE2.BodyPorts
import ForShor.ShorVerification.Model.Standard.Basis

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

theorem geometry (q : ℕ → ℕ) (i : ℕ) (hq : Distinct q) (hi : i < 77) :
    RippleLaw.Apart (q (109 + i)) (cells q i) ∧
    RippleLaw.Independent (RippleLaw.port q i 0) (some (RippleLaw.high q i)) ∧
    cells q i = (List.range 30).map (RippleLaw.port q i) := by
  have hmap : cells q i = (List.range 30).map (RippleLaw.port q i) := by
    change cells q i = (List.range (29 + 1)).map (RippleLaw.port q i)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have sep {a b : ℕ} (ha : a < 258) (hb : b < 258) (hne : a ≠ b) : q a ≠ q b :=
    fun e => hne (hq a ha b hb e)
  -- Pull a possible collision back to one of the three local columns.
  have away (js : List ℕ) (r : ℕ) (hr : r < 258)
      (hs : ∀ k ∈ js, k < 30 ∧ r ≠ 108 + i - k ∧ r ≠ 226 - k ∧ r ≠ 228 + k) :
      q r ∉ RippleLaw.wires (js.map (RippleLaw.port q i)) := by
    intro h
    unfold RippleLaw.wires at h
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hk30, ha, hb, hd⟩ := hs k hk
    simp only [RippleLaw.port, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with e | e | e
    · exact sep hr (by omega) ha e
    · exact sep hr (by omega) hb e
    · exact sep hr (by omega) hd e
  have triples (js : List ℕ) (hn : js.Nodup) (bound : ∀ k ∈ js, k < 30) :
      (RippleLaw.wires (js.map (RippleLaw.port q i))).Nodup := by
    induction js with
    | nil => exact List.nodup_nil
    | cons j js ih =>
      obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hn
      have hj := bound j List.mem_cons_self
      have tail : ∀ k ∈ js, k < 30 := fun k hk => bound k (List.mem_cons_of_mem j hk)
      change (q (108 + i - j) :: q (226 - j) :: q (228 + j) ::
        RippleLaw.wires (js.map (RippleLaw.port q i))).Nodup
      simp only [List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨?_, ?_, away js _ (by omega) ?_⟩, ⟨?_, away js _ (by omega) ?_⟩,
        away js _ (by omega) ?_, ih nd tail⟩
      all_goals try exact sep (by omega) (by omega) (by omega)
      all_goals
        intro k hk
        have hk30 := tail k hk
        have hne : j ≠ k := fun e => fresh (e.symm ▸ hk)
        exact ⟨hk30, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, hmap⟩
  · rw [hmap, RippleLaw.Apart, List.nodup_cons]
    refine ⟨away _ _ (by omega) ?_, triples _ List.nodup_range (fun _ h => List.mem_range.mp h)⟩
    intro k hk
    have hk30 := List.mem_range.mp hk
    exact ⟨hk30, by omega, by omega, by omega⟩
  · change q (78 + i) ≠ q (108 + i) ∧ q (77 + i) ≠ q (108 + i) ∧ q 227 ≠ q (108 + i)
    refine ⟨?_, ?_, ?_⟩ <;> apply sep <;> omega

theorem reads_frame (q : ℕ → ℕ) (x : ℕ → Bool) (Y : ℕ) (s t : B)
    (hq : Distinct q) (hs : Reads q x Y s) (hf : Frame q s t) :
    Reads q x Y t := by
  have keep (j : ℕ) (hj : j < 258) (hout : j < 197 ∨ 226 < j) :
      RegEncoding.bit (q j) t = RegEncoding.bit (q j) s := by
    apply hf
    intro d hd e
    have := hq j hj (226 - d) (by omega) e
    omega
  constructor
  · intro i hi
    exact (keep (76 - i) (by omega) (by omega)).trans (hs.control i hi)
  · intro j hj
    exact (keep (77 + j) (by omega) (by omega)).trans (hs.heap j hj)
  · exact (keep 227 (by omega) (by omega)).trans hs.extension
  · intro d hd
    exact (keep (228 + d) (by omega) (by omega)).trans (hs.clear d hd)

theorem live_input :
    let s := sf_stepB (.x 226) (RegEncoding.zero : Shor.Model.ModelBasis)
    Distinct id ∧ Reads id (fun _ => false)
      (encY rec60.τ rec60.wz rec60.A (fun _ => false)) s ∧ Low id s 1 := by
  intro s
  have emptyHeap (τ : ℚ) (wz A : ℕ) : encY τ wz A (fun _ => false) = 0 := by
    have zeros (js : List ℕ) : (js.map (fun _ => (0 : ℕ))).sum = 0 := by
      induction js with
      | nil => rfl
      | cons j js ih => simp [ih]
    change ((List.range wz).map (fun _ => (0 : ℕ))).sum % 2 ^ A = 0
    rw [zeros, Nat.zero_mod]
  have bit (r : ℕ) : RegEncoding.bit r s = if r = 226 then true else false := by
    simp only [s, sf_bit_stepB, sf_stepF_x, Function.update_apply, sf_bits_apply,
      RegEncoding.bit_zero, Bool.not_false]
  rw [emptyHeap]
  refine ⟨fun _ _ _ _ e => e, ⟨?_, ?_, ?_, ?_⟩, ⟨by decide, ?_⟩⟩
  · intro i hi
    rw [id_eq, bit, if_neg (by omega)]
  · intro j hj
    rw [id_eq, bit, if_neg (by omega), Nat.zero_testBit]
  · rw [id_eq, bit, if_neg (by omega)]
  · intro d hd
    rw [id_eq, bit, if_neg (by omega)]
  · intro d hd
    rw [id_eq, bit]
    cases d with
    | zero => rfl
    | succ d =>
      rw [if_neg (by omega)]
      change false = (Nat.bit true 0).testBit (d + 1)
      rw [Nat.testBit_bit_succ, Nat.zero_testBit]

end Shor.VE2.Native.NativeBody
