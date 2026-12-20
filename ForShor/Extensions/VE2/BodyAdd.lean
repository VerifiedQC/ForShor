import ForShor.Extensions.VE2.BodyDecode

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

theorem positive_rot (s : B) (r j w : ℕ) (k : ℤ)
    (angle : Angle.toReal (rotAngle j false) = 2 * Real.pi * (k : ℝ) / 2 ^ w) :
    rotPhase s r j false = Grad.kick w (((RegEncoding.bit r s).toNat : ℤ) * k) := by
  cases h : RegEncoding.bit r s
  · simp [rotPhase, h, PhaseFuse.kick_zero]
  · simp [rotPhase, h, Grad.kick, angle]

private theorem high_digit (h : RippleLaw.High) (s : B) :
    RippleLaw.highPhase s (some h) = Grad.kick 3 (digit h s : ℤ) := by
  rw [RippleLaw.highPhase,
    positive_rot s h.h30 3 3 1 (by norm_num [rotAngle, Angle.toReal] <;> ring),
    positive_rot s h.h31 2 3 2 (by norm_num [rotAngle, Angle.toReal] <;> ring),
    positive_rot s h.h32 1 3 4 (by norm_num [rotAngle, Angle.toReal] <;> ring),
    ← PhaseFuse.kick_add, ← PhaseFuse.kick_add]
  apply congrArg (Grad.kick 3)
  unfold digit
  push_cast
  ring

theorem high_carry (h : RippleLaw.High) (s : B) (L a : ℕ) (cin : Bool)
    (hd : digit h s = a / 2 ^ 30) :
    RippleLaw.highPhase s (some h) * Grad.kick 3 (PhaseFuse.carry L a cin : ℤ) =
      Grad.kick 3 (PhaseFuse.eighth L a cin : ℤ) := by
  rw [high_digit, hd, ← PhaseFuse.kick_add, ← Nat.cast_add, PhaseFuse.eighth]
  apply PhaseFuse.kick_modEq
  unfold Int.ModEq
  rw [Int.natCast_emod, show (2 : ℤ) ^ 3 = 8 by decide, show ((8 : ℕ) : ℤ) = 8 by decide,
    Int.emod_emod]

private theorem value_bound (bs : List Bool) : HeapSweep.value bs < 2 ^ bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    change b.toNat + 2 * HeapSweep.value bs < 2 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

private theorem read_low (q : ℕ → ℕ) (i L : ℕ) (u : B) (hl : Low q u L)
    (hmap : cells q i = (List.range 30).map (RippleLaw.port q i)) :
    RippleLaw.word RippleLaw.Cell.b (cells q i) u = L := by
  rw [hmap, RippleLaw.word]
  let bs := ((List.range 30).map (RippleLaw.port q i)).map
    (fun t => RegEncoding.bit t.b u)
  have len : bs.length = 30 := by simp [bs]
  have bits (j : Fin bs.length) : bs.get j = (L.testBit j.val ^^ false) := by
    have hj : j.val < 30 := by simpa only [len] using j.isLt
    simpa [bs, List.get_eq_getElem, List.getElem_map, List.getElem_range, RippleLaw.port]
      using hl.bits j.val hj
  simpa only [len, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hl.bound] using
    read_masked bs L false bits

private theorem split_operand (lo hi a : ℕ) (hlt : lo < 2 ^ 30)
    (ha : lo + 2 ^ 30 * hi = a) : lo = a % 2 ^ 30 ∧ hi = a / 2 ^ 30 := by
  norm_num at hlt ha ⊢
  omega

private theorem output_low (q : ℕ → ℕ) (i L a : ℕ) (cin : Bool) (u v : B)
    (ts : List RippleLaw.Cell) (hmap : ts = (List.range 30).map (RippleLaw.port q i))
    (ht : RippleLaw.total (q (109+i)) ts u = L + a % 2 ^ 30 + cin.toNat)
    (out : RippleLaw.Output (q (109+i)) ts u v) :
    Frame q u v ∧ Low q v (PhaseFuse.low L a cin) := by
  constructor
  · intro r hr
    apply out.frame
    rw [hmap]
    intro mem
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht'
    exact hr d (List.mem_range.mp hd) rfl
  · refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    intro d hd
    have bits := out.bits
    rw [ht, hmap] at bits
    rw [PhaseFuse.low, Nat.testBit_mod_two_pow]
    simpa [List.get_eq_getElem, List.getElem_map, List.getElem_range, RippleLaw.port, hd]
      using bits ⟨d, by simpa using hd⟩

theorem add_step (q : ℕ → ℕ) (i L a : ℕ) (cin : Bool) (u : B)
    (hq : Distinct q) (hi : i < 77) (hl : Low q u L) (hc : Clear q u)
    (hg : RegEncoding.bit (q (109+i)) u = cin)
    (ha : RippleLaw.word RippleLaw.Cell.a (cells q i) u +
      2 ^ 30 * digit (RippleLaw.high q i) u = a) :
    let v := sf_runB (Fused60.add q i) u
    Trace (Fused60.add q i) u v (Grad.kick 3 (PhaseFuse.eighth L a cin : ℤ)) ∧
      Frame q u v ∧ Low q v (PhaseFuse.low L a cin) := by
  intro v
  obtain ⟨apart, independent, hmap⟩ := geometry q i hq hi
  have clean : RippleLaw.Clean (cells q i) u := by
    rw [hmap]
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hc d (List.mem_range.mp hd)
  have result := RippleLaw.emitted_result q i u apart clean independent
  have len : (cells q i).length = 30 := by simp [hmap]
  have bound : RippleLaw.word RippleLaw.Cell.a (cells q i) u < 2 ^ 30 := by
    unfold RippleLaw.word
    simpa only [List.length_map, len] using
      value_bound ((cells q i).map fun t => RegEncoding.bit t.a u)
  obtain ⟨lowA, highA⟩ := split_operand _ _ a bound ha
  have total : RippleLaw.total (q (109+i)) (cells q i) u = L + a % 2 ^ 30 + cin.toNat := by
    rw [RippleLaw.total, read_low q i L u hl hmap, lowA, hg]
  have carry : RippleLaw.carryPhase (q (109+i)) (cells q i) u =
      Grad.kick 3 (PhaseFuse.carry L a cin : ℤ) := by
    rw [RippleLaw.carryPhase, total, len, PhaseFuse.carry]
  refine ⟨?_, output_low q i L a cin u v (cells q i) hmap total result.output⟩
  rw [← high_carry _ _ L a cin highA, ← carry]
  exact result.trace

private theorem parity_list (q : ℕ → ℕ) (Y : ℕ) (s : B) (js : List ℕ)
    (hy : ∀ j ∈ js, RegEncoding.bit (q (77+j)) s = Y.testBit (116-j)) :
    Trace (js.map (fun j => NOp.rot (q (77+j)) 1 false)) s s
      (Grad.kick 33 ((((js.map fun j => (Y.testBit (116-j)).toNat).sum : ℕ) : ℤ) * 2 ^ 32)) := by
  induction js with
  | nil => simpa [PhaseFuse.kick_zero] using Trace.nil s
  | cons j js ih =>
    have head := Trace.rot s (q (77+j)) 1 false
    rw [positive_rot s _ 1 33 (2 ^ 32) (by norm_num [rotAngle, Angle.toReal] <;> ring),
      hy j List.mem_cons_self] at head
    have tail := ih (fun k hk => hy k (List.mem_cons_of_mem _ hk))
    rw [List.map_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, PhaseFuse.kick_add]
    exact head.append tail

theorem parity_reduce (n : ℕ) :
    Grad.kick 33 ((n : ℤ) * 2 ^ 32) = Grad.kick 33 (((n % 2 : ℕ) : ℤ) * 2 ^ 32) := by
  apply PhaseFuse.kick_modEq
  refine Int.modEq_iff_dvd.mpr ⟨-((n / 2 : ℕ) : ℤ), ?_⟩
  have diff : ((n % 2 : ℕ) : ℤ) - n = -2 * ((n / 2 : ℕ) : ℤ) := by omega
  rw [← sub_mul, diff]
  ring

theorem parity_trace (q : ℕ → ℕ) (Y : ℕ) (s : B)
    (hy : ∀ j < 76, RegEncoding.bit (q (77+j)) s = Y.testBit (116-j)) :
    Trace ((List.range 76).map (fun j => NOp.rot (q (77+j)) 1 false)) s s
      (Grad.kick 33 ((PhaseRows.finalParity Y : ℤ) * 2 ^ 32)) := by
  rw [PhaseRows.finalParity, ← parity_reduce]
  exact parity_list q Y s (List.range 76) (fun j hj => hy j (List.mem_range.mp hj))

end Shor.VE2.Native.NativeBody
