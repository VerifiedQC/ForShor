import ForShor.Extensions.VE2.IFLookup
import ForShor.Extensions.VE2.LoweredErase

/-! IF serializes word 0 first, most significant bit first in each word. Lean numbers
the same bank with bit 0 of word 0 first. Reindex the outcomes *and* the mask. -/

set_option warningAsError true

open Shor

namespace Shor.VE2.Native.PhysicalErase

/-- Position in the IF measurement vector of logical bit `i`. -/
def wire (W i : ℕ) := i / W * W + (W - 1 - i % W)

private theorem wire_spec {K W i : ℕ} (hi : i < K * W) :
    wire W i < K * W ∧ wire W (wire W i) = i := by
  have hw : 0 < W := Nat.pos_of_mul_pos_left (by omega : 0 < K * W)
  have hr := Nat.mod_lt i hw
  have hq : i / W < K := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have h := Nat.mul_le_mul_right W hq
  rw [Nat.succ_mul] at h
  have hlt : W - 1 - i % W < W := by omega
  have hdiv : wire W i / W = i / W := by
    rw [wire, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : wire W i % W = W - 1 - i % W := by
    rw [wire, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  constructor
  · unfold wire; omega
  · change wire W i / W * W + (W - 1 - wire W i % W) = i
    rw [hdiv, hmod, Nat.mul_comm, show W - 1 - (W - 1 - i % W) = i % W by omega,
      Nat.div_add_mod]

/-- Convert the recorded outcomes without changing the word order. -/
def logical (W : ℕ) (z : Record) : Record := (List.range z.length).map fun i => z.getD (wire W i) false

/-- Count set bits in the intersection of the IF measurement and coefficient, in
IF wire order. Wire `j*W+t` reads bit `W-1-t` of the selected word at slot `j`. -/
def sourceParity (k W : ℕ) (T : ℕ → ℕ) (v : ℕ) (z : Record) : Bool :=
  ((List.range z.length).filter fun i => z.getD i false &&
    (T (v / 2 ^ k * 2 ^ k + IFLookup.perm k (v % 2 ^ k) (i / W))).testBit (W - 1 - i % W)).length % 2 == 1

theorem parity (k W : ℕ) (T : ℕ → ℕ) (hT : ∀ v, T v < 2 ^ W) (v : ℕ) (z : Record)
    (hz : z.length = 2 ^ k * W) :
    dotParity (logical W z) (IFLookup.B k W T v) = sourceParity k W T v z := by
  let p := fun i => (logical W z).getD i false && (IFLookup.B k W T v).testBit i
  have hw : ∀ i ∈ List.range z.length, wire W i < z.length ∧ wire W (wire W i) = i := by
    intro i hi
    rw [hz] at hi ⊢
    exact wire_spec (List.mem_range.mp hi)
  have perm : ((List.range z.length).map (wire W)).Perm (List.range z.length) := by
    have hnd : ((List.range z.length).map (wire W)).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj he
      rw [← (hw i hi).2, he, (hw j hj).2]
    apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
    · intro i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact List.mem_range.mpr (hw j hj).1
      · intro hi
        exact List.mem_map.mpr ⟨_, List.mem_range.mpr (hw i hi).1, (hw i hi).2⟩
  have hlen : (logical W z).length = z.length := by simp [logical]
  unfold dotParity sourceParity
  rw [hlen, ← (perm.filter p).length_eq, List.filter_map, List.length_map]
  congr 3
  apply List.filter_congr
  intro i hi
  have hpos : 0 < W := by
    by_contra! h
    simp [hz, show W = 0 by omega] at hi
  have hq : i / W < 2 ^ k := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hz]; exact List.mem_range.mp hi)
  have hbit := QROAM.sf_digit_testBit W (fun j => T (v / 2 ^ k * 2 ^ k + IFLookup.perm k (v % 2 ^ k) j))
    (2 ^ k) (fun _ _ => hT _) _ hq (W - 1 - i % W) (by omega)
  have hget : (logical W z).getD (wire W i) false = z.getD i false := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact (hw i hi).1)]
    simp [logical, (hw i hi).2]
  change ((logical W z).getD (wire W i) false && (IFLookup.B k W T v).testBit (wire W i)) = _
  rw [hget, IFLookup.B, IFLookup.junk, wire, hbit]

end Shor.VE2.Native.PhysicalErase

#print axioms Shor.VE2.Native.PhysicalErase.parity
