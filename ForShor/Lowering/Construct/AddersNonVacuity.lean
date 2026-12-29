import ForShor.Lowering.Construct.Adders
import ForShor.Lowering.Construct.AddersProofs
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Construct.DirtyToffoliNonVacuity

/-!
Concrete witnesses for the adder semantics at the standard model `Shor.Model.qs` (whose basis is
`ModelBasis = ℕ → Bool`), at widths `128` and `16384`. Every hypothesis is discharged by a
general lemma in the width, never by `decide` at the large width.
-/

namespace NVWitness

open Shor Shor.AF.Quotient Shor.Model ForShor.Lowering.Tree ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.Adders

example : Shor.Model.qs.Basis = ModelBasis := rfl

/-! ## Canonical register lists -/

/-- The first register `0, …, w-1`. -/
def RA (w : ℕ) : List ℕ := List.range w
/-- The second register `w, …, 2w-1`. -/
def RB (w : ℕ) : List ℕ := (List.range w).map (w + ·)
/-- The carry ancillas `2w, …, 3w-2` of the Gidney layout. -/
def RC (w : ℕ) : List ℕ := (List.range (w - 1)).map (2 * w + ·)

theorem RA_length (w : ℕ) : (RA w).length = w := by simp [RA]
theorem RB_length (w : ℕ) : (RB w).length = w := by simp [RB]
theorem RC_length (w : ℕ) : (RC w).length = w - 1 := by simp [RC]

theorem RAB_eq (w : ℕ) : RA w ++ RB w = List.range (w + w) := by
  simp [RA, RB, List.range_add]

theorem nodup_cuc (w : ℕ) : (RA w ++ RB w ++ [2 * w]).Nodup := by
  rw [RAB_eq]
  have : List.range (w + w) ++ [2 * w] = List.range (2 * w + 1) := by
    rw [List.range_succ]; congr 2; omega
  rw [this]; exact List.nodup_range

theorem nodup_gid (w : ℕ) : (RA w ++ RB w ++ RC w).Nodup := by
  rw [RAB_eq, show w + w = 2 * w by omega]
  have : List.range (2 * w) ++ RC w = List.range (2 * w + (w - 1)) := by
    rw [List.range_add, RC]
  rw [this]; exact List.nodup_range

/-- A ground input: bits `q < 2w` with `q % 3 = 0` set. -/
def sIn (w : ℕ) : ModelBasis := fun q => decide (q < 2 * w ∧ q % 3 = 0)

theorem sIn_anc (w : ℕ) : sIn w (2 * w) = false := by simp [sIn]

theorem sIn_carry (w : ℕ) : ∀ q ∈ RC w, sIn w q = false := by
  intro q hq
  simp only [RC, List.mem_map, List.mem_range] at hq
  obtain ⟨i, _, rfl⟩ := hq
  simp only [sIn, decide_eq_false_iff_not, not_and]
  intro h; omega

/-! ## C1 -/

theorem cuccaro_canon (w : ℕ) (hw : 2 ≤ w) (s : ModelBasis) (hs : s (2 * w) = false) :
    run (cuccaroAdd w (fun i => (RA w).getD i 0) (fun i => (RB w).getD i 0) (2 * w)) s =
      writeList (RB w) ((toNatList (RA w) s + toNatList (RB w) s) % 2 ^ w) s := by
  have h := cuccaro_add (RA w) (RB w) (2 * w) s (by simp [RA_length, RB_length])
    (by rw [RB_length]; exact hw) (nodup_cuc w) hs
  rwa [RB_length] at h

theorem c1_128 :
    run (cuccaroAdd 128 (fun i => (RA 128).getD i 0) (fun i => (RB 128).getD i 0) 256) (sIn 128) =
      writeList (RB 128) ((toNatList (RA 128) (sIn 128) + toNatList (RB 128) (sIn 128)) % 2 ^ 128)
        (sIn 128) :=
  cuccaro_canon 128 (by norm_num) _ (sIn_anc 128)

theorem c1_16384 :
    run (cuccaroAdd 16384 (fun i => (RA 16384).getD i 0) (fun i => (RB 16384).getD i 0) 32768)
        (sIn 16384) =
      writeList (RB 16384)
        ((toNatList (RA 16384) (sIn 16384) + toNatList (RB 16384) (sIn 16384)) % 2 ^ 16384)
        (sIn 16384) :=
  cuccaro_canon 16384 (by norm_num) _ (sIn_anc 16384)

/-! ## C2 -/

theorem gidney_canon (w : ℕ) (hw : 2 ≤ w) (s : ModelBasis) (hs : ∀ q ∈ RC w, s q = false) :
    run (gidneyAdd w (fun i => (RA w).getD i 0) (fun i => (RB w).getD i 0)
        (fun i => (RC w).getD (i - 1) 0)) s =
      writeList (RB w) ((toNatList (RA w) s + toNatList (RB w) s) % 2 ^ w) s := by
  have h := gidney_add (RA w) (RB w) (RC w) s (by simp [RA_length, RB_length])
    (by rw [RB_length]; exact hw) (by rw [RC_length, RB_length]) (nodup_gid w) hs
  rwa [RB_length] at h

theorem c2_128 :
    run (gidneyAdd 128 (fun i => (RA 128).getD i 0) (fun i => (RB 128).getD i 0)
        (fun i => (RC 128).getD (i - 1) 0)) (sIn 128) =
      writeList (RB 128) ((toNatList (RA 128) (sIn 128) + toNatList (RB 128) (sIn 128)) % 2 ^ 128)
        (sIn 128) :=
  gidney_canon 128 (by norm_num) _ (sIn_carry 128)

theorem c2_16384 :
    run (gidneyAdd 16384 (fun i => (RA 16384).getD i 0) (fun i => (RB 16384).getD i 0)
        (fun i => (RC 16384).getD (i - 1) 0)) (sIn 16384) =
      writeList (RB 16384)
        ((toNatList (RA 16384) (sIn 16384) + toNatList (RB 16384) (sIn 16384)) % 2 ^ 16384)
        (sIn 16384) :=
  gidney_canon 16384 (by norm_num) _ (sIn_carry 16384)

/-! ## C4 -/

theorem sliced_canon (w shift : ℕ) (h2 : 2 ≤ w - shift) (s : ModelBasis) (hs : s (2 * w) = false) :
    run (slicedAdd w shift false (fun i => (RA w).getD i 0) (fun i => (RB w).getD i 0) (2 * w)) s =
      writeList (RB w) ((toNatList (RB w) s + 2 ^ shift * toNatList (RA w) s) % 2 ^ w) s := by
  have h := sliced_add (RA w) (RB w) (2 * w) shift s (by simp [RA_length, RB_length])
    (by rw [RB_length]; exact h2) (nodup_cuc w) hs
  rwa [RB_length] at h

theorem c4_16384_7 :
    run (slicedAdd 16384 7 false (fun i => (RA 16384).getD i 0) (fun i => (RB 16384).getD i 0)
        32768) (sIn 16384) =
      writeList (RB 16384)
        ((toNatList (RB 16384) (sIn 16384) + 2 ^ 7 * toNatList (RA 16384) (sIn 16384)) % 2 ^ 16384)
        (sIn 16384) :=
  sliced_canon 16384 7 (by norm_num) _ (sIn_anc 16384)

theorem c4_128_126 :
    run (slicedAdd 128 126 false (fun i => (RA 128).getD i 0) (fun i => (RB 128).getD i 0) 256)
        (sIn 128) =
      writeList (RB 128)
        ((toNatList (RB 128) (sIn 128) + 2 ^ 126 * toNatList (RA 128) (sIn 128)) % 2 ^ 128)
        (sIn 128) :=
  sliced_canon 128 126 (by norm_num) _ (sIn_anc 128)

end NVWitness
