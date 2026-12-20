import ForShor.Extensions.VE2.Windowed.ChunkTree
import ForShor.Extensions.VE2.Windowed.ChunkStatic
import ForShor.Extensions.VE2.Windowed.ChunkCount

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

theorem query_correct (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ)
    (layout : (first :: (rest ++ scratch ++ R)).Nodup)
    (enough : rest.length ≤ scratch.length) :
    let p := query first rest scratch R T
    let count : ℕ := 2 ^ ((first :: rest).length + 1) - 4
    p.Pure ∧
    (∀ o ∈ p, sf_Cl o) ∧
    Within (fun q => q ∈ first :: (rest ++ scratch ++ R)) p ∧
    cnt NOp.nAnd p = count ∧
    cnt NOp.nAdj p = count ∧
    p.numMeas = count ∧
    p.tcost = 4 * count ∧
    ∀ x : Model.qs.Basis, (∀ q ∈ scratch, RegEncoding.bit q x = false) →
      ∃ y : Model.qs.Basis, EncodeY.Runs Model.qs p x y ∧
        (∀ (i : ℕ) (hi : i < R.length),
          RegEncoding.bit R[i] y =
            (RegEncoding.bit R[i] x ^^ (T ((first :: rest).map fun q => RegEncoding.bit q x)).testBit i)) ∧
        (∀ q ∉ R, RegEncoding.bit q y = RegEncoding.bit q x) := by
  intro p count
  obtain ⟨hp, hc, hw⟩ := query_static first rest scratch R T layout enough
  obtain ⟨ha, hd, hm, ht⟩ := query_count first rest scratch R T
  refine ⟨hp, hc, hw, ha, hd, hm, ht, ?_⟩
  intro x clean
  obtain ⟨y, run, bits⟩ := query_bits first rest scratch R T layout enough x clean
  refine ⟨y, run, ?_, ?_⟩
  · intro i hi
    have hR := (List.nodup_append.mp (List.nodup_cons.mp layout).2).2.1
    have mem : R[i] ∈ R := List.getElem_mem hi
    rw [bits, hR.idxOf_getElem i hi]
    simp [mem]
  · intro q hq
    rw [bits]
    simp [hq]

-- The first query preserves the entry conditions for a second helper allocation.
theorem requery_cancel (first : ℕ) (rest scratch fresh R : List ℕ) (T : List Bool → ℕ)
    (layout : (first :: (rest ++ scratch ++ R)).Nodup)
    (enough : rest.length ≤ scratch.length)
    (layout' : (first :: (rest ++ fresh ++ R)).Nodup)
    (enough' : rest.length ≤ fresh.length)
    (x : Model.qs.Basis)
    (clean : ∀ i ∈ scratch, RegEncoding.bit i x = false)
    (clean' : ∀ i ∈ fresh, RegEncoding.bit i x = false) :
    EncodeY.Runs Model.qs
      (query first rest scratch R T ++ query first rest fresh R T) x x := by
  obtain ⟨y, run, bits⟩ := query_bits first rest scratch R T layout enough x clean
  change (((first :: rest) ++ fresh) ++ R).Nodup at layout'
  have sep := (List.nodup_append.mp layout').2.2
  have frame (i : ℕ) (hi : i ∈ (first :: rest) ++ fresh) :
      RegEncoding.bit i y = RegEncoding.bit i x := by
    have hout : i ∉ R := fun h => sep i hi i h rfl
    rw [bits]
    simp [hout]
  have ready : ∀ i ∈ fresh, RegEncoding.bit i y = false := by
    intro i hi
    exact (frame i (List.mem_append.mpr (.inr hi))).trans (clean' i hi)
  have addr : (first :: rest).map (fun i => RegEncoding.bit i y) =
      (first :: rest).map (fun i => RegEncoding.bit i x) := by
    apply List.map_congr_left
    intro i hi
    exact frame i (List.mem_append.mpr (.inl hi))
  obtain ⟨z, run', bits'⟩ := query_bits first rest fresh R T layout' enough' y ready
  have cancel (b m : Bool) : ((b ^^ m) ^^ m) = b := by
    cases b <;> cases m <;> rfl
  have restored : z = x := by
    apply RegEncoding.basis_ext
    intro i
    rw [bits' i, addr, bits i, cancel]
  rw [restored] at run'
  exact EncodeY.Runs.append run run'

end Shor.VE2.Native.ChunkProgram
