import ForShor.Extensions.VE2.Windowed.EndpointDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open BasisTrace

attribute [local irreducible] heap56

variable {R : RunLayout} {extras : List ℕ} {b t v : Model.qs.Basis}
    {x z : ℕ → Bool} {y : ℕ} {α : ℂ}

theorem pullback_live (ha : Active R extras x z t) :
    Live 77 77 heap56 x z (pullback R extras t) := by
  exact ⟨ha.control, ha.source, ha.clean, ha.scratch⟩

theorem pullback_agree (R : RunLayout) (extras : List ℕ) (t : Model.qs.Basis) :
    MapAgree (place R extras) (Finset.range (C + 64)) (pullback R extras t) t := by
  exact fun _ _ => rfl

theorem place_range (extras : List ℕ) (hc : R.cat.width = 33) :
    Set.InjOn (place R extras) ↑(Finset.range (C + 64)) ∧
    (Finset.range (C + 64)).image (place R extras) =
      ((paid R extras).qubits ++ R.cat.qubits).toFinset := by
  have h := place_bij R extras hc
  constructor
  · intro p hp q hq
    exact h.2.1 (Finset.mem_range.mp hp) (Finset.mem_range.mp hq)
  · ext q
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact h.1 (Finset.mem_range.mp hi)
    · intro hq
      obtain ⟨i, hi, e⟩ := h.2.2 hq
      exact ⟨i, Finset.mem_range.mpr hi, e⟩

theorem shifted_correspondence (extras : List ℕ) (hc : R.cat.width = 33)
    (t : Model.qs.Basis) (y : ℕ) :
    MapAgree (place R extras) (Finset.range (C + 64))
      (RegEncoding.writeNat (cat 77 heap56) y (pullback R extras t))
      (RegEncoding.writeNat R.cat y t) ∧
    MapFrame (place R extras) (Finset.range (C + 64)) t (RegEncoding.writeNat R.cat y t) := by
  obtain ⟨inj, image⟩ := place_range extras hc
  have port (i : ℕ) (hi : i < 33) : W1.Lookup.qAt (cat 77 heap56) i ∈
      Finset.range (C + 64) := by
    have e : W1.Lookup.qAt (cat 77 heap56) i = C + (32 - i) :=
      (cat_ports 77 117 heap56).2.1 i hi
    rw [e, Finset.mem_range]
    omega
  have readPort (r : Reg) (s : Model.qs.Basis) (i : ℕ) (hi : i < r.width) :
      RegEncoding.bit (W1.Lookup.qAt r i) (RegEncoding.writeNat r y s) = y.testBit i := by
    let q := W1.Lookup.qAt r i
    change (if q ∈ r.qubits then y.testBit (r.qubits.idxOf q) else s q) = _
    rw [if_pos (show q ∈ r.qubits from W1.Lookup.qAt_mem r hi)]
    have hl : i < r.qubits.length := hi
    unfold q W1.Lookup.qAt
    rw [List.getD_eq_getElem _ _ hl, List.Nodup.idxOf_getElem r.nodup i hl]
  have width := (cat_ports 77 117 heap56).1
  constructor
  · intro q hq
    by_cases hm : q ∈ (cat 77 heap56).qubits
    · obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt _).mp hm
      rw [cat_port R extras i (by omega), readPort R.cat t i (by omega),
        readPort _ _ i hi]
    · have out : place R extras q ∉ R.cat.qubits := by
        intro h
        obtain ⟨i, hi, e⟩ := (W1.Lookup.mem_iff_qAt _).mp h
        have lt : i < 33 := by omega
        have eq := inj (port i lt) hq ((cat_port R extras i lt).trans e)
        exact hm ((W1.Lookup.mem_iff_qAt _).mpr ⟨i, by omega, eq⟩)
      rw [RegEncoding.bit_writeNat_out _ _ _ _ out, RegEncoding.bit_writeNat_out _ _ _ _ hm]
      <;> rfl
  · intro q hq
    rw [image] at hq
    exact RegEncoding.bit_writeNat_out _ _ _ _ (fun h =>
      hq (List.mem_toFinset.mpr (List.mem_append.mpr (.inr h))))

theorem shifted_unique (hc : R.cat.width = 33)
    (ha : MapAgree (place R extras) (Finset.range (C + 64))
      (RegEncoding.writeNat (cat 77 heap56) y (pullback R extras t)) v)
    (hf : MapFrame (place R extras) (Finset.range (C + 64)) t v) :
    v = RegEncoding.writeNat R.cat y t := by
  obtain ⟨a, f⟩ := shifted_correspondence extras hc t y
  apply RegEncoding.basis_ext
  intro q
  by_cases h : q ∈ (Finset.range (C + 64)).image (place R extras)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact (ha i hi).trans (a i hi).symm
  · exact (hf q h).trans (f q h).symm

theorem middle56_of_trace (hc : R.cat.width = 33)
    (ht : let s := pullback R extras (sf_runB (gatherP R extras) b)
          Trace (GeneralLeaf.program 77 117 heap56) s
            (RegEncoding.writeNat (cat 77 heap56) y s) α) :
    Middle56 R extras b y α := by
  unfold Middle56
  intro t
  obtain ⟨v, action, ha, hf⟩ := mapped_measured ht
    (fun o ho q hq => Finset.mem_range.mpr (local56_within o ho q hq))
    (place_range extras hc).1 (pullback_agree R extras t)
  rw [shifted_unique hc ha hf] at action
  exact action

#print axioms pullback_live
#print axioms pullback_agree
#print axioms place_range
#print axioms shifted_correspondence
#print axioms shifted_unique
#print axioms middle56_of_trace

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
