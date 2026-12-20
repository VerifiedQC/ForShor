import ForShor.Extensions.VE2.Windowed.GeoPorts
import ForShor.Extensions.VE2.Windowed.GeoScratch

namespace Shor.VE2.Native.Visit.Geo

variable (d k r A : ℕ)

theorem layout_of_ranges (x : Block) (S : List ℕ) (lo mid cap : ℕ)
    (hlo : w d k r ≤ lo) (hmid : lo ≤ mid) (hcap : mid ≤ cap)
    (hd : Wired.Range 0 (w d k r) (D (w d k r) x))
    (hw : Wired.Range lo mid (R (src d k r A) A x))
    (hs : Wired.Range mid cap S) (hlen : x.rest.length ≤ S.length) :
    Layout (src d k r A) (w d k r) A cap x S := by
  have hstart := le_trans hlo hmid
  refine ⟨?_, by simpa only [List.length_map] using hlen,
    fun q hq => le_trans hstart (hs.2 q hq).1, ?_⟩
  · change (D (w d k r) x ++ S ++ R (src d k r A) A x).Nodup
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd.1, hs.1, ?_⟩, hw.1, ?_⟩
    · intro u hu v hv
      exact ne_of_lt (lt_of_lt_of_le (hd.2 u hu).2 (le_trans hstart (hs.2 v hv).1))
    · intro u hu v hv
      rcases List.mem_append.mp hu with hD | hS
      · exact ne_of_lt (lt_of_lt_of_le (hd.2 u hD).2 (le_trans hlo (hw.2 v hv).1))
      · exact ne_of_gt (lt_of_lt_of_le (hw.2 v hv).2 (hs.2 u hS).1)
  · intro q hq
    rcases List.mem_append.mp hq with hDS | hR
    · rcases List.mem_append.mp hDS with hD | hS
      · exact lt_of_lt_of_le (hd.2 q hD).2 (le_trans hstart hcap)
      · exact (hs.2 q hS).2
    · exact lt_of_lt_of_le (hw.2 q hR).2 hcap

private theorem slot_le {i j : ℕ} (h : i ≤ j) : p d k r A i ≤ p d k r A j := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right A h) (w d k r)

theorem localAt (hr : 0 < r) (hrk : r ≤ k) (hk : k - 1 ≤ A) (T : List ℕ) (F : ℕ)
    (hlen : T.length = A) (hT : Wired.Range (n d k r A) F T) (hF : n d k r A ≤ F)
    (i : ℕ) (hi : i ≤ d) :
    let x := block d k r A T i
    LocalGood (src d k r A) (w d k r) A (n d k r A) (δ r) F x ∧
      ∀ q ∈ ports (src d k r A) A x, p d k r A i ≤ q := by
  obtain ⟨hd, hw⟩ := portsAt d k r A hr hrk T i hi
  obtain ⟨hf, hfw, hv, hrv⟩ := scratch d k r A hrk hk T F hlen hT hF i hi
  have hlo : w d k r ≤ p d k r A i := Nat.le_add_right _ _
  have hmid := slot_le d k r A (Nat.le_succ i)
  have hend : p d k r A (i + 1) ≤ n d k r A := slot_le d k r A (Nat.succ_le_succ hi)
  have hrest : (block d k r A T i).rest.length = b d k r i - 1 :=
    (interval (i * k + 1) (b d k r i - 1)).1
  refine ⟨⟨fun q hq => (hd.2 q hq).2, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact ⟨le_trans hlo (hw.2 q hq).1, lt_of_lt_of_le (hw.2 q hq).2 hend⟩
  · exact layout_of_ranges d k r A _ _ _ _ _ hlo hmid (le_trans hend (Nat.le_add_right _ _))
      hd hw hfw (le_of_eq (hrest.trans hf.symm))
  · exact layout_of_ranges d k r A _ _ _ _ _ hlo hmid (le_trans hend hF)
      hd hw hrv (le_of_eq (hrest.trans hv.symm))
  · intro q hq
    simp only [ports, List.mem_append] at hq
    rcases hq with (hR | hfwq) | hrvq
    · exact (hw.2 q hR).1
    · exact le_trans hmid (hfw.2 q hfwq).1
    · exact le_trans hmid (hrv.2 q hrvq).1

theorem apartAt (hr : 0 < r) (hrk : r ≤ k) (hk : k - 1 ≤ A) (T : List ℕ) (F : ℕ)
    (hlen : T.length = A) (hT : Wired.Range (n d k r A) F T) (hF : n d k r A ≤ F)
    (i j : ℕ) (hij : i < j) (hj : j ≤ d) :
    ∀ q ∈ ports (src d k r A) A (block d k r A T j),
      q ∉ R (src d k r A) A (block d k r A T i) := by
  intro q hq hword
  have lower := (localAt d k r A hr hrk hk T F hlen hT hF j hj).2 q hq
  have hw := (portsAt d k r A hr hrk T i (le_trans (Nat.le_of_lt hij) hj)).2
  have sep := slot_le d k r A (Nat.succ_le_of_lt hij)
  exact (not_lt_of_ge (le_trans sep lower)) (hw.2 q hword).2

theorem combine (hr : 0 < r) (hrk : r ≤ k) (hk : k - 1 ≤ A) (T : List ℕ) (F : ℕ)
    (hlen : T.length = A) (hT : Wired.Range (n d k r A) F T) (hF : n d k r A ≤ F)
    (L : List ℕ) (ordered : L.Pairwise (· < ·)) (bounded : ∀ i ∈ L, i ≤ d) :
    Good (src d k r A) (w d k r) A (n d k r A) (δ r) F (L.map (block d k r A T)) := by
  induction L with
  | nil => simp only [List.map_nil, Good, True.intro]
  | cons i L ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    have hi := bounded i List.mem_cons_self
    have rest : ∀ j ∈ L, j ≤ d := fun j hj => bounded j (List.mem_cons_of_mem i hj)
    rw [List.map_cons, Good]
    refine ⟨(localAt d k r A hr hrk hk T F hlen hT hF i hi).1, ?_, ih tail rest⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact apartAt d k r A hr hrk hk T F hlen hT hF i j (before j hj) (rest j hj)

end Shor.VE2.Native.Visit.Geo
