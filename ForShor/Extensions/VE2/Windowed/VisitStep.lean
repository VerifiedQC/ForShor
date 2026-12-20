import ForShor.Extensions.VE2.Windowed.VisitDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf ChunkProgram

variable (source : Source) (τ : ℚ) (wz A n δ bound : ℕ)

theorem ready_of_clean (bs : List Block) (h : Good source wz A n δ bound bs)
    (t : Model.qs.Basis) (clean : Wired.Clean wz t) : Ready source A t bs := by
  induction bs with
  | nil => exact True.intro
  | cons b bs ih =>
    rw [Good] at h
    rw [Ready]
    refine ⟨?_, ih h.2.2⟩
    intro q hq
    apply clean q
    simp only [ports, List.mem_append] at hq
    rcases hq with (word | fwd) | rev
    · exact (h.1.word q word).1
    · exact h.1.forward.scratch q fwd
    · exact h.1.reverse.scratch q rev

theorem ready_tail (b : Block) (bs : List Block) (sep : Apart source A b bs)
    (t y : Model.qs.Basis) (ready : Ready source A t bs)
    (frame : ∀ q ∉ R source A b, RegEncoding.bit q y = RegEncoding.bit q t) :
    Ready source A y bs := by
  induction bs with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [Ready] at ready ⊢
    constructor
    · intro q hq
      exact (frame q (sep c List.mem_cons_self q hq)).trans (ready.1 q hq)
    · exact ih (fun d hd => sep d (List.mem_cons_of_mem c hd)) ready.2

theorem table_lookup (B : List ℕ) (z : ℕ → Bool) :
    table τ wz A B (B.map z) = ChunkLaw.lookup τ wz A B z := by
  have entries : ((B.zip (B.map z)).map fun p => if p.2 then Leaf.encC τ wz A p.1 else 0) =
      (B.map fun i => if z i then Leaf.encC τ wz A i else 0) := by
    induction B with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.zip_cons_cons, ih]
  unfold table ChunkLaw.lookup
  rw [entries]

theorem visit_run (b : Block) (h : LocalGood source wz A n δ bound b)
    (t : Model.qs.Basis) (zero : ∀ q ∈ ports source A b, RegEncoding.bit q t = false) :
    ∃ y : Model.qs.Basis, EncodeY.Runs Model.qs (visit source τ wz A b b.fwd) t y ∧
      Loaded source τ wz A n b t y ∧
      ∀ q ∉ R source A b, RegEncoding.bit q y = RegEncoding.bit q t := by
  obtain ⟨_, _, _, _, _, _, _, run⟩ := query_correct (zWire wz b.first)
    (b.rest.map (zWire wz)) b.fwd (R source A b) (table τ wz A b.B)
    h.forward.distinct h.forward.enough
  have clean : ∀ q ∈ b.fwd, RegEncoding.bit q t = false := by
    intro q hq
    exact zero q (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hq))))
  obtain ⟨y, runs, bits, frame⟩ := run t clean
  refine ⟨y, runs, ?_, frame⟩
  intro j hj
  have hjR : j < (R source A b).length := by simpa [R] using hj
  have index : (R source A b)[j] = source b.B j := by simp [R]
  have mem : source b.B j ∈ R source A b := index ▸ List.getElem_mem hjR
  have init := zero (source b.B j) (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  have row : (zWire wz b.first :: b.rest.map (zWire wz)).map (fun q => RegEncoding.bit q t) =
      b.B.map (fun i => RegEncoding.bit (zWire wz i) t) := by
    change (b.B.map (zWire wz)).map (fun q => RegEncoding.bit q t) = _
    simp only [List.map_map, Function.comp_def]
  refine ⟨(h.word _ mem).2, ?_⟩
  have bit := bits j hjR
  rw [index, init, row, table_lookup] at bit
  simpa using bit

end Shor.VE2.Native.Visit
