import ForShor.Extensions.VE2.Windowed.VisitStep
import ForShor.Extensions.VE2.Windowed.VisitCount

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf ChunkProgram

variable (source : Source) (τ : ℚ) (wz A n δ bound : ℕ)

private theorem local_of_good (bs : List Block) (h : Good source wz A n δ bound bs)
    (c : Block) (hc : c ∈ bs) : LocalGood source wz A n δ bound c := by
  induction bs with
  | nil => simp at hc
  | cons b bs ih =>
    rw [Good] at h
    rcases List.mem_cons.mp hc with rfl | ht
    · exact h.1
    · exact ih h.2.2 ht

theorem forward_run (bs : List Block) (h : Good source wz A n δ bound bs)
    (t : Model.qs.Basis) (ready : Ready source A t bs) :
    ∃ y : Model.qs.Basis, EncodeY.Runs Model.qs (Q source τ wz A bs) t y ∧
      (∀ b ∈ bs, Loaded source τ wz A n b t y) ∧
      ∀ q, (∀ b ∈ bs, q ∉ R source A b) → RegEncoding.bit q y = RegEncoding.bit q t := by
  induction bs generalizing t with
  | nil =>
    rw [Q]
    refine ⟨t, ⟨?_, trivial, trivial⟩, by simp, fun _ _ => rfl⟩
    rw [NProg.coh, LowerGateClass.evalL_id]
  | cons b bs ih =>
    rw [Good] at h
    rw [Ready] at ready
    obtain ⟨hb, sep, ht⟩ := h
    obtain ⟨y, headRun, headLoaded, headFrame⟩ :=
      visit_run source τ wz A n δ bound b hb t ready.1
    have tailReady := ready_tail source A b bs sep t y ready.2 headFrame
    obtain ⟨x, tailRun, tailLoaded, tailFrame⟩ := ih ht y tailReady
    rw [Q]
    refine ⟨x, EncodeY.Runs.append headRun tailRun, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with heq | hc'
      · subst c
        intro j hj
        obtain ⟨lt, bit⟩ := headLoaded j hj
        refine ⟨lt, Eq.trans (tailFrame (source b.B j) ?_) bit⟩
        intro d hd mem
        have port : source b.B j ∈ ports source A d :=
          List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem)))
        exact sep d hd _ port (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      · have hcGood := local_of_good source wz A n δ bound bs ht c hc'
        have row : c.B.map (fun i => RegEncoding.bit (zWire wz i) y) =
            c.B.map (fun i => RegEncoding.bit (zWire wz i) t) := by
          apply List.map_congr_left
          intro i hi
          apply headFrame
          intro mem
          have below := hcGood.address (zWire wz i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
          exact (Nat.not_lt_of_ge (hb.word _ mem).1) below
        intro j hj
        obtain ⟨lt, bit⟩ := tailLoaded c hc' j hj
        refine ⟨lt, ?_⟩
        rw [bit, ← table_lookup τ wz A c.B (fun i => RegEncoding.bit (zWire wz i) y),
          row, table_lookup]
    · intro q outside
      exact (tailFrame q (fun c hc => outside c (List.mem_cons_of_mem _ hc))).trans
        (headFrame q (outside b List.mem_cons_self))

theorem borrowed_query (bs : List Block) (mono : wz ≤ n)
    (h : Good source wz A n δ bound bs) :
    SparseJoin.BorrowedQuery source τ wz A n δ (bs.map Block.B) (Q source τ wz A bs) := by
  have stat := (passes_static source τ wz A n δ bound bs h).1
  refine ⟨mono, stat.pure, stat.cl, stat.support, ?_⟩
  intro a clean
  have ready := ready_of_clean source wz A n δ bound bs h a clean
  obtain ⟨x, run, loaded, frame⟩ := forward_run source τ wz A n δ bound bs h a ready
  refine ⟨x, run, ?_, ?_⟩
  · intro q hq
    refine (frame q ?_).trans (clean q (mono.trans hq))
    intro b hb mem
    have good := local_of_good source wz A n δ bound bs h b hb
    exact (Nat.not_lt_of_ge hq) (good.word q mem).2
  · intro B hB j hj _
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    exact loaded b hb j hj

end Shor.VE2.Native.Visit
