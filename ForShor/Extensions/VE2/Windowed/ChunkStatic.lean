import ForShor.Extensions.VE2.Windowed.ChunkProgram

namespace Shor.VE2.Native.ChunkProgram

private def chunkStatic (S : ℕ → Prop) (p : NProg) : Prop :=
  p.Pure ∧ (∀ o ∈ p, sf_Cl o) ∧ Within S p

private theorem chunkStatic_append {S : ℕ → Prop} {p r : NProg}
    (hp : chunkStatic S p) (hr : chunkStatic S r) : chunkStatic S (p ++ r) := by
  refine ⟨pure_append hp.1 hr.1, ?_, within_append hp.2.2 hr.2.2⟩
  intro o ho
  exact (List.mem_append.mp ho).elim (hp.2.1 o) (hr.2.1 o)

private theorem chunkStatic_single {S : ℕ → Prop} {o : NOp}
    (hp : o.Pure) (hcl : sf_Cl o) (hw : ∀ i ∈ o.qubits, S i) : chunkStatic S [o] := by
  refine ⟨?_, ?_, within_single hw⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hp
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hcl

private theorem chunkStatic_x {S : ℕ → Prop} {q : ℕ} (hq : S q) :
    chunkStatic S [.x q] := by
  refine chunkStatic_single True.intro True.intro ?_
  intro i hi
  have e : i = q := List.mem_singleton.mp hi
  exact e.symm ▸ hq

private theorem chunkStatic_branch {S : ℕ → Prop} {c q t : ℕ} {body : NProg}
    (hc : S c) (hq : S q) (ht : S t) (sep : c ≠ q ∧ c ≠ t ∧ q ≠ t)
    (hb : chunkStatic S body) : chunkStatic S (branch c q t body) := by
  have hw : ∀ i ∈ [c, q, t], S i := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro i (rfl | rfl | rfl)
    exacts [hc, hq, ht]
  unfold branch
  refine chunkStatic_append (chunkStatic_append ?_ hb) ?_
  · exact chunkStatic_single True.intro sep hw
  · exact chunkStatic_single True.intro sep hw

private theorem chunkStatic_load {S : ℕ → Prop} {c : ℕ} {R : List ℕ} (k : ℕ)
    (hc : S c) (hR : ∀ i ∈ R, S i) (sep : c ∉ R) : chunkStatic S (loadK c R k) := by
  refine ⟨?_, sf_u3_loadK_cl c R k sep, ?_⟩
  · intro o ho
    simp only [loadK, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    exact True.intro
  · intro o ho
    simp only [loadK, List.mem_map, List.mem_filter, List.mem_range] at ho
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := ho
    simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
    rintro i (rfl | rfl)
    exacts [hc, hR _ (sf_gq_mem R j hj)]

-- Keep the ambient support fixed while moving the next helper to the flag port.
private theorem chunkStatic_below {S : ℕ → Prop} (c : ℕ) (addr scratch R : List ℕ)
    (T : List Bool → ℕ) (layout : (c :: (addr ++ (scratch ++ R))).Nodup)
    (enough : addr.length ≤ scratch.length) (hc : S c) (ha : ∀ i ∈ addr, S i)
    (hs : ∀ i ∈ scratch, S i) (hR : ∀ i ∈ R, S i) : chunkStatic S (below c addr scratch R T) := by
  induction addr generalizing c scratch T with
  | nil =>
    rw [below]
    exact chunkStatic_load _ hc hR (fun h => (List.nodup_cons.mp layout).1
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr h)))))
  | cons q qs ih =>
    cases scratch with
    | nil => simp at enough
    | cons t ts =>
      change (c :: q :: (qs ++ (t :: (ts ++ R)))).Nodup at layout
      obtain ⟨nc, htail⟩ := List.nodup_cons.mp layout
      obtain ⟨nq, hrest⟩ := List.nodup_cons.mp htail
      have mt : t ∈ qs ++ (t :: (ts ++ R)) := List.mem_append.mpr (.inr (.head _))
      have sep : c ≠ q ∧ c ≠ t ∧ q ≠ t :=
        ⟨fun e => nc (List.mem_cons.mpr (.inl e)),
         fun e => nc (List.mem_cons.mpr (.inr (by rw [e]; exact mt))),
         fun e => nq (by rw [e]; exact mt)⟩
      obtain ⟨hqs, hts, disj⟩ := List.nodup_append.mp hrest
      obtain ⟨nt, hts'⟩ := List.nodup_cons.mp hts
      have child : (t :: (qs ++ (ts ++ R))).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hqs, hts', ?_⟩⟩
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact disj t h t (.head _) rfl
          · exact nt h
        · exact fun i hi j hj => disj i hi j (.tail _ hj)
      have hq := ha q (.head _)
      have ht := hs t (.head _)
      have sub (U : List Bool → ℕ) : chunkStatic S (below t qs ts R U) :=
        ih t ts U child (Nat.le_of_succ_le_succ enough) ht
          (fun i hi => ha i (.tail _ hi)) (fun i hi => hs i (.tail _ hi))
      rw [below]
      exact chunkStatic_append
        (chunkStatic_append (chunkStatic_x hq)
          (chunkStatic_branch hc hq ht sep (sub (fun bits => T (false :: bits)))))
        (chunkStatic_append (chunkStatic_x hq)
          (chunkStatic_branch hc hq ht sep (sub (fun bits => T (true :: bits)))))

theorem query_static (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ)
    (layout : (first :: (rest ++ scratch ++ R)).Nodup)
    (enough : rest.length ≤ scratch.length) :
    let p := query first rest scratch R T
    p.Pure ∧ (∀ o ∈ p, sf_Cl o) ∧ Within (fun q => q ∈ first :: (rest ++ scratch ++ R)) p := by
  let S := fun q => q ∈ first :: (rest ++ scratch ++ R)
  have hf : S first := List.Mem.head _
  have sub (U : List Bool → ℕ) : chunkStatic S (below first rest scratch R U) := by
    rw [List.append_assoc] at layout
    refine chunkStatic_below first rest scratch R U layout enough hf ?_ ?_ ?_
    · exact fun i hi => List.Mem.tail _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hi))))
    · exact fun i hi => List.Mem.tail _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hi))))
    · exact fun i hi => List.Mem.tail _ (List.mem_append.mpr (.inr hi))
  exact chunkStatic_append
    (chunkStatic_append (chunkStatic_x hf) (sub (fun bits => T (false :: bits))))
    (chunkStatic_append (chunkStatic_x hf) (sub (fun bits => T (true :: bits))))

end Shor.VE2.Native.ChunkProgram
