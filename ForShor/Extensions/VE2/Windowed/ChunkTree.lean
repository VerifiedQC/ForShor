import ForShor.Extensions.VE2.Windowed.ChunkSplit

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

private theorem split_layout (q : ℕ) (A S R : List ℕ)
    (layout : (q :: (A ++ S ++ R)).Nodup) :
    q ∉ A ∧ q ∉ S ∧ q ∉ R ∧ (∀ i ∈ A, i ∉ R) ∧ (∀ i ∈ S, i ∉ R) := by
  obtain ⟨hq, h⟩ := List.nodup_cons.mp layout
  simp only [List.mem_append, not_or] at hq
  have disj := (List.nodup_append.mp h).2.2
  exact ⟨hq.1.1, hq.1.2, hq.2,
    fun i hi hr => disj i (List.mem_append_left _ hi) i hr rfl,
    fun i hi hr => disj i (List.mem_append_right _ hi) i hr rfl⟩

-- The first helper becomes the flag of the child, ahead of the remaining address.
private theorem child_layout (t : ℕ) (A S R : List ℕ)
    (layout : (A ++ (t :: S) ++ R).Nodup) : (t :: (A ++ S ++ R)).Nodup := by
  obtain ⟨hAS, hR, dR⟩ := List.nodup_append.mp layout
  obtain ⟨hA, htS, dS⟩ := List.nodup_append.mp hAS
  obtain ⟨ht, hS⟩ := List.nodup_cons.mp htS
  have htA : t ∉ A := fun h => dS t h t (by simp) rfl
  have htR : t ∉ R := fun h => dR t (List.mem_append_right _ (by simp)) t h rfl
  refine List.nodup_cons.mpr ⟨by simp [htA, ht, htR], ?_⟩
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hA, hS, ?_⟩, hR, ?_⟩
  · intro i hi j hj
    exact dS i hi j (List.mem_cons_of_mem _ hj)
  · intro i hi j hj
    apply dR i _ j hj
    rcases List.mem_append.mp hi with ha | hs
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)

private theorem branch_effect (c q t : ℕ) (A S R : List ℕ) (T : List Bool → ℕ)
    (body : NProg) (hcq : c ≠ q) (hct : c ≠ t) (hqt : q ≠ t)
    (hcR : c ∉ R) (hqR : q ∉ R) (layout : (t :: (A ++ S ++ R)).Nodup)
    (child : ∀ y : Model.qs.Basis, (∀ i ∈ S, RegEncoding.bit i y = false) →
      Effect body y R (RegEncoding.bit t y) (T (A.map fun i => RegEncoding.bit i y)))
    (x : Model.qs.Basis) (clean : ∀ i ∈ t :: S, RegEncoding.bit i x = false) :
    Effect (branch c q t body) x R (RegEncoding.bit c x && RegEncoding.bit q x)
      (T (A.map fun i => RegEncoding.bit i x)) := by
  obtain ⟨htA, htS, htR, _, _⟩ := split_layout t A S R layout
  have ht := clean t (by simp)
  obtain ⟨y, compute, startBits⟩ := gateAnd c q t x hcq hct hqt ht
  have unchanged (i : ℕ) (hi : i ≠ t) : RegEncoding.bit i y = RegEncoding.bit i x := by
    rw [startBits, if_neg hi]
  have enabled : RegEncoding.bit t y = (RegEncoding.bit c x && RegEncoding.bit q x) := by
    rw [startBits, if_pos rfl]
  have readA : (A.map fun i => RegEncoding.bit i y) =
      (A.map fun i => RegEncoding.bit i x) := by
    apply List.map_congr_left
    intro i hi
    exact unchanged i (fun e => htA (e ▸ hi))
  have cleanS : ∀ i ∈ S, RegEncoding.bit i y = false := by
    intro i hi
    rw [unchanged i (fun e => htS (e ▸ hi))]
    exact clean i (List.mem_cons_of_mem _ hi)
  obtain ⟨z, runBody, bodyBits⟩ := child y cleanS
  rw [readA, enabled] at bodyBits
  have frame (i : ℕ) (hi : i ∉ R) : RegEncoding.bit i z = RegEncoding.bit i y := by
    simp [bodyBits, hi]
  have undoReady : RegEncoding.bit t z = (RegEncoding.bit c z && RegEncoding.bit q z) := by
    rw [frame t htR, frame c hcR, frame q hqR, unchanged c hct, unchanged q hqt, enabled]
  obtain ⟨out, undo, finishBits⟩ := gateUndo c q t z hcq hct hqt undoReady
  refine ⟨out, (compute.append runBody).append undo, ?_⟩
  intro i
  by_cases hi : i = t
  · subst i
    simp [finishBits, ht, htR]
  · rw [finishBits, if_neg hi, bodyBits, unchanged i hi]

private theorem below_effect (c : ℕ) (addr scratch R : List ℕ) (T : List Bool → ℕ)
    (layout : (c :: (addr ++ scratch ++ R)).Nodup)
    (enough : addr.length ≤ scratch.length) (x : Model.qs.Basis)
    (clean : ∀ i ∈ scratch, RegEncoding.bit i x = false) :
    Effect (below c addr scratch R T) x R (RegEncoding.bit c x)
      (T (addr.map fun i => RegEncoding.bit i x)) := by
  induction addr generalizing c scratch T x with
  | nil =>
    obtain ⟨hc, h⟩ := List.nodup_cons.mp layout
    have hcR : c ∉ R := fun hr => hc (List.mem_append_right _ hr)
    rw [below]
    exact gateLoad c R (T []) x (List.nodup_append.mp h).2.1 hcR
  | cons q A ih =>
    cases scratch with
    | nil => simp at enough
    | cons t S =>
      have room : A.length ≤ S.length := Nat.le_of_succ_le_succ enough
      obtain ⟨hc, hq⟩ := List.nodup_cons.mp layout
      change (q :: (A ++ (t :: S) ++ R)).Nodup at hq
      obtain ⟨hqA, hqS, hqR, hAR, hSR⟩ := split_layout q A (t :: S) R hq
      have nextLayout := child_layout t A S R (List.nodup_cons.mp hq).2
      have hcq : c ≠ q := fun e => hc (List.mem_cons.mpr (Or.inl e))
      have hct : c ≠ t := fun e => hc (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons.mpr (Or.inl e))))
      have hqt : q ≠ t := fun e => hqS (List.mem_cons.mpr (Or.inl e))
      have hcR : c ∉ R := fun hr => hc (List.mem_append_right _ hr)
      rw [below]
      refine split_effect q A (t :: S) R T (fun a => RegEncoding.bit c a)
        (fun v => branch c q t (below t A S R (fun bits => T (v :: bits))))
        hqA hqS hqR hAR hSR (fun _ _ frame => frame c hcq hcR) ?_ x clean
      intro v a ha
      refine branch_effect c q t A S R (fun bits => T (v :: bits))
        (below t A S R (fun bits => T (v :: bits))) hcq hct hqt hcR hqR nextLayout ?_ a ha
      intro y hy
      exact ih t S (fun bits => T (v :: bits)) nextLayout room y hy

theorem query_bits (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ)
    (layout : (first :: (rest ++ scratch ++ R)).Nodup)
    (enough : rest.length ≤ scratch.length) (x : Model.qs.Basis)
    (clean : ∀ i ∈ scratch, RegEncoding.bit i x = false) :
    Effect (query first rest scratch R T) x R true
      (T ((first :: rest).map fun i => RegEncoding.bit i x)) := by
  obtain ⟨hfA, hfS, hfR, hAR, hSR⟩ := split_layout first rest scratch R layout
  refine split_effect first rest scratch R T (fun _ => true)
    (fun v => below first rest scratch R (fun bits => T (v :: bits)))
    hfA hfS hfR hAR hSR (fun _ _ _ => rfl) ?_ x clean
  intro v a ha
  simpa only [Bool.true_and] using
    below_effect first rest scratch R (fun bits => T (v :: bits)) layout enough a ha

end Shor.VE2.Native.ChunkProgram
