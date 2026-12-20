import ForShor.Extensions.VE2.Windowed.PrefixDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PrefixLookup

open GeneralLeaf ChunkProgram

theorem interval_spec (a l : ℕ) :
    (interval a l).length = l ∧ Wired.Range a (a + l) (interval a l) := by
  refine ⟨by simp [interval], ?_, ?_⟩
  · have hinj : Function.Injective (fun j : ℕ => a + j) :=
      fun _ _ h => Nat.add_left_cancel h
    exact List.Nodup.map hinj List.nodup_range
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨Nat.le_add_right a j, Nat.add_lt_add_left (List.mem_range.mp hj) a⟩

theorem split_range (a l : ℕ) : List.range a ++ interval a l = List.range (a + l) := by
  unfold interval
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, ih, Nat.add_succ,
      List.range_succ]
    rfl

theorem interval_cons (a l : ℕ) : interval a (l + 1) = a :: interval (a + 1) l := by
  have h : List.range (l + 1) = 0 :: interval 1 l := by
    rw [Nat.add_comm l 1, ← split_range]
    rfl
  unfold interval
  rw [h]
  simp [interval, List.map_map, Function.comp_def, Nat.add_assoc]

theorem chunkLen_pos (d k r h : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    1 ≤ chunkLen d k r h := by
  unfold chunkLen
  split <;> omega

theorem chunkIdx_cons (d k r h : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    chunkIdx d k r h = h * k :: interval (h * k + 1) (chunkLen d k r h - 1) := by
  have hb := chunkLen_pos d k r h hr hrk
  calc
    chunkIdx d k r h = interval (h * k) (chunkLen d k r h - 1 + 1) := by
      unfold chunkIdx
      rw [Nat.sub_add_cancel hb]
    _ = h * k :: interval (h * k + 1) (chunkLen d k r h - 1) := interval_cons _ _

theorem addrWires_eq_cons (d k r h : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    addrFirst d k r h :: addrRest d k r h = addrWires d k r h := by
  unfold addrWires addrFirst addrRest
  rw [chunkIdx_cons d k r h hr hrk, List.map_cons]

theorem chunkIdx_headD (d k r h : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    (chunkIdx d k r h).headD 0 = h * k := by
  rw [chunkIdx_cons d k r h hr hrk]
  rfl

theorem wordSource_chunkIdx (d k r A h j : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    wordSource d k r A (chunkIdx d k r h) j = wordBase d k r A h + (A - 1 - j) := by
  have hk : 0 < k := lt_of_lt_of_le hr hrk
  unfold wordSource
  rw [chunkIdx_headD d k r h hr hrk, Nat.mul_div_cancel h hk]

theorem flatten_prefix (d k r t : ℕ) (ht : t ≤ d) :
    ((List.range t).map (chunkIdx d k r)).flatten = List.range (t * k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hne : t ≠ d := by omega
    rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega), Nat.succ_mul]
    simpa [chunkIdx, chunkLen, hne] using split_range (t * k) k

theorem flatten_chunks (d k r : ℕ) :
    (chunksOf d k r).flatten = List.range (wzOf d k r) := by
  unfold chunksOf
  rw [List.range_succ, List.map_append, List.flatten_append, flatten_prefix d k r d le_rfl]
  simpa [chunkIdx, chunkLen, wzOf] using split_range (d * k) r

theorem chunks_perm (d k r : ℕ) :
    (chunksOf d k r).flatten.Perm (List.range (wzOf d k r)) := by
  rw [flatten_chunks]

theorem wordBase_le (d k r A : ℕ) {i j : ℕ} (h : i ≤ j) :
    wordBase d k r A i ≤ wordBase d k r A j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right A h) (wzOf d k r)

theorem wordBase_succ (d k r A h : ℕ) :
    wordBase d k r A (h + 1) = wordBase d k r A h + A := by
  simp only [wordBase, Nat.succ_mul, Nat.add_assoc]

private theorem reflected_range (lo m : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (nd : xs.Nodup) (bound : ∀ j ∈ xs, j < m)
    (hf : ∀ j, f j = lo + (m - 1 - j)) :
    Wired.Range lo (lo + m) (xs.map f) := by
  constructor
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j hi hj hij heq
    have hi' := bound i hi
    have hj' := bound j hj
    change f i = f j at heq
    rw [hf i, hf j] at heq
    apply hij
    omega
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := bound j hj
    rw [hf j]
    omega

theorem addrWires_range (d k r h : ℕ) (hh : h ≤ d) :
    Wired.Range 0 (wzOf d k r) (addrWires d k r h) := by
  have htop : h * k + chunkLen d k r h ≤ wzOf d k r := by
    unfold chunkLen wzOf
    split
    · subst h
      exact le_rfl
    · rw [← Nat.succ_mul]
      exact le_trans (Nat.mul_le_mul_right k (show h + 1 ≤ d by omega))
        (Nat.le_add_right _ _)
  have hI := (interval_spec (h * k) (chunkLen d k r h)).2
  have hbound : ∀ j ∈ chunkIdx d k r h, j < wzOf d k r :=
    fun j hj => lt_of_lt_of_le (hI.2 j hj).2 htop
  unfold addrWires
  simpa only [Nat.zero_add] using reflected_range 0 (wzOf d k r) (chunkIdx d k r h)
    (zWire (wzOf d k r)) hI.1 hbound (fun j => by simp [zWire])

theorem wordWires_range (d k r A h : ℕ) :
    Wired.Range (wordBase d k r A h) (wordBase d k r A (h + 1)) (wordWires d k r A h) := by
  rw [wordBase_succ]
  exact reflected_range (wordBase d k r A h) A (List.range A)
    (fun j => wordBase d k r A h + (A - 1 - j))
    List.nodup_range (fun _ hj => List.mem_range.mp hj) (fun _ => rfl)

theorem wordWires_length (d k r A h : ℕ) :
    (wordWires d k r A h).length = A := by
  simp [wordWires]

theorem wordWires_getElem (d k r A h i : ℕ) (hi : i < (wordWires d k r A h).length) :
    (wordWires d k r A h)[i] = wordBase d k r A h + (A - 1 - i) := by
  simp only [wordWires, List.getElem_map, List.getElem_range]

theorem mem_wordWires_bounds (d k r A h q : ℕ) (hq : q ∈ wordWires d k r A h) :
    wordBase d k r A h ≤ q ∧ q < wordBase d k r A (h + 1) :=
  (wordWires_range d k r A h).2 q hq

theorem fwdHelpers_range (d k r A h : ℕ) (hkA : k - 1 ≤ A) (hh : h ≤ d) :
    (fwdHelpers d k r A h).length = chunkLen d k r h - 1 ∧
      Wired.Range (wordBase d k r A (h + 1)) (frontier d k r A + spill r) (fwdHelpers d k r A h) := by
  by_cases hlast : h = d
  · subst h
    simp only [fwdHelpers, chunkLen]
    exact interval_spec (frontier d k r A) (spill r)
  · simp only [fwdHelpers, chunkLen, hlast]
    have hi := interval_spec (wordBase d k r A (h + 1)) (k - 1)
    have hend : wordBase d k r A (h + 1) + (k - 1) ≤ frontier d k r A := by
      calc
        wordBase d k r A (h + 1) + (k - 1)
          ≤ wordBase d k r A (h + 1) + A := Nat.add_le_add_left hkA _
        _ = wordBase d k r A (h + 2) := (wordBase_succ d k r A (h + 1)).symm
        _ ≤ frontier d k r A := wordBase_le d k r A (show h + 2 ≤ d + 1 by omega)
    refine ⟨hi.1, hi.2.1, ?_⟩
    intro q hq
    have hb := hi.2.2 q hq
    exact ⟨hb.1, lt_of_lt_of_le hb.2 (hend.trans (Nat.le_add_right _ _))⟩

theorem chunk_layout_of_range (d k r A h cap : ℕ) (S : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hh : h ≤ d)
    (hcap : wordBase d k r A (h + 1) ≤ cap)
    (hsLen : chunkLen d k r h - 1 ≤ S.length)
    (hsRange : Wired.Range (wordBase d k r A (h + 1)) cap S) :
    (addrFirst d k r h :: (addrRest d k r h ++ S ++ wordWires d k r A h)).Nodup ∧
      (addrRest d k r h).length ≤ S.length ∧
      ∀ q ∈ addrFirst d k r h :: (addrRest d k r h ++ S ++ wordWires d k r A h), q < cap := by
  have hd := addrWires_range d k r h hh
  have hw := wordWires_range d k r A h
  have hcons := addrWires_eq_cons d k r h hr hrk
  have hlo : wzOf d k r ≤ wordBase d k r A h := Nat.le_add_right _ _
  have hmid : wordBase d k r A h ≤ wordBase d k r A (h + 1) :=
    wordBase_le d k r A (Nat.le_succ h)
  have hstart : wzOf d k r ≤ wordBase d k r A (h + 1) := le_trans hlo hmid
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.cons_append, ← List.cons_append, hcons]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd.1, hsRange.1, ?_⟩, hw.1, ?_⟩
    · intro u hu v hv
      exact ne_of_lt (lt_of_lt_of_le (hd.2 u hu).2 (le_trans hstart (hsRange.2 v hv).1))
    · intro u hu v hv
      rcases List.mem_append.mp hu with hD | hS
      · exact ne_of_lt (lt_of_lt_of_le (hd.2 u hD).2 (le_trans hlo (hw.2 v hv).1))
      · exact ne_of_gt (lt_of_lt_of_le (hw.2 v hv).2 (hsRange.2 u hS).1)
  · have hrest : (addrRest d k r h).length = chunkLen d k r h - 1 := by
      simp only [addrRest, List.length_map, (interval_spec (h * k + 1) (chunkLen d k r h - 1)).1]
    rw [hrest]
    exact hsLen
  · intro q hq
    rw [← List.cons_append, ← List.cons_append, hcons] at hq
    rcases List.mem_append.mp hq with hDS | hW
    · rcases List.mem_append.mp hDS with hD | hS
      · exact lt_of_lt_of_le (hd.2 q hD).2 (le_trans hstart hcap)
      · exact (hsRange.2 q hS).2
    · exact lt_of_lt_of_le (hw.2 q hW).2 hcap

theorem chunkTable_eq_lookup (τ : ℚ) (wz A : ℕ) (B : List ℕ) (z : ℕ → Bool) :
    chunkTable τ wz A B (B.map z) = ChunkLaw.lookup τ wz A B z := by
  have entries : ((B.zip (B.map z)).map fun p => if p.2 then Leaf.encC τ wz A p.1 else 0) =
      (B.map fun i => if z i then Leaf.encC τ wz A i else 0) := by
    induction B with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.zip_cons_cons, ih]
  unfold chunkTable ChunkLaw.lookup
  rw [entries]

theorem passStatic_nil (cap : ℕ) : PassStatic cap 0 [] :=
  ⟨pure_nil, by simp, within_nil _, rfl, rfl, rfl, rfl⟩

theorem passStatic_append {cap a b : ℕ} {p q : NProg}
    (hp : PassStatic cap a p) (hq : PassStatic cap b q) :
    PassStatic cap (a + b) (p ++ q) := by
  refine ⟨pure_append hp.pure hq.pure, ?_, within_append hp.support hq.support,
    ?_, ?_, ?_, ?_⟩
  · intro o ho
    exact (List.mem_append.mp ho).elim (hp.cl o) (hq.cl o)
  · rw [cnt_append, hp.ands, hq.ands]
  · rw [cnt_append, hp.adjs, hq.adjs]
  · rw [NProg.numMeas_append, hp.meas, hq.meas]
  · rw [NProg.tcost_append, hp.tcost, hq.tcost, Nat.mul_add]

theorem visitChunk_static (τ : ℚ) (d k r A h cap : ℕ) (S : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hh : h ≤ d)
    (hcap : wordBase d k r A (h + 1) ≤ cap)
    (hsLen : chunkLen d k r h - 1 ≤ S.length)
    (hsRange : Wired.Range (wordBase d k r A (h + 1)) cap S) :
    PassStatic cap (chunkAnds (chunkLen d k r h)) (visitChunk τ d k r A h S) := by
  obtain ⟨hnd, henough, hbound⟩ :=
    chunk_layout_of_range d k r A h cap S hr hrk hh hcap hsLen hsRange
  obtain ⟨hp, hc, hw, ha, hd, hm, ht, _⟩ :=
    query_correct (addrFirst d k r h) (addrRest d k r h) S (wordWires d k r A h)
      (chunkTable τ (wzOf d k r) A (chunkIdx d k r h)) hnd henough
  have hlen : (addrFirst d k r h :: addrRest d k r h).length = chunkLen d k r h := by
    rw [addrWires_eq_cons d k r h hr hrk]
    simp only [addrWires, chunkIdx, List.length_map, (interval_spec (h * k) (chunkLen d k r h)).1]
  unfold chunkAnds
  rw [← hlen]
  exact ⟨hp, hc, within_mono (fun q hq => hbound q hq) hw, ha, hd, hm, ht⟩

theorem prefixCost_eq (d k r t : ℕ) (ht : t ≤ d) :
    prefixCost d k r t = t * chunkAnds k := by
  induction t with
  | zero => simp [prefixCost]
  | succ t ih =>
    have hne : t ≠ d := by omega
    rw [prefixCost, ih (by omega), chunkLen, Nat.succ_mul]
    simp [hne]

theorem prefixCost_full (d k r : ℕ) :
    prefixCost d k r (d + 1) = d * chunkAnds k + chunkAnds r := by
  rw [prefixCost, prefixCost_eq d k r d le_rfl, chunkLen]
  simp

theorem forwardPrefix_static (τ : ℚ) (d k r A h : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d + 1) :
    PassStatic (frontier d k r A + spill r) (prefixCost d k r h)
      (forwardPrefix τ d k r A h) := by
  induction h with
  | zero => exact passStatic_nil _
  | succ h ih =>
    have hhd : h ≤ d := Nat.le_of_succ_le_succ hh
    obtain ⟨hslen, hsrange⟩ := fwdHelpers_range d k r A h hkA hhd
    have hcap : wordBase d k r A (h + 1) ≤ frontier d k r A + spill r :=
      (wordBase_le d k r A (Nat.succ_le_succ hhd)).trans (Nat.le_add_right _ _)
    rw [forwardPrefix, prefixCost]
    exact passStatic_append (ih (Nat.le_of_succ_le hh))
      (visitChunk_static τ d k r A h (frontier d k r A + spill r) (fwdHelpers d k r A h)
        hr hrk hhd hcap (le_of_eq hslen.symm) hsrange)

theorem forwardProg_static (τ : ℚ) (d k r A : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) :
    PassStatic (frontier d k r A + spill r) (d * chunkAnds k + chunkAnds r)
      (forwardProg τ d k r A) := by
  rw [forwardProg, ← prefixCost_full d k r]
  exact forwardPrefix_static τ d k r A (d + 1) hr hrk hkA le_rfl

/-- Single forward step extending the loaded-prefix invariant from `h` to `h + 1`
    using `ChunkProgram.query_correct`. Requires cleanliness only on `[wz, n + δ)`. -/
theorem forward_step (τ : ℚ) (d k r A h : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d)
    (a x : Model.qs.Basis)
    (cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q a = false)
    (inv : PrefixLoaded τ d k r A h a x) :
    ∃ y : Model.qs.Basis,
      EncodeY.Runs Model.qs (visitChunk τ d k r A h (fwdHelpers d k r A h)) x y ∧
      PrefixLoaded τ d k r A (h + 1) a y := by
  obtain ⟨hslen, hsrange⟩ := fwdHelpers_range d k r A h hkA hh
  have hcap : wordBase d k r A (h + 1) ≤ frontier d k r A + spill r :=
    (wordBase_le d k r A (Nat.succ_le_succ hh)).trans (Nat.le_add_right _ _)
  obtain ⟨hnd, henough, _⟩ :=
    chunk_layout_of_range d k r A h (frontier d k r A + spill r) (fwdHelpers d k r A h)
      hr hrk hh hcap (le_of_eq hslen.symm) hsrange
  obtain ⟨_, _, _, _, _, _, _, run⟩ :=
    query_correct (addrFirst d k r h) (addrRest d k r h) (fwdHelpers d k r A h)
      (wordWires d k r A h) (chunkTable τ (wzOf d k r) A (chunkIdx d k r h)) hnd henough
  have hlo_h : wzOf d k r ≤ wordBase d k r A h := Nat.le_add_right _ _
  have hmid : wordBase d k r A h ≤ wordBase d k r A (h + 1) :=
    wordBase_le d k r A (Nat.le_succ h)
  have cleanS : ∀ q ∈ fwdHelpers d k r A h, RegEncoding.bit q x = false := by
    intro q hq
    obtain ⟨qlo, qhi⟩ := hsrange.2 q hq
    rw [inv.frame q (Or.inr (le_trans hmid qlo))]
    exact cleanWin q (le_trans hlo_h (le_trans hmid qlo)) qhi
  obtain ⟨y, runs, wordBits, frameOut⟩ := run x cleanS
  have haddr : (addrFirst d k r h :: addrRest d k r h).map (fun q => RegEncoding.bit q x) =
      (chunkIdx d k r h).map (fun t => RegEncoding.bit (zWire (wzOf d k r) t) a) := by
    rw [addrWires_eq_cons d k r h hr hrk]
    unfold addrWires
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def]
    have hlt : zWire (wzOf d k r) t < wzOf d k r :=
      ((addrWires_range d k r h hh).2 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)).2
    exact inv.frame _ (Or.inl hlt)
  refine ⟨y, runs, ?_, ?_⟩
  · intro i hi j hj
    by_cases hih : i < h
    · have hout : wordBase d k r A i + (A - 1 - j) ∉ wordWires d k r A h := by
        intro hmem
        have hge := (mem_wordWires_bounds d k r A h _ hmem).1
        have hlt : wordBase d k r A i + (A - 1 - j) < wordBase d k r A (i + 1) := by
          rw [wordBase_succ]
          omega
        have hle : wordBase d k r A (i + 1) ≤ wordBase d k r A h :=
          wordBase_le d k r A (Nat.succ_le_of_lt hih)
        omega
      rw [frameOut _ hout]
      exact inv.loaded i hih j hj
    · have hieq : i = h := by omega
      subst i
      have hjw : j < (wordWires d k r A h).length := by
        rw [wordWires_length]
        exact hj
      have hbit := wordBits j hjw
      rw [wordWires_getElem d k r A h j hjw, haddr, chunkTable_eq_lookup] at hbit
      have hqge : wordBase d k r A h ≤ wordBase d k r A h + (A - 1 - j) :=
        Nat.le_add_right _ _
      have hqlt : wordBase d k r A h + (A - 1 - j) < wordBase d k r A (h + 1) := by
        rw [wordBase_succ]
        omega
      have hzero : RegEncoding.bit (wordBase d k r A h + (A - 1 - j)) x = false := by
        rw [inv.frame _ (Or.inr hqge)]
        exact cleanWin _ (le_trans hlo_h hqge) (lt_of_lt_of_le hqlt hcap)
      rw [hzero, Bool.false_xor] at hbit
      exact hbit
  · intro q hq
    have hout : q ∉ wordWires d k r A h := by
      intro hmem
      obtain ⟨qlo, qhi⟩ := mem_wordWires_bounds d k r A h q hmem
      rcases hq with hlt | hge
      · exact Nat.not_lt_of_ge (le_trans hlo_h qlo) hlt
      · exact Nat.not_lt_of_ge hge qhi
    rw [frameOut q hout]
    rcases hq with hlt | hge
    · exact inv.frame q (Or.inl hlt)
    · exact inv.frame q (Or.inr (le_trans hmid hge))

/-- Inductive forward prefix run loading chunks `0, ..., h - 1` under the clean window `[wz, n + δ)`. -/
theorem forward_prefix_run (τ : ℚ) (d k r A h : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d + 1)
    (a : Model.qs.Basis)
    (cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q a = false) :
    ∃ x : Model.qs.Basis,
      EncodeY.Runs Model.qs (forwardPrefix τ d k r A h) a x ∧
      PrefixLoaded τ d k r A h a x := by
  induction h with
  | zero =>
    rw [forwardPrefix]
    refine ⟨a, ⟨?_, trivial, trivial⟩, prefixLoaded_zero_self τ d k r A a⟩
    rw [NProg.coh, LowerGateClass.evalL_id]
  | succ h ih =>
    obtain ⟨mid, runPre, invPre⟩ := ih (Nat.le_of_succ_le hh)
    obtain ⟨out, runStep, invOut⟩ :=
      forward_step τ d k r A h hr hrk hkA (Nat.le_of_succ_le_succ hh) a mid cleanWin invPre
    rw [forwardPrefix]
    exact ⟨out, EncodeY.Runs.append runPre runStep, invOut⟩

/-- Full forward pass establishing `PrefixLoaded` at all `d + 1` chunks while preserving every
    wire outside `[wz, n)` (addresses, controls, catalyst, and spectators). -/
theorem forward_full_run (τ : ℚ) (d k r A : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A)
    (a : Model.qs.Basis)
    (cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q a = false) :
    ∃ x : Model.qs.Basis,
      EncodeY.Runs Model.qs (forwardProg τ d k r A) a x ∧
      PrefixLoaded τ d k r A (d + 1) a x :=
  forward_prefix_run τ d k r A (d + 1) hr hrk hkA le_rfl a cleanWin

/-- Forward `SparseJoin.BorrowedQuery` certificate with transient spill `δ = r - 1`. -/
theorem forward_borrowed_query (τ : ℚ) (d k r A : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) :
    SparseJoin.BorrowedQuery (wordSource d k r A) τ (wzOf d k r) A
      (frontier d k r A) (spill r) (chunksOf d k r) (forwardProg τ d k r A) := by
  have stat := forwardProg_static τ d k r A hr hrk hkA
  refine ⟨Nat.le_add_right _ _, stat.pure, stat.cl, stat.support, ?_⟩
  intro a clean
  have cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q a = false := fun q hlo _ => clean q hlo
  obtain ⟨x, runs, inv⟩ := forward_full_run τ d k r A hr hrk hkA a cleanWin
  refine ⟨x, runs, ?_, ?_⟩
  · intro q hq
    rw [inv.frame q (Or.inr hq)]
    exact clean q (le_trans (Nat.le_add_right _ _) hq)
  · intro B hB j hj _
    unfold chunksOf at hB
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    have hilt : i < d + 1 := List.mem_range.mp hi
    rw [wordSource_chunkIdx d k r A i j hr hrk]
    refine ⟨?_, inv.loaded i hilt j hj⟩
    have hlt : wordBase d k r A i + (A - 1 - j) < wordBase d k r A (i + 1) := by
      rw [wordBase_succ]
      omega
    exact lt_of_lt_of_le hlt (wordBase_le d k r A (Nat.succ_le_of_lt hilt))

#print axioms flatten_chunks
#print axioms chunks_perm
#print axioms forwardProg_static
#print axioms forward_step
#print axioms forward_prefix_run
#print axioms forward_full_run
#print axioms forward_borrowed_query

end Shor.VE2.Native.PrefixLookup
