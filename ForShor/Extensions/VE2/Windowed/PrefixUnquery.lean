import ForShor.Extensions.VE2.Windowed.PrefixForward
import ForShor.Extensions.VE2.Windowed.BorrowedJoin

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PrefixLookup

open GeneralLeaf ChunkProgram

theorem releasedYPorts_spec (τ : ℚ) (d k r A : ℕ) (hA : 0 < A) :
    (releasedYPorts τ d k r A).length = A ∧
      Wired.Range (frontier d k r A) (sparseHeap τ d k r A).next (releasedYPorts τ d k r A) ∧
      frontier d k r A ≤ (sparseHeap τ d k r A).next := by
  let e := sparseHeap τ d k r A
  have ports : e.bits.length = A ∧ Wired.Range (frontier d k r A) e.next e.bits :=
    Wired.sparse_ports (wordSource d k r A) τ (wzOf d k r) A (frontier d k r A) (chunksOf d k r)
  have h0 : 0 < e.bits.length := ports.1.symm ▸ hA
  have bounds := ports.2.2 _ (List.getElem_mem h0)
  refine ⟨List.length_reverse.trans ports.1, ⟨?_, ?_⟩, bounds.1.trans bounds.2.le⟩
  · exact List.nodup_reverse.mpr ports.2.1
  · intro q hq
    exact ports.2.2 q (List.mem_reverse.mp hq)

theorem revHelpers_range (d k r A h F : ℕ) (releasedY : List ℕ)
    (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F) :
    (revHelpers d k r A releasedY h).length = chunkLen d k r h - 1 ∧
      Wired.Range (wordBase d k r A (h + 1)) F (revHelpers d k r A releasedY h) := by
  by_cases hlast : h = d
  · subst h
    simp only [revHelpers, chunkLen, if_pos rfl]
    have fits : spill r ≤ releasedY.length := by
      unfold spill
      omega
    have sub : (releasedY.take (spill r)).Sublist releasedY := by
      apply List.take_sublist
    refine ⟨?_, hRel.1.sublist sub, ?_⟩
    · change (releasedY.take (spill r)).length = spill r
      rw [List.length_take, min_eq_left fits]
    · intro q hq
      exact hRel.2 q (sub.subset hq)
  · simp only [revHelpers, chunkLen, if_neg hlast]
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
    exact ⟨hb.1, lt_of_lt_of_le hb.2 (hend.trans hF)⟩

theorem unqueryPrefix_static (τ : ℚ) (d k r A h F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d + 1)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F) :
    PassStatic F (prefixCost d k r h) (unqueryPrefix τ d k r A releasedY h) := by
  induction h with
  | zero => exact passStatic_nil F
  | succ h ih =>
    have hhd : h ≤ d := Nat.le_of_succ_le_succ hh
    obtain ⟨hslen, hsrange⟩ := revHelpers_range d k r A h F releasedY hrk hkA hhd hLen hRel hF
    have hcap : wordBase d k r A (h + 1) ≤ F :=
      (wordBase_le d k r A (Nat.succ_le_succ hhd)).trans hF
    rw [unqueryPrefix, prefixCost, Nat.add_comm (prefixCost d k r h)]
    exact passStatic_append
      (visitChunk_static τ d k r A h F (revHelpers d k r A releasedY h)
        hr hrk hhd hcap (le_of_eq hslen.symm) hsrange)
      (ih (Nat.le_of_succ_le hh))

theorem unqueryProg_static (τ : ℚ) (d k r A F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F) :
    PassStatic F (d * chunkAnds k + chunkAnds r) (unqueryProg τ d k r A releasedY) := by
  rw [unqueryProg, ← prefixCost_full d k r]
  exact unqueryPrefix_static τ d k r A (d + 1) F releasedY hr hrk hkA le_rfl hLen hRel hF

/-- Immediate single-chunk remapped cancellation via `ChunkProgram.requery_cancel`:
    querying chunk `h` with `fwdHelpers h` and replaying with `revHelpers releasedY h`
    restores any basis clean on both helper lists. -/
theorem chunk_requery_cancel (τ : ℚ) (d k r A h F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F)
    (x : Model.qs.Basis)
    (cleanFwd : ∀ q ∈ fwdHelpers d k r A h, RegEncoding.bit q x = false)
    (cleanRev : ∀ q ∈ revHelpers d k r A releasedY h, RegEncoding.bit q x = false) :
    EncodeY.Runs Model.qs
      (visitChunk τ d k r A h (fwdHelpers d k r A h) ++
       visitChunk τ d k r A h (revHelpers d k r A releasedY h)) x x := by
  obtain ⟨hflen, hfrange⟩ := fwdHelpers_range d k r A h hkA hh
  have hfcap : wordBase d k r A (h + 1) ≤ frontier d k r A + spill r :=
    (wordBase_le d k r A (Nat.succ_le_succ hh)).trans (Nat.le_add_right _ _)
  obtain ⟨hfnd, hfenough, _⟩ :=
    chunk_layout_of_range d k r A h (frontier d k r A + spill r) (fwdHelpers d k r A h)
      hr hrk hh hfcap (le_of_eq hflen.symm) hfrange
  obtain ⟨hrlen, hrrange⟩ := revHelpers_range d k r A h F releasedY hrk hkA hh hLen hRel hF
  have hrcap : wordBase d k r A (h + 1) ≤ F :=
    (wordBase_le d k r A (Nat.succ_le_succ hh)).trans hF
  obtain ⟨hrnd, hrenough, _⟩ :=
    chunk_layout_of_range d k r A h F (revHelpers d k r A releasedY h)
      hr hrk hh hrcap (le_of_eq hrlen.symm) hrrange
  exact requery_cancel (addrFirst d k r h) (addrRest d k r h)
    (fwdHelpers d k r A h) (revHelpers d k r A releasedY h) (wordWires d k r A h)
    (chunkTable τ (wzOf d k r) A (chunkIdx d k r h))
    hfnd hfenough hrnd hrenough x cleanFwd cleanRev

/-- Single reverse unquery step shrinking `PrefixLoaded` from `h + 1` to `h`.
    At `h = d`, borrows the first `r - 1` released Y ports (`cleanRel`), never `fwdHelpers d`.
    At `h < d`, borrows word `h + 1`, whose cleanliness follows dynamically from `inv.frame`
    and `cleanWords` even when it was dirty at turnaround. -/
theorem unquery_step (τ : ℚ) (d k r A h F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F)
    (a x : Model.qs.Basis)
    (cleanWords : ∀ q, wzOf d k r ≤ q → q < frontier d k r A → RegEncoding.bit q a = false)
    (cleanRel : ∀ q ∈ releasedY.take (spill r), RegEncoding.bit q a = false)
    (inv : PrefixLoaded τ d k r A (h + 1) a x) :
    ∃ y : Model.qs.Basis,
      EncodeY.Runs Model.qs (visitChunk τ d k r A h (revHelpers d k r A releasedY h)) x y ∧
      PrefixLoaded τ d k r A h a y := by
  obtain ⟨hslen, hsrange⟩ := revHelpers_range d k r A h F releasedY hrk hkA hh hLen hRel hF
  have hcap : wordBase d k r A (h + 1) ≤ F :=
    (wordBase_le d k r A (Nat.succ_le_succ hh)).trans hF
  obtain ⟨hnd, henough, _⟩ :=
    chunk_layout_of_range d k r A h F (revHelpers d k r A releasedY h)
      hr hrk hh hcap (le_of_eq hslen.symm) hsrange
  obtain ⟨_, _, _, _, _, _, _, run⟩ :=
    query_correct (addrFirst d k r h) (addrRest d k r h) (revHelpers d k r A releasedY h)
      (wordWires d k r A h) (chunkTable τ (wzOf d k r) A (chunkIdx d k r h)) hnd henough
  have hlo_h : wzOf d k r ≤ wordBase d k r A h := Nat.le_add_right _ _
  have hmid : wordBase d k r A h ≤ wordBase d k r A (h + 1) :=
    wordBase_le d k r A (Nat.le_succ h)
  have cleanS : ∀ q ∈ revHelpers d k r A releasedY h, RegEncoding.bit q x = false := by
    intro q hq
    have qge : wordBase d k r A (h + 1) ≤ q := (hsrange.2 q hq).1
    rw [inv.frame q (Or.inr qge)]
    by_cases hlast : h = d
    · subst h
      simp only [revHelpers, if_pos rfl] at hq
      exact cleanRel q hq
    · simp only [revHelpers, chunkLen, if_neg hlast] at hq
      have hb := (interval_spec (wordBase d k r A (h + 1)) (k - 1)).2.2 q hq
      have hend : wordBase d k r A (h + 1) + (k - 1) ≤ frontier d k r A := by
        calc
          wordBase d k r A (h + 1) + (k - 1)
            ≤ wordBase d k r A (h + 1) + A := Nat.add_le_add_left hkA _
          _ = wordBase d k r A (h + 2) := (wordBase_succ d k r A (h + 1)).symm
          _ ≤ frontier d k r A := wordBase_le d k r A (show h + 2 ≤ d + 1 by omega)
      exact cleanWords q (le_trans hlo_h (le_trans hmid qge)) (lt_of_lt_of_le hb.2 hend)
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
    have hout : wordBase d k r A i + (A - 1 - j) ∉ wordWires d k r A h := by
      intro hmem
      have hge := (mem_wordWires_bounds d k r A h _ hmem).1
      have hlt : wordBase d k r A i + (A - 1 - j) < wordBase d k r A (i + 1) := by
        rw [wordBase_succ]
        omega
      have hle : wordBase d k r A (i + 1) ≤ wordBase d k r A h :=
        wordBase_le d k r A (Nat.succ_le_of_lt hi)
      omega
    rw [frameOut _ hout]
    exact inv.loaded i (Nat.lt_succ_of_lt hi) j hj
  · intro q hq
    rcases hq with hlt | hge
    · have hout : q ∉ wordWires d k r A h := by
        intro hmem
        have qlo := (mem_wordWires_bounds d k r A h q hmem).1
        exact Nat.not_lt_of_ge (le_trans hlo_h qlo) hlt
      rw [frameOut q hout]
      exact inv.frame q (Or.inl hlt)
    · by_cases hltNext : q < wordBase d k r A (h + 1)
      · have hltSucc : q < wordBase d k r A h + A := by
          rwa [← wordBase_succ d k r A h]
        let j : ℕ := A - 1 - (q - wordBase d k r A h)
        have hj : j < A := by omega
        have hjw : j < (wordWires d k r A h).length := by
          rw [wordWires_length]
          exact hj
        have hqeq : wordBase d k r A h + (A - 1 - j) = q := by omega
        have hbit := wordBits j hjw
        rw [wordWires_getElem d k r A h j hjw, haddr, chunkTable_eq_lookup] at hbit
        have hloaded := inv.loaded h (Nat.lt_succ_self h) j hj
        rw [hloaded, Bool.xor_self] at hbit
        rw [hqeq] at hbit
        have hqltN : q < frontier d k r A :=
          lt_of_lt_of_le hltNext (wordBase_le d k r A (Nat.succ_le_succ hh))
        exact hbit.trans (cleanWords q (le_trans hlo_h hge) hqltN).symm
      · have hgeNext : wordBase d k r A (h + 1) ≤ q := Nat.le_of_not_lt hltNext
        have hout : q ∉ wordWires d k r A h := by
          intro hmem
          exact Nat.not_lt_of_ge hgeNext (mem_wordWires_bounds d k r A h q hmem).2
        rw [frameOut q hout]
        exact inv.frame q (Or.inr hgeNext)

/-- Descending induction shrinking `PrefixLoaded` from `h` down to `0` and restoring `a`. -/
theorem unquery_prefix_run (τ : ℚ) (d k r A h F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) (hh : h ≤ d + 1)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F)
    (a : Model.qs.Basis)
    (cleanWords : ∀ q, wzOf d k r ≤ q → q < frontier d k r A → RegEncoding.bit q a = false)
    (cleanRel : ∀ q ∈ releasedY.take (spill r), RegEncoding.bit q a = false)
    (x : Model.qs.Basis) (inv : PrefixLoaded τ d k r A h a x) :
    EncodeY.Runs Model.qs (unqueryPrefix τ d k r A releasedY h) x a := by
  induction h generalizing x with
  | zero =>
    rw [unqueryPrefix, prefixLoaded_zero_eq τ d k r A a x inv]
    refine ⟨?_, trivial, trivial⟩
    rw [NProg.coh, LowerGateClass.evalL_id]
  | succ h ih =>
    obtain ⟨mid, runStep, invMid⟩ :=
      unquery_step τ d k r A h F releasedY hr hrk hkA (Nat.le_of_succ_le_succ hh)
        hLen hRel hF a x cleanWords cleanRel inv
    rw [unqueryPrefix]
    exact EncodeY.Runs.append runStep (ih (Nat.le_of_succ_le hh) mid invMid)

/-- Standalone post-heap unquery: from ANY post-heap basis `y` with valid loaded words and
    clean released Y helpers `releasedY.take (r - 1)`, `unqueryProg` zeroes exactly `[wz, n)`
    while preserving every address wire `< wz` and every spectator / control / catalyst `≥ n`. -/
theorem unquery_post_heap (τ : ℚ) (d k r A F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F)
    (y : Model.qs.Basis)
    (loadedY : ∀ i < d + 1, ∀ j < A,
      RegEncoding.bit (wordBase d k r A i + (A - 1 - j)) y =
        (ChunkLaw.lookup τ (wzOf d k r) A (chunkIdx d k r i)
          (fun t => RegEncoding.bit (zWire (wzOf d k r) t) y)).testBit j)
    (cleanRelY : ∀ q ∈ releasedY.take (spill r), RegEncoding.bit q y = false) :
    EncodeY.Runs Model.qs (unqueryProg τ d k r A releasedY) y (clearWords d k r A y) := by
  let a := clearWords d k r A y
  have houtside : ∀ q, q < wzOf d k r ∨ frontier d k r A ≤ q →
      RegEncoding.bit q a = RegEncoding.bit q y := by
    intro q hq
    rw [clearWords_bit]
    have hneg : ¬ (wzOf d k r ≤ q ∧ q < frontier d k r A) := by omega
    rw [if_neg hneg]
  have hcleanWords : ∀ q, wzOf d k r ≤ q → q < frontier d k r A →
      RegEncoding.bit q a = false := by
    intro q hlo hhi
    rw [clearWords_bit, if_pos ⟨hlo, hhi⟩]
  have hcleanRel : ∀ q ∈ releasedY.take (spill r), RegEncoding.bit q a = false := by
    intro q hq
    have hmem : q ∈ releasedY := (List.take_sublist (spill r) releasedY).subset hq
    rw [houtside q (Or.inr (hRel.2 q hmem).1)]
    exact cleanRelY q hq
  have hinv : PrefixLoaded τ d k r A (d + 1) a y := by
    refine ⟨?_, fun q hq => (houtside q hq).symm⟩
    intro i hi j hj
    rw [loadedY i hi j hj]
    have hmap : ((chunkIdx d k r i).map fun t =>
          if RegEncoding.bit (zWire (wzOf d k r) t) y then Leaf.encC τ (wzOf d k r) A t else 0) =
        ((chunkIdx d k r i).map fun t =>
          if RegEncoding.bit (zWire (wzOf d k r) t) a then Leaf.encC τ (wzOf d k r) A t else 0) := by
      apply List.map_congr_left
      intro t ht
      have hlt : zWire (wzOf d k r) t < wzOf d k r :=
        ((addrWires_range d k r i (Nat.le_of_lt_succ hi)).2 _
          (List.mem_map.mpr ⟨t, ht, rfl⟩)).2
      rw [houtside _ (Or.inl hlt)]
    unfold ChunkLaw.lookup
    exact congrArg (fun l => (l.sum % 2 ^ A).testBit j) hmap
  exact unquery_prefix_run τ d k r A (d + 1) F releasedY hr hrk hkA le_rfl
    hLen hRel hF a hcleanWords hcleanRel y hinv

/-- Complete legal round trip `Runs (Q ++ U) t t` under any clean window `[wz, n + δ)`
    and clean released Y helpers (leaving all spectators and catalyst unconstrained). -/
theorem round_trip_of_clean_window (τ : ℚ) (d k r A F : ℕ) (releasedY : List ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A)
    (hLen : releasedY.length = A) (hRel : Wired.Range (frontier d k r A) F releasedY)
    (hF : frontier d k r A ≤ F)
    (t : Model.qs.Basis)
    (cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q t = false)
    (cleanRel : ∀ q ∈ releasedY.take (spill r), RegEncoding.bit q t = false) :
    EncodeY.Runs Model.qs (forwardProg τ d k r A ++ unqueryProg τ d k r A releasedY) t t := by
  obtain ⟨x, runF, inv⟩ := forward_full_run τ d k r A hr hrk hkA t cleanWin
  have cleanWords : ∀ q, wzOf d k r ≤ q → q < frontier d k r A → RegEncoding.bit q t = false :=
    fun q hlo hhi => cleanWin q hlo (lt_of_lt_of_le hhi (Nat.le_add_right _ _))
  have runU := unquery_prefix_run τ d k r A (d + 1) F releasedY hr hrk hkA le_rfl
    hLen hRel hF t cleanWords cleanRel x inv
  exact EncodeY.Runs.append runF runU

/-- Legal round trip `Runs (Q ++ U) t t` for every `GeneralLeaf.Live` input on `joinedHeap`
    (including arbitrary control `x`, gradient catalyst, and external spectators). -/
theorem round_trip_of_live (τ : ℚ) (w d k r A : ℕ)
    (hr : 0 < r) (hrk : r ≤ k) (hA : 0 < A) (hkA : k - 1 ≤ A)
    (t : Model.qs.Basis) (x z : ℕ → Bool)
    (live : Live w (wzOf d k r) (joinedHeap τ d k r A) x z t) :
    EncodeY.Runs Model.qs
      (forwardProg τ d k r A ++ unqueryProg τ d k r A (releasedYPorts τ d k r A)) t t := by
  have hfits : spill r ≤ A := le_trans (Nat.sub_le_sub_right hrk 1) hkA
  have hq := forward_borrowed_query τ d k r A hr hrk hkA
  have hfront := (SparseJoin.borrowed_sparse_realized (wordSource d k r A) τ (wzOf d k r) A
    (frontier d k r A) (spill r) (chunksOf d k r) (forwardProg τ d k r A)
    (chunks_perm d k r) hfits hq).2.1
  have hroom : frontier d k r A + spill r ≤ (joinedHeap τ d k r A).next := by
    unfold joinedHeap
    rw [hfront]
    exact (Nat.add_le_add_left hfits _).trans (Nat.le_add_right _ _)
  obtain ⟨hLen, hRel, hF⟩ := releasedYPorts_spec τ d k r A hA
  have hnextEq : (sparseHeap τ d k r A).next = (joinedHeap τ d k r A).next := rfl
  have cleanWin : ∀ q, wzOf d k r ≤ q → q < frontier d k r A + spill r →
      RegEncoding.bit q t = false :=
    fun q hlo hhi => live.clean q hlo (lt_of_lt_of_le hhi hroom)
  have cleanRel : ∀ q ∈ (releasedYPorts τ d k r A).take (spill r),
      RegEncoding.bit q t = false := by
    intro q hq
    have hmem : q ∈ releasedYPorts τ d k r A :=
      (List.take_sublist (spill r) (releasedYPorts τ d k r A)).subset hq
    obtain ⟨qlo, qhi⟩ := hRel.2 q hmem
    exact live.clean q (le_trans (Nat.le_add_right _ _) qlo) (hnextEq ▸ qhi)
  exact round_trip_of_clean_window τ d k r A (sparseHeap τ d k r A).next
    (releasedYPorts τ d k r A) hr hrk hkA hLen hRel hF t cleanWin cleanRel

#print axioms releasedYPorts_spec
#print axioms revHelpers_range
#print axioms unqueryProg_static
#print axioms chunk_requery_cancel
#print axioms unquery_step
#print axioms unquery_prefix_run
#print axioms unquery_post_heap
#print axioms round_trip_of_clean_window
#print axioms round_trip_of_live

end Shor.VE2.Native.PrefixLookup
