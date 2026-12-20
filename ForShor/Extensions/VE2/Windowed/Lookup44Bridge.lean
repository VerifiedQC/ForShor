import ForShor.Extensions.VE2.Windowed.PrefixUnquery
import ForShor.Extensions.VE2.Windowed.CombinedErase
import ForShor.Extensions.VE2.LeafRecords

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PrefixLookup

open GeneralLeaf ChunkProgram

/-- Complete measured-erase specification for a chunked lookup leaf `(τ, w, d, k, r, A)`
    charging both `forwardProg` and `unqueryProg` explicitly at `C` ANDs per pass, with
    released MSB-first Y ports `(sparseHeap).bits.reverse` on the first reverse visit. -/
def PrefixEraseSpec (τ : ℚ) (w d k r A C : ℕ) : Prop :=
  let wz := wzOf d k r
  let e := sparseHeap τ d k r A
  let q := forwardProg τ d k r A
  let u := unqueryProg τ d k r A (releasedYPorts τ d k r A)
  let h := joinedHeap τ d k r A
  let p := eraseProgram w A h e.prog u
  let cols := ChunkLaw.columns τ wz A (chunksOf d k r) (fun _ => false)
  let counts := Leaf.HeapProfile.census (cols.map List.length) 0
  PassStatic (frontier d k r A + spill r) C q ∧
    PassStatic e.next C u ∧
    h.next = frontier d k r A + A + counts.2 ∧
    Within (fun v => v < frontier d k r A + A + counts.2 + w + 64) p ∧
    p.tcost = 4 * C + 4 * counts.1 + 122 * (w + 1) + 4 * C ∧
    p.numMeas = C + 30 * (w + 1) + counts.1 + C ∧
    MeasuredOn τ w wz A h p

/-- Generic instantiation of `SparseJoin.measured_borrowed_erase` for any multi-chunk shape
    `(d, k, r, A)` with `77 ≤ w`, `w + 40 ≤ A`, `0 < r ≤ k`, `k - 1 ≤ A`. -/
theorem measured_prefix_erase (τ : ℚ) (w d k r A : ℕ)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : 0 < r) (hrk : r ≤ k) (hkA : k - 1 ≤ A) :
    PrefixEraseSpec τ w d k r A (d * chunkAnds k + chunkAnds r) := by
  have hApos : 0 < A := by omega
  have hfits : spill r ≤ A := le_trans (Nat.sub_le_sub_right hrk 1) hkA
  obtain ⟨hLen, hRel, hF⟩ := releasedYPorts_spec τ d k r A hApos
  have sf := forwardProg_static τ d k r A hr hrk hkA
  have su := unqueryProg_static τ d k r A (sparseHeap τ d k r A).next
    (releasedYPorts τ d k r A) hr hrk hkA hLen hRel hF
  have hq := forward_borrowed_query τ d k r A hr hrk hkA
  have hbound : Within (fun v => v < (joinedHeap τ d k r A).next)
      (unqueryProg τ d k r A (releasedYPorts τ d k r A)) := su.support
  have htrip : ∀ (t : Model.qs.Basis) (x z : ℕ → Bool),
      Live w (wzOf d k r) (joinedHeap τ d k r A) x z t →
      EncodeY.Runs Model.qs
        (forwardProg τ d k r A ++ unqueryProg τ d k r A (releasedYPorts τ d k r A)) t t :=
    fun t x z live => round_trip_of_live τ w d k r A hr hrk hApos hkA t x z live
  obtain ⟨hfront, hfoot, htcost, hmeas, hmeasured⟩ :=
    SparseJoin.measured_borrowed_erase (wordSource d k r A) τ (wzOf d k r) A
      (frontier d k r A) (spill r) (chunksOf d k r)
      (forwardProg τ d k r A) (unqueryProg τ d k r A (releasedYPorts τ d k r A))
      w hw hA (chunks_perm d k r) hfits hq su.pure hbound htrip
  dsimp only [PrefixEraseSpec]
  refine ⟨sf, su, hfront, hfoot, ?_, ?_, hmeasured⟩
  · exact htcost.trans (by rw [sf.tcost, su.tcost])
  · exact hmeas.trans (by rw [sf.meas, su.meas])

/-- Wide archive shape: `wx = 327, wz = 654 = 130 * 5 + 4, A = 370, δ = 3, C = 7828` ANDs/pass. -/
theorem measured_shape_wide (τ : ℚ) :
    wzOf 130 5 4 = 654 ∧ PrefixEraseSpec τ 327 130 5 4 370 7828 := by
  have hc : 130 * chunkAnds 5 + chunkAnds 4 = 7828 := by decide
  exact ⟨rfl, Eq.mp (congrArg (PrefixEraseSpec τ 327 130 5 4 370) hc)
    (measured_prefix_erase τ 327 130 5 4 370
      (by decide) (by decide) (by decide) (by decide) (by decide))⟩

/-- Narrow archive shape: `wx = 89, wz = 178 = 44 * 4 + 2, A = 130, δ = 1, C = 1236` ANDs/pass. -/
theorem measured_shape_narrow (τ : ℚ) :
    wzOf 44 4 2 = 178 ∧ PrefixEraseSpec τ 89 44 4 2 130 1236 := by
  have hc : 44 * chunkAnds 4 + chunkAnds 2 = 1236 := by decide
  exact ⟨rfl, Eq.mp (congrArg (PrefixEraseSpec τ 89 44 4 2 130) hc)
    (measured_prefix_erase τ 89 44 4 2 130
      (by decide) (by decide) (by decide) (by decide) (by decide))⟩

/-- Archive provenance of a chunked lookup record:
    37 explicit weighted `U1/U5` records vs 7 deferred `L_N2` records. -/
inductive LookupKind where
  | explicitWeighted
  | deferredLN2
deriving DecidableEq, Repr

def LookupKind.isExplicit : LookupKind → Bool
  | .explicitWeighted => true
  | .deferredLN2 => false

def LookupKind.isDeferred : LookupKind → Bool
  | .explicitWeighted => false
  | .deferredLN2 => true

/-- Tagged catalog entry pairing record index, archive provenance, and `Leaf.Rec`. -/
structure LookupEntry where
  id : ℕ
  kind : LookupKind
  recId : Leaf.Rec

/-- Complete catalog of all 44 chunked lookup implementations (37 explicit weighted + 7 `L_N2`). -/
def lookup44Catalog : List LookupEntry :=
  [⟨0, .explicitWeighted, Leaf.rec0⟩,
   ⟨2, .explicitWeighted, Leaf.rec2⟩,
   ⟨11, .explicitWeighted, Leaf.rec11⟩,
   ⟨12, .explicitWeighted, Leaf.rec12⟩,
   ⟨13, .explicitWeighted, Leaf.rec13⟩,
   ⟨14, .explicitWeighted, Leaf.rec14⟩,
   ⟨15, .explicitWeighted, Leaf.rec15⟩,
   ⟨16, .explicitWeighted, Leaf.rec16⟩,
   ⟨17, .explicitWeighted, Leaf.rec17⟩,
   ⟨18, .explicitWeighted, Leaf.rec18⟩,
   ⟨19, .explicitWeighted, Leaf.rec19⟩,
   ⟨20, .explicitWeighted, Leaf.rec20⟩,
   ⟨21, .deferredLN2, Leaf.rec21⟩,
   ⟨35, .explicitWeighted, Leaf.rec35⟩,
   ⟨37, .deferredLN2, Leaf.rec37⟩,
   ⟨40, .explicitWeighted, Leaf.rec40⟩,
   ⟨41, .explicitWeighted, Leaf.rec41⟩,
   ⟨45, .explicitWeighted, Leaf.rec45⟩,
   ⟨47, .deferredLN2, Leaf.rec47⟩,
   ⟨52, .explicitWeighted, Leaf.rec52⟩,
   ⟨53, .explicitWeighted, Leaf.rec53⟩,
   ⟨54, .explicitWeighted, Leaf.rec54⟩,
   ⟨100, .explicitWeighted, Leaf.rec100⟩,
   ⟨102, .explicitWeighted, Leaf.rec102⟩,
   ⟨111, .explicitWeighted, Leaf.rec111⟩,
   ⟨112, .explicitWeighted, Leaf.rec112⟩,
   ⟨113, .explicitWeighted, Leaf.rec113⟩,
   ⟨114, .explicitWeighted, Leaf.rec114⟩,
   ⟨115, .explicitWeighted, Leaf.rec115⟩,
   ⟨116, .explicitWeighted, Leaf.rec116⟩,
   ⟨117, .explicitWeighted, Leaf.rec117⟩,
   ⟨118, .explicitWeighted, Leaf.rec118⟩,
   ⟨119, .explicitWeighted, Leaf.rec119⟩,
   ⟨120, .explicitWeighted, Leaf.rec120⟩,
   ⟨121, .explicitWeighted, Leaf.rec121⟩,
   ⟨126, .deferredLN2, Leaf.rec126⟩,
   ⟨128, .deferredLN2, Leaf.rec128⟩,
   ⟨131, .explicitWeighted, Leaf.rec131⟩,
   ⟨141, .explicitWeighted, Leaf.rec141⟩,
   ⟨142, .explicitWeighted, Leaf.rec142⟩,
   ⟨143, .explicitWeighted, Leaf.rec143⟩,
   ⟨146, .deferredLN2, Leaf.rec146⟩,
   ⟨147, .deferredLN2, Leaf.rec147⟩,
   ⟨154, .explicitWeighted, Leaf.rec154⟩]

set_option maxRecDepth 4096 in
/-- Kernel-checked catalog census: 44 distinct records (37 explicit + 7 `L_N2`,
    30 wide + 14 narrow), 4,560 chunks/pass, 252,144 query ANDs/pass (243,492 + 8,652). -/
theorem lookup44_census :
    lookup44Catalog.length = 44 ∧
    (lookup44Catalog.map LookupEntry.id).Nodup ∧
    (lookup44Catalog.filter fun e => e.kind.isExplicit).length = 37 ∧
    (lookup44Catalog.filter fun e => e.kind.isDeferred).length = 7 ∧
    (lookup44Catalog.filter fun e => decide (e.recId.wz = 654)).length = 30 ∧
    (lookup44Catalog.filter fun e => decide (e.recId.wz = 178)).length = 14 ∧
    (lookup44Catalog.map fun e => if e.recId.wz = 654 then 131 else 45).sum = 4560 ∧
    (lookup44Catalog.map fun e => if e.recId.wz = 654 then 7828 else 1236).sum = 252144 ∧
    ((lookup44Catalog.filter fun e => e.kind.isExplicit).map
      fun e => if e.recId.wz = 654 then 7828 else 1236).sum = 243492 ∧
    ((lookup44Catalog.filter fun e => e.kind.isDeferred).map
      fun e => if e.recId.wz = 654 then 7828 else 1236).sum = 8652 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Per-record certification predicate matching `Leaf.Rec` metadata and instantiating
    `PrefixEraseSpec` at the record's exact rational turn `e.recId.τ`. -/
def LookupCertified (e : LookupEntry) : Prop :=
  e.recId.role = (if e.id < 100 then 1 else 5) ∧
  e.recId.b = 32 ∧
  e.recId.mult = 1 ∧
  ((e.kind = .explicitWeighted ∧ e.recId.wx = 327 ∧ e.recId.wz = 654 ∧ e.recId.A = 370 ∧
      wzOf 130 5 4 = e.recId.wz ∧ PrefixEraseSpec e.recId.τ e.recId.wx 130 5 4 e.recId.A 7828) ∨
   (e.recId.wx = 89 ∧ e.recId.wz = 178 ∧ e.recId.A = 130 ∧
      wzOf 44 4 2 = e.recId.wz ∧ PrefixEraseSpec e.recId.τ e.recId.wx 44 4 2 e.recId.A 1236))

def AllCertified : List LookupEntry → Prop
  | [] => True
  | e :: rest => LookupCertified e ∧ AllCertified rest

theorem certify_wide (e : LookupEntry)
    (h : e.recId.role = (if e.id < 100 then 1 else 5) ∧ e.recId.b = 32 ∧ e.recId.mult = 1 ∧
      e.kind = .explicitWeighted ∧ e.recId.wx = 327 ∧ e.recId.wz = 654 ∧ e.recId.A = 370) :
    LookupCertified e := by
  obtain ⟨hrole, hb, hmult, hkind, hwx, hwz, hA⟩ := h
  refine ⟨hrole, hb, hmult, Or.inl ⟨hkind, hwx, hwz, hA, ?_⟩⟩
  rw [hwx, hwz, hA]
  exact measured_shape_wide e.recId.τ

theorem certify_narrow (e : LookupEntry)
    (h : e.recId.role = (if e.id < 100 then 1 else 5) ∧ e.recId.b = 32 ∧ e.recId.mult = 1 ∧
      e.recId.wx = 89 ∧ e.recId.wz = 178 ∧ e.recId.A = 130) :
    LookupCertified e := by
  obtain ⟨hrole, hb, hmult, hwx, hwz, hA⟩ := h
  refine ⟨hrole, hb, hmult, Or.inr ⟨hwx, hwz, hA, ?_⟩⟩
  rw [hwx, hwz, hA]
  exact measured_shape_narrow e.recId.τ

theorem lookup44_all : AllCertified lookup44Catalog := by
  unfold lookup44Catalog
  exact ⟨certify_wide ⟨0, .explicitWeighted, Leaf.rec0⟩ (by decide),
    certify_narrow ⟨2, .explicitWeighted, Leaf.rec2⟩ (by decide),
    certify_wide ⟨11, .explicitWeighted, Leaf.rec11⟩ (by decide),
    certify_wide ⟨12, .explicitWeighted, Leaf.rec12⟩ (by decide),
    certify_wide ⟨13, .explicitWeighted, Leaf.rec13⟩ (by decide),
    certify_wide ⟨14, .explicitWeighted, Leaf.rec14⟩ (by decide),
    certify_wide ⟨15, .explicitWeighted, Leaf.rec15⟩ (by decide),
    certify_wide ⟨16, .explicitWeighted, Leaf.rec16⟩ (by decide),
    certify_wide ⟨17, .explicitWeighted, Leaf.rec17⟩ (by decide),
    certify_wide ⟨18, .explicitWeighted, Leaf.rec18⟩ (by decide),
    certify_wide ⟨19, .explicitWeighted, Leaf.rec19⟩ (by decide),
    certify_wide ⟨20, .explicitWeighted, Leaf.rec20⟩ (by decide),
    certify_narrow ⟨21, .deferredLN2, Leaf.rec21⟩ (by decide),
    certify_narrow ⟨35, .explicitWeighted, Leaf.rec35⟩ (by decide),
    certify_narrow ⟨37, .deferredLN2, Leaf.rec37⟩ (by decide),
    certify_narrow ⟨40, .explicitWeighted, Leaf.rec40⟩ (by decide),
    certify_wide ⟨41, .explicitWeighted, Leaf.rec41⟩ (by decide),
    certify_narrow ⟨45, .explicitWeighted, Leaf.rec45⟩ (by decide),
    certify_narrow ⟨47, .deferredLN2, Leaf.rec47⟩ (by decide),
    certify_wide ⟨52, .explicitWeighted, Leaf.rec52⟩ (by decide),
    certify_wide ⟨53, .explicitWeighted, Leaf.rec53⟩ (by decide),
    certify_wide ⟨54, .explicitWeighted, Leaf.rec54⟩ (by decide),
    certify_wide ⟨100, .explicitWeighted, Leaf.rec100⟩ (by decide),
    certify_narrow ⟨102, .explicitWeighted, Leaf.rec102⟩ (by decide),
    certify_wide ⟨111, .explicitWeighted, Leaf.rec111⟩ (by decide),
    certify_wide ⟨112, .explicitWeighted, Leaf.rec112⟩ (by decide),
    certify_wide ⟨113, .explicitWeighted, Leaf.rec113⟩ (by decide),
    certify_wide ⟨114, .explicitWeighted, Leaf.rec114⟩ (by decide),
    certify_wide ⟨115, .explicitWeighted, Leaf.rec115⟩ (by decide),
    certify_wide ⟨116, .explicitWeighted, Leaf.rec116⟩ (by decide),
    certify_wide ⟨117, .explicitWeighted, Leaf.rec117⟩ (by decide),
    certify_wide ⟨118, .explicitWeighted, Leaf.rec118⟩ (by decide),
    certify_wide ⟨119, .explicitWeighted, Leaf.rec119⟩ (by decide),
    certify_wide ⟨120, .explicitWeighted, Leaf.rec120⟩ (by decide),
    certify_wide ⟨121, .explicitWeighted, Leaf.rec121⟩ (by decide),
    certify_narrow ⟨126, .deferredLN2, Leaf.rec126⟩ (by decide),
    certify_narrow ⟨128, .deferredLN2, Leaf.rec128⟩ (by decide),
    certify_narrow ⟨131, .explicitWeighted, Leaf.rec131⟩ (by decide),
    certify_narrow ⟨141, .explicitWeighted, Leaf.rec141⟩ (by decide),
    certify_wide ⟨142, .explicitWeighted, Leaf.rec142⟩ (by decide),
    certify_wide ⟨143, .explicitWeighted, Leaf.rec143⟩ (by decide),
    certify_narrow ⟨146, .deferredLN2, Leaf.rec146⟩ (by decide),
    certify_narrow ⟨147, .deferredLN2, Leaf.rec147⟩ (by decide),
    certify_wide ⟨154, .explicitWeighted, Leaf.rec154⟩ (by decide),
    True.intro⟩

theorem mem_of_allCertified {es : List LookupEntry} (h : AllCertified es)
    {e : LookupEntry} (he : e ∈ es) : LookupCertified e := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

/-- Every one of the 44 chunked lookup records (37 explicit weighted + 7 `L_N2`) is certified. -/
theorem lookup44_all_certified : ∀ e ∈ lookup44Catalog, LookupCertified e :=
  fun _ he => mem_of_allCertified lookup44_all he

/-! ## Non-Vacuity Witnesses -/

set_option maxRecDepth 4096 in
/-- Small concrete witness (`τ = 1/5, d = 1, k = 2, r = 2, A = 2`) with active terminal sign
    wire `0 = zWire 4 3`, dirty spectator wire `11`, released Y ports `[9, 10]` distinct from
    forward spill `[8]`, nonzero signed terminal lookup (`= 1`), explicit loaded-prefix
    witness, and exact legal round trip. -/
theorem nonvacuity_small_2x2 :
    let a : Model.qs.Basis := fun q => decide (q = 0 ∨ q = 11)
    let relY : List ℕ := [9, 10]
    RegEncoding.bit 0 a = true ∧
    RegEncoding.bit 11 a = true ∧
    fwdHelpers 1 2 2 2 1 ≠ revHelpers 1 2 2 2 relY 1 ∧
    ChunkLaw.lookup (1 / 5) 4 2 (chunkIdx 1 2 2 1) (fun t => RegEncoding.bit (zWire 4 t) a) = 1 ∧
    (∃ x, EncodeY.Runs Model.qs (forwardProg (1 / 5) 1 2 2 2) a x ∧
      PrefixLoaded (1 / 5) 1 2 2 2 2 a x) ∧
    EncodeY.Runs Model.qs
      (forwardProg (1 / 5) 1 2 2 2 ++ unqueryProg (1 / 5) 1 2 2 2 relY) a a := by
  intro a relY
  have hbit (q : ℕ) : RegEncoding.bit q a = decide (q = 0 ∨ q = 11) := rfl
  have hcleanWin : ∀ q, wzOf 1 2 2 ≤ q → q < frontier 1 2 2 2 + spill 2 →
      RegEncoding.bit q a = false := by
    intro q hlo hhi
    rw [hbit]
    have h0 : 0 < wzOf 1 2 2 := by decide
    have h11 : frontier 1 2 2 2 + spill 2 ≤ 11 := by decide
    exact decide_eq_false (by omega)
  have hcleanRel : ∀ q ∈ relY.take (spill 2), RegEncoding.bit q a = false := by
    intro q hq
    change q ∈ ([9] : List ℕ) at hq
    rw [List.mem_singleton.mp hq]
    rfl
  have hRel : Wired.Range (frontier 1 2 2 2) 11 relY := by
    refine ⟨by decide, ?_⟩
    intro q hq
    change q ∈ ([9, 10] : List ℕ) at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  have hchunk : chunkIdx 1 2 2 1 = [2, 3] := rfl
  have hsign : Leaf.encC (1 / 5) 4 2 3 = 1 := by decide +kernel
  have hz2 : decide (zWire 4 2 = 0 ∨ zWire 4 2 = 11) = false := rfl
  have hz3 : decide (zWire 4 3 = 0 ∨ zWire 4 3 = 11) = true := rfl
  have hft : ¬(false = true) := by decide
  have htt : true = true := rfl
  have hlookup : ChunkLaw.lookup (1 / 5) 4 2 (chunkIdx 1 2 2 1)
      (fun t => RegEncoding.bit (zWire 4 t) a) = 1 := by
    rw [hchunk]
    simp [ChunkLaw.lookup]
    simp at hsign
    dsimp only [a]
    simp only [hz2, hz3, hsign, if_neg hft, if_pos htt]
    rfl
  refine ⟨rfl, rfl, by decide, hlookup,
    forward_full_run (1 / 5) 1 2 2 2 (by decide) (by decide) (by decide) a hcleanWin,
    round_trip_of_clean_window (1 / 5) 1 2 2 2 11 relY (by decide) (by decide) (by decide)
      rfl hRel (by decide) a hcleanWin hcleanRel⟩

/-- Constructive `GeneralLeaf.Live` witness carrying a dirty spectator above `catStart + 64`. -/
theorem live_with_spectator (w wz : ℕ) (h : Wired.Heap) (hmono : wz ≤ h.next) :
    let b : Model.qs.Basis := fun q => decide (q = catStart w h + 64)
    Live w wz h (fun _ => false) (fun _ => false) b ∧
      RegEncoding.bit (catStart w h + 64) b = true := by
  intro b
  have hbit (q : ℕ) : RegEncoding.bit q b = decide (q = catStart w h + 64) := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [hbit, xWire, catStart]
    exact decide_eq_false (by omega)
  · intro j hj
    rw [hbit, zWire, catStart]
    exact decide_eq_false (by omega)
  · intro q hlo hhi
    rw [hbit, catStart]
    exact decide_eq_false (by omega)
  · intro d hd
    rw [hbit, catStart]
    exact decide_eq_false (by omega)
  · rw [hbit]
    exact decide_eq_true rfl

private theorem joinedHeap_next_ge_frontier (τ : ℚ) (d k r A : ℕ) (hA : 0 < A) :
    frontier d k r A ≤ (joinedHeap τ d k r A).next :=
  (releasedYPorts_spec τ d k r A hA).2.2

/-- Non-vacuity across all three representative categories: wide explicit (`rec0`),
    narrow explicit (`rec2`), and narrow deferred `L_N2` (`rec21`), each with a live
    spectator wire set to `true`. -/
theorem nonvacuity_live_representatives :
    (∃ b : Model.qs.Basis,
      Live 327 654 (joinedHeap Leaf.rec0.τ 130 5 4 370) (fun _ => false) (fun _ => false) b ∧
      RegEncoding.bit (catStart 327 (joinedHeap Leaf.rec0.τ 130 5 4 370) + 64) b = true) ∧
    (∃ b : Model.qs.Basis,
      Live 89 178 (joinedHeap Leaf.rec2.τ 44 4 2 130) (fun _ => false) (fun _ => false) b ∧
      RegEncoding.bit (catStart 89 (joinedHeap Leaf.rec2.τ 44 4 2 130) + 64) b = true) ∧
    (∃ b : Model.qs.Basis,
      Live 89 178 (joinedHeap Leaf.rec21.τ 44 4 2 130) (fun _ => false) (fun _ => false) b ∧
      RegEncoding.bit (catStart 89 (joinedHeap Leaf.rec21.τ 44 4 2 130) + 64) b = true) := by
  have hm0 : 654 ≤ (joinedHeap Leaf.rec0.τ 130 5 4 370).next :=
    le_trans (show 654 ≤ frontier 130 5 4 370 by decide)
      (joinedHeap_next_ge_frontier Leaf.rec0.τ 130 5 4 370 (by decide))
  have hm2 : 178 ≤ (joinedHeap Leaf.rec2.τ 44 4 2 130).next :=
    le_trans (show 178 ≤ frontier 44 4 2 130 by decide)
      (joinedHeap_next_ge_frontier Leaf.rec2.τ 44 4 2 130 (by decide))
  have hm21 : 178 ≤ (joinedHeap Leaf.rec21.τ 44 4 2 130).next :=
    le_trans (show 178 ≤ frontier 44 4 2 130 by decide)
      (joinedHeap_next_ge_frontier Leaf.rec21.τ 44 4 2 130 (by decide))
  exact ⟨⟨_, live_with_spectator 327 654 _ hm0⟩,
    ⟨_, live_with_spectator 89 178 _ hm2⟩,
    ⟨_, live_with_spectator 89 178 _ hm21⟩⟩

#print axioms measured_prefix_erase
#print axioms measured_shape_wide
#print axioms measured_shape_narrow
#print axioms lookup44_census
#print axioms certify_wide
#print axioms certify_narrow
#print axioms lookup44_all
#print axioms lookup44_all_certified
#print axioms nonvacuity_small_2x2
#print axioms live_with_spectator
#print axioms nonvacuity_live_representatives

end Shor.VE2.Native.PrefixLookup
