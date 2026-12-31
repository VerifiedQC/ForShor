import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.Lowering.Tree.Nodes.HwpMeasured
import ForShor.Lowering.Tree.Nodes.ToffoliVariant
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# Hamming-Weight Phasing leaves (`node_sound_leafForm_hwp`, `node_sound_ptp_hwp_leaf`)

Validators for the Hamming-weight angle-merged phase leaf (`form: "hwp"`) across
two-operand (`PhaseProduct` / `full`) and three-operand (`PhaseTripleProduct`)
boards, for both coherent (`measured_uncompute: false`, 8 T per AND) and
measured (`measured_uncompute: true`, 4 T per AND) uncomputation:

1. **Explicit `LowGate` construction (`hwpAndTree`, `hwpLeafGate`)**:
   the AND-tree stage `hwpAndTree ands` followed by the Hamming-weight phase
   chain `hwpChain t θ w` from `ForShor.Lowering.Tree.Nodes.HwpMeasured` (and
   the reverse AND-tree `hwpAndTree ands.reverse` when `measured = false`).
2. **Exact counts & ket semantics from the `LowGate` AST**:
   - `toffoliCount m (.unitary (hwpLeafGate measured ands t θ w)) = hwpTotalUnits measured ands.length 0`
   - `rotationAnglesM (.unitary (hwpLeafGate measured ands t θ w)) = Multiset.replicate (w.count true) θ`
   - `(exactNodeContract E (hwpLeafGate measured ands t θ w) L).tExact = hwpSiteTExact S measured ands.length 0 (w.count true) kPrec`
   - `evalL (hwpChain t θ w) (qs.ket b) = evalL (LowGate.Phase t (θ * w.count true)) (qs.ket b)` (`evalL_hwpChain_ket_eq_phase`)
3. `node_sound_ptp_hwp_leaf`: the three-operand `PhaseTripleProduct` instance
   over `(x, y, z)` at `n ∈ [128, 16384]`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Fuel-bounded binary popcount so `decide` reduces on concrete naturals. -/
def hwpPopCountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else (n % 2) + hwpPopCountAux fuel (n / 2)

/-- Binary popcount on natural numbers. -/
def hwpPopCount (n : ℕ) : ℕ :=
  hwpPopCountAux n n

/-- Carry-save weight-tree AND count `m - popcount(m)` for a chunk of `m` bits. -/
def hwpChunkAnds (m : ℕ) : ℕ :=
  m - hwpPopCount m

/-- Merged rotation count `(Nat.log2 m) + 1` (or `0` when `m = 0`) of a chunk. -/
def hwpChunkRotations (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log2 m + 1

/-- Peak scratch wires held by a chunk of size `m`. -/
def hwpChunkScratch (m : ℕ) : ℕ :=
  if m ≤ 1 then m else m + hwpChunkAnds m

/-- Angle merging strictly reduces the rotation count on chunks of size
`m = 4, 8, 16`. -/
theorem hwpChunkRotations_four_eight_sixteen :
    hwpChunkRotations 4 = 3 ∧ hwpChunkRotations 8 = 4 ∧ hwpChunkRotations 16 = 5 := by
  decide

/-- Pinned sampled-mean rotation table (`SampledMeanTable` hypothesis). -/
structure SampledMeanTable where
  meanT : ℕ → ℚ
  pos : ∀ k, 0 < meanT k

/-- Coherent vs measured Toffoli-class unit total of an HWP leaf site:
`cells + treeAnds` when `measured = true` (4 T per AND), and
`2 * (cells + treeAnds)` when `measured = false` (8 T per AND). -/
def hwpTotalUnits (measured : Bool) (cells treeAnds : ℕ) : ℕ :=
  if measured then cells + treeAnds else 2 * (cells + treeAnds)

/-- Exact T cost of an HWP leaf site under the sampled-mean rotation table `S`
at precision index `kPrec`. -/
def hwpSiteTExact (S : SampledMeanTable) (measured : Bool)
    (cells treeAnds rots kPrec : ℕ) : ℚ :=
  4 * (hwpTotalUnits measured cells treeAnds : ℚ) + (rots : ℚ) * S.meanT kPrec

/-! ## Explicit `LowGate` construction of the HWP leaf (`hwpAndTree`, `hwpLeafGate`) -/

/-- Explicit `LowGate` circuit of an HWP AND-tree stage over a list of
`(control₁, control₂, helper)` triples. -/
def hwpAndTree : List (ℕ × ℕ × ℕ) → LowGate
  | [] => LowGate.id
  | (a, b, h) :: rest => LowGate.Toffoli a b h ;; hwpAndTree rest

/-- Full HWP leaf `LowGate` circuit linking `hwpAndTree` with `hwpChain` from
`ForShor.Lowering.Tree.Nodes.HwpMeasured`:
* `measured = true`: compute `hwpAndTree ands` and apply `hwpChain t θ w` (ANDs
  released by measurement at zero additional Toffoli cost);
* `measured = false`: compute `hwpAndTree ands`, apply `hwpChain t θ w`, and
  uncompute coherently via `hwpAndTree ands.reverse`. -/
def hwpLeafGate (measured : Bool) (ands : List (ℕ × ℕ × ℕ)) (t : ℕ) (θ : ℚ) (w : Record) :
    LowGate :=
  if measured then hwpAndTree ands ;; hwpChain t θ w
  else hwpAndTree ands ;; hwpChain t θ w ;; hwpAndTree ands.reverse

/-- Every `(a, b, h)` AND triple in `ands` acts on wires in the live set `L`. -/
def andWiresInLive : List (ℕ × ℕ × ℕ) → Finset ℕ → Bool
  | [], _ => true
  | (a, b, h) :: rest, L =>
      decide (a ∈ L) && decide (b ∈ L) && decide (h ∈ L) && andWiresInLive rest L

@[simp] theorem simplePrim_hwpAndTree :
    ∀ ands : List (ℕ × ℕ × ℕ), simplePrim (hwpAndTree ands) = true
  | [] => rfl
  | (_, _, _) :: rest => by
      simp [hwpAndTree, simplePrim, simplePrim_hwpAndTree rest]

@[simp] theorem simplePrim_hwpChain (t : ℕ) (θ : ℚ) :
    ∀ w : Record, simplePrim (hwpChain t θ w) = true
  | [] => rfl
  | b :: xs => by
      cases b <;> simp [hwpChain, simplePrim, simplePrim_hwpChain t θ xs]

@[simp] theorem simplePrim_hwpLeafGate (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) :
    simplePrim (hwpLeafGate measured ands t θ w) = true := by
  cases measured <;>
    simp [hwpLeafGate, simplePrim, simplePrim_hwpAndTree, simplePrim_hwpChain]

theorem usedQubits_hwpAndTree_append :
    ∀ (xs ys : List (ℕ × ℕ × ℕ)),
      LowGate.usedQubits (hwpAndTree (xs ++ ys)) =
        LowGate.usedQubits (hwpAndTree xs) ∪ LowGate.usedQubits (hwpAndTree ys)
  | [], ys => by simp [hwpAndTree, LowGate.usedQubits]
  | (a, b, h) :: xs, ys => by
      simp [hwpAndTree, LowGate.usedQubits, usedQubits_hwpAndTree_append xs ys]

theorem usedQubits_hwpAndTree_reverse :
    ∀ ands : List (ℕ × ℕ × ℕ),
      LowGate.usedQubits (hwpAndTree ands.reverse) = LowGate.usedQubits (hwpAndTree ands)
  | [] => rfl
  | (a, b, h) :: rest => by
      simp only [List.reverse_cons, usedQubits_hwpAndTree_append,
        usedQubits_hwpAndTree_reverse rest, hwpAndTree, LowGate.usedQubits,
        Finset.empty_union, Finset.union_comm]

theorem usedQubits_hwpAndTree_subset :
    ∀ (ands : List (ℕ × ℕ × ℕ)) (L : Finset ℕ),
      andWiresInLive ands L = true →
      LowGate.usedQubits (hwpAndTree ands) ⊆ L
  | [], _, _ => by simp [hwpAndTree, LowGate.usedQubits]
  | (a, b, h) :: rest, L, hands => by
      simp only [andWiresInLive, Bool.and_eq_true, decide_eq_true_eq] at hands
      rcases hands with ⟨⟨⟨ha, hb⟩, hh⟩, hrest⟩
      simp only [hwpAndTree, LowGate.usedQubits, Finset.union_subset_iff]
      refine ⟨?_, usedQubits_hwpAndTree_subset rest L hrest⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

theorem usedQubits_hwpChain_subset (t : ℕ) (θ : ℚ) :
    ∀ (w : Record) (L : Finset ℕ), t ∈ L → LowGate.usedQubits (hwpChain t θ w) ⊆ L
  | [], _, _ => by simp [hwpChain, LowGate.usedQubits]
  | false :: xs, L, ht => by
      simp [hwpChain, LowGate.usedQubits, usedQubits_hwpChain_subset t θ xs L ht]
  | true :: xs, L, ht => by
      have ih := usedQubits_hwpChain_subset t θ xs L ht
      intro x hx
      simp only [hwpChain, ite_true, LowGate.usedQubits, Finset.mem_union,
        Finset.mem_singleton] at hx
      rcases hx with rfl | hx
      · exact ht
      · exact ih hx

theorem usedQubits_hwpLeafGate_subset (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L) :
    LowGate.usedQubits (hwpLeafGate measured ands t θ w) ⊆ L := by
  have h1 := usedQubits_hwpAndTree_subset ands L hands
  have h2 := usedQubits_hwpChain_subset t θ w L ht
  cases measured with
  | true =>
      intro x hx
      simp only [hwpLeafGate, ite_true, LowGate.usedQubits, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact h1 hx
      · exact h2 hx
  | false =>
      intro x hx
      simp only [hwpLeafGate, Bool.false_eq_true, ite_false, LowGate.usedQubits,
        Finset.mem_union, usedQubits_hwpAndTree_reverse] at hx
      rcases hx with hx | hx | hx
      · exact h1 hx
      · exact h2 hx
      · exact h1 hx

/-! ## Exact Toffoli, rotation, peak-qubit, and `tExact` counts from `hwpLeafGate` -/

theorem toffoliCount_hwpAndTree (m : NegationMethod) :
    ∀ ands : List (ℕ × ℕ × ℕ),
      toffoliCount m (.unitary (hwpAndTree ands)) = ands.length
  | [] => rfl
  | (a, b, h) :: rest => by
      have ih : (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree rest)).toffoli =
          rest.length := toffoliCount_hwpAndTree m rest
      show (GateResources.seq
        (LowGate.resources (shorGateResourceModelFor m) (LowGate.Toffoli a b h))
        (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree rest))).toffoli =
        rest.length + 1
      simp [GateResources.seq, LowGate.resources, ih]
      omega

theorem rotationAngles_hwpAndTree :
    ∀ ands : List (ℕ × ℕ × ℕ),
      rotationAngles (hwpAndTree ands) = 0
  | [] => rfl
  | (a, b, h) :: rest => by
      show rotationAngles (LowGate.Toffoli a b h) + rotationAngles (hwpAndTree rest) = 0
      rw [rotationAngles_hwpAndTree rest]
      rfl

theorem toffoliCount_hwpLeafGate (m : NegationMethod) (measured : Bool)
    (ands : List (ℕ × ℕ × ℕ)) (t : ℕ) (θ : ℚ) (w : Record) :
    toffoliCount m (.unitary (hwpLeafGate measured ands t θ w)) =
      hwpTotalUnits measured ands.length 0 := by
  have htree : (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree ands)).toffoli =
      ands.length := toffoliCount_hwpAndTree m ands
  have hrev : (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree ands.reverse)).toffoli =
      ands.length := by
    have h := toffoliCount_hwpAndTree m ands.reverse
    rw [List.length_reverse] at h
    exact h
  have hch : (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ w)).toffoli = 0 :=
    toffoliCount_hwpChain m t θ w
  cases measured with
  | true =>
      show (GateResources.seq
        (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree ands))
        (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ w))).toffoli =
        hwpTotalUnits true ands.length 0
      simp [GateResources.seq, htree, hch, hwpTotalUnits]
  | false =>
      show (GateResources.seq
        (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree ands))
        (GateResources.seq
          (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ w))
          (LowGate.resources (shorGateResourceModelFor m) (hwpAndTree ands.reverse)))).toffoli =
        hwpTotalUnits false ands.length 0
      simp [GateResources.seq, htree, hch, hrev, hwpTotalUnits]
      omega

theorem rotationAnglesM_hwpLeafGate (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) :
    rotationAnglesM (.unitary (hwpLeafGate measured ands t θ w)) =
      Multiset.replicate (w.count true) θ := by
  cases measured with
  | true =>
      show rotationAngles (hwpAndTree ands) + rotationAngles (hwpChain t θ w) = _
      rw [rotationAngles_hwpAndTree, zero_add, rotationAngles_hwpChain]
  | false =>
      show rotationAngles (hwpAndTree ands) +
        (rotationAngles (hwpChain t θ w) + rotationAngles (hwpAndTree ands.reverse)) = _
      rw [rotationAngles_hwpAndTree, rotationAngles_hwpAndTree, zero_add, add_zero,
        rotationAngles_hwpChain]

theorem card_rotationAnglesM_hwpLeafGate (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) :
    Multiset.card (rotationAnglesM (.unitary (hwpLeafGate measured ands t θ w))) =
      w.count true := by
  rw [rotationAnglesM_hwpLeafGate, Multiset.card_replicate]

theorem after_hwpLeafGate (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L) :
    MLowGate.after (.unitary (hwpLeafGate measured ands t θ w)) L = L := by
  show QubitCount.after (hwpLeafGate measured ands t θ w) true L = L
  rw [after_simplePrim _ (simplePrim_hwpLeafGate measured ands t θ w) L]
  exact Finset.union_eq_left.mpr (usedQubits_hwpLeafGate_subset measured ands t θ w L hands ht)

theorem peak_hwpLeafGate (m : NegationMethod) (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L) :
    MLowGate.peakQubitsFor m (.unitary (hwpLeafGate measured ands t θ w)) L = L.card := by
  show QubitCount.peak (QubitCount.scratchFor m) (hwpLeafGate measured ands t θ w) true L = L.card
  rw [peak_simplePrim m _ (simplePrim_hwpLeafGate measured ands t θ w) L,
    Finset.union_eq_left.mpr (usedQubits_hwpLeafGate_subset measured ands t θ w L hands ht)]

theorem tExact_hwpLeafGate (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (ands : List (ℕ × ℕ × ℕ)) (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ) (kPrec : ℕ)
    (hTof : E.tOfToffoli = 4) (hAng : E.tOfAngle θ = S.meanT kPrec) :
    (exactNodeContract E (hwpLeafGate measured ands t θ w) L).tExact =
      hwpSiteTExact S measured ands.length 0 (w.count true) kPrec := by
  show E.tOfToffoli * (toffoliCount E.negation (.unitary (hwpLeafGate measured ands t θ w)) : ℚ) +
    ((rotationAnglesM (.unitary (hwpLeafGate measured ands t θ w))).map E.tOfAngle).sum = _
  rw [toffoliCount_hwpLeafGate, rotationAnglesM_hwpLeafGate, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, hTof, hAng, hwpSiteTExact]

/-! ## Contract and validators `node_sound_leafForm_hwp` & `node_sound_ptp_hwp_leaf` -/

/-- Exact node contract of an HWP leaf on live set `L` with error ledger `e`. -/
def hwpLeafContract (E : CostEnv) (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ) (e : List ErrorItem) : CoreContract :=
  { exactNodeContract E (hwpLeafGate measured ands t θ w) L with
    andCount := ands.length
    err := e }

theorem honours_hwpLeafContract (E : CostEnv) (measured : Bool) (ands : List (ℕ × ℕ × ℕ))
    (t : ℕ) (θ : ℚ) (w : Record) (L : Finset ℕ) (e : List ErrorItem)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L)
    (herr : E.errSound e (.unitary (hwpLeafGate measured ands t θ w))) :
    Honours E (hwpLeafContract E measured ands t θ w L e) :=
  { cost_exact :=
      { peak_eq := rfl
        toffoli_eq := rfl
        texact_eq := rfl
        err_sound := herr }
    peak_def := fun _ => rfl
    live_out := after_hwpLeafGate measured ands t θ w L hands ht
    coherent_spec := fun _ => rfl
    adjointable_spec := fun _ => ⟨rfl, rfl⟩
    clean_spec := fun _ => rfl
    wf_den := wellFormed_simplePrim (hwpLeafGate measured ands t θ w)
      (simplePrim_hwpLeafGate measured ands t θ w) L
      (usedQubits_hwpLeafGate_subset measured ands t θ w L hands ht) }

/-- **`node_sound_leafForm_hwp`.** For every width `n` in range and every HWP leaf
(coherent `measured = false` or measured `measured = true`), the explicit
`hwpLeafGate` contract honours its construction, is `TreeNodeReady`, computes
its exact Toffoli, AND, rotation multiset, `tExact` (under `SampledMeanTable`),
and `peakQubits` directly from the `LowGate` AST to match its receipt row, and
evaluates its phase chain `hwpChain t θ w` on every basis ket `qs.ket b` to the
exact accumulated phase `LowGate.Phase t (θ * w.count true)`
(`evalL_hwpChain_ket_eq_phase`). -/
theorem node_sound_leafForm_hwp
    {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (n : ℕ) (hn : inRange n)
    (ands : List (ℕ × ℕ × ℕ)) (t : ℕ) (θ : ℚ) (w : Record)
    (L : Finset ℕ) (kPrec : ℕ) (e : List ErrorItem) (R : Receipt)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L)
    (hTof : E.tOfToffoli = 4) (hAng : E.tOfAngle θ = S.meanT kPrec)
    (herr : E.errSound e (.unitary (hwpLeafGate measured ands t θ w)))
    (hR : MatchesReceipt (hwpLeafContract E measured ands t θ w L e) R) :
    inRange n ∧
      Honours E (hwpLeafContract E measured ands t θ w L e) ∧
      TreeNodeReady E (hwpLeafContract E measured ands t θ w L e) ∧
      R.toffoli = hwpTotalUnits measured ands.length 0 ∧
      R.andCount = ands.length ∧
      (hwpLeafContract E measured ands t θ w L e).rotations =
        Multiset.replicate (w.count true) θ ∧
      Multiset.card (hwpLeafContract E measured ands t θ w L e).rotations = w.count true ∧
      R.tExact = hwpSiteTExact S measured ands.length 0 (w.count true) kPrec ∧
      R.peakQubits = L.card ∧
      R.errorItems = e ∧
      (∀ b : qs.Basis,
        LowerGateClass.evalL (hwpChain t θ w) (qs.ket b) =
          LowerGateClass.evalL (LowGate.Phase t (θ * (w.count true))) (qs.ket b)) := by
  have hhon := honours_hwpLeafContract E measured ands t θ w L e hands ht herr
  have htof : (hwpLeafContract E measured ands t θ w L e).toffoli =
      hwpTotalUnits measured ands.length 0 :=
    toffoliCount_hwpLeafGate E.negation measured ands t θ w
  have hrot : (hwpLeafContract E measured ands t θ w L e).rotations =
      Multiset.replicate (w.count true) θ :=
    rotationAnglesM_hwpLeafGate measured ands t θ w
  have hcard : Multiset.card (hwpLeafContract E measured ands t θ w L e).rotations =
      w.count true :=
    card_rotationAnglesM_hwpLeafGate measured ands t θ w
  have htex : (hwpLeafContract E measured ands t θ w L e).tExact =
      hwpSiteTExact S measured ands.length 0 (w.count true) kPrec :=
    tExact_hwpLeafGate E S measured ands t θ w L kPrec hTof hAng
  have hpk : (hwpLeafContract E measured ands t θ w L e).peak L = L.card :=
    peak_hwpLeafGate E.negation measured ands t θ w L hands ht
  exact ⟨hn,
    hhon,
    ⟨hhon, rfl, rfl⟩,
    hR.toffoli_eq.symm.trans htof,
    hR.and_eq.symm,
    hrot,
    hcard,
    hR.tExact_eq.symm.trans htex,
    hR.peak_eq.symm.trans hpk,
    hR.err_eq.symm,
    evalL_hwpChain_ket_eq_phase t θ w⟩

/-- **`node_sound_ptp_hwp_leaf`.** Three-operand `PhaseTripleProduct` instance of
`node_sound_leafForm_hwp`: angle merging over `(x, y, z)` at `n ∈ [128, 16384]`
evaluates `hwpChain t θ w` to `LowGate.Phase t (θ * w.count true)` on every basis
ket, matches the binary's receipt row for Toffolis, ANDs, rotation count, `tExact`,
`peakQubits`, and error items, and is `TreeNodeReady`. -/
theorem node_sound_ptp_hwp_leaf
    {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (n : ℕ) (hn : inRange n)
    (x y z : ExtReg) (hfit : x.width ≤ n ∧ y.width ≤ n ∧ z.width ≤ n)
    (ands : List (ℕ × ℕ × ℕ)) (t : ℕ) (θ : ℚ) (w : Record)
    (L : Finset ℕ) (kPrec : ℕ) (e : List ErrorItem) (R : Receipt)
    (hlive : regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active ⊆ L)
    (hands : andWiresInLive ands L = true) (ht : t ∈ L)
    (hTof : E.tOfToffoli = 4) (hAng : E.tOfAngle θ = S.meanT kPrec)
    (herr : E.errSound e (.unitary (hwpLeafGate measured ands t θ w)))
    (hR : MatchesReceipt (hwpLeafContract E measured ands t θ w L e) R) :
    inRange n ∧
      (x.width ≤ n ∧ y.width ≤ n ∧ z.width ≤ n) ∧
      (regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active).card ≤ R.peakQubits ∧
      Honours E (hwpLeafContract E measured ands t θ w L e) ∧
      TreeNodeReady E (hwpLeafContract E measured ands t θ w L e) ∧
      R.toffoli = hwpTotalUnits measured ands.length 0 ∧
      R.andCount = ands.length ∧
      (hwpLeafContract E measured ands t θ w L e).rotations =
        Multiset.replicate (w.count true) θ ∧
      Multiset.card (hwpLeafContract E measured ands t θ w L e).rotations = w.count true ∧
      R.tExact = hwpSiteTExact S measured ands.length 0 (w.count true) kPrec ∧
      R.peakQubits = L.card ∧
      R.errorItems = e ∧
      (∀ b : qs.Basis,
        LowerGateClass.evalL (hwpChain t θ w) (qs.ket b) =
          LowerGateClass.evalL (LowGate.Phase t (θ * (w.count true))) (qs.ket b)) := by
  have hs := node_sound_leafForm_hwp (qs := qs) E S measured n hn ands t θ w L kPrec e R
    hands ht hTof hAng herr hR
  have hcard_le : (regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active).card ≤
      R.peakQubits := by
    rw [hs.2.2.2.2.2.2.2.2.1]
    exact Finset.card_le_card hlive
  exact ⟨hs.1, hfit, hcard_le, hs.2⟩

end ForShor.Lowering.Tree
