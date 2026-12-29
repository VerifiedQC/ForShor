import ForShor.Lowering.Construct.Lookup

/-!
# Constructions: the measured split unlookup

Erasing a loaded table register `tgt = T(addr)` by measurement, with the phase fixup split
across the two halves of the address (Berry, Gidney, Motta, McClean, Babbush,
arXiv:1902.02134; the measured AND uncompute is Gidney, arXiv:1709.06648, Fig. 3; the lookup
it erases is the unary iteration of Babbush, Gidney, Berry, Wiebe, McClean, Paler, Fowler,
Neven, arXiv:1805.03662).

## The construction

1. the payload register is measured in the X basis: one `H` and one measure-and-reset per
   payload wire. That erases the register and leaves the phase `(-1)^(o · T(addr))`, where
   `o` is the outcome word;
2. the HIGH half of the address is held one-hot in a CLEAN scratch register of `2 ^ |hi|`
   wires. Each line is split by one AND into its `bit = 1` child while the parent becomes
   its `bit = 0` child for free; the first split is two Clifford copies of the first bit, so
   the register costs `2 ^ |hi| - 2` ANDs (`oneHot`);
3. the phase is repaired by a unary iteration over the LOW half of the address
   (`2 ^ |lo| - 2` ANDs, each uncomputed by measurement): at the leaf of the low-half value
   `v`, a `CZ` joins the leaf's control to every one-hot line `u` whose table word has odd
   overlap with the outcome word. That correction reads the measurement record, so it is a
   `condOnRecord` of `Construct/MeasuredX.lean`, and it is Clifford (`fixOps`);
4. the one-hot register is uncomputed by measured AND uncomputes (`condOnLast`), which cost
   no AND at all (`unOneHotX`).

The correction's footprint does not depend on the record: an unselected line runs
`H ; CNOT ; CNOT ; H`, the identity on the same two wires as the `CZ` a selected line runs
(`czIf`). A feed-forward correction whose footprint moved with the outcome could not be
scheduled ahead of the measurement, and `RecordClifford` — the hypothesis under which the
charge of a record-conditioned correction is the MAXIMUM over records — would fail for it.

## What is proved

* **exact AND count**: `(2 ^ |hi| - 2) + (2 ^ |lo| - 2)`, from the gate lists
  (`splitUnlookup_toffoli`), in closed form `2 ^ (a / 2) + 2 ^ ((a + 1) / 2) - 4` at the
  half-width split (`splitUnlookup_toffoli_half`);
* **exact measurement count**: `|tgt| + #ANDs` (`splitUnlookup_meas`);
* **no rotation at all** (`splitUnlookup_rotations`), so every angle is Clifford and the
  construction is exact; `splitUnlookup_exactAngles` states that as the angle property;
* **exact peak**: the entry live set, the one-hot scratch and the iteration path included
  (`splitUnlookup_peak`), with its cardinality in closed form (`live_card`);
* `ShapedX` and a `HonoursX` contract (`honoursX_splitContract`).

The index convention of the one-hot register: the FIRST wire of the one-hot bit list is the
LEAST significant bit of the line index, so a caller holding the high half most-significant
first passes it reversed.

The semantic target — every branch returns the address register to its entry state, up to a
scalar — is `Construct/LookupSplitStatements.lean`.
-/

namespace ForShor.Lowering.Construct.LookupSplit

open Shor Shor.AF.Quotient Shor.VE2 ForShor.Lowering.Tree
open ForShor.Lowering.Construct ForShor.Lowering.Construct.X

/-! ## Lists of measured parts -/

/-- A list of parts, run in order. -/
def seqs : List MLowGateX → MLowGateX
  | [] => .unitary .id
  | g :: gs => .seq g (seqs gs)

theorem toffoliCountX_seqs (m : NegationMethod) :
    ∀ l : List MLowGateX, toffoliCountX m (seqs l) = (l.map (toffoliCountX m)).sum
  | [] => rfl
  | g :: gs => by
      show toffoliCountX m g + toffoliCountX m (seqs gs) = _
      rw [toffoliCountX_seqs m gs]; simp

theorem measCount_seqs : ∀ l : List MLowGateX, measCount (seqs l) = (l.map measCount).sum
  | [] => rfl
  | g :: gs => by
      show measCount g + measCount (seqs gs) = _
      rw [measCount_seqs gs]; simp

theorem rotationAnglesX_seqs :
    ∀ l : List MLowGateX, rotationAnglesX (seqs l) = (l.map rotationAnglesX).sum
  | [] => rfl
  | g :: gs => by
      show rotationAnglesX g + rotationAnglesX (seqs gs) = _
      rw [rotationAnglesX_seqs gs]; simp

private theorem sum_map_range_const (k : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i = k) :
    ∀ n, ((List.range n).map f).sum = n * k
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_map_range_const k f h n]
      simp [h n, Nat.succ_mul]

private theorem sum_map_range_zero (f : ℕ → Multiset ℚ) (h : ∀ i, f i = 0) :
    ∀ n, ((List.range n).map f).sum = 0
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, sum_map_range_zero f h n]
      simp [h n]

/-! ## Live-set stability

Every part of this construction runs inside the live set it is entered with: it allocates
nothing, it leaves the live set alone, its peak is that live set, its forward walk is well
formed and it is in the `ShapedX` fragment. -/

/-- A part that runs entirely inside `L`. -/
structure Stable (nm : NegationMethod) (L : Finset ℕ) (g : MLowGateX) : Prop where
  live : afterX g L = L
  peak : peakX nm g L = L.card
  wf : wfX g L
  shaped : ShapedX g

variable {nm : NegationMethod} {L : Finset ℕ}

theorem stable_seq {a b : MLowGateX} (ha : Stable nm L a) (hb : Stable nm L b) :
    Stable nm L (.seq a b) where
  live := by show afterX b (afterX a L) = L; rw [ha.live, hb.live]
  peak := by
    show max (peakX nm a L) (peakX nm b (afterX a L)) = L.card
    rw [ha.live, ha.peak, hb.peak, max_self]
  wf := ⟨ha.wf, by show wfX b (afterX a L); rw [ha.live]; exact hb.wf⟩
  shaped := ⟨ha.shaped, hb.shaped⟩

theorem stable_id : Stable nm L (.unitary .id) where
  live := rfl
  peak := rfl
  wf := trivial
  shaped := trivial

theorem stable_seqs : ∀ l : List MLowGateX, (∀ g ∈ l, Stable nm L g) → Stable nm L (seqs l)
  | [], _ => stable_id
  | g :: gs, h =>
      stable_seq (h g (by simp)) (stable_seqs gs (fun x hx => h x (by simp [hx])))

theorem stable_unitary (ops : List QOp) (h : wiresOf ops ⊆ L) :
    Stable nm L (.unitary (toLow ops)) where
  live := after_toLow_of_subset ops L h
  peak := peakQubitsFor_toLow_of_subset nm ops L h
  wf := wellFormed_toLow ops L h
  shaped := trivial

/-- Every wire of a list lies in `L`, wire by wire. -/
theorem wiresOf_subset (ops : List QOp) (W : Finset ℕ)
    (h : ∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ W) : wiresOf ops ⊆ W := by
  intro p hp
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hp
  obtain ⟨o, ho, hq⟩ := hp
  exact h o ho p hq

theorem stable_H {q : ℕ} (hq : q ∈ L) : Stable nm L (.unitary (LowGate.H q)) where
  live := by
    show QubitCount.after (LowGate.H q) true L = L
    simp [QubitCount.after, LowGate.usedQubits, Finset.union_eq_left.mpr
      (Finset.singleton_subset_iff.mpr hq)]
  peak := by
    show LowGate.peakQubitsFor nm (LowGate.H q) L = L.card
    simp [LowGate.peakQubitsFor, QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor,
      LowGate.resources, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hq)]
  wf := by
    show LowGate.usedQubits (LowGate.H q) ⊆ L
    simpa [LowGate.usedQubits] using Finset.singleton_subset_iff.mpr hq
  shaped := trivial

theorem stable_measureReset {q : ℕ} (hq : q ∈ L) : Stable nm L (.measureReset q) where
  live := by show insert q L = L; exact Finset.insert_eq_self.mpr hq
  peak := by
    show MLowGate.peakQubitsFor nm (.measureReset q) L = L.card
    simp [MLowGate.peakQubitsFor, MLowGate.peak, Finset.insert_eq_self.mpr hq]
  wf := trivial
  shaped := trivial

/-- A Clifford circuit whose wires are live is well formed from that live set, in either
direction of the walk. -/
theorem wellFormed_of_cliffordLow : ∀ {g : LowGate}, CliffordLow g →
    ∀ (d : Bool) (L : Finset ℕ), LowGate.usedQubits g ⊆ L → QubitCount.WellFormed g d L := by
  intro g
  induction g with
  | id => intro _ _ _ _; trivial
  | seq a b iha ihb =>
    intro h d L hs
    rw [LowGate.usedQubits, Finset.union_subset_iff] at hs
    cases d
    · refine ⟨ihb h.2 false L hs.2, ?_⟩
      rw [after_of_cliffordLow h.2]
      exact iha h.1 false _ (hs.1.trans Finset.subset_union_left)
    · refine ⟨iha h.1 true L hs.1, ?_⟩
      rw [after_of_cliffordLow h.1]
      exact ihb h.2 true _ (hs.2.trans Finset.subset_union_left)
  | adj a ih => intro h d L hs; exact ih h (!d) L hs
  | H => intro _ _ _ hs; exact hs
  | X => intro _ _ _ hs; exact hs
  | CNOT => intro _ _ _ hs; exact hs
  | Phase => intro _ _ _ hs; exact hs
  | _ => intro h; exact absurd h id

/-- A record-conditioned Clifford correction inside the live set is stable. -/
theorem stable_ffLow {f : Record → LowGate} (hC : RecordClifford f)
    (hw : LowGate.usedQubits (f [true]) ⊆ L) : Stable nm L (.ffLow f) where
  live := by
    show QubitCount.after (f [true]) true L = L
    rw [after_of_cliffordLow (hC [true]).1, Finset.union_eq_left.mpr hw]
  peak := by
    show LowGate.peakQubitsFor nm (f [true]) L = L.card
    unfold LowGate.peakQubitsFor
    rw [peak_of_cliffordLow nm (hC [true]).1, Finset.union_eq_left.mpr hw]
  wf := wellFormed_of_cliffordLow (hC [true]).1 true L hw
  shaped := Or.inr hC

/-! ## Clifford phase corrections with a record-independent footprint -/

/-- `CZ` if `b`, the identity otherwise, on the SAME two wires either way: the unselected
line runs `CNOT` twice. -/
def czIf (b : Bool) (c t : ℕ) : LowGate :=
  .seq (.H t) (.seq (.CNOT c t) (.seq (if b then .id else .CNOT c t) (.H t)))

theorem cliffordLow_czIf (b : Bool) (c t : ℕ) : CliffordLow (czIf b c t) := by
  cases b <;> exact ⟨trivial, trivial, trivial, trivial⟩

theorem rotationAngles_czIf (b : Bool) (c t : ℕ) : rotationAngles (czIf b c t) = 0 := by
  cases b <;> simp [czIf, rotationAngles]

/-- **The footprint of one correction is its two wires, selected or not.** -/
theorem usedQubits_czIf_eq (b : Bool) (c t : ℕ) :
    LowGate.usedQubits (czIf b c t) = ({c, t} : Finset ℕ) := by
  cases b <;> { ext x; simp [czIf, LowGate.usedQubits] }

theorem usedQubits_czIf (b : Bool) (c t : ℕ) :
    LowGate.usedQubits (czIf b c t) = LowGate.usedQubits (czIf true c t) := by
  rw [usedQubits_czIf_eq, usedQubits_czIf_eq]

/-- The fan of corrections over the one-hot lines `0, …, n - 1`. -/
def czFan (sel : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) : ℕ → LowGate
  | 0 => .id
  | n + 1 => .seq (czFan sel c w n) (czIf (sel n) c (w n))

theorem cliffordLow_czFan (sel : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) :
    ∀ n, CliffordLow (czFan sel c w n)
  | 0 => trivial
  | n + 1 => ⟨cliffordLow_czFan sel c w n, cliffordLow_czIf _ _ _⟩

theorem rotationAngles_czFan (sel : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) :
    ∀ n, rotationAngles (czFan sel c w n) = 0
  | 0 => rfl
  | n + 1 => by
      show rotationAngles (czFan sel c w n) + rotationAngles (czIf (sel n) c (w n)) = 0
      rw [rotationAngles_czFan sel c w n, rotationAngles_czIf]; simp

theorem toffoli_czFan (M : LowGateResourceModel) (sel : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    (LowGate.resources M (czFan sel c w n)).toffoli = 0 :=
  toffoli_of_cliffordLow M (cliffordLow_czFan sel c w n)

/-- **The footprint of the fan does not depend on the record.** -/
theorem usedQubits_czFan (sel sel' : ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) :
    ∀ n, LowGate.usedQubits (czFan sel c w n) = LowGate.usedQubits (czFan sel' c w n)
  | 0 => rfl
  | n + 1 => by
      show LowGate.usedQubits (czFan sel c w n) ∪ LowGate.usedQubits (czIf (sel n) c (w n)) =
        LowGate.usedQubits (czFan sel' c w n) ∪ LowGate.usedQubits (czIf (sel' n) c (w n))
      rw [usedQubits_czFan sel sel' c w n, usedQubits_czIf (sel n), usedQubits_czIf (sel' n)]

theorem usedQubits_czFan_subset {sel : ℕ → Bool} {c : ℕ} {w : ℕ → ℕ} (hc : c ∈ L) :
    ∀ n, (∀ i, i < n → w i ∈ L) → LowGate.usedQubits (czFan sel c w n) ⊆ L
  | 0, _ => by simp [czFan, LowGate.usedQubits]
  | n + 1, h => by
      have hn : w n ∈ L := h n (Nat.lt_succ_self n)
      refine Finset.union_subset (usedQubits_czFan_subset hc n (fun i hi => h i (by omega))) ?_
      rw [usedQubits_czIf_eq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption

/-! ## The X-basis measurement of the payload -/

/-- `H` and a measure-and-reset on every payload wire. -/
def measX : List ℕ → MLowGateX
  | [] => .unitary .id
  | t :: ts => .seq (.seq (.unitary (.H t)) (.measureReset t)) (measX ts)

theorem toffoliCountX_measX (m : NegationMethod) : ∀ tgt : List ℕ,
    toffoliCountX m (measX tgt) = 0
  | [] => rfl
  | t :: ts => by
      show toffoliCountX m (.unitary (LowGate.H t)) + toffoliCountX m (.measureReset t) +
        toffoliCountX m (measX ts) = 0
      rw [toffoliCountX_measX m ts]; rfl

theorem measCount_measX : ∀ tgt : List ℕ, measCount (measX tgt) = tgt.length
  | [] => rfl
  | t :: ts => by
      show measCount (.unitary (LowGate.H t)) + measCount (.measureReset t) +
        measCount (measX ts) = _
      rw [measCount_measX ts]
      show 0 + 1 + ts.length = ts.length + 1
      omega

theorem rotationAnglesX_measX : ∀ tgt : List ℕ, rotationAnglesX (measX tgt) = 0
  | [] => rfl
  | t :: ts => by
      show rotationAnglesX (.unitary (LowGate.H t)) + rotationAnglesX (.measureReset t) +
        rotationAnglesX (measX ts) = 0
      rw [rotationAnglesX_measX ts]
      simp [rotationAnglesX, rotationAngles]

theorem stable_measX : ∀ tgt : List ℕ, (∀ q ∈ tgt, q ∈ L) → Stable nm L (measX tgt)
  | [], _ => stable_id
  | t :: ts, h =>
      stable_seq (stable_seq (stable_H (h t (by simp))) (stable_measureReset (h t (by simp))))
        (stable_measX ts (fun q hq => h q (by simp [hq])))

/-! ## The one-hot register of the high half -/

/-- One level of the one-hot split: every line `i` is split by one AND into its `bit = 1`
child at index `n + i`, and becomes its `bit = 0` child for free. -/
def splitLevel (x : ℕ) (w : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range n).flatMap (fun i => [QOp.tof (w i) x (w (n + i)), QOp.cnot (w (n + i)) (w i)])

/-- The levels below the first. -/
def oneHotOps (w : ℕ → ℕ) : List ℕ → ℕ → List QOp
  | [], _ => []
  | x :: rest, n => splitLevel x w n ++ oneHotOps w rest (2 * n)

/-- The one-hot register of the address bits `bits`, the FIRST of them the least significant
bit of the line index. The first split is two Clifford copies of that bit, so it costs no AND:
the register costs `2 ^ |bits| - 2` ANDs in all. -/
def oneHot (w : ℕ → ℕ) : List ℕ → List QOp
  | [] => [QOp.x (w 0)]
  | x :: rest => [QOp.x (w 0), QOp.cnot x (w 1), QOp.cnot (w 1) (w 0)] ++ oneHotOps w rest 2

private theorem countP_flatMap_range (p : QOp → Bool) (g : ℕ → List QOp) (k : ℕ)
    (h : ∀ i, (g i).countP p = k) : ∀ n, ((List.range n).flatMap g).countP p = n * k
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.countP_append,
        countP_flatMap_range p g k h n]
      simp [h n, Nat.succ_mul]

theorem tof_splitLevel (x : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    (splitLevel x w n).countP QOp.isTof = n :=
  (countP_flatMap_range _ _ 1 (fun _ => rfl) n).trans (by omega)

theorem tof_oneHotOps (w : ℕ → ℕ) : ∀ (bits : List ℕ) (n : ℕ),
    (oneHotOps w bits n).countP QOp.isTof = n * (2 ^ bits.length - 1)
  | [], n => by simp [oneHotOps]
  | x :: rest, n => by
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      obtain ⟨P, hP⟩ : ∃ P, 2 ^ rest.length = P + 1 := ⟨2 ^ rest.length - 1, by omega⟩
      rw [oneHotOps, List.countP_append, tof_splitLevel, tof_oneHotOps w rest (2 * n)]
      simp only [List.length_cons, pow_succ, hP]
      rw [show P + 1 - 1 = P from by omega, show (P + 1) * 2 - 1 = 2 * P + 1 from by omega]
      ring

/-- **Exact AND count of the one-hot register**: `2 ^ k - 2` over `k` bits. -/
theorem tof_oneHot (w : ℕ → ℕ) : ∀ bits : List ℕ,
    (oneHot w bits).countP QOp.isTof = 2 ^ bits.length - 2
  | [] => rfl
  | x :: rest => by
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      rw [oneHot, List.countP_append, tof_oneHotOps w rest 2]
      have hhd : [QOp.x (w 0), QOp.cnot x (w 1), QOp.cnot (w 1) (w 0)].countP QOp.isTof = 0 := rfl
      rw [hhd, List.length_cons, pow_succ]
      omega

/-! ### The measured uncompute of the one-hot register -/

/-- The measured inverse of one level: each AND is undone by `H`, a measure-and-reset and a
`CZ` on its two controls iff the outcome is `1` (arXiv:1709.06648, Fig. 3). -/
def unSplitLevelX (x : ℕ) (w : ℕ → ℕ) (n : ℕ) : MLowGateX :=
  seqs ((List.range n).map (fun i =>
    .seq (.unitary (toLow [QOp.cnot (w (n + i)) (w i)])) (Lookup.unAnd (w i) x (w (n + i)))))

def unOneHotOpsX (w : ℕ → ℕ) : List ℕ → ℕ → MLowGateX
  | [], _ => .unitary .id
  | x :: rest, n => .seq (unOneHotOpsX w rest (2 * n)) (unSplitLevelX x w n)

/-- The measured uncompute of the one-hot register: no AND at all, one measurement per AND the
build spent. -/
def unOneHotX (w : ℕ → ℕ) : List ℕ → MLowGateX
  | [] => .unitary (toLow [QOp.x (w 0)])
  | x :: rest => .seq (unOneHotOpsX w rest 2)
      (.unitary (toLow [QOp.cnot (w 1) (w 0), QOp.cnot x (w 1), QOp.x (w 0)]))

theorem toffoliCountX_unSplitLevelX (m : NegationMethod) (x : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    toffoliCountX m (unSplitLevelX x w n) = 0 := by
  rw [unSplitLevelX, toffoliCountX_seqs, List.map_map]
  refine (sum_map_range_const 0 _ (fun i => ?_) n).trans (by omega)
  show toffoliCountX m (.unitary (toLow [QOp.cnot (w (n + i)) (w i)])) +
    toffoliCountX m (Lookup.unAnd (w i) x (w (n + i))) = 0
  rw [Lookup.toffoliCountX_unAnd, Lookup.toffoliCountX_unitary, toffoliCount_toLow]
  rfl

theorem measCount_unSplitLevelX (x : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    measCount (unSplitLevelX x w n) = n := by
  rw [unSplitLevelX, measCount_seqs, List.map_map]
  refine (sum_map_range_const 1 _ (fun i => ?_) n).trans (by omega)
  show measCount (.unitary (toLow [QOp.cnot (w (n + i)) (w i)])) +
    measCount (Lookup.unAnd (w i) x (w (n + i))) = 1
  rw [Lookup.measCount_unAnd]
  rfl

theorem rotationAnglesX_unSplitLevelX (x : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    rotationAnglesX (unSplitLevelX x w n) = 0 := by
  rw [unSplitLevelX, rotationAnglesX_seqs, List.map_map]
  refine sum_map_range_zero _ (fun i => ?_) n
  show rotationAnglesX (.unitary (toLow [QOp.cnot (w (n + i)) (w i)])) +
    rotationAnglesX (Lookup.unAnd (w i) x (w (n + i))) = 0
  rw [Lookup.rotationAnglesX_unAnd]
  show rotationAngles (toLow [QOp.cnot (w (n + i)) (w i)]) + 0 = 0
  rw [rotationAngles_toLow]; simp

theorem toffoliCountX_unOneHotOpsX (m : NegationMethod) (w : ℕ → ℕ) :
    ∀ (bits : List ℕ) (n : ℕ), toffoliCountX m (unOneHotOpsX w bits n) = 0
  | [], _ => rfl
  | x :: rest, n => by
      show toffoliCountX m (unOneHotOpsX w rest (2 * n)) +
        toffoliCountX m (unSplitLevelX x w n) = 0
      rw [toffoliCountX_unOneHotOpsX m w rest (2 * n), toffoliCountX_unSplitLevelX]

theorem measCount_unOneHotOpsX (w : ℕ → ℕ) : ∀ (bits : List ℕ) (n : ℕ),
    measCount (unOneHotOpsX w bits n) = n * (2 ^ bits.length - 1)
  | [], n => by simp [unOneHotOpsX, measCount]
  | x :: rest, n => by
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      obtain ⟨P, hP⟩ : ∃ P, 2 ^ rest.length = P + 1 := ⟨2 ^ rest.length - 1, by omega⟩
      show measCount (unOneHotOpsX w rest (2 * n)) + measCount (unSplitLevelX x w n) = _
      rw [measCount_unOneHotOpsX w rest (2 * n), measCount_unSplitLevelX]
      simp only [List.length_cons, pow_succ, hP]
      rw [show P + 1 - 1 = P from by omega, show (P + 1) * 2 - 1 = 2 * P + 1 from by omega]
      ring

theorem rotationAnglesX_unOneHotOpsX (w : ℕ → ℕ) : ∀ (bits : List ℕ) (n : ℕ),
    rotationAnglesX (unOneHotOpsX w bits n) = 0
  | [], _ => rfl
  | x :: rest, n => by
      show rotationAnglesX (unOneHotOpsX w rest (2 * n)) +
        rotationAnglesX (unSplitLevelX x w n) = 0
      rw [rotationAnglesX_unOneHotOpsX w rest (2 * n), rotationAnglesX_unSplitLevelX]; simp

theorem toffoliCountX_unOneHotX (m : NegationMethod) (w : ℕ → ℕ) : ∀ bits : List ℕ,
    toffoliCountX m (unOneHotX w bits) = 0
  | [] => by
      show toffoliCount m (.unitary (toLow [QOp.x (w 0)])) = 0
      rw [toffoliCount_toLow]; rfl
  | x :: rest => by
      show toffoliCountX m (unOneHotOpsX w rest 2) +
        toffoliCountX m (.unitary (toLow [QOp.cnot (w 1) (w 0), QOp.cnot x (w 1),
          QOp.x (w 0)])) = 0
      rw [toffoliCountX_unOneHotOpsX, Lookup.toffoliCountX_unitary, toffoliCount_toLow]
      rfl

/-- **Exact measurement count of the measured uncompute**: one per AND the build spent. -/
theorem measCount_unOneHotX (w : ℕ → ℕ) : ∀ bits : List ℕ,
    measCount (unOneHotX w bits) = 2 ^ bits.length - 2
  | [] => rfl
  | x :: rest => by
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      show measCount (unOneHotOpsX w rest 2) +
        measCount (.unitary (toLow [QOp.cnot (w 1) (w 0), QOp.cnot x (w 1), QOp.x (w 0)])) = _
      rw [measCount_unOneHotOpsX]
      simp only [List.length_cons, pow_succ, measCount]
      omega

theorem rotationAnglesX_unOneHotX (w : ℕ → ℕ) : ∀ bits : List ℕ,
    rotationAnglesX (unOneHotX w bits) = 0
  | [] => by
      show rotationAngles (toLow [QOp.x (w 0)]) = 0
      exact rotationAngles_toLow _
  | x :: rest => by
      show rotationAnglesX (unOneHotOpsX w rest 2) +
        rotationAnglesX (.unitary (toLow [QOp.cnot (w 1) (w 0), QOp.cnot x (w 1),
          QOp.x (w 0)])) = 0
      rw [rotationAnglesX_unOneHotOpsX]
      show 0 + rotationAngles (toLow _) = 0
      rw [rotationAngles_toLow]; simp

/-! ### Stability of `oneHot` and `unOneHotX` -/

theorem wiresOf_splitLevel_subset {x : ℕ} {w : ℕ → ℕ} {n : ℕ} (hx : x ∈ L)
    (hw : ∀ i < 2 * n, w i ∈ L) : wiresOf (splitLevel x w n) ⊆ L := by
  refine wiresOf_subset _ L ?_
  intro o ho q hq
  simp only [splitLevel, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at ho
  obtain ⟨i, hi, rfl | rfl⟩ := ho
  · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hw i (by omega)
    · exact hx
    · exact hw (n + i) (by omega)
  · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hw (n + i) (by omega)
    · exact hw i (by omega)

theorem wiresOf_oneHotOps_subset (w : ℕ → ℕ) :
    ∀ (bits : List ℕ) (n : ℕ), (∀ x ∈ bits, x ∈ L) →
      (∀ i < n * 2 ^ bits.length, w i ∈ L) → wiresOf (oneHotOps w bits n) ⊆ L
  | [], _, _, _ => by simp [oneHotOps, wiresOf]
  | x :: rest, n, hb, hw => by
      have hx : x ∈ L := hb x (by simp)
      have hrest : ∀ y ∈ rest, y ∈ L := fun y hy => hb y (by simp [hy])
      have hw1 : ∀ i < 2 * n, w i ∈ L := by
        intro i hi
        have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
        exact hw i (by simp only [List.length_cons, pow_succ]; nlinarith)
      have hw2 : ∀ i < 2 * n * 2 ^ rest.length, w i ∈ L := by
        intro i hi
        exact hw i (by simp only [List.length_cons, pow_succ] at hi ⊢; linarith)
      intro q hq
      simp only [oneHotOps, wiresOf, List.flatMap_append, List.toFinset_append,
        Finset.mem_union] at hq
      rcases hq with hq | hq
      · exact wiresOf_splitLevel_subset hx hw1 hq
      · exact wiresOf_oneHotOps_subset w rest (2 * n) hrest hw2 hq

theorem wiresOf_oneHot_subset (w : ℕ → ℕ) (bits : List ℕ)
    (hb : ∀ x ∈ bits, x ∈ L) (hw : ∀ i < 2 ^ bits.length, w i ∈ L) :
    wiresOf (oneHot w bits) ⊆ L := by
  cases bits with
  | nil =>
      refine wiresOf_subset _ L ?_
      intro o ho q hq
      simp only [oneHot, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hw 0 (by simp)
  | cons x rest =>
      have hx : x ∈ L := hb x (by simp)
      have hrest : ∀ y ∈ rest, y ∈ L := fun y hy => hb y (by simp [hy])
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have hw0 : w 0 ∈ L := hw 0 (by simp [pow_succ])
      have hw1 : w 1 ∈ L := hw 1 (by simp [pow_succ]; omega)
      have hw2 : ∀ i < 2 * 2 ^ rest.length, w i ∈ L := by
        intro i hi
        exact hw i (by simp only [List.length_cons, pow_succ]; linarith)
      intro q hq
      simp only [oneHot, wiresOf, List.flatMap_append, List.toFinset_append,
        Finset.mem_union] at hq
      rcases hq with hq | hq
      · refine wiresOf_subset _ L ?_ hq
        intro o ho p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp; exact hw0
        · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hx
          · exact hw1
        · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hw1
          · exact hw0
      · exact wiresOf_oneHotOps_subset w rest 2 hrest hw2 hq

theorem stable_oneHot (w : ℕ → ℕ) (bits : List ℕ)
    (hb : ∀ x ∈ bits, x ∈ L) (hw : ∀ i < 2 ^ bits.length, w i ∈ L) :
    Stable nm L (.unitary (toLow (oneHot w bits))) :=
  stable_unitary _ (wiresOf_oneHot_subset w bits hb hw)

theorem stable_condOnLast_czLow {c x : ℕ} (hc : c ∈ L) (hx : x ∈ L) :
    Stable nm L (condOnLast (Lookup.czLow c x)) where
  live := by rw [afterX_condOnLast]; exact Lookup.after_czLow hc hx
  peak := by rw [peakX_condOnLast]; exact Lookup.peak_czLow nm hc hx
  wf := Lookup.wf_czLow hc hx
  shaped := shapedX_condOnLast _

theorem stable_unAnd {c x m : ℕ} (hc : c ∈ L) (hx : x ∈ L) (hm : m ∈ L) :
    Stable nm L (Lookup.unAnd c x m) :=
  stable_seq (stable_H hm) (stable_seq (stable_measureReset hm) (stable_condOnLast_czLow hc hx))

theorem stable_unSplitLevelX {x : ℕ} {w : ℕ → ℕ} {n : ℕ} (hx : x ∈ L)
    (hw : ∀ i < 2 * n, w i ∈ L) : Stable nm L (unSplitLevelX x w n) := by
  refine stable_seqs _ ?_
  intro g hg
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  have hi1 : w i ∈ L := hw i (by omega)
  have hi2 : w (n + i) ∈ L := hw (n + i) (by omega)
  refine stable_seq (stable_unitary _ (wiresOf_subset _ L ?_)) (stable_unAnd hi1 hx hi2)
  intro o ho q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem stable_unOneHotOpsX (w : ℕ → ℕ) :
    ∀ (bits : List ℕ) (n : ℕ), (∀ x ∈ bits, x ∈ L) →
      (∀ i < n * 2 ^ bits.length, w i ∈ L) → Stable nm L (unOneHotOpsX w bits n)
  | [], _, _, _ => stable_id
  | x :: rest, n, hb, hw => by
      have hx : x ∈ L := hb x (by simp)
      have hrest : ∀ y ∈ rest, y ∈ L := fun y hy => hb y (by simp [hy])
      have hw1 : ∀ i < 2 * n, w i ∈ L := by
        intro i hi
        have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
        exact hw i (by simp only [List.length_cons, pow_succ]; nlinarith)
      have hw2 : ∀ i < 2 * n * 2 ^ rest.length, w i ∈ L := by
        intro i hi
        exact hw i (by simp only [List.length_cons, pow_succ] at hi ⊢; linarith)
      exact stable_seq (stable_unOneHotOpsX w rest (2 * n) hrest hw2)
        (stable_unSplitLevelX hx hw1)

theorem stable_unOneHotX (w : ℕ → ℕ) (bits : List ℕ)
    (hb : ∀ x ∈ bits, x ∈ L) (hw : ∀ i < 2 ^ bits.length, w i ∈ L) :
    Stable nm L (unOneHotX w bits) := by
  cases bits with
  | nil =>
      refine stable_unitary _ (wiresOf_subset _ L ?_)
      intro o ho q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hw 0 (by simp)
  | cons x rest =>
      have hx : x ∈ L := hb x (by simp)
      have hrest : ∀ y ∈ rest, y ∈ L := fun y hy => hb y (by simp [hy])
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have hw0 : w 0 ∈ L := hw 0 (by simp [pow_succ])
      have hw1 : w 1 ∈ L := hw 1 (by simp [pow_succ]; omega)
      have hw2 : ∀ i < 2 * 2 ^ rest.length, w i ∈ L := by
        intro i hi
        exact hw i (by simp only [List.length_cons, pow_succ]; linarith)
      refine stable_seq (stable_unOneHotOpsX w rest 2 hrest hw2)
        (stable_unitary _ (wiresOf_subset _ L ?_))
      intro o ho q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hw1
        · exact hw0
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hx
        · exact hw1
      · simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq; exact hw0

/-! ## The low-half unary iteration with record-conditioned phase fixups (`condOnRecord`) -/

/-- One leaf of the low-half unary iteration: a record-conditioned Clifford fan (`condOnRecord`)
applying `czFan` from the leaf control `c` to the `n` one-hot lines. -/
def fixLeaf (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) (n base : ℕ) :
    MLowGateX :=
  condOnRecord k (fun t => czFan (sel t base) c w n)

theorem recordClifford_fixLeaf (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (c : ℕ)
    (w : ℕ → ℕ) (n base : ℕ) :
    RecordClifford (fun r => czFan (sel (lastK k r) base) c w n) := by
  intro r
  exact ⟨cliffordLow_czFan _ c w n, (usedQubits_czFan _ _ c w n).subset⟩

@[simp] theorem toffoliCountX_fixLeaf (m : NegationMethod) (k : ℕ)
    (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (c : ℕ) (w : ℕ → ℕ) (n base : ℕ) :
    toffoliCountX m (fixLeaf k sel c w n base) = 0 :=
  toffoli_czFan _ _ c w n

@[simp] theorem measCount_fixLeaf (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (c : ℕ)
    (w : ℕ → ℕ) (n base : ℕ) :
    measCount (fixLeaf k sel c w n base) = 0 := rfl

@[simp] theorem rotationAnglesX_fixLeaf (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (c : ℕ)
    (w : ℕ → ℕ) (n base : ℕ) :
    rotationAnglesX (fixLeaf k sel c w n base) = 0 :=
  rotationAngles_czFan _ c w n

theorem stable_fixLeaf (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) {c : ℕ} {w : ℕ → ℕ}
    (n base : ℕ) (hc : c ∈ L) (hw : ∀ i < n, w i ∈ L) :
    Stable nm L (fixLeaf k sel c w n base) :=
  stable_ffLow (recordClifford_fixLeaf k sel c w n base)
    (usedQubits_czFan_subset hc n (fun i hi => hw i hi))

/-- One node of the low-half phase-fixup unary iteration. -/
def fixNodeX (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ) :
    List ℕ → List ℕ → ℕ → ℕ → MLowGateX
  | [], _, base, c => fixLeaf k sel c w n base
  | _ :: _, [], _, _ => .unitary .id
  | x :: rest, m :: anc, base, c =>
      .seq (.unitary (toLow [QOp.x x, QOp.tof c x m, QOp.x x]))
        (.seq (fixNodeX k sel w n rest anc base m)
          (.seq (.unitary (toLow [QOp.cnot c m]))
            (.seq (fixNodeX k sel w n rest anc (base + 2 ^ rest.length) m)
              (Lookup.unAnd c x m))))

/-- The low-half phase-fixup unary iteration (`2 ^ |lo| - 2` ANDs, all uncomputed by measurement). -/
def fixOps (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ) :
    List ℕ → List ℕ → MLowGateX
  | [], _ => .unitary .id
  | x :: rest, anc =>
      .seq (.unitary (toLow [QOp.x x]))
        (.seq (fixNodeX k sel w n rest anc 0 x)
          (.seq (.unitary (toLow [QOp.x x]))
            (fixNodeX k sel w n rest anc (2 ^ rest.length) x)))

theorem fixNodeX_toffoli (m : NegationMethod) (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool)
    (w : ℕ → ℕ) (n : ℕ) :
    ∀ (addr anc : List ℕ) (base c : ℕ),
      addr.length ≤ anc.length →
      toffoliCountX m (fixNodeX k sel w n addr anc base c) = 2 ^ addr.length - 1
  | [], _, base, c, _ => by simp [fixNodeX]
  | _ :: _, [], _, _, h => by simp at h
  | x :: rest, q :: anc, base, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := fixNodeX_toffoli m k sel w n rest anc base q hle
      have h2 := fixNodeX_toffoli m k sel w n rest anc (base + 2 ^ rest.length) q hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have ha : toffoliCountX m (.unitary (toLow [QOp.x x, QOp.tof c x q, QOp.x x])) = 1 := by
        rw [Lookup.toffoliCountX_unitary, toffoliCount_toLow]; rfl
      have hb : toffoliCountX m (.unitary (toLow [QOp.cnot c q])) = 0 := by
        rw [Lookup.toffoliCountX_unitary, toffoliCount_toLow]; rfl
      rw [fixNodeX, Lookup.toffoliCountX_seq, Lookup.toffoliCountX_seq,
        Lookup.toffoliCountX_seq, Lookup.toffoliCountX_seq,
        ha, hb, h1, h2, Lookup.toffoliCountX_unAnd]
      simp only [List.length_cons]
      omega

theorem fixOps_toffoli (m : NegationMethod) (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool)
    (w : ℕ → ℕ) (n : ℕ) (lo anc : List ℕ) (h : lo.length ≤ anc.length + 1) :
    toffoliCountX m (fixOps k sel w n lo anc) = 2 ^ lo.length - 2 := by
  cases lo with
  | nil => rfl
  | cons x rest =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := fixNodeX_toffoli m k sel w n rest anc 0 x hle
      have h2 := fixNodeX_toffoli m k sel w n rest anc (2 ^ rest.length) x hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      have ha0 : toffoliCountX m (.unitary (toLow [QOp.x x])) = 0 := by
        rw [Lookup.toffoliCountX_unitary, toffoliCount_toLow]; rfl
      rw [fixOps, Lookup.toffoliCountX_seq, Lookup.toffoliCountX_seq,
        Lookup.toffoliCountX_seq, ha0, h1, h2]
      simp only [List.length_cons]
      omega

theorem fixNodeX_meas (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ) :
    ∀ (addr anc : List ℕ) (base c : ℕ),
      addr.length ≤ anc.length →
      measCount (fixNodeX k sel w n addr anc base c) = 2 ^ addr.length - 1
  | [], _, _, _, _ => by simp [fixNodeX]
  | _ :: _, [], _, _, h => by simp at h
  | x :: rest, q :: anc, base, c, h => by
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := fixNodeX_meas k sel w n rest anc base q hle
      have h2 := fixNodeX_meas k sel w n rest anc (base + 2 ^ rest.length) q hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      show measCount _ + (measCount _ + (measCount _ + (measCount _ + measCount _))) = _
      rw [h1, h2, Lookup.measCount_unAnd]
      simp only [List.length_cons, measCount]
      omega

theorem fixOps_meas (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ)
    (lo anc : List ℕ) (h : lo.length ≤ anc.length + 1) :
    measCount (fixOps k sel w n lo anc) = 2 ^ lo.length - 2 := by
  cases lo with
  | nil => rfl
  | cons x rest =>
      have hle : rest.length ≤ anc.length := by simpa using h
      have h1 := fixNodeX_meas k sel w n rest anc 0 x hle
      have h2 := fixNodeX_meas k sel w n rest anc (2 ^ rest.length) x hle
      have hp : 2 ^ (rest.length + 1) = 2 ^ rest.length + 2 ^ rest.length := by
        rw [pow_succ]; omega
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      show measCount _ + (measCount _ + (measCount _ + measCount _)) = _
      rw [h1, h2]
      simp only [List.length_cons, measCount]
      omega

theorem fixNodeX_rotations (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ) :
    ∀ (addr anc : List ℕ) (base c : ℕ),
      rotationAnglesX (fixNodeX k sel w n addr anc base c) = 0
  | [], _, base, c => rotationAnglesX_fixLeaf k sel c w n base
  | _ :: _, [], _, _ => rfl
  | x :: rest, q :: anc, base, c => by
      show rotationAnglesX _ + (rotationAnglesX _ + (rotationAnglesX _ +
        (rotationAnglesX _ + rotationAnglesX _))) = 0
      rw [fixNodeX_rotations k sel w n rest anc base q,
        fixNodeX_rotations k sel w n rest anc (base + 2 ^ rest.length) q,
        Lookup.rotationAnglesX_unAnd]
      show rotationAngles (toLow [QOp.x x, QOp.tof c x q, QOp.x x]) +
        (0 + (rotationAngles (toLow [QOp.cnot c q]) + (0 + 0))) = 0
      rw [rotationAngles_toLow, rotationAngles_toLow]; rfl

theorem fixOps_rotations (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ) :
    ∀ (lo anc : List ℕ), rotationAnglesX (fixOps k sel w n lo anc) = 0
  | [], _ => rfl
  | x :: rest, anc => by
      show rotationAnglesX _ + (rotationAnglesX _ + (rotationAnglesX _ + rotationAnglesX _)) = 0
      rw [fixNodeX_rotations k sel w n rest anc 0 x,
        fixNodeX_rotations k sel w n rest anc (2 ^ rest.length) x]
      show rotationAngles (toLow [QOp.x x]) + (0 + (rotationAngles (toLow [QOp.x x]) + 0)) = 0
      rw [rotationAngles_toLow]; rfl

theorem stable_fixNodeX (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ)
    (hw : ∀ i < n, w i ∈ L) :
    ∀ (addr anc : List ℕ) (base c : ℕ),
      c ∈ L → (∀ q ∈ addr, q ∈ L) → (∀ q ∈ anc, q ∈ L) →
      Stable nm L (fixNodeX k sel w n addr anc base c)
  | [], _, base, c, hc, _, _ => stable_fixLeaf k sel n base hc hw
  | _ :: _, [], _, _, _, _, _ => stable_id
  | x :: rest, q :: anc, base, c, hc, hA, hN => by
      have hx : x ∈ L := hA x (by simp)
      have hq : q ∈ L := hN q (by simp)
      have hA' : ∀ p ∈ rest, p ∈ L := fun p hp => hA p (by simp [hp])
      have hN' : ∀ p ∈ anc, p ∈ L := fun p hp => hN p (by simp [hp])
      have hhead : Stable nm L (.unitary (toLow [QOp.x x, QOp.tof c x q, QOp.x x])) := by
        refine stable_unitary _ (wiresOf_subset _ L ?_)
        intro o ho p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;>
          simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
          rcases hp with rfl | rfl | rfl <;> assumption
      have hmid : Stable nm L (.unitary (toLow [QOp.cnot c q])) := by
        refine stable_unitary _ (wiresOf_subset _ L ?_)
        intro o ho p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho
        simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
      exact stable_seq hhead
        (stable_seq (stable_fixNodeX k sel w n hw rest anc base q hq hA' hN')
          (stable_seq hmid
            (stable_seq (stable_fixNodeX k sel w n hw rest anc (base + 2 ^ rest.length) q hq hA' hN')
              (stable_unAnd hc hx hq))))

theorem stable_fixOps (k : ℕ) (sel : (Fin k → Bool) → ℕ → ℕ → Bool) (w : ℕ → ℕ) (n : ℕ)
    (hw : ∀ i < n, w i ∈ L) (lo anc : List ℕ)
    (hlo : ∀ q ∈ lo, q ∈ L) (hanc : ∀ q ∈ anc, q ∈ L) :
    Stable nm L (fixOps k sel w n lo anc) := by
  cases lo with
  | nil => exact stable_id
  | cons x rest =>
      have hx : x ∈ L := hlo x (by simp)
      have hrest : ∀ q ∈ rest, q ∈ L := fun q hq => hlo q (by simp [hq])
      have hhead : Stable nm L (.unitary (toLow [QOp.x x])) := by
        refine stable_unitary _ (wiresOf_subset _ L ?_)
        intro o ho p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        subst ho
        simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact hx
      exact stable_seq hhead
        (stable_seq (stable_fixNodeX k sel w n hw rest anc 0 x hx hrest hanc)
          (stable_seq hhead
            (stable_fixNodeX k sel w n hw rest anc (2 ^ rest.length) x hx hrest hanc)))

/-! ## The measured split unlookup (`splitUnlookup`) -/

/-- **The measured split unlookup**: measure the payload in the X basis (`measX tgt`), build the
one-hot register of the high half (`oneHot w hi`), repair the phase by a unary iteration over the
low half with record-conditioned Clifford fans (`fixOps`), and uncompute the one-hot register by
measurement (`unOneHotX w hi`). -/
def splitUnlookup (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) : MLowGateX :=
  .seq (measX tgt)
    (.seq (.unitary (toLow (oneHot w hi)))
      (.seq (fixOps tgt.length sel w (2 ^ hi.length) lo anc)
        (unOneHotX w hi)))

/-- **Exact AND count of the measured split unlookup**: `(2 ^ |hi| - 2) + (2 ^ |lo| - 2)`. -/
theorem splitUnlookup_toffoli (m : NegationMethod) (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) (hlo : lo.length ≤ anc.length + 1) :
    toffoliCountX m (splitUnlookup tgt hi lo anc w sel) =
      (2 ^ hi.length - 2) + (2 ^ lo.length - 2) := by
  have hoh : toffoliCountX m (.unitary (toLow (oneHot w hi))) = 2 ^ hi.length - 2 := by
    rw [Lookup.toffoliCountX_unitary, toffoliCount_toLow, tof_oneHot]
  show toffoliCountX m (measX tgt) +
    (toffoliCountX m (.unitary (toLow (oneHot w hi))) +
      (toffoliCountX m (fixOps tgt.length sel w (2 ^ hi.length) lo anc) +
        toffoliCountX m (unOneHotX w hi))) = _
  rw [toffoliCountX_measX, hoh, fixOps_toffoli m tgt.length sel w (2 ^ hi.length) lo anc hlo,
    toffoliCountX_unOneHotX]
  omega

/-- **Exact AND count at the half-width split**: `(2 ^ (a / 2) - 2) + (2 ^ ((a + 1) / 2) - 2) =
2 ^ (a / 2) + 2 ^ ((a + 1) / 2) - 4` for `a ≥ 2`. -/
theorem splitUnlookup_toffoli_half (m : NegationMethod) (a : ℕ) (tgt hi lo anc : List ℕ)
    (w : ℕ → ℕ) (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool)
    (ha : 2 ≤ a) (hhi : hi.length = a / 2) (hlo : lo.length = (a + 1) / 2)
    (hanc : lo.length ≤ anc.length + 1) :
    toffoliCountX m (splitUnlookup tgt hi lo anc w sel) =
      2 ^ (a / 2) + 2 ^ ((a + 1) / 2) - 4 := by
  rw [splitUnlookup_toffoli m tgt hi lo anc w sel hanc, hhi, hlo]
  have h1 : 1 ≤ a / 2 := by omega
  have h2 : 1 ≤ (a + 1) / 2 := by omega
  have hp1 : 2 ≤ 2 ^ (a / 2) := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (a / 2) := Nat.pow_le_pow_right (by decide) h1
  have hp2 : 2 ≤ 2 ^ ((a + 1) / 2) := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ ((a + 1) / 2) := Nat.pow_le_pow_right (by decide) h2
  omega

/-- **Exact measurement count of the measured split unlookup**: `|tgt| + #ANDs`. -/
theorem splitUnlookup_meas (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) (hlo : lo.length ≤ anc.length + 1) :
    measCount (splitUnlookup tgt hi lo anc w sel) =
      tgt.length + ((2 ^ hi.length - 2) + (2 ^ lo.length - 2)) := by
  show measCount (measX tgt) +
    (measCount (.unitary (toLow (oneHot w hi))) +
      (measCount (fixOps tgt.length sel w (2 ^ hi.length) lo anc) +
        measCount (unOneHotX w hi))) = _
  have hoh : measCount (.unitary (toLow (oneHot w hi))) = 0 := rfl
  rw [measCount_measX, hoh, fixOps_meas tgt.length sel w (2 ^ hi.length) lo anc hlo,
    measCount_unOneHotX]
  omega

/-- **No rotations**: every gate in `splitUnlookup` is classical or Clifford. -/
theorem splitUnlookup_rotations (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) :
    rotationAnglesX (splitUnlookup tgt hi lo anc w sel) = 0 := by
  show rotationAnglesX (measX tgt) +
    (rotationAnglesX (.unitary (toLow (oneHot w hi))) +
      (rotationAnglesX (fixOps tgt.length sel w (2 ^ hi.length) lo anc) +
        rotationAnglesX (unOneHotX w hi))) = 0
  have hoh : rotationAnglesX (.unitary (toLow (oneHot w hi))) = 0 := rotationAngles_toLow _
  rw [rotationAnglesX_measX, hoh, fixOps_rotations, rotationAnglesX_unOneHotX]
  simp

/-- Every angle in `splitUnlookup` is an exact quarter turn (vacuously, since there are none). -/
theorem splitUnlookup_exactAngles (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) :
    ∀ a ∈ rotationAnglesX (splitUnlookup tgt hi lo anc w sel), ExactAngle a := by
  rw [splitUnlookup_rotations]
  intro a ha
  simp at ha

/-- **Stability of `splitUnlookup`**: preserves `L`, peak `L.card`, well formed, and `ShapedX`. -/
theorem splitUnlookup_stable (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool)
    (htgt : ∀ q ∈ tgt, q ∈ L) (hhi : ∀ q ∈ hi, q ∈ L) (hlo : ∀ q ∈ lo, q ∈ L)
    (hanc : ∀ q ∈ anc, q ∈ L) (hw : ∀ i < 2 ^ hi.length, w i ∈ L) :
    Stable nm L (splitUnlookup tgt hi lo anc w sel) :=
  stable_seq (stable_measX tgt htgt)
    (stable_seq (stable_oneHot w hi hhi hw)
      (stable_seq (stable_fixOps tgt.length sel w (2 ^ hi.length) hw lo anc hlo hanc)
        (stable_unOneHotX w hi hhi hw)))

theorem splitUnlookup_peak (nm : NegationMethod) (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) (L : Finset ℕ)
    (htgt : ∀ q ∈ tgt, q ∈ L) (hhi : ∀ q ∈ hi, q ∈ L) (hlo : ∀ q ∈ lo, q ∈ L)
    (hanc : ∀ q ∈ anc, q ∈ L) (hw : ∀ i < 2 ^ hi.length, w i ∈ L) :
    peakX nm (splitUnlookup tgt hi lo anc w sel) L = L.card :=
  (splitUnlookup_stable tgt hi lo anc w sel htgt hhi hlo hanc hw).peak

/-- The contract of the measured split unlookup. -/
def splitContract (E : CostEnvX) (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) (L : Finset ℕ) : CoreContractX where
  den := splitUnlookup tgt hi lo anc w sel
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' => peakX E.negation (splitUnlookup tgt hi lo anc w sel) L'
  toffoli := toffoliCountX E.negation (splitUnlookup tgt hi lo anc w sel)
  measurements := measCount (splitUnlookup tgt hi lo anc w sel)
  tExact := E.tOfToffoli * (toffoliCountX E.negation (splitUnlookup tgt hi lo anc w sel) : ℚ)
  err := []

/-- **The validator obligation of the measured split unlookup.** -/
theorem honoursX_splitContract (E : CostEnvX) (tgt hi lo anc : List ℕ) (w : ℕ → ℕ)
    (sel : (Fin tgt.length → Bool) → ℕ → ℕ → Bool) (L : Finset ℕ)
    (htgt : ∀ q ∈ tgt, q ∈ L) (hhi : ∀ q ∈ hi, q ∈ L) (hlo : ∀ q ∈ lo, q ∈ L)
    (hanc : ∀ q ∈ anc, q ∈ L) (hw : ∀ i < 2 ^ hi.length, w i ∈ L)
    (hE : E.errSoundX [] (splitUnlookup tgt hi lo anc w sel)) :
    HonoursX E (splitContract E tgt hi lo anc w sel L) := by
  have hst : Stable E.negation L (splitUnlookup tgt hi lo anc w sel) :=
    splitUnlookup_stable tgt hi lo anc w sel htgt hhi hlo hanc hw
  exact
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := rfl
          texact_eq := by
            show E.tOfToffoli *
                (toffoliCountX E.negation (splitUnlookup tgt hi lo anc w sel) : ℚ) =
              E.tOfToffoli *
                (toffoliCountX E.negation (splitUnlookup tgt hi lo anc w sel) : ℚ) +
                ((rotationAnglesX (splitUnlookup tgt hi lo anc w sel)).map E.tOfAngle).sum
            rw [splitUnlookup_rotations]
            simp
          err_sound := hE }
      peak_def := fun _ => rfl
      meas_eq := rfl
      live_out := hst.live
      coherent_spec := fun hc => by simp [splitContract] at hc
      clean_spec := fun _ => rfl
      wf_den := hst.wf
      shaped := hst.shaped }

#print axioms splitUnlookup_toffoli
#print axioms splitUnlookup_toffoli_half
#print axioms splitUnlookup_meas
#print axioms splitUnlookup_rotations
#print axioms splitUnlookup_peak
#print axioms honoursX_splitContract

end ForShor.Lowering.Construct.LookupSplit
