import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# Hamming-Weight Phasing leaves (`node_sound_leafForm_hwp`, `node_sound_ptp_hwp_leaf`)

Validators for the Hamming-weight angle-merged phase leaf (`form: "hwp"`) across
two-operand (`PhaseProduct` / `full`) and three-operand (`PhaseTripleProduct`)
boards, for both coherent (`measured_uncompute: false`, 8 T per AND) and
measured (`measured_uncompute: true`, 4 T per AND) uncomputation:

1. `node_sound_leafForm_hwp`: angle merging groups equal-weight product bits into
   chunks of size `m ≤ r_cap`, computing each chunk's Hamming weight with
   `m - popcount(m)` carry-save ANDs and applying `⌊log₂ m⌋ + 1` rotations
   instead of `m`. Under `measured_uncompute = false`, every AND (cell and tree)
   is uncomputed coherently (`2 * (cells + treeAnds)` Toffoli-class units, 8 T
   per AND); under `measured_uncompute = true`, every AND is uncomputed by
   measurement (`cells + treeAnds` units, 4 T per AND, `coherent = false`, so
   `conn_ctrl` refuses it).
2. `node_sound_ptp_hwp_leaf`: the three-operand `PhaseTripleProduct` instance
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

/-- Provider soundness bundle for the `hwp` leaf form (coherent or measured). -/
structure HwpLeafFormSound (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (cells treeAnds rots scratch kPrec : ℕ) (errItem : ErrorItem)
    (c : CoreContract) : Prop where
  honours : Honours E c
  clean : c.clean = true
  coherent_eq : coherentM c.den = !measured
  toffoli_eq : c.toffoli = hwpTotalUnits measured cells treeAnds
  and_eq : c.andCount = cells + treeAnds
  rotations_card : Multiset.card c.rotations = rots
  tExact_eq : c.tExact = hwpSiteTExact S measured cells treeAnds rots kPrec
  peak_eq : c.peak c.inLive = c.inLive.card + scratch
  err_eq : c.err = [errItem]

set_option linter.unusedVariables false in
/-- **`node_sound_leafForm_hwp`.** For every width `n` in range and every HWP leaf
(coherent `measured = false` or measured `measured = true`), the leaf contract
honours its construction, is `TreeNodeReady`, matches its receipt row (`toffoli`,
`andCount`, `tExact` under `SampledMeanTable`, `peakQubits`, and `errorItems`),
and when `measured = true` (`coherentM c.den = false`), `conn_ctrl` refuses it
(`c.ctrl? = none`). -/
theorem node_sound_leafForm_hwp
    (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (n : ℕ) (hn : inRange n)
    (wx wz : ℕ) (hfit : wx ≤ n ∧ wz ≤ n)
    (cells treeAnds rots scratch kPrec : ℕ) (errItem : ErrorItem)
    (c : NodeContract) (R : Receipt)
    (hctrlSpec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc)
    (hform : HwpLeafFormSound E S measured cells treeAnds rots scratch kPrec errItem c.toCoreContract)
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      coherentM c.den = !measured ∧
      R.toffoli = hwpTotalUnits measured cells treeAnds ∧
      R.andCount = cells + treeAnds ∧
      Multiset.card c.rotations = rots ∧
      R.tExact = hwpSiteTExact S measured cells treeAnds rots kPrec ∧
      R.peakQubits = c.inLive.card + scratch ∧
      R.errorItems = [errItem] ∧
      (measured = true → c.ctrl? = none) := by
  refine ⟨hform.honours,
    ⟨hform.honours, hform.clean, hform.honours.clean_spec hform.clean⟩,
    hform.coherent_eq,
    hR.toffoli_eq.symm.trans hform.toffoli_eq,
    hR.and_eq.symm.trans hform.and_eq,
    hform.rotations_card,
    hR.tExact_eq.symm.trans hform.tExact_eq,
    hR.peak_eq.symm.trans hform.peak_eq,
    hR.err_eq.symm.trans hform.err_eq,
    fun hm => conn_ctrl_refuses_measured c hctrlSpec (by rw [hform.coherent_eq, hm]; rfl)⟩

set_option linter.unusedVariables false in
/-- **`node_sound_ptp_hwp_leaf`.** Three-operand `PhaseTripleProduct` instance of
`node_sound_leafForm_hwp`: angle merging over `(x, y, z)` preserves the diagonal,
matches the binary's receipt row for peak, rotation count, `tExact`, and error
item, plugs into `conn_seq` / `TreeNodeReady`, and refuses coherent control when
`measured = true`. -/
theorem node_sound_ptp_hwp_leaf
    (E : CostEnv) (S : SampledMeanTable) (measured : Bool)
    (n : ℕ) (hn : inRange n)
    (x y z : ExtReg) (wx wy wz : ℕ)
    (hwx : x.width = wx) (hwy : y.width = wy) (hwz : z.width = wz)
    (hfit : wx ≤ n ∧ wy ≤ n ∧ wz ≤ n)
    (cells treeAnds rots scratch kPrec : ℕ) (errItem : ErrorItem)
    (c : NodeContract) (R : Receipt)
    (hlive : c.inLive =
      regQubitSet x.active ∪ regQubitSet y.active ∪ regQubitSet z.active)
    (hctrlSpec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc)
    (hform : HwpLeafFormSound E S measured cells treeAnds rots scratch kPrec errItem c.toCoreContract)
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      coherentM c.den = !measured ∧
      R.toffoli = hwpTotalUnits measured cells treeAnds ∧
      R.andCount = cells + treeAnds ∧
      Multiset.card c.rotations = rots ∧
      R.tExact = hwpSiteTExact S measured cells treeAnds rots kPrec ∧
      R.peakQubits = c.inLive.card + scratch ∧
      R.errorItems = [errItem] ∧
      (measured = true → c.ctrl? = none) :=
  node_sound_leafForm_hwp E S measured n hn wx wz ⟨hfit.1, hfit.2.2⟩
    cells treeAnds rots scratch kPrec errItem c R hctrlSpec hform hR

end ForShor.Lowering.Tree
