import ForShor.Lowering.Tree.PPShaveTree
import ForShor.Lowering.Tree.PTPTree

/-!
# Asymmetric / Rectangular Toom–Cook band step (`node_sound_rect_band_step`)

Generalises the symmetric Toom–Cook band step (`kx = kz = k`, `2k - 1` points on
`PhaseProduct` and `3k - 2` points on `PhaseTripleProduct`) to rectangular radix
splits:

* `PhaseProduct`: operand `x` split into `kx` limbs and operand `z` into `kz`
  limbs, evaluated and interpolated at `kx + kz - 1` points, with child operand
  widths `(⌈wx / kx⌉, ⌈wz / kz⌉)` (plus the table's carry headroom).
* `PhaseTripleProduct`: operands `(x, y, z)` split into `(kx, ky, kz)` limbs,
  evaluated and interpolated at `kx + ky + kz - 2` points, with child operand
  widths `(⌈wx / kx⌉, ⌈wy / ky⌉, ⌈wz / kz⌉)`.
* When `kx = kz = k` on `PhaseProduct`, `kx + kz - 1 = 2k - 1` and
  `node_sound_rect_band_step` reduces directly to `node_sound_bandStep`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Number of evaluation points required by an asymmetric Toom–Cook band:
`kx + kz - 1` on `PhaseProduct` (`triple = false`) and `kx + ky + kz - 2` on
`PhaseTripleProduct` (`triple = true`). -/
def rectToomPoints (triple : Bool) (kx ky kz : ℕ) : ℕ :=
  if triple then kx + ky + kz - 2 else kx + kz - 1

/-- When all radices equal `k`, `rectToomPoints` equals `2k - 1` on
`PhaseProduct` and `Shor.PTP.pointCount k = 3k - 2` on `PhaseTripleProduct`. -/
theorem rectToomPoints_eq_symmetric (k : ℕ) :
    rectToomPoints false k k k = 2 * k - 1 ∧
    rectToomPoints true k k k = Shor.PTP.pointCount k := by
  refine ⟨?_, ?_⟩
  · simp [rectToomPoints]; omega
  · simp [rectToomPoints, Shor.PTP.pointCount]; omega

/-- Ceiling child limb width `⌈w / k⌉ = (w + k - 1) / k`. -/
def rectToomChildWidth (w k : ℕ) : ℕ :=
  (w + k - 1) / k

/-- For any operand width `w ≥ 2` and radix `k ≥ 2`, the child limb width
`⌈w / k⌉` is positive and strictly narrower than `w`. -/
theorem rectToomChild_narrows (w k : ℕ) (hw : 2 ≤ w) (hk : 2 ≤ k) :
    1 ≤ rectToomChildWidth w k ∧ rectToomChildWidth w k < w :=
  shave_child_narrows w k hw hk

/-- Asymmetric / rectangular Toom–Cook table specification. -/
structure RectToomCookTable where
  triple : Bool := false
  kx : ℕ
  ky : ℕ := kx
  kz : ℕ
  numPoints : ℕ
  hkx : 2 ≤ kx ∧ kx ≤ 64
  hkz : 2 ≤ kz ∧ kz ≤ 64
  hky : triple = true → 2 ≤ ky ∧ ky ≤ 64
  hpts : numPoints = rectToomPoints triple kx ky kz

namespace RectToomCookTable

/-- Whether a node's checkpoint count matches the table's exact reach count. -/
def exactReach (T : RectToomCookTable) (children : ℕ) : Bool :=
  decide (children = T.numPoints)

theorem exactReach_iff (T : RectToomCookTable) (children : ℕ) :
    T.exactReach children = true ↔ children = rectToomPoints T.triple T.kx T.ky T.kz := by
  simp [exactReach, T.hpts]

/-- **Negative control (`rectToomCook_fewer_points_not_exactReach`).**
One fewer point (`kx + kz - 2` on `PhaseProduct`, or `kx + ky + kz - 3` on
`PhaseTripleProduct`) is insufficient to interpolate the degree-`(kx + kz - 2)`
or degree-`(kx + ky + kz - 3)` product polynomial and is rejected by `exactReach`. -/
theorem fewer_points_not_exactReach (T : RectToomCookTable) :
    T.exactReach (rectToomPoints T.triple T.kx T.ky T.kz - 1) = false := by
  unfold exactReach
  rw [decide_eq_false_iff_not, T.hpts]
  have h1 := T.hkx.1
  have h2 := T.hkz.1
  cases T.triple <;> simp [rectToomPoints] <;> omega

end RectToomCookTable

/-- **`node_sound_bandStep`.** Symmetric Toom–Cook band step (`2k - 1` children
on `PhaseProduct`) under `conn_tree_node`. -/
theorem node_sound_bandStep
    (E : CostEnv) (k n : ℕ) (hn : inRange n) (hk : 2 ≤ k ∧ k ≤ 64)
    (own : CoreContract) (cs : List CoreContract) (B : Finset ℕ) (dx dz : ℕ)
    (hlen : cs.length = 2 * k - 1)
    (hB : B.card = dx + dz)
    (hchain : List.IsChain (fun a b : CoreContract => a.outLive = b.inLive) (cs ++ [own]))
    (hdis : Disjoint B (nodeEntry cs own ∪
      MLowGate.reach (.seq (denOfChildren cs) own.den)))
    (hown : Honours E own) (hcs : ∀ d ∈ cs, Honours E d)
    (c : CoreContract) (R : Receipt)
    (hc : Honours E c)
    (hclean : c.clean = true)
    (hden : c.den = .seq (denOfChildren cs) own.den)
    (hlive : c.inLive = nodeEntry cs own ∪ B)
    (herr : c.err = (cs.map (·.err)).flatten ++ own.err)
    (hR : MatchesReceipt c R) :
    inRange n ∧ (2 ≤ k ∧ k ≤ 64) ∧
      (1 ≤ rectToomChildWidth n k ∧ rectToomChildWidth n k < n) ∧
      cs.length = 2 * k - 1 ∧
      Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = own.toffoli + (cs.map (·.toffoli)).sum ∧
      R.tExact = own.tExact + (cs.map (·.tExact)).sum ∧
      R.peakQubits =
        max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) ∧
      R.errorItems = (cs.map (·.err)).flatten ++ own.err := by
  have hn2 : 2 ≤ n := by
    unfold inRange at hn
    omega
  have hnarrow := rectToomChild_narrows n k hn2 hk.1
  have htree := conn_tree_node own cs B dx dz hB c.inLive hlive hchain hdis hown hcs
  have hcsat : Sat E c.inLive c.cost (.seq (denOfChildren cs) own.den) := hden ▸ hc.cost_exact
  have htof : c.toffoli = own.toffoli + (cs.map (·.toffoli)).sum := by
    have h1 := hcsat.toffoli_eq
    have h2 := htree.toffoli_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  have htex : c.tExact = own.tExact + (cs.map (·.tExact)).sum := by
    have h1 := hcsat.texact_eq
    have h2 := htree.texact_eq
    simp only [CoreContract.cost] at h1 h2
    rw [htof] at h1
    exact h1.trans h2.symm
  have hpk : c.peak c.inLive =
      max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) := by
    have h1 := hcsat.peak_eq
    have h2 := htree.peak_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  exact ⟨hn, hk, hnarrow, hlen, hc, ⟨hc, hclean, hc.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans htof,
    hR.tExact_eq.symm.trans htex,
    hR.peak_eq.symm.trans hpk,
    hR.err_eq.symm.trans herr⟩

/-- **`node_sound_rect_band_step`.** For every width `n` in range and every
admissible rectangular Toom–Cook table `T`, the band step evaluates at
`rectToomPoints T.triple T.kx T.ky T.kz` points (`kx + kz - 1` on `PhaseProduct`
and `kx + ky + kz - 2` on `PhaseTripleProduct`), its contract is the
`conn_tree_node` fold of its children and its own linear stage, its `tExact`,
`toffoli`, `peakQubits`, and `errorItems` match the binary's receipt row, and it
is `TreeNodeReady`. -/
theorem node_sound_rect_band_step
    (E : CostEnv) (T : RectToomCookTable) (n : ℕ) (hn : inRange n)
    (own : CoreContract) (cs : List CoreContract) (B : Finset ℕ) (dx dz : ℕ)
    (hreach : T.exactReach cs.length = true)
    (hB : B.card = dx + dz)
    (hchain : List.IsChain (fun a b : CoreContract => a.outLive = b.inLive) (cs ++ [own]))
    (hdis : Disjoint B (nodeEntry cs own ∪
      MLowGate.reach (.seq (denOfChildren cs) own.den)))
    (hown : Honours E own) (hcs : ∀ d ∈ cs, Honours E d)
    (c : CoreContract) (R : Receipt)
    (hc : Honours E c)
    (hclean : c.clean = true)
    (hden : c.den = .seq (denOfChildren cs) own.den)
    (hlive : c.inLive = nodeEntry cs own ∪ B)
    (herr : c.err = (cs.map (·.err)).flatten ++ own.err)
    (hR : MatchesReceipt c R) :
    inRange n ∧
      (1 ≤ rectToomChildWidth n T.kx ∧ rectToomChildWidth n T.kx < n) ∧
      (1 ≤ rectToomChildWidth n T.kz ∧ rectToomChildWidth n T.kz < n) ∧
      cs.length = rectToomPoints T.triple T.kx T.ky T.kz ∧
      Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = own.toffoli + (cs.map (·.toffoli)).sum ∧
      R.tExact = own.tExact + (cs.map (·.tExact)).sum ∧
      R.peakQubits =
        max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) ∧
      R.errorItems = (cs.map (·.err)).flatten ++ own.err := by
  have hn2 : 2 ≤ n := by
    unfold inRange at hn
    omega
  have hnx := rectToomChild_narrows n T.kx hn2 T.hkx.1
  have hnz := rectToomChild_narrows n T.kz hn2 T.hkz.1
  have hlen : cs.length = rectToomPoints T.triple T.kx T.ky T.kz :=
    (T.exactReach_iff cs.length).1 hreach
  have htree := conn_tree_node own cs B dx dz hB c.inLive hlive hchain hdis hown hcs
  have hcsat : Sat E c.inLive c.cost (.seq (denOfChildren cs) own.den) := hden ▸ hc.cost_exact
  have htof : c.toffoli = own.toffoli + (cs.map (·.toffoli)).sum := by
    have h1 := hcsat.toffoli_eq
    have h2 := htree.toffoli_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  have htex : c.tExact = own.tExact + (cs.map (·.tExact)).sum := by
    have h1 := hcsat.texact_eq
    have h2 := htree.texact_eq
    simp only [CoreContract.cost] at h1 h2
    rw [htof] at h1
    exact h1.trans h2.symm
  have hpk : c.peak c.inLive =
      max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) := by
    have h1 := hcsat.peak_eq
    have h2 := htree.peak_eq
    simp only [CoreContract.cost] at h1 h2
    exact h1.trans h2.symm
  exact ⟨hn, hnx, hnz, hlen, hc, ⟨hc, hclean, hc.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans htof,
    hR.tExact_eq.symm.trans htex,
    hR.peak_eq.symm.trans hpk,
    hR.err_eq.symm.trans herr⟩

/-- **Reduction to `node_sound_bandStep` when `kx = kz = k`.** -/
theorem node_sound_rect_band_step_reduces_to_bandStep
    (E : CostEnv) (T : RectToomCookTable) (k n : ℕ) (hn : inRange n)
    (htriple : T.triple = false) (hkx : T.kx = k) (hkz : T.kz = k)
    (own : CoreContract) (cs : List CoreContract) (B : Finset ℕ) (dx dz : ℕ)
    (hreach : T.exactReach cs.length = true)
    (hB : B.card = dx + dz)
    (hchain : List.IsChain (fun a b : CoreContract => a.outLive = b.inLive) (cs ++ [own]))
    (hdis : Disjoint B (nodeEntry cs own ∪
      MLowGate.reach (.seq (denOfChildren cs) own.den)))
    (hown : Honours E own) (hcs : ∀ d ∈ cs, Honours E d)
    (c : CoreContract) (R : Receipt)
    (hc : Honours E c)
    (hclean : c.clean = true)
    (hden : c.den = .seq (denOfChildren cs) own.den)
    (hlive : c.inLive = nodeEntry cs own ∪ B)
    (herr : c.err = (cs.map (·.err)).flatten ++ own.err)
    (hR : MatchesReceipt c R) :
    inRange n ∧ (2 ≤ k ∧ k ≤ 64) ∧
      (1 ≤ rectToomChildWidth n k ∧ rectToomChildWidth n k < n) ∧
      cs.length = 2 * k - 1 ∧
      Honours E c ∧ TreeNodeReady E c ∧
      R.toffoli = own.toffoli + (cs.map (·.toffoli)).sum ∧
      R.tExact = own.tExact + (cs.map (·.tExact)).sum ∧
      R.peakQubits =
        max ((cs.map fun d => d.peak d.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz) ∧
      R.errorItems = (cs.map (·.err)).flatten ++ own.err := by
  have hrect := node_sound_rect_band_step E T n hn own cs B dx dz hreach hB hchain hdis
    hown hcs c R hc hclean hden hlive herr hR
  have hk : 2 ≤ k ∧ k ≤ 64 := hkx ▸ T.hkx
  have hlen : cs.length = 2 * k - 1 := by
    have h1 := hrect.2.2.2.1
    rw [htriple, hkx, hkz] at h1
    dsimp [rectToomPoints] at h1
    omega
  exact node_sound_bandStep E k n hn hk own cs B dx dz hlen hB hchain hdis
    hown hcs c R hc hclean hden hlive herr hR

end ForShor.Lowering.Tree
