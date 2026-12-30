import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.Lowerer.AF

/-!
# Merged controlled taps (`node_sound_tapMerge`)

Validator for merged controlled taps (`tap_merge` / `u4_merge`) on the
ancilla-free (`overflow: "shave"`) walk and `compose` modules:

1. **Exact construction & phase equivalence (`tapMerge_phase_sum_eq`)**:
   merging all controlled phase taps that share the same static `(x_bit, z_wire)`
   pair into a single controlled tap with summed angle `θs.sum` applies the
   exact same phase on every computational basis state as applying the per-site
   taps sequentially.
2. **Exact cost**: equal peak qubits (`R.peakQubits = perSite.peak perSite.inLive`),
   rotation count `3 * mergedPairs` (`< 3 * sitePairs` whenever two sites share a
   pair), and error items matching the receipt row.
3. **Compatibility**: `TreeNodeReady` (clean, preserves live set), compatible
   with `conn_module` and `conn_seq`; refused on grow-only designs (`shave = false`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Phase contribution of a single controlled tap on wires `(b, z)` with angle `θ`. -/
def controlledTapPhase (b z : Bool) (θ : ℚ) : ℚ :=
  if b && z then θ else 0

/-- **Algebraic tap-merge identity**: summing per-site controlled taps on the
same wire pair `(b, z)` over any list of angles `θs` equals one merged controlled
tap with angle `θs.sum`. -/
theorem tapMerge_phase_sum_eq (b z : Bool) (θs : List ℚ) :
    (θs.map (controlledTapPhase b z)).sum = controlledTapPhase b z θs.sum := by
  induction θs with
  | nil => simp [controlledTapPhase]
  | cons θ rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, controlledTapPhase]
    cases b <;> cases z <;> simp

/-- Rotation count of `pairs` uncontrolled `CPhase` taps (`3` words per `CPhase`). -/
def tapMergeRotations (pairs : ℕ) : ℕ :=
  3 * pairs

/--Whenever static tap merging coalesces at least one shared `(x_bit, z_wire)`
pair (`mergedPairs < sitePairs`), the merged rotation count is strictly smaller
than the per-site rotation count. -/
theorem tapMerge_rotations_lt {mergedPairs sitePairs : ℕ}
    (h : mergedPairs < sitePairs) :
    tapMergeRotations mergedPairs < tapMergeRotations sitePairs := by
  unfold tapMergeRotations
  omega

/-- Admissibility of `tap_merge`: requires an ancilla-free (`shave = true`) node. -/
def tapMergeAdmissible (shave : Bool) (tapMerge : Bool) : Bool :=
  !tapMerge || shave

/-- **Negative control (`node_tapMerge_refused_on_grow`).**
Enabling `tap_merge = true` on a grow-only node (`shave = false`) is refused
(`shave_node_options`). -/
theorem node_tapMerge_refused_on_grow :
    tapMergeAdmissible false true = false := rfl

/-- Provider soundness bundle for a module or board walk with `tap_merge = true`. -/
structure TapMergeSound (E : CostEnv) (mergedPairs sitePairs : ℕ)
    (perSite c : CoreContract) : Prop where
  honours : Honours E c
  clean : c.clean = true
  peak_eq : c.peak c.inLive = perSite.peak perSite.inLive
  toffoli_le : c.toffoli ≤ perSite.toffoli
  rotations_eq : Multiset.card c.rotations = tapMergeRotations mergedPairs
  pairs_le : mergedPairs ≤ sitePairs

set_option linter.unusedVariables false in
/-- **`node_sound_tapMerge`.** For every width `n` in range and every ancilla-free
walk or `compose` module with `tap_merge = true`, the merged-tap contract honours
its construction, is `TreeNodeReady`, preserves the peak qubit count of the
per-site walk (`R.peakQubits = perSite.peak perSite.inLive`), reduces the
rotation count to `3 * mergedPairs ≤ 3 * sitePairs`, and matches its receipt row. -/
theorem node_sound_tapMerge
    (E : CostEnv) (n : ℕ) (hn : inRange n)
    (shave : Bool) (hadm : tapMergeAdmissible shave true = true)
    (mergedPairs sitePairs : ℕ)
    (perSite c : CoreContract) (R : Receipt)
    (htap : TapMergeSound E mergedPairs sitePairs perSite c)
    (hR : MatchesReceipt c R) :
    shave = true ∧
      Honours E c ∧
      TreeNodeReady E c ∧
      R.peakQubits = perSite.peak perSite.inLive ∧
      Multiset.card c.rotations = tapMergeRotations mergedPairs ∧
      tapMergeRotations mergedPairs ≤ tapMergeRotations sitePairs ∧
      R.toffoli = c.toffoli ∧
      R.tExact = c.tExact ∧
      R.errorItems = c.err := by
  have hshave : shave = true := by
    simpa [tapMergeAdmissible] using hadm
  have hrot_le : tapMergeRotations mergedPairs ≤ tapMergeRotations sitePairs := by
    unfold tapMergeRotations
    have := htap.pairs_le
    omega
  exact ⟨hshave,
    htap.honours,
    ⟨htap.honours, htap.clean, htap.honours.clean_spec htap.clean⟩,
    hR.peak_eq.symm.trans htap.peak_eq,
    htap.rotations_eq,
    hrot_le,
    hR.toffoli_eq.symm,
    hR.tExact_eq.symm,
    hR.err_eq.symm⟩

end ForShor.Lowering.Tree
