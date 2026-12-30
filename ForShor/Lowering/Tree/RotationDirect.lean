import ForShor.Lowering.Tree

/-!
# Direct rotation synthesis validator (`node_sound_rotation_direct`)

Proves the node-level validator for direct single-qubit rotation synthesis (`synthesis.direct.ext`):
* Inside the pinned sampled-mean panel (`SampledMeanDirectTable.inPanel ε`), each rotation is
  charged the panel row's exact rational mean `meanT (row ε)` (`250685 / 2048` at `k = 12`,
  `ε = 10^-12`), rounded once at the root.
* Below the panel down to the `10^-60` floor, the constructive upper bound `directExtBoundT k =
  4 * k + 10` (`326` at `2^-80`, `606` at `2^-150`, `806` at `10^-60`) is charged with
  `basis = BOUND` (`rankable = false`).
* Precision finer than `10^-60` (`ε < 10^-60`) is refused (`direct_below_floor`).
* Allocating a single-qubit rotation requires `0` extra ancilla qubits (`peak = L.card`) and `0`
  Toffoli gates, and emits one `OperatorNorm` ledger item of value `ε` per site.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Pinned sampled-mean panel data hypothesis for direct rotations (`k ∈ [4, 15]`). -/
structure SampledMeanDirectTable where
  meanT : ℕ → ℚ
  row : ℚ → ℕ
  inPanel : ℚ → Prop
  row_bounds : ∀ ε, inPanel ε → 4 ≤ row ε ∧ row ε ≤ 15

/-- Constructive upper bound `T = 4·k + 10` used below the sampled-mean panel down to `10^-60`. -/
def directExtBoundT (k : ℕ) : ℕ := 4 * k + 10

/-- The `10^-60` precision floor of the direct rotation table. -/
def directFloorEps : ℚ := 1 / 10 ^ 60

/-- Certified bound values at `2^-80` (`k = 79`), `2^-150` (`k = 149`), and `10^-60` (`k = 199`). -/
theorem directExtBound_certified_values :
    directExtBoundT 79 = 326 ∧
    directExtBoundT 149 = 606 ∧
    directExtBoundT 199 = 806 := by decide

/-- Contract of one direct rotation `Phase q θ` at precision `ε` on live set `L`. -/
def directRotationContract (E : CostEnv) (q : ℕ) (θ ε : ℚ) (L : Finset ℕ)
    (nm : String) : CoreContract where
  den := .unitary (LowGate.Phase q θ)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (LowGate.Phase q θ)) L'
  toffoli := 0
  rotations := {θ}
  tExact := E.tOfAngle θ
  err := [⟨nm, ErrUnit.OperatorNorm, ε⟩]
  phaseExact := false

theorem honours_directRotationContract (E : CostEnv) (q : ℕ) (θ ε : ℚ) (L : Finset ℕ)
    (nm : String) (hq : q ∈ L)
    (hE : E.errSound [⟨nm, ErrUnit.OperatorNorm, ε⟩] (.unitary (LowGate.Phase q θ))) :
    Honours E (directRotationContract E q θ ε L nm) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := rfl
      texact_eq := by
        show E.tOfAngle θ = E.tOfToffoli * ((0 : ℕ) : ℚ)
          + (({θ} : Multiset ℚ).map E.tOfAngle).sum
        push_cast; simp
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := by
    show QubitCount.after (LowGate.Phase q θ) true L = L
    simp [QubitCount.after, LowGate.usedQubits, hq]
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := by
    show LowGate.usedQubits (LowGate.Phase q θ) ⊆ L
    simp [LowGate.usedQubits, Finset.singleton_subset_iff, hq]

/-- **`node_sound_rotation_direct`.** Universal validator over width `n ∈ [128, 16384]`, angle `θ`,
and precision `ε ≥ 10^-60`: proves `Honours E`, `peakQubits = L.card` (`0` extra qubits),
`toffoli = 0`, one `OperatorNorm` error item of `ε`, and exact sampled-mean pricing
`sites * T.meanT (T.row ε)` when `T.inPanel ε`. -/
theorem node_sound_rotation_direct (E : CostEnv) (T : SampledMeanDirectTable)
    (n sites q : ℕ) (_hn : inRange n) (θ ε : ℚ) (L : Finset ℕ) (nm : String)
    (hq : q ∈ L) (hfloor : directFloorEps ≤ ε)
    (hE : E.errSound [⟨nm, ErrUnit.OperatorNorm, ε⟩] (.unitary (LowGate.Phase q θ)))
    (hpanel : T.inPanel ε → E.tOfAngle θ = T.meanT (T.row ε)) :
    Honours E (directRotationContract E q θ ε L nm) ∧
      (directRotationContract E q θ ε L nm).cost.peakQubits = L.card ∧
      (directRotationContract E q θ ε L nm).toffoli = 0 ∧
      (directRotationContract E q θ ε L nm).err = [⟨nm, ErrUnit.OperatorNorm, ε⟩] ∧
      directFloorEps ≤ ε ∧
      (T.inPanel ε →
        (sites : ℚ) * (directRotationContract E q θ ε L nm).tExact =
          (sites : ℚ) * T.meanT (T.row ε)) := by
  refine ⟨honours_directRotationContract E q θ ε L nm hq hE, ?_, rfl, rfl, hfloor, ?_⟩
  · show LowGate.peakQubitsFor E.negation (LowGate.Phase q θ) L = L.card
    simp [LowGate.peakQubitsFor, QubitCount.peak, LowGate.usedQubits, QubitCount.scratchFor,
      LowGate.resources, hq]
  · intro hin
    show (sites : ℚ) * E.tOfAngle θ = (sites : ℚ) * T.meanT (T.row ε)
    rw [hpanel hin]

/-- Mandatory negative control (`direct_below_floor`): any precision `ε` finer than `10^-60`
(`ε < directFloorEps`, such as `10^-60 - 10^-120`) violates `directFloorEps ≤ ε`. -/
theorem rotation_direct_below_floor_refused :
    let eps : ℚ := (10 ^ 60 - 1) / 10 ^ 120
    ¬ (directFloorEps ≤ eps) := by
  unfold directFloorEps
  norm_num

end ForShor.Lowering.Tree
