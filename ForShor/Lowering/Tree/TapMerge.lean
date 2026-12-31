import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Nodes.ToffoliSound
import ForShor.ShorVerification.Implementation.Lowerer.AF

/-!
# Merged controlled taps (`node_sound_tapMerge`)

Validator for merged controlled taps (`tap_merge` / `u4_merge`) on the
ancilla-free (`overflow: "shave"`) walk and `compose` modules:

1. **Exact construction & ket-level phase equivalence (`cPhaseTap`, `tapScheduleCircuit`,
   `evalL_cPhaseTap_merge_ket`)**:
   each off-diagonal controlled tap on wires `(b, z)` with angle `θ` lowers to
   the three-rotation, two-`CNOT` circuit `cPhaseTap b z θ` (`cPhase_construction`),
   and merging two sequential taps on the same static `(b, z)` pair into one tap
   with summed angle `θ₁ + θ₂` applies the exact same operator on every basis ket
   `qs.ket v` while cutting the rotation count from `6` to `3`.
2. **Exact cost from the `LowGate` AST**: `toffoliCount = 0`,
   `Multiset.card rotations = 3 * mergedTaps.length < 3 * siteTaps.length`,
   `peakQubits = L.card = (tapMergeContract E L ePerSite siteTaps).peak L`,
   and `tExact = ((rotationAnglesM (.unitary (tapScheduleCircuit mergedTaps))).map E.tOfAngle).sum`.
3. **Compatibility**: `TreeNodeReady` (clean, preserves live set), compatible
   with `conn_module` and `conn_seq`; refused on grow-only designs (`shave = false`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Phase contribution of a single controlled tap on wires `(b, z)` with angle `θ`. -/
def controlledTapPhase (b z : Bool) (θ : ℚ) : ℚ :=
  if b && z then θ else 0

theorem controlledTapPhase_add (b z : Bool) (θ₁ θ₂ : ℚ) :
    controlledTapPhase b z θ₁ + controlledTapPhase b z θ₂ =
      controlledTapPhase b z (θ₁ + θ₂) := by
  cases b <;> cases z <;> simp [controlledTapPhase]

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

/-- Whenever static tap merging coalesces at least one shared `(x_bit, z_wire)`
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

/-! ## Concrete `LowGate` circuit of controlled taps and tap schedules -/

/-- Concrete `LowGate` circuit of a controlled phase tap on wires `(b, z)` with
angle `θ` (`cPhase_construction`): three uncontrolled `Phase` rotations and two
`CNOT`s, zero Toffolis, zero ancillas. -/
def cPhaseTap (b z : ℕ) (θ : ℚ) : LowGate :=
  LowGate.Phase b (θ / 2) ;; LowGate.Phase z (θ / 2) ;; LowGate.CNOT b z ;;
  LowGate.Phase z (-(θ / 2)) ;; LowGate.CNOT b z

/-- Sequential `LowGate` circuit of a schedule of `(b, z, θ)` controlled taps. -/
def tapScheduleCircuit : List (ℕ × ℕ × ℚ) → LowGate
  | [] => LowGate.id
  | (b, z, θ) :: rest => cPhaseTap b z θ ;; tapScheduleCircuit rest

/-- Every `(b, z, θ)` tap in `taps` acts on wires in the live set `L`. -/
def tapWiresInLive : List (ℕ × ℕ × ℚ) → Finset ℕ → Bool
  | [], _ => true
  | (b, z, _) :: rest, L => decide (b ∈ L) && decide (z ∈ L) && tapWiresInLive rest L

/-- Every `(b, z, θ)` tap in `taps` has distinct control and target wires `b ≠ z`. -/
def tapWiresDistinct : List (ℕ × ℕ × ℚ) → Bool
  | [] => true
  | (b, z, _) :: rest => decide (b ≠ z) && tapWiresDistinct rest

@[simp] theorem simplePrim_cPhaseTap (b z : ℕ) (θ : ℚ) :
    simplePrim (cPhaseTap b z θ) = true := rfl

@[simp] theorem simplePrim_tapScheduleCircuit :
    ∀ taps : List (ℕ × ℕ × ℚ), simplePrim (tapScheduleCircuit taps) = true
  | [] => rfl
  | (_, _, _) :: rest => by
      simp [tapScheduleCircuit, simplePrim, simplePrim_tapScheduleCircuit rest]

theorem usedQubits_cPhaseTap_subset (b z : ℕ) (θ : ℚ) (L : Finset ℕ)
    (hb : b ∈ L) (hz : z ∈ L) :
    LowGate.usedQubits (cPhaseTap b z θ) ⊆ L := by
  intro x hx
  have hx' : x = b ∨ x = z := by
    simp only [cPhaseTap, LowGate.usedQubits, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx
    tauto
  rcases hx' with rfl | rfl
  · exact hb
  · exact hz

theorem usedQubits_tapScheduleCircuit_subset :
    ∀ (taps : List (ℕ × ℕ × ℚ)) (L : Finset ℕ),
      tapWiresInLive taps L = true →
      LowGate.usedQubits (tapScheduleCircuit taps) ⊆ L
  | [], _, _ => by simp [tapScheduleCircuit, LowGate.usedQubits]
  | (b, z, θ) :: rest, L, h => by
      simp only [tapWiresInLive, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [tapScheduleCircuit, LowGate.usedQubits, Finset.union_subset_iff]
      exact ⟨usedQubits_cPhaseTap_subset b z θ L h.1.1 h.1.2,
        usedQubits_tapScheduleCircuit_subset rest L h.2⟩

/-! ## Exact Toffoli, rotation, and peak-qubit counts from the `LowGate` AST -/

@[simp] theorem toffoliCount_cPhaseTap (m : NegationMethod) (b z : ℕ) (θ : ℚ) :
    toffoliCount m (.unitary (cPhaseTap b z θ)) = 0 := rfl

@[simp] theorem toffoliCount_tapScheduleCircuit (m : NegationMethod) :
    ∀ taps : List (ℕ × ℕ × ℚ),
      toffoliCount m (.unitary (tapScheduleCircuit taps)) = 0
  | [] => rfl
  | (b, z, θ) :: rest => by
      have ih : (LowGate.resources (shorGateResourceModelFor m) (tapScheduleCircuit rest)).toffoli = 0 :=
        toffoliCount_tapScheduleCircuit m rest
      show (GateResources.seq
        (LowGate.resources (shorGateResourceModelFor m) (cPhaseTap b z θ))
        (LowGate.resources (shorGateResourceModelFor m) (tapScheduleCircuit rest))).toffoli = 0
      simp [GateResources.seq, cPhaseTap, LowGate.resources, ih]

@[simp] theorem card_rotationAngles_cPhaseTap (b z : ℕ) (θ : ℚ) :
    Multiset.card (rotationAngles (cPhaseTap b z θ)) = 3 := by
  simp [cPhaseTap, rotationAngles]

theorem card_rotationAnglesM_tapScheduleCircuit :
    ∀ taps : List (ℕ × ℕ × ℚ),
      Multiset.card (rotationAnglesM (.unitary (tapScheduleCircuit taps))) =
        tapMergeRotations taps.length
  | [] => rfl
  | (b, z, θ) :: rest => by
      have ih := card_rotationAnglesM_tapScheduleCircuit rest
      show Multiset.card (rotationAngles (cPhaseTap b z θ) + rotationAngles (tapScheduleCircuit rest)) =
        tapMergeRotations ((b, z, θ) :: rest).length
      rw [Multiset.card_add, card_rotationAngles_cPhaseTap]
      change 3 + Multiset.card (rotationAnglesM (.unitary (tapScheduleCircuit rest))) =
        3 * (rest.length + 1)
      rw [ih, tapMergeRotations]
      omega

theorem after_tapScheduleCircuit (taps : List (ℕ × ℕ × ℚ)) (L : Finset ℕ)
    (hL : tapWiresInLive taps L = true) :
    MLowGate.after (.unitary (tapScheduleCircuit taps)) L = L := by
  show QubitCount.after (tapScheduleCircuit taps) true L = L
  rw [after_simplePrim (tapScheduleCircuit taps) (simplePrim_tapScheduleCircuit taps) L]
  exact Finset.union_eq_left.mpr (usedQubits_tapScheduleCircuit_subset taps L hL)

theorem peak_tapScheduleCircuit (m : NegationMethod) (taps : List (ℕ × ℕ × ℚ)) (L : Finset ℕ)
    (hL : tapWiresInLive taps L = true) :
    MLowGate.peakQubitsFor m (.unitary (tapScheduleCircuit taps)) L = L.card := by
  show QubitCount.peak (QubitCount.scratchFor m) (tapScheduleCircuit taps) true L = L.card
  rw [peak_simplePrim m (tapScheduleCircuit taps) (simplePrim_tapScheduleCircuit taps) L,
    Finset.union_eq_left.mpr (usedQubits_tapScheduleCircuit_subset taps L hL)]

/-! ## Ket-level semantic equivalence of merged controlled taps -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Action of a single `cPhaseTap b z θ` on any computational basis ket `qs.ket v`
for distinct wires `b ≠ z`: multiplies `qs.ket v` by `e^{iπ · controlledTapPhase (bit b v) (bit z v) θ}`. -/
theorem evalL_cPhaseTap_ket {b z : ℕ} (hbz : b ≠ z) (θ : ℚ) (v : qs.Basis) :
    LowerGateClass.evalL (cPhaseTap b z θ) (qs.ket v) =
      om (controlledTapPhase (RegEncoding.bit b v) (RegEncoding.bit z v) θ) • qs.ket v := by
  unfold cPhaseTap
  conv_lhs => rw [← one_smul ℂ (qs.ket v)]
  simp only [LowerGateClass.evalL_seq, evalL_Phase_smul, evalL_CNOT_smul,
    cnotBasis_eq_wset hbz, bit_wset_self, bit_wset_ne hbz, wset_wset]
  have hxor : xor (RegEncoding.bit b v) (xor (RegEncoding.bit b v) (RegEncoding.bit z v)) =
      RegEncoding.bit z v := by
    cases RegEncoding.bit b v <;> cases RegEncoding.bit z v <;> rfl
  rw [hxor, wset_self]
  congr 1
  have hsub : θ / 2 + -(θ / 2) = 0 := by ring
  have hadd : θ / 2 + θ / 2 = θ := by ring
  cases RegEncoding.bit b v <;> cases RegEncoding.bit z v <;>
    simp [controlledTapPhase, one_mul, om_add, hsub, hadd, om_zero]

/-- **Ket-level tap merge (`evalL_cPhaseTap_merge_ket`)**: applying two sequential
controlled phase taps `cPhaseTap b z θ₁ ;; cPhaseTap b z θ₂` on the same wire pair
`(b, z)` (`b ≠ z`) equals a single merged tap `cPhaseTap b z (θ₁ + θ₂)` on every
basis ket `qs.ket v`, reducing `6` rotations to `3`. -/
theorem evalL_cPhaseTap_merge_ket {b z : ℕ} (hbz : b ≠ z) (θ₁ θ₂ : ℚ) (v : qs.Basis) :
    LowerGateClass.evalL (cPhaseTap b z θ₁ ;; cPhaseTap b z θ₂) (qs.ket v) =
      LowerGateClass.evalL (cPhaseTap b z (θ₁ + θ₂)) (qs.ket v) := by
  rw [LowerGateClass.evalL_seq, evalL_cPhaseTap_ket hbz θ₁ v, LowerGateClass.evalL_smul,
    evalL_cPhaseTap_ket hbz θ₂ v, evalL_cPhaseTap_ket hbz (θ₁ + θ₂) v,
    smul_smul, om_add, controlledTapPhase_add]

/-- Total phase accumulated by a tap schedule on a basis bit assignment `f`. -/
def tapSchedulePhase (f : ℕ → Bool) : List (ℕ × ℕ × ℚ) → ℚ
  | [] => 0
  | (b, z, θ) :: rest => controlledTapPhase (f b) (f z) θ + tapSchedulePhase f rest

/-- Action of a full `tapScheduleCircuit` on any basis ket `qs.ket v`. -/
theorem evalL_tapScheduleCircuit_ket :
    ∀ (taps : List (ℕ × ℕ × ℚ)),
      tapWiresDistinct taps = true →
      ∀ (v : qs.Basis),
        LowerGateClass.evalL (tapScheduleCircuit taps) (qs.ket v) =
          om (tapSchedulePhase (fun q => RegEncoding.bit q v) taps) • qs.ket v
  | [], _, v => by
      simp [tapScheduleCircuit, tapSchedulePhase, LowerGateClass.evalL_id, om_zero]
  | (b, z, θ) :: rest, hd, v => by
      simp only [tapWiresDistinct, Bool.and_eq_true, decide_eq_true_eq] at hd
      rw [tapScheduleCircuit, LowerGateClass.evalL_seq, evalL_cPhaseTap_ket hd.1 θ v,
        LowerGateClass.evalL_smul, evalL_tapScheduleCircuit_ket rest hd.2 v,
        smul_smul, om_add, tapSchedulePhase]

end Semantics

/-! ## Contract and validator `node_sound_tapMerge` -/

/-- Exact node contract of a tap schedule on live set `L` with error ledger `e`. -/
def tapMergeContract (E : CostEnv) (L : Finset ℕ) (e : List ErrorItem)
    (taps : List (ℕ × ℕ × ℚ)) : CoreContract :=
  { exactNodeContract E (tapScheduleCircuit taps) L with err := e }

theorem honours_tapMergeContract (E : CostEnv) (L : Finset ℕ) (e : List ErrorItem)
    (taps : List (ℕ × ℕ × ℚ)) (hL : tapWiresInLive taps L = true)
    (herr : E.errSound e (.unitary (tapScheduleCircuit taps))) :
    Honours E (tapMergeContract E L e taps) :=
  { cost_exact :=
      { peak_eq := rfl
        toffoli_eq := rfl
        texact_eq := rfl
        err_sound := herr }
    peak_def := fun _ => rfl
    live_out := after_tapScheduleCircuit taps L hL
    coherent_spec := fun _ => rfl
    adjointable_spec := fun _ => ⟨rfl, rfl⟩
    clean_spec := fun _ => rfl
    wf_den := wellFormed_simplePrim (tapScheduleCircuit taps)
      (simplePrim_tapScheduleCircuit taps) L
      (usedQubits_tapScheduleCircuit_subset taps L hL) }

/-- **`node_sound_tapMerge`.** For every width `n` in range and every ancilla-free
walk or `compose` module with `tap_merge = true`, the merged-tap contract
`tapMergeContract E L e mergedTaps` honours its `LowGate` construction, is
`TreeNodeReady`, charges zero Toffolis, preserves the peak qubit count `L.card`
of the per-site schedule `tapMergeContract E L ePerSite siteTaps`, strictly
reduces the rotation count from `3 * siteTaps.length` to `3 * mergedTaps.length`
whenever `mergedTaps.length < siteTaps.length`, and matches its receipt row. -/
theorem node_sound_tapMerge
    (E : CostEnv) (n : ℕ) (hn : inRange n)
    (shave : Bool) (hadm : tapMergeAdmissible shave true = true)
    (L : Finset ℕ) (e ePerSite : List ErrorItem)
    (mergedTaps siteTaps : List (ℕ × ℕ × ℚ))
    (hL_merged : tapWiresInLive mergedTaps L = true)
    (hL_site : tapWiresInLive siteTaps L = true)
    (herr : E.errSound e (.unitary (tapScheduleCircuit mergedTaps)))
    (hlt : mergedTaps.length < siteTaps.length)
    (R : Receipt)
    (hR : MatchesReceipt (tapMergeContract E L e mergedTaps) R) :
    inRange n ∧
      shave = true ∧
      Honours E (tapMergeContract E L e mergedTaps) ∧
      TreeNodeReady E (tapMergeContract E L e mergedTaps) ∧
      R.toffoli = 0 ∧
      (tapMergeContract E L e mergedTaps).toffoli = 0 ∧
      Multiset.card (tapMergeContract E L e mergedTaps).rotations =
        tapMergeRotations mergedTaps.length ∧
      Multiset.card (tapMergeContract E L ePerSite siteTaps).rotations =
        tapMergeRotations siteTaps.length ∧
      Multiset.card (tapMergeContract E L e mergedTaps).rotations <
        Multiset.card (tapMergeContract E L ePerSite siteTaps).rotations ∧
      R.peakQubits = L.card ∧
      R.peakQubits =
        (tapMergeContract E L ePerSite siteTaps).peak
          (tapMergeContract E L ePerSite siteTaps).inLive ∧
      R.tExact =
        ((rotationAnglesM (.unitary (tapScheduleCircuit mergedTaps))).map E.tOfAngle).sum ∧
      R.errorItems = e := by
  have hshave : shave = true := by
    simpa [tapMergeAdmissible] using hadm
  have hhon := honours_tapMergeContract E L e mergedTaps hL_merged herr
  have htof : (tapMergeContract E L e mergedTaps).toffoli = 0 :=
    toffoliCount_tapScheduleCircuit E.negation mergedTaps
  have hrot_m : Multiset.card (tapMergeContract E L e mergedTaps).rotations =
      tapMergeRotations mergedTaps.length :=
    card_rotationAnglesM_tapScheduleCircuit mergedTaps
  have hrot_s : Multiset.card (tapMergeContract E L ePerSite siteTaps).rotations =
      tapMergeRotations siteTaps.length :=
    card_rotationAnglesM_tapScheduleCircuit siteTaps
  have hrot_lt : Multiset.card (tapMergeContract E L e mergedTaps).rotations <
      Multiset.card (tapMergeContract E L ePerSite siteTaps).rotations := by
    rw [hrot_m, hrot_s]
    exact tapMerge_rotations_lt hlt
  have hpk_m : (tapMergeContract E L e mergedTaps).peak L = L.card :=
    peak_tapScheduleCircuit E.negation mergedTaps L hL_merged
  have hpk_s : (tapMergeContract E L ePerSite siteTaps).peak L = L.card :=
    peak_tapScheduleCircuit E.negation siteTaps L hL_site
  have htex : (tapMergeContract E L e mergedTaps).tExact =
      ((rotationAnglesM (.unitary (tapScheduleCircuit mergedTaps))).map E.tOfAngle).sum := by
    show E.tOfToffoli * (toffoliCount E.negation (.unitary (tapScheduleCircuit mergedTaps)) : ℚ) +
      ((rotationAnglesM (.unitary (tapScheduleCircuit mergedTaps))).map E.tOfAngle).sum = _
    rw [toffoliCount_tapScheduleCircuit, Nat.cast_zero, mul_zero, zero_add]
  exact ⟨hn,
    hshave,
    hhon,
    ⟨hhon, rfl, rfl⟩,
    hR.toffoli_eq.symm.trans htof,
    htof,
    hrot_m,
    hrot_s,
    hrot_lt,
    hR.peak_eq.symm.trans hpk_m,
    (hR.peak_eq.symm.trans hpk_m).trans hpk_s.symm,
    hR.tExact_eq.symm.trans htex,
    hR.err_eq.symm⟩

end ForShor.Lowering.Tree
