import ForShor.Lowering.Tree.Nodes.ToffoliVariant
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Concrete witnesses for the dirty-target Toffoli variants

Ground wires, ground live sets at the two ends of the release's width range and
at `n = 2048`, and a cost environment that prices a `T`-angle at one T and a
Clifford angle at zero (`ET` below), so the seven-T and four-T claims come out
as literals.

The semantic negative control — the four-T compute with `S` in place of `S†` is
not the AND — belongs with the semantic claims and is not witnessed here; what
is witnessed here is the cost negative: the seven rotations are counted, not
assumed, so a circuit with one fewer rotation has a different count.

This module imports the standard model, so it is a root of its own, outside the
closure of `ForShor.Lowering.Tree`.
-/

namespace ForShor.Lowering.Tree.NonVacuityToffoli

open Shor

/-- A cost environment that prices a `T`-angle at one T, a Clifford phase at
zero, and a Toffoli at four T. Every ledger is sound, as in `NV.E0`: the error
half is not what these witnesses are about. -/
def ET : CostEnv where
  negation := .oneQubit
  tOfAngle := fun a => if a = 1 / 4 ∨ a = -(1 / 4) then 1 else 0
  tOfToffoli := 4
  tOfAngle_neg := by
    intro a
    have h : (-a = 1 / 4 ∨ -a = -(1 / 4)) ↔ (a = 1 / 4 ∨ a = -(1 / 4)) := by
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    exact if_congr h rfl rfl
  errSound := fun _ _ => True
  errSound_id := trivial
  errSound_exact := fun _ => trivial
  errSound_seq := fun _ _ => trivial
  errSound_adj := fun _ _ => trivial

theorem ET_T : ET.tOfAngle (1 / 4) = 1 := by norm_num [ET]

theorem ET_S : ET.tOfAngle (1 / 2) = 0 := by norm_num [ET]

/-! ## The literals -/

/-- **Seven T**, at ground wires. -/
theorem nv_tExact_7 :
    ET.tOfToffoli * (toffoliCount ET.negation (.unitary (toffoliAncillaFree7T 0 1 2)) : ℚ)
        + ((rotationAnglesM (.unitary (toffoliAncillaFree7T 0 1 2))).map ET.tOfAngle).sum = 7 :=
  tExact_ancillaFree7T ET 0 1 2 ET_T

/-- **Four T**, at ground wires. -/
theorem nv_tExact_4 :
    ET.tOfToffoli
          * (toffoliCount ET.negation (.unitary (toffoliCleanHelper4TCompute 0 1 3 2)) : ℚ)
        + ((rotationAnglesM (.unitary (toffoliCleanHelper4TCompute 0 1 3 2))).map
            ET.tOfAngle).sum = 4 :=
  tExact_cleanHelper4TCompute ET 0 1 3 2 ET_T ET_S

/-- **The cost negative**: the count is the circuit's own. Seven rotations, not
six — dropping one would change the number. -/
theorem nv_seven_not_six :
    Multiset.card (rotationAnglesM (.unitary (toffoliAncillaFree7T 0 1 2))) ≠ 6 := by
  rw [card_rotations_ancillaFree7T]
  decide

/-- The clean-helper compute charges five rotations, of which exactly one is the
Clifford `S†`: four T. -/
theorem nv_five_rotations :
    Multiset.card (rotationAnglesM (.unitary (toffoliCleanHelper4TCompute 0 1 3 2))) = 5 :=
  card_rotations_cleanHelper4TCompute 0 1 3 2

/-! ## Ground widths -/

/-- `ΔQ = 0` at `n = 128`. -/
theorem nv_peak_128 :
    MLowGate.peakQubitsFor ET.negation (.unitary (toffoliAncillaFree7T 0 1 2))
        (Finset.range 128) = 128 := by
  rw [peak_ancillaFree7T ET.negation 0 1 2 (Finset.range 128) (by simp) (by simp) (by simp),
    Finset.card_range]

/-- `ΔQ = 0` at `n = 2048`. -/
theorem nv_peak_2048 :
    MLowGate.peakQubitsFor ET.negation (.unitary (toffoliAncillaFree7T 0 1 2))
        (Finset.range 2048) = 2048 := by
  rw [peak_ancillaFree7T ET.negation 0 1 2 (Finset.range 2048) (by simp) (by simp) (by simp),
    Finset.card_range]

/-- `ΔQ = 0` at `n = 16384`. -/
theorem nv_peak_16384 :
    MLowGate.peakQubitsFor ET.negation (.unitary (toffoliAncillaFree7T 0 1 2))
        (Finset.range 16384) = 16384 := by
  rw [peak_ancillaFree7T ET.negation 0 1 2 (Finset.range 16384) (by simp) (by simp) (by simp),
    Finset.card_range]

/-- `ΔQ = +1` at `n = 128`: one clean helper live beside the live set. -/
theorem nv_peak_helper_128 :
    MLowGate.peakQubitsFor ET.negation (.unitary (toffoliCleanHelper4TCompute 0 1 200 2))
        (insert 200 (Finset.range 128)) = 129 := by
  rw [peak_cleanHelper4TCompute ET.negation 0 1 200 2 (Finset.range 128) (by simp) (by simp)
    (by simp) (by simp), Finset.card_range]

/-- `ΔQ = +1` at `n = 16384`. -/
theorem nv_peak_helper_16384 :
    MLowGate.peakQubitsFor ET.negation (.unitary (toffoliCleanHelper4TCompute 0 1 20000 2))
        (insert 20000 (Finset.range 16384)) = 16385 := by
  rw [peak_cleanHelper4TCompute ET.negation 0 1 20000 2 (Finset.range 16384) (by simp) (by simp)
    (by simp) (by simp), Finset.card_range]

/-! ## The nodes at ground contexts -/

/-- Ground wires: controls `0`, `1`, target `2`, helper `3`. -/
def W : TofWires where
  a := fun _ => 0
  b := fun _ => 1
  t := fun _ => 2
  h := fun _ => 3

/-- A ground context at width `n`, with the first `n` qubits live. -/
def ctxAt (n : ℕ) (h : inRange n) : Ctx :=
  { live := Finset.range n, n := n, hn := h }

/-- The ancilla-free node honours its contract at `n = 128`. -/
theorem nv_node_128 (p : Params) :
    Honours ET (ancillaFree7TContract ET W p (ctxAt 128 inRange_min)).toCoreContract :=
  node_sound_toffoli_ancilla_free_7t ET W (fun _ _ _ => trivial) p (ctxAt 128 inRange_min)
    ⟨by simp [ctxAt, W], by simp [ctxAt, W], by simp [ctxAt, W]⟩

/-- The ancilla-free node honours its contract at `n = 16384`. -/
theorem nv_node_16384 (p : Params) :
    Honours ET (ancillaFree7TContract ET W p (ctxAt 16384 inRange_max)).toCoreContract :=
  node_sound_toffoli_ancilla_free_7t ET W (fun _ _ _ => trivial) p (ctxAt 16384 inRange_max)
    ⟨by simp [ctxAt, W], by simp [ctxAt, W], by simp [ctxAt, W]⟩

/-- The clean-helper node honours its contract, up to the uncompute, at
`n = 128`. -/
theorem nv_node_helper_128 (p : Params) :
    Honours ET (cleanHelper4TComputeContract ET W p (ctxAt 128 inRange_min)).toCoreContract :=
  node_sound_toffoli_clean_helper_4t_compute ET W (fun _ _ _ _ => trivial) p
    (ctxAt 128 inRange_min)
    ⟨by simp [ctxAt, W], by simp [ctxAt, W], by simp [ctxAt, W], by simp [ctxAt, W]⟩

end ForShor.Lowering.Tree.NonVacuityToffoli
