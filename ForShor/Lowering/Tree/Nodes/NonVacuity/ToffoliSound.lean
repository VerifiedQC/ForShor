import ForShor.Lowering.Tree.Nodes.ToffoliSound
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Concrete non-vacuity witnesses for `ForShor.Lowering.Tree.Nodes.ToffoliSound`

Instantiates `ancillaFree7T_eq_ccx`, `andCompute4T_eq_and`,
`cleanHelper4TCompute_eq_ccx_with_and`, and the negative control
`and_compute_with_s_not_and` (`AndCompute4TWrongSRefuted`) on explicit basis
states of `Shor.Model.qs` at ground wires `(0, 1, 2, 3)` and `(0, 1, 16383, 16384)`.
-/

namespace ForShor.Lowering.Tree.NonVacuityToffoliSound

open Shor ForShor.Lowering.Tree ForShor.Lowering.Tree.ToffoliClaims

abbrev B := Shor.Model.qs.Basis

/-- Both controls `c₁, c₂` set, all other wires zero. -/
noncomputable def bCtrl2 (c₁ c₂ : ℕ) : B :=
  wset (qs := Shor.Model.qs) c₂ true (wset (qs := Shor.Model.qs) c₁ true (RegEncoding.zero : B))

/-- Controls `c₁, c₂` and target `t` set, helper `h` clear. -/
noncomputable def bCtrl2Target (c₁ c₂ t : ℕ) : B :=
  wset (qs := Shor.Model.qs) t true (bCtrl2 c₁ c₂)

theorem bits_bCtrl2 {c₁ c₂ h : ℕ} (h12 : c₁ ≠ c₂) (h1h : c₁ ≠ h) (h2h : c₂ ≠ h) :
    RegEncoding.bit c₁ (bCtrl2 c₁ c₂) = true ∧
    RegEncoding.bit c₂ (bCtrl2 c₁ c₂) = true ∧
    RegEncoding.bit h (bCtrl2 c₁ c₂) = false := by
  unfold bCtrl2
  refine ⟨?_, ?_, ?_⟩
  · rw [bit_wset_ne (qs := Shor.Model.qs) h12, bit_wset_self (qs := Shor.Model.qs)]
  · rw [bit_wset_self (qs := Shor.Model.qs)]
  · rw [bit_wset_ne (qs := Shor.Model.qs) h2h.symm,
        bit_wset_ne (qs := Shor.Model.qs) h1h.symm, RegEncoding.bit_zero]

/-- **C1 witness (clear state):** `toffoliAncillaFree7T 0 1 2` on `|0⟩`. -/
theorem nv_ancillaFree7T_zero :
    LowerGateClass.evalL (qs := Shor.Model.qs) (toffoliAncillaFree7T 0 1 2)
        (Shor.Model.qs.ket (RegEncoding.zero : B))
      = Shor.Model.qs.ket (toffoliBasis 0 1 2 (RegEncoding.zero : B)) :=
  ForShor.Lowering.Tree.ancillaFree7T_eq_ccx (by decide) (by decide) (by decide)
    Shor.Model.qs (RegEncoding.zero : B)

/-- **C1 witness (dirty target):** `toffoliAncillaFree7T 0 1 2` on `|1, 1, 1⟩`. -/
theorem nv_ancillaFree7T_set :
    LowerGateClass.evalL (qs := Shor.Model.qs) (toffoliAncillaFree7T 0 1 2)
        (Shor.Model.qs.ket (bCtrl2Target 0 1 2))
      = Shor.Model.qs.ket (toffoliBasis 0 1 2 (bCtrl2Target 0 1 2)) :=
  ForShor.Lowering.Tree.ancillaFree7T_eq_ccx (by decide) (by decide) (by decide)
    Shor.Model.qs (bCtrl2Target 0 1 2)

/-- **C1 witness at `n = 16384` wire:** `toffoliAncillaFree7T 0 1 16383`. -/
theorem nv_ancillaFree7T_16383 :
    LowerGateClass.evalL (qs := Shor.Model.qs) (toffoliAncillaFree7T 0 1 16383)
        (Shor.Model.qs.ket (bCtrl2Target 0 1 16383))
      = Shor.Model.qs.ket (toffoliBasis 0 1 16383 (bCtrl2Target 0 1 16383)) :=
  ForShor.Lowering.Tree.ancillaFree7T_eq_ccx (by decide) (by decide) (by decide)
    Shor.Model.qs (bCtrl2Target 0 1 16383)

/-- **C2 witness:** `andCompute4T 0 1 2` on `|1, 1, 0⟩` writes `1` into wire `2`. -/
theorem nv_andCompute4T_set :
    LowerGateClass.evalL (qs := Shor.Model.qs) (andCompute4T 0 1 2)
        (Shor.Model.qs.ket (bCtrl2 0 1))
      = Shor.Model.qs.ket (RegEncoding.writeNat (qubitReg 2)
          (if RegEncoding.bit 0 (bCtrl2 0 1) && RegEncoding.bit 1 (bCtrl2 0 1) then 1 else 0)
          (bCtrl2 0 1)) := by
  have hb := bits_bCtrl2 (c₁ := 0) (c₂ := 1) (h := 2) (by decide) (by decide) (by decide)
  exact ForShor.Lowering.Tree.andCompute4T_eq_and 0 1 2 Shor.Model.qs (bCtrl2 0 1)
    (by decide) (by decide) (by decide) hb.2.2

/-- **C3 witness:** `toffoliCleanHelper4TCompute 0 1 3 2` on `|1, 1, 0⟩`. -/
theorem nv_cleanHelper4TCompute_set :
    LowerGateClass.evalL (qs := Shor.Model.qs) (toffoliCleanHelper4TCompute 0 1 3 2)
        (Shor.Model.qs.ket (bCtrl2 0 1))
      = Shor.Model.qs.ket (RegEncoding.writeNat (qubitReg 3)
          (if RegEncoding.bit 0 (bCtrl2 0 1) && RegEncoding.bit 1 (bCtrl2 0 1) then 1 else 0)
          (toffoliBasis 0 1 2 (bCtrl2 0 1))) := by
  have hb := bits_bCtrl2 (c₁ := 0) (c₂ := 1) (h := 3) (by decide) (by decide) (by decide)
  exact ForShor.Lowering.Tree.cleanHelper4TCompute_eq_ccx_with_and 0 1 3 2 Shor.Model.qs
    (bCtrl2 0 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb.2.2

/-- **Negative control (`AndCompute4TWrongSRefuted`):** with `S` in place of `S†` the compute
differs from the AND on an explicit clear-helper basis state (`bCtrl2 0 1`). -/
def AndCompute4TWrongSRefuted (a b h : ℕ) : Prop :=
  ∃ (bs : (Shor.Model.qs).Basis), RegEncoding.bit h bs = false ∧
    LowerGateClass.evalL (qs := Shor.Model.qs) (andCompute4TWrongS a b h) (Shor.Model.qs.ket bs)
      ≠ Shor.Model.qs.ket (RegEncoding.writeNat (qubitReg h)
          (if RegEncoding.bit a bs && RegEncoding.bit b bs then 1 else 0) bs)

theorem nv_and_compute_with_s_refuted : AndCompute4TWrongSRefuted 0 1 2 := by
  obtain ⟨h0, h1, h2⟩ := bits_bCtrl2 (c₁ := 0) (c₂ := 1) (h := 2) (by decide) (by decide) (by decide)
  exact ⟨bCtrl2 0 1, h2,
    (and_compute_with_s_not_and (qs := Shor.Model.qs) ⟨by decide, by decide, by decide⟩
      (bCtrl2 0 1) h0 h1 h2).2⟩

#print axioms ForShor.Lowering.Tree.ancillaFree7T_eq_ccx
#print axioms ForShor.Lowering.Tree.andCompute4T_eq_and
#print axioms ForShor.Lowering.Tree.cleanHelper4TCompute_eq_ccx_with_and
#print axioms ForShor.Lowering.Tree.ToffoliClaims.ancillaFree7T_eq_ccx
#print axioms ForShor.Lowering.Tree.ToffoliClaims.andCompute4T_eq_and
#print axioms ForShor.Lowering.Tree.ToffoliClaims.cleanHelper4TCompute_eq_ccx_with_and
#print axioms ForShor.Lowering.Tree.ToffoliClaims.and_compute_with_s_not_and
#print axioms nv_ancillaFree7T_zero
#print axioms nv_ancillaFree7T_set
#print axioms nv_ancillaFree7T_16383
#print axioms nv_andCompute4T_set
#print axioms nv_cleanHelper4TCompute_set
#print axioms nv_and_compute_with_s_refuted

end ForShor.Lowering.Tree.NonVacuityToffoliSound
