/-
Provenance (VE-P18 promotion). `sf_runs/VE-P18/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2d`
at 583ae4898, $14.33; check-final PASS 4/4, every target kernel-checked, axioms [propext, Classical.choice,
Quot.sound]; sf-judge and both reference judges faithful; transcript clean; non-vacuity in the run's
`lean/NonVacuity.lean`). Claims: C0 `QFTRevOpModelClaim`, C1 `PgQFTExactClaim` (exact at b ≥ n+1), C2
`PgQFTTruncClaim` (main: IF's parity-gradient QFT within π·census, centred), C3 `PgQFTAdjClaim`. Verbatim except:
reference-name aliases in `Shor.VE2.Reference` (`packages/VE-P18/_judge/Reference.lean`) and pinned `#guard_msgs`
axiom checks appended. Gate-level helper lemmas live in `namespace Shor` with the `sf_` prefix.
-/
import ForShor.Extensions.VE2.GradQFT
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Registers
import ForShor.ShorVerification.Model.Standard.Blocks

/-!
# Final: VE-P18 (pgQFT), assembled from node files (see lean/assemble_notes.md).
All nodes proved (no sorry).
-/

-- BLOCK A: nodes/LayerA2.lean 17-688 (ISO + Layer A + N6-N8)
namespace Shor

section BasisLevel
variable {Basis : Type _} [RegEncoding Basis]

theorem sf_bit_writeNat_qubitReg_zero (q : ℕ) (b : Basis) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 0 b) = false := by
  have h1 := RegEncoding.toNat_writeNat_of_lt (qubitReg q) 0 b (by simp [ASize])
  have h := RegEncoding.bit_eq_testBit_toNat (qubitReg q)
    (RegEncoding.writeNat (qubitReg q) 0 b) (⟨0, by simp⟩ : Fin (regSize (qubitReg q)))
  rw [h1] at h
  simpa [qubitReg, Reg.singleton, Reg.get, regSize, Reg.width] using h

theorem sf_bit_writeNat_qubitReg_one (q : ℕ) (b : Basis) :
    RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 1 b) = true := by
  have h1 := RegEncoding.toNat_writeNat_of_lt (qubitReg q) 1 b (by simp [ASize])
  have h := RegEncoding.bit_eq_testBit_toNat (qubitReg q)
    (RegEncoding.writeNat (qubitReg q) 1 b) (⟨0, by simp⟩ : Fin (regSize (qubitReg q)))
  rw [h1] at h
  simpa [qubitReg, Reg.singleton, Reg.get, regSize, Reg.width] using h

theorem sf_bit_writeNat_qubitReg_ne (q p v : ℕ) (b : Basis) (hp : p ≠ q) :
    RegEncoding.bit p (RegEncoding.writeNat (qubitReg q) v b) = RegEncoding.bit p b := by
  apply RegEncoding.bit_writeNat_out
  simpa [qubitReg, Reg.singleton] using hp

theorem sf_bit_cnotBasis_of_ne_target (c t p : ℕ) (b : Basis) (hp : p ≠ t) :
    RegEncoding.bit p (cnotBasis c t b) = RegEncoding.bit p b := by
  unfold cnotBasis
  split_ifs
  · rfl
  · exact sf_bit_writeNat_qubitReg_ne _ _ _ _ hp
  · exact sf_bit_writeNat_qubitReg_ne _ _ _ _ hp
  · rfl

theorem sf_bit_cnotBasis_ctrl (c t : ℕ) (b : Basis) :
    RegEncoding.bit c (cnotBasis c t b) = RegEncoding.bit c b := by
  by_cases hct : c = t
  · simp [cnotBasis, hct]
  · exact sf_bit_cnotBasis_of_ne_target c t c b hct

theorem sf_bit_cnotBasis_target (c t : ℕ) (b : Basis) (hct : c ≠ t) :
    RegEncoding.bit t (cnotBasis c t b) =
      xor (RegEncoding.bit c b) (RegEncoding.bit t b) := by
  unfold cnotBasis
  simp only [hct, ite_false]
  cases hc : RegEncoding.bit c b <;> cases ht : RegEncoding.bit t b <;>
    simp [sf_bit_writeNat_qubitReg_zero, sf_bit_writeNat_qubitReg_one, ht]

theorem sf_cnotBasis_involutive (c t : ℕ) (b : Basis) :
    cnotBasis c t (cnotBasis c t b) = b := by
  by_cases hct : c = t
  · simp [cnotBasis, hct]
  · apply RegEncoding.basis_ext
    intro q
    by_cases hqt : q = t
    · subst hqt
      rw [sf_bit_cnotBasis_target c q _ hct, sf_bit_cnotBasis_ctrl,
        sf_bit_cnotBasis_target c q _ hct]
      cases RegEncoding.bit c b <;> cases RegEncoding.bit q b <;> rfl
    · rw [sf_bit_cnotBasis_of_ne_target c t q _ hqt, sf_bit_cnotBasis_of_ne_target c t q _ hqt]

theorem sf_cnotBasis_injective (c t : ℕ) :
    Function.Injective (cnotBasis c t : Basis → Basis) := by
  intro a b h
  rw [← sf_cnotBasis_involutive c t a, h, sf_cnotBasis_involutive]

end BasisLevel


section GateLevel
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem sf_evalL_zero (L : LowGate) :
    LowerGateClass.evalL L (0 : qs.State) = 0 := by
  simpa using LowerGateClass.evalL_smul (qs := qs) L (0 : ℂ) 0

/-- Preservation of inner products on kets extends to all states (sesquilinearity). -/
theorem sf_inner_evalL_of_ket (L : LowGate)
    (hk : ∀ b b' : qs.Basis, inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b'))
    (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL L ψ) (LowerGateClass.evalL L φ) = inner ℂ ψ φ := by
  have hket : ∀ b φ, inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L φ) = inner ℂ (qs.ket b) φ := by
    intro b φ
    refine qs.state_induction (fun φ => inner ℂ (LowerGateClass.evalL L (qs.ket b))
      (LowerGateClass.evalL L φ) = inner ℂ (qs.ket b) φ) ?_ ?_ ?_ ?_ φ
    · simp [sf_evalL_zero L]
    · intro ψ φ hψ hφ
      rw [LowerGateClass.evalL_add, inner_add_right, inner_add_right, hψ, hφ]
    · intro a ψ hψ
      rw [LowerGateClass.evalL_smul, inner_smul_right, inner_smul_right, hψ]
    · exact hk b
  refine qs.state_induction (fun ψ => ∀ φ, inner ℂ (LowerGateClass.evalL L ψ)
    (LowerGateClass.evalL L φ) = inner ℂ ψ φ) ?_ ?_ ?_ ?_ ψ φ
  · intro φ; simp [sf_evalL_zero L]
  · intro ψ ψ' hψ hψ' φ
    rw [LowerGateClass.evalL_add, inner_add_left, inner_add_left, hψ, hψ']
  · intro a ψ hψ φ
    rw [LowerGateClass.evalL_smul, inner_smul_left, inner_smul_left, hψ]
  · exact hket

theorem sf_norm_evalL_of_inner (L : LowGate)
    (h : ∀ ψ φ : qs.State, inner ℂ (LowerGateClass.evalL L ψ) (LowerGateClass.evalL L φ)
      = inner ℂ ψ φ) (φ : qs.State) :
    ‖LowerGateClass.evalL L φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (LowerGateClass.evalL L φ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) φ, h]

/-- CNOT preserves inner products (no `c ≠ t` needed: `CNOT c c` acts as the identity). -/
theorem sf_inner_evalL_CNOT (c t : ℕ) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL (LowGate.CNOT c t) ψ)
        (LowerGateClass.evalL (LowGate.CNOT c t) φ) = inner ℂ ψ φ := by
  refine sf_inner_evalL_of_ket _ ?_ ψ φ
  intro b b'
  rw [LowerGateClass.evalL_CNOT_ket, LowerGateClass.evalL_CNOT_ket]
  by_cases hb : b = b'
  · subst hb; rw [qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
  · have : cnotBasis c t b ≠ cnotBasis c t b' := fun h => hb (sf_cnotBasis_injective c t h)
    rw [qs.ket_inner_eq_zero_of_ne this, qs.ket_inner_eq_zero_of_ne hb]

theorem sf_norm_evalL_CNOT (c t : ℕ) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.CNOT c t) ψ‖ = ‖ψ‖ :=
  sf_norm_evalL_of_inner _ (sf_inner_evalL_CNOT c t) ψ

/-- `H q` preserves inner products of kets. -/
theorem sf_H_ket_inner (q : ℕ) (b b' : qs.Basis) :
    inner ℂ (LowerGateClass.evalL (LowGate.H q) (qs.ket b))
        (LowerGateClass.evalL (LowGate.H q) (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b') := by
  rw [LowerGateClass.evalL_H_ket, LowerGateClass.evalL_H_ket]
  set b0 := RegEncoding.writeNat (qubitReg q) 0 b with hb0
  set b1 := RegEncoding.writeNat (qubitReg q) 1 b with hb1
  set c0 := RegEncoding.writeNat (qubitReg q) 0 b' with hc0
  set c1 := RegEncoding.writeNat (qubitReg q) 1 b' with hc1
  have hq0 : RegEncoding.bit q b0 = false := sf_bit_writeNat_qubitReg_zero q b
  have hq1 : RegEncoding.bit q b1 = true := sf_bit_writeNat_qubitReg_one q b
  have hr0 : RegEncoding.bit q c0 = false := sf_bit_writeNat_qubitReg_zero q b'
  have hr1 : RegEncoding.bit q c1 = true := sf_bit_writeNat_qubitReg_one q b'
  have h01 : b0 ≠ c1 := fun h => by rw [h, hr1] at hq0; exact Bool.noConfusion hq0
  have h10 : b1 ≠ c0 := fun h => by rw [h, hr0] at hq1; exact Bool.noConfusion hq1
  have h0 : b0 ≠ b1 := fun h => by rw [h, hq1] at hq0; exact Bool.noConfusion hq0
  -- E : agreement away from q
  by_cases hE : ∀ p, p ≠ q → RegEncoding.bit p b = RegEncoding.bit p b'
  · have e0 : b0 = c0 := by
      apply RegEncoding.basis_ext; intro p
      by_cases hp : p = q
      · subst hp; rw [hq0, hr0]
      · rw [hb0, hc0, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp]
        exact hE p hp
    have e1 : b1 = c1 := by
      apply RegEncoding.basis_ext; intro p
      by_cases hp : p = q
      · subst hp; rw [hq1, hr1]
      · rw [hb1, hc1, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp]
        exact hE p hp
    have i00 : inner ℂ (qs.ket b0) (qs.ket c0) = 1 := qs.ket_inner_eq_of_eq e0
    have i11 : inner ℂ (qs.ket b1) (qs.ket c1) = 1 := qs.ket_inner_eq_of_eq e1
    have i01 : inner ℂ (qs.ket b0) (qs.ket c1) = 0 := qs.ket_inner_eq_zero_of_ne h01
    have i10 : inner ℂ (qs.ket b1) (qs.ket c0) = 0 := qs.ket_inner_eq_zero_of_ne h10
    have hh2 : ((1 / Real.sqrt (2 : ℝ) : ℂ)) * ((1 / Real.sqrt (2 : ℝ) : ℂ)) = 1 / 2 := by
      have : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast this
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      field_simp
      rw [h2]
    have hconj : (starRingEnd ℂ) ((1 / Real.sqrt (2 : ℝ) : ℂ)) = ((1 / Real.sqrt (2 : ℝ) : ℂ)) := by
      simp only [map_div₀, map_one, Complex.conj_ofReal]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, i00, i11, i01,
      i10, hconj]
    by_cases hbb : b = b'
    · subst hbb
      rw [qs.ket_inner_eq_of_eq rfl]
      cases RegEncoding.bit q b <;> simp <;> linear_combination 2 * hh2
    · have hbit : RegEncoding.bit q b ≠ RegEncoding.bit q b' := by
        intro h
        apply hbb
        apply RegEncoding.basis_ext; intro p
        by_cases hp : p = q
        · subst hp; exact h
        · exact hE p hp
      rw [qs.ket_inner_eq_zero_of_ne hbb]
      cases h1 : RegEncoding.bit q b <;> cases h2 : RegEncoding.bit q b' <;>
        rw [h1, h2] at hbit <;> simp at hbit <;> simp
  · have n00 : b0 ≠ c0 := fun e => hE (fun p hp => by
      have := congrArg (RegEncoding.bit p) e
      rwa [hb0, hc0, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp,
        sf_bit_writeNat_qubitReg_ne _ _ _ _ hp] at this) |>.elim
    have n11 : b1 ≠ c1 := fun e => hE (fun p hp => by
      have := congrArg (RegEncoding.bit p) e
      rwa [hb1, hc1, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp,
        sf_bit_writeNat_qubitReg_ne _ _ _ _ hp] at this) |>.elim
    have hbb : b ≠ b' := fun e => hE (fun p _ => by rw [e])
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      qs.ket_inner_eq_zero_of_ne n00, qs.ket_inner_eq_zero_of_ne n11,
      qs.ket_inner_eq_zero_of_ne h01, qs.ket_inner_eq_zero_of_ne h10,
      qs.ket_inner_eq_zero_of_ne hbb]
    simp

/-- `H q` preserves inner products. -/
theorem sf_inner_evalL_H (q : ℕ) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL (LowGate.H q) ψ)
        (LowerGateClass.evalL (LowGate.H q) φ) = inner ℂ ψ φ :=
  sf_inner_evalL_of_ket _ (sf_H_ket_inner q) ψ φ

theorem sf_norm_evalL_H (q : ℕ) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.H q) ψ‖ = ‖ψ‖ :=
  sf_norm_evalL_of_inner _ (sf_inner_evalL_H q) ψ

theorem sf_inner_evalL_Phase (q : ℕ) (θ : Angle) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL (LowGate.Phase q θ) ψ)
        (LowerGateClass.evalL (LowGate.Phase q θ) φ) = inner ℂ ψ φ := by
  refine sf_inner_evalL_of_ket _ ?_ ψ φ
  intro b b'
  have hs : ∀ b : qs.Basis, LowerGateClass.evalL (LowGate.Phase q θ) (qs.ket b)
      = (if RegEncoding.bit q b then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
          else 1) • qs.ket b := by
    intro b; rw [LowerGateClass.evalL_Phase_ket]; split_ifs <;> simp
  have hu : ∀ c : Bool, (if c then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
      else 1) * (starRingEnd ℂ) (if c then Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
      else 1) = 1 := by
    intro c
    rw [Complex.mul_conj']
    cases c <;> simp [Complex.norm_exp_ofReal_mul_I]
  rw [hs, hs]
  by_cases hb : b = b'
  · subst hb
    simp only [inner_smul_left, inner_smul_right]
    have := hu (RegEncoding.bit q b)
    rw [qs.ket_inner_eq_of_eq rfl]
    linear_combination this
  · rw [inner_smul_left, inner_smul_right, qs.ket_inner_eq_zero_of_ne hb]; simp

theorem sf_norm_evalL_Phase (q : ℕ) (θ : Angle) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.Phase q θ) ψ‖ = ‖ψ‖ :=
  sf_norm_evalL_of_inner _ (sf_inner_evalL_Phase q θ) ψ

/-- The isometric fragment: generated by `id`, `Phase`, `CNOT`, `H` under `;;`. -/
inductive sf_IsoFrag : LowGate → Prop
  | id : sf_IsoFrag LowGate.id
  | phase (q : ℕ) (θ : Angle) : sf_IsoFrag (LowGate.Phase q θ)
  | cnot (c t : ℕ) : sf_IsoFrag (LowGate.CNOT c t)
  | h (q : ℕ) : sf_IsoFrag (LowGate.H q)
  | seq {U V : LowGate} : sf_IsoFrag U → sf_IsoFrag V → sf_IsoFrag (U ;; V)

theorem sf_norm_evalL_IsoFrag {L : LowGate} (hL : sf_IsoFrag L) (ψ : qs.State) :
    ‖LowerGateClass.evalL L ψ‖ = ‖ψ‖ := by
  induction hL generalizing ψ with
  | id => rw [LowerGateClass.evalL_id]
  | phase q θ => exact sf_norm_evalL_Phase q θ ψ
  | cnot c t => exact sf_norm_evalL_CNOT c t ψ
  | h q => exact sf_norm_evalL_H q ψ
  | seq _ _ ihU ihV => rw [LowerGateClass.evalL_seq, ihV, ihU]

end GateLevel

end Shor

namespace Shor.VE2.GradQFT

open Shor

/-! ## Layer A: generic semantics -/

section LayerA
variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

/-- `e^{iπ r}`. -/
noncomputable def sf_ex (r : ℝ) : ℂ := Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I)

/-- `Iso L`: `E L` preserves norms. -/
def sf_Iso (L : LowGate) : Prop := ∀ ψ : qs.State, ‖LowerGateClass.evalL L ψ‖ = ‖ψ‖

/-- `Surj L`: `E L` is surjective. -/
def sf_Surj (L : LowGate) : Prop := ∀ ψ : qs.State, ∃ φ, LowerGateClass.evalL L φ = ψ

/-- `Ins s ε T F`: the full circuit `F` is within `ε` of `s` times the truncated circuit `T`. -/
def sf_Ins (s : ℂ) (ε : ℝ) (T F : LowGate) : Prop :=
  ∀ ψ : qs.State, ‖LowerGateClass.evalL F ψ - s • LowerGateClass.evalL T ψ‖ ≤ ε * ‖ψ‖

variable {qs}

/-- N1. The gate fragment closure. `sf_IsoFrag` (ISO.lean) is the fragment `id, ;;, H, CNOT, Phase`. -/
theorem sf_Frag_negGrad (ks : List ℕ) (p : ℕ) : sf_IsoFrag (negGrad ks p) := by
  induction ks generalizing p with
  | nil => exact sf_IsoFrag.id
  | cons q ks ih => exact sf_IsoFrag.seq (sf_IsoFrag.phase _ _) (ih _)
theorem sf_Frag_sLayer (ks : List ℕ) : sf_IsoFrag (sLayer ks) := by
  induction ks with
  | nil => exact sf_IsoFrag.id
  | cons q ks ih => exact sf_IsoFrag.seq (sf_IsoFrag.phase _ _) ih
theorem sf_Frag_fanout (c : ℕ) (ks : List ℕ) : sf_IsoFrag (fanout c ks) := by
  induction ks with
  | nil => exact sf_IsoFrag.id
  | cons q ks ih => exact sf_IsoFrag.seq (sf_IsoFrag.cnot _ _) ih
theorem sf_Frag_unfanout (c : ℕ) (ks : List ℕ) : sf_IsoFrag (unfanout c ks) := by
  induction ks with
  | nil => exact sf_IsoFrag.id
  | cons q ks ih => exact sf_IsoFrag.seq ih (sf_IsoFrag.cnot _ _)
theorem sf_Frag_rows (b : ℕ) (ws : List ℕ) : sf_IsoFrag (rows b ws) := by
  induction ws with
  | nil => exact sf_IsoFrag.id
  | cons q rest ih =>
    simp only [rows]
    exact sf_IsoFrag.seq (sf_IsoFrag.h _) (sf_IsoFrag.seq (sf_Frag_fanout _ _)
      (sf_IsoFrag.seq (sf_Frag_negGrad _ _) (sf_IsoFrag.seq (sf_Frag_unfanout _ _) ih)))
theorem sf_Frag_pgQFT (ws : List ℕ) (b : ℕ) : sf_IsoFrag (pgQFT ws b) := by
  unfold pgQFT
  exact sf_IsoFrag.seq (sf_Frag_sLayer _) (sf_IsoFrag.seq (sf_Frag_negGrad _ _)
    (sf_IsoFrag.seq (sf_Frag_rows _ _) (sf_IsoFrag.seq (sf_Frag_sLayer _) (sf_Frag_negGrad _ _))))

/-- N2a. `E L` as a linear map. -/
noncomputable def sf_evalLin (L : LowGate) : qs.State →ₗ[ℂ] qs.State where
  toFun := LowerGateClass.evalL L
  map_add' := fun ψ φ => LowerGateClass.evalL_add L ψ φ
  map_smul' := fun a ψ => LowerGateClass.evalL_smul L a ψ

/-- N2b. Two additive-homogeneous maps agreeing on kets agree everywhere. -/
theorem sf_ext_of_ket {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (f g : qs.State → qs.State)
    (fadd : ∀ ψ χ, f (ψ + χ) = f ψ + f χ) (fsmul : ∀ (a : ℂ) ψ, f (a • ψ) = a • f ψ)
    (gadd : ∀ ψ χ, g (ψ + χ) = g ψ + g χ) (gsmul : ∀ (a : ℂ) ψ, g (a • ψ) = a • g ψ)
    (h : ∀ b : qs.Basis, f (qs.ket b) = g (qs.ket b)) : ∀ ψ, f ψ = g ψ := by
  have f0 : f 0 = 0 := by simpa using fsmul 0 0
  have g0 : g 0 = 0 := by simpa using gsmul 0 0
  intro ψ
  refine qs.state_induction (fun ψ => f ψ = g ψ) ?_ ?_ ?_ h ψ
  · rw [f0, g0]
  · intro ψ φ hψ hφ
    rw [fadd, gadd, hψ, hφ]
  · intro a ψ hψ
    rw [fsmul, gsmul, hψ]

/-- N2c. A sesquilinear identity on kets extends to all states (additive-homogeneous `f`). -/
theorem sf_inner_ext {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (f : qs.State → qs.State)
    (fadd : ∀ ψ χ, f (ψ + χ) = f ψ + f χ) (fsmul : ∀ (a : ℂ) ψ, f (a • ψ) = a • f ψ)
    (k : ℂ)
    (h : ∀ b b' : qs.Basis, inner ℂ (f (qs.ket b)) (f (qs.ket b')) = k * inner ℂ (qs.ket b) (qs.ket b')) :
    ∀ ψ φ, inner ℂ (f ψ) (f φ) = k * inner ℂ ψ φ := by
  have f0 : f 0 = 0 := by simpa using fsmul 0 0
  have hket : ∀ b φ, inner ℂ (f (qs.ket b)) (f φ) = k * inner ℂ (qs.ket b) φ := by
    intro b φ
    refine qs.state_induction (fun φ => inner ℂ (f (qs.ket b)) (f φ)
      = k * inner ℂ (qs.ket b) φ) ?_ ?_ ?_ ?_ φ
    · simp [f0]
    · intro ψ φ hψ hφ
      rw [fadd, inner_add_right, inner_add_right, hψ, hφ, mul_add]
    · intro a ψ hψ
      rw [fsmul, inner_smul_right, inner_smul_right, hψ]; ring
    · exact h b
  intro ψ φ
  refine qs.state_induction (fun ψ => ∀ φ, inner ℂ (f ψ) (f φ) = k * inner ℂ ψ φ)
    ?_ ?_ ?_ ?_ ψ φ
  · intro φ; simp [f0]
  · intro ψ ψ' hψ hψ' φ
    rw [fadd, inner_add_left, inner_add_left, hψ, hψ', mul_add]
  · intro a ψ hψ φ
    rw [fsmul, inner_smul_left, inner_smul_left, hψ]; ring
  · exact hket

/-- N3. Isometry principle for additive-homogeneous maps. -/
theorem sf_iso_of_ket (f : qs.State → qs.State)
    (fadd : ∀ ψ χ, f (ψ + χ) = f ψ + f χ) (fsmul : ∀ (a : ℂ) ψ, f (a • ψ) = a • f ψ)
    (h : ∀ b b' : qs.Basis, inner ℂ (f (qs.ket b)) (f (qs.ket b')) = inner ℂ (qs.ket b) (qs.ket b')) :
    ∀ ψ, ‖f ψ‖ = ‖ψ‖ := by
  have hi := sf_inner_ext f fadd fsmul 1 (fun b b' => by rw [one_mul]; exact h b b')
  intro ψ
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (f ψ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, hi, one_mul]

/-- N4 (done in ISO.lean). `Iso` of the fragment, and closure under `;;`. -/
theorem sf_Iso_Frag {L : LowGate} (hL : sf_IsoFrag L) : sf_Iso qs L :=
  fun ψ => sf_norm_evalL_IsoFrag hL ψ

theorem sf_Iso_seq {U V : LowGate} (hU : sf_Iso qs U) (hV : sf_Iso qs V) : sf_Iso qs (U ;; V) := by
  intro ψ
  rw [LowerGateClass.evalL_seq, hV, hU]

/-- Helper: overwriting a single-qubit register keeps only the last value. -/
theorem sf_writeNat_overwrite {B : Type _} [RegEncoding B] (q v w : ℕ) (b : B) :
    RegEncoding.writeNat (qubitReg q) v (RegEncoding.writeNat (qubitReg q) w b) =
      RegEncoding.writeNat (qubitReg q) v b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  · rw [sf_bit_writeNat_qubitReg_ne _ _ _ _ hp, sf_bit_writeNat_qubitReg_ne _ _ _ _ hp,
      sf_bit_writeNat_qubitReg_ne _ _ _ _ hp]

/-- N5a. Involutions on all states. -/
theorem sf_evalL_H_invol (q : ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (LowGate.H q) (LowerGateClass.evalL (LowGate.H q) ψ) = ψ := by
  refine sf_ext_of_ket (fun ψ => LowerGateClass.evalL (LowGate.H q) (LowerGateClass.evalL (LowGate.H q) ψ))
    (fun ψ => ψ) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_ ψ
  · intro ψ χ; simp only [LowerGateClass.evalL_add]
  · intro a ψ; simp only [LowerGateClass.evalL_smul]
  · intro b
    have hb0 : RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 0 b) = false :=
      sf_bit_writeNat_qubitReg_zero q b
    have hb1 : RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) 1 b) = true :=
      sf_bit_writeNat_qubitReg_one q b
    have hh : ((1 / Real.sqrt (2 : ℝ) : ℂ)) * ((1 / Real.sqrt (2 : ℝ) : ℂ)) = 1 / 2 := by
      have : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast this
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      field_simp
      rw [h2]
    rw [LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul, LowerGateClass.evalL_add,
      LowerGateClass.evalL_smul, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_H_ket,
      hb0, hb1, sf_writeNat_overwrite, sf_writeNat_overwrite,
      sf_writeNat_overwrite, sf_writeNat_overwrite]
    cases hq : RegEncoding.bit q b
    · have e : RegEncoding.writeNat (qubitReg q) 0 b = b := by
        apply RegEncoding.basis_ext; intro p
        by_cases hp : p = q
        · subst hp; rw [hb0, hq]
        · exact sf_bit_writeNat_qubitReg_ne _ _ _ _ hp
      rw [e]
      simp only [↓reduceIte, Bool.false_eq_true, one_smul, smul_add, smul_smul]
      generalize QSemantics.ket b = x
      generalize QSemantics.ket (RegEncoding.writeNat (qubitReg q) 1 b) = y
      match_scalars <;> first | ring1 | linear_combination 2 * hh
    · have e : RegEncoding.writeNat (qubitReg q) 1 b = b := by
        apply RegEncoding.basis_ext; intro p
        by_cases hp : p = q
        · subst hp; rw [hb1, hq]
        · exact sf_bit_writeNat_qubitReg_ne _ _ _ _ hp
      rw [e]
      simp only [↓reduceIte, Bool.false_eq_true, one_smul, smul_add, smul_smul]
      generalize QSemantics.ket b = y
      generalize QSemantics.ket (RegEncoding.writeNat (qubitReg q) 0 b) = x
      match_scalars <;> first | ring1 | linear_combination 2 * hh

theorem sf_evalL_CNOT_invol (c t : ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (LowGate.CNOT c t) (LowerGateClass.evalL (LowGate.CNOT c t) ψ) = ψ := by
  refine sf_ext_of_ket (fun ψ => LowerGateClass.evalL (LowGate.CNOT c t)
    (LowerGateClass.evalL (LowGate.CNOT c t) ψ)) (fun ψ => ψ) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) ?_ ψ
  · intro ψ χ; simp only [LowerGateClass.evalL_add]
  · intro a ψ; simp only [LowerGateClass.evalL_smul]
  · intro b
    simp only [LowerGateClass.evalL_CNOT_ket, sf_cnotBasis_involutive]

theorem sf_evalL_Phase_neg (q : ℕ) (θ : Angle) (ψ : qs.State) :
    LowerGateClass.evalL (LowGate.Phase q (-θ)) (LowerGateClass.evalL (LowGate.Phase q θ) ψ) = ψ := by
  refine sf_ext_of_ket (fun ψ => LowerGateClass.evalL (LowGate.Phase q (-θ))
    (LowerGateClass.evalL (LowGate.Phase q θ) ψ)) (fun ψ => ψ) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) ?_ ψ
  · intro ψ χ; simp only [LowerGateClass.evalL_add]
  · intro a ψ; simp only [LowerGateClass.evalL_smul]
  · intro b
    cases hb : RegEncoding.bit q b
    · simp only [LowerGateClass.evalL_Phase_ket, hb, Bool.false_eq_true, ↓reduceIte]
    · simp only [LowerGateClass.evalL_Phase_ket, hb, ↓reduceIte, LowerGateClass.evalL_smul,
        smul_smul, Angle.toReal_neg]
      rw [← Complex.exp_add]
      push_cast
      simp

/-- N5b. Surjectivity of the fragment. -/
theorem sf_Surj_Frag {L : LowGate} (hL : sf_IsoFrag L) : sf_Surj qs L := by
  induction hL with
  | id => exact fun ψ => ⟨ψ, LowerGateClass.evalL_id ψ⟩
  | phase q θ =>
    intro ψ
    refine ⟨LowerGateClass.evalL (LowGate.Phase q (-θ)) ψ, ?_⟩
    have := sf_evalL_Phase_neg q (-θ) ψ
    rwa [neg_neg] at this
  | cnot c t => exact fun ψ => ⟨_, sf_evalL_CNOT_invol c t ψ⟩
  | h q => exact fun ψ => ⟨_, sf_evalL_H_invol q ψ⟩
  | seq _ _ ihU ihV =>
    intro ψ
    obtain ⟨φ', hφ'⟩ := ihV ψ
    obtain ⟨φ, hφ⟩ := ihU φ'
    exact ⟨φ, by rw [LowerGateClass.evalL_seq, hφ, hφ']⟩


/-- N6. Exact phase deviation: `‖Phase q θ ψ − e^{iπθ/2} ψ‖ ≤ (π|θ|/2) ‖ψ‖`. -/
theorem sf_phase_dev (q : ℕ) (θ : Angle) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.Phase q θ) ψ - sf_ex ((θ : ℝ) / 2) • ψ‖
      ≤ (Real.pi * |(θ : ℝ)| / 2) * ‖ψ‖ := by
  set s : ℂ := sf_ex ((θ : ℝ) / 2) with hs_def
  set x : ℝ := (θ : ℝ) * Real.pi with hx
  have hsx : s = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) := by
    rw [hs_def, sf_ex, mul_comm]
    congr 2
    rw [hx]; push_cast; ring
  have hsn : ‖s‖ = 1 := by
    rw [hsx, Complex.norm_exp_I_mul_ofReal]
  set c : ℝ := ‖s - 1‖ with hc
  have hcb : c ≤ Real.pi * |(θ : ℝ)| / 2 := by
    rw [hc, hsx]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    · rw [Real.norm_eq_abs, hx, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      rw [mul_comm]
  -- eigenvalue form
  have hD : ∀ b : qs.Basis, ∃ a : ℂ, ‖a‖ = c ∧
      LowerGateClass.evalL (LowGate.Phase q θ) (qs.ket b) - s • qs.ket b = a • qs.ket b := by
    intro b
    rw [LowerGateClass.evalL_Phase_ket]
    by_cases hb : RegEncoding.bit q b
    · refine ⟨Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) - s, ?_, ?_⟩
      · have h2 : Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) = s * s := by
          rw [hsx, ← Complex.exp_add]
          congr 1
          simp only [Angle.toReal, hx]
          push_cast; ring
        rw [h2, show s * s - s = s * (s - 1) by ring, norm_mul, hsn, one_mul]
      · simp [hb, sub_smul]
    · refine ⟨1 - s, ?_, ?_⟩
      · rw [norm_sub_rev]
      · simp [hb, sub_smul]
  choose a ha hD using hD
  have hk : ∀ b b' : qs.Basis,
      inner ℂ ((fun ψ => LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ) (qs.ket b))
        ((fun ψ => LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ) (qs.ket b'))
      = ((c : ℂ) ^ 2) * inner ℂ (qs.ket b) (qs.ket b') := by
    intro b b'
    simp only [hD]
    by_cases hbb : b = b'
    · subst hbb
      rw [inner_smul_left, inner_smul_right, qs.ket_inner_eq_of_eq rfl]
      have : (starRingEnd ℂ) (a b) * a b = ((c : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj', ha]
      linear_combination this
    · rw [inner_smul_left, inner_smul_right, qs.ket_inner_eq_zero_of_ne hbb]; simp
  have hi := sf_inner_ext (fun ψ => LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ)
    (fun ψ χ => by simp only [LowerGateClass.evalL_add, smul_add]; abel)
    (fun a ψ => by simp only [LowerGateClass.evalL_smul, smul_sub, smul_comm s a]) ((c : ℂ) ^ 2) hk ψ ψ
  have hn : ‖LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ‖ = c * ‖ψ‖ := by
    have h1 := hi
    simp only [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ‖ ^ 2 = (c * ‖ψ‖) ^ 2 := by
      rw [mul_pow]
      exact_mod_cast (by simpa [mul_pow] using h1 : (((‖LowerGateClass.evalL (LowGate.Phase q θ) ψ - s • ψ‖ : ℝ) : ℂ)) ^ 2 = ((c : ℂ) ^ 2) * ((‖ψ‖ : ℝ) : ℂ) ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h2
  rw [hn]
  exact mul_le_mul_of_nonneg_right hcb (norm_nonneg _)

end LayerA

/-! ## Layer B: truncation machinery (C2) -/

section LayerB
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- N7a. -/
theorem sf_Ins_refl (T : LowGate) : sf_Ins qs 1 0 T T := by
  intro ψ
  simp

/-- N7b. `Ins` is invariant under `E`-equality of both circuits. -/
theorem sf_Ins_congr {s : ℂ} {ε : ℝ} {T T' F F' : LowGate}
    (hT : ∀ ψ : qs.State, LowerGateClass.evalL T ψ = LowerGateClass.evalL T' ψ)
    (hF : ∀ ψ : qs.State, LowerGateClass.evalL F ψ = LowerGateClass.evalL F' ψ)
    (h : sf_Ins qs s ε T F) : sf_Ins qs s ε T' F' := by
  intro ψ
  rw [← hT, ← hF]
  exact h ψ

/-- N7c. Composition. -/
theorem sf_Ins_seq {s₁ s₂ : ℂ} {ε₁ ε₂ : ℝ} {T₁ T₂ F₁ F₂ : LowGate}
    (h₁ : sf_Ins qs s₁ ε₁ T₁ F₁) (h₂ : sf_Ins qs s₂ ε₂ T₂ F₂)
    (hs₁ : ‖s₁‖ = 1) (hT₁ : sf_Iso qs T₁) (hF₂ : sf_Iso qs F₂) :
    sf_Ins qs (s₁ * s₂) (ε₁ + ε₂) (T₁ ;; T₂) (F₁ ;; F₂) := by
  intro ψ
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq]
  have key : LowerGateClass.evalL F₂ (LowerGateClass.evalL F₁ ψ)
      - (s₁ * s₂) • LowerGateClass.evalL T₂ (LowerGateClass.evalL T₁ ψ)
      = LowerGateClass.evalL F₂ (LowerGateClass.evalL F₁ ψ - s₁ • LowerGateClass.evalL T₁ ψ)
        + s₁ • (LowerGateClass.evalL F₂ (LowerGateClass.evalL T₁ ψ)
          - s₂ • LowerGateClass.evalL T₂ (LowerGateClass.evalL T₁ ψ)) := by
    have e1 : LowerGateClass.evalL F₂ (LowerGateClass.evalL F₁ ψ - s₁ • LowerGateClass.evalL T₁ ψ)
        = LowerGateClass.evalL F₂ (LowerGateClass.evalL F₁ ψ)
          - s₁ • LowerGateClass.evalL F₂ (LowerGateClass.evalL T₁ ψ) := by
      have := (sf_evalLin (qs := qs) F₂).map_sub (LowerGateClass.evalL F₁ ψ)
        (s₁ • LowerGateClass.evalL T₁ ψ)
      have h2 := (sf_evalLin (qs := qs) F₂).map_smul s₁ (LowerGateClass.evalL T₁ ψ)
      simpa [sf_evalLin, h2] using this
    rw [e1, smul_sub, smul_smul]
    abel
  rw [key]
  refine le_trans (norm_add_le _ _) ?_
  rw [hF₂, norm_smul, hs₁, one_mul]
  have := h₁ ψ
  have h3 := h₂ (LowerGateClass.evalL T₁ ψ)
  rw [hT₁] at h3
  linarith

/-- N7d. Swap the roles of `T` and `F` (multiply by `s⁻¹`). -/
theorem sf_Ins_swap {s : ℂ} {ε : ℝ} {T F : LowGate} (h : sf_Ins qs s ε T F) (hs : ‖s‖ = 1) :
    ∀ ψ : qs.State, ‖LowerGateClass.evalL T ψ - s⁻¹ • LowerGateClass.evalL F ψ‖ ≤ ε * ‖ψ‖ := by
  intro ψ
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have : LowerGateClass.evalL T ψ - s⁻¹ • LowerGateClass.evalL F ψ
      = (-s⁻¹) • (LowerGateClass.evalL F ψ - s • LowerGateClass.evalL T ψ) := by
    rw [smul_sub, smul_smul, neg_smul, neg_mul, inv_mul_cancel₀ hs0]
    simp only [neg_smul, one_smul]
    abel
  rw [this, norm_smul, norm_neg, norm_inv, hs, inv_one, one_mul]
  exact h ψ

/-- The deleted-phase weight of `negGrad ks p`: `Σ_{t < |ks|} 2^{-(p+t)}`. -/
noncomputable def sf_W : List ℕ → ℕ → ℝ
  | [], _ => 0
  | _ :: ks, p => (1 / 2 : ℝ) ^ p + sf_W ks (p + 1)

theorem sf_W_nonneg (ks : List ℕ) (p : ℕ) : 0 ≤ sf_W ks p := by
  induction ks generalizing p with
  | nil => simp [sf_W]
  | cons k ks ih => simp only [sf_W]; have := ih (p + 1); positivity

theorem sf_ex_add (a b : ℝ) : sf_ex a * sf_ex b = sf_ex (a + b) := by
  unfold sf_ex
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem sf_norm_ex (a : ℝ) : ‖sf_ex a‖ = 1 := by
  unfold sf_ex
  rw [Complex.norm_exp_ofReal_mul_I]

/-- N8a. A negative-gradient block is within `πW` of the identity (phase `e^{−iπW}`). -/
theorem sf_Ins_negGrad (ks : List ℕ) (p : ℕ) :
    sf_Ins qs (sf_ex (-sf_W ks p)) (Real.pi * sf_W ks p) LowGate.id (negGrad ks p) := by
  induction ks generalizing p with
  | nil =>
    intro ψ
    simp [negGrad, sf_W, sf_ex]
  | cons k ks ih =>
    have h₁ : sf_Ins qs (sf_ex (-(1 / 2 : ℝ) ^ p)) (Real.pi * (1 / 2 : ℝ) ^ p) LowGate.id
        (LowGate.Phase k (-(2 : ℚ) / 2 ^ p)) := by
      intro ψ
      have := sf_phase_dev (qs := qs) k (-(2 : ℚ) / 2 ^ p) ψ
      have e1 : (((-(2 : ℚ) / 2 ^ p : ℚ) : ℝ) / 2) = -(1 / 2 : ℝ) ^ p := by
        push_cast; rw [one_div, inv_pow]; field_simp
      have e2 : |(((-(2 : ℚ) / 2 ^ p : ℚ) : ℝ))| / 2 = (1 / 2 : ℝ) ^ p := by
        push_cast
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : (0:ℝ) < 2 ^ p)]
        rw [one_div, inv_pow]; field_simp
      rw [e1] at this
      rw [LowerGateClass.evalL_id]
      calc _ = ‖LowerGateClass.evalL (LowGate.Phase k (-(2 : ℚ) / 2 ^ p)) ψ - sf_ex (-(1 / 2 : ℝ) ^ p) • ψ‖ := by
              rw [norm_sub_rev]
        _ ≤ _ := by
              refine this.trans (le_of_eq ?_)
              rw [mul_div_assoc, e2]
    have h := sf_Ins_seq h₁ (ih (p + 1)) (sf_norm_ex _) (fun ψ => by rw [LowerGateClass.evalL_id])
      (sf_Iso_Frag (sf_Frag_negGrad ks (p + 1)))
    have e : sf_ex (-(1 / 2 : ℝ) ^ p) * sf_ex (-sf_W ks (p + 1)) = sf_ex (-sf_W (k :: ks) p) := by
      rw [sf_ex_add]; congr 1; simp only [sf_W]; ring
    have e' : Real.pi * (1 / 2 : ℝ) ^ p + Real.pi * sf_W ks (p + 1) = Real.pi * sf_W (k :: ks) p := by
      simp only [sf_W]; ring
    rw [← e, ← e']
    intro ψ
    have := h ψ
    simp only [LowerGateClass.evalL_seq, LowerGateClass.evalL_id] at this
    simpa only [negGrad, LowerGateClass.evalL_seq, LowerGateClass.evalL_id] using this

/-- N8b. `negGrad` splits at an append point. -/
theorem sf_negGrad_append (l₁ l₂ : List ℕ) (p : ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (negGrad (l₁ ++ l₂) p) ψ =
      LowerGateClass.evalL (negGrad l₂ (p + l₁.length)) (LowerGateClass.evalL (negGrad l₁ p) ψ) := by
  induction l₁ generalizing p ψ with
  | nil => simp [negGrad, LowerGateClass.evalL_id]
  | cons k l₁ ih =>
    simp only [List.cons_append, negGrad, LowerGateClass.evalL_seq, ih, List.length_cons]
    rw [show p + (l₁.length + 1) = p + 1 + l₁.length by ring]


-- BLOCK B: nodes/N9_11.lean 509-690 (N9-N11)

/-- The conjugated gradient block `fanout c ks ;; negGrad ks p ;; unfanout c ks`. -/
def sf_Conj (c : ℕ) (ks : List ℕ) (p : ℕ) : LowGate :=
  fanout c ks ;; negGrad ks p ;; unfanout c ks

/-- Basis after the fan-out `CNOT c j` for `j ∈ js` in order. -/
def sf_flip {Basis : Type _} [RegEncoding Basis] (c : ℕ) (js : List ℕ) (β : Basis) : Basis :=
  js.foldl (fun b j => cnotBasis c j b) β

/-- N9a. Fan-out and un-fan-out on kets. -/
theorem sf_fanout_ket (c : ℕ) (js : List ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (fanout c js) (qs.ket β) = qs.ket (sf_flip c js β) := by
  induction js generalizing β with
  | nil => simp [fanout, sf_flip, LowerGateClass.evalL_id]
  | cons t ts ih =>
    rw [fanout, LowerGateClass.evalL_seq, LowerGateClass.evalL_CNOT_ket, ih]
    rfl

theorem sf_unfanout_ket (c : ℕ) (js : List ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (unfanout c js) (qs.ket (sf_flip c js β)) = qs.ket β := by
  induction js generalizing β with
  | nil => simp [unfanout, sf_flip, LowerGateClass.evalL_id]
  | cons t ts ih =>
    have e : sf_flip c (t :: ts) β = sf_flip c ts (cnotBasis c t β) := rfl
    rw [e, unfanout, LowerGateClass.evalL_seq, ih, LowerGateClass.evalL_CNOT_ket,
      sf_cnotBasis_involutive]

theorem sf_bit_flip_not_mem {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (c : ℕ) (js : List ℕ) (β : qs.Basis) (p : ℕ) (hp : p ∉ js) :
    RegEncoding.bit p (sf_flip c js β) = RegEncoding.bit p β := by
  induction js generalizing β with
  | nil => rfl
  | cons t ts ih =>
    have e : sf_flip c (t :: ts) β = sf_flip c ts (cnotBasis c t β) := rfl
    have hpt : p ≠ t := fun h => hp (by simp [h])
    have hp' : p ∉ ts := fun h => hp (List.mem_cons_of_mem _ h)
    rw [e, ih _ hp', sf_bit_cnotBasis_of_ne_target c t p β hpt]

/-- N9b. Bits after the fan-out. -/
theorem sf_bit_flip_mem (c : ℕ) (js : List ℕ) (β : qs.Basis) (hc : c ∉ js) (hnd : js.Nodup)
    (j : ℕ) (hj : j ∈ js) :
    RegEncoding.bit j (sf_flip c js β) = xor (RegEncoding.bit j β) (RegEncoding.bit c β) := by
  induction js generalizing β with
  | nil => simp at hj
  | cons t ts ih =>
    have e : ∀ γ : qs.Basis, sf_flip c (t :: ts) γ = sf_flip c ts (cnotBasis c t γ) := fun _ => rfl
    rw [e]
    have hct : c ≠ t := fun h => hc (by simp [h])
    have hc' : c ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
    have hnd' := List.nodup_cons.mp hnd
    by_cases hjt : j = t
    · subst hjt
      rw [sf_bit_flip_not_mem c ts _ j hnd'.1, sf_bit_cnotBasis_target c j β hct, Bool.xor_comm]
    · have hjs : j ∈ ts := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h hjt
        · exact h
      rw [ih _ hc' hnd'.2 hjs, sf_bit_cnotBasis_of_ne_target c t j β hjt,
        sf_bit_cnotBasis_ctrl]

/-- N9c. `unfanout ∘ fanout = id = fanout ∘ unfanout` on all states. -/
theorem sf_unfanout_fanout (c : ℕ) (js : List ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (unfanout c js) (LowerGateClass.evalL (fanout c js) ψ) = ψ := by
  induction js generalizing ψ with
  | nil => simp [unfanout, fanout, LowerGateClass.evalL_id]
  | cons t ts ih =>
    rw [fanout, unfanout, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      ih, sf_evalL_CNOT_invol]

theorem sf_fanout_unfanout (c : ℕ) (js : List ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (fanout c js) (LowerGateClass.evalL (unfanout c js) ψ) = ψ := by
  induction js generalizing ψ with
  | nil => simp [unfanout, fanout, LowerGateClass.evalL_id]
  | cons t ts ih =>
    rw [fanout, unfanout, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      sf_evalL_CNOT_invol, ih]

/-- Pure Boolean-list version of the controlled-phase factor: for `x₀, x₁, …` the bits of the target wires and
control bit `c`, the product over `t` of `exp(−2πi/2^(p+t))` when `x_t ≠ c`. -/
noncomputable def sf_cphB (c : Bool) : List Bool → ℕ → ℂ
  | [], _ => 1
  | x :: a, p =>
    (if xor x c then Complex.exp (((Angle.toReal ((-(2 : ℚ)) / 2 ^ p) : ℝ) : ℂ) * Complex.I) else 1)
      * sf_cphB c a (p + 1)

/-- The diagonal factor of `Conj c js p` on `ket β`. -/
noncomputable def sf_cph {Basis : Type _} [RegEncoding Basis] (c : ℕ) (js : List ℕ) (p : ℕ) (β : Basis) : ℂ :=
  sf_cphB (RegEncoding.bit c β) (js.map fun q => RegEncoding.bit q β) p

/-- helper: the diagonal factor of `negGrad` on a ket, read off the bits of `γ`. -/
noncomputable def sf_pg (p : ℕ) : ℂ :=
  Complex.exp (((Angle.toReal ((-(2 : ℚ)) / 2 ^ p) : ℝ) : ℂ) * Complex.I)

noncomputable def sf_phs {Basis : Type _} [RegEncoding Basis] : List ℕ → ℕ → Basis → ℂ
  | [], _, _ => 1
  | j :: ks, p, γ => (if RegEncoding.bit j γ then sf_pg p else 1) * sf_phs ks (p + 1) γ

theorem sf_negGrad_ket (ks : List ℕ) (p : ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (negGrad ks p) (qs.ket β) = sf_phs ks p β • qs.ket β := by
  induction ks generalizing p with
  | nil => simp [negGrad, sf_phs, LowerGateClass.evalL_id]
  | cons j ks ih =>
    rw [negGrad, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket]
    by_cases hb : RegEncoding.bit j β
    · simp only [hb, ite_true, LowerGateClass.evalL_smul, ih, smul_smul, sf_phs]
      rfl
    · simp [hb, ih, sf_phs]

theorem sf_phs_eq {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (c : ℕ) (ks : List ℕ) (p : ℕ) (γ β : qs.Basis)
    (h : ∀ j ∈ ks, RegEncoding.bit j γ = xor (RegEncoding.bit j β) (RegEncoding.bit c β)) :
    sf_phs ks p γ = sf_cphB (RegEncoding.bit c β) (ks.map fun q => RegEncoding.bit q β) p := by
  induction ks generalizing p with
  | nil => rfl
  | cons j ks ih =>
    rw [sf_phs, List.map_cons, sf_cphB, h j (List.mem_cons_self ..),
      ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    rfl

/-- N9d. Diagonal action of the conjugated block. -/
theorem sf_Conj_ket (c : ℕ) (js : List ℕ) (p : ℕ) (hc : c ∉ js) (hnd : js.Nodup) (β : qs.Basis) :
    LowerGateClass.evalL (sf_Conj c js p) (qs.ket β) = sf_cph c js p β • qs.ket β := by
  unfold sf_Conj
  rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, sf_fanout_ket, sf_negGrad_ket,
    LowerGateClass.evalL_smul, sf_unfanout_ket,
    sf_phs_eq c js p (sf_flip c js β) β
      (fun j hj => sf_bit_flip_mem c js β hc hnd j hj)]
  rfl

theorem sf_evalL_sub (L : LowGate) (x y : qs.State) :
    LowerGateClass.evalL L (x - y) = LowerGateClass.evalL L x - LowerGateClass.evalL L y := by
  have := (sf_evalLin (qs := qs) L).map_sub x y
  exact this

/-- N10. The conjugated block is within `πW` of the identity. -/
theorem sf_Ins_Conj (c : ℕ) (ks : List ℕ) (p : ℕ) (hc : c ∉ ks) (hnd : ks.Nodup) :
    sf_Ins qs (sf_ex (-sf_W ks p)) (Real.pi * sf_W ks p) LowGate.id (sf_Conj c ks p) := by
  have _ := hc
  have _ := hnd
  intro ψ
  have h := sf_Ins_negGrad (qs := qs) ks p (LowerGateClass.evalL (fanout c ks) ψ)
  have key : LowerGateClass.evalL (sf_Conj c ks p) ψ - sf_ex (-sf_W ks p) • LowerGateClass.evalL LowGate.id ψ
      = LowerGateClass.evalL (unfanout c ks)
        (LowerGateClass.evalL (negGrad ks p) (LowerGateClass.evalL (fanout c ks) ψ)
          - sf_ex (-sf_W ks p) • LowerGateClass.evalL LowGate.id (LowerGateClass.evalL (fanout c ks) ψ)) := by
    unfold sf_Conj
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, sf_evalL_sub,
      LowerGateClass.evalL_smul, LowerGateClass.evalL_id, LowerGateClass.evalL_id,
      sf_unfanout_fanout]
  rw [key, sf_norm_evalL_IsoFrag (sf_Frag_unfanout c ks)]
  calc _ ≤ _ := h
    _ = _ := by rw [sf_norm_evalL_IsoFrag (sf_Frag_fanout c ks)]

theorem sf_cphB_append (c : Bool) (a b : List Bool) (p : ℕ) :
    sf_cphB c (a ++ b) p = sf_cphB c a p * sf_cphB c b (p + a.length) := by
  induction a generalizing p with
  | nil => simp [sf_cphB]
  | cons x a ih =>
    rw [List.cons_append, sf_cphB, ih, sf_cphB, List.length_cons,
      show p + (a.length + 1) = p + 1 + a.length by omega]
    ring

/-- N11a. -/
theorem sf_cph_append {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (c : ℕ) (js ks : List ℕ) (p : ℕ) (β : qs.Basis) :
    sf_cph c (js ++ ks) p β = sf_cph c js p β * sf_cph c ks (p + js.length) β := by
  unfold sf_cph
  rw [List.map_append, sf_cphB_append, List.length_map]

/-- N11b. Conjugated blocks compose along `++` (as `E`-equalities). -/
theorem sf_Conj_append (c : ℕ) (js ks : List ℕ) (p : ℕ) (hc : c ∉ js ++ ks) (hnd : (js ++ ks).Nodup)
    (ψ : qs.State) :
    LowerGateClass.evalL (sf_Conj c (js ++ ks) p) ψ =
      LowerGateClass.evalL (sf_Conj c ks (p + js.length)) (LowerGateClass.evalL (sf_Conj c js p) ψ) := by
  have hcj : c ∉ js := fun h => hc (List.mem_append_left _ h)
  have hck : c ∉ ks := fun h => hc (List.mem_append_right _ h)
  have hn := List.nodup_append.mp hnd
  refine sf_ext_of_ket (fun ψ => LowerGateClass.evalL (sf_Conj c (js ++ ks) p) ψ)
    (fun ψ => LowerGateClass.evalL (sf_Conj c ks (p + js.length))
      (LowerGateClass.evalL (sf_Conj c js p) ψ)) ?_ ?_ ?_ ?_ ?_ ψ
  · intro ψ χ; simp only [LowerGateClass.evalL_add]
  · intro a ψ; simp only [LowerGateClass.evalL_smul]
  · intro ψ χ; simp only [LowerGateClass.evalL_add]
  · intro a ψ; simp only [LowerGateClass.evalL_smul]
  · intro β
    simp only [sf_Conj_ket c _ _ hc hnd, sf_Conj_ket c js p hcj hn.1,
      sf_Conj_ket c ks _ hck hn.2.1, LowerGateClass.evalL_smul, smul_smul, sf_cph_append]

-- BLOCK C: nodes/N12_13.lean 748-977 (N12-N13)
/-! ## N12 / N13 -/

/-- Rows with the deleted tail of each row written as an explicit conjugated block `Conj q ks (3 + |js|)`
(`js = rest.take (b-2)` kept, `ks = rest.drop (b-2)` deleted). -/
def sf_rowsD (b : ℕ) : List ℕ → LowGate
  | [] => .id
  | q :: rest =>
    .H q ;; fanout q (rest.take (b - 2)) ;; negGrad (rest.take (b - 2)) 3 ;; unfanout q (rest.take (b - 2)) ;;
      sf_Conj q (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length) ;; sf_rowsD b rest

/-- Total deleted weight of the rows. -/
noncomputable def sf_Wrows (b : ℕ) : List ℕ → ℝ
  | [] => 0
  | _ :: rest => sf_W (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length) + sf_Wrows b rest

theorem sf_Frag_Conj (c : ℕ) (ks : List ℕ) (p : ℕ) : sf_IsoFrag (sf_Conj c ks p) := by
  unfold sf_Conj
  exact sf_IsoFrag.seq (sf_Frag_fanout c ks)
    (sf_IsoFrag.seq (sf_Frag_negGrad ks p) (sf_Frag_unfanout c ks))

theorem sf_Frag_rowsD (b : ℕ) (ws : List ℕ) : sf_IsoFrag (sf_rowsD b ws) := by
  induction ws with
  | nil => exact sf_IsoFrag.id
  | cons q rest ih =>
    simp only [sf_rowsD]
    exact sf_IsoFrag.seq (sf_IsoFrag.h q) (sf_IsoFrag.seq (sf_Frag_fanout _ _)
      (sf_IsoFrag.seq (sf_Frag_negGrad _ _) (sf_IsoFrag.seq (sf_Frag_unfanout _ _)
        (sf_IsoFrag.seq (sf_Frag_Conj _ _ _) ih))))

/-- N12a. With a large cut-off the full rows equal the rows with explicit deleted blocks. -/
theorem sf_rows_eq_rowsD (b b₁ : ℕ) (ws : List ℕ) (hnd : ws.Nodup) (hb₁ : ws.length + 1 ≤ b₁)
    (ψ : qs.State) :
    LowerGateClass.evalL (rows b₁ ws) ψ = LowerGateClass.evalL (sf_rowsD b ws) ψ := by
  induction ws generalizing ψ with
  | nil => simp [rows, sf_rowsD]
  | cons q rest ih =>
    have hq : q ∉ rest := (List.nodup_cons.mp hnd).1
    have hr : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hlen : rest.length + 2 ≤ b₁ := by simp at hb₁; omega
    have htk : rest.take (b₁ - 2) = rest := List.take_of_length_le (by omega)
    have hc : q ∉ rest.take (b - 2) ++ rest.drop (b - 2) := by
      rw [List.take_append_drop]; exact hq
    have hnd' : (rest.take (b - 2) ++ rest.drop (b - 2)).Nodup := by
      rw [List.take_append_drop]; exact hr
    have key := sf_Conj_append (qs := qs) q (rest.take (b - 2)) (rest.drop (b - 2)) 3 hc hnd'
    rw [List.take_append_drop] at key
    have hX : ∀ φ : qs.State,
        LowerGateClass.evalL (unfanout q rest) (LowerGateClass.evalL (negGrad rest 3)
          (LowerGateClass.evalL (fanout q rest) φ)) = LowerGateClass.evalL (sf_Conj q rest 3) φ := by
      intro φ; simp [sf_Conj, LowerGateClass.evalL_seq]
    have hY : ∀ φ : qs.State,
        LowerGateClass.evalL (unfanout q (rest.take (b - 2))) (LowerGateClass.evalL (negGrad (rest.take (b - 2)) 3)
          (LowerGateClass.evalL (fanout q (rest.take (b - 2))) φ))
          = LowerGateClass.evalL (sf_Conj q (rest.take (b - 2)) 3) φ := by
      intro φ; simp [sf_Conj, LowerGateClass.evalL_seq]
    simp only [rows, sf_rowsD, LowerGateClass.evalL_seq, htk]
    rw [ih hr (by omega), hX, hY, ← key]

theorem sf_Ins_pre {G T F : LowGate} {s : ℂ} {ε : ℝ} (hG : sf_IsoFrag G)
    (h : sf_Ins qs s ε T F) : sf_Ins qs s ε (G ;; T) (G ;; F) := by
  intro ψ
  simp only [LowerGateClass.evalL_seq]
  have := h (LowerGateClass.evalL G ψ)
  rwa [sf_norm_evalL_IsoFrag hG] at this

theorem sf_Ins_ws {s s' : ℂ} {ε ε' : ℝ} {T F : LowGate} (h : sf_Ins qs s ε T F)
    (hs : s = s') (he : ε = ε') : sf_Ins qs s' ε' T F := by
  subst hs; subst he; exact h

/-- N12b. Each row: truncated rows `rows b` vs. `rowsD b`. -/
theorem sf_Ins_rowsD (b : ℕ) (ws : List ℕ) (hnd : ws.Nodup) :
    sf_Ins qs (sf_ex (-sf_Wrows b ws)) (Real.pi * sf_Wrows b ws) (rows b ws) (sf_rowsD b ws) := by
  induction ws with
  | nil =>
    refine sf_Ins_ws (sf_Ins_refl (qs := qs) LowGate.id) ?_ ?_
    · simp [sf_Wrows, sf_ex]
    · simp [sf_Wrows]
  | cons q rest ih =>
    have hq : q ∉ rest := (List.nodup_cons.mp hnd).1
    have hr : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hc : q ∉ rest.drop (b - 2) := fun h => hq (List.mem_of_mem_drop h)
    have hnd' : (rest.drop (b - 2)).Nodup := hr.sublist (List.drop_sublist _ _)
    have hConj := sf_Ins_Conj (qs := qs) q (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length) hc hnd'
    have htail := sf_Ins_seq hConj (ih hr) (sf_norm_ex _)
      (fun ψ => by rw [LowerGateClass.evalL_id]) (sf_Iso_Frag (sf_Frag_rowsD b rest))
    have htail' := sf_Ins_congr (T := LowGate.id ;; rows b rest) (T' := rows b rest)
      (F := sf_Conj q (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length) ;; sf_rowsD b rest)
      (F' := sf_Conj q (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length) ;; sf_rowsD b rest)
      (fun ψ => by simp [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]) (fun _ => rfl) htail
    have hpre := sf_Ins_pre (qs := qs)
      (G := LowGate.H q ;; fanout q (rest.take (b - 2)) ;; negGrad (rest.take (b - 2)) 3 ;;
        unfanout q (rest.take (b - 2)))
      (sf_IsoFrag.seq (sf_IsoFrag.h q) (sf_IsoFrag.seq (sf_Frag_fanout _ _)
        (sf_IsoFrag.seq (sf_Frag_negGrad _ _) (sf_Frag_unfanout _ _)))) htail'
    have h2 := sf_Ins_congr (T' := rows b (q :: rest)) (F' := sf_rowsD b (q :: rest)) (fun ψ => by simp [rows, LowerGateClass.evalL_seq])
      (fun ψ => by simp [sf_rowsD, LowerGateClass.evalL_seq]) hpre
    refine sf_Ins_ws h2 ?_ ?_
    · rw [sf_ex_add]; simp only [sf_Wrows]; congr 1; ring
    · simp only [sf_Wrows]; ring

/-- N12c. Weight of a deleted tail starting at position `p+1`: `2^{-p} − 2^{-(p+|ks|)}`. -/
theorem sf_W_closed (ks : List ℕ) (p : ℕ) :
    sf_W ks (p + 1) = (1 / 2 : ℝ) ^ p - (1 / 2 : ℝ) ^ (p + ks.length) := by
  induction ks generalizing p with
  | nil => simp [sf_W]
  | cons k ks ih =>
    simp only [sf_W, List.length_cons]
    rw [ih (p + 1), show p + (ks.length + 1) = p + 1 + ks.length by ring, pow_succ]
    ring

/-- N12c'. Endpoint tail weight: `W(ws.drop (b-1), b+1) = t(b, n+1)`. -/
theorem sf_W_endpoint (b : ℕ) (hb : 3 ≤ b) (ws : List ℕ) :
    sf_W (ws.drop (b - 1)) (b + 1) = ((Shor.VE2.Budget.qftTerm b (ws.length + 1) : ℚ) : ℝ) := by
  rw [sf_W_closed (ws.drop (b - 1)) b]
  unfold Shor.VE2.Budget.qftTerm
  rw [List.length_drop]
  by_cases h : b < ws.length + 1
  · rw [ite_eq_left h]
    have : b + (ws.length - (b - 1)) = ws.length + 1 := by omega
    rw [this]; push_cast; simp [one_div, inv_pow]
  · rw [ite_eq_right h]
    have : ws.length - (b - 1) = 0 := by omega
    simp [this]

theorem sf_W_row_term (b : ℕ) (hb : 3 ≤ b) (rest : List ℕ) :
    sf_W (rest.drop (b - 2)) (3 + (rest.take (b - 2)).length)
      = ((Shor.VE2.Budget.qftTerm b (rest.length + 2) : ℚ) : ℝ) := by
  unfold Shor.VE2.Budget.qftTerm
  by_cases h : b < rest.length + 2
  · rw [ite_eq_left h]
    have e : 3 + (rest.take (b - 2)).length = b + 1 := by rw [List.length_take]; omega
    rw [e, sf_W_closed, List.length_drop]
    have : b + (rest.length - (b - 2)) = rest.length + 2 := by omega
    rw [this]; push_cast; simp [one_div, inv_pow]
  · rw [ite_eq_right h]
    have : rest.drop (b - 2) = [] := List.drop_eq_nil_of_le (by omega)
    simp [this, sf_W]

/-- N12c''. Row weights: `Wrows b ws = Σ_{i<n} t(b, n+1−i)`. -/
theorem sf_Wrows_eq (b : ℕ) (hb : 3 ≤ b) (ws : List ℕ) :
    sf_Wrows b ws = ∑ i ∈ Finset.range ws.length,
      ((Shor.VE2.Budget.qftTerm b (ws.length + 1 - i) : ℚ) : ℝ) := by
  induction ws with
  | nil => simp [sf_Wrows]
  | cons q rest ih =>
    simp only [sf_Wrows, List.length_cons]
    rw [Finset.sum_range_succ', ih, sf_W_row_term b hb rest, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_sub_add_right]

/-- N12d. The census decomposes as two endpoint terms plus the row terms (uses `3 ≤ b` for `t(b,2) = 0`). -/
theorem sf_census_decomp (n b : ℕ) (hb : 3 ≤ b) :
    census n b = 2 * ((Shor.VE2.Budget.qftTerm b (n + 1) : ℚ) : ℝ) +
      ∑ i ∈ Finset.range n, ((Shor.VE2.Budget.qftTerm b (n + 1 - i) : ℚ) : ℝ) := by
  have h2 : Shor.VE2.Budget.qftTerm b 2 = 0 := by
    unfold Shor.VE2.Budget.qftTerm; rw [ite_eq_right (by omega)]
  have hq : Shor.VE2.Budget.qftCensus n b = 2 * Shor.VE2.Budget.qftTerm b (n + 1) +
      ∑ i ∈ Finset.range n, Shor.VE2.Budget.qftTerm b (n + 1 - i) := by
    unfold Shor.VE2.Budget.qftCensus
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ (fun i => Shor.VE2.Budget.qftTerm b (m + 1 + 1 - i)) m]
      have : m + 1 + 1 - m = 2 := by omega
      rw [this, h2, add_zero]
      simp only [Nat.add_sub_cancel]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      congr 1
      omega
  unfold census
  rw [hq]; push_cast; rfl

/-- N13a. Decomposition of the full circuit `pgQFT ws b₁` (`b₁ ≥ n+1`) into kept and deleted parts. -/
theorem sf_pgQFT_decomp (b b₁ : ℕ) (ws : List ℕ) (hnd : ws.Nodup) (hb : 3 ≤ b) (hb₁ : ws.length + 1 ≤ b₁)
    (ψ : qs.State) :
    LowerGateClass.evalL (pgQFT ws b₁) ψ =
      LowerGateClass.evalL
        (sLayer ws ;; negGrad (ws.take (b - 1)) 2 ;; negGrad (ws.drop (b - 1)) (b + 1) ;;
          sf_rowsD b ws ;; sLayer ws ;; negGrad (ws.reverse.take (b - 1)) 2 ;;
          negGrad (ws.reverse.drop (b - 1)) (b + 1)) ψ := by
  have h1 : ws.take (b₁ - 1) = ws := List.take_of_length_le (by omega)
  have h2 : ws.reverse.take (b₁ - 1) = ws.reverse :=
    List.take_of_length_le (by rw [List.length_reverse]; omega)
  have hneg : ∀ (l : List ℕ) (φ : qs.State),
      LowerGateClass.evalL (negGrad l 2) φ =
        LowerGateClass.evalL (negGrad (l.drop (b - 1)) (b + 1))
          (LowerGateClass.evalL (negGrad (l.take (b - 1)) 2) φ) := by
    intro l φ
    have := sf_negGrad_append (qs := qs) (l.take (b - 1)) (l.drop (b - 1)) 2 φ
    rw [List.take_append_drop] at this
    rw [this]
    by_cases h : b - 1 ≤ l.length
    · rw [List.length_take, min_eq_left h, show 2 + (b - 1) = b + 1 by omega]
    · have : l.drop (b - 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [this, negGrad, LowerGateClass.evalL_id]
  unfold pgQFT
  simp only [LowerGateClass.evalL_seq]
  rw [h1, h2, hneg ws, hneg ws.reverse, sf_rows_eq_rowsD b b₁ ws hnd hb₁]

/-- N13b. **C2 in `Ins` form**: with `b₁ = max b (n+1)`, `pgQFT ws b₁` is within `π e` of `e^{−iπe} pgQFT ws b`. -/
theorem sf_trunc_Ins (ws : List ℕ) (hnd : ws.Nodup) (b : ℕ) (hb : 3 ≤ b) :
    sf_Ins qs (sf_ex (-census ws.length b)) (Real.pi * census ws.length b)
      (pgQFT ws b) (pgQFT ws (max b (ws.length + 1))) := by
  have hK1 := sf_Ins_negGrad (qs := qs) (ws.drop (b - 1)) (b + 1)
  have hK2 := sf_Ins_negGrad (qs := qs) (ws.reverse.drop (b - 1)) (b + 1)
  have hR := sf_Ins_rowsD (qs := qs) b ws hnd
  have hA := sf_Ins_pre (sf_Frag_sLayer ws) (sf_Ins_pre (sf_Frag_negGrad (ws.reverse.take (b - 1)) 2) hK2)
  have hB := sf_Ins_seq hR hA (sf_norm_ex _) (sf_Iso_Frag (sf_Frag_rows b ws))
    (sf_Iso_Frag (sf_IsoFrag.seq (sf_Frag_sLayer ws) (sf_IsoFrag.seq (sf_Frag_negGrad _ _)
      (sf_Frag_negGrad _ _))))
  have hC := sf_Ins_seq hK1 hB (sf_norm_ex _) (sf_Iso_Frag sf_IsoFrag.id)
    (sf_Iso_Frag (sf_IsoFrag.seq (sf_Frag_rowsD b ws) (sf_IsoFrag.seq (sf_Frag_sLayer ws)
      (sf_IsoFrag.seq (sf_Frag_negGrad _ _) (sf_Frag_negGrad _ _)))))
  have hD := sf_Ins_pre (sf_Frag_sLayer ws) (sf_Ins_pre (sf_Frag_negGrad (ws.take (b - 1)) 2) hC)
  have hF := fun ψ => (sf_pgQFT_decomp (qs := qs) b (max b (ws.length + 1)) ws hnd hb (le_max_right _ _) ψ).symm
  have hE := sf_Ins_congr (T' := pgQFT ws b) (F' := pgQFT ws (max b (ws.length + 1)))
    (fun ψ => by simp [pgQFT, LowerGateClass.evalL_seq, LowerGateClass.evalL_id]) hF hD
  have hw : sf_W (ws.drop (b - 1)) (b + 1) + (sf_Wrows b ws + sf_W (ws.reverse.drop (b - 1)) (b + 1))
      = census ws.length b := by
    rw [sf_W_endpoint b hb, sf_W_endpoint b hb, sf_Wrows_eq b hb, sf_census_decomp ws.length b hb,
      List.length_reverse]
    ring
  refine sf_Ins_ws hE ?_ ?_
  · rw [sf_ex_add, sf_ex_add, ← hw]; congr 1; ring
  · rw [← hw]; ring

end LayerB

/-! ## Layer C: C1 (exact) -/

section LayerC
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

-- BLOCK D: nodes/N14_17.lean 696-708 (sf_gb, sf_gphase, sf_val), helpers 710-776 (sf_ex_add renamed sf_ex_add')
/-- `Σ_t [a_t] (1/2 − 2/2^(p+t))`: phase exponent (in units of π) of `sLayer ;; negGrad` on bits `a`. -/
noncomputable def sf_gb : List Bool → ℕ → ℝ
  | [], _ => 0
  | x :: a, p => (if x then (1 / 2 : ℝ) - 2 / 2 ^ p else 0) + sf_gb a (p + 1)

/-- Same, as a function of a basis state and a wire list. -/
noncomputable def sf_gphase {Basis : Type _} [RegEncoding Basis] (ws : List ℕ) (β : Basis) (p : ℕ) : ℝ :=
  sf_gb (ws.map fun q => RegEncoding.bit q β) p

/-- MSB-first value of a Boolean list: `val (x :: a) = x · 2^|a| + val a`. -/
def sf_val : List Bool → ℕ
  | [] => 0
  | x :: a => x.toNat * 2 ^ a.length + sf_val a
theorem sf_ex_add' (r s : ℝ) : sf_ex (r + s) = sf_ex r * sf_ex s := by
  unfold sf_ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sf_ex_zero : sf_ex 0 = 1 := by simp [sf_ex]

/-- bitwise sum of `1/2`'s -/
noncomputable def sf_sb : List Bool → ℝ
  | [] => 0
  | x :: a => (if x then (1 / 2 : ℝ) else 0) + sf_sb a

/-- bitwise sum of `-2/2^p`'s -/
noncomputable def sf_nb : List Bool → ℕ → ℝ
  | [], _ => 0
  | x :: a, p => (if x then -(2 : ℝ) / 2 ^ p else 0) + sf_nb a (p + 1)

theorem sf_gb_eq (a : List Bool) (p : ℕ) : sf_gb a p = sf_sb a + sf_nb a p := by
  induction a generalizing p with
  | nil => simp [sf_gb, sf_sb, sf_nb]
  | cons x a ih =>
    rw [sf_gb, sf_sb, sf_nb, ih]
    split_ifs <;> ring

theorem sf_sb_reverse (a : List Bool) : sf_sb a.reverse = sf_sb a := by
  have h : ∀ a : List Bool, sf_sb a = (a.map fun x => if x then (1 / 2 : ℝ) else 0).sum := by
    intro a
    induction a with
    | nil => simp [sf_sb]
    | cons x a ih => simp [sf_sb, ih]
  rw [h, h, List.map_reverse, List.sum_reverse]

theorem sf_phase_pg (p : ℕ) :
    Complex.exp (((Angle.toReal ((-(2 : ℚ)) / 2 ^ p) : ℝ) : ℂ) * Complex.I) = sf_ex (-(2 : ℝ) / 2 ^ p) := by
  unfold sf_ex Angle.toReal
  congr 2
  push_cast
  ring

theorem sf_negGrad_ket' (ws : List ℕ) (p : ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (negGrad ws p) (qs.ket β)
      = sf_ex (sf_nb (ws.map fun q => RegEncoding.bit q β) p) • qs.ket β := by
  induction ws generalizing p with
  | nil => simp [negGrad, sf_nb, LowerGateClass.evalL_id, sf_ex_zero]
  | cons j ws ih =>
    rw [negGrad, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket, List.map_cons, sf_nb]
    by_cases hb : RegEncoding.bit j β
    · simp only [hb, ite_true, LowerGateClass.evalL_smul, ih, smul_smul, sf_phase_pg, ← sf_ex_add']
    · simp [hb, ih]

theorem sf_sLayer_ket (ws : List ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (sLayer ws) (qs.ket β)
      = sf_ex (sf_sb (ws.map fun q => RegEncoding.bit q β)) • qs.ket β := by
  induction ws with
  | nil => simp [sLayer, sf_sb, LowerGateClass.evalL_id, sf_ex_zero]
  | cons j ws ih =>
    rw [sLayer, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket, List.map_cons, sf_sb]
    have h : Complex.exp (((Angle.toReal ((1 : ℚ) / 2) : ℝ) : ℂ) * Complex.I) = sf_ex (1 / 2) := by
      unfold sf_ex Angle.toReal
      congr 2
      push_cast
      ring
    by_cases hb : RegEncoding.bit j β
    · simp only [hb, ite_true, LowerGateClass.evalL_smul, ih, smul_smul, h, ← sf_ex_add']
    · simp [hb, ih]

-- BLOCK E: N14_17.lean 778-813 (N14, N15)
/-- N14a. Input diagonal layer on kets. -/
theorem sf_diag_in (ws : List ℕ) (p : ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (sLayer ws ;; negGrad ws p) (qs.ket β) = sf_ex (sf_gphase ws β p) • qs.ket β := by
  rw [LowerGateClass.evalL_seq, sf_sLayer_ket, LowerGateClass.evalL_smul, sf_negGrad_ket', smul_smul,
    ← sf_ex_add', sf_gphase, sf_gb_eq]

/-- N14b. Output diagonal layer on kets (reversed gradient). -/
theorem sf_diag_out (ws : List ℕ) (p : ℕ) (β : qs.Basis) :
    LowerGateClass.evalL (sLayer ws ;; negGrad ws.reverse p) (qs.ket β)
      = sf_ex (sf_gphase ws.reverse β p) • qs.ket β := by
  rw [LowerGateClass.evalL_seq, sf_sLayer_ket, LowerGateClass.evalL_smul, sf_negGrad_ket', smul_smul,
    ← sf_ex_add', sf_gphase, sf_gb_eq, List.map_reverse, sf_sb_reverse]

/-- N14c. `sf_gphase` is additive along `++` (with position shift). -/
theorem sf_gb_append (a a' : List Bool) (p : ℕ) :
    sf_gb (a ++ a') p = sf_gb a p + sf_gb a' (p + a.length) := by
  induction a generalizing p with
  | nil => simp [sf_gb]
  | cons x a ih =>
    rw [List.cons_append, sf_gb, ih, sf_gb, List.length_cons,
      show p + (a.length + 1) = p + 1 + a.length by omega]
    ring

/-- N15. One row on kets (`q ∉ rest`, `rest` nodup). With `β_v = writeNat (qubitReg q) v β`. -/
theorem sf_row_ket (q : ℕ) (rest : List ℕ) (hq : q ∉ rest) (hnd : rest.Nodup) (β : qs.Basis) :
    LowerGateClass.evalL (LowGate.H q ;; fanout q rest ;; negGrad rest 3 ;; unfanout q rest) (qs.ket β)
      = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
        (sf_cph q rest 3 (RegEncoding.writeNat (qubitReg q) 0 β) • qs.ket (RegEncoding.writeNat (qubitReg q) 0 β)
          + (if RegEncoding.bit q β then (-1 : ℂ) else 1) •
            sf_cph q rest 3 (RegEncoding.writeNat (qubitReg q) 1 β) •
              qs.ket (RegEncoding.writeNat (qubitReg q) 1 β)) := by
  have h : (LowGate.H q ;; fanout q rest ;; negGrad rest 3 ;; unfanout q rest)
      = (LowGate.H q ;; sf_Conj q rest 3) := rfl
  rw [h, LowerGateClass.evalL_seq, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul,
    LowerGateClass.evalL_add, LowerGateClass.evalL_smul, sf_Conj_ket q rest 3 hq hnd,
    sf_Conj_ket q rest 3 hq hnd]

-- BLOCK F: N16.lean 13-17 (sf_spec)
/-- The specification vector `2^{−w/2} Σ_y ω^{x y} |y⟩_R` of `QFTRevOp.op_ket` (as a state). -/
noncomputable def sf_spec (qs : QSemantics) [RegEncoding qs.Basis] (R : Reg) (β : qs.Basis) : qs.State :=
  ((1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ)) •
    ∑ y : Fin (2 ^ R.width),
      qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) β) y.1 • qs.ket (RegEncoding.writeNat R y.1 β)

-- BLOCK G: N14_17.lean 921-951 (sf_toNat_qubitReg', sf_toNat_revReg_cons; copy kept from N14_17)
theorem sf_toNat_qubitReg' {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (q : ℕ) (β : qs.Basis) :
    RegEncoding.toNat (qubitReg q) β = (RegEncoding.bit q β).toNat := by
  have hlt := RegEncoding.toNat_lt_ASize (qubitReg q) β
  have hbit := RegEncoding.bit_eq_testBit_toNat (qubitReg q) β ⟨0, by simp [regSize, Reg.width, qubitReg, Reg.singleton]⟩
  change RegEncoding.bit q β = _ at hbit
  change _ < 2 ^ 1 at hlt
  rw [hbit]
  interval_cases h : RegEncoding.toNat (qubitReg q) β <;> simp


theorem sf_toNat_revReg_cons (R R' : Reg) (q : ℕ) (rest : List ℕ)
    (hR : R.qubits = q :: rest) (hR' : R'.qubits = rest) (β : qs.Basis) :
    RegEncoding.toNat (revReg R) β =
      RegEncoding.toNat (revReg R') β + 2 ^ R'.width * (RegEncoding.bit q β).toNat := by
  have hq : q ∉ rest := by
    have := R.nodup
    rw [hR] at this
    exact (List.nodup_cons.1 this).1
  have hd : Disjoint (revReg R') (qubitReg q) := by
    intro p hp hp'
    simp only [revReg, qubitReg, Reg.singleton, List.mem_reverse, List.mem_singleton, hR'] at hp hp'
    subst hp'
    exact hq hp
  have heq : revReg R = Reg.append (revReg R') (qubitReg q) hd := by
    obtain ⟨a, ha⟩ := R
    obtain ⟨b, hb⟩ := R'
    simp only at hR hR'
    subst hR hR'
    simp [revReg, Reg.append, qubitReg, Reg.singleton]
  rw [heq, RegEncoding.toNat_append, sf_toNat_qubitReg']
  simp [ASize, regSize, revReg, Reg.width]

-- BLOCK H: N16.lean 19-54, 64-88, 111-219 (helpers + N16; N16's copies of toNat_qubitReg'/revReg_cons dropped)
/-! ### Helpers for N16 -/

theorem sf_omega_sq (k : ℕ) : ω (2 ^ (k + 1)) ^ 2 = ω (2 ^ k) := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast [pow_succ]
  field_simp

theorem sf_omega_half (k : ℕ) : ω (2 ^ (k + 1)) ^ (2 ^ k) = -1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have h : ((2 ^ k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((2 ^ (k + 1) : ℕ) : ℂ))
      = (Real.pi : ℂ) * Complex.I := by
    push_cast [pow_succ]
    field_simp
  rw [h, Complex.exp_pi_mul_I]

theorem sf_sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), g i = ∑ c ∈ Finset.range 2, ∑ y ∈ Finset.range n, g (c + 2 * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : 2 * n + 1 = 1 + 2 * n := by ring
    rw [h1]
    abel

theorem sf_sum_split_pow {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ (k + 1)), g i =
      ∑ c ∈ Finset.range 2, ∑ y ∈ Finset.range (2 ^ k), g (c + 2 * y) := by
  rw [pow_succ', sf_sum_range_two_mul]

theorem sf_toNat_eq_of_bits {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (r : Reg) {x x' : qs.Basis}
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q x = RegEncoding.bit q x') :
    RegEncoding.toNat r x = RegEncoding.toNat r x' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < regSize r
  · rw [← RegEncoding.bit_eq_testBit_toNat r x ⟨i, hi⟩,
      ← RegEncoding.bit_eq_testBit_toNat r x' ⟨i, hi⟩]
    exact h _ (List.getElem_mem _)
  · push Not at hi
    have l1 := RegEncoding.toNat_lt_ASize r x
    have l2 := RegEncoding.toNat_lt_ASize r x'
    rw [ASize] at l1 l2
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by norm_num) hi))]

theorem sf_split_regs (R R' : Reg) (q : ℕ) (rest : List ℕ)
    (hR : R.qubits = q :: rest) (hR' : R'.qubits = rest) (m : SplitPoint R) (hm : m.1 = 1) :
    splitLeft R m = qubitReg q ∧ splitRight R m = R' := by
  obtain ⟨a, ha⟩ := R
  obtain ⟨b, hb⟩ := R'
  simp only at hR hR'
  subst hR hR'
  constructor <;> simp [splitLeft, splitRight, Reg.take, Reg.drop, qubitReg, Reg.singleton, hm]

theorem sf_sqrt_split (k : ℕ) :
    (1 / (Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) : ℂ)) =
      (1 / (Real.sqrt (2 : ℝ) : ℂ)) * (1 / (Real.sqrt ((2 ^ k : ℕ) : ℝ) : ℂ)) := by
  have h : Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h]
  push_cast
  rw [one_div, one_div, one_div, mul_inv]

/-- N16. Spec recursion: peel the first wire `q` of `R = q :: rest` (`R'` = the register `rest`). -/
theorem sf_spec_split (R R' : Reg) (q : ℕ) (rest : List ℕ)
    (hR : R.qubits = q :: rest) (hR' : R'.qubits = rest) (β : qs.Basis) :
    sf_spec qs R β =
      ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
        ∑ c : Fin 2,
          ((if RegEncoding.bit q β = true ∧ c.1 = 1 then (-1 : ℂ) else 1) *
              qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R') β) c.1) •
            sf_spec qs R' (RegEncoding.writeNat (qubitReg q) c.1 β) := by
  have hw : R.width = R'.width + 1 := by
    simp [Reg.width, hR, hR']
  have hq : q ∉ rest := by
    have := R.nodup
    rw [hR] at this
    exact (List.nodup_cons.1 this).1
  have hx := sf_toNat_revReg_cons R R' q rest hR hR' β
  have hm1 : 1 ≤ regSize R := by simp [regSize, Reg.width, hR]
  have hsplit := sf_split_regs R R' q rest hR hR' ⟨1, hm1⟩ rfl
  have hA2 : ASize (qubitReg q) = 2 := by
    simp [ASize, regSize, Reg.width, qubitReg, Reg.singleton]
  have hAR' : ASize R' = 2 ^ R'.width := rfl
  have hsq := sf_omega_sq R'.width
  have hh := sf_omega_half R'.width
  have hN := Shor.Model.omega_pow_card (R'.width + 1)
  have hxw : ∀ c : ℕ, RegEncoding.toNat (revReg R') (RegEncoding.writeNat (qubitReg q) c β)
      = RegEncoding.toNat (revReg R') β := by
    intro c
    apply sf_toNat_eq_of_bits
    intro p hp
    apply RegEncoding.bit_writeNat_out
    simp only [revReg, List.mem_reverse, hR'] at hp
    simp only [qubitReg, Reg.singleton, List.mem_singleton]
    rintro rfl
    exact hq hp
  unfold sf_spec
  simp only [Fin.sum_univ_eq_sum_range (fun y => qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) β) y • qs.ket (RegEncoding.writeNat R y β))]
  have hin : ∀ c : ℕ,
      ∑ y : Fin (2 ^ R'.width),
        qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R')
          (RegEncoding.writeNat (qubitReg q) c β)) y.1 •
          qs.ket (RegEncoding.writeNat R' y.1 (RegEncoding.writeNat (qubitReg q) c β)) =
      ∑ y ∈ Finset.range (2 ^ R'.width),
        qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R')
          (RegEncoding.writeNat (qubitReg q) c β)) y •
          qs.ket (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β)) := by
    intro c
    exact Fin.sum_univ_eq_sum_range (fun y => qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R')
          (RegEncoding.writeNat (qubitReg q) c β)) y •
          qs.ket (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β))) _
  simp only [hin]
  rw [Fin.sum_univ_eq_sum_range (fun c => ((if RegEncoding.bit q β = true ∧ c = 1 then (-1 : ℂ) else 1) *
              qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R') β) c) •
            ((1 / Real.sqrt ((2 ^ R'.width : ℕ) : ℝ) : ℂ) •
    ∑ y ∈ Finset.range (2 ^ R'.width),
      qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R')
        (RegEncoding.writeNat (qubitReg q) c β)) y •
        qs.ket (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β)))) 2]
  rw [hw, sf_sqrt_split R'.width, sf_sum_split_pow]
  have K : ∀ c ∈ Finset.range 2,
      ∑ y ∈ Finset.range (2 ^ R'.width),
        qftPhase (2 ^ (R'.width + 1)) (RegEncoding.toNat (revReg R) β) (c + 2 * y) •
          qs.ket (RegEncoding.writeNat R (c + 2 * y) β) =
      ((if RegEncoding.bit q β = true ∧ c = 1 then (-1 : ℂ) else 1) *
              qftPhase (2 ^ (R'.width + 1)) (RegEncoding.toNat (revReg R') β) c) •
        ∑ y ∈ Finset.range (2 ^ R'.width),
          qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R')
            (RegEncoding.writeNat (qubitReg q) c β)) y •
            qs.ket (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β)) := by
    intro c hc
    have hc2 : c < 2 := Finset.mem_range.1 hc
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hy2 : y < 2 ^ R'.width := Finset.mem_range.1 hy
    have h1 : c < ASize (splitLeft R ⟨1, hm1⟩) := by rw [hsplit.1, hA2]; exact hc2
    have h2 : y < ASize (splitRight R ⟨1, hm1⟩) := by rw [hsplit.2, hAR']; exact hy2
    have hws := RegEncoding.writeNat_split R ⟨1, hm1⟩ y c β h1 h2
    rw [hsplit.1, hsplit.2, hA2] at hws
    rw [hws, smul_smul, hxw c]
    congr 1
    unfold qftPhase ωPow
    rw [hx]
    have e : (RegEncoding.toNat (revReg R') β + 2 ^ R'.width * (RegEncoding.bit q β).toNat) * (c + 2 * y)
        = RegEncoding.toNat (revReg R') β * c + 2 * (RegEncoding.toNat (revReg R') β * y)
          + 2 ^ R'.width * ((RegEncoding.bit q β).toNat * c)
          + 2 ^ (R'.width + 1) * ((RegEncoding.bit q β).toNat * y) := by ring
    rw [e, pow_add, pow_add, pow_add, pow_mul (ω (2 ^ (R'.width + 1))) 2,
      pow_mul (ω (2 ^ (R'.width + 1))) (2 ^ R'.width),
      pow_mul (ω (2 ^ (R'.width + 1))) (2 ^ (R'.width + 1)), hsq, hh, hN, one_pow, mul_one]
    have hσ : (-1 : ℂ) ^ ((RegEncoding.bit q β).toNat * c) =
        if RegEncoding.bit q β = true ∧ c = 1 then -1 else 1 := by
      interval_cases c <;> cases RegEncoding.bit q β <;> simp
    rw [hσ]
    ring
  rw [Finset.sum_congr rfl K, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun c _ => by rw [smul_comm])

-- BLOCK I: N14_17.lean 815-919 (N17a + helpers), 953-977 (N17b)
/-! ### Pure algebra for N17a -/

/-- bit as a real -/
def sf_B (x : Bool) : ℝ := if x then 1 else 0

noncomputable def sf_vr : List Bool → ℕ → ℝ
  | [], _ => 0
  | x :: a, p => sf_B x / 2 ^ p + sf_vr a (p + 1)

noncomputable def sf_cnt : List Bool → ℝ
  | [] => 0
  | x :: a => sf_B x + sf_cnt a

noncomputable def sf_xr (c : Bool) : List Bool → ℕ → ℝ
  | [], _ => 0
  | x :: a, p => (if xor x c then 1 / 2 ^ p else 0) + sf_xr c a (p + 1)

theorem sf_vr_succ (a : List Bool) (p : ℕ) : sf_vr a (p + 1) = sf_vr a p / 2 := by
  induction a generalizing p with
  | nil => simp [sf_vr]
  | cons x a ih =>
    rw [sf_vr, sf_vr, ih]
    field_simp
    ring

theorem sf_gb_closed (a : List Bool) (p : ℕ) : sf_gb a p = (1 / 2) * sf_cnt a - 2 * sf_vr a p := by
  induction a generalizing p with
  | nil => simp [sf_gb, sf_cnt, sf_vr]
  | cons x a ih =>
    rw [sf_gb, sf_cnt, sf_vr, ih]
    cases x <;> simp [sf_B]
    ring

theorem sf_val_cast (a : List Bool) : ((sf_val a : ℕ) : ℝ) = 2 ^ a.length * sf_vr a 1 := by
  induction a with
  | nil => simp [sf_val, sf_vr]
  | cons x a ih =>
    rw [sf_val, List.length_cons]
    push_cast
    have e : sf_vr a 2 = sf_vr a 1 / 2 := sf_vr_succ a 1
    rw [ih, sf_vr, e]
    cases x <;> simp [sf_B] <;> ring

theorem sf_xr_false (a : List Bool) (p : ℕ) : sf_xr false a p = sf_vr a p := by
  induction a generalizing p with
  | nil => simp [sf_xr, sf_vr]
  | cons x a ih =>
    rw [sf_xr, sf_vr, ih]
    cases x <;> simp [sf_B]

theorem sf_xr_true (a : List Bool) (p : ℕ) :
    sf_xr true a p = 2 / 2 ^ p - 2 / 2 ^ (p + a.length) - sf_vr a p := by
  induction a generalizing p with
  | nil => simp [sf_xr, sf_vr]
  | cons x a ih =>
    rw [sf_xr, sf_vr, ih, List.length_cons, show p + (a.length + 1) = p + 1 + a.length by omega]
    cases x <;> simp [sf_B] <;> field_simp <;> ring

theorem sf_cphB_eq (c : Bool) (a : List Bool) (p : ℕ) : sf_cphB c a p = sf_ex (-(2 * sf_xr c a p)) := by
  induction a generalizing p with
  | nil => simp [sf_cphB, sf_xr, sf_ex_zero]
  | cons x a ih =>
    rw [sf_cphB, sf_xr, ih, sf_phase_pg]
    cases hxc : xor x c
    · simp
    · simp only [ite_true]
      rw [← sf_ex_add']
      congr 1
      field_simp
      ring

theorem sf_qftPhase_eq (N x y : ℕ) (hN : N ≠ 0) :
    qftPhase N x y = sf_ex (2 * ((x * y : ℕ) : ℝ) / N) := by
  unfold qftPhase ωPow ω sf_ex
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  push_cast
  field_simp

/-- N17a. Local phase algebra (pure). -/
theorem sf_phase_alg (c : Bool) (a : List Bool) :
    sf_cphB c a 3 * sf_ex (-sf_gb a 2) =
      sf_ex (-sf_gb a 3) * sf_ex (-(if c then (1 / 2 : ℝ) - 2 / 2 ^ (a.length + 2) else 0)) *
        qftPhase (2 ^ (a.length + 1)) (sf_val a) c.toNat := by
  rw [sf_cphB_eq, sf_qftPhase_eq _ _ _ (by positivity), ← sf_ex_add', ← sf_ex_add', ← sf_ex_add']
  congr 1
  have e1 : sf_vr a 2 = sf_vr a 1 / 2 := sf_vr_succ a 1
  have e2 : sf_vr a 3 = sf_vr a 2 / 2 := sf_vr_succ a 2
  rw [sf_gb_closed, sf_gb_closed]
  push_cast
  rw [sf_val_cast]
  cases c
  · simp only [sf_xr_false, Bool.toNat_false]
    simp
    linarith
  · simp only [sf_xr_true, Bool.toNat_true, ite_true]
    push_cast
    have v2 : sf_vr a 2 = 2 * sf_vr a 3 := by linarith
    have v1 : sf_vr a 1 = 4 * sf_vr a 3 := by linarith
    rw [v1, v2, show (2:ℝ) ^ (3 + a.length) = 8 * 2 ^ a.length by ring,
      show (2:ℝ) ^ (a.length + 2) = 4 * 2 ^ a.length by ring,
      show (2:ℝ) ^ (a.length + 1) = 2 * 2 ^ a.length by ring]
    have hk : (0:ℝ) < 2 ^ a.length := by positivity
    field_simp
    ring
theorem sf_toNat_revReg_aux (ws : List ℕ) : ∀ (R : Reg) (β : qs.Basis), R.qubits = ws →
    RegEncoding.toNat (revReg R) β = sf_val (ws.map fun q => RegEncoding.bit q β) := by
  induction ws with
  | nil =>
    intro R β hR
    have hlt := RegEncoding.toNat_lt_ASize (revReg R) β
    have : ASize (revReg R) = 1 := by simp [ASize, regSize, revReg, Reg.width, hR]
    rw [this] at hlt
    simp [sf_val]
    omega
  | cons q rest ih =>
    intro R β hR
    have hnd : rest.Nodup := by
      have := R.nodup
      rw [hR] at this
      exact (List.nodup_cons.1 this).2
    let R' : Reg := ⟨rest, hnd⟩
    rw [sf_toNat_revReg_cons R R' q rest hR rfl β, ih R' β rfl, List.map_cons, sf_val]
    simp only [R', Reg.width, List.length_map]
    ring

/-- N17b. Link: `toNat (revReg R) β = val (bits of R's wires, in order)`. -/
theorem sf_toNat_revReg (R : Reg) (β : qs.Basis) :
    RegEncoding.toNat (revReg R) β = sf_val (R.qubits.map fun q => RegEncoding.bit q β) :=
  sf_toNat_revReg_aux R.qubits R β rfl

-- BLOCK J: N18_20.lean 215-446 (N18-N20; its sf_ex_add dropped, uses renamed sf_ex_add')
theorem sf_ex_neg_mul (r : ℝ) : sf_ex (-r) * sf_ex r = 1 := by
  rw [← sf_ex_add', neg_add_cancel]
  simp [sf_ex]

theorem sf_evalL_sum (L : LowGate) {ι : Type*} (s : Finset ι) (f : ι → qs.State) :
    LowerGateClass.evalL L (∑ i ∈ s, f i) = ∑ i ∈ s, LowerGateClass.evalL L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using LowerGateClass.evalL_smul (qs := qs) L 0 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LowerGateClass.evalL_add, ih]

/-- Weighted version of the N16 split (weight `g` on the output basis state). -/
theorem sf_wsplit (R R' : Reg) (q : ℕ) (rest : List ℕ)
    (hR : R.qubits = q :: rest) (hR' : R'.qubits = rest) (β : qs.Basis) (g : qs.Basis → ℂ) :
    ∑ y ∈ Finset.range (2 ^ (R'.width + 1)),
        (g (RegEncoding.writeNat R y β) *
          qftPhase (2 ^ (R'.width + 1)) (RegEncoding.toNat (revReg R) β) y) •
          qs.ket (RegEncoding.writeNat R y β) =
      ∑ c ∈ Finset.range 2, ∑ y ∈ Finset.range (2 ^ R'.width),
        (g (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β)) *
          ((if RegEncoding.bit q β = true ∧ c = 1 then (-1 : ℂ) else 1) *
            qftPhase (2 ^ (R'.width + 1)) (RegEncoding.toNat (revReg R') β) c *
            qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R') β) y)) •
          qs.ket (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) c β)) := by
  have hx := sf_toNat_revReg_cons R R' q rest hR hR' β
  have hm1 : 1 ≤ regSize R := by simp [regSize, Reg.width, hR]
  have hsplit := sf_split_regs R R' q rest hR hR' ⟨1, hm1⟩ rfl
  have hA2 : ASize (qubitReg q) = 2 := by
    simp [ASize, regSize, Reg.width, qubitReg, Reg.singleton]
  have hAR' : ASize R' = 2 ^ R'.width := rfl
  have hsq := sf_omega_sq R'.width
  have hh := sf_omega_half R'.width
  have hN := Shor.Model.omega_pow_card (R'.width + 1)
  rw [sf_sum_split_pow]
  refine Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (fun y hy => ?_))
  have hc2 : c < 2 := Finset.mem_range.1 hc
  have hy2 : y < 2 ^ R'.width := Finset.mem_range.1 hy
  have h1 : c < ASize (splitLeft R ⟨1, hm1⟩) := by rw [hsplit.1, hA2]; exact hc2
  have h2 : y < ASize (splitRight R ⟨1, hm1⟩) := by rw [hsplit.2, hAR']; exact hy2
  have hws := RegEncoding.writeNat_split R ⟨1, hm1⟩ y c β h1 h2
  rw [hsplit.1, hsplit.2, hA2] at hws
  rw [hws]
  congr 2
  unfold qftPhase ωPow
  rw [hx]
  have e : (RegEncoding.toNat (revReg R') β + 2 ^ R'.width * (RegEncoding.bit q β).toNat) * (c + 2 * y)
      = RegEncoding.toNat (revReg R') β * c + 2 * (RegEncoding.toNat (revReg R') β * y)
        + 2 ^ R'.width * ((RegEncoding.bit q β).toNat * c)
        + 2 ^ (R'.width + 1) * ((RegEncoding.bit q β).toNat * y) := by ring
  rw [e, pow_add, pow_add, pow_add, pow_mul (ω (2 ^ (R'.width + 1))) 2,
    pow_mul (ω (2 ^ (R'.width + 1))) (2 ^ R'.width),
    pow_mul (ω (2 ^ (R'.width + 1))) (2 ^ (R'.width + 1)), hsq, hh, hN, one_pow, mul_one]
  have hσ : (-1 : ℂ) ^ ((RegEncoding.bit q β).toNat * c) =
      if RegEncoding.bit q β = true ∧ c = 1 then -1 else 1 := by
    interval_cases c <;> cases RegEncoding.bit q β <;> simp
  rw [hσ]
  ring

theorem sf_writeNat_width_zero {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (R : Reg) (hw : R.width = 0) (β : qs.Basis) :
    RegEncoding.writeNat R 0 β = β := by
  have hlt := RegEncoding.toNat_lt_ASize R β
  have h0 : RegEncoding.toNat R β = 0 := by
    simp [ASize, regSize, hw] at hlt
    omega
  rw [← h0]
  exact RegEncoding.writeNat_toNat R β

/-- N18. Rows invariant on kets. -/
theorem sf_rows_ket (b : ℕ) (R : Reg) (ws : List ℕ) (hR : R.qubits = ws) (hb : ws.length + 1 ≤ b)
    (β : qs.Basis) :
    LowerGateClass.evalL (rows b ws) (qs.ket β) =
      sf_ex (-sf_gphase ws β 2) •
        (((1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ)) •
          ∑ y : Fin (2 ^ R.width),
            (sf_ex (-sf_gphase ws.reverse (RegEncoding.writeNat R y.1 β) 2) *
                qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) β) y.1) •
              qs.ket (RegEncoding.writeNat R y.1 β)) := by
  induction ws generalizing R β with
  | nil =>
    have hw : R.width = 0 := by simp [Reg.width, hR]
    rw [Fin.sum_univ_eq_sum_range (fun y => (sf_ex (-sf_gphase [].reverse (RegEncoding.writeNat R y β) 2) *
                qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) β) y) •
              qs.ket (RegEncoding.writeNat R y β))]
    rw [hw]
    simp [rows, LowerGateClass.evalL_id, sf_gphase, sf_gb, sf_ex, qftPhase, ωPow,
      sf_writeNat_width_zero R hw]
  | cons q rest ih =>
    have hndR := R.nodup
    rw [hR] at hndR
    have hq : q ∉ rest := (List.nodup_cons.1 hndR).1
    have hnd : rest.Nodup := (List.nodup_cons.1 hndR).2
    set R' : Reg := ⟨rest, hnd⟩ with hR'def
    have hR' : R'.qubits = rest := rfl
    have hw : R.width = R'.width + 1 := by simp [Reg.width, hR, R']
    have hlen : (q :: rest).length = R'.width + 1 := by simp [Reg.width, R']
    have hb' : rest.length + 1 ≤ b := by simp at hb; omega
    have hrows : ∀ ψ : qs.State, LowerGateClass.evalL (rows b (q :: rest)) ψ =
        LowerGateClass.evalL (rows b rest)
          (LowerGateClass.evalL (LowGate.H q ;; fanout q rest ;; negGrad rest 3 ;; unfanout q rest) ψ) := by
      intro ψ
      have ht : rest.take (b - 2) = rest := List.take_of_length_le (by simp at hb; omega)
      simp only [rows, ht, LowerGateClass.evalL_seq]
    -- notation
    set a : List Bool := rest.map (fun p => RegEncoding.bit p β) with ha
    have hqbit : ∀ cb : Bool, RegEncoding.bit q (RegEncoding.writeNat (qubitReg q) cb.toNat β) = cb := by
      intro cb; cases cb
      · exact sf_bit_writeNat_qubitReg_zero q β
      · exact sf_bit_writeNat_qubitReg_one q β
    have hbits : ∀ v : ℕ, rest.map (fun p => RegEncoding.bit p (RegEncoding.writeNat (qubitReg q) v β)) = a := by
      intro v
      rw [ha]
      apply List.map_congr_left
      intro p hp
      apply sf_bit_writeNat_qubitReg_ne
      rintro rfl
      exact hq hp
    have halen : a.length = R'.width := by simp [ha, Reg.width, R']
    have hxval : RegEncoding.toNat (revReg R') β = sf_val a := sf_toNat_revReg R' β
    have hxw : ∀ v : ℕ, RegEncoding.toNat (revReg R') (RegEncoding.writeNat (qubitReg q) v β)
        = RegEncoding.toNat (revReg R') β := by
      intro v
      apply sf_toNat_eq_of_bits
      intro p hp
      apply RegEncoding.bit_writeNat_out
      simp only [revReg, List.mem_reverse, hR'] at hp
      simp only [qubitReg, Reg.singleton, List.mem_singleton]
      rintro rfl
      exact hq hp
    have hgq : sf_gphase (q :: rest) β 2 = sf_gb a 3 := by
      unfold sf_gphase
      rw [List.map_cons, ← ha]
      simp only [sf_gb]
      split_ifs <;> norm_num
    have hkey : ∀ cb : Bool,
        sf_cph q rest 3 (RegEncoding.writeNat (qubitReg q) cb.toNat β) *
            sf_ex (-sf_gphase rest (RegEncoding.writeNat (qubitReg q) cb.toNat β) 2) =
          sf_ex (-sf_gphase (q :: rest) β 2) *
            sf_ex (-(if cb then (1 / 2 : ℝ) - 2 / 2 ^ (R'.width + 2) else 0)) *
            qftPhase (2 ^ (R'.width + 1)) (RegEncoding.toNat (revReg R') β) cb.toNat := by
      intro cb
      rw [hgq]
      unfold sf_cph sf_gphase
      rw [hqbit, hbits, sf_phase_alg, hxval, halen]
    have hout : ∀ (cb : Bool) (y : ℕ),
        sf_ex (-sf_gphase (q :: rest).reverse
            (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) cb.toNat β)) 2) =
          sf_ex (-sf_gphase rest.reverse
            (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) cb.toNat β)) 2) *
            sf_ex (-(if cb then (1 / 2 : ℝ) - 2 / 2 ^ (R'.width + 2) else 0)) := by
      intro cb y
      have hb1 : RegEncoding.bit q (RegEncoding.writeNat R' y (RegEncoding.writeNat (qubitReg q) cb.toNat β))
          = cb := by
        rw [RegEncoding.bit_writeNat_out R' y _ q (by rw [hR']; exact hq), hqbit]
      unfold sf_gphase
      rw [List.reverse_cons, List.map_append, sf_gb_append, ← sf_ex_add', neg_add]
      congr 2
      simp only [List.map_cons, List.map_nil, sf_gb, hb1, List.length_map, List.length_reverse, add_zero]
      have : 2 + rest.length = R'.width + 2 := by simp [Reg.width, R']; ring
      rw [this]
    have hs := sf_wsplit R R' q rest hR hR' β (fun γ => sf_ex (-sf_gphase (q :: rest).reverse γ 2))
    beta_reduce at hs
    rw [hrows, sf_row_ket q rest hq hnd β]
    simp only [LowerGateClass.evalL_smul, LowerGateClass.evalL_add]
    rw [ih R' hR' hb' (RegEncoding.writeNat (qubitReg q) 0 β),
      ih R' hR' hb' (RegEncoding.writeNat (qubitReg q) 1 β)]
    rw [Fin.sum_univ_eq_sum_range (fun y => (sf_ex (-sf_gphase (q :: rest).reverse (RegEncoding.writeNat R y β) 2) *
                qftPhase (2 ^ R.width) (RegEncoding.toNat (revReg R) β) y) •
              qs.ket (RegEncoding.writeNat R y β))]
    rw [hw, sf_sqrt_split, hs]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.sum_range]
    simp only [Finset.smul_sum, smul_add, smul_smul]
    have k0 := hkey false
    have k1 := hkey true
    have o0 := hout false
    have o1 := hout true
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true] at k0 k1 o0 o1
    simp only [hxw]
    congr 1 <;> refine Finset.sum_congr rfl (fun y _ => ?_) <;> congr 1
    · rw [o0 y]
      simp only [show (0 : ℕ) ≠ 1 from by decide, and_false, ite_false]
      linear_combination (1 / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt ((2 ^ R'.width : ℕ) : ℝ) : ℂ)) *
        sf_ex (-sf_gphase rest.reverse (RegEncoding.writeNat R' (↑y) (RegEncoding.writeNat (qubitReg q) 0 β)) 2) *
        qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R') β) ↑y) * k0
    · rw [o1 y]
      simp only [and_true]
      linear_combination ((if RegEncoding.bit q β = true then (-1 : ℂ) else 1) *
        (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt ((2 ^ R'.width : ℕ) : ℝ) : ℂ)) *
        sf_ex (-sf_gphase rest.reverse (RegEncoding.writeNat R' (↑y) (RegEncoding.writeNat (qubitReg q) 1 β)) 2) *
        qftPhase (2 ^ R'.width) (RegEncoding.toNat (revReg R') β) ↑y) * k1

theorem sf_ex_mul_neg (r : ℝ) : sf_ex r * sf_ex (-r) = 1 := by
  rw [mul_comm, sf_ex_neg_mul]

/-- N19. C1 on kets, for the circuit itself (no `U`). -/
theorem sf_pgQFT_ket (R : Reg) (b : ℕ) (hb : R.width + 1 ≤ b) (β : qs.Basis) :
    LowerGateClass.evalL (pgQFT R.qubits b) (qs.ket β) = sf_spec qs R β := by
  have hlen : R.qubits.length + 1 ≤ b := hb
  have h1 : R.qubits.take (b - 1) = R.qubits := List.take_of_length_le (by omega)
  have h2 : R.qubits.reverse.take (b - 1) = R.qubits.reverse :=
    List.take_of_length_le (by simp only [List.length_reverse]; omega)
  have hF : ∀ ψ : qs.State, LowerGateClass.evalL (pgQFT R.qubits b) ψ =
      LowerGateClass.evalL (sLayer R.qubits ;; negGrad R.qubits.reverse 2)
        (LowerGateClass.evalL (rows b R.qubits)
          (LowerGateClass.evalL (sLayer R.qubits ;; negGrad R.qubits 2) ψ)) := by
    intro ψ
    simp only [pgQFT, h1, h2, LowerGateClass.evalL_seq]
  rw [hF, sf_diag_in, LowerGateClass.evalL_smul, sf_rows_ket b R R.qubits rfl hlen β, smul_smul,
    sf_ex_mul_neg, one_smul]
  simp only [LowerGateClass.evalL_smul, sf_evalL_sum, sf_diag_out, smul_smul]
  unfold sf_spec
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [mul_right_comm, sf_ex_neg_mul, one_mul]

/-- N20. C1 for every `U : QFTRevOp` and every state. -/
theorem sf_C1_gen (R : Reg) (b : ℕ) (hb : R.width + 1 ≤ b) (U : QFTRevOp qs R) (ψ : qs.State) :
    LowerGateClass.evalL (pgQFT R.qubits b) ψ = U.op ψ := by
  have f0 : LowerGateClass.evalL (pgQFT R.qubits b) (0 : qs.State) = 0 := by
    simpa using LowerGateClass.evalL_smul (qs := qs) (pgQFT R.qubits b) 0 0
  have g0 : U.op 0 = 0 := by simpa using U.op_smul 0 0
  refine qs.state_induction (fun ψ => LowerGateClass.evalL (pgQFT R.qubits b) ψ = U.op ψ) ?_ ?_ ?_ ?_ ψ
  · rw [f0, g0]
  · intro ψ φ hψ hφ
    rw [LowerGateClass.evalL_add, U.op_add, hψ, hφ]
  · intro a ψ hψ
    rw [LowerGateClass.evalL_smul, U.op_smul, hψ]
  · intro β
    rw [sf_pgQFT_ket R b hb β, U.op_ket]
    rfl

end LayerC

-- BLOCK K: N21_22.lean 713-851 (Layer D: sf_adj_from_Ins, sf_orth, sf_FV)
section LayerD
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- N22. -/
theorem sf_adj_from_Ins (L F : LowGate) (s : ℂ) (ε : ℝ) (hs : ‖s‖ = 1)
    (hLs : sf_Surj qs L) (hLi : sf_Iso qs L) (hFi : sf_Iso qs F)
    (hI : sf_Ins qs s ε L F) (W : qs.State → qs.State)
    (hFW : ∀ ψ, LowerGateClass.evalL F (W ψ) = ψ) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.adj L) ψ - s • W ψ‖ ≤ ε * ‖ψ‖ := by
  have _ := hs
  have hχ : ‖W ψ‖ = ‖ψ‖ := by rw [← hFi (W ψ), hFW ψ]
  have h1 := hI (W ψ)
  rw [hFW ψ, hχ] at h1
  obtain ⟨ρ, hρ⟩ := hLs (ψ - s • LowerGateClass.evalL L (W ψ))
  have hA : LowerGateClass.evalL (LowGate.adj L) (ψ - s • LowerGateClass.evalL L (W ψ)) = ρ := by
    rw [← hρ, LowerGateClass.evalL_adj_apply]
  have hnρ : ‖ρ‖ = ‖ψ - s • LowerGateClass.evalL L (W ψ)‖ := by
    rw [← hρ, hLi ρ]
  have hdec : ψ = (ψ - s • LowerGateClass.evalL L (W ψ)) + s • LowerGateClass.evalL L (W ψ) := by
    abel
  have hAψ : LowerGateClass.evalL (LowGate.adj L) ψ = ρ + s • W ψ := by
    conv_lhs => rw [hdec]
    rw [LowerGateClass.evalL_add, LowerGateClass.evalL_smul, LowerGateClass.evalL_adj_apply, hA]
  rw [hAψ, add_sub_cancel_right, hnρ]
  exact h1

/-- Orthogonality of the QFT phases. -/
theorem sf_orth (w : ℕ) (y y' : ℕ) (hy : y < 2 ^ w) (hy' : y' < 2 ^ w) :
    ∑ x ∈ Finset.range (2 ^ w),
      (starRingEnd ℂ) (qftPhase (2 ^ w) x y) * qftPhase (2 ^ w) x y'
      = if y = y' then ((2 ^ w : ℕ) : ℂ) else 0 := by
  have hz0 : ω (2 ^ w) ≠ 0 := Shor.Model.omega_ne_zero _
  have hz1 : (ω (2 ^ w)) ^ (2 ^ w) = 1 := Shor.Model.omega_pow_card w
  have hterm : ∀ x : ℕ, (starRingEnd ℂ) (qftPhase (2 ^ w) x y) * qftPhase (2 ^ w) x y'
      = (ω (2 ^ w) ^ y' * (ω (2 ^ w) ^ y)⁻¹) ^ x := by
    intro x
    unfold qftPhase ωPow
    rw [Shor.Model.conj_omega_pow, mul_comm x y, mul_comm x y', pow_mul, pow_mul, ← inv_pow,
      ← mul_pow, mul_comm]
  simp only [hterm]
  by_cases hyy : y = y'
  · subst hyy
    rw [ite_eq_left rfl, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
    simp
  · rw [ite_eq_right hyy]
    have htne : ω (2 ^ w) ^ y' * (ω (2 ^ w) ^ y)⁻¹ ≠ 1 := by
      intro hc
      have hpx : ω (2 ^ w) ^ y ≠ 0 := pow_ne_zero _ hz0
      have he : ω (2 ^ w) ^ y' = ω (2 ^ w) ^ y := by field_simp at hc; exact hc
      exact hyy ((Shor.Model.omega_primitive w).pow_inj hy hy' he.symm)
    have htN : (ω (2 ^ w) ^ y' * (ω (2 ^ w) ^ y)⁻¹) ^ (2 ^ w) = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm y' (2 ^ w),
        mul_comm y (2 ^ w), pow_mul, pow_mul, hz1, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq htne, htN]
    simp

/-- N21. Fourier inversion. -/
theorem sf_FV (R : Reg) (b : ℕ) (hb : R.width + 1 ≤ b) (V : QFTRevInvOp qs R) (ψ : qs.State) :
    LowerGateClass.evalL (pgQFT R.qubits b) (V.op ψ) = ψ := by
  have key : ∀ β : qs.Basis,
      LowerGateClass.evalL (pgQFT R.qubits b) (V.op (qs.ket β)) = qs.ket β := by
    intro β
    have hsum : ∀ (s : Finset (Fin (2 ^ R.width))) (f : Fin (2 ^ R.width) → qs.State),
        LowerGateClass.evalL (pgQFT R.qubits b) (∑ i ∈ s, f i)
          = ∑ i ∈ s, LowerGateClass.evalL (pgQFT R.qubits b) (f i) :=
      fun s f => map_sum (sf_evalLin (qs := qs) (pgQFT R.qubits b)) f s
    have hASrev : ASize (revReg R) = 2 ^ R.width := by
      simp [ASize, regSize, revReg, Reg.width]
    have hASR : ASize R = 2 ^ R.width := rfl
    have hxw : ∀ x : Fin (2 ^ R.width),
        RegEncoding.toNat (revReg R) (RegEncoding.writeNat (revReg R) x.1 β) = x.1 := by
      intro x
      exact RegEncoding.toNat_writeNat_of_lt (revReg R) x.1 β (by rw [hASrev]; exact x.2)
    have hww : ∀ (x y' : ℕ), RegEncoding.writeNat R y' (RegEncoding.writeNat (revReg R) x β)
        = RegEncoding.writeNat R y' β := by
      intro x y'
      apply RegEncoding.basis_ext
      intro q
      by_cases hq : q ∈ R.qubits
      · exact RegEncoding.bit_writeNat_in R y' _ _ q hq
      · rw [RegEncoding.bit_writeNat_out R y' _ q hq, RegEncoding.bit_writeNat_out R y' _ q hq]
        apply RegEncoding.bit_writeNat_out
        simpa [revReg] using hq
    rw [V.op_ket, LowerGateClass.evalL_smul, hsum]
    have hylt : RegEncoding.toNat R β < 2 ^ R.width := by
      have := RegEncoding.toNat_lt_ASize R β
      rwa [hASR] at this
    set y := RegEncoding.toNat R β with hy
    set c : ℂ := (1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ) with hc
    have hcc : c * c * ((2 ^ R.width : ℕ) : ℂ) = 1 := by
      rw [hc, div_mul_div_comm, one_mul,
        Shor.Model.sqrt_two_pow_sq R.width]
      exact one_div_mul_cancel (by exact_mod_cast Shor.Model.two_pow_ne_zero_nat R.width)
    have hterm : ∀ x : Fin (2 ^ R.width),
        LowerGateClass.evalL (pgQFT R.qubits b)
          ((starRingEnd ℂ) (qftPhase (2 ^ R.width) x.1 y) •
            qs.ket (RegEncoding.writeNat (revReg R) x.1 β))
        = (starRingEnd ℂ) (qftPhase (2 ^ R.width) x.1 y) •
            (c • ∑ y' : Fin (2 ^ R.width),
              qftPhase (2 ^ R.width) x.1 y'.1 • qs.ket (RegEncoding.writeNat R y'.1 β)) := by
      intro x
      rw [LowerGateClass.evalL_smul, sf_pgQFT_ket R b hb, sf_spec, hxw x]
      simp only [hww]
      rfl
    simp only [hterm]
    have hfin : ∀ (g : ℕ → qs.State),
        ∑ y' : Fin (2 ^ R.width), g y'.1 = ∑ y' ∈ Finset.range (2 ^ R.width), g y' :=
      fun g => Fin.sum_univ_eq_sum_range g _
    have hcomb : ∑ x : Fin (2 ^ R.width), (starRingEnd ℂ) (qftPhase (2 ^ R.width) x.1 y) •
            (c • ∑ y' : Fin (2 ^ R.width),
              qftPhase (2 ^ R.width) x.1 y'.1 • qs.ket (RegEncoding.writeNat R y'.1 β))
        = c • ∑ y' ∈ Finset.range (2 ^ R.width),
            (∑ x ∈ Finset.range (2 ^ R.width), (starRingEnd ℂ) (qftPhase (2 ^ R.width) x y) *
              qftPhase (2 ^ R.width) x y') • qs.ket (RegEncoding.writeNat R y' β) := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      simp only [Finset.sum_range]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      ring
    rw [hcomb]
    have horth : ∀ y' ∈ Finset.range (2 ^ R.width),
        (∑ x ∈ Finset.range (2 ^ R.width), (starRingEnd ℂ) (qftPhase (2 ^ R.width) x y) *
              qftPhase (2 ^ R.width) x y') • qs.ket (RegEncoding.writeNat R y' β)
        = if y = y' then ((2 ^ R.width : ℕ) : ℂ) • qs.ket (RegEncoding.writeNat R y' β) else 0 := by
      intro y' hy'
      rw [sf_orth R.width y y' hylt (Finset.mem_range.1 hy')]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq (Finset.range (2 ^ R.width)) y
      (fun y' => ((2 ^ R.width : ℕ) : ℂ) • qs.ket (RegEncoding.writeNat R y' β))]
    rw [ite_eq_left (Finset.mem_range.2 hylt), smul_smul, smul_smul, hcc, one_smul, hy,
      RegEncoding.writeNat_toNat]
  have f0 := sf_ext_of_ket (qs := qs)
    (fun ψ => LowerGateClass.evalL (pgQFT R.qubits b) (V.op ψ)) (fun ψ => ψ)
    (fun ψ χ => by rw [V.op_add, LowerGateClass.evalL_add])
    (fun a ψ => by rw [V.op_smul, LowerGateClass.evalL_smul])
    (fun _ _ => rfl) (fun _ _ => rfl) key
  exact f0 ψ

end LayerD

-- BLOCK L: C0.lean 7-70 (sf_C0 helpers)
theorem sf_ASize_rev (R : Reg) : ASize (revReg R) = 2 ^ R.width := by
  simp [ASize, regSize, Reg.width, revReg]

noncomputable def sf_f (R : Reg) (y : Fin (ASize (revReg R))) : Fin (2 ^ R.width) :=
  ⟨Model.mToNat R (Model.mWriteNat (revReg R) y.1 (fun _ => false)), Model.mToNat_lt R _⟩

theorem sf_write (R : Reg) (y : Fin (ASize (revReg R))) (b : Model.ModelBasis) :
    Model.mWriteNat (revReg R) y.1 b = Model.mWriteNat R (sf_f R y).1 b := by
  funext q
  by_cases hq : q ∈ R.qubits
  · obtain ⟨i, rfl⟩ := Model.exists_get_of_mem hq
    have h1 := Model.testBit_mToNat R (Model.mWriteNat (revReg R) y.1 (fun _ => false)) i
    have hmem : R.get i ∈ (revReg R).qubits := by
      simpa [revReg] using hq
    have h2 : Model.mWriteNat (revReg R) y.1 b (R.get i)
        = Model.mWriteNat (revReg R) y.1 (fun _ => false) (R.get i) := by
      simp [Model.mWriteNat, hmem]
    rw [h2, ← h1]
    simp [Model.mWriteNat, hq, sf_f, Model.idxOf_get]
  · have hq' : q ∉ (revReg R).qubits := by simpa [revReg] using hq
    simp [Model.mWriteNat, hq, hq']

theorem sf_inj (R : Reg) : Function.Injective (sf_f R) := by
  intro y y' h
  have key : ∀ z : Fin (ASize (revReg R)),
      z.1 = Model.mToNat (revReg R) (Model.mWriteNat R (sf_f R z).1 (fun _ => false)) := by
    intro z
    rw [← sf_write, Model.mToNat_mWriteNat _ z.2]
  apply Fin.ext
  rw [key y, key y', h]

noncomputable def sf_e1 (R : Reg) : Fin (ASize (revReg R)) ≃ Fin (2 ^ R.width) :=
  Equiv.ofBijective (sf_f R) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨sf_inj R, by simp [sf_ASize_rev]⟩)

noncomputable def sf_e2 (R : Reg) : Fin (ASize (revReg R)) ≃ Fin (2 ^ R.width) :=
  finCongr (sf_ASize_rev R)

noncomputable def sf_M (R : Reg) : Matrix (Fin (ASize (revReg R))) (Fin (ASize (revReg R))) ℂ :=
  (Model.qftMatrix R.width).submatrix (sf_e1 R) (sf_e2 R)

theorem sf_M_unitary (R : Reg) : sf_M R ∈ Matrix.unitaryGroup (Fin (ASize (revReg R))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hQ := Matrix.mem_unitaryGroup_iff'.mp (Model.qftMatrix_unitary R.width)
  unfold sf_M
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ (sf_e1 R).bijective, ← Matrix.star_eq_conjTranspose, hQ,
    Matrix.submatrix_one_equiv]

noncomputable def sf_op (R : Reg) : Model.State ≃ₗᵢ[ℂ] Model.State :=
  Model.blockLift (revReg R) (sf_M R) (sf_M_unitary R)

theorem sf_op_ket (R : Reg) (b : Model.ModelBasis) :
    sf_op R (Model.ket b) =
    ((1 / Real.sqrt ((2 ^ R.width : ℕ) : ℝ) : ℂ)) •
      ∑ y : Fin (2 ^ R.width),
        qftPhase (2 ^ R.width) (Model.mToNat (revReg R) b) y.1 •
          Model.ket (Model.mWriteNat R y.1 b) := by
  refine (Model.blockLift_ket _ _ _ b).trans ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (sf_e1 R) _ _ fun y => ?_
  rw [sf_write, smul_smul]
  simp [sf_M, Model.qftMatrix, sf_e2, sf_e1, Model.blockIdx]

/-! ## Final claims -/

-- BLOCK M: sf_C0 = C0.lean 72-78
theorem sf_C0 : QFTRevOpModelClaim := by
  intro R
  exact ⟨{
    op := sf_op R
    op_add := fun ψ χ => map_add _ ψ χ
    op_smul := fun a ψ => map_smul _ a ψ
    op_ket := fun b => sf_op_ket R b }⟩

-- BLOCK N: Skeleton.lean 479-482 (sf_C1)
/-- **C1.** -/
theorem sf_C1 : PgQFTExactClaim := by
  intro qs _ _ R b _ hb U ψ
  exact sf_C1_gen R b hb U ψ

-- BLOCK O: N12_13.lean 992-1003 (sf_C2)
/-- **C2.** From `sf_trunc_Ins` (N13b), `sf_Ins_swap` (N7d), `sf_C1_gen` (N20) at `b₁ = max b (n+1)`. -/
theorem sf_C2 : PgQFTTruncClaim := by
  intro qs _ _ R b hb U ψ
  have hI := sf_trunc_Ins (qs := qs) R.qubits R.nodup b hb
  have hsw := sf_Ins_swap hI (sf_norm_ex _) ψ
  have hF := sf_C1_gen (qs := qs) R (max b (R.qubits.length + 1)) (by simp [Reg.width]) U ψ
  have hinv : (sf_ex (-census R.qubits.length b))⁻¹ =
      Complex.exp (((Real.pi * census R.width b : ℝ) : ℂ) * Complex.I) := by
    unfold sf_ex
    rw [← Complex.exp_neg]; congr 1; simp [Reg.width]
  rw [hinv, hF] at hsw
  exact hsw

-- BLOCK P: N21_22.lean 853-867 (sf_C3)
/-- **C3.** -/
theorem sf_C3 : PgQFTAdjClaim := by
  intro qs _ _ R b hb V ψ
  have hnd : R.qubits.Nodup := R.nodup
  have hlen : R.qubits.length = R.width := rfl
  have hmax : max b (R.qubits.length + 1) = max b (R.width + 1) := by rw [hlen]
  have hI := sf_trunc_Ins (qs := qs) R.qubits hnd b hb
  have hge : R.width + 1 ≤ max b (R.width + 1) := le_max_right _ _
  rw [hlen] at hI
  have h := sf_adj_from_Ins (qs := qs) (pgQFT R.qubits b) (pgQFT R.qubits (max b (R.width + 1)))
    (sf_ex (-census R.width b)) (Real.pi * census R.width b) (sf_norm_ex _)
    (sf_Surj_Frag (sf_Frag_pgQFT _ _)) (sf_Iso_Frag (sf_Frag_pgQFT _ _))
    (sf_Iso_Frag (sf_Frag_pgQFT _ _)) (by simpa [hlen] using hI) V.op
    (fun ψ => sf_FV R _ hge V ψ) ψ
  simpa [sf_ex, mul_comm, mul_assoc] using h

end Shor.VE2.GradQFT


namespace Shor.VE2.Reference
open Shor Shor.VE2.GradQFT

/-- Reference-name alias (`packages/VE-P18/_judge/Reference.lean`). -/
theorem ve_p18_model : QFTRevOpModelClaim :=
  Shor.VE2.GradQFT.sf_C0

/-- Reference-name alias (`packages/VE-P18/_judge/Reference.lean`). -/
theorem ve_p18_exact : PgQFTExactClaim :=
  Shor.VE2.GradQFT.sf_C1

/-- Reference-name alias (`packages/VE-P18/_judge/Reference.lean`). -/
theorem ve_p18_trunc : PgQFTTruncClaim :=
  Shor.VE2.GradQFT.sf_C2

/-- Reference-name alias (`packages/VE-P18/_judge/Reference.lean`). -/
theorem ve_p18_adj : PgQFTAdjClaim :=
  Shor.VE2.GradQFT.sf_C3

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p18_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p18_model

/-- info: 'Shor.VE2.Reference.ve_p18_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p18_exact

/-- info: 'Shor.VE2.Reference.ve_p18_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p18_trunc

/-- info: 'Shor.VE2.Reference.ve_p18_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p18_adj
