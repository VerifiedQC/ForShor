import ForShor.Extensions.VE2.WordLift

/-!
# W10 · Full Kernel Discharge of `Words.WordAccuracy Model.qs`

Proves all 30 scalar Frobenius error bounds (`k = 4 .. 33`) inside Lean's kernel,
discharging `Shor.VE2.Native.Words.WordAccuracy Shor.Model.qs` with ZERO external
numerical premises and ZERO `native_decide` (axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`).

## Algebraic Method (Zero `π`, Zero Taylor Series, Zero `ℚ` Normalization in Kernel)
1. **Exact zero-multiplication word evaluation** in `ℤ[√2, i][1/2]`: every gate in
   `{h, x, z, s, t}` acts on the right of a shared-shift `2×2` matrix `MatZ` using
   only integer additions, negations, doublings, and two non-recursive halving steps
   (`max_s ≤ 36`, `max_bits ≤ 36` across all 30 words).
2. **Quarter-turn phase factoring**: for every `k ∈ {4, ..., 33}`,
   `(entry k).phasePi + 1 / 2^k = m_k / 4 + 2 * q_k` (`m_k ∈ 0..7`, `q_k ∈ 0..1`).
   Multiplying the residual `E_k` by the unit scalar `sf_ex (1 / 2^k)` preserves its
   Frobenius norm identically and absorbs the entire global phase into `ω^{m_k}` inside
   the exact algebraic matrix, leaving only `diag(e^{+iπ/2^k}, e^{-iπ/2^k})`.
3. **Algebraic half-angle dyadic intervals** at fixed scale `S = 2^180`:
   - `√2` certified by `r2Lo^2 ≤ 2 * S^2 ≤ r2Hi^2`.
   - `k = 2` (`cos(π/4) = sin(π/4) = √2 / 2`) certified by `2 * cLo^2 ≤ S^2 ≤ 2 * cHi^2`.
   - `k → k + 1` (`k = 2 .. 32`) certified purely from `Real.cos_two_mul` and
     `Real.sin_two_mul` via 4 exact integer multiplications per step.
4. **Fixed-point Frobenius bound**: each of the 30 words is checked individually via
   pure cross-multiplied integer arithmetic (`tot * den^2 ≤ num^2 * 2^(2*(ms+180))`)
   and closed by `Words.wordAccuracy_of_frobenius`.
-/

open Shor Shor.Model Shor.Model.QuantumLib Shor.VE2.GradQFT Shor.VE2.Native.Words

namespace Shor.VE2.Native.Words.KernelCert

/-! ## 1. Exact algebraic ring `ℤ[√2, i]` with shared dyadic shift -/

structure Z4 where
  ar : ℤ
  br : ℤ
  ai : ℤ
  bi : ℤ
deriving DecidableEq

structure MatZ where
  e00 : Z4
  e01 : Z4
  e10 : Z4
  e11 : Z4
  s : ℕ
deriving DecidableEq

noncomputable def Z4.toC (z : Z4) : ℂ :=
  ⟨(z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2, (z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2⟩

noncomputable def MatZ.entry (M : MatZ) (i j : Fin 2) : ℂ :=
  let z := match i, j with
    | 0, 0 => M.e00
    | 0, 1 => M.e01
    | 1, 0 => M.e10
    | 1, 1 => M.e11
  ((1 : ℝ) / ((2 : ℝ) ^ M.s) : ℝ) • z.toC

noncomputable def MatZ.toMat (M : MatZ) : CSquare 2 :=
  fun i j => M.entry i j

def zZero : Z4 := ⟨0, 0, 0, 0⟩
def zOne : Z4 := ⟨1, 0, 0, 0⟩
def zNeg (z : Z4) : Z4 := ⟨-z.ar, -z.br, -z.ai, -z.bi⟩
def zAdd (x y : Z4) : Z4 := ⟨x.ar + y.ar, x.br + y.br, x.ai + y.ai, x.bi + y.bi⟩
def zSub (x y : Z4) : Z4 := ⟨x.ar - y.ar, x.br - y.br, x.ai - y.ai, x.bi - y.bi⟩
def z2 (z : Z4) : Z4 := ⟨2 * z.ar, 2 * z.br, 2 * z.ai, 2 * z.bi⟩
def zMulI (z : Z4) : Z4 := ⟨-z.ai, -z.bi, z.ar, z.br⟩
def zMulSqrt2 (z : Z4) : Z4 := ⟨2 * z.br, z.ar, 2 * z.bi, z.ai⟩
def zMulOmega2 (z : Z4) : Z4 := ⟨2 * (z.br - z.bi), z.ar - z.ai, 2 * (z.br + z.bi), z.ar + z.ai⟩

def zEven (z : Z4) : Bool :=
  (z.ar % 2 == 0) && (z.br % 2 == 0) && (z.ai % 2 == 0) && (z.bi % 2 == 0)

def zHalve (z : Z4) : Z4 := ⟨z.ar / 2, z.br / 2, z.ai / 2, z.bi / 2⟩

def matId : MatZ := ⟨zOne, zZero, zZero, zOne, 0⟩

def halveOnce (M : MatZ) : MatZ :=
  match M.s with
  | 0 => M
  | s' + 1 =>
    if zEven M.e00 && zEven M.e01 && zEven M.e10 && zEven M.e11 then
      ⟨zHalve M.e00, zHalve M.e01, zHalve M.e10, zHalve M.e11, s'⟩
    else
      M

def halve2 (M : MatZ) : MatZ := halveOnce (halveOnce M)

/-- Zero-multiplication right-action `M * denote 1 (pulse 0 c)`. -/
def stepRight (M : MatZ) (c : Char) : MatZ :=
  match c with
  | 'x' => ⟨M.e01, M.e00, M.e11, M.e10, M.s⟩
  | 'z' => ⟨M.e00, zNeg M.e01, M.e10, zNeg M.e11, M.s⟩
  | 's' => ⟨M.e00, zMulI M.e01, M.e10, zMulI M.e11, M.s⟩
  | 't' => halve2 ⟨z2 M.e00, zMulOmega2 M.e01, z2 M.e10, zMulOmega2 M.e11, M.s + 1⟩
  | 'h' =>
    halve2 ⟨zMulSqrt2 (zAdd M.e00 M.e01), zMulSqrt2 (zSub M.e00 M.e01),
            zMulSqrt2 (zAdd M.e10 M.e11), zMulSqrt2 (zSub M.e10 M.e11), M.s + 1⟩
  | _ => M

def scaleOmega (M : MatZ) : MatZ :=
  halve2 ⟨zMulOmega2 M.e00, zMulOmega2 M.e01, zMulOmega2 M.e10, zMulOmega2 M.e11, M.s + 1⟩

def scaleOmegaPow : ℕ → MatZ → MatZ
  | 0, M => M
  | m + 1, M => scaleOmega (scaleOmegaPow m M)

def evalPulses (cs : List Char) : MatZ :=
  cs.foldr (fun c tail => stepRight tail c) matId

/-! ### Algebraic soundness lemmas for `Z4` and `MatZ` -/

private theorem zZero_toC : zZero.toC = 0 := by
  apply Complex.ext <;> simp [zZero, Z4.toC]

private theorem zOne_toC : zOne.toC = 1 := by
  apply Complex.ext <;> simp [zOne, Z4.toC]

private theorem zNeg_toC (z : Z4) : (zNeg z).toC = -z.toC := by
  apply Complex.ext <;> simp [zNeg, Z4.toC] <;> ring

private theorem zAdd_toC (x y : Z4) : (zAdd x y).toC = x.toC + y.toC := by
  apply Complex.ext <;> simp [zAdd, Z4.toC] <;> ring

private theorem zSub_toC (x y : Z4) : (zSub x y).toC = x.toC - y.toC := by
  apply Complex.ext <;> simp [zSub, Z4.toC] <;> ring

private theorem z2_toC (z : Z4) : (z2 z).toC = (2 : ℂ) * z.toC := by
  apply Complex.ext <;> simp [z2, Z4.toC] <;> ring

private theorem zMulI_toC (z : Z4) : (zMulI z).toC = z.toC * Complex.I := by
  apply Complex.ext <;> simp [zMulI, Z4.toC]
  ring

private theorem zMulSqrt2_toC (z : Z4) :
    (zMulSqrt2 z).toC = z.toC * ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zMulSqrt2, Z4.toC]
  · calc (2 : ℝ) * (z.br : ℝ) + (z.ar : ℝ) * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * (z.br : ℝ) + (z.ar : ℝ) * Real.sqrt 2 := by rw [h2]
      _ = ((z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2) * Real.sqrt 2 := by ring
  · calc (2 : ℝ) * (z.bi : ℝ) + (z.ai : ℝ) * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * (z.bi : ℝ) + (z.ai : ℝ) * Real.sqrt 2 := by rw [h2]
      _ = ((z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2) * Real.sqrt 2 := by ring

private theorem exp_pi_div_four :
    Complex.exp ((((Real.pi / 4 : ℝ) : ℂ)) * Complex.I) =
      (((Real.sqrt 2 : ℝ) : ℂ) / 2) * (1 + Complex.I) := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp

private theorem zMulOmega2_toC (z : Z4) :
    (zMulOmega2 z).toC =
      (2 : ℂ) * (z.toC * Complex.exp ((((Real.pi / 4 : ℝ) : ℂ)) * Complex.I)) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [exp_pi_div_four]
  apply Complex.ext <;> simp [zMulOmega2, Z4.toC]
  · calc (2 : ℝ) * ((z.br : ℝ) - (z.bi : ℝ)) + ((z.ar : ℝ) - (z.ai : ℝ)) * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * ((z.br : ℝ) - (z.bi : ℝ)) +
            ((z.ar : ℝ) - (z.ai : ℝ)) * Real.sqrt 2 := by rw [h2]
      _ = 2 * (((z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2) * (Real.sqrt 2 / 2) -
            ((z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2) * (Real.sqrt 2 / 2)) := by ring
  · calc (2 : ℝ) * ((z.br : ℝ) + (z.bi : ℝ)) + ((z.ar : ℝ) + (z.ai : ℝ)) * Real.sqrt 2
        = (Real.sqrt 2 * Real.sqrt 2) * ((z.br : ℝ) + (z.bi : ℝ)) +
            ((z.ar : ℝ) + (z.ai : ℝ)) * Real.sqrt 2 := by rw [h2]
      _ = 2 * (((z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2) * (Real.sqrt 2 / 2) +
            ((z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2) * (Real.sqrt 2 / 2)) := by ring

private theorem zHalve_toC {z : Z4} (he : zEven z = true) :
    (2 : ℂ) * (zHalve z).toC = z.toC := by
  simp only [zEven, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
  have e1 : 2 * (z.ar / 2) = z.ar := by omega
  have e2 : 2 * (z.br / 2) = z.br := by omega
  have e3 : 2 * (z.ai / 2) = z.ai := by omega
  have e4 : 2 * (z.bi / 2) = z.bi := by omega
  apply Complex.ext <;> simp [zHalve, Z4.toC]
  · have r1 : (2 : ℝ) * ((z.ar / 2 : ℤ) : ℝ) = (z.ar : ℝ) := by exact_mod_cast e1
    have r2 : (2 : ℝ) * ((z.br / 2 : ℤ) : ℝ) = (z.br : ℝ) := by exact_mod_cast e2
    rw [← r1, ← r2]; ring
  · have r3 : (2 : ℝ) * ((z.ai / 2 : ℤ) : ℝ) = (z.ai : ℝ) := by exact_mod_cast e3
    have r4 : (2 : ℝ) * ((z.bi / 2 : ℤ) : ℝ) = (z.bi : ℝ) := by exact_mod_cast e4
    rw [← r3, ← r4]; ring

private theorem halveOnce_toMat (M : MatZ) : (halveOnce M).toMat = M.toMat := by
  rcases M with ⟨e00, e01, e10, e11, s⟩
  cases s with
  | zero => rfl
  | succ s' =>
    unfold halveOnce
    dsimp only
    split_ifs with he
    · simp only [Bool.and_eq_true] at he
      obtain ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ := he
      ext i j
      fin_cases i <;> fin_cases j
      · simp [MatZ.toMat, MatZ.entry]; rw [← zHalve_toC h00]; ring
      · simp [MatZ.toMat, MatZ.entry]; rw [← zHalve_toC h01]; ring
      · simp [MatZ.toMat, MatZ.entry]; rw [← zHalve_toC h10]; ring
      · simp [MatZ.toMat, MatZ.entry]; rw [← zHalve_toC h11]; ring
    · rfl

private theorem halve2_toMat (M : MatZ) : (halve2 M).toMat = M.toMat := by
  rw [halve2, halveOnce_toMat, halveOnce_toMat]

private theorem matId_toMat : matId.toMat = (1 : CSquare 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matId, MatZ.toMat, MatZ.entry, zOne_toC, zZero_toC]

/-! ### Explicit `denote 1` matrices for the 5 gates on qubit 0 -/

private def pulse0 (c : Char) : LowGate :=
  match c with
  | 'h' => LowGate.H 0
  | 'x' => LowGate.X 0
  | 's' => LowGate.Phase 0 (1 / 2)
  | 't' => LowGate.Phase 0 (1 / 4)
  | 'z' => LowGate.Phase 0 1
  | _ => LowGate.id

private theorem denote_X0 : denote 1 (LowGate.X 0) = !![(0 : ℂ), 1; 1, 0] := by
  have h0 : permIdx 1 (xPerm 0) 0 = 1 := rfl
  have h1 : permIdx 1 (xPerm 0) 1 = 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [denote, permMatrix, h0, h1]

private theorem denote_Phase0 (θ : Angle) :
    denote 1 (LowGate.Phase 0 θ) =
      !![(1 : ℂ), 0; 0, Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)] := by
  have b0 : idxBasis 1 (0 : Fin 2) 0 = false := rfl
  have b1 : idxBasis 1 (1 : Fin 2) 0 = true := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [denote, diagMatrix, lowPhaseDiag, b0, b1]

private theorem denote_H0 :
    denote 1 (LowGate.H 0) =
      !![(((Real.sqrt 2 : ℝ) : ℂ) / 2), (((Real.sqrt 2 : ℝ) : ℂ) / 2);
         (((Real.sqrt 2 : ℝ) : ℂ) / 2), -(((Real.sqrt 2 : ℝ) : ℂ) / 2)] := by
  have hhs : QuantumLib.hs = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    rw [QuantumLib.hs]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := Model.sqrt_two_sq
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Model.sqrt_two_ne_zero
    field_simp [hne]
    rw [sq, h2]
  have c0 : bitIdx 1 0 false (0 : Fin 2) = 0 := rfl
  have c1 : bitIdx 1 0 false (1 : Fin 2) = 0 := rfl
  have b0 : idxBasis 1 (0 : Fin 2) 0 = false := rfl
  have b1 : idxBasis 1 (1 : Fin 2) 0 = true := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denote, hMatrix_apply, c0, c1, b0, b1, hhs]

private theorem stepRight_sound (M : MatZ) (c : Char) :
    (stepRight M c).toMat = M.toMat * denote 1 (pulse0 c) := by
  by_cases hh : c = 'h'
  · subst hh
    simp only [stepRight, pulse0]
    rw [halve2_toMat, denote_H0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MatZ.toMat, MatZ.entry, Matrix.mul_apply, Fin.sum_univ_two,
        zMulSqrt2_toC, zAdd_toC, zSub_toC, Complex.real_smul] <;> ring
  · by_cases hx : c = 'x'
    · subst hx
      simp only [stepRight, pulse0]
      rw [denote_X0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [MatZ.toMat, MatZ.entry, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hs' : c = 's'
      · subst hs'
        simp only [stepRight, pulse0]
        rw [denote_Phase0]
        have hs : Complex.exp (((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
          have h : ((Angle.toReal (1 / 2) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
            simp only [Angle.toReal]; push_cast; ring
          rw [h, Complex.exp_pi_div_two_mul_I]
        rw [hs]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [MatZ.toMat, MatZ.entry, Matrix.mul_apply, Fin.sum_univ_two, zMulI_toC,
            Complex.real_smul, mul_assoc]
      · by_cases ht' : c = 't'
        · subst ht'
          simp only [stepRight, pulse0]
          rw [halve2_toMat, denote_Phase0]
          have ht : ((Angle.toReal (1 / 4) : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
            simp only [Angle.toReal]; push_cast; ring
          rw [ht]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [MatZ.toMat, MatZ.entry, Matrix.mul_apply, Fin.sum_univ_two,
              z2_toC, zMulOmega2_toC, Complex.real_smul, mul_assoc] <;> ring
        · by_cases hz' : c = 'z'
          · subst hz'
            simp only [stepRight, pulse0]
            rw [denote_Phase0]
            have hz : Complex.exp (((Angle.toReal 1 : ℝ) : ℂ) * Complex.I) = -1 := by
              simp [Angle.toReal, Complex.exp_pi_mul_I]
            rw [hz]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [MatZ.toMat, MatZ.entry, Matrix.mul_apply, Fin.sum_univ_two, zNeg_toC]
          · have hsr : stepRight M c = M := by
              unfold stepRight; split <;> simp_all
            have hp0 : pulse0 c = LowGate.id := by
              unfold pulse0; split <;> simp_all
            rw [hsr, hp0, denote, mul_one]

private theorem evalPulses_sound (cs : List Char) :
    (evalPulses cs).toMat =
      denote 1 (cs.foldr (fun c tail => pulse0 c ;; tail) LowGate.id) := by
  induction cs with
  | nil =>
    simp [evalPulses, matId_toMat, denote]
  | cons c cs ih =>
    simp only [evalPulses, List.foldr_cons, denote] at ih ⊢
    rw [stepRight_sound, ih]

private theorem actualWord_eq_foldr (k : ℕ) (hk : k ≠ 1) :
    actualWord 0 k = (entry k).pulses.toList.foldr (fun c tail => pulse0 c ;; tail) LowGate.id := by
  unfold actualWord
  rw [if_neg hk]
  rfl

private theorem evalWord_sound (k : ℕ) (hk : k ≠ 1) :
    (evalPulses (entry k).pulses.toList).toMat = denote 1 (actualWord 0 k) := by
  rw [evalPulses_sound, actualWord_eq_foldr k hk]

private theorem scaleOmega_sound (M : MatZ) :
    (scaleOmega M).toMat = sf_ex (1 / 4 : ℝ) • M.toMat := by
  have hsf : sf_ex (1 / 4 : ℝ) = Complex.exp ((((Real.pi / 4 : ℝ) : ℂ)) * Complex.I) := by
    unfold sf_ex
    congr 1
    push_cast
    ring
  rw [scaleOmega, halve2_toMat, hsf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MatZ.toMat, MatZ.entry, zMulOmega2_toC, Complex.real_smul] <;> ring

private theorem scaleOmegaPow_sound (m : ℕ) (M : MatZ) :
    (scaleOmegaPow m M).toMat = sf_ex ((m : ℝ) / 4) • M.toMat := by
  induction m with
  | zero =>
    simp [scaleOmegaPow, sf_ex_zero]
  | succ m ih =>
    rw [scaleOmegaPow, scaleOmega_sound, ih, smul_smul, ← sf_ex_add']
    congr 2
    push_cast
    ring

/-! ## 2. Purely algebraic half-angle dyadic interval table (scale `S = 2^180`) -/

def B : ℕ := 180
def S : ℤ := 2 ^ 180
def r2Lo : ℤ := 2167275978168831745282800581884047809581357933085665141
def r2Hi : ℤ := 2167275978168831745282800581884047809581357933085665142

structure AngleRow where
  cLo : ℤ
  cHi : ℤ
  sLo : ℤ
  sHi : ℤ
deriving DecidableEq

/-- Certified `B = 180`-bit dyadic intervals for `(cos(π/2^k), sin(π/2^k))`, `k = 2 .. 33`. -/
def angleTable : List AngleRow := [
  ⟨1083637989084415872641400290942023904790678966542832570, 1083637989084415872641400290942023904790678966542832571, 1083637989084415872641400290942023904790678966542832570, 1083637989084415872641400290942023904790678966542832571⟩, -- k = 2
  ⟨1415841263870808947094349851348347414658019308075814318, 1415841263870808947094349851348347414658019308075814319, 586460653662753047236744308432200721993810997328655325, 586460653662753047236744308432200721993810997328655327⟩, -- k = 3
  ⟨1503049068764851111621095656712925227245538968269066008, 1503049068764851111621095656712925227245538968269066009, 298975048555806914752729557939468756594995591159818610, 298975048555806914752729557939468756594995591159818612⟩, -- k = 4
  ⟨1525116155962980137005952169117539650818562591202317987, 1525116155962980137005952169117539650818562591202317988, 150210830483477702455332931696547923168291433820622300, 150210830483477702455332931696547923168291433820622302⟩, -- k = 5
  ⟨1530649582871537874073517095695246051796917818351042610, 1530649582871537874073517095695246051796917818351042611, 75195992107427759067042082741724487393738105506552332, 75195992107427759067042082741724487393738105506552334⟩, -- k = 6
  ⟨1532033981860829651079633562614893038495973147958321538, 1532033981860829651079633562614893038495973147958321540, 37609323278733845568244369062117365555866496512666191, 37609323278733845568244369062117365555866496512666194⟩, -- k = 7
  ⟨1532380146770142464897578147728902047266071939293553175, 1532380146770142464897578147728902047266071939293553177, 18806077702430820682345621043056295354001837100344002, 18806077702430820682345621043056295354001837100344004⟩, -- k = 8
  ⟨1532466692070417048966031207695226649854994115724338662, 1532466692070417048966031207695226649854994115724338664, 9403215864096692413563430872009453335255129156794494, 9403215864096692413563430872009453335255129156794496⟩, -- k = 9
  ⟨1532488328650049875452265322303208973774490208800736048, 1532488328650049875452265322303208973774490208800736049, 4701630058814705384720986837350382551688318473299694, 4701630058814705384720986837350382551688318473299696⟩, -- k = 10
  ⟨1532493737810868421973998007865783456704500377799262253, 1532493737810868421973998007865783456704500377799262254, 2350817795258028823047225206588353328906800169165349, 2350817795258028823047225206588353328906800169165351⟩, -- k = 11
  ⟨1532495090102067456076646200151110468057408936748468398, 1532495090102067456076646200151110468057408936748468399, 1175409243360501466539190981778100680402228707944851, 1175409243360501466539190981778100680402228707944853⟩, -- k = 12
  ⟨1532495428174929364463516295759111252314049662956010522, 1532495428174929364463516295759111252314049662956010523, 587704664896691381981336143712219649709951001696677, 587704664896691381981336143712219649709951001696679⟩, -- k = 13
  ⟨1532495512693148725926859238443783694595200700718099247, 1532495512693148725926859238443783694595200700718099248, 293852337850400921043231161266968804163607536578427, 293852337850400921043231161266968804163607536578429⟩, -- k = 14
  ⟨1532495533822703809065613748973621688423759897626970672, 1532495533822703809065613748973621688423759897626970674, 146926169600457368933298390612031698816011863218231, 146926169600457368933298390612031698816011863218233⟩, -- k = 15
  ⟨1532495539105092595023609873256385584326172618118159898, 1532495539105092595023609873256385584326172618118159900, 73463084884635798163581810298583881077702032971780, 73463084884635798163581810298583881077702032971782⟩, -- k = 16
  ⟨1532495540425689792461440624011808672537213541656653516, 1532495540425689792461440624011808672537213541656653517, 36731542452868788298453490269319426245803753617828, 36731542452868788298453490269319426245803753617830⟩, -- k = 17
  ⟨1532495540755839091880169044198836578138178193810911429, 1532495540755839091880169044198836578138178193810911430, 18365771227753255301451631032379893821672424106866, 18365771227753255301451631032379893821672424106868⟩, -- k = 18
  ⟨1532495540838376416738555570027008631266610450546530566, 1532495540838376416738555570027008631266610450546530567, 9182885614041485294758365714583856879997988629887, 9182885614041485294758365714583856879997988629889⟩, -- k = 19
  ⟨1532495540859010747953383727782894451193940453935827374, 1532495540859010747953383727782894451193940453935827375, 4591442807041349852883390365253009284802681253787, 4591442807041349852883390365253009284802681253789⟩, -- k = 20
  ⟨1532495540864169330757105237615543649784063545365472015, 1532495540864169330757105237615543649784063545365472017, 2295721403523250827129725456532947328178446738632, 2295721403523250827129725456532947328178446738634⟩, -- k = 21
  ⟨1532495540865458976458036519473310809472627546064843717, 1532495540865458976458036519473310809472627546064843718, 1147860701761947401150866647986382361805894048868, 1147860701761947401150866647986382361805894048870⟩, -- k = 22
  ⟨1532495540865781387883269396462727903163981795884984895, 1532495540865781387883269396462727903163981795884984896, 573930350881013949023683818191979873180750718081, 573930350881013949023683818191979873180750718083⟩, -- k = 23
  ⟨1532495540865861990739577619242893133072656321956994742, 1532495540865861990739577619242893133072656321956994744, 286965175440512005567873221003144776408333400086, 286965175440512005567873221003144776408333400088⟩, -- k = 24
  ⟨1532495540865882141453654675158735125330193765818466605, 1532495540865882141453654675158735125330193765818466606, 143482587720256631665940524494101313596512527643, 143482587720256631665940524494101313596512527645⟩, -- k = 25
  ⟨1532495540865887179132173939151495666193351241064948416, 1532495540865887179132173939151495666193351241064948417, 71741293860128394443220751496245977797771401210, 71741293860128394443220751496245977797771401212⟩, -- k = 26
  ⟨1532495540865888438551803755150548304084063930511476718, 1532495540865888438551803755150548304084063930511476720, 35870646930064207047891686904276441690246089936, 35870646930064207047891686904276441690246089938⟩, -- k = 27
  ⟨1532495540865888753406711209150365369973924810428295819, 1532495540865888753406711209150365369973924810428295821, 17935323465032104752231007346657528621118749795, 17935323465032104752231007346657528621118749797⟩, -- k = 28
  ⟨1532495540865888832120438072650323005597463949629942054, 1532495540865888832120438072650323005597463949629942055, 8967661732516052529651149160143681725592452255, 8967661732516052529651149160143681725592452257⟩, -- k = 29
  ⟨1532495540865888851798869788525312625075290854381759989, 1532495540865888851798869788525312625075290854381759990, 4483830866258026284017530265923705662895161242, 4483830866258026284017530265923705662895161244⟩, -- k = 30
  ⟨1532495540865888856718477717494060043105493963066677431, 1532495540865888856718477717494060043105493963066677432, 2241915433129013144407759593693335935310566274, 2241915433129013144407759593693335935310566276⟩, -- k = 31
  ⟨1532495540865888857948379699736246898435591389143966977, 1532495540865888857948379699736246898435591389143966978, 1120957716564506572503754104438103355758488180, 1120957716564506572503754104438103355758488182⟩, -- k = 32
  ⟨1532495540865888858255855195296793612319524911219918125, 1532495540865888858255855195296793612319524911219918126, 560478858282253286289361340667981101395905090, 560478858282253286289361340667981101395905092⟩  -- k = 33
]

def rowAt (k : ℕ) : AngleRow := angleTable.getD (k - 2) ⟨0, 0, 0, 0⟩

def checkSqrt2 : Bool :=
  decide (0 < r2Lo ∧ r2Lo ≤ r2Hi ∧ r2Lo * r2Lo ≤ 2 * S * S ∧ 2 * S * S ≤ r2Hi * r2Hi)

def checkBase2 : Bool :=
  let r := rowAt 2
  decide (0 < r.cLo ∧ r.cLo ≤ r.cHi ∧ r.sLo = r.cLo ∧ r.sHi = r.cHi ∧
    2 * r.cLo * r.cLo ≤ S * S ∧ S * S ≤ 2 * r.cHi * r.cHi)

def checkHalfStep (k : ℕ) : Bool :=
  let prev := rowAt k
  let next := rowAt (k + 1)
  decide (0 < next.cLo ∧ next.cLo ≤ next.cHi ∧ 0 < next.sLo ∧ next.sLo ≤ next.sHi ∧
    2 * next.cLo * next.cLo - S * S ≤ prev.cLo * S ∧
    prev.cHi * S ≤ 2 * next.cHi * next.cHi - S * S ∧
    2 * next.sLo * next.cHi ≤ prev.sLo * S ∧
    prev.sHi * S ≤ 2 * next.sHi * next.cLo)

def checkAllHalfSteps : Bool :=
  (List.range 31).all fun i => checkHalfStep (i + 2)

private theorem sqrt2_check_ok : checkSqrt2 = true := by decide +kernel
private theorem base2_check_ok : checkBase2 = true := by decide +kernel
private theorem halfSteps_check_ok : checkAllHalfSteps = true := by decide +kernel

private theorem S_pos : (0 : ℝ) < (S : ℝ) := by
  unfold S; positivity

private theorem r2_bounds :
    (r2Lo : ℝ) / (S : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (r2Hi : ℝ) / (S : ℝ) := by
  have h := of_decide_eq_true sqrt2_check_ok
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hhi0 : (0 : ℝ) ≤ (r2Hi : ℝ) / (S : ℝ) := by
    apply div_nonneg _ hS.le
    exact_mod_cast (h.1.le.trans h.2.1)
  have hsq1 : ((r2Lo : ℝ) / (S : ℝ)) ^ 2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    have hc : ((r2Lo * r2Lo : ℤ) : ℝ) ≤ ((2 * S * S : ℤ) : ℝ) := by exact_mod_cast h.2.2.1
    push_cast at hc
    nlinarith
  have hsq2 : 2 ≤ ((r2Hi : ℝ) / (S : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    have hc : ((2 * S * S : ℤ) : ℝ) ≤ ((r2Hi * r2Hi : ℤ) : ℝ) := by exact_mod_cast h.2.2.2
    push_cast at hc
    nlinarith
  constructor
  · exact Real.le_sqrt_of_sq_le hsq1
  · exact (Real.sqrt_le_iff).mpr ⟨hhi0, hsq2⟩

private theorem angle_pos_bounds (k : ℕ) (hk : 2 ≤ k) :
    0 < Real.cos (Real.pi / (2 : ℝ) ^ k) ∧ 0 < Real.sin (Real.pi / (2 : ℝ) ^ k) := by
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this ⊢
    exact this
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt_half : Real.pi / (2 : ℝ) ^ k < Real.pi / 2 := by
    exact div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hpos : 0 < Real.pi / (2 : ℝ) ^ k := div_pos hpi (by positivity)
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt_half⟩
  · exact Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)

private theorem halfAngle_bounds : ∀ k : ℕ, 2 ≤ k → k ≤ 33 →
    let r := rowAt k
    (r.cLo : ℝ) / (S : ℝ) ≤ Real.cos (Real.pi / (2 : ℝ) ^ k) ∧
    Real.cos (Real.pi / (2 : ℝ) ^ k) ≤ (r.cHi : ℝ) / (S : ℝ) ∧
    (r.sLo : ℝ) / (S : ℝ) ≤ Real.sin (Real.pi / (2 : ℝ) ^ k) ∧
    Real.sin (Real.pi / (2 : ℝ) ^ k) ≤ (r.sHi : ℝ) / (S : ℝ) := by
  intro k hk hmax
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : m ≤ 31 := by omega
  clear hk hmax
  induction m with
  | zero =>
    have hb := of_decide_eq_true base2_check_ok
    obtain ⟨h0, hle, hsl, hsh, hsq1, hsq2⟩ := hb
    have h4 : Real.pi / (2 : ℝ) ^ (0 + 2) = Real.pi / 4 := by norm_num
    rw [h4, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hc1 : ((((rowAt 2).cLo : ℝ) / (S : ℝ)) ^ 2) ≤ (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      rw [div_le_div_iff₀ (sq_pos_of_pos hS) (by norm_num)]
      have hc : ((2 * (rowAt 2).cLo * (rowAt 2).cLo : ℤ) : ℝ) ≤ ((S * S : ℤ) : ℝ) := by
        exact_mod_cast hsq1
      push_cast at hc
      nlinarith
    have hc2 : (Real.sqrt 2 / 2) ^ 2 ≤ ((((rowAt 2).cHi : ℝ) / (S : ℝ)) ^ 2) := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hS)]
      have hc : ((S * S : ℤ) : ℝ) ≤ ((2 * (rowAt 2).cHi * (rowAt 2).cHi : ℤ) : ℝ) := by
        exact_mod_cast hsq2
      push_cast at hc
      nlinarith
    have hlo0 : (0 : ℝ) ≤ ((rowAt 2).cLo : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast h0.le) hS.le
    have hhi0 : (0 : ℝ) ≤ ((rowAt 2).cHi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast (h0.le.trans hle)) hS.le
    have hr0 : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
    have h1 := (sq_le_sq₀ hlo0 hr0).mp hc1
    have h2 := (sq_le_sq₀ hr0 hhi0).mp hc2
    exact ⟨h1, h2, by rwa [hsl], by rwa [hsh]⟩
  | succ m ih =>
    have prev := ih (by omega)
    have hstep_all := List.all_eq_true.mp halfSteps_check_ok m (List.mem_range.mpr (by omega))
    have hstep := of_decide_eq_true hstep_all
    obtain ⟨hc0, hcle, hs0, hsle, hcLo_ok, hcHi_ok, hsLo_ok, hsHi_ok⟩ := hstep
    have hpos := angle_pos_bounds (m + 1 + 2) (by omega)
    have h2θ : 2 * (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) = Real.pi / (2 : ℝ) ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      ring
    have hcos_eq : Real.cos (Real.pi / (2 : ℝ) ^ (m + 2)) =
        2 * Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ^ 2 - 1 := by
      rw [← h2θ, Real.cos_two_mul]
    have hsin_eq : Real.sin (Real.pi / (2 : ℝ) ^ (m + 2)) =
        2 * Real.sin (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) *
          Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) := by
      rw [← h2θ, Real.sin_two_mul]
    have hnc_lo0 : (0 : ℝ) ≤ ((rowAt (m + 1 + 2)).cLo : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hc0.le) hS.le
    have hnc_hi0 : (0 : ℝ) < ((rowAt (m + 1 + 2)).cHi : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast (hc0.trans_le hcle)) hS
    have hns_lo0 : (0 : ℝ) ≤ ((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hs0.le) hS.le
    have hns_hi0 : (0 : ℝ) ≤ ((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast (hs0.le.trans hsle)) hS.le
    have r_cLo : 2 * (((rowAt (m + 1 + 2)).cLo : ℝ) / (S : ℝ)) ^ 2 - 1 ≤
        ((rowAt (m + 2)).cLo : ℝ) / (S : ℝ) := by
      have hc : ((2 * (rowAt (m + 2 + 1)).cLo * (rowAt (m + 2 + 1)).cLo - S * S : ℤ) : ℝ) ≤
          (((rowAt (m + 2)).cLo * S : ℤ) : ℝ) := by exact_mod_cast hcLo_ok
      push_cast at hc
      rw [show m + 1 + 2 = m + 2 + 1 by omega]
      rw [div_pow, sub_le_iff_le_add]
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [← mul_div_assoc, div_le_iff₀ hS2]
      have hmul : (((rowAt (m + 2)).cLo : ℝ) / (S : ℝ) + 1) * (S : ℝ) ^ 2 =
          ((rowAt (m + 2)).cLo : ℝ) * (S : ℝ) + (S : ℝ) ^ 2 := by field_simp [hS.ne']
      rw [hmul]; nlinarith
    have r_cHi : ((rowAt (m + 2)).cHi : ℝ) / (S : ℝ) ≤
        2 * (((rowAt (m + 1 + 2)).cHi : ℝ) / (S : ℝ)) ^ 2 - 1 := by
      have hc : (((rowAt (m + 2)).cHi * S : ℤ) : ℝ) ≤
          ((2 * (rowAt (m + 2 + 1)).cHi * (rowAt (m + 2 + 1)).cHi - S * S : ℤ) : ℝ) := by
        exact_mod_cast hcHi_ok
      push_cast at hc
      rw [show m + 1 + 2 = m + 2 + 1 by omega]
      rw [div_pow, le_sub_iff_add_le]
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [← mul_div_assoc, le_div_iff₀ hS2]
      have hmul : (((rowAt (m + 2)).cHi : ℝ) / (S : ℝ) + 1) * (S : ℝ) ^ 2 =
          ((rowAt (m + 2)).cHi : ℝ) * (S : ℝ) + (S : ℝ) ^ 2 := by field_simp [hS.ne']
      rw [hmul]; nlinarith
    have hc_lo_bound : ((rowAt (m + 1 + 2)).cLo : ℝ) / (S : ℝ) ≤
        Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) := by
      apply (sq_le_sq₀ hnc_lo0 hpos.1.le).mp
      linarith [r_cLo, prev.1, hcos_eq]
    have hc_hi_bound : Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ≤
        ((rowAt (m + 1 + 2)).cHi : ℝ) / (S : ℝ) := by
      apply (sq_le_sq₀ hpos.1.le hnc_hi0.le).mp
      linarith [r_cHi, prev.2.1, hcos_eq]
    have r_sLo : 2 * (((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ)) *
        (((rowAt (m + 1 + 2)).cHi : ℝ) / (S : ℝ)) ≤ ((rowAt (m + 2)).sLo : ℝ) / (S : ℝ) := by
      have hc : ((2 * (rowAt (m + 2 + 1)).sLo * (rowAt (m + 2 + 1)).cHi : ℤ) : ℝ) ≤
          (((rowAt (m + 2)).sLo * S : ℤ) : ℝ) := by exact_mod_cast hsLo_ok
      push_cast at hc
      rw [show m + 1 + 2 = m + 2 + 1 by omega]
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [show 2 * (((rowAt (m + 2 + 1)).sLo : ℝ) / (S : ℝ)) *
          (((rowAt (m + 2 + 1)).cHi : ℝ) / (S : ℝ)) =
          (2 * ((rowAt (m + 2 + 1)).sLo : ℝ) * ((rowAt (m + 2 + 1)).cHi : ℝ)) / (S : ℝ) ^ 2 by ring]
      rw [div_le_iff₀ hS2]
      have hmul : ((rowAt (m + 2)).sLo : ℝ) / (S : ℝ) * (S : ℝ) ^ 2 =
          ((rowAt (m + 2)).sLo : ℝ) * (S : ℝ) := by field_simp [hS.ne']
      rw [hmul]; nlinarith
    have r_sHi : ((rowAt (m + 2)).sHi : ℝ) / (S : ℝ) ≤
        2 * (((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ)) *
        (((rowAt (m + 1 + 2)).cLo : ℝ) / (S : ℝ)) := by
      have hc : (((rowAt (m + 2)).sHi * S : ℤ) : ℝ) ≤
          ((2 * (rowAt (m + 2 + 1)).sHi * (rowAt (m + 2 + 1)).cLo : ℤ) : ℝ) := by
        exact_mod_cast hsHi_ok
      push_cast at hc
      rw [show m + 1 + 2 = m + 2 + 1 by omega]
      have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hS
      rw [show 2 * (((rowAt (m + 2 + 1)).sHi : ℝ) / (S : ℝ)) *
          (((rowAt (m + 2 + 1)).cLo : ℝ) / (S : ℝ)) =
          (2 * ((rowAt (m + 2 + 1)).sHi : ℝ) * ((rowAt (m + 2 + 1)).cLo : ℝ)) / (S : ℝ) ^ 2 by ring]
      rw [le_div_iff₀ hS2]
      have hmul : ((rowAt (m + 2)).sHi : ℝ) / (S : ℝ) * (S : ℝ) ^ 2 =
          ((rowAt (m + 2)).sHi : ℝ) * (S : ℝ) := by field_simp [hS.ne']
      rw [hmul]; nlinarith
    have hs_lo_bound : ((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ) ≤
        Real.sin (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) := by
      have h1 : 2 * (((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ)) *
          Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ≤
          2 * Real.sin (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) *
          Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) := by
        have hm1 : 2 * (((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ)) *
            Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ≤
            2 * (((rowAt (m + 1 + 2)).sLo : ℝ) / (S : ℝ)) *
            (((rowAt (m + 1 + 2)).cHi : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_hi_bound (by linarith)
        linarith [hm1, r_sLo, prev.2.2.1, hsin_eq]
      nlinarith [hpos.1]
    have hs_hi_bound : Real.sin (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ≤
        ((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ) := by
      have h1 : 2 * Real.sin (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) *
          Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) ≤
          2 * (((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ)) *
          Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) := by
        have hm1 : 2 * (((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ)) *
            (((rowAt (m + 1 + 2)).cLo : ℝ) / (S : ℝ)) ≤
            2 * (((rowAt (m + 1 + 2)).sHi : ℝ) / (S : ℝ)) *
            Real.cos (Real.pi / (2 : ℝ) ^ (m + 1 + 2)) :=
          mul_le_mul_of_nonneg_left hc_lo_bound (by linarith)
        linarith [hm1, r_sHi, prev.2.2.2, hsin_eq]
      nlinarith [hpos.1]
    exact ⟨hc_lo_bound, hc_hi_bound, hs_lo_bound, hs_hi_bound⟩

/-! ## 3. Quarter-turn phase exponents & pure-integer Frobenius bound checker -/

def phaseSplit : ℕ → ℕ × ℕ
  | 4 => (6, 0)
  | 5 => (7, 0)
  | 6 => (0, 1)
  | 7 => (6, 0)
  | 8 => (6, 0)
  | 9 => (5, 0)
  | 10 => (7, 0)
  | 11 => (2, 0)
  | 12 => (1, 0)
  | 13 => (4, 0)
  | 14 => (1, 0)
  | 15 => (5, 0)
  | 16 => (0, 1)
  | 17 => (5, 0)
  | 18 => (4, 0)
  | 19 => (2, 0)
  | 20 => (7, 0)
  | 21 => (3, 0)
  | 22 => (7, 0)
  | 23 => (3, 0)
  | 24 => (2, 0)
  | 25 => (2, 0)
  | 26 => (3, 0)
  | 27 => (6, 0)
  | 28 => (6, 0)
  | 29 => (3, 0)
  | 30 => (7, 0)
  | 31 => (7, 0)
  | 32 => (5, 0)
  | 33 => (2, 0)
  | _ => (0, 0)

def compBound (a b tLo tHi : ℤ) (ms : ℕ) : ℤ :=
  let p1 := b * r2Lo
  let p2 := b * r2Hi
  let lo := a * S + min p1 p2 - tHi * (2 : ℤ) ^ ms
  let hi := a * S + max p1 p2 - tLo * (2 : ℤ) ^ ms
  max (Int.natAbs lo : ℤ) (Int.natAbs hi : ℤ)

def frobSqInt (M : MatZ) (r : AngleRow) : ℤ :=
  let ms := M.s
  let b00r := compBound M.e00.ar M.e00.br r.cLo r.cHi ms
  let b00i := compBound M.e00.ai M.e00.bi r.sLo r.sHi ms
  let b01r := compBound M.e01.ar M.e01.br 0 0 ms
  let b01i := compBound M.e01.ai M.e01.bi 0 0 ms
  let b10r := compBound M.e10.ar M.e10.br 0 0 ms
  let b10i := compBound M.e10.ai M.e10.bi 0 0 ms
  let b11r := compBound M.e11.ar M.e11.br r.cLo r.cHi ms
  let b11i := compBound M.e11.ai M.e11.bi (-r.sHi) (-r.sLo) ms
  b00r * b00r + b00i * b00i + b01r * b01r + b01i * b01i +
  b10r * b10r + b10i * b10i + b11r * b11r + b11i * b11i

def checkWord (k : ℕ) : Bool :=
  let w := entry k
  let (mk, qk) := phaseSplit k
  let M := scaleOmegaPow mk (evalPulses w.pulses.toList)
  let r := rowAt k
  let tot := frobSqInt M r
  let num : ℤ := w.error.num
  let den : ℤ := (w.error.den : ℤ)
  decide (
    w.phasePi + (1 : ℚ) / (2 : ℚ) ^ k = (mk : ℚ) / 4 + 2 * (qk : ℚ) ∧
    0 ≤ num ∧
    tot * (den * den) ≤ (num * num) * ((2 : ℤ) ^ (2 * (M.s + B))))

section WordKernelChecks
set_option maxHeartbeats 800000

private theorem word_ok_4 : checkWord 4 = true := by decide +kernel
private theorem word_ok_5 : checkWord 5 = true := by decide +kernel
private theorem word_ok_6 : checkWord 6 = true := by decide +kernel
private theorem word_ok_7 : checkWord 7 = true := by decide +kernel
private theorem word_ok_8 : checkWord 8 = true := by decide +kernel
private theorem word_ok_9 : checkWord 9 = true := by decide +kernel
private theorem word_ok_10 : checkWord 10 = true := by decide +kernel
private theorem word_ok_11 : checkWord 11 = true := by decide +kernel
private theorem word_ok_12 : checkWord 12 = true := by decide +kernel
private theorem word_ok_13 : checkWord 13 = true := by decide +kernel
private theorem word_ok_14 : checkWord 14 = true := by decide +kernel
private theorem word_ok_15 : checkWord 15 = true := by decide +kernel
private theorem word_ok_16 : checkWord 16 = true := by decide +kernel
private theorem word_ok_17 : checkWord 17 = true := by decide +kernel
private theorem word_ok_18 : checkWord 18 = true := by decide +kernel
private theorem word_ok_19 : checkWord 19 = true := by decide +kernel
private theorem word_ok_20 : checkWord 20 = true := by decide +kernel
private theorem word_ok_21 : checkWord 21 = true := by decide +kernel
private theorem word_ok_22 : checkWord 22 = true := by decide +kernel
private theorem word_ok_23 : checkWord 23 = true := by decide +kernel
private theorem word_ok_24 : checkWord 24 = true := by decide +kernel
private theorem word_ok_25 : checkWord 25 = true := by decide +kernel
private theorem word_ok_26 : checkWord 26 = true := by decide +kernel
private theorem word_ok_27 : checkWord 27 = true := by decide +kernel
private theorem word_ok_28 : checkWord 28 = true := by decide +kernel
private theorem word_ok_29 : checkWord 29 = true := by decide +kernel
private theorem word_ok_30 : checkWord 30 = true := by decide +kernel
private theorem word_ok_31 : checkWord 31 = true := by decide +kernel
private theorem word_ok_32 : checkWord 32 = true := by decide +kernel
private theorem word_ok_33 : checkWord 33 = true := by decide +kernel

end WordKernelChecks

private theorem checkWord_all (k : ℕ) (hk : 4 ≤ k) (hmax : k ≤ 33) :
    checkWord k = true := by
  interval_cases k
  · exact word_ok_4
  · exact word_ok_5
  · exact word_ok_6
  · exact word_ok_7
  · exact word_ok_8
  · exact word_ok_9
  · exact word_ok_10
  · exact word_ok_11
  · exact word_ok_12
  · exact word_ok_13
  · exact word_ok_14
  · exact word_ok_15
  · exact word_ok_16
  · exact word_ok_17
  · exact word_ok_18
  · exact word_ok_19
  · exact word_ok_20
  · exact word_ok_21
  · exact word_ok_22
  · exact word_ok_23
  · exact word_ok_24
  · exact word_ok_25
  · exact word_ok_26
  · exact word_ok_27
  · exact word_ok_28
  · exact word_ok_29
  · exact word_ok_30
  · exact word_ok_31
  · exact word_ok_32
  · exact word_ok_33

/-! ## 4. Lifting the integer certificate to the `CSquare 2` Frobenius bound -/

private theorem compBound_sound (a b tLo tHi : ℤ) (ms : ℕ) (t : ℝ)
    (ht1 : (tLo : ℝ) / (S : ℝ) ≤ t) (ht2 : t ≤ (tHi : ℝ) / (S : ℝ)) :
    |(((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ ms - t)| ≤
      (compBound a b tLo tHi ms : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have h2m : (0 : ℝ) < (2 : ℝ) ^ ms := by positivity
  have hden : (0 : ℝ) < (2 : ℝ) ^ ms * (S : ℝ) := mul_pos h2m hS
  have hr2 := r2_bounds
  have hb_iv : ((min (b * r2Lo) (b * r2Hi) : ℤ) : ℝ) / (S : ℝ) ≤ (b : ℝ) * Real.sqrt 2 ∧
      (b : ℝ) * Real.sqrt 2 ≤ ((max (b * r2Lo) (b * r2Hi) : ℤ) : ℝ) / (S : ℝ) := by
    by_cases hbn : (0 : ℤ) ≤ b
    · have hbr : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbn
      have h1 : (b : ℝ) * ((r2Lo : ℝ) / (S : ℝ)) ≤ (b : ℝ) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left hr2.1 hbr
      have h2 : (b : ℝ) * Real.sqrt 2 ≤ (b : ℝ) * ((r2Hi : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hr2.2 hbr
      have hle : b * r2Lo ≤ b * r2Hi :=
        mul_le_mul_of_nonneg_left (of_decide_eq_true sqrt2_check_ok).2.1 hbn
      rw [min_eq_left hle, max_eq_right hle]
      push_cast
      exact ⟨by linarith [show ((b : ℝ) * (r2Lo : ℝ)) / (S : ℝ) = (b : ℝ) * ((r2Lo : ℝ) / (S : ℝ)) by ring],
             by linarith [show ((b : ℝ) * (r2Hi : ℝ)) / (S : ℝ) = (b : ℝ) * ((r2Hi : ℝ) / (S : ℝ)) by ring]⟩
    · have hbn' : b ≤ 0 := by omega
      have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast hbn'
      have h1 : (b : ℝ) * ((r2Hi : ℝ) / (S : ℝ)) ≤ (b : ℝ) * Real.sqrt 2 :=
        mul_le_mul_of_nonpos_left hr2.2 hbr
      have h2 : (b : ℝ) * Real.sqrt 2 ≤ (b : ℝ) * ((r2Lo : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonpos_left hr2.1 hbr
      have hle : b * r2Hi ≤ b * r2Lo :=
        mul_le_mul_of_nonpos_left (of_decide_eq_true sqrt2_check_ok).2.1 hbn'
      rw [min_eq_right hle, max_eq_left hle]
      push_cast
      exact ⟨by linarith [show ((b : ℝ) * (r2Hi : ℝ)) / (S : ℝ) = (b : ℝ) * ((r2Hi : ℝ) / (S : ℝ)) by ring],
             by linarith [show ((b : ℝ) * (r2Lo : ℝ)) / (S : ℝ) = (b : ℝ) * ((r2Lo : ℝ) / (S : ℝ)) by ring]⟩
  push_cast at hb_iv
  set lo : ℤ := a * S + min (b * r2Lo) (b * r2Hi) - tHi * (2 : ℤ) ^ ms
  set hi : ℤ := a * S + max (b * r2Lo) (b * r2Hi) - tLo * (2 : ℤ) ^ ms
  have hlo_le : (lo : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) ≤
      (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ ms - t) := by
    rw [div_le_iff₀ hden]
    have h1 : (min (b * r2Lo) (b * r2Hi) : ℝ) ≤ (b : ℝ) * Real.sqrt 2 * (S : ℝ) :=
      (div_le_iff₀ hS).mp hb_iv.1
    have h2 : t * (S : ℝ) ≤ (tHi : ℝ) := (le_div_iff₀ hS).mp ht2
    have h3 : (lo : ℝ) = (a : ℝ) * (S : ℝ) + (min (b * r2Lo) (b * r2Hi) : ℝ) - (tHi : ℝ) * (2 : ℝ) ^ ms := by
      simp only [lo]; push_cast; ring
    have h4 : (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ ms - t) * ((2 : ℝ) ^ ms * (S : ℝ)) =
        (a : ℝ) * (S : ℝ) + (b : ℝ) * Real.sqrt 2 * (S : ℝ) - t * (S : ℝ) * (2 : ℝ) ^ ms := by
      field_simp [h2m.ne']
    rw [h3, h4]
    nlinarith [h2m]
  have hhi_le : (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ ms - t) ≤
      (hi : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) := by
    rw [le_div_iff₀ hden]
    have h1 : (b : ℝ) * Real.sqrt 2 * (S : ℝ) ≤ (max (b * r2Lo) (b * r2Hi) : ℝ) :=
      (le_div_iff₀ hS).mp hb_iv.2
    have h2 : (tLo : ℝ) ≤ t * (S : ℝ) := (div_le_iff₀ hS).mp ht1
    have h3 : (hi : ℝ) = (a : ℝ) * (S : ℝ) + (max (b * r2Lo) (b * r2Hi) : ℝ) - (tLo : ℝ) * (2 : ℝ) ^ ms := by
      simp only [hi]; push_cast; ring
    have h4 : (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ ms - t) * ((2 : ℝ) ^ ms * (S : ℝ)) =
        (a : ℝ) * (S : ℝ) + (b : ℝ) * Real.sqrt 2 * (S : ℝ) - t * (S : ℝ) * (2 : ℝ) ^ ms := by
      field_simp [h2m.ne']
    rw [h3, h4]
    nlinarith [h2m]
  have hmax_lo : -(compBound a b tLo tHi ms : ℝ) ≤ (lo : ℝ) := by
    have h1 : -(Int.natAbs lo : ℤ) ≤ lo := by cases lo <;> simp <;> omega
    have h2 : (Int.natAbs lo : ℤ) ≤ compBound a b tLo tHi ms := le_max_left _ _
    have h3 : -(compBound a b tLo tHi ms) ≤ lo := by omega
    exact_mod_cast h3
  have hmax_hi : (hi : ℝ) ≤ (compBound a b tLo tHi ms : ℝ) := by
    have h1 : hi ≤ (Int.natAbs hi : ℤ) := by cases hi <;> simp <;> omega
    have h2 : (Int.natAbs hi : ℤ) ≤ compBound a b tLo tHi ms := le_max_right _ _
    have h3 : hi ≤ compBound a b tLo tHi ms := by omega
    exact_mod_cast h3
  rw [abs_le]
  constructor
  · calc -((compBound a b tLo tHi ms : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)))
        = (-(compBound a b tLo tHi ms : ℝ)) / ((2 : ℝ) ^ ms * (S : ℝ)) := by ring
      _ ≤ (lo : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) := div_le_div_of_nonneg_right hmax_lo hden.le
      _ ≤ _ := hlo_le
  · calc _ ≤ (hi : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) := hhi_le
      _ ≤ (compBound a b tLo tHi ms : ℝ) / ((2 : ℝ) ^ ms * (S : ℝ)) :=
          div_le_div_of_nonneg_right hmax_hi hden.le

private theorem sf_ex_add_two_nat (r : ℝ) (q : ℕ) : sf_ex (r + 2 * (q : ℝ)) = sf_ex r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : sf_ex 1 = -1 := by simp only [sf_ex, mul_one, Complex.exp_pi_mul_I]
    have h2 : sf_ex 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, sf_ex_add', h1]
      norm_num
    rw [show r + 2 * ((q + 1 : ℕ) : ℝ) = (r + 2 * (q : ℝ)) + 2 by push_cast; ring,
      sf_ex_add', h2, mul_one, ih]

private theorem frobenius_bound_of_checkWord (k : ℕ) (hk : 4 ≤ k) (hmax : k ≤ 33) :
    let E : CSquare 2 := sf_ex ((entry k).phasePi : ℝ) • denote 1 (actualWord 0 k) -
      phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k))
    Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖E i j‖ ^ 2) ≤ ((entry k).error : ℝ) := by
  intro E
  have hchk := of_decide_eq_true (checkWord_all k hk hmax)
  set mk := (phaseSplit k).1
  set qk := (phaseSplit k).2
  set M := scaleOmegaPow mk (evalPulses (entry k).pulses.toList)
  set r := rowAt k
  obtain ⟨hphaseQ, hnum0, htot⟩ := hchk
  let u : ℂ := sf_ex (1 / (2 : ℝ) ^ k)
  have hu : ‖u‖ = 1 := sf_norm_ex _
  let θ : ℝ := Real.pi / (2 : ℝ) ^ k
  let D : CSquare 2 := !![Complex.exp ((θ : ℂ) * Complex.I), 0;
                          0, Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)]
  have hshift : u • E = M.toMat - D := by
    have hphR : ((entry k).phasePi : ℝ) + 1 / (2 : ℝ) ^ k = (mk : ℝ) / 4 + 2 * (qk : ℝ) := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) hphaseQ
      push_cast at hc
      exact hc
    have hM : M.toMat = sf_ex ((mk : ℝ) / 4) • denote 1 (actualWord 0 k) := by
      rw [show M = scaleOmegaPow mk (evalPulses (entry k).pulses.toList) from rfl,
        scaleOmegaPow_sound, evalWord_sound k (by omega)]
    have hleft : u • (sf_ex ((entry k).phasePi : ℝ) • denote 1 (actualWord 0 k)) = M.toMat := by
      rw [smul_smul, ← sf_ex_add', add_comm, hphR, sf_ex_add_two_nat, ← hM]
    have hright : u • phaseShift (Angle.toReal ((-2 : ℚ) / 2 ^ k)) = D := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, phaseShift, u, sf_ex, θ, Angle.toReal]
      · congr 1
      · rw [← Complex.exp_add]
        congr 1; push_cast; ring
    rw [smul_sub, hleft, hright]
  have hnorm_eq : ∑ i : Fin 2, ∑ j : Fin 2, ‖E i j‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖(M.toMat - D) i j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ‖(M.toMat - D) i j‖ = ‖u * E i j‖ := by
      rw [← hshift]; rfl
    rw [h1, norm_mul, hu, one_mul]
  rw [hnorm_eq]
  have hang := halfAngle_bounds k (by omega) hmax
  obtain ⟨hcLo, hcHi, hsLo, hsHi⟩ := hang
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ M.s * (S : ℝ) := mul_pos (by positivity) S_pos
  have entry_sq (z : Z4) (tr ti : ℝ) (tlr thr tli thi : ℤ)
      (hr1 : (tlr : ℝ) / (S : ℝ) ≤ tr) (hr2 : tr ≤ (thr : ℝ) / (S : ℝ))
      (hi1 : (tli : ℝ) / (S : ℝ) ≤ ti) (hi2 : ti ≤ (thi : ℝ) / (S : ℝ)) :
      ‖((1 : ℝ) / ((2 : ℝ) ^ M.s) : ℝ) • z.toC - ⟨tr, ti⟩‖ ^ 2 ≤
        (((compBound z.ar z.br tlr thr M.s) ^ 2 + (compBound z.ai z.bi tli thi M.s) ^ 2 : ℤ) : ℝ) /
          ((2 : ℝ) ^ M.s * (S : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_eq : (((1 : ℝ) / ((2 : ℝ) ^ M.s) : ℝ) • z.toC - ⟨tr, ti⟩).re =
        ((z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ M.s - tr := by
      rw [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [Z4.toC]
      ring
    have him_eq : (((1 : ℝ) / ((2 : ℝ) ^ M.s) : ℝ) • z.toC - ⟨tr, ti⟩).im =
        ((z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ M.s - ti := by
      rw [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [Z4.toC]
      ring
    rw [hre_eq, him_eq]
    have br := compBound_sound z.ar z.br tlr thr M.s tr hr1 hr2
    have bi := compBound_sound z.ai z.bi tli thi M.s ti hi1 hi2
    have br2 : (((z.ar : ℝ) + (z.br : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ M.s - tr) ^ 2 ≤
        ((compBound z.ar z.br tlr thr M.s : ℝ) / ((2 : ℝ) ^ M.s * (S : ℝ))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) br 2
    have bi2 : (((z.ai : ℝ) + (z.bi : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ M.s - ti) ^ 2 ≤
        ((compBound z.ai z.bi tli thi M.s : ℝ) / ((2 : ℝ) ^ M.s * (S : ℝ))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) bi 2
    rw [← sq, ← sq]
    push_cast
    refine (add_le_add br2 bi2).trans (le_of_eq ?_)
    rw [div_pow, div_pow, ← add_div]
  have hD00 : D 0 0 = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext
    · change (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ
      exact Complex.exp_ofReal_mul_I_re θ
    · change (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ
      exact Complex.exp_ofReal_mul_I_im θ
  have hD01 : D 0 1 = ⟨0, 0⟩ := by apply Complex.ext <;> simp [D]
  have hD10 : D 1 0 = ⟨0, 0⟩ := by apply Complex.ext <;> simp [D]
  have hD11 : D 1 1 = ⟨Real.cos θ, -Real.sin θ⟩ := by
    apply Complex.ext
    · change (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re = Real.cos θ
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · change (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im = -Real.sin θ
      rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hneg_s1 : ((-r.sHi : ℤ) : ℝ) / (S : ℝ) ≤ -Real.sin θ := by
    push_cast; rw [neg_div]; exact neg_le_neg hsHi
  have hneg_s2 : -Real.sin θ ≤ ((-r.sLo : ℤ) : ℝ) / (S : ℝ) := by
    push_cast; rw [neg_div]; exact neg_le_neg hsLo
  have h00 := entry_sq M.e00 (Real.cos θ) (Real.sin θ) r.cLo r.cHi r.sLo r.sHi hcLo hcHi hsLo hsHi
  have h01 := entry_sq M.e01 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp)
  have h10 := entry_sq M.e10 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp)
  have h11 := entry_sq M.e11 (Real.cos θ) (-Real.sin θ) r.cLo r.cHi (-r.sHi) (-r.sLo)
    hcLo hcHi hneg_s1 hneg_s2
  have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2, ‖(M.toMat - D) i j‖ ^ 2 ≤
      (frobSqInt M r : ℝ) / ((2 : ℝ) ^ M.s * (S : ℝ)) ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.sub_apply, MatZ.toMat, MatZ.entry, hD00, hD01, hD10, hD11]
    have hadd := add_le_add (add_le_add h00 h01) (add_le_add h10 h11)
    refine hadd.trans (le_of_eq ?_)
    simp only [frobSqInt, sq]
    push_cast
    ring
  have herr_nonneg : (0 : ℝ) ≤ ((entry k).error : ℝ) := by
    rw [Rat.cast_def]
    exact div_nonneg (by exact_mod_cast hnum0) (Nat.cast_nonneg _)
  have hfinal : (frobSqInt M r : ℝ) / ((2 : ℝ) ^ M.s * (S : ℝ)) ^ 2 ≤
      ((entry k).error : ℝ) ^ 2 := by
    rw [Rat.cast_def, div_pow]
    have hden_err_pos : (0 : ℝ) < ((entry k).error.den : ℝ) :=
      Nat.cast_pos.mpr (entry k).error.pos
    rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos hden_err_pos)]
    have hS2 : ((2 : ℝ) ^ M.s * (S : ℝ)) ^ 2 = (2 : ℝ) ^ (2 * (M.s + B)) := by
      have hS_pow : (S : ℝ) = (2 : ℝ) ^ 180 := by
        change (((2 : ℤ) ^ 180 : ℤ) : ℝ) = (2 : ℝ) ^ 180
        rw [Int.cast_pow]
        congr 1
      rw [hS_pow, show B = 180 from rfl, ← pow_add, ← pow_mul, mul_comm (M.s + 180) 2]
    rw [hS2]
    have hc : ((frobSqInt M r * (((entry k).error.den : ℤ) * ((entry k).error.den : ℤ)) : ℤ) : ℝ) ≤
        ((((entry k).error.num * (entry k).error.num) * ((2 : ℤ) ^ (2 * (M.s + B))) : ℤ) : ℝ) := by
      exact_mod_cast htot
    push_cast at hc
    nlinarith [sq ((entry k).error.den : ℝ), sq ((entry k).error.num : ℝ)]
  exact (Real.sqrt_le_iff).mpr ⟨herr_nonneg, hsum_le.trans hfinal⟩

/-- **W10 Kernel Discharge:** `Words.WordAccuracy Model.qs` proved unconditionally inside
Lean's kernel, with zero external Frobenius assumptions. -/
theorem wordAccuracy_proved : Words.WordAccuracy Model.qs :=
  wordAccuracy_of_frobenius frobenius_bound_of_checkWord

#print axioms wordAccuracy_proved

end Shor.VE2.Native.Words.KernelCert
