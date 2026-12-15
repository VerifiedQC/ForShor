/-
Provenance (W1 round 6, by hand). The sharp W1 run statement evaluated at variant (e)'s shape.
-/
import ForShor.Extensions.W1.Proofs.RunSharp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# W1 at variant (e)'s parameters

* `winOK_e`, `winErr_e`: with `|work| = |data| + 58` and the window `ε = 2⁻²¹`, the tail grid is `L = 2³⁷` and
  `winErr = 2√(1/(2(2³⁷ − 1))) + 2π · 2⁻²¹` (≈ 6.81e-6, IF's per-window `Efin`).
* `e_bound_numeric`: `κ / log 2048 − 157 · winErr ≥ 0.0112` (value ≈ 0.01222; bounds `π < 3.1416`,
  `log 2 < 0.6931471808`, `√(1/(2(2³⁷ − 1))) ≤ 1.91e-6`).
* `w1_run_e`: **one W1 run at (e)'s shape (pad 58, 157 windows, `N` of 2048 bits) succeeds with probability
  `≥ 0.0112`** under the premises of `w1_run_CF_sharp`.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run Shor.W1.Sharp

namespace Shor.W1.RunSharp

/-- The (e) window `ε = 2⁻²¹`. -/
noncomputable def εe : ℝ := 1 / 2 ^ 21

theorem grid_e {data work : Reg} (hpad : regSize work = regSize data + 58) :
    (ASize work : ℝ) * (εe / (ASize data : ℝ)) = 2 ^ 37 := by
  unfold ASize εe
  rw [hpad]
  push_cast
  rw [pow_add]
  field_simp

theorem winOK_e {data work : Reg} (hpad : regSize work = regSize data + 58) : WinOK εe data work := by
  refine ⟨by unfold εe; positivity, by unfold εe; norm_num, ?_⟩
  rw [grid_e hpad]
  norm_num

/-- The per-window value at (e). -/
noncomputable def winVal_e : ℝ := 2 * Real.sqrt (1 / (2 * ((2 : ℝ) ^ 37 - 1))) + 2 * Real.pi * εe

theorem winErr_e {data work : Reg} (hpad : regSize work = regSize data + 58) :
    winErr εe data work = winVal_e := by
  unfold winErr winVal_e
  rw [grid_e hpad]

/-- **The numeric evaluation at (e).** `κ / log 2048 − 157 · winErr ≥ 0.0112`. -/
theorem e_bound_numeric :
    κ / Real.log (((2047 : ℕ) : ℝ) + 1) - ((157 : ℕ) : ℝ) * winVal_e ≥ 112 / 10000 := by
  have hpi1 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 3.1415 < Real.pi := Real.pi_gt_d4
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log (((2047 : ℕ) : ℝ) + 1) = 11 * Real.log 2 := by
    rw [show (((2047 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ 11 by norm_num, Real.log_pow]
    norm_num
  rw [hL]
  have hLpos : 0 < 11 * Real.log 2 := by positivity
  have hLb : 11 * Real.log 2 < 7.6247 := by linarith
  have hp2 : Real.pi ^ 2 < 9.8697 := by nlinarith
  have hprod : Real.pi ^ 2 * (11 * Real.log 2) < 9.8697 * 7.6247 :=
    mul_lt_mul'' hp2 hLb (by positivity) hLpos.le
  have hk : κ / (11 * Real.log 2) ≥ 0.01328 := by
    unfold κ
    rw [div_div, ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hs : Real.sqrt (1 / (2 * ((2 : ℝ) ^ 37 - 1))) ≤ 191 / 100000000 := by
    calc Real.sqrt (1 / (2 * ((2 : ℝ) ^ 37 - 1))) ≤ Real.sqrt ((191 / 100000000 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 191 / 100000000 := Real.sqrt_sq (by norm_num)
  have hw : winVal_e ≤ 2 * (191 / 100000000) + 2 * 3.1416 * (1 / 2 ^ 21) := by
    unfold winVal_e εe
    have : 2 * Real.pi * (1 / (2 : ℝ) ^ 21) ≤ 2 * 3.1416 * (1 / 2 ^ 21) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    linarith
  push_cast
  nlinarith

variable {η : ℝ} {B : ChainBase η}
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **One W1 run at variant (e)'s shape succeeds with probability `≥ 0.0112`.** Pad `|work| − |data| = 58`,
`M = 157` windows, `N` of 2048 bits (`log₂ N = 2047`), continued-fraction post-processing; the premises are those
of `w1_run_CF_sharp`, the window is `ε = 2⁻²¹`. -/
theorem w1_run_e (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (hpad : regSize B.env.work.active = regSize B.env.data.active + 58) (hM : wm.length = 157)
    (h2048 : Nat.log2 inst.N = 2047)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hy : regSize B.env.data.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hvalid : B.Valid qs [] b1) (hpool : ∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0)
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        (scLaw qs (addrOf ws) (gateOf ws) ws.length b1)
      ≥ 112 / 10000 := by
  have h := w1_run_CF_sharp (winOK_e hpad) wm ws inst x b0 b1 T hT hlen hwk hreg hslice hdisjws hinit hbasic hy
    hinput hvalid hpool hk hN
  rw [winErr_e hpad, hM, h2048] at h
  exact le_trans e_bound_numeric h

end Shor.W1.RunSharp

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.RunSharp.w1_run_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.RunSharp.w1_run_e

/-- info: 'Shor.W1.RunSharp.w1_run_CF_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.RunSharp.w1_run_CF_sharp
