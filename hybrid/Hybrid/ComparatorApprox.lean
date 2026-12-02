import Hybrid.CodeSubstitution
import Hybrid.StreamProof
import Hybrid.ApproxPolicyCT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Approximate Fourier transforms inside the hybrid comparator

## What the exact comparator relies on

Both comparator steps are *basis-state permutations on the admitted code* built from exact pieces:

* Step 3 (`Step3.comparison`): `CNOT helper flag ;; (A ;; CNOT helper flag ;; A†) ;; X flag` with
  `A = constantTranslation (wide) (−N)` = `CT ;; phaseGradient ;; CT†` on `wide = dataCarry ++ [helper]`
  (`helper = work.active[0]`, borrowed **dirty**), then the subtraction
  `scaledTranslation (−N) flag dataCarry` = `CT ;; (flag × dataCarry) ;; CT†`.
  `Step3.comparison_basis` needs `A` to be the exact basis translation `|v⟩ ↦ |v − N mod 2^{d+2}⟩`
  at both reached basis states (`doubleCopy_basis`): only then is the copied bit the comparison
  result and does `A†` undo `A` *on the copied state*, returning the dirty helper to its input value.
* Step 4 (`streamedComparator`): `maskedCopy ;; body ;; maskedCopy ;; body†` with
  `body = splitActions F first (F_{−M} ;; F₁†) second` (`F` the CT on `accum = data ++ [helper]`,
  `helper = work.reserve[0]`, clean; `F_{−M}`, `F₁` the `lowWork` transforms). `streamedComparator_basis`
  needs `body` to be the exact basis map `streamBodyBasis`, so that the masked copy reads the helper
  as the comparison bit and `body†` returns the helper to `0`.

With an approximate transform `F̃` in place of `F`, `bodỹ` no longer maps basis states to basis
states: the helper bit read by the masked copy is in superposition with amplitude `O(‖F̃ − F‖)` on
the wrong value, the copy entangles the flag with that error component, and `bodỹ†` no longer
inverts `bodỹ` on the copied state (the copy sits in between). So *exact* restoration of the
helper is lost; the copy is approximate.

## What survives (this file)

Everything is unitary, the exact comparator keeps the code span, and the hybrid argument transports
each transform's discrepancy isometrically. The approximate comparator is therefore within an
explicit multiple of the transform errors of the exact comparator, on the same code
(`GateErrorOn`), and the helper is restored **approximately**: its wrong-value component has norm at
most the same bound.

* `step3With_error`: `GateErrorOn S (step3With …) (Step3.step3 …) (4 εW + 2 εD)` (four `wide`
  transforms, two `dataCarry` transforms).
* `streamedComparatorWith_error`:
  `GateErrorOn S (streamedComparatorWith …) (streamedComparator …) (4 εA + 2 εM + 2 εL)` (four `accum`
  transforms, two `a = −M` `lowWork` transforms, two `a = 1` `lowWork` transforms).
* `step3With_helper_residue`: for inputs whose dirty helper has the classical value `v`, the component
  of the output with helper `≠ v` has norm `≤ (4 εW + 2 εD) ‖ψ‖` (`Model.measFilter`).
* `streamedComparatorWith_helper_residue`: for inputs with the Step 4 helper `0`, the component with
  helper `1` has norm `≤ (4 εA + 2 εM + 2 εL) ‖ψ‖`.

The exact comparators are the instances with the exact transforms (`step3With_exact`,
`streamedComparatorWith_exact`, both `rfl`).
-/

namespace Hybrid
namespace ComparatorApprox

open Shor ArithmeticAQFT

/-! ## The comparators with their transforms as parameters -/

/-- `Step3.comparison` with `F` in place of the `wide` transform `scaledCT middle 1 (wide)`. -/
def comparisonWith {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag)
    (N : Nat) (F : LowGate) : LowGate :=
  let A := fourierTranslate F (phaseGradient (Step3.wide layout) (-(N : ℤ)))
  let C := LowGate.CNOT helper flag
  (C ;; computeCopyUncompute A C) ;; .X flag

/-- `Step3.step3` with `Fw` (the `wide` compare transform) and `Fd` (the `dataCarry` subtraction
transform) as parameters. -/
def step3With (middle : Middle) {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) (Fw Fd : LowGate) : LowGate :=
  comparisonWith layout N Fw ;;
    fourierTranslate Fd (middle (qubitReg flag) data (2 * ((-(N : ℤ) : ℤ) : ℚ) / ASize data))

theorem step3With_exact (middle : Middle) {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) :
    step3With middle layout N (scaledCT middle 1 (Step3.wide layout)) (scaledCT middle 1 data) =
      Step3.step3 middle layout N := rfl

/-- `splitTransfer` with the accumulator transform `Fz` and the two low-word transforms `Fa`
(scale `a`) and `F1` (scale `1`) as parameters. -/
def splitTransferWith (middle : Middle) (a : ℤ) (x z : Reg) (Fz Fa F1 : LowGate) : LowGate :=
  splitActions Fz (middle x z (2 * (a : ℚ) / (ASize x * ASize z))) (Fa ;; F1.adj)
    (middle x z (-2 / (ASize x * ASize z)))

/-- `splitTransferRegion` with the three transforms as parameters. -/
def splitTransferRegionWith (middle : Middle) (a : ℤ) (x high z : Reg) (Fz Fa F1 : LowGate) :
    LowGate :=
  splitActions Fz
    (middle high z (2 * (a : ℚ) / ASize z) ;; middle x z (2 * (a : ℚ) / (ASize x * ASize z)))
    (Fa ;; F1.adj) (middle x z (-2 / (ASize x * ASize z)))

/-- `streamBody` with the `accum` transform `Fz`, the `a = −M` low-word transform `Fa` and the
`a = 1` low-word transform `F1` as parameters. -/
def streamBodyWith (middle : Middle) (l : Layout) (M : Nat) (Fz Fa F1 : LowGate) : LowGate :=
  if regSize l.highWork = 0 then splitTransferWith middle (-(M : ℤ)) l.lowWork l.accum Fz Fa F1
  else splitTransferRegionWith middle (-(M : ℤ)) l.lowWork l.highWork l.accum Fz Fa F1

def streamedComparatorWith (middle : Middle) (l : Layout) (M : Nat) (Fz Fa F1 : LowGate) :
    LowGate :=
  maskedCopy l ;; computeCopyUncompute (streamBodyWith middle l M Fz Fa F1) (maskedCopy l)

theorem streamedComparatorWith_exact (middle : Middle) (l : Layout) (M : Nat) :
    streamedComparatorWith middle l M (scaledCT middle 1 l.accum)
        (scaledCT middle (-(M : ℤ)) l.lowWork) (scaledCT middle 1 l.lowWork) =
      streamedComparator middle l M := rfl

/-! ## Code-keeping gates -/

/-- The gate carries the subspace `S` into itself. -/
def Keeps (S : Submodule ℂ Model.State) (g : LowGate) : Prop :=
  ∀ ψ ∈ S, evalLowCLM g ψ ∈ S

private theorem eval_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h) ψ = evalLowCLM h (evalLowCLM g ψ) := rfl

private theorem eval_ket (g : LowGate) (b : Model.ModelBasis) :
    evalLowCLM g (Model.ket b) = LowerGateClass.evalL (qs := Model.qs) g (Model.qs.ket b) := rfl

theorem Keeps.seq {S : Submodule ℂ Model.State} {g h : LowGate} (hg : Keeps S g) (hh : Keeps S h) :
    Keeps S (g ;; h) :=
  fun ψ hψ => hh _ (hg ψ hψ)

theorem ket_mem {code : Model.ModelBasis → Prop} {b : Model.ModelBasis} (hb : code b) :
    Model.ket b ∈ retainedCode code :=
  Submodule.subset_span ⟨b, hb, rfl⟩

theorem keeps_of_ket {code : Model.ModelBasis → Prop} {g : LowGate}
    (h : ∀ b, code b → evalLowCLM g (Model.ket b) ∈ retainedCode code) :
    Keeps (retainedCode code) g := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, hb, rfl⟩ := hm
    exact h b hb
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add _ _ _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c _ _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- A gate diagonal on the code keeps it. -/
theorem keeps_of_diag {code : Model.ModelBasis → Prop} {g : LowGate}
    (h : ∀ b, code b → ∃ c : ℂ, evalLowCLM g (Model.ket b) = c • Model.ket b) :
    Keeps (retainedCode code) g :=
  keeps_of_ket fun b hb => by
    obtain ⟨c, hc⟩ := h b hb
    rw [hc]
    exact Submodule.smul_mem _ c (ket_mem hb)

/-- A gate mapping each code ket to a code ket keeps the code. -/
theorem keeps_of_perm {code : Model.ModelBasis → Prop} {g : LowGate} (π : Model.ModelBasis → Model.ModelBasis)
    (h : ∀ b, evalLowCLM g (Model.ket b) = Model.ket (π b)) (hπ : ∀ b, code b → code (π b)) :
    Keeps (retainedCode code) g :=
  keeps_of_ket fun b hb => by
    rw [h]
    exact ket_mem (hπ b hb)

theorem writeStable_of_outside {code : Model.ModelBasis → Prop} {r : Reg}
    (h : OutsideStable r.qubits code) : WriteStable r code := by
  intro s hs n b _ hb
  apply h b _ hb
  intro q hq
  change RegEncoding.bit q (RegEncoding.writeNat s n b) = RegEncoding.bit q b
  exact RegEncoding.bit_writeNat_out _ _ _ _ fun hm => hq (hs hm)

section Atoms
variable {code : Model.ModelBasis → Prop}

theorem keeps_ct {middle : Middle} (hm : MiddleExact Model.qs code middle) {r : Reg}
    (hout : OutsideStable r.qubits code) : Keeps (retainedCode code) (scaledCT middle 1 r) :=
  fun _ hψ => ct_preserves_on middle hm (ExtReg.ofReg r) (writeStable_of_outside hout)
    (C := code) (fun _ h => h) hout hψ

theorem keeps_ct_adj {middle : Middle} (hm : MiddleExact Model.qs code middle) {r : Reg}
    (hout : OutsideStable r.qubits code) : Keeps (retainedCode code) (scaledCT middle 1 r).adj :=
  fun _ hψ => ct_adj_preserves_on middle hm (ExtReg.ofReg r) (writeStable_of_outside hout)
    (C := code) (fun _ h => h) hout hψ

/-- The scaled transform (any odd scale) keeps a write-stable code. -/
theorem keeps_scaledCT {middle : Middle} (hm : MiddleExact Model.qs code middle) {a : ℤ}
    (ha : Odd a) {r : Reg} (hst : WriteStable r code) :
    Keeps (retainedCode code) (scaledCT middle a r) :=
  keeps_of_ket fun b hb => by
    rw [eval_ket, scaledCT_basis Model.qs middle code hm a ha r hst b hb]
    unfold fourierKet
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro y _
    apply Submodule.smul_mem
    exact ket_mem (hst r (fun _ h => h) y.val b y.isLt hb)

theorem keeps_middle {middle : Middle} (hm : MiddleExact Model.qs code middle) {x z : Reg}
    (hd : Shor.Disjoint x z) (θ : Angle) : Keeps (retainedCode code) (middle x z θ) :=
  keeps_of_diag fun b hb => ⟨_, hm x z hd θ b hb⟩

theorem keeps_phaseGradient (r : Reg) (c : ℤ) : Keeps (retainedCode code) (phaseGradient r c) :=
  keeps_of_diag fun b _ => ⟨_, phaseGradient_basis r c b⟩

theorem keeps_X {q : Nat} (hq : ∀ b v, code b → code (Function.update b q v)) :
    Keeps (retainedCode code) (.X q) :=
  keeps_of_perm (Model.xBasis q) (fun b => LowerGateClass.evalL_X_ket (qs := Model.qs) q b)
    fun b hb => by
      rw [Model.xBasis_eq]
      exact hq b _ hb

theorem keeps_X_adj {q : Nat} (hq : ∀ b v, code b → code (Function.update b q v)) :
    Keeps (retainedCode code) (LowGate.X q).adj := by
  refine keeps_of_perm (Model.xBasis q) (fun b => ?_) fun b hb => by
    rw [Model.xBasis_eq]
    exact hq b _ hb
  have h : Model.ket b = evalLowCLM (.X q) (Model.ket (Model.xBasis q b)) := by
    rw [eval_ket, LowerGateClass.evalL_X_ket (qs := Model.qs) q (Model.xBasis q b)]
    change Model.ket b = Model.ket (Model.xBasis q (Model.xBasis q b))
    rw [Model.xBasis_involutive]
  rw [h, evalLow_adj_left]

theorem keeps_CNOT {c f : Nat} (hq : ∀ b v, code b → code (Function.update b f v)) :
    Keeps (retainedCode code) (.CNOT c f) :=
  keeps_of_perm (cnotBasis (Basis := Model.ModelBasis) c f)
    (fun b => LowerGateClass.evalL_CNOT_ket (qs := Model.qs) c f b) fun b hb => by
      rw [Model.cnotBasis_eq]
      split_ifs
      · exact hb
      · exact hq b _ hb
      · exact hb

theorem keeps_maskedCopy (l : Layout) (hq : ∀ b v, code b → code (Function.update b l.flag v)) :
    Keeps (retainedCode code) (maskedCopy l) :=
  keeps_of_perm (maskedCopyBasis l) (fun b => maskedCopy_basis l b) fun b hb => hq b _ hb

end Atoms

/-! ## The hybrid argument for sandwiches -/

section Sandwich
variable {S : Submodule ℂ Model.State}

/-- The adjoint of an approximate transform, at a point whose exact preimage is in the code. -/
theorem adj_error_at {F' F : LowGate} {ε : ℚ} (h : GateErrorOn S F' F ε) {φ : Model.State}
    (hφ : evalLowCLM F.adj φ ∈ S) :
    ‖evalLowCLM F'.adj φ - evalLowCLM F.adj φ‖ ≤ ε * ‖φ‖ := by
  set χ := evalLowCLM F.adj φ with hχ
  have hφχ : φ = evalLowCLM F χ := (evalLow_adj_right F φ).symm
  have e : evalLowCLM F'.adj φ - χ = evalLowCLM F'.adj (φ - evalLowCLM F' χ) := by
    rw [map_sub, evalLow_adj_left]
  rw [e, evalLow_norm, norm_sub_rev]
  have hb := h χ hφ
  rw [← hφχ] at hb
  calc ‖evalLowCLM F' χ - φ‖ ≤ ε * ‖χ‖ := hb
    _ = ε * ‖φ‖ := by rw [hχ, evalLow_norm]

/-- **Sandwich.** `F̃ ;; G̃ ;; F̃†` against `F ;; G ;; F†` at an input whose exact output stays in
the code: the outer transform is charged twice. -/
theorem sandwich_at {F' F G' G : LowGate} {ε δ : ℚ} (hF : GateErrorOn S F' F ε)
    (hG : GateErrorOn S G' G δ) (hFk : Keeps S F) {ψ : Model.State} (hψ : ψ ∈ S)
    (hout : evalLowCLM (F ;; G ;; F.adj) ψ ∈ S) :
    ‖evalLowCLM (F' ;; G' ;; F'.adj) ψ - evalLowCLM (F ;; G ;; F.adj) ψ‖ ≤
      ((ε + δ + ε : ℚ) : ℝ) * ‖ψ‖ := by
  simp only [eval_seq] at hout ⊢
  set a := evalLowCLM F ψ
  set b := evalLowCLM G a
  have h1 : ‖evalLowCLM F'.adj (evalLowCLM G' (evalLowCLM F' ψ)) - evalLowCLM F'.adj b‖ ≤
      ‖evalLowCLM F' ψ - a‖ + ‖evalLowCLM G' a - b‖ := by
    rw [← map_sub, evalLow_norm]
    calc ‖evalLowCLM G' (evalLowCLM F' ψ) - b‖
        ≤ ‖evalLowCLM G' (evalLowCLM F' ψ) - evalLowCLM G' a‖ + ‖evalLowCLM G' a - b‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖evalLowCLM F' ψ - a‖ + ‖evalLowCLM G' a - b‖ := by rw [← map_sub, evalLow_norm]
  have h2 := adj_error_at hF hout
  have hFψ := hF ψ hψ
  have hGa := hG a (hFk ψ hψ)
  have na : ‖a‖ = ‖ψ‖ := evalLow_norm F ψ
  have nb : ‖b‖ = ‖ψ‖ := by rw [evalLow_norm G a, na]
  rw [na] at hGa
  rw [nb] at h2
  calc _ ≤ ‖evalLowCLM F'.adj (evalLowCLM G' (evalLowCLM F' ψ)) - evalLowCLM F'.adj b‖ +
        ‖evalLowCLM F'.adj b - evalLowCLM F.adj b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by push_cast; linarith

/-- **Compute–copy–uncompute with a prefix copy**, as in both comparators: the computation is
charged twice. The premise `hout` is the exact comparator keeping the code. -/
theorem ccu_error {C A' A : LowGate} {ε : ℚ} (hA : GateErrorOn S A' A ε) (hAk : Keeps S A)
    (hC : Keeps S C) (hout : Keeps S (C ;; computeCopyUncompute A C)) :
    GateErrorOn S (C ;; computeCopyUncompute A' C) (C ;; computeCopyUncompute A C) (ε + 0 + ε) := by
  intro ψ hψ
  have h := sandwich_at hA (GateErrorOn.refl S C) hAk (hC ψ hψ) (hout ψ hψ)
  rw [evalLow_norm] at h
  exact h

/-- A Fourier translation `F ;; G ;; F†` with an exact diagonal (or any code-keeping) middle. -/
theorem fourierTranslate_error {F' F G : LowGate} {ε : ℚ} (hF : GateErrorOn S F' F ε)
    (hFk : Keeps S F) (hout : Keeps S (fourierTranslate F G)) :
    GateErrorOn S (fourierTranslate F' G) (fourierTranslate F G) (ε + 0 + ε) :=
  fun ψ hψ => sandwich_at hF (GateErrorOn.refl S G) hFk hψ (hout ψ hψ)

/-- `splitActions` with approximate outer transform and approximate low-word action. -/
theorem splitActions_error {Fz' Fz first L' L second : LowGate} {ε δ : ℚ}
    (hz : GateErrorOn S Fz' Fz ε) (hzk : Keeps S Fz) (hfirst : Keeps S first)
    (hL : GateErrorOn S L' L δ) (hLk : Keeps S L)
    (hout : Keeps S (splitActions Fz first L second)) :
    GateErrorOn S (splitActions Fz' first L' second) (splitActions Fz first L second)
      (ε + (0 + (δ + 0)) + ε) := by
  intro ψ hψ
  have hG : GateErrorOn S (first ;; L' ;; second) (first ;; L ;; second) (0 + (δ + 0)) :=
    (GateErrorOn.refl S first).seq_on (hL.seq_on (GateErrorOn.refl S second) hLk) hfirst
  have h := sandwich_at hz hG hzk hψ (hout ψ hψ)
  simp only [eval_seq] at h
  simpa only [splitActions, eval_seq] using h

end Sandwich

/-! ## Step 3 -/

private theorem flag_data_disjoint {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) : Shor.Disjoint (qubitReg flag) data := by
  intro q hq h
  have he : q = flag := by simpa [qubitReg, Reg.singleton] using hq
  exact layout.flagOutside (he ▸ h)

section Step3
variable (middle : Middle) {code : Model.ModelBasis → Prop} (hm : MiddleExact Model.qs code middle)
  {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag) (N : Nat)
  (hN : N < ASize data)
  (wideOut : OutsideStable (Step3.wide layout).qubits code)
  (dataOut : OutsideStable data.qubits code)
  (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
include hm

include wideOut in
theorem keeps_constantTranslation :
    Keeps (retainedCode code) (constantTranslation middle (Step3.wide layout) (-(N : ℤ))) :=
  ((keeps_ct hm wideOut).seq (keeps_phaseGradient _ _)).seq (keeps_ct_adj hm wideOut)

include hN wideOut flagStable in
theorem keeps_comparison : Keeps (retainedCode code) (Step3.comparison middle layout N) :=
  keeps_of_ket fun b hb => by
    rw [eval_ket, Step3.comparison_basis middle code hm layout N hN
      (writeStable_of_outside wideOut) flagStable b hb]
    exact ket_mem (flagStable _ _ hb)

include hN wideOut flagStable in
private theorem keeps_comparison_prefix :
    Keeps (retainedCode code)
      (LowGate.CNOT helper flag ;; computeCopyUncompute
        (constantTranslation middle (Step3.wide layout) (-(N : ℤ))) (LowGate.CNOT helper flag)) := by
  intro ψ hψ
  have h := keeps_X_adj flagStable _ (keeps_comparison middle hm layout N hN wideOut flagStable ψ hψ)
  have e : evalLowCLM (LowGate.X flag).adj (evalLowCLM (Step3.comparison middle layout N) ψ) =
      evalLowCLM (LowGate.CNOT helper flag ;; computeCopyUncompute
        (constantTranslation middle (Step3.wide layout) (-(N : ℤ))) (LowGate.CNOT helper flag)) ψ :=
    evalLow_adj_left (LowGate.X flag) _
  rw [e] at h
  exact h

include layout dataOut in
theorem keeps_subtraction :
    Keeps (retainedCode code) (scaledTranslation middle (-(N : ℤ)) (qubitReg flag) data) :=
  ((keeps_ct hm dataOut).seq (keeps_middle hm (flag_data_disjoint layout) _)).seq
    (keeps_ct_adj hm dataOut)

include hN wideOut flagStable in
/-- The Step 3 comparison with an approximate `wide` transform. -/
theorem comparisonWith_error {Fw : LowGate} {εw : ℚ}
    (hw : GateErrorOn (retainedCode code) Fw (scaledCT middle 1 (Step3.wide layout)) εw) :
    GateErrorOn (retainedCode code) (comparisonWith layout N Fw) (Step3.comparison middle layout N)
      (4 * εw) := by
  have hA := fourierTranslate_error hw (keeps_ct hm wideOut)
    (keeps_constantTranslation middle hm layout N wideOut)
  have hC := ccu_error hA (keeps_constantTranslation middle hm layout N wideOut)
    (keeps_CNOT flagStable) (keeps_comparison_prefix middle hm layout N hN wideOut flagStable)
  have h := hC.seq_on (GateErrorOn.refl _ (LowGate.X flag))
    (keeps_comparison_prefix middle hm layout N hN wideOut flagStable)
  exact h.le (le_of_eq (by ring))

include hN wideOut dataOut flagStable in
/-- **Step 3 with approximate transforms.** With the `wide` transform within `εW` and the
`dataCarry` transform within `εD` of the exact ones on the code, the approximate Step 3 is within
`4 εW + 2 εD` of the exact Step 3 on the code. -/
theorem step3With_error {Fw Fd : LowGate} {εw εd : ℚ}
    (hw : GateErrorOn (retainedCode code) Fw (scaledCT middle 1 (Step3.wide layout)) εw)
    (hd : GateErrorOn (retainedCode code) Fd (scaledCT middle 1 data) εd) :
    GateErrorOn (retainedCode code) (step3With middle layout N Fw Fd) (Step3.step3 middle layout N)
      (4 * εw + 2 * εd) := by
  have hc := comparisonWith_error middle hm layout N hN wideOut flagStable hw
  have ht := fourierTranslate_error hd (keeps_ct hm dataOut)
    (keeps_subtraction middle hm layout N dataOut)
  have h := hc.seq_on ht (keeps_comparison middle hm layout N hN wideOut flagStable)
  exact h.le (le_of_eq (by ring))

end Step3

/-! ## Step 4 -/

section Step4
variable (middle : Middle) {code : Model.ModelBasis → Prop} (hm : MiddleExact Model.qs code middle)
  (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
  (lowOut : OutsideStable l.lowWork.qubits code) (accumOut : OutsideStable l.accum.qubits code)
  (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
include hm

include ad lowOut accumOut flagStable in
theorem keeps_streamedComparator : Keeps (retainedCode code) (streamedComparator middle l M) :=
  keeps_of_ket fun b hb => by
    rw [eval_ket, streamedComparator_basis middle code hm l ad (writeStable_of_outside lowOut)
      (writeStable_of_outside accumOut) flagStable b hb]
    exact ket_mem (flagStable _ _ hb)

include ad lowOut accumOut in
/-- **The streamed body with approximate transforms.** -/
theorem streamBodyWith_error {Fz Fa F1 : LowGate} {εz εa ε1 : ℚ}
    (hz : GateErrorOn (retainedCode code) Fz (scaledCT middle 1 l.accum) εz)
    (ha : GateErrorOn (retainedCode code) Fa (scaledCT middle (-(M : ℤ)) l.lowWork) εa)
    (h1 : GateErrorOn (retainedCode code) F1 (scaledCT middle 1 l.lowWork) ε1) :
    GateErrorOn (retainedCode code) (streamBodyWith middle l M Fz Fa F1) (streamBody middle l M)
      (2 * εz + εa + ε1) := by
  have hzk := keeps_ct hm accumOut
  have hzak := keeps_ct_adj hm accumOut
  have hak : Keeps (retainedCode code) (scaledCT middle (-(M : ℤ)) l.lowWork) :=
    keeps_scaledCT hm ad.odd.neg (writeStable_of_outside lowOut)
  have h1k := keeps_ct_adj hm lowOut
  have hL : GateErrorOn (retainedCode code) (Fa ;; F1.adj) (fourierMul middle (-(M : ℤ)) l.lowWork)
      (εa + ε1) := ha.seq_on (h1.adjoint_on h1k) hak
  have hLk : Keeps (retainedCode code) (fourierMul middle (-(M : ℤ)) l.lowWork) := hak.seq h1k
  have hxz := keeps_middle hm l.low_accum
  have hhz := keeps_middle hm l.high_accum
  unfold streamBodyWith streamBody splitTransferWithHigh
  split_ifs
  · have hout : Keeps (retainedCode code) (splitTransfer middle (-(M : ℤ)) l.lowWork l.accum) :=
      hzk.seq ((hxz _).seq (hLk.seq ((hxz _).seq hzak)))
    exact (splitActions_error hz hzk (hxz _) hL hLk hout).le (le_of_eq (by ring))
  · have hout : Keeps (retainedCode code)
        (splitTransferRegion middle (-(M : ℤ)) l.lowWork l.highWork l.accum) :=
      hzk.seq (((hhz _).seq (hxz _)).seq (hLk.seq ((hxz _).seq hzak)))
    exact (splitActions_error hz hzk ((hhz _).seq (hxz _)) hL hLk hout).le (le_of_eq (by ring))

include ad lowOut accumOut flagStable in
/-- **Step 4 with approximate transforms.** With the `accum` transform within `εA`, the
`a = −M` low-word transform within `εM` and the `a = 1` low-word transform within `εL` of the exact
ones on the code, the approximate streamed comparator is within `4 εA + 2 εM + 2 εL` of the exact
one on the code. -/
theorem streamedComparatorWith_error {Fz Fa F1 : LowGate} {εz εa ε1 : ℚ}
    (hz : GateErrorOn (retainedCode code) Fz (scaledCT middle 1 l.accum) εz)
    (ha : GateErrorOn (retainedCode code) Fa (scaledCT middle (-(M : ℤ)) l.lowWork) εa)
    (h1 : GateErrorOn (retainedCode code) F1 (scaledCT middle 1 l.lowWork) ε1) :
    GateErrorOn (retainedCode code) (streamedComparatorWith middle l M Fz Fa F1)
      (streamedComparator middle l M) (4 * εz + 2 * εa + 2 * ε1) := by
  have hb := streamBodyWith_error middle hm l ad lowOut accumOut hz ha h1
  have hbk : Keeps (retainedCode code) (streamBody middle l M) := by
    intro ψ hψ
    have hzk := keeps_ct hm accumOut
    have hzak := keeps_ct_adj hm accumOut
    have hak : Keeps (retainedCode code) (scaledCT middle (-(M : ℤ)) l.lowWork) :=
      keeps_scaledCT hm ad.odd.neg (writeStable_of_outside lowOut)
    have hLk : Keeps (retainedCode code) (fourierMul middle (-(M : ℤ)) l.lowWork) :=
      hak.seq (keeps_ct_adj hm lowOut)
    have hxz := keeps_middle hm l.low_accum
    have hhz := keeps_middle hm l.high_accum
    unfold streamBody splitTransferWithHigh
    split_ifs
    · exact (hzk.seq ((hxz _).seq (hLk.seq ((hxz _).seq hzak)))) ψ hψ
    · exact (hzk.seq (((hhz _).seq (hxz _)).seq (hLk.seq ((hxz _).seq hzak)))) ψ hψ
  have h := ccu_error hb hbk (keeps_maskedCopy l flagStable)
    (keeps_streamedComparator middle hm l ad lowOut accumOut flagStable)
  exact h.le (le_of_eq (by ring))

end Step4

/-! ## Approximate helper restoration -/

theorem mToNat_qubitReg (q : Nat) (b : Model.ModelBasis) :
    Model.mToNat (qubitReg q) b = if b q then 1 else 0 := by
  change Model.toNatList [q] b = _
  cases hb : b q <;> simp [Model.toNatList, Nat.bit, hb]

/-- The component of a state on which qubit `q` reads `v` (a measurement filter). -/
noncomputable abbrev bitComponent (q : Nat) (v : Bool) : Model.State →ₗ[ℂ] Model.State :=
  Model.measFilter (qubitReg q) (if v then 1 else 0)

theorem bitComponent_ket (q : Nat) (v : Bool) (b : Model.ModelBasis) :
    bitComponent q v (Model.ket b) = if b q = v then Model.ket b else 0 := by
  rw [bitComponent, Model.measFilter_ket, mToNat_qubitReg]
  cases b q <;> cases v <;> simp

theorem bitComponent_norm_le (q : Nat) (v : Bool) (φ : Model.State) :
    ‖bitComponent q v φ‖ ≤ ‖φ‖ := by
  simpa using Model.measFilter_norm_le (qubitReg q) (if v then 1 else 0) φ

/-- **Residue transfer.** If the exact gate leaves no component with `q = v` on `T ⊆ S`, the
approximate gate leaves at most its error there. -/
theorem residue_of_error {S T : Submodule ℂ Model.State} {U' U : LowGate} {ε : ℚ}
    (h : GateErrorOn S U' U ε) (hT : T ≤ S) (q : Nat) (v : Bool)
    (hz : ∀ ψ ∈ T, bitComponent q v (evalLowCLM U ψ) = 0) :
    ∀ ψ ∈ T, ‖bitComponent q v (evalLowCLM U' ψ)‖ ≤ ε * ‖ψ‖ := by
  intro ψ hψ
  have e : bitComponent q v (evalLowCLM U' ψ) =
      bitComponent q v (evalLowCLM U' ψ - evalLowCLM U ψ) := by
    rw [map_sub, hz ψ hψ, sub_zero]
  rw [e]
  exact (bitComponent_norm_le q v _).trans (h ψ (hT hψ))

/-- On the span of basis states fixed by a basis map that keeps bit `q`, the exact gate leaves no
component with `q = !v`. -/
theorem bitComponent_vanishes {code : Model.ModelBasis → Prop} {U : LowGate} (q : Nat) (v : Bool)
    (π : Model.ModelBasis → Model.ModelBasis)
    (hU : ∀ b, code b → evalLowCLM U (Model.ket b) = Model.ket (π b))
    (hπ : ∀ b, π b q = b q) :
    ∀ ψ ∈ retainedCode (fun b => code b ∧ b q = v), bitComponent q (!v) (evalLowCLM U ψ) = 0 := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, ⟨hb, hv⟩, rfl⟩ := hm
    rw [hU b hb, bitComponent_ket, hπ, hv]
    cases v <;> simp
  | zero => simp
  | add _ _ _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
  | smul c _ _ ih => rw [map_smul, map_smul, ih, smul_zero]

theorem retainedCode_mono {p p' : Model.ModelBasis → Prop} (h : ∀ b, p b → p' b) :
    retainedCode p ≤ retainedCode p' :=
  Submodule.span_mono fun _ ⟨b, hb, e⟩ => ⟨b, h b hb, e⟩

section Residue
variable (middle : Middle) {code : Model.ModelBasis → Prop} (hm : MiddleExact Model.qs code middle)
include hm

/-- **Step 3: approximate restoration of the dirty helper.** On inputs whose borrowed helper has
the classical value `v`, the output component with helper `!v` has norm `≤ (4 εW + 2 εD) ‖ψ‖`.
(For a helper in superposition the content is `step3With_error` itself: the exact Step 3 restores
the helper, `Step3.step3Basis_frame`.) -/
theorem step3With_helper_residue {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) (hN : N < ASize data)
    (wideOut : OutsideStable (Step3.wide layout).qubits code)
    (dataOut : OutsideStable data.qubits code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    {Fw Fd : LowGate} {εw εd : ℚ}
    (hw : GateErrorOn (retainedCode code) Fw (scaledCT middle 1 (Step3.wide layout)) εw)
    (hd : GateErrorOn (retainedCode code) Fd (scaledCT middle 1 data) εd) (v : Bool) :
    ∀ ψ ∈ retainedCode (fun b => code b ∧ b helper = v),
      ‖bitComponent helper (!v) (evalLowCLM (step3With middle layout N Fw Fd) ψ)‖ ≤
        (4 * εw + 2 * εd : ℚ) * ‖ψ‖ :=
  residue_of_error (step3With_error middle hm layout N hN wideOut dataOut flagStable hw hd)
    (retainedCode_mono fun _ h => h.1) helper (!v)
    (bitComponent_vanishes helper v (Step3.step3Basis data flag N)
      (fun b hb => Step3.step3_basis middle code hm layout N hN (writeStable_of_outside wideOut)
        flagStable b hb)
      fun b => Step3.step3Basis_frame data flag N b layout.helperOutside layout.distinct)

/-- **Step 4: approximate return of the clean helper to `0`.** On inputs with the Step 4 helper
`0`, the output component with helper `1` has norm `≤ (4 εA + 2 εM + 2 εL) ‖ψ‖`; equivalently the
probability of finding the helper dirty after the approximate comparator is at most the square. -/
theorem streamedComparatorWith_helper_residue (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (lowOut : OutsideStable l.lowWork.qubits code) (accumOut : OutsideStable l.accum.qubits code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    {Fz Fa F1 : LowGate} {εz εa ε1 : ℚ}
    (hz : GateErrorOn (retainedCode code) Fz (scaledCT middle 1 l.accum) εz)
    (ha : GateErrorOn (retainedCode code) Fa (scaledCT middle (-(M : ℤ)) l.lowWork) εa)
    (h1 : GateErrorOn (retainedCode code) F1 (scaledCT middle 1 l.lowWork) ε1) :
    ∀ ψ ∈ retainedCode (fun b => code b ∧ b l.helper = false),
      ‖bitComponent l.helper true (evalLowCLM (streamedComparatorWith middle l M Fz Fa F1) ψ)‖ ≤
        (4 * εz + 2 * εa + 2 * ε1 : ℚ) * ‖ψ‖ :=
  residue_of_error (streamedComparatorWith_error middle hm l ad lowOut accumOut flagStable hz ha h1)
    (retainedCode_mono fun _ h => h.1) l.helper true
    (bitComponent_vanishes l.helper false (streamedComparatorBasis l N)
      (fun b hb => streamedComparator_basis middle code hm l ad (writeStable_of_outside lowOut)
        (writeStable_of_outside accumOut) flagStable b hb)
      fun b => streamedComparatorBasis_frame l N b l.flag_ne_helper.symm)

end Residue

/-! ## Why the `a = −M` low-word transform stays exact

A leading-bit truncation drops the cross terms of small weight `2^{-e}`. For the unscaled kernel
(`a = 1`) the dropped factor on the component with both bits set is `turnPhase (1 / 2^e)`, within
`2π / 2^e` of `1`; `ctBound` sums exactly these tails. For the scaled kernel of `fourierMul`
(`a = −M`) the same omission drops `turnPhase (−M / 2^e)`, whose distance from `1` depends on the
residue of the modulus modulo `2^e` and is not small: for the odd `M = 2^{e-1} + 1` it is at least
`1` at every `e ≥ 2`. No tail certificate for the scaled kernel exists, so the leading-bit
truncation is not offered there. -/

private theorem turnPhase_eq_exp (u : ℚ) :
    turnPhase u = Complex.exp (Complex.I * ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ)) := by
  rw [turnPhase, mul_comm]

theorem unscaled_dropped_turn (e : ℕ) :
    ‖turnPhase (1 / 2 ^ e) - 1‖ ≤ 2 * Real.pi / 2 ^ e := by
  rw [turnPhase_eq_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  push_cast
  ring

theorem scaled_dropped_turn (e : ℕ) (he : 2 ≤ e) :
    Odd ((2 ^ (e - 1) + 1 : ℕ) : ℤ) ∧
      1 ≤ ‖turnPhase (-(((2 ^ (e - 1) + 1 : ℕ) : ℤ) : ℚ) / 2 ^ e) - 1‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · have h2 : Even ((2 ^ k : ℕ) : ℤ) := by
      push_cast
      exact (Int.even_pow.mpr ⟨even_two, by omega⟩)
    push_cast at h2 ⊢
    exact h2.add_one
  · set z := turnPhase (-(((2 ^ k + 1 : ℕ) : ℤ) : ℚ) / 2 ^ (k + 1))
    have hre : z.re = - Real.cos (Real.pi / 2 ^ k) := by
      have hz : z = Complex.exp (((-(Real.pi / 2 ^ k) + -Real.pi : ℝ) : ℂ) * Complex.I) := by
        simp only [z, turnPhase]
        congr 3
        push_cast
        field_simp
        ring
      rw [hz, Complex.exp_ofReal_mul_I_re, ← neg_add, Real.cos_neg, Real.cos_add_pi]
    have hcos : 0 ≤ Real.cos (Real.pi / 2 ^ k) := by
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · have : 0 ≤ Real.pi / 2 ^ k := by positivity
        linarith [Real.pi_pos]
      · have h2k : (2 : ℝ) ≤ 2 ^ k := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2k
    have hn := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, Complex.one_re, hre] at hn
    rw [abs_of_nonpos (by linarith)] at hn
    linarith

#print axioms unscaled_dropped_turn
#print axioms scaled_dropped_turn
#print axioms step3With_exact
#print axioms streamedComparatorWith_exact
#print axioms sandwich_at
#print axioms ccu_error
#print axioms comparisonWith_error
#print axioms step3With_error
#print axioms streamBodyWith_error
#print axioms streamedComparatorWith_error
#print axioms step3With_helper_residue
#print axioms streamedComparatorWith_helper_residue

end ComparatorApprox
end Hybrid
