import Hybrid.PolicyMiddle
import Hybrid.PolicyRoot
import Hybrid.Step3
import Hybrid.Layout

/-!
# Code-restricted CT and Step 3/4 glue (adapter lemmas 2 and 3)

`retainedCT_forward`/`_inverse` and `ct_preserves` (`Retained.lean`) and `ctOn_of_exact`
(`PolicyRoot.lean`) need a middle that is exact on every basis state. A policy middle is exact
only where the pools are zero, so here the same facts are proved for a middle that is
`MiddleExact` on a code `code`, on any outside-stable code `C ⊆ code`.

* Lemma 2: `retainedCT_forward_on`, `retainedCT_inverse_on`, `ct_preserves_on`,
  `ct_adj_preserves_on`, `ctOn_of_exact_on`; and the fallback middle `fitMiddle`, which is the
  policy's product on every `PoolFit` pair and a supplied everywhere-exact middle elsewhere, so it
  is `MiddleExact` on `pl.code` for every disjoint pair (`fitMiddle_exact`).
* Lemma 3: `pl.code` is `WriteStable` on every register avoiding the pools
  (`poolCode_writeStable`) and stable under any flag update off the pools (`poolCode_update`), with
  the two layout instances that `Step3.step3_upstream_on_code` and
  `streamedComparator_upstream_on_code` ask for (`poolCode_wide_writeStable`,
  `poolCode_lowWork_writeStable`, `poolCode_accum_writeStable`).
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## Local copies of `Retained.lean` private helpers -/

private theorem ket_in (Q : Model.ModelBasis → Prop) (b : Model.ModelBasis) (h : Q b) :
    Model.ket b ∈ retainedCode Q :=
  Submodule.subset_span ⟨b,h,rfl⟩

private theorem codeEq_of_ket {F G : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) = G (Model.ket b)) : CodeEq F G Q := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm => obtain ⟨b,hb,rfl⟩ := hm; exact h b hb
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih,ih']
  | smul _ _ _ ih => simp [ih]

private theorem matrix_preserves (r : Reg) (Q : Model.ModelBasis → Prop)
    (h : OutsideStable r.qubits Q) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    Model.liftMap (Model.blockVec r M) ψ ∈ retainedCode Q := by
  suffices hsub : retainedCode Q ≤ (retainedCode Q).comap (Model.liftMap (Model.blockVec r M)) from hsub hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change Model.liftMap _ (Model.ket b) ∈ retainedCode Q
  rw [Model.liftMap_ket,Model.blockVec_eq]
  apply (retainedCode Q).sum_mem
  intro y _
  apply (retainedCode Q).smul_mem
  apply ket_in
  apply h b _ hb
  intro q hq
  simp [Model.mWriteNat,hq]

private theorem qft_high_preserves (r : ExtReg) (Q : Model.ModelBasis → Prop)
    (h : OutsideStable r.active.qubits Q) (adj : Bool) :
    Preserves (evalHighCLM (if adj then (Gate.QFT r).adj else Gate.QFT r)) Q := by
  intro ψ hψ
  cases adj
  · exact matrix_preserves r.active Q h (Model.qftMatrix r.width) hψ
  · exact matrix_preserves r.active Q h (star (Model.qftMatrix r.width)) hψ

private theorem qft_mem (r : ExtReg) {Q : Model.ModelBasis → Prop}
    (h : OutsideStable r.active.qubits Q) {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    evalHighCLM (Gate.QFT r) ψ ∈ retainedCode Q :=
  qft_high_preserves r Q h false hψ

private theorem qft_adj_mem (r : ExtReg) {Q : Model.ModelBasis → Prop}
    (h : OutsideStable r.active.qubits Q) {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    evalHighCLM (Gate.QFT r).adj ψ ∈ retainedCode Q :=
  qft_high_preserves r Q h true hψ

/-! ## Lemma 2: the CT on a code -/

section CT
variable (middle : Middle) {code : Model.ModelBasis → Prop}

/-- Code-restricted `retainedCT_forward`: on a code inside the middle's exact code. -/
theorem retainedCT_forward_on (hm : MiddleExact Model.qs code middle) (r : ExtReg)
    (hst : WriteStable r.active code) {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b) :
    CodeEq (evalLowCLM (scaledCT middle 1 r.active)) (evalHighCLM (Gate.QFT r)) C := by
  apply codeEq_of_ket
  intro b hb
  rw [evalLowCLM_apply, evalHighCLM_apply]
  have hct := scaledCT_basis Model.qs middle code hm 1 (by decide) r.active hst b (hC b hb)
  change LowerGateClass.evalL (qs := Model.qs) (scaledCT middle 1 r.active) (Model.qs.ket b) =
    Model.qs.eval (Gate.QFT r) (Model.qs.ket b)
  rw [hct, one_mul, QFTSemantics.eval_QFT_ket]
  unfold fourierKet
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp [qftPhase_eq_turnPhase,ASize,ExtReg.width,ExtReg.toNat]

/-- Code-restricted `retainedCT_inverse`; the code must also be stable off `r.active`, so that
the reference inverse stays in it. -/
theorem retainedCT_inverse_on (hm : MiddleExact Model.qs code middle) (r : ExtReg)
    (hst : WriteStable r.active code) {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable r.active.qubits C) :
    CodeEq (evalLowCLM (scaledCT middle 1 r.active).adj) (evalHighCLM (Gate.QFT r).adj) C := by
  intro ψ hψ
  let φ := evalHighCLM (Gate.QFT r).adj ψ
  have hφ : φ ∈ retainedCode C := qft_adj_mem r hout hψ
  have hf : evalLowCLM (scaledCT middle 1 r.active) φ = ψ := by
    rw [retainedCT_forward_on middle hm r hst hC φ hφ]
    exact evalHigh_adj_right _ _
  calc
    _ = evalLowCLM (scaledCT middle 1 r.active).adj (evalLowCLM (scaledCT middle 1 r.active) φ) := by
      rw [hf]
    _ = φ := evalLow_adj_left _ _

theorem ct_preserves_on (hm : MiddleExact Model.qs code middle) (r : ExtReg)
    (hst : WriteStable r.active code) {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable r.active.qubits C) :
    Preserves (evalLowCLM (scaledCT middle 1 r.active)) C := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode C
  rw [retainedCT_forward_on middle hm r hst hC ψ hψ]
  exact qft_mem r hout hψ

theorem ct_adj_preserves_on (hm : MiddleExact Model.qs code middle) (r : ExtReg)
    (hst : WriteStable r.active code) {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable r.active.qubits C) :
    Preserves (evalLowCLM (scaledCT middle 1 r.active).adj) C := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode C
  rw [retainedCT_inverse_on middle hm r hst hC hout ψ hψ]
  exact qft_adj_mem r hout hψ

/-- Code-restricted `ctOn_of_exact`: the `CTOn` slot of `PolicyRoot.lean` from a middle exact
only on `code`. -/
theorem ctOn_of_exact_on (hm : MiddleExact Model.qs code middle) (r : ExtReg)
    (hst : WriteStable r.active code) {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable r.active.qubits C) :
    CTOn (scaledCT middle 1 r.active) r C where
  forward := retainedCT_forward_on middle hm r hst hC
  inverse := retainedCT_inverse_on middle hm r hst hC hout
  preserves := ct_preserves_on middle hm r hst hC hout
  adj_preserves := ct_adj_preserves_on middle hm r hst hC hout

end CT

/-! ## Lemma 2: the fallback middle -/

/-- The policy's product on the fixed pools at every `PoolFit` pair, `fallback` elsewhere.
Under `CoreSitesFit` the core never reaches the fallback (`coreSites_fit`), so the emitted
core is the same as with `policyMiddle`; the fallback only makes the exactness law total. -/
def fitMiddle (L : PhaseProductLowerer) (pl : PolicyPools) (fallback : Middle) : Middle :=
  fun x z θ => if h : PoolFit L pl x z then policyProduct L pl h θ else fallback x z θ

theorem fitMiddle_of_fit (L : PhaseProductLowerer) (pl : PolicyPools) (fallback : Middle)
    {x z : Reg} (h : PoolFit L pl x z) (θ : Angle) :
    fitMiddle L pl fallback x z θ = policyProduct L pl h θ := by
  simp only [fitMiddle, h, dite_true]

/-- With an everywhere-exact fallback, `fitMiddle` is `MiddleExact` on the pool code at every
disjoint pair (the policy branch by `policyMiddle_exact`). -/
theorem fitMiddle_exact (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools)
    {fallback : Middle} (hf : MiddleExact Model.qs (fun _ => True) fallback) :
    MiddleExact Model.qs pl.code (fitMiddle L pl fallback) := by
  intro x z hd θ b hb
  by_cases h : PoolFit L pl x z
  · rw [fitMiddle_of_fit L pl fallback h θ, ← policyMiddle_of_fit L pl h θ]
    exact policyMiddle_exact L hP pl x z h θ b hb
  · simp only [fitMiddle, h, dite_false]
    exact hf x z hd θ b trivial

/-! ## Lemma 3: stability of the pool code under the Step 3/4 writes -/

theorem WriteStable.mono {root sub : Reg} {code : Model.ModelBasis → Prop}
    (h : WriteStable root code) (hs : sub.qubits ⊆ root.qubits) : WriteStable sub code :=
  fun r hr n b hn hb => h r (fun _ hq => hs (hr hq)) n b hn hb

/-- Writes on a register off both pools keep the pools zero. -/
theorem poolCode_writeStable (pl : PolicyPools) {root : Reg}
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ root.qubits) : WriteStable root pl.code := by
  intro r hr n b _ hb q hq
  change RegEncoding.bit q (RegEncoding.writeNat r n b) = false
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (fun hm => h q hq (hr hm))]
  exact hb q hq

/-- A flag off both pools: flag updates keep the pools zero. -/
theorem poolCode_update (pl : PolicyPools) {f : Nat} (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ≠ f)
    (b : Model.ModelBasis) (v : Bool) (hb : pl.code b) : pl.code (Function.update b f v) := by
  intro q hq
  rw [Function.update_of_ne (h q hq)]
  exact hb q hq

/-- Step 3's comparison register `data ++ [helper]`. -/
theorem poolCode_wide_writeStable (pl : PolicyPools) {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag)
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ data.qubits ∧ q ≠ helper) :
    WriteStable (Step3.wide layout) pl.code := by
  apply poolCode_writeStable pl
  intro q hq hw
  change q ∈ data.qubits ++ [helper] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (h q hq).1 hw
  · exact (h q hq).2 (List.mem_singleton.mp hw)

/-- The streamed comparator's low work view, inside `l.work`. -/
theorem poolCode_lowWork_writeStable (pl : PolicyPools) (l : Layout)
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ l.work.qubits) :
    WriteStable l.lowWork pl.code :=
  (poolCode_writeStable pl h).mono fun _ hq => by
    rw [Layout.work_qubits]
    exact List.mem_append_left _ hq

/-- The streamed comparator's accumulator `data ++ [helper]`. -/
theorem poolCode_accum_writeStable (pl : PolicyPools) (l : Layout)
    (h : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ l.data.qubits ∧ q ≠ l.helper) :
    WriteStable l.accum pl.code := by
  apply poolCode_writeStable pl
  intro q hq hw
  rw [Layout.accum_qubits] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (h q hq).1 hw
  · exact (h q hq).2 (List.mem_singleton.mp hw)

#print axioms retainedCT_forward_on
#print axioms retainedCT_inverse_on
#print axioms ct_preserves_on
#print axioms ct_adj_preserves_on
#print axioms ctOn_of_exact_on
#print axioms fitMiddle_exact
#print axioms poolCode_writeStable
#print axioms poolCode_update
#print axioms poolCode_wide_writeStable
#print axioms poolCode_lowWork_writeStable
#print axioms poolCode_accum_writeStable

end Hybrid
