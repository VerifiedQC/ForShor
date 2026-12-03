import ReducedCore
import Hybrid.ApproxCT
import ApproxQFT.Construction.TableCT

namespace Hybrid
open Shor ArithmeticAQFT

/-- The only approximation sites are the retained work/data Fourier calls.
The comparator and its helper extraction remain exact. -/
def approxRetainedLoad {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z (some ctrl) φ) : LowGate :=
  retainedHadamards z.qubits ;; p.circuit ;; (approxCT R t z).adj

def approxRetainedStep2 (R : CTResolver) (t : Nat) {id : String} {x z : Reg} {φ : Angle}
    (p : RetainedPhase id x z none φ) : LowGate :=
  approxCT R t z ;; p.circuit ;; (approxCT R t z).adj

def approxHybridCoreFor (ctx : ArithmeticContext)
    (layout : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (R : CTResolver) (t1 t2 t5 : Nat) (p : CorePhases ctx) : LowGate :=
  approxRetainedLoad R t1 p.load ;;
  approxRetainedStep2 R t2 p.subtract ;;
  Step3.step3 R.middle layout ctx.N ;;
  streamedComparator R.middle (coreLayout ctx) (oddPart ctx) ;;
  (approxRetainedLoad R t5 p.unload).adj

def approxHybridCore {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (R : CTResolver) (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) : LowGate :=
  approxHybridCoreFor (configContext cfg) (coreStep3Layout cfg profile) R t1 t2 t5 p

theorem gateError_adjoint {u v : LowGate} {ε : ℚ} (h : GateError u v ε) :
    GateError u.adj v.adj ε := by
  intro ψ
  exact inverse_error_on (Model.evalLG u) (Model.evalLG v) ⊤ (ε : ℝ)
    (by intros; trivial) (by intro x _; exact h x) ψ (by trivial)

theorem approxCT_exact_error (R : CTResolver) (t : Nat) (r : Reg) :
    GateError (approxCT R t r) (scaledCT R.middle 1 r) (ctBound (regSize r) t) := by
  intro ψ
  have h := approxCT_error R t r ψ
  rw [← retainedCT_forward R.middle R.middle_exact (ExtReg.ofReg r) ψ] at h
  exact h

theorem approxRetainedLoad_error {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z (some ctrl) φ) :
    GateError (approxRetainedLoad R t p) (retainedLoad R.middle p) (ctBound (regSize z) t) := by
  have h := (GateError.refl (retainedHadamards z.qubits)).seq ((GateError.refl p.circuit).seq
    (gateError_adjoint (approxCT_exact_error R t z)))
  simpa [approxRetainedLoad, retainedLoad] using h

theorem approxRetainedStep2_error {id : String} {x z : Reg} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z none φ) :
    GateError (approxRetainedStep2 R t p)
      (scaledCT R.middle 1 z ;; p.circuit ;; (scaledCT R.middle 1 z).adj)
      (2 * ctBound (regSize z) t) := by
  have h := (approxCT_exact_error R t z).seq ((GateError.refl p.circuit).seq
    (gateError_adjoint (approxCT_exact_error R t z)))
  simpa [approxRetainedStep2, two_mul] using h

theorem approxHybridCore_error_exact {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) :
    GateError (approxHybridCore cfg profile R t1 t2 t5 p)
      (hybridCore cfg profile R.middle p)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5) := by
  let ctx := configContext cfg
  have h := (approxRetainedLoad_error R t1 p.load).seq
    ((approxRetainedStep2_error R t2 p.subtract).seq
    ((GateError.refl (Step3.step3 R.middle (coreStep3Layout cfg profile) ctx.N)).seq
    ((GateError.refl (streamedComparator R.middle (coreLayout ctx) (oddPart ctx))).seq
    (gateError_adjoint (approxRetainedLoad_error R t5 p.unload)))))
  simpa [approxHybridCore, approxHybridCoreFor, hybridCore, hybridCoreFor, retainedStep1, retainedStep2, retainedStep5, add_assoc] using h

/-- The inherited per-core error is added to the four actual approximate QFT
occurrences; the comparison is on the full joint Model state. -/
theorem approxHybridCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (R : CTResolver) (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg))
        (L : PhaseProductLowerer) (_hp : L.policy.Admissible)
        (_iso : FullControlIsolated (configContext cfg))
        (_hw : L.GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → cfg.ValidState Model.qs ψ →
        ‖evalLowCLM (approxHybridCore cfg profile R t1 t2 t5 p) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
           2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K,hK,hmax,hexact⟩ := hybridCore_error
  refine ⟨K,hK,hmax,?_⟩
  intro η cfg profile R t1 t2 t5 p L hp iso hw ψ hcode hvalid
  have ha := approxHybridCore_error_exact cfg profile R t1 t2 t5 p ψ
  have hb := hexact η cfg profile R.middle R.middle_exact p L hp iso hw ψ hcode hvalid
  change ‖evalLowCLM (hybridCore cfg profile R.middle p) ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _ at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evalLowCLM (hybridCore cfg profile R.middle p) ψ) _).trans ?_
  push_cast at ha
  nlinarith

/-- Actual approximate transforms preserve disjoint clean reserves exactly,
including the actual emitted adjoint, by full-state plan equality. -/
theorem approxCT_preserves_clean (R : CTResolver) (t : Nat) (r : Reg)
    (reserve : List Nat) (hd : r.qubits.Disjoint reserve) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (approxCT R t r).adj else approxCT R t r))
      (fun b => ∀ q ∈ reserve, b q = false) := by
  intro ψ hψ
  rw [retained_zero_code] at hψ ⊢
  cases adj
  · change evalLowCLM (approxCT R t r) ψ ∈ cleanReserveCode Model.qs reserve
    rw [approxCT_agrees]
    exact (lowerPlan_frames (leadingPlan r t) reserve hd).1 ψ hψ
  · simp only [ite_true] at *
    change evalLowCLM (approxCT R t r).adj ψ ∈ cleanReserveCode Model.qs reserve
    rw [approxCT_adj_agrees]
    exact (lowerPlan_frames (leadingPlan r t) reserve hd).2 ψ hψ

private theorem low_adj_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h).adj ψ = evalLowCLM g.adj (evalLowCLM h.adj ψ) := rfl

private theorem low_adj_adj (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj.adj ψ = evalLowCLM g ψ := rfl

theorem approxRetainedLoad_preserves_clean {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z (some ctrl) φ)
    (reserve : List Nat) (hd : z.qubits.Disjoint reserve) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (approxRetainedLoad R t p).adj else approxRetainedLoad R t p))
      (fun b => ∀ q ∈ reserve, b q = false) := by
  intro ψ hψ
  have hq := approxCT_preserves_clean R t z reserve hd
  have hh := hadamards_preserves z.qubits
  change evalLowCLM _ ψ ∈ retainedCode _
  cases adj
  · simp only [Bool.false_eq_true,ite_false,approxRetainedLoad,evalLowCLM_apply,LowerGateClass.evalL_seq]
    exact hq true (p.preserves _ (hh false (outside_zeros hd) hψ))
  · simp only [ite_true,approxRetainedLoad,low_adj_seq,low_adj_adj]
    exact hh true (outside_zeros hd) (p.adj_preserves _ (hq false hψ))


theorem approxRetainedStep2_preserves_clean {id : String} {x z : Reg} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z none φ)
    (reserve : List Nat) (hd : z.qubits.Disjoint reserve) :
    Preserves (evalLowCLM (approxRetainedStep2 R t p))
      (fun b => ∀ q ∈ reserve, b q = false) := by
  intro ψ hψ
  have hq := approxCT_preserves_clean R t z reserve hd
  change evalLowCLM _ ψ ∈ retainedCode _
  simp only [approxRetainedStep2,evalLowCLM_apply,LowerGateClass.evalL_seq]
  exact hq true (p.preserves _ (hq false hψ))

/-- The sensitive exact comparator preserves the helper sector on arbitrary
input states, without assuming an ideal prefix or approximate cleanliness. -/
theorem exactComparator_preserves_helper {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver) :
    Preserves (evalLowCLM (streamedComparator R.middle (coreLayout (configContext cfg))
      (oddPart (configContext cfg))))
      (fun b => b (step4Helper (configContext cfg)) = false) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [streamedComparator_basis R.middle (fun _ => True) R.middle_exact
    (coreLayout (configContext cfg)) (coreLayout_admitted cfg profile)
    (by unfold WriteStable; intros; trivial) (by unfold WriteStable; intros; trivial)
    (by intros; trivial) b trivial]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  change streamedComparatorBasis (coreLayout (configContext cfg)) _ b
    (coreLayout (configContext cfg)).helper = false
  rw [streamedComparatorBasis_frame _ _ _ (coreLayout (configContext cfg)).flag_ne_helper.symm]
  exact hb


theorem exactStep3_preserves_helper {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver) :
    Preserves (evalLowCLM (Step3.step3 R.middle (coreStep3Layout cfg profile) (configContext cfg).N))
      (fun b => b (step4Helper (configContext cfg)) = false) := by
  let ctx := configContext cfg
  have hd : step4Helper ctx ∉ (ctx.data.grow 1).active.qubits := by
    intro h
    exact ctx.hstep4.data_work_disjoint (List.mem_append_left _ h)
      (List.mem_append_right _ (step4Helper_mem ctx))
  have hf : step4Helper ctx ≠ ctx.flag := (coreLayout ctx).flag_ne_helper.symm
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [Step3.step3_basis R.middle (fun _ => True) R.middle_exact
    (coreStep3Layout cfg profile) ctx.N (coreStep3_fits cfg profile)
    (by unfold WriteStable; intros; trivial) (by intros; trivial) b trivial]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  change Step3.step3Basis (ctx.data.grow 1).active ctx.flag ctx.N b (step4Helper ctx) = false
  rw [Step3.step3Basis_frame _ _ _ _ hd hf]
  exact hb

/-- Clean helper is preserved by the actual approximate core at every stage;
no norm bound is used to infer cleanliness. -/
theorem approxHybridCore_preserves_helper {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) :
    Preserves (evalLowCLM (approxHybridCore cfg profile R t1 t2 t5 p))
      (fun b => b (step4Helper (configContext cfg)) = false) := by
  let ctx := configContext cfg
  let reserve := [step4Helper ctx]
  have hw : ctx.work.active.qubits.Disjoint reserve := by
    intro q hq hs
    have he := List.mem_singleton.mp hs
    subst q
    exact ctx.work.active_reserve_disjoint hq (step4Helper_mem ctx)
  have hd : (ctx.data.grow 1).active.qubits.Disjoint reserve := by
    intro q hq hs
    have he := List.mem_singleton.mp hs
    subst q
    exact ctx.hstep4.data_work_disjoint (List.mem_append_left _ hq)
      (List.mem_append_right _ (step4Helper_mem ctx))
  have h1 := approxRetainedLoad_preserves_clean R t1 p.load reserve hw false
  have h2 := approxRetainedStep2_preserves_clean R t2 p.subtract reserve hd
  have h5 := approxRetainedLoad_preserves_clean R t5 p.unload reserve hw true
  have h3 := exactStep3_preserves_helper cfg profile R
  have h4 := exactComparator_preserves_helper cfg profile R
  simp only [reserve, List.mem_singleton, forall_eq] at h1 h2 h5
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode _
  simp only [approxHybridCore, approxHybridCoreFor, evalLowCLM_apply, LowerGateClass.evalL_seq]
  exact h5 (h4 (h3 (h2 (h1 hψ))))


theorem approxRetainedLoad_support {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z (some ctrl) φ) :
    (approxRetainedLoad R t p).usedQubits ⊆ (x.qubits.toFinset ∪ z.qubits.toFinset) ∪ {ctrl} := by
  simp only [approxRetainedLoad, LowGate.usedQubits]
  repeat' apply Finset.union_subset
  · exact (hadamards_support _).trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  · intro q hq
    have hp := p.footprint q hq
    simpa [eq_comm,or_comm,or_left_comm,or_assoc] using hp
  · exact (approxCT_support R t z).trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

theorem approxRetainedStep2_support {id : String} {x z : Reg} {φ : Angle}
    (R : CTResolver) (t : Nat) (p : RetainedPhase id x z none φ) :
    (approxRetainedStep2 R t p).usedQubits ⊆ x.qubits.toFinset ∪ z.qubits.toFinset := by
  simp only [approxRetainedStep2, LowGate.usedQubits, Finset.union_subset_iff]
  refine ⟨(approxCT_support R t z).trans Finset.subset_union_right, ?_,
    (approxCT_support R t z).trans Finset.subset_union_right⟩
  intro q hq
  have hp := p.footprint q hq
  simpa using hp

theorem approxHybridCore_support {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) :
    (approxHybridCore cfg profile R t1 t2 t5 p).usedQubits ⊆ (coreOwned (configContext cfg)).toFinset := by
  let ctx := configContext cfg
  have exactSupport := hybridCore_support cfg profile R.middle R.middle_footprint p
  have dataCarry {q : Nat} (h : q ∈ (ctx.data.grow 1).active.qubits) : q ∈ coreOwned ctx := by
    have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at hh
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))
  have data {q : Nat} (h : q ∈ ctx.data.active.qubits) : q ∈ coreOwned ctx :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have work {q : Nat} (h : q ∈ ctx.work.active.qubits) : q ∈ coreOwned ctx :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))
  have s1 : (approxRetainedLoad R t1 p.load).usedQubits ⊆ (coreOwned ctx).toFinset := by
    apply (approxRetainedLoad_support R t1 p.load).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hq ⊢
    rcases hq with (h | h) | rfl
    · exact data h
    · exact work h
    · simp [coreOwned, ctx]
  have s2 : (approxRetainedStep2 R t2 p.subtract).usedQubits ⊆ (coreOwned ctx).toFinset := by
    apply (approxRetainedStep2_support R t2 p.subtract).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    exact hq.elim work dataCarry
  have s5 : (approxRetainedLoad R t5 p.unload).adj.usedQubits ⊆ (coreOwned ctx).toFinset := by
    apply (approxRetainedLoad_support R t5 p.unload).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hq ⊢
    rcases hq with (h | h) | rfl
    · exact dataCarry h
    · exact work h
    · simp [coreOwned, ctx]
  have s3 : (Step3.step3 R.middle (coreStep3Layout cfg profile) ctx.N).usedQubits ⊆ (coreOwned ctx).toFinset := by
    intro q hq
    apply exactSupport
    dsimp only [ctx] at hq
    simp [hybridCore, hybridCoreFor, LowGate.usedQubits, hq]
  have s4 : (streamedComparator R.middle (coreLayout ctx) (oddPart ctx)).usedQubits ⊆ (coreOwned ctx).toFinset := by
    intro q hq
    apply exactSupport
    dsimp only [ctx] at hq
    simp [hybridCore, hybridCoreFor, LowGate.usedQubits, hq]
  simp only [approxHybridCore, approxHybridCoreFor, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨s1,s2,s3,s4,s5⟩

theorem approxHybridCore_excludes_scratch {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (approxHybridCore cfg profile R t1 t2 t5 p).usedQubits
      (configContext cfg).scratch.ownedQubits.toFinset := by
  apply Finset.disjoint_left.mpr
  intro q hq hs
  have ho := approxHybridCore_support cfg profile R t1 t2 t5 p hq
  exact (coreOwned_disjoint_scratch (configContext cfg) iso) (List.mem_toFinset.mp ho) (List.mem_toFinset.mp hs)

#print axioms approxHybridCore_support
#print axioms approxHybridCore_excludes_scratch
#print axioms exactStep3_preserves_helper
#print axioms approxHybridCore_preserves_helper
#print axioms approxRetainedStep2_preserves_clean
#print axioms exactComparator_preserves_helper
#print axioms approxCT_preserves_clean
#print axioms approxRetainedLoad_preserves_clean
#print axioms approxHybridCore_error_exact
#print axioms approxHybridCore_error
end Hybrid
