import Hybrid.TwoSlot
import Hybrid.CoreFrame
import Hybrid.Admission

/-!
# The site provider of the hybrid core

`SiteProvider` holds every slot the hybrid core fills, separated by **family**:

| slot | family | calls |
|---|---|---|
| `qft1`, `qft5` | `work` | Step 1/5 inverse QFT on `work.active` |
| `qft2` | `data` | Step 2 QFT and inverse QFT on `dataCarry` |
| `cmpWide` | `comparator` | Step 3 comparison transform on `wide` (d+2) |
| `cmpCarry` | `comparator` | Step 3 subtraction transform on `dataCarry` (d+1) |
| `cmpAccum` | `comparator` | Step 4 transform on `accum` (d+1) |
| `cmpLow` | `comparator` | Step 4 transform on `lowWork` at `a = 1` (w−v) |
| `cmpScaled` | `comparator`, **exact only** | Step 4 scaled transform on `lowWork` at `a = -M` |
| `site3` | direct product | P3 `flag × dataCarry` (Step 3) |
| `site4` | direct product | P4a/P4b `lowWork × accum`, P4c `highWork × accum` (Step 4) |
| `load`, `subtract`, `unload` | roots | R1, R2, R5 |

`SiteProvider.coreFor S ctx s` is the hybrid core assembled from the slots (the two-slot
constructions of `Hybrid/TwoSlot.lean`). Today's policy core is the instance
every transform slot `scaledCT pm a`, both product slots `pm = policyMiddle Lw pl`, and
roots R1, R2 and R5 the policy roots (`integration/ProviderInstances.lean`, by `rfl`).

This file also has the slot-level glue every core theorem uses, proved once:

* `RootLaw code root ctrl φ x z`: the macro's diagonal phase on `code`; from it the macro equation
  on any clean sub-code (`RootLaw.macro_state_on`) and preservation of every sub-code, forward and
  adjoint (`RootLaw.preserves`, `RootLaw.adj_preserves`);
* `ctOn_of_law`: a QFT slot satisfying the `ScaledLaw` at `a = 1` on `code` is ForShor's `QFT` on
  every outside-stable sub-code, forward and inverse, and preserves it (`CTOn`);
* the Step 1/2/5 shells over any QFT slot and any root (`load₂_eval_on`, `subtract₂_eval_on`,
  `load₂_adj_eval_on`, `load₂_preserves_on`, `subtract₂_preserves_on`);
* `ownedFoot` and walk facts of every two-slot construction from those of its calls
  (`*_ownedFoot_sub`, `*_fact`).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The provider -/

/-- Every slot of the hybrid core. -/
structure SiteProvider where
  /-- `work` family: Step 1 inverse QFT on `work.active`. -/
  qft1 : QFTSlot
  /-- `data` family: Step 2 QFT and inverse QFT on `dataCarry`. -/
  qft2 : QFTSlot
  /-- `work` family: Step 5 QFT on `work.active`. -/
  qft5 : QFTSlot
  /-- `comparator` family: Step 3 comparison transform (`wide`). -/
  cmpWide : QFTSlot
  /-- `comparator` family: Step 3 subtraction transform (`dataCarry`). -/
  cmpCarry : QFTSlot
  /-- `comparator` family: Step 4 `accum` transform. -/
  cmpAccum : QFTSlot
  /-- `comparator` family: Step 4 `lowWork` transform at `a = 1`. -/
  cmpLow : QFTSlot
  /-- `comparator` family: Step 4 scaled `lowWork` transform at `a = -M`. Only exact providers fill
  this slot (no theorem replaces it; `withQFT`/`withCmp` keep it). -/
  cmpScaled : Transform
  /-- Step 3's direct product P3 (`flag × dataCarry`). -/
  site3 : Middle
  /-- Step 4's direct products P4a/P4b (`lowWork × accum`) and P4c (`highWork × accum`). -/
  site4 : Middle
  /-- Root R1 (`data × work`, controlled). -/
  load : LowGate
  /-- Root R2 (`work × dataCarry`). -/
  subtract : LowGate
  /-- Root R5 (`dataCarry × work`, controlled). -/
  unload : LowGate

namespace SiteProvider

/-- Step 3 of the core over `S` (comparison on `wide`, subtraction on `dataCarry`, product P3). -/
abbrev stage3 (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  Step3.step3G S.site3 s ctx.N (S.cmpWide (Step3.wide s)) (S.cmpCarry (ctx.data.grow 1).active)

/-- Step 4 of the core over `S` (the streamed comparator). -/
abbrev stage4 (S : SiteProvider) (ctx : ArithmeticContext) : LowGate :=
  streamedComparatorG S.site4 (coreLayout ctx) (oddPart ctx) (S.cmpAccum (coreLayout ctx).accum)
    (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork) (S.cmpLow (coreLayout ctx).lowWork)

/-- **The hybrid core over a provider.** -/
def coreFor (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) : LowGate :=
  load₂ S.qft1 S.load ctx.work.active ;;
  subtract₂ S.qft2 S.subtract (ctx.data.grow 1).active ;;
  S.stage3 ctx s ;;
  S.stage4 ctx ;;
  (load₂ S.qft5 S.unload ctx.work.active).adj

/-- The core of a configuration. -/
def core (S : SiteProvider) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) : LowGate :=
  S.coreFor (configContext cfg) (coreStep3Layout cfg profile)

/-- **Stacking.** Replace the Step 1/2/5 transforms (`work` and `data` families). -/
def withQFT (S : SiteProvider) (q1 q2 q5 : QFTSlot) : SiteProvider :=
  { S with qft1 := q1, qft2 := q2, qft5 := q5 }

/-- Replace the four approximable `comparator` members (`wide`, `dataCarry`, `accum`, `lowWork` at
`a = 1`). The scaled `a = -M` member `cmpScaled` is kept. -/
def withCmp (S : SiteProvider) (fw fd fz f1 : QFTSlot) : SiteProvider :=
  { S with cmpWide := fw, cmpCarry := fd, cmpAccum := fz, cmpLow := f1 }

@[simp] theorem withQFT_cmpScaled (S : SiteProvider) (q1 q2 q5 : QFTSlot) :
    (S.withQFT q1 q2 q5).cmpScaled = S.cmpScaled := rfl

@[simp] theorem withCmp_cmpScaled (S : SiteProvider) (fw fd fz f1 : QFTSlot) :
    (S.withCmp fw fd fz f1).cmpScaled = S.cmpScaled := rfl

end SiteProvider

/-! ## Local copies of private helpers -/

private theorem ket_in (Q : Model.ModelBasis → Prop) (b : Model.ModelBasis) (h : Q b) :
    Model.ket b ∈ retainedCode Q :=
  Submodule.subset_span ⟨b, h, rfl⟩

private theorem codeEq_of_ket {F G : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) = G (Model.ket b)) : CodeEq F G Q := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm => obtain ⟨b, hb, rfl⟩ := hm; exact h b hb
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih, ih']
  | smul _ _ _ ih => simp [ih]

private theorem preserves_of_ket {F : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) ∈ retainedCode Q) : Preserves F Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

private theorem matrix_preserves (r : Reg) (Q : Model.ModelBasis → Prop)
    (h : OutsideStable r.qubits Q) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    Model.liftMap (Model.blockVec r M) ψ ∈ retainedCode Q := by
  suffices hsub : retainedCode Q ≤ (retainedCode Q).comap (Model.liftMap (Model.blockVec r M)) from
    hsub hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  change Model.liftMap _ (Model.ket b) ∈ retainedCode Q
  rw [Model.liftMap_ket, Model.blockVec_eq]
  apply (retainedCode Q).sum_mem
  intro y _
  apply (retainedCode Q).smul_mem
  apply ket_in
  apply h b _ hb
  intro q hq
  simp [Model.mWriteNat, hq]

private theorem qft_mem (r : ExtReg) {Q : Model.ModelBasis → Prop}
    (h : OutsideStable r.active.qubits Q) {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    evalHighCLM (Gate.QFT r) ψ ∈ retainedCode Q :=
  matrix_preserves r.active Q h (Model.qftMatrix r.width) hψ

private theorem qft_adj_mem (r : ExtReg) {Q : Model.ModelBasis → Prop}
    (h : OutsideStable r.active.qubits Q) {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    evalHighCLM (Gate.QFT r).adj ψ ∈ retainedCode Q :=
  matrix_preserves r.active Q h (star (Model.qftMatrix r.width)) hψ

private theorem eval_low_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h) ψ = evalLowCLM h (evalLowCLM g ψ) := rfl

private theorem eval_low_adj_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h).adj ψ = evalLowCLM g.adj (evalLowCLM h.adj ψ) := rfl

private theorem eval_high_seq (g h : Shor.Gate) (ψ : Model.State) :
    evalHighCLM (g ;; h) ψ = evalHighCLM h (evalHighCLM g ψ) := rfl

private theorem eval_low_adj_adj (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj.adj ψ = evalLowCLM g ψ := rfl

private theorem hadamards_aux (qs : List Nat) (l : LowGate) (g : Shor.Gate)
    (h : ∀ ψ, evalLowCLM l ψ = evalHighCLM g ψ) (ψ : Model.State) :
    evalLowCLM (qs.foldl (fun acc q => LowGate.H q ;; acc) l) ψ =
      evalHighCLM (qs.foldl (fun acc q => Shor.Gate.H q ;; acc) g) ψ := by
  induction qs generalizing l g with
  | nil => exact h ψ
  | cons q qs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro ψ
    rw [eval_low_seq, eval_high_seq]
    exact h (evalLowCLM (.H q) ψ)

private theorem hadamards_exact (r : Reg) (ψ : Model.State) :
    evalLowCLM (retainedHadamards r.qubits) ψ = evalHighCLM (H_reg r) ψ :=
  hadamards_aux _ _ _ (fun _ => rfl) ψ

/-! ## Roots -/

/-- The root `root` is the (controlled iff `ctrl = some c`) macro's diagonal phase on the basis
states of `code`. -/
def RootLaw (code : Model.ModelBasis → Prop) (root : LowGate) (ctrl : Option ℕ) (φ : Angle)
    (x z : Reg) : Prop :=
  ∀ b, code b → evalLowCLM root (Model.ket b) = rootPhase ctrl φ x z b • Model.ket b

namespace RootLaw

variable {K : Model.ModelBasis → Prop} {root : LowGate} {ctrl : Option ℕ} {φ : Angle} {x z : Reg}

theorem mono (h : RootLaw K root ctrl φ x z) {K' : Model.ModelBasis → Prop}
    (hK : ∀ b, K' b → K b) : RootLaw K' root ctrl φ x z :=
  fun b hb => h b (hK b hb)

/-- The macro over any workspace clean on the code. -/
theorem macro_state_on (h : RootLaw K root ctrl φ x z) (ws' : Gate.PhaseProdWorkspace x z)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → K b ∧ ws'.Clean b) :
    CodeEq (evalLowCLM root) (evalHighCLM (policyMacro ctrl φ x z ws')) C :=
  codeEq_of_ket fun b hb => by
    rw [h b (hC b hb).1, policyMacro_ket ctrl φ x z ws' b (hC b hb).2]

theorem preserves (h : RootLaw K root ctrl φ x z) {Q : Model.ModelBasis → Prop}
    (hQ : ∀ b, Q b → K b) : Preserves (evalLowCLM root) Q := by
  apply preserves_of_ket
  intro b hb
  rw [h b (hQ b hb)]
  exact (retainedCode Q).smul_mem _ (ket_in Q b hb)

theorem adj_preserves (h : RootLaw K root ctrl φ x z) {Q : Model.ModelBasis → Prop}
    (hQ : ∀ b, Q b → K b) : Preserves (evalLowCLM root.adj) Q := by
  apply preserves_of_ket
  intro b hb
  let θ := rootPhase ctrl φ x z b
  have hz : θ ≠ 0 := rootPhase_ne_zero ctrl φ x z b
  have he := evalLow_adj_left root (Model.ket b)
  rw [h b (hQ b hb), map_smul] at he
  change θ • evalLowCLM root.adj (Model.ket b) = _ at he
  have h' := congrArg (fun ψ : Model.State => θ⁻¹ • ψ) he
  simp only [smul_smul, inv_mul_cancel₀ hz, one_smul] at h'
  rw [h']
  exact (retainedCode Q).smul_mem _ (ket_in Q b hb)

end RootLaw

/-- A policy root satisfies the root law on the pool code. -/
theorem PolicyRoot.rootLaw {Lw : PhaseProductLowerer} (hP : Lw.policy.Admissible) {x z : Reg}
    {ctrl : Option ℕ} {φ : Angle} {pl : PolicyPools} (r : PolicyRoot Lw x z ctrl φ pl) :
    RootLaw pl.code r.circuit ctrl φ x z :=
  fun _ hb => r.ket hP hb

/-! ## QFT slots from the law -/

section CT
variable {T : LowGate} {code : Model.ModelBasis → Prop}

/-- A slot satisfying the `a = 1` law on `code` is ForShor's QFT on every sub-code. -/
theorem law_forward_on (e : ExtReg) (hT : ScaledLaw Model.qs code T 1 e.active)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b) :
    CodeEq (evalLowCLM T) (evalHighCLM (Gate.QFT e)) C := by
  apply codeEq_of_ket
  intro b hb
  rw [evalLowCLM_apply, evalHighCLM_apply]
  have hct := hT b (hC b hb)
  change LowerGateClass.evalL (qs := Model.qs) T (Model.qs.ket b) =
    Model.qs.eval (Gate.QFT e) (Model.qs.ket b)
  rw [hct, one_mul, QFTSemantics.eval_QFT_ket]
  unfold fourierKet
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp [qftPhase_eq_turnPhase, ASize, ExtReg.width, ExtReg.toNat]

theorem law_inverse_on (e : ExtReg) (hT : ScaledLaw Model.qs code T 1 e.active)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable e.active.qubits C) :
    CodeEq (evalLowCLM T.adj) (evalHighCLM (Gate.QFT e).adj) C := by
  intro ψ hψ
  let φ := evalHighCLM (Gate.QFT e).adj ψ
  have hφ : φ ∈ retainedCode C := qft_adj_mem e hout hψ
  have hf : evalLowCLM T φ = ψ := by
    rw [law_forward_on e hT hC φ hφ]
    exact evalHigh_adj_right _ _
  calc
    _ = evalLowCLM T.adj (evalLowCLM T φ) := by rw [hf]
    _ = φ := evalLow_adj_left _ _

/-- **`CTOn` from the law** (the QFT slot of `PolicyRoot.lean`'s step lemmas). -/
theorem ctOn_of_law (e : ExtReg) (hT : ScaledLaw Model.qs code T 1 e.active)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → code b)
    (hout : OutsideStable e.active.qubits C) : CTOn T e C where
  forward := law_forward_on e hT hC
  inverse := law_inverse_on e hT hC hout
  preserves := by
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode C
    rw [law_forward_on e hT hC ψ hψ]
    exact qft_mem e hout hψ
  adj_preserves := by
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode C
    rw [law_inverse_on e hT hC hout ψ hψ]
    exact qft_adj_mem e hout hψ

end CT

/-! ## The Step 1/2/5 shells over any QFT slot and any root -/

section Shells
variable {F : QFTSlot} {root : LowGate} {K : Model.ModelBasis → Prop}

theorem load₂_eval_on {x z : Reg} {c : ℕ} {φ : Angle} (hr : RootLaw K root (some c) φ x z)
    (ws' : Gate.PhaseProdWorkspace x z) {C : Model.ModelBasis → Prop}
    (hC : ∀ b, C b → K b ∧ ws'.Clean b) (hH : OutsideStable z.qubits C)
    (hT : CTOn (F z) ws'.zExt C) (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (load₂ F root z) ψ =
      evalHighCLM (H_reg z ;; Gate.CPhaseProdUsing c φ x z ws' ;; IQFT ws'.zExt) ψ := by
  have hh := hadamards_preserves z.qubits false hH hψ
  change evalLowCLM (retainedHadamards z.qubits) ψ ∈ retainedCode C at hh
  have hr' := hr.preserves (fun b h => (hC b h).1) hh
  change evalLowCLM root (evalLowCLM (retainedHadamards z.qubits) ψ) ∈ retainedCode C at hr'
  have hm := hr.macro_state_on ws' hC _ hh
  change evalLowCLM root _ = evalHighCLM (Gate.CPhaseProdUsing c φ x z ws') _ at hm
  simp only [load₂, eval_low_seq, eval_high_seq, IQFT]
  rw [hT.inverse _ hr', hm, hadamards_exact]

theorem load₂_preserves_on {x z : Reg} {c : ℕ} {φ : Angle} (hr : RootLaw K root (some c) φ x z)
    {e : ExtReg} {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → K b)
    (hH : OutsideStable z.qubits C) (hT : CTOn (F z) e C) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (load₂ F root z).adj else load₂ F root z)) C := by
  intro ψ hψ
  have hd := hadamards_preserves z.qubits
  change evalLowCLM _ ψ ∈ retainedCode C
  cases adj
  · simp only [Bool.false_eq_true, ite_false, load₂, eval_low_seq]
    exact hT.adj_preserves (hr.preserves hC (hd false hH hψ))
  · simp only [ite_true, load₂, eval_low_adj_seq, eval_low_adj_adj]
    exact hd true hH (hr.adj_preserves hC (hT.preserves hψ))

theorem load₂_adj_eval_on {x z : Reg} {c : ℕ} {φ : Angle} (hr : RootLaw K root (some c) φ x z)
    (ws' : Gate.PhaseProdWorkspace x z) {C : Model.ModelBasis → Prop}
    (hC : ∀ b, C b → K b ∧ ws'.Clean b) (hH : OutsideStable z.qubits C)
    (hT : CTOn (F z) ws'.zExt C) (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (load₂ F root z).adj ψ =
      evalHighCLM (H_reg z ;; Gate.CPhaseProdUsing c φ x z ws' ;; IQFT ws'.zExt).adj ψ := by
  let U := H_reg z ;; Gate.CPhaseProdUsing c φ x z ws' ;; IQFT ws'.zExt
  let L := load₂ F root z
  have hc := load₂_preserves_on hr (fun b h => (hC b h).1) hH hT true hψ
  change evalLowCLM L.adj ψ ∈ retainedCode C at hc
  have he : evalLowCLM L (evalLowCLM L.adj ψ) = evalHighCLM U (evalLowCLM L.adj ψ) :=
    load₂_eval_on hr ws' hC hH hT _ hc
  change evalLowCLM L.adj ψ = evalHighCLM U.adj ψ
  calc
    _ = evalHighCLM U.adj (evalHighCLM U (evalLowCLM L.adj ψ)) :=
      (evalHigh_adj_left U _).symm
    _ = evalHighCLM U.adj (evalLowCLM L (evalLowCLM L.adj ψ)) := by rw [he]
    _ = _ := by rw [evalLow_adj_right]

theorem subtract₂_eval_on {x z : Reg} {φ : Angle} (hr : RootLaw K root none φ x z)
    (ws' : Gate.PhaseProdWorkspace x z) {C : Model.ModelBasis → Prop}
    (hC : ∀ b, C b → K b ∧ ws'.Clean b) (hT : CTOn (F z) ws'.zExt C)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (subtract₂ F root z) ψ =
      evalHighCLM (Gate.QFT ws'.zExt ;; Gate.PhaseProdUsing φ x z ws' ;; IQFT ws'.zExt) ψ := by
  have hc := hT.preserves hψ
  change evalLowCLM (F z) ψ ∈ retainedCode C at hc
  have hr' := hr.preserves (fun b h => (hC b h).1) hc
  change evalLowCLM root (evalLowCLM (F z) ψ) ∈ retainedCode C at hr'
  have hm := hr.macro_state_on ws' hC _ hc
  change evalLowCLM root _ = evalHighCLM (Gate.PhaseProdUsing φ x z ws') _ at hm
  simp only [subtract₂, IQFT, eval_low_seq, eval_high_seq]
  rw [hT.inverse _ hr', hm, hT.forward _ hψ]

theorem subtract₂_preserves_on {x z : Reg} {φ : Angle} (hr : RootLaw K root none φ x z)
    {e : ExtReg} {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → K b) (hT : CTOn (F z) e C) :
    Preserves (evalLowCLM (subtract₂ F root z)) C := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode C
  simp only [subtract₂, eval_low_seq]
  exact hT.adj_preserves (hr.preserves hC (hT.preserves hψ))

end Shells

/-! ## `ownedFoot` of the two-slot constructions -/

section Foot
variable {S : Finset ℕ}

private theorem regFoot_sub {r : Reg} (h : ∀ q ∈ r.qubits, q ∈ S) : r.qubits.toFinset ⊆ S :=
  fun q hq => h q (List.mem_toFinset.mp hq)

theorem load₂_ownedFoot_sub {F : QFTSlot} {root : LowGate} {z : Reg}
    (hz : ∀ q ∈ z.qubits, q ∈ S) (hF : (F z).ownedFoot ⊆ S) (hr : root.ownedFoot ⊆ S) :
    (load₂ F root z).ownedFoot ⊆ S := by
  simp only [load₂, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨(hadamards_ownedFoot z.qubits).trans (regFoot_sub hz), hr, hF⟩

theorem subtract₂_ownedFoot_sub {F : QFTSlot} {root : LowGate} {z : Reg}
    (hF : (F z).ownedFoot ⊆ S) (hr : root.ownedFoot ⊆ S) :
    (subtract₂ F root z).ownedFoot ⊆ S := by
  simp only [subtract₂, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨hF, hr, hF⟩

theorem splitTransferWithHighG_ownedFoot_sub {Fz Fa F1 : LowGate} {site : Middle} {a : ℤ}
    {x high z : Reg} (hz : Fz.ownedFoot ⊆ S) (hxa : Fa.ownedFoot ⊆ S)
    (hx : F1.ownedFoot ⊆ S) (hs : ∀ θ, (site x z θ).ownedFoot ⊆ S)
    (hh : regSize high ≠ 0 → ∀ θ, (site high z θ).ownedFoot ⊆ S) :
    (splitTransferWithHighG site a x high z Fz Fa F1).ownedFoot ⊆ S := by
  unfold splitTransferWithHighG
  split
  · simp only [splitTransferG, splitActions, fourierMulG, LowGate.ownedFoot,
      Finset.union_subset_iff]
    exact ⟨hz, hs _, ⟨hxa, hx⟩, hs _, hz⟩
  · rename_i h0
    simp only [splitTransferRegionG, splitActions, fourierMulG, LowGate.ownedFoot,
      Finset.union_subset_iff]
    exact ⟨hz, ⟨hh h0 _, hs _⟩, ⟨hxa, hx⟩, hs _, hz⟩

theorem streamedComparatorG_ownedFoot_sub {Fz Fa F1 : LowGate} {site : Middle} {l : Layout} {M : ℕ}
    (hacc : Fz.ownedFoot ⊆ S) (hlowM : Fa.ownedFoot ⊆ S)
    (hlow : F1.ownedFoot ⊆ S) (hs : ∀ θ, (site l.lowWork l.accum θ).ownedFoot ⊆ S)
    (hh : regSize l.highWork ≠ 0 → ∀ θ, (site l.highWork l.accum θ).ownedFoot ⊆ S)
    (ht : l.top ∈ S) (hhelper : l.helper ∈ S) (hf : l.flag ∈ S) :
    (streamedComparatorG site l M Fz Fa F1).ownedFoot ⊆ S := by
  have hc : (maskedCopy l).ownedFoot ⊆ S := by
    simp only [maskedCopy, LowGate.ownedFoot, Finset.union_subset_iff, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨ht, ⟨ht, hhelper, hf⟩, ht⟩
  have hb : (streamBodyG site l M Fz Fa F1).ownedFoot ⊆ S :=
    splitTransferWithHighG_ownedFoot_sub hacc hlowM hlow hs hh
  simp only [streamedComparatorG, computeCopyUncompute, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨hc, hb, hc, hb⟩

theorem Step3.step3G_ownedFoot_sub {Fw Fd : LowGate} {site : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ)
    (hw : Fw.ownedFoot ⊆ S) (hwq : ∀ q ∈ (Step3.wide layout).qubits, q ∈ S)
    (hd : Fd.ownedFoot ⊆ S) (hs : ∀ θ, (site (qubitReg flag) data θ).ownedFoot ⊆ S)
    (hh : helper ∈ S) (hf : flag ∈ S) :
    (Step3.step3G site layout N Fw Fd).ownedFoot ⊆ S := by
  have hA : (constantTranslationG (Step3.wide layout) (-(N : ℤ)) Fw).ownedFoot ⊆ S := by
    simp only [constantTranslationG, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
    exact ⟨hw, (phaseGradient_ownedFoot _ _).trans (regFoot_sub hwq), hw⟩
  have hT : (scaledTranslationG site (-(N : ℤ)) (qubitReg flag) data Fd).ownedFoot ⊆ S := by
    simp only [scaledTranslationG, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
    exact ⟨hd, hs _, hd⟩
  simp only [Step3.step3G, Step3.comparisonG, computeCopyUncompute, LowGate.ownedFoot,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨⟨⟨⟨hh, hf⟩, hA, ⟨hh, hf⟩, hA⟩, hf⟩, hT⟩

end Foot

/-! ## Walk facts of the two-slot constructions -/

section Walk
variable (m : NegationMethod) {L : Finset ℕ}

theorem load₂_fact {F : QFTSlot} {root : LowGate} {z : Reg} {a b : ℕ}
    (hz : regQubitSet z ⊆ L) (hr : WalkFact (scratchFor m) L root a)
    (hF : WalkFact (scratchFor m) L (F z) b) :
    WalkFact (scratchFor m) L (load₂ F root z) (max a b) := by
  have hH := retainedHadamards_fact m (l := z.qubits)
    (fun q hq => hz (QubitCount.mem_regQubitSet.mpr hq))
  exact (hH.seq (hr.seq hF.adj)).congr (by simp)

theorem subtract₂_fact {F : QFTSlot} {root : LowGate} {z : Reg} {a b : ℕ}
    (hr : WalkFact (scratchFor m) L root a) (hF : WalkFact (scratchFor m) L (F z) b) :
    WalkFact (scratchFor m) L (subtract₂ F root z) (max b a) :=
  (hF.seq (hr.seq hF.adj)).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

/-- The body's term: the accumulator transform, the `lowWork × accum` product, both `lowWork`
transforms, and the `highWork × accum` product iff `highWork` is nonempty. -/
def bodyTerm (high : Reg) (cAcc sLow cLowM cLow sHigh : ℕ) : ℕ :=
  max cAcc (max sLow (max (max cLowM cLow) (if regSize high = 0 then 0 else sHigh)))

theorem splitTransferWithHighG_fact {Fz Fa F1 : LowGate} {site : Middle} {a : ℤ} {x high z : Reg}
    {cAcc sLow cLowM cLow sHigh : ℕ}
    (hz : WalkFact (scratchFor m) L Fz cAcc) (hs : ∀ θ, WalkFact (scratchFor m) L (site x z θ) sLow)
    (hxa : WalkFact (scratchFor m) L Fa cLowM) (hx : WalkFact (scratchFor m) L F1 cLow)
    (hh : regSize high ≠ 0 → ∀ θ, WalkFact (scratchFor m) L (site high z θ) sHigh) :
    WalkFact (scratchFor m) L (splitTransferWithHighG site a x high z Fz Fa F1)
      (bodyTerm high cAcc sLow cLowM cLow sHigh) := by
  have hX : WalkFact (scratchFor m) L (fourierMulG Fa F1) (max cLowM cLow) := hxa.seq hx.adj
  unfold splitTransferWithHighG bodyTerm
  by_cases h0 : regSize high = 0
  · simp only [h0, ↓reduceIte]
    unfold splitTransferG
    refine (splitActions_fact hz (hs _) hX (hs _)).congr ?_
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
  · simp only [h0, ↓reduceIte]
    unfold splitTransferRegionG
    refine (splitActions_fact hz ((hh h0 _).seq (hs _)) hX (hs _)).congr ?_
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

theorem streamedComparatorG_fact {Fz Fa F1 : LowGate} {site : Middle} {l : Layout} {M : ℕ}
    {cAcc sLow cLowM cLow sHigh : ℕ}
    (hacc : WalkFact (scratchFor m) L Fz cAcc)
    (hs : ∀ θ, WalkFact (scratchFor m) L (site l.lowWork l.accum θ) sLow)
    (hlowM : WalkFact (scratchFor m) L Fa cLowM)
    (hlow : WalkFact (scratchFor m) L F1 cLow)
    (hh : regSize l.highWork ≠ 0 → ∀ θ, WalkFact (scratchFor m) L (site l.highWork l.accum θ) sHigh)
    (ht : l.top ∈ L) (hhelper : l.helper ∈ L) (hf : l.flag ∈ L) :
    WalkFact (scratchFor m) L (streamedComparatorG site l M Fz Fa F1)
      (bodyTerm l.highWork cAcc sLow cLowM cLow sHigh) := by
  have hB : WalkFact (scratchFor m) L (streamBodyG site l M Fz Fa F1)
      (bodyTerm l.highWork cAcc sLow cLowM cLow sHigh) :=
    splitTransferWithHighG_fact m hacc hs hlowM hlow hh
  have hC := maskedCopy_fact m l ht hhelper hf
  unfold streamedComparatorG computeCopyUncompute
  exact (hC.seq (hB.seq (hC.seq hB.adj))).congr (by simp)

theorem Step3.step3G_fact {Fw Fd : LowGate} {site : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ) {cW cD s3 : ℕ}
    (hw : WalkFact (scratchFor m) L Fw cW)
    (hd : WalkFact (scratchFor m) L Fd cD)
    (hs : ∀ θ, WalkFact (scratchFor m) L (site (qubitReg flag) data θ) s3)
    (hwL : regQubitSet (Step3.wide layout) ⊆ L) (hh : helper ∈ L) (hf : flag ∈ L) :
    WalkFact (scratchFor m) L (Step3.step3G site layout N Fw Fd) (max cW (max cD s3)) := by
  have hA : WalkFact (scratchFor m) L (constantTranslationG (Step3.wide layout) (-(N : ℤ)) Fw) cW :=
    (hw.seq ((phaseGradient_fact m (-(N : ℤ)) hwL).seq hw.adj)).congr (by simp)
  have hC := WalkFact.CNOT m hh hf
  have hcmp : WalkFact (scratchFor m) L (Step3.comparisonG layout N Fw) cW := by
    unfold Step3.comparisonG computeCopyUncompute
    exact ((hC.seq (hA.seq (hC.seq hA.adj))).seq (WalkFact.X m hf)).congr (by simp)
  have hT : WalkFact (scratchFor m) L (scaledTranslationG site (-(N : ℤ)) (qubitReg flag) data Fd)
      (max cD s3) := by
    unfold scaledTranslationG fourierTranslate
    exact (hd.seq ((hs _).seq hd.adj)).congr (by
      apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)
  exact hcmp.seq hT

end Walk

#print axioms RootLaw.macro_state_on
#print axioms RootLaw.preserves
#print axioms RootLaw.adj_preserves
#print axioms ctOn_of_law
#print axioms load₂_eval_on
#print axioms load₂_adj_eval_on
#print axioms load₂_preserves_on
#print axioms subtract₂_eval_on
#print axioms subtract₂_preserves_on
#print axioms load₂_ownedFoot_sub
#print axioms streamedComparatorG_ownedFoot_sub
#print axioms Step3.step3G_ownedFoot_sub
#print axioms load₂_fact
#print axioms subtract₂_fact
#print axioms streamedComparatorG_fact
#print axioms Step3.step3G_fact

end Hybrid
