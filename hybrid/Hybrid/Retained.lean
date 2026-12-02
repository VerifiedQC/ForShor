import Hybrid.PhaseProvider
import Hybrid.FourierFootprint
import ApproxQFT.Proofs.Workspace
import ForShor.ShorVerification.Implementation.ModularExponentiation.Statement
import ForShor.ShorVerification.Implementation.QFT.Proofs.MacroSemantics

namespace Hybrid
open Shor ArithmeticAQFT PhaseProduct.Physical
open scoped BigOperators

/-- Subspace spanned by the admitted full ambient basis assignments. -/
noncomputable def retainedCode (P : Model.ModelBasis → Prop) : Submodule ℂ Model.State :=
  Submodule.span ℂ { ψ | ∃ b, P b ∧ ψ = Model.ket b }

private theorem ket_in (P : Model.ModelBasis → Prop) (b : Model.ModelBasis) (h : P b) :
    Model.ket b ∈ retainedCode P :=
  Submodule.subset_span ⟨b,h,rfl⟩

def Preserves (F : Model.State →L[ℂ] Model.State) (P : Model.ModelBasis → Prop) : Prop :=
  retainedCode P ≤ (retainedCode P).comap F.toLinearMap

def CodeEq (F G : Model.State →L[ℂ] Model.State) (P : Model.ModelBasis → Prop) : Prop :=
  ∀ ψ ∈ retainedCode P, F ψ = G ψ

private theorem codeEq_of_ket {F G : Model.State →L[ℂ] Model.State} {P : Model.ModelBasis → Prop}
    (h : ∀ b, P b → F (Model.ket b) = G (Model.ket b)) : CodeEq F G P := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm => obtain ⟨b,hb,rfl⟩ := hm; exact h b hb
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih,ih']
  | smul _ _ _ ih => simp [ih]

private theorem preserves_of_ket {F : Model.State →L[ℂ] Model.State} {P : Model.ModelBasis → Prop}
    (h : ∀ b, P b → F (Model.ket b) ∈ retainedCode P) : Preserves F P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

/-- The code depends only on bits outside the mutable register set. -/
def OutsideStable (wires : List Nat) (P : Model.ModelBasis → Prop) : Prop :=
  ∀ b u : Model.ModelBasis, P b → (∀ q, q ∉ wires → u q = b q) → P u

private theorem outside_sub {wires sub : List Nat} {P : Model.ModelBasis → Prop}
    (h : OutsideStable wires P) (s : sub ⊆ wires) : OutsideStable sub P :=
  fun b u hb hu => h b u hb (fun q hq => hu q (fun hm => hq (s hm)))

private theorem matrix_preserves (r : Reg) (P : Model.ModelBasis → Prop)
    (h : OutsideStable r.qubits P) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode P) :
    Model.liftMap (Model.blockVec r M) ψ ∈ retainedCode P := by
  suffices hsub : retainedCode P ≤ (retainedCode P).comap (Model.liftMap (Model.blockVec r M)) from hsub hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change Model.liftMap _ (Model.ket b) ∈ retainedCode P
  rw [Model.liftMap_ket,Model.blockVec_eq]
  apply (retainedCode P).sum_mem
  intro y _
  apply (retainedCode P).smul_mem
  apply ket_in
  apply h b _ hb
  intro q hq
  simp [Model.mWriteNat,hq]

private theorem qft_high_preserves (r : ExtReg) (P : Model.ModelBasis → Prop)
    (h : OutsideStable r.active.qubits P) (adj : Bool) :
    Preserves (evalHighCLM (if adj then (Gate.QFT r).adj else Gate.QFT r)) P := by
  intro ψ hψ
  cases adj
  · exact matrix_preserves r.active P h (Model.qftMatrix r.width) hψ
  · exact matrix_preserves r.active P h (star (Model.qftMatrix r.width)) hψ

theorem retainedCT_forward (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (r : ExtReg) (ψ : Model.State) :
    evalLowCLM (scaledCT middle 1 r.active) ψ = evalHighCLM (Gate.QFT r) ψ := by
  have h : (evalLowCLM (scaledCT middle 1 r.active)).toLinearMap =
      (evalHighCLM (Gate.QFT r)).toLinearMap := by
    apply Model.lift_ext
    intro b
    rw [ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_coe,
      evalLowCLM_apply,evalHighCLM_apply]
    have hct := scaledCT_basis Model.qs middle (fun _ => True) hm 1 (by decide)
      r.active (fun _ _ _ _ _ _ => trivial) b trivial
    change LowerGateClass.evalL (qs := Model.qs) (scaledCT middle 1 r.active) (Model.qs.ket b) =
      Model.qs.eval (Gate.QFT r) (Model.qs.ket b)
    rw [hct,one_mul,QFTSemantics.eval_QFT_ket]
    unfold fourierKet
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    simp [qftPhase_eq_turnPhase,ASize,ExtReg.width,ExtReg.toNat]
  exact congrArg (fun F : Model.State →ₗ[ℂ] Model.State => F ψ) h

theorem retainedCT_inverse (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (r : ExtReg) (ψ : Model.State) :
    evalLowCLM (scaledCT middle 1 r.active).adj ψ = evalHighCLM (Gate.QFT r).adj ψ := by
  calc
    _ = evalHighCLM (Gate.QFT r).adj (evalHighCLM (Gate.QFT r)
        (evalLowCLM (scaledCT middle 1 r.active).adj ψ)) := (evalHigh_adj_left ..).symm
    _ = evalHighCLM (Gate.QFT r).adj (evalLowCLM (scaledCT middle 1 r.active)
        (evalLowCLM (scaledCT middle 1 r.active).adj ψ)) := by rw [retainedCT_forward _ hm]
    _ = _ := by rw [evalLow_adj_right]

private theorem ct_preserves (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (r : ExtReg) {P : Model.ModelBasis → Prop} (h : OutsideStable r.active.qubits P)
    (adj : Bool) :
    Preserves (evalLowCLM (if adj then (scaledCT middle 1 r.active).adj else scaledCT middle 1 r.active)) P := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode P
  cases adj
  · simpa only [Bool.false_eq_true,ite_false,retainedCT_forward middle hm,Submodule.mem_comap,ContinuousLinearMap.coe_coe]
      using qft_high_preserves r P h false hψ
  · simpa only [ite_true,retainedCT_inverse middle hm,Submodule.mem_comap,ContinuousLinearMap.coe_coe]
      using qft_high_preserves r P h true hψ

/-- A named supplied arithmetic phase occurrence with root authority on
exactly its two operand views and optional enable. -/
structure RetainedPhase (id : String) (x z : Reg) (ctrl : Option Nat) (φ : Angle) where
  provider : PhaseProvider ⟨id,x.qubits,z.qubits,ctrl,φ⟩
  root : provider.authority = (⟨id,x.qubits,z.qubits,ctrl,φ⟩ : PhaseSite).rootAuthority

namespace RetainedPhase
variable {id : String} {x z : Reg} {ctrl : Option Nat} {φ : Angle}

def circuit (p : RetainedPhase id x z ctrl φ) : LowGate := p.provider.circuit

theorem noClean (p : RetainedPhase id x z ctrl φ) : p.provider.NoClean := by
  rw [PhaseProvider.NoClean,p.root]
  exact PhaseSite.root_noClean _

theorem footprint (p : RetainedPhase id x z ctrl φ) :
    ∀ q ∈ p.circuit.usedQubits, q ∈ x.qubits ++ z.qubits ∨ q ∈ ctrl := by
  intro q hq
  let site : PhaseSite := ⟨id,x.qubits,z.qubits,ctrl,φ⟩
  have had := PhaseSite.root_admitted p.provider.apart
  have hq' := p.provider.admitted_support site.rootSupply (by rw [p.root]; exact had) q hq
  simpa [site,PhaseSite.rootSupply] using hq'

private theorem pi_phase (φ : Angle) (x z : Nat) :
    PhaseProduct.phase 1 (φ * x * z) =
      Complex.exp (((Angle.toReal φ : ℝ) : ℂ) * Complex.I * ((x : ℂ) * (z : ℂ))) := by
  unfold PhaseProduct.phase Angle.toReal
  congr 1
  push_cast
  ring

theorem macro_ket (p : RetainedPhase id x z none φ) (ws : Gate.PhaseProdWorkspace x z)
    (b : Model.ModelBasis) (hb : ws.Clean b) :
    evalLowCLM p.circuit (Model.ket b) = evalHighCLM (Gate.PhaseProdUsing φ x z ws) (Model.ket b) := by
  change evalLowCLM p.provider.circuit (Model.ket b) = _
  have high := GateSemanticsFacts.eval_PhaseProdUsing_ket Model.qs φ x z ws b hb
  change Model.qs.eval (Gate.PhaseProdUsing φ x z ws) (Model.ket b) = _ at high
  rw [p.provider.eval_ket_of_noClean p.noClean b,evalHighCLM_apply,high]
  change (PhaseProduct.phase 1 (φ * 1 * KMY.value x.qubits (physicalBits b) *
    KMY.value z.qubits (physicalBits b))) • Model.ket b = _
  rw [value_register,value_register,mul_one,pi_phase]
  rfl

theorem controlled_macro_ket {c : Nat} (p : RetainedPhase id x z (some c) φ)
    (ws : Gate.PhaseProdWorkspace x z) (b : Model.ModelBasis) (hb : ws.Clean b) :
    evalLowCLM p.circuit (Model.ket b) =
      evalHighCLM (Gate.CPhaseProdUsing c φ x z ws) (Model.ket b) := by
  change evalLowCLM p.provider.circuit (Model.ket b) = _
  have high := GateSemanticsFacts.eval_CPhaseProdUsing_ket Model.qs c φ x z ws b hb
  change Model.qs.eval (Gate.CPhaseProdUsing c φ x z ws) (Model.ket b) = _ at high
  rw [p.provider.eval_ket_of_noClean p.noClean b,evalHighCLM_apply,high]
  change (PhaseProduct.phase 1 (φ * enableBit (some c) (physicalBits b) *
    KMY.value x.qubits (physicalBits b) * KMY.value z.qubits (physicalBits b))) • Model.ket b = _
  rw [value_register,value_register]
  by_cases hc : b c
  · simp [enableBit, bitVal, physicalBits, StreamedComparator.ForShor.bits, hc, pi_phase]
  · simp [enableBit, bitVal, physicalBits, StreamedComparator.ForShor.bits, hc, PhaseProduct.phase]

theorem macro_state (p : RetainedPhase id x z none φ) (ws : Gate.PhaseProdWorkspace x z) :
    CodeEq (evalLowCLM p.circuit) (evalHighCLM (Gate.PhaseProdUsing φ x z ws)) ws.Clean :=
  codeEq_of_ket (p.macro_ket ws)

theorem controlled_macro_state {c : Nat} (p : RetainedPhase id x z (some c) φ)
    (ws : Gate.PhaseProdWorkspace x z) :
    CodeEq (evalLowCLM p.circuit) (evalHighCLM (Gate.CPhaseProdUsing c φ x z ws)) ws.Clean :=
  codeEq_of_ket (p.controlled_macro_ket ws)

theorem preserves (p : RetainedPhase id x z ctrl φ) (P : Model.ModelBasis → Prop) :
    Preserves (evalLowCLM p.circuit) P := by
  apply preserves_of_ket
  intro b hb
  change evalLowCLM p.provider.circuit _ ∈ _
  rw [p.provider.eval_ket_of_noClean p.noClean]
  exact (retainedCode P).smul_mem _ (ket_in P b hb)

theorem adj_preserves (p : RetainedPhase id x z ctrl φ) (P : Model.ModelBasis → Prop) :
    Preserves (evalLowCLM p.circuit.adj) P := by
  apply preserves_of_ket
  intro b hb
  let θ := PhaseProduct.phase 1 ((⟨id,x.qubits,z.qubits,ctrl,φ⟩ : PhaseSite).exponent (physicalBits b))
  have hz : θ ≠ 0 := Complex.exp_ne_zero _
  have he := evalLow_adj_left p.circuit (Model.ket b)
  change evalLowCLM p.provider.circuit.adj (evalLowCLM p.provider.circuit (Model.ket b)) = _ at he
  rw [p.provider.eval_ket_of_noClean p.noClean,map_smul] at he
  change θ • evalLowCLM p.circuit.adj (Model.ket b) = _ at he
  have h := congrArg (fun ψ : Model.State => θ⁻¹ • ψ) he
  rw [smul_smul,inv_mul_cancel₀ hz,one_smul] at h
  rw [h]
  exact (retainedCode P).smul_mem _ (ket_in P b hb)

end RetainedPhase

#print axioms retainedCT_forward
#print axioms retainedCT_inverse
#print axioms RetainedPhase.macro_state
#print axioms RetainedPhase.controlled_macro_state
#print axioms RetainedPhase.adj_preserves


private theorem eval_low_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h) ψ = evalLowCLM h (evalLowCLM g ψ) := rfl

private theorem eval_low_adj_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h).adj ψ = evalLowCLM g.adj (evalLowCLM h.adj ψ) := rfl

private theorem eval_high_seq (g h : Shor.Gate) (ψ : Model.State) :
    evalHighCLM (g ;; h) ψ = evalHighCLM h (evalHighCLM g ψ) := rfl

private theorem eval_low_adj_adj (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj.adj ψ = evalLowCLM g ψ := rfl

private theorem eval_low_id (ψ : Model.State) : evalLowCLM .id ψ = ψ := rfl

def retainedHadamards (qs : List Nat) : LowGate :=
  qs.foldl (fun acc q => LowGate.H q ;; acc) .id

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
    rw [eval_low_seq,eval_high_seq]
    exact h (evalLowCLM (.H q) ψ)

private theorem hadamards_exact (r : Reg) (ψ : Model.State) :
    evalLowCLM (retainedHadamards r.qubits) ψ = evalHighCLM (H_reg r) ψ :=
  hadamards_aux _ _ _ (fun _ => rfl) ψ

private theorem hadamard_preserves (q : Nat) (adj : Bool)
    {P : Model.ModelBasis → Prop} (h : OutsideStable (qubitReg q).qubits P) :
    Preserves (evalLowCLM (if adj then (LowGate.H q).adj else .H q)) P := by
  intro ψ hψ
  cases adj
  · exact matrix_preserves (qubitReg q) P h Model.hadamardMatrix hψ
  · exact matrix_preserves (qubitReg q) P h (star Model.hadamardMatrix) hψ

private theorem hadamards_preserves_aux (qs : List Nat) (acc : LowGate) (adj : Bool)
    {P : Model.ModelBasis → Prop} (hs : OutsideStable qs P)
    (ha : Preserves (evalLowCLM (if adj then acc.adj else acc)) P) :
    Preserves (evalLowCLM (if adj then
      (qs.foldl (fun l q => LowGate.H q ;; l) acc).adj
      else qs.foldl (fun l q => LowGate.H q ;; l) acc)) P := by
  induction qs generalizing acc with
  | nil => exact ha
  | cons q qs ih =>
    simp only [List.foldl_cons]
    apply ih (LowGate.H q ;; acc) (outside_sub hs (fun _ hq => List.mem_cons_of_mem _ hq))
    have hq : (qubitReg q).qubits ⊆ q::qs := by
      intro k hk
      have he : k = q := List.mem_singleton.mp hk
      simp [he]
    have hh := hadamard_preserves q adj (outside_sub hs hq)
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode P
    cases adj
    · exact ha (hh hψ)
    · exact hh (ha hψ)

theorem hadamards_preserves (qs : List Nat) (adj : Bool)
    {P : Model.ModelBasis → Prop} (hs : OutsideStable qs P) :
    Preserves (evalLowCLM (if adj then (retainedHadamards qs).adj else retainedHadamards qs)) P := by
  apply hadamards_preserves_aux qs .id adj hs
  intro ψ hψ
  cases adj <;> exact hψ

private theorem hadamards_support_aux (qs : List Nat) (acc : LowGate) (S : Finset Nat)
    (hq : qs.toFinset ⊆ S) (ha : acc.usedQubits ⊆ S) :
    (qs.foldl (fun l q => LowGate.H q ;; l) acc).usedQubits ⊆ S := by
  induction qs generalizing acc with
  | nil => exact ha
  | cons q qs ih =>
    apply ih _ (fun a ha => hq (by simp [List.mem_toFinset.mp ha]))
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hq (by simp))) ha

theorem hadamards_support (qs : List Nat) :
    (retainedHadamards qs).usedQubits ⊆ qs.toFinset :=
  hadamards_support_aux qs .id qs.toFinset (fun _ h => h) (by simp [LowGate.usedQubits])

theorem workspace_outside {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    OutsideStable z.qubits ws.Clean := by
  intro b u h hu
  refine ⟨?_,?_⟩
  · apply FreshZero.of_eq_on_bits (ws.xExt.newBits 1) b u _ h.1
    intro q hq
    exact hu q (fun hz => ws.xReserve_not_z (List.mem_of_mem_take hq) hz)
  · apply FreshZero.of_eq_on_bits (ws.zExt.newBits 1) b u _ h.2
    intro q hq
    exact hu q (fun hz => ws.z_reserve_disjoint hz (List.mem_of_mem_take hq))

/-- Translation from the original clean-code presentation to explicit zero reserve bits. -/
theorem workspace_code {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    retainedCode ws.Clean = cleanReserveCode Model.qs
      ((ws.xExt.newBits 1).qubits ++ (ws.zExt.newBits 1).qubits) := by
  unfold retainedCode cleanReserveCode
  congr 1
  ext ψ
  constructor <;> rintro ⟨b,h,rfl⟩ <;> refine ⟨b,?_,rfl⟩
  · intro q hq
    rcases List.mem_append.mp hq with hx | hz
    · exact (read_zero_iff (ws.xExt.newBits 1).qubits b).mp h.1 q hx
    · exact (read_zero_iff (ws.zExt.newBits 1).qubits b).mp h.2 q hz
  · exact ⟨(read_zero_iff (ws.xExt.newBits 1).qubits b).mpr
      (fun q hq => h q (List.mem_append_left _ hq)),
      (read_zero_iff (ws.zExt.newBits 1).qubits b).mpr
      (fun q hq => h q (List.mem_append_right _ hq))⟩

def step1Coefficient (c N : Nat) : Angle :=
  (2 * (((c+N-1)%N : Nat) : ℚ)) / (N : ℚ)

def step2Coefficient (N : Nat) (data work : ExtReg) : Angle :=
  (2 * (N : ℚ)) / (2 : ℚ) ^ (regSize work.active + regSize (data.grow 1).active)

def step5Coefficient (k5 N : Nat) : Angle :=
  (2 * ((k5%N : Nat) : ℚ)) / (N : ℚ)

def retainedLoad {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (middle : Middle) (p : RetainedPhase id x z (some ctrl) φ) : LowGate :=
  retainedHadamards z.qubits ;; p.circuit ;; (scaledCT middle 1 z).adj

theorem retainedLoad_eval {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (p : RetainedPhase id x z (some ctrl) φ) (ws : Gate.PhaseProdWorkspace x z)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode ws.Clean) :
    evalLowCLM (retainedLoad middle p) ψ =
      evalHighCLM (H_reg z ;; Gate.CPhaseProdUsing ctrl φ x z ws ;; IQFT ws.zExt) ψ := by
  have hh := hadamards_preserves z.qubits false (workspace_outside ws) hψ
  change evalLowCLM (retainedHadamards z.qubits) ψ ∈ retainedCode ws.Clean at hh
  simp only [retainedLoad,eval_low_seq,eval_high_seq,IQFT]
  have hct := retainedCT_inverse middle hm ws.zExt
  change ∀ ψ, evalLowCLM (scaledCT middle 1 z).adj ψ = evalHighCLM (Gate.QFT ws.zExt).adj ψ at hct
  rw [hct, p.controlled_macro_state ws _ hh, hadamards_exact]

theorem retainedLoad_preserves {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    {P : Model.ModelBasis → Prop} (h : OutsideStable z.qubits P)
    (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (p : RetainedPhase id x z (some ctrl) φ) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (retainedLoad middle p).adj else retainedLoad middle p)) P := by
  intro ψ hψ
  have hq := ct_preserves middle hm (ExtReg.ofReg z) h
  have hd := hadamards_preserves z.qubits
  change evalLowCLM _ ψ ∈ retainedCode P
  cases adj
  · simp only [Bool.false_eq_true,ite_false,retainedLoad,eval_low_seq]
    exact hq true (p.preserves P (hd false h hψ))
  · simp only [ite_true,retainedLoad,eval_low_adj_seq,eval_low_adj_adj]
    exact hd true h (p.adj_preserves P (hq false hψ))

private theorem root_footprint {id : String} {x z : Reg} {c : Nat} {φ : Angle}
    (p : RetainedPhase id x z (some c) φ) :
    p.circuit.usedQubits ⊆ (x.qubits.toFinset ∪ z.qubits.toFinset) ∪ {c} := by
  intro q hq
  have h := p.footprint q hq
  simpa [eq_comm,or_comm,or_left_comm,or_assoc] using h

theorem retainedLoad_support {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle}
    (middle : Middle) (hm : MiddleFootprint middle)
    (p : RetainedPhase id x z (some ctrl) φ) :
    (retainedLoad middle p).usedQubits ⊆ (x.qubits.toFinset ∪ z.qubits.toFinset) ∪ {ctrl} := by
  simp only [retainedLoad,LowGate.usedQubits]
  repeat' apply Finset.union_subset
  · exact (hadamards_support _).trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  · exact root_footprint p
  · exact (scaledCT_support middle hm 1 _).trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

def retainedStep1 (middle : Middle) (c N ctrl : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N)) : LowGate :=
  retainedLoad middle p

def retainedStep2 (middle : Middle) (N : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work)) : LowGate :=
  scaledCT middle 1 (data.grow 1).active ;; p.circuit ;; (scaledCT middle 1 (data.grow 1).active).adj

def retainedStep5 (middle : Middle) (k5 N ctrl : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N)) : LowGate :=
  (retainedLoad middle p).adj

theorem retainedStep1_eval (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (c N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N))
    (ψ : Model.State) (hψ : ψ ∈ retainedCode hw.step1Workspace.Clean) :
    evalLowCLM (retainedStep1 middle c N ctrl data work hw p) ψ =
      evalHighCLM (step1 c N ctrl data work hw) ψ :=
  retainedLoad_eval middle hm p _ ψ hψ

theorem retainedStep2_eval (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (N : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work))
    (ψ : Model.State) (hψ : ψ ∈ retainedCode hw.step2Workspace.Clean) :
    evalLowCLM (retainedStep2 middle N data work hw p) ψ =
      evalHighCLM (step2 N data work hw) ψ := by
  let r := hw.step2Workspace.zExt
  have hct := retainedCT_forward middle hm r
  have hi := retainedCT_inverse middle hm r
  change ∀ ψ, evalLowCLM (scaledCT middle 1 (data.grow 1).active) ψ = evalHighCLM (Gate.QFT r) ψ at hct
  change ∀ ψ, evalLowCLM (scaledCT middle 1 (data.grow 1).active).adj ψ = evalHighCLM (Gate.QFT r).adj ψ at hi
  have hc := ct_preserves middle hm r (workspace_outside hw.step2Workspace) false hψ
  change evalLowCLM (scaledCT middle 1 (data.grow 1).active) ψ ∈ retainedCode hw.step2Workspace.Clean at hc
  simp only [retainedStep2,step2,IQFT,eval_low_seq,eval_high_seq]
  rw [hi,p.macro_state hw.step2Workspace _ hc,hct]
  rfl

theorem retainedStep5_eval (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (k5 N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N))
    (ψ : Model.State) (hψ : ψ ∈ retainedCode hw.step5Workspace.Clean) :
    evalLowCLM (retainedStep5 middle k5 N ctrl data work hw p) ψ =
      evalHighCLM (step5 k5 N ctrl data work hw) ψ := by
  let U := H_reg work.active ;;
    Gate.CPhaseProdUsing ctrl (step5Coefficient k5 N) (data.grow 1).active work.active hw.step5Workspace ;;
    IQFT hw.step5Workspace.zExt
  let L := retainedLoad middle p
  have hc := retainedLoad_preserves (workspace_outside hw.step5Workspace) middle hm p true hψ
  change evalLowCLM L.adj ψ ∈ retainedCode hw.step5Workspace.Clean at hc
  have he : evalLowCLM L (evalLowCLM L.adj ψ) = evalHighCLM U (evalLowCLM L.adj ψ) :=
    retainedLoad_eval middle hm p _ _ hc
  change evalLowCLM L.adj ψ = evalHighCLM U.adj ψ
  calc
    _ = evalHighCLM U.adj (evalHighCLM U (evalLowCLM L.adj ψ)) :=
      (evalHigh_adj_left U _).symm
    _ = evalHighCLM U.adj (evalLowCLM L (evalLowCLM L.adj ψ)) := by rw [he]
    _ = _ := by rw [evalLow_adj_right]

theorem retainedStep2_preserves (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (N : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work))
    {P : Model.ModelBasis → Prop} (h : OutsideStable (data.grow 1).active.qubits P) :
    Preserves (evalLowCLM (retainedStep2 middle N data work hw p)) P := by
  intro ψ hψ
  have hc := ct_preserves middle hm (ExtReg.ofReg (data.grow 1).active) h
  change evalLowCLM _ ψ ∈ retainedCode P
  simp only [retainedStep2,eval_low_seq]
  exact hc true (p.preserves P (hc false hψ))

theorem retainedStep2_support (middle : Middle) (hm : MiddleFootprint middle)
    (N : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work)) :
    (retainedStep2 middle N data work hw p).usedQubits ⊆
      work.active.qubits.toFinset ∪ (data.grow 1).active.qubits.toFinset := by
  simp only [retainedStep2,LowGate.usedQubits]
  repeat' apply Finset.union_subset
  · exact (scaledCT_support middle hm 1 _).trans Finset.subset_union_right
  · intro q hq
    have hh := p.footprint q hq
    simpa using hh
  · exact (scaledCT_support middle hm 1 _).trans Finset.subset_union_right

#print axioms retainedLoad_eval
#print axioms retainedLoad_preserves
#print axioms retainedLoad_support
#print axioms retainedStep1_eval
#print axioms retainedStep2_eval
#print axioms retainedStep5_eval
#print axioms retainedStep2_support
#print axioms retainedStep2_preserves
#print axioms workspace_code


theorem retainedStep1_support (middle : Middle) (hm : MiddleFootprint middle)
    (c N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N)) :
    (retainedStep1 middle c N ctrl data work hw p).usedQubits ⊆
      (data.active.qubits.toFinset ∪ work.active.qubits.toFinset) ∪ {ctrl} :=
  retainedLoad_support middle hm p

theorem retainedStep5_support (middle : Middle) (hm : MiddleFootprint middle)
    (k5 N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N)) :
    (retainedStep5 middle k5 N ctrl data work hw p).usedQubits ⊆
      ((data.grow 1).active.qubits.toFinset ∪ work.active.qubits.toFinset) ∪ {ctrl} :=
  retainedLoad_support middle hm p

theorem retainedStep1_preserves (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (c N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N))
    {P : Model.ModelBasis → Prop} (h : OutsideStable work.active.qubits P) :
    Preserves (evalLowCLM (retainedStep1 middle c N ctrl data work hw p)) P :=
  retainedLoad_preserves h middle hm p false

theorem retainedStep5_preserves (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (k5 N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N))
    {P : Model.ModelBasis → Prop} (h : OutsideStable work.active.qubits P) :
    Preserves (evalLowCLM (retainedStep5 middle k5 N ctrl data work hw p)) P :=
  retainedLoad_preserves h middle hm p true

/-- Individual spectator assignments, including nonzero and entangled
reference labels, stay in their exact sector on the full ambient state. -/
theorem outside_sector (wires : List Nat) (reference : Model.ModelBasis) :
    OutsideStable wires (fun b => ∀ q, q ∉ wires → b q = reference q) :=
  fun _ _ hb hu q hq => (hu q hq).trans (hb q hq)

theorem outside_zeros {wires reserve : List Nat} (h : wires.Disjoint reserve) :
    OutsideStable wires (fun b => ∀ q ∈ reserve, b q = false) :=
  fun _ _ hb hu q hq => (hu q (fun hmem => h hmem hq)).trans (hb q hq)

theorem retained_zero_code (reserve : List Nat) :
    retainedCode (fun b => ∀ q ∈ reserve, b q = false) = cleanReserveCode Model.qs reserve :=
  rfl

#print axioms retainedStep1_support
#print axioms retainedStep1_preserves
#print axioms retainedStep5_support
#print axioms retainedStep5_preserves
#print axioms outside_sector
#print axioms outside_zeros

end Hybrid
