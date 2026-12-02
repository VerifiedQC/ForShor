import Hybrid.ConstantPhase
import Hybrid.QuantumSandwich
import Hybrid.StreamArithmetic
import ForShor.ShorVerification.Implementation.ModularExponentiation.Statement

namespace Hybrid.Step3

open Shor ArithmeticAQFT

structure Layout (data : Reg) (helper flag : Nat) : Prop where
  helperOutside : helper ∉ data.qubits
  flagOutside : flag ∉ data.qubits
  distinct : helper ≠ flag

private theorem helperDisjoint {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) :
    Shor.Disjoint data (qubitReg helper) := by
  intro q hq h
  have hq' : q = helper := by simpa [qubitReg, Reg.singleton] using h
  exact layout.helperOutside (hq' ▸ hq)

def wide {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) : Reg :=
  Reg.append data (qubitReg helper) (helperDisjoint layout)

theorem flag_outside_wide {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) :
    flag ∉ (wide layout).qubits := by
  simp [wide, Reg.append, qubitReg, Reg.singleton, layout.flagOutside, layout.distinct.symm]

theorem wide_asize {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) :
    ASize (wide layout) = 2 * ASize data := by
  simp [ASize, regSize, Reg.width, wide, Reg.append, qubitReg, Reg.singleton, pow_succ,
    Nat.mul_comm]

def addBasis (r : Reg) (c : ℤ) (b : Model.ModelBasis) : Model.ModelBasis :=
  RegEncoding.writeNat r (translatedLabel r (RegEncoding.toNat r b : ℤ) c) b

def flagBasis (data : Reg) (flag N : Nat) (b : Model.ModelBasis) : Model.ModelBasis :=
  Function.update b flag (xor (b flag) (decide (N ≤ RegEncoding.toNat data b)))

def step3Basis (data : Reg) (flag N : Nat) (b : Model.ModelBasis) : Model.ModelBasis :=
  let after := flagBasis data flag N b
  addBasis data (if after flag then -(N : ℤ) else 0) after

def comparison (middle : Middle) {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) : LowGate :=
  let A := constantTranslation middle (wide layout) (-(N : ℤ))
  let C := LowGate.CNOT helper flag
  (C ;; computeCopyUncompute A C) ;; .X flag

def step3 (middle : Middle) {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) : LowGate :=
  comparison middle layout N ;;
    scaledTranslation middle (-(N : ℤ)) (qubitReg flag) data

private theorem read_update {r : Reg} {q : Nat} (h : q ∉ r.qubits)
    (b : Model.ModelBasis) (v : Bool) :
    RegEncoding.toNat r (Function.update b q v) = RegEncoding.toNat r b := by
  change Model.toNatList r.qubits (Function.update b q v) = Model.toNatList r.qubits b
  apply Model.toNatList_congr
  intro i hi
  have hne : i ≠ q := by
    intro he
    subst i
    exact h hi
  exact Function.update_of_ne hne _ _

private theorem add_update {r : Reg} {q : Nat} (hq : q ∉ r.qubits)
    (c : ℤ) (b : Model.ModelBasis) (v : Bool) :
    addBasis r c (Function.update b q v) = Function.update (addBasis r c b) q v := by
  unfold addBasis
  rw [read_update hq]
  repeat rw [Model.writeNat_eq]
  funext i
  by_cases he : i = q
  · subst i
    simp [Model.mWriteNat, hq]
  · simp [Model.mWriteNat, he]

private theorem cnot_update {h f : Nat} (hd : h ≠ f) (b : Model.ModelBasis) :
    cnotBasis h f b = Function.update b f (xor (b f) (b h)) := by
  rw [Model.cnotBasis_eq]
  cases hh : b h <;> cases hf : b f <;> simp [hd, hh, hf, Function.update_eq_self]

private theorem single_read (q : Nat) (b : Model.ModelBasis) :
    RegEncoding.toNat (qubitReg q) b = if b q then 1 else 0 := by
  change Model.toNatList [q] b = _
  cases hb : b q <;> simp [Model.toNatList, Nat.bit, hb]

private theorem wide_read {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (b : Model.ModelBasis) :
    RegEncoding.toNat (wide layout) b =
      RegEncoding.toNat data b + if b helper then ASize data else 0 := by
  have hp : RegEncoding.toNat (wide layout) b =
      RegEncoding.toNat data b + ASize data * RegEncoding.toNat (qubitReg helper) b :=
    RegEncoding.toNat_append data (qubitReg helper) (helperDisjoint layout) b
  rw [hp, single_read]
  cases hb : b helper <;> simp [hb]

private theorem add_helper {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) (b : Model.ModelBasis) :
    addBasis (wide layout) (-(N : ℤ)) b helper =
      decide ((ASize data : ℤ) ≤
        ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
          (N : ℤ)) % (2 * (ASize data : ℤ))) := by
  let W := wide layout
  let P := addBasis W (-(N : ℤ)) b
  have hp : RegEncoding.toNat W P =
      translatedLabel W (RegEncoding.toNat W b : ℤ) (-(N : ℤ)) := by
    unfold P addBasis
    exact RegEncoding.toNat_writeNat_of_lt _ _ _ (translatedLabel_lt ..)
  have hz := wide_read layout P
  have hl := RegEncoding.toNat_lt_ASize data P
  have hp' : (RegEncoding.toNat W P : ℤ) =
      ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
        (N : ℤ)) % (2 * (ASize data : ℤ)) := by
    rw [hp, translatedLabel]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast (show 0 < ASize W by simp [ASize]).ne'))]
    change ((RegEncoding.toNat (wide layout) b : ℤ) + -(N : ℤ)) % _ = _
    rw [wide_read, wide_asize]
    cases hh : b helper <;> push_cast <;> simp [hh, sub_eq_add_neg]
  change P helper = _
  rw [← hp']
  have he : ((ASize data : ℤ) ≤ (RegEncoding.toNat W P : ℤ)) ↔ P helper = true := by
    change ((ASize data : ℤ) ≤ (RegEncoding.toNat (wide layout) P : ℤ)) ↔ _
    rw [hz]
    cases hh : P helper <;> simp [hh] <;> omega
  cases hq : P helper <;> simp [hq] at he ⊢ <;> simp [he]

set_option maxHeartbeats 1500000 in
theorem comparison_basis
    (middle : Middle) (code : Model.ModelBasis → Prop) (hmiddle : MiddleExact Model.qs code middle)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (comparison middle layout N) (Model.qs.ket b) =
      Model.qs.ket (flagBasis data flag N b) := by
  let A := constantTranslation middle (wide layout) (-(N : ℤ))
  let P := addBasis (wide layout) (-(N : ℤ))
  let C := fun b : Model.ModelBasis => cnotBasis helper flag b
  let o := Function.update b flag (xor (xor (b flag) (b helper)) (P b helper))
  have hcopy (s : Model.ModelBasis) :
      LowerGateClass.evalL (qs := Model.qs) (.CNOT helper flag) (Model.qs.ket s) = Model.qs.ket (C s) :=
    LowerGateClass.evalL_CNOT_ket (qs := Model.qs) helper flag s
  have hC : code (C b) := by
    change code (cnotBasis helper flag b)
    rw [cnot_update layout.distinct]
    exact flagStable _ _ hb
  have hO : code o := flagStable _ _ hb
  have hCov : C (P (C b)) = P o := by
    change cnotBasis helper flag (addBasis (wide layout) (-(N : ℤ)) (cnotBasis helper flag b)) =
      addBasis (wide layout) (-(N : ℤ)) o
    simp only [cnot_update layout.distinct, add_update (flag_outside_wide layout),
      Function.update_self, Function.update_of_ne layout.distinct, Function.update_idem, o, P]
  have hSand := doubleCopy_basis Model.qs (.CNOT helper flag) A C P b o hcopy
    (constantTranslation_basis middle code hmiddle (wide layout) stable _ _ hC)
    (constantTranslation_basis middle code hmiddle (wide layout) stable _ _ hO) hCov
  unfold comparison
  rw [LowerGateClass.evalL_seq, hSand, LowerGateClass.evalL_X_ket]
  change Model.qs.ket (Model.xBasis flag o) = _
  rw [Model.xBasis_eq]
  congr 1
  unfold flagBasis o
  simp only [Function.update_self, Function.update_idem]
  have hm : 0 < (ASize data : ℤ) := by
    exact_mod_cast (show 0 < ASize data by simp [ASize])
  have hd : (0 : ℤ) ≤ (RegEncoding.toNat data b : ℤ) ∧
      (RegEncoding.toNat data b : ℤ) < ASize data := by
    exact ⟨by positivity, by exact_mod_cast RegEncoding.toNat_lt_ASize data b⟩
  have hn : (0 : ℤ) ≤ (N : ℤ) ∧ (N : ℤ) < ASize data := ⟨by positivity, by exact_mod_cast hN⟩
  have hHelper := add_helper layout N b
  change P b helper = _ at hHelper
  rw [hHelper]
  congr 1
  let p := xor (xor (b flag) (b helper))
    (decide ((ASize data : ℤ) ≤
      ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
        (N : ℤ)) % (2 * (ASize data : ℤ))))
  let q := xor (b flag) (decide (N ≤ RegEncoding.toNat data b))
  change (!p) = q
  have hneq : (!decide (p = q)) = true := by
    simpa only [Int.ofNat_le, p, q] using StreamArithmetic.step3_flag hm hd hn (b flag) (b helper)
  cases hp : p <;> cases hq : q <;> simp [hp, hq] at hneq ⊢

theorem step3_basis
    (middle : Middle) (code : Model.ModelBasis → Prop) (hmiddle : MiddleExact Model.qs code middle)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3 middle layout N) (Model.qs.ket b) =
      Model.qs.ket (step3Basis data flag N b) := by
  have hdis : Shor.Disjoint (qubitReg flag) data := by
    intro q hq h
    have he : q = flag := by simpa [qubitReg, Reg.singleton] using hq
    exact layout.flagOutside (he ▸ h)
  have dstable : WriteStable data code := by
    intro r hr n s hn hs
    exact stable r (fun q hq => List.mem_append_left _ (hr hq)) n s hn hs
  have hflag : code (flagBasis data flag N b) := flagStable _ _ hb
  unfold step3 step3Basis
  rw [LowerGateClass.evalL_seq, comparison_basis middle code hmiddle layout N hN stable flagStable b hb,
    scaledTranslation_basis Model.qs middle code hmiddle _ _ _ hdis dstable _ hflag]
  unfold addBasis
  rw [single_read]
  cases hb' : flagBasis data flag N b flag <;> simp [hb']

#print axioms comparison_basis
#print axioms step3_basis

theorem flagBasis_upstream {data : Reg} {flag : Nat} (hf : flag ∉ data.qubits)
    (N : Nat) (b : Model.ModelBasis) :
    flagBasis data flag N b = cmpGeConstBasis N data flag b := by
  unfold flagBasis cmpGeConstBasis
  rw [ite_eq_right hf, Model.writeNat_eq]
  change Function.update b flag (xor (b flag) (decide (N ≤ RegEncoding.toNat data b))) =
    Model.mWriteNat (qubitReg flag)
      (if b flag then if N ≤ RegEncoding.toNat data b then 0 else 1
       else if N ≤ RegEncoding.toNat data b then 1 else 0) b
  cases hb : b flag <;> by_cases hn : N ≤ Model.mToNat data b <;>
    simp [hn, Model.mWriteNat_qubitReg]

private theorem cast_sub_residue (a n m : Nat) (hm : 0 < m) :
    (((a + m - n % m) % m : Nat) : ℤ) = ((a : ℤ) - (n : ℤ)) % (m : ℤ) := by
  have hle : n % m ≤ a + m := (Nat.mod_lt n hm).le.trans (Nat.le_add_left m a)
  rw [Int.natCast_emod, Int.ofNat_sub hle, Int.natCast_add, Int.natCast_emod, Int.sub_emod_emod]
  have he : (a : ℤ) + m - n = (a : ℤ) - n + m := by ring
  rw [he]
  simp

theorem step3Basis_upstream {data : Reg} {flag : Nat} (hf : flag ∉ data.qubits)
    (N : Nat) (b : Model.ModelBasis) :
    step3Basis data flag N b = csubConstBasis N data flag (cmpGeConstBasis N data flag b) := by
  unfold step3Basis
  rw [flagBasis_upstream hf]
  let after : Model.ModelBasis := cmpGeConstBasis N data flag b
  unfold csubConstBasis addBasis
  rw [ite_eq_right hf]
  change RegEncoding.writeNat data
      (((RegEncoding.toNat data after : ℤ) + (if after flag then -(N : ℤ) else 0)) %
        (ASize data : ℤ)).toNat after =
    RegEncoding.writeNat data (if after flag then
      (RegEncoding.toNat data after + ASize data - N % ASize data) % ASize data
      else RegEncoding.toNat data after) after
  apply congrArg (fun k => RegEncoding.writeNat data k after)
  cases hh : after flag
  · have hl := RegEncoding.toNat_lt_ASize data after
    simp only [Bool.false_eq_true, ite_false, add_zero]
    have he : (RegEncoding.toNat data after : ℤ) % ASize data =
        (RegEncoding.toNat data after : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hl)
    rw [he, Int.toNat_natCast]
  · have hm : 0 < ASize data := by simp [ASize]
    simp only [ite_true]
    rw [← sub_eq_add_neg, ← cast_sub_residue _ _ _ hm, Int.toNat_natCast]

set_option maxHeartbeats 1500000 in
theorem step3_upstream_ket
    (middle : Middle) (code : Model.ModelBasis → Prop) (hmiddle : MiddleExact Model.qs code middle)
    {data work : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3 middle layout N) (Model.qs.ket b) =
      Model.qs.eval (Shor.step3 N data work flag) (Model.qs.ket b) := by
  rw [step3_basis middle code hmiddle layout N hN stable flagStable b hb,
    step3Basis_upstream layout.flagOutside]
  simp only [Shor.step3, QSemantics.eval, GateSemanticsCore.eval_seq,
    ModularArithmeticSemantics.eval_CmpGeConst_ket, ModularArithmeticSemantics.eval_CSubConst_ket]

#print axioms step3Basis_upstream
#print axioms step3_upstream_ket
/-- The observable endpoint restores every wire outside data and flag,
including the borrowed helper and the rest of the work register. -/
theorem step3Basis_frame (data : Reg) (flag N : Nat) (b : Model.ModelBasis)
    {q : Nat} (hq : q ∉ data.qubits) (hf : q ≠ flag) :
    step3Basis data flag N b q = b q := by
  unfold step3Basis addBasis
  change RegEncoding.bit q (RegEncoding.writeNat data _ (flagBasis data flag N b)) = b q
  rw [RegEncoding.bit_writeNat_out _ _ _ _ hq]
  exact Function.update_of_ne hf _ _

set_option maxHeartbeats 1500000 in
theorem step3_upstream_on_code
    (middle : Middle) (code : Model.ModelBasis → Prop) (hmiddle : MiddleExact Model.qs code middle)
    {data scratch : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    {ψ : Model.State} (hψ : ψ ∈ Submodule.span ℂ (Model.qs.ket '' {b | code b})) :
    LowerGateClass.evalL (qs := Model.qs) (step3 middle layout N) ψ =
      Model.qs.eval (Shor.step3 N data scratch flag) ψ := by
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    exact step3_upstream_ket middle code hmiddle layout N hN stable flagStable b hb
  | zero =>
    rw [GateSemanticsCore.eval_zero]
    simpa using LowerGateClass.evalL_smul (qs := Model.qs) (step3 middle layout N)
      (0 : ℂ) (0 : Model.State)
  | add v w _ _ hv hw =>
    simp only [QSemantics.eval] at hv hw ⊢
    rw [LowerGateClass.evalL_add, GateSemanticsCore.eval_add, hv, hw]
  | smul a v _ hv =>
    simp only [QSemantics.eval] at hv ⊢
    rw [LowerGateClass.evalL_smul, GateSemanticsCore.eval_smul, hv]

#print axioms step3Basis_frame
#print axioms step3_upstream_on_code
theorem step3_adj_basis
    (middle : Middle) (code : Model.ModelBasis → Prop) (hmiddle : MiddleExact Model.qs code middle)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3 middle layout N).adj
        (Model.qs.ket (step3Basis data flag N b)) = Model.qs.ket b := by
  rw [← step3_basis middle code hmiddle layout N hN stable flagStable b hb]
  exact LowerGateClass.evalL_adj_apply (qs := Model.qs) _ _

#print axioms step3_adj_basis
end Hybrid.Step3

