/-
Provenance (VE-P1 promotion). `sf_runs/VE-P1/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-W1`
at c8e64dfa8; check-final PASS, kernel-checked, axioms [propext, Classical.choice, Quot.sound]; sf-judge and
reference judge: faithful), verbatim except:
* `import Mathlib` dropped (the needed Mathlib modules come through the ForShor imports);
* the run's root-level `theorem scWindowEqIQFTOn` is `Shor.W1.scWindowEqIQFTOn_holds` here, with reference-name
  aliases `Shor.W1.Reference.ve_p1_main` / `ve_p1_global` (`packages/VE-P1/_judge/Reference.lean`);
* `#print axioms` replaced by a pinned `#guard_msgs`.
-/
import ForShor.Extensions.W1.Targets
import ForShor.ShorVerification.Implementation.Readout.Main

/-!
# Final proof of `Shor.W1.SCWindowEqIQFTOn` (VE-P1, run1)

Statements of the sketch nodes N1 .. N18 (now fully proved), built on the existing workbench objects
(`windowBits`, `windowRound`, `windowOffset`, `windowReadout`, `scLaw`, `coherentWindows`, `BlockDiagOn`,
`Unconstrained`, `ActsOff`, `CleanClosure`, `Readout.ph`, `readoutOfRecord`, `ffAngle`, ...).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain

namespace Shor.W1.WindowEq

/-! ## Auxiliary definitions -/

/-- Flip the listed qubits one after the other (basis level). -/
def flipList {B : Type*} [RegEncoding B] : List ℕ → B → B
  | [], b => b
  | q :: l, b => flipList l (Frame.flipB q b)

/-- Qubits of `R` at the positions where `t` has a 1 bit. -/
def selQ (R : Reg) (t : ℕ) : List ℕ :=
  ((List.range R.width).filter (fun k => t.testBit k)).map (Lookup.qAt R)

/-- The gate writing `t` into a register that holds `0`: `X` on the qubits of the set bits of `t`. -/
def xsReg (R : Reg) (t : ℕ) : Gate := Gate.xs (selQ R t)

/-- The window digit `d_i` of the exponent `k` of `P` bits: bits `[P - P_{i+1}, P - P_i)`. -/
def digit (A : ℕ → Reg) (i P k : ℕ) : ℕ :=
  (k / 2 ^ (P - windowOffset A (i + 1))) % 2 ^ (A i).width

/-- `V 0 d_0 ;; V 1 d_1 ;; ... ;; V (i-1) d_{i-1}` (`Gate.id` for `i = 0`). -/
def wordD (V : ℕ → ℕ → Gate) (A : ℕ → Reg) : ℕ → ℕ → ℕ → Gate
  | 0, _, _ => Gate.id
  | i + 1, P, k => wordD V A i P k ;; V i (digit A i P k)

/-- The qubits the blocks must act away from. -/
def Qlist (x : ExtReg) (A : ℕ → Reg) (M : ℕ) : List ℕ :=
  x.active.qubits ++ ((List.range M).flatMap fun i => (A i).qubits)

/-- `W` acts off `Q` and preserves the clean closure of `S`. -/
def Good (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [MeasureClass qs]
    (S : qs.Basis → Prop) (Q : List ℕ) (W : Gate) : Prop :=
  ActsOff qs W Q ∧ ∀ φ : qs.State, CleanClosure S φ → CleanClosure S (qs.eval W φ)

/-- The 13 hypotheses of `SCWindowEqIQFTOn`, in order. -/
structure WinHyps (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (M : ℕ) (A X : ℕ → Reg) (U U' : ℕ → Gate) (V : ℕ → ℕ → Gate) (x : ExtReg) (b₀ : qs.Basis)
    (S : qs.Basis → Prop) : Prop where
  hL : regSize x.active = windowOffset A M
  hw : ∀ i < M, (X i).width = (A i).width
  hX : ∀ i < M, ∀ t < (A i).width,
      Lookup.qAt (X i) t = Lookup.qAt x.active (windowOffset A M - windowOffset A i - (A i).width + t)
  hU : ∀ i < M, BlockDiagOn qs S (A i) (U i) (V i)
  hU' : ∀ i < M, BlockDiagOn qs S (X i) (U' i) (V i)
  hV : ∀ i < M, ∀ v, ActsOff qs (V i v) (Qlist x A M)
  hVpres : ∀ i < M, ∀ v φ, CleanClosure S φ → CleanClosure S (qs.eval (V i v) φ)
  hUnc : Unconstrained qs S (Qlist x A M)
  hS : S b₀
  hdisj : ∀ i < M, (A i).qubits.Disjoint x.active.qubits
  hx0 : RegEncoding.toNat x.active b₀ = 0
  hA0 : ∀ i < M, RegEncoding.toNat (A i) b₀ = 0

/-- The common vector `F o = 2^-L Σ_k ph L o k • wordD M L k |b₀⟩`. -/
noncomputable def Fvec (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (V : ℕ → ℕ → Gate) (A : ℕ → Reg) (M : ℕ) (b₀ : qs.Basis) (o : ℕ) : qs.State :=
  ((1 / 2 ^ windowOffset A M : ℂ)) •
    ∑ k ∈ Finset.range (2 ^ windowOffset A M),
      Readout.ph (windowOffset A M) o k • qs.eval (wordD V A M (windowOffset A M) k) (qs.ket b₀)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]


/-! ## Layer B: basis-level facts -/

theorem xs_eq_seqList (l : List ℕ) : Gate.xs l = Lookup.seqList (l.map Gate.X) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [Gate.xs, Lookup.seqList, ih]

theorem flipList_eq_listB {B : Type*} [RegEncoding B] (l : List ℕ) (b : B) :
    flipList l b = Lookup.listB (l.map Gate.X) b := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih => rw [flipList, List.map_cons, Lookup.listB_cons, ih]; rfl

/-- N1(a). -/
theorem flipList_bit {B : Type*} [RegEncoding B] (l : List ℕ) (hl : l.Nodup) (b : B) (p : ℕ) :
    RegEncoding.bit p (flipList l b) =
      if p ∈ l then !RegEncoding.bit p b else RegEncoding.bit p b := by
  rw [flipList_eq_listB, Lookup.bit_listB_X hl]
  by_cases h : p ∈ l <;> simp [h]

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- N1(b). -/
theorem flipList_S [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (S : qs.Basis → Prop) (Q : List ℕ) (hU : Unconstrained qs S Q) (l : List ℕ)
    (hl : ∀ q ∈ l, q ∈ Q) (b : qs.Basis) (hb : S b) : S (flipList l b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons q l ih =>
    rw [flipList]
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _
      (hU q (hl q (List.mem_cons_self ..)) b hb)

omit [LowerGateClass qs] [MeasureClass qs] in
/-- N1(c). -/
theorem eval_xs_ket [LowerGateClass qs] [MeasureClass qs] (l : List ℕ) (b : qs.Basis) :
    qs.eval (Gate.xs l) (qs.ket b) = qs.ket (flipList l b) := by
  rw [xs_eq_seqList, flipList_eq_listB]
  exact Lookup.eval_seqList_ket (S := []) (fun g hg => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    simp [Lookup.Avoids]) b

theorem selQ_eq (R : Reg) (t : ℕ) : selQ R t = Lookup.xorTargets R t := rfl

/-- N2(a). -/
theorem writeNat_zero_eq_flipList {B : Type*} [RegEncoding B] (R : Reg) (t : ℕ) (ht : t < 2 ^ R.width)
    (b : B) (hb : RegEncoding.toNat R b = 0) :
    RegEncoding.writeNat R t b = flipList (selQ R t) b := by
  rw [flipList_eq_listB, selQ_eq]
  have := Lookup.listB_xorGates R (m := t) ht b
  unfold Lookup.xorGates at this
  rw [this]; unfold Lookup.xorWrite; rw [hb, Nat.zero_xor]

/-- N2(b). -/
theorem S_writeNat (S : qs.Basis → Prop) (Q : List ℕ) (hU : Unconstrained qs S Q) (R : Reg)
    (hR : ∀ q ∈ R.qubits, q ∈ Q) (t : ℕ) (ht : t < 2 ^ R.width) (b : qs.Basis)
    (hb0 : RegEncoding.toNat R b = 0) (hb : S b) : S (RegEncoding.writeNat R t b) := by
  rw [writeNat_zero_eq_flipList R t ht b hb0]
  exact flipList_S S Q hU _ (fun q hq => hR q (Lookup.xorTargets_sub R t hq)) b hb

/-- N3(a): a slice of a register reads a digit. -/
theorem toNat_slice {B : Type*} [RegEncoding B] (Xi a : Reg) (s : ℕ)
    (hq : ∀ t < Xi.width, Lookup.qAt Xi t = Lookup.qAt a (s + t)) (hs : s + Xi.width ≤ a.width)
    (b : B) :
    RegEncoding.toNat Xi b = (RegEncoding.toNat a b / 2 ^ s) % 2 ^ Xi.width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < Xi.width
  · have h1 : (RegEncoding.toNat Xi b).testBit i = RegEncoding.bit (Lookup.qAt Xi i) b :=
      (Lookup.bit_qAt Xi b hi).symm
    rw [h1, hq i hi, Lookup.bit_qAt a b (by omega), Nat.add_comm i s]
    simp [hi]
  · have hlt : RegEncoding.toNat Xi b < 2 ^ Xi.width := by
      have := RegEncoding.toNat_lt_ASize Xi b
      simpa [ASize, regSize] using this
    have : RegEncoding.toNat Xi b < 2 ^ i :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this]
    simp [hi]

/-- N3(b). -/
theorem toNat_slice_write {B : Type*} [RegEncoding B] (Xi a : Reg) (s : ℕ)
    (hq : ∀ t < Xi.width, Lookup.qAt Xi t = Lookup.qAt a (s + t)) (hs : s + Xi.width ≤ a.width)
    (k : ℕ) (hk : k < 2 ^ a.width) (b : B) :
    RegEncoding.toNat Xi (RegEncoding.writeNat a k b) = (k / 2 ^ s) % 2 ^ Xi.width := by
  rw [toNat_slice Xi a s hq hs, RegEncoding.toNat_writeNat_of_lt a k b (by simpa [ASize, regSize] using hk)]

/-- N4(a). -/
theorem reset_step_bit {B : Type*} [RegEncoding B] (A : Reg) (k : ℕ) (hk : k < A.width) (u : ℕ)
    (hu : u < 2 ^ (k + 1)) (b : B) :
    RegEncoding.bit (Lookup.qAt A k) (RegEncoding.writeNat A u b) = u.testBit k := by
  have hlt : u < ASize A := by
    have : 2 ^ (k + 1) ≤ 2 ^ A.width := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize]; omega
  rw [Lookup.bit_qAt A _ hk, RegEncoding.toNat_writeNat_of_lt A u b hlt]

/-- N4(b). -/
theorem reset_step_write {B : Type*} [RegEncoding B] (A : Reg) (k : ℕ) (hk : k < A.width) (u : ℕ)
    (hu : u < 2 ^ (k + 1)) (b : B) :
    RegEncoding.writeNat (qubitReg (Lookup.qAt A k)) 0 (RegEncoding.writeNat A u b) =
      RegEncoding.writeNat A (u % 2 ^ k) b := by
  have hpow : 2 ^ (k + 1) ≤ 2 ^ A.width := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : u < ASize A := by simp only [ASize, regSize]; omega
  have hlt' : u % 2 ^ k < ASize A := by
    have h1 : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize]; omega
  apply RegEncoding.basis_ext
  intro p
  by_cases hpq : p = Lookup.qAt A k
  · subst hpq
    rw [Shor.LowerGateClass.bit_writeNat_qubitReg_zero, Lookup.bit_qAt A _ hk,
      RegEncoding.toNat_writeNat_of_lt A _ b hlt', Nat.testBit_mod_two_pow]
    simp
  · rw [RegEncoding.bit_writeNat_out (qubitReg (Lookup.qAt A k)) 0 _ p
      (Frame.not_mem_qubitReg hpq)]
    by_cases hp : p ∈ A.qubits
    · obtain ⟨k', hk', rfl⟩ := (Lookup.mem_iff_qAt A).1 hp
      have hne : k' ≠ k := fun h => hpq (by rw [h])
      rw [Lookup.bit_qAt A _ hk', Lookup.bit_qAt A _ hk',
        RegEncoding.toNat_writeNat_of_lt A _ b hlt, RegEncoding.toNat_writeNat_of_lt A _ b hlt',
        Nat.testBit_mod_two_pow]
      by_cases hkk : k' < k
      · simp [hkk]
      · have hu' : u < 2 ^ k' :=
          lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [hkk, Nat.testBit_lt_two_pow hu']
    · rw [RegEncoding.bit_writeNat_out A _ b p hp, RegEncoding.bit_writeNat_out A _ b p hp]

/-! ## Layer C: commutation algebra and register shifts -/

omit [LowerGateClass qs] [MeasureClass qs] in
/-- N5a. -/
theorem actsOff_id [LowerGateClass qs] [MeasureClass qs] (Q : List ℕ) : ActsOff qs Gate.id Q := by
  intro q _ φ
  refine ⟨fun o => ?_, ?_, ?_⟩ <;> simp only [GateSemanticsCore.eval_id]

omit [LowerGateClass qs] [MeasureClass qs] in
/-- N5a. -/
theorem actsOff_seq [LowerGateClass qs] [MeasureClass qs]
    {W W' : Gate} {Q : List ℕ} (h : ActsOff qs W Q) (h' : ActsOff qs W' Q) :
    ActsOff qs (W ;; W') Q := by
  intro q hq φ
  refine ⟨fun o => ?_, ?_, ?_⟩
  · simp only [GateSemanticsCore.eval_seq]
    rw [(h' q hq _).1 o, (h q hq φ).1 o]
  · simp only [GateSemanticsCore.eval_seq]
    rw [(h' q hq _).2.1, (h q hq φ).2.1]
  · simp only [GateSemanticsCore.eval_seq]
    rw [(h' q hq _).2.2, (h q hq φ).2.2]

omit [LowerGateClass qs] [MeasureClass qs] in
theorem eval_comm_xs [LowerGateClass qs] [MeasureClass qs] {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) {l : List ℕ}
    (hl : ∀ q ∈ l, q ∈ Q) (φ : qs.State) :
    qs.eval W (qs.eval (Gate.xs l) φ) = qs.eval (Gate.xs l) (qs.eval W φ) := by
  induction l generalizing φ with
  | nil => simp only [Gate.xs, GateSemanticsCore.eval_id]
  | cons q l ih =>
    simp only [Gate.xs, GateSemanticsCore.eval_seq]
    rw [ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)), ← (h q (hl q (by simp)) φ).2.1]

omit [LowerGateClass qs] [MeasureClass qs] in
/-- N5a: `H_reg` commutes. -/
theorem eval_comm_Hreg [LowerGateClass qs] [MeasureClass qs] {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) (R : Reg)
    (hR : ∀ q ∈ R.qubits, q ∈ Q) (φ : qs.State) :
    qs.eval W (qs.eval (H_reg R) φ) = qs.eval (H_reg R) (qs.eval W φ) := by
  have key : ∀ (l : List ℕ) (acc : Gate), (∀ q ∈ l, q ∈ Q) →
      (∀ ψ : qs.State, qs.eval W (qs.eval acc ψ) = qs.eval acc (qs.eval W ψ)) →
      ∀ ψ : qs.State, qs.eval W (qs.eval (l.foldl (fun acc q => Gate.H q ;; acc) acc) ψ) =
        qs.eval (l.foldl (fun acc q => Gate.H q ;; acc) acc) (qs.eval W ψ) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons q l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      refine ih _ (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (fun ψ => ?_)
      simp only [GateSemanticsCore.eval_seq]
      rw [hacc, ← (h q (hl q (by simp)) ψ).2.2]
  exact key _ _ hR (fun ψ => by simp only [GateSemanticsCore.eval_id]) φ

theorem mem_selQ {R : Reg} {t q : ℕ} (hq : q ∈ selQ R t) : q ∈ R.qubits := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
  exact Lookup.qAt_mem R (List.mem_range.1 (List.mem_filter.1 hk).1)

/-- N5a: `xsReg` commutes. -/
theorem eval_comm_xsReg {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) (R : Reg)
    (hR : ∀ q ∈ R.qubits, q ∈ Q) (t : ℕ) (φ : qs.State) :
    qs.eval W (qs.eval (xsReg R t) φ) = qs.eval (xsReg R t) (qs.eval W φ) :=
  eval_comm_xs h (fun q hq => hR q (mem_selQ hq)) φ

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem evalL_Phase_split [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (θ : Angle) (φ : qs.State) :
    LowerGateClass.evalL (qs := qs) (LowGate.Phase q θ) φ =
      MeasureClass.measProj (qs := qs) (qubitReg q) 0 φ +
        Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) •
          MeasureClass.measProj (qs := qs) (qubitReg q) 1 φ := by
  have hsum : MeasureClass.measProj (qs := qs) (qubitReg q) 0 φ +
      MeasureClass.measProj (qs := qs) (qubitReg q) 1 φ = φ := by
    have h := MeasureClass.measProj_complete (qs := qs) (qubitReg q) φ
    rw [Readout.regSize_qubitReg] at h
    simpa [Fin.sum_univ_two] using h
  conv_lhs => rw [← hsum]
  rw [LowerGateClass.evalL_add, Readout.phase_measProj_zero, Readout.phase_measProj_one]

/-- N5b: phases commute. -/
theorem eval_comm_phase {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) {q : ℕ} (hq : q ∈ Q) (θ : Angle)
    (φ : qs.State) :
    qs.eval W (LowerGateClass.evalL (qs := qs) (LowGate.Phase q θ) φ) =
      LowerGateClass.evalL (qs := qs) (LowGate.Phase q θ) (qs.eval W φ) := by
  rw [evalL_Phase_split, evalL_Phase_split (φ := qs.eval W φ),
    qs.eval_add, qs.eval_smul,
    (h q hq φ).1 0, (h q hq φ).1 1]

/-- list of (qubit, required outcome) projectors -/
noncomputable def projL : List (ℕ × ℕ) → qs.State →ₗ[ℂ] qs.State
  | [] => LinearMap.id
  | p :: l => (MeasureClass.measProj (qs := qs) (qubitReg p.1) p.2).toLinearMap ∘ₗ projL l

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem projL_ket [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] (l : List (ℕ × ℕ)) (b : qs.Basis) :
    projL l (qs.ket b) =
      if ∀ p ∈ l, (if RegEncoding.bit p.1 b then 1 else 0) = p.2 then qs.ket b else 0 := by
  induction l with
  | nil => simp [projL]
  | cons p l ih =>
    simp only [projL, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ih,
      List.forall_mem_cons]
    by_cases h : ∀ p' ∈ l, (if RegEncoding.bit p'.1 b then 1 else 0) = p'.2
    · rw [ite_eq_left h, Readout.measProj_qubitReg_ket]
      by_cases hp : (if RegEncoding.bit p.1 b then 1 else 0) = p.2
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, h⟩]
      · rw [ite_eq_right hp, ite_eq_right (fun hh => hp hh.1)]
    · rw [ite_eq_right h, map_zero, ite_eq_right (fun hh => h hh.2)]

omit [LowerGateClass qs] [MeasureClass qs] in
theorem projL_comm [LowerGateClass qs] [MeasureClass qs] {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) :
    ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ∈ Q) → ∀ φ : qs.State,
      projL l (qs.eval W φ) = qs.eval W (projL l φ) := by
  intro l
  induction l with
  | nil => intro _ φ; simp [projL]
  | cons p l ih =>
    intro hl φ
    simp only [projL, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [ih (fun p' hp' => hl p' (List.mem_cons_of_mem _ hp')) φ,
      (h p.1 (hl p (by simp)) _).1 p.2]

theorem measProj_eq_projL (R : Reg) (v : ℕ) (hv : v < 2 ^ R.width) (φ : qs.State) :
    MeasureClass.measProj (qs := qs) R v φ =
      projL ((List.range R.width).map fun k => (Lookup.qAt R k, if v.testBit k then 1 else 0)) φ := by
  have := Frame.linearMap_ext_ket
    (f := (MeasureClass.measProj (qs := qs) R v).toLinearMap)
    (g := projL ((List.range R.width).map fun k => (Lookup.qAt R k, if v.testBit k then 1 else 0)))
    (fun b => by
      simp only [ContinuousLinearMap.coe_coe, MeasureClass.measProj_ket, projL_ket,
        List.forall_mem_map, List.mem_range]
      congr 1
      apply propext
      constructor
      · intro hb k hk
        have := Lookup.bit_qAt R b hk
        rw [hb] at this
        rw [this]
      · intro hb
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < R.width
        · rw [← Lookup.bit_qAt R b hi]
          have := hb i hi
          cases h1 : RegEncoding.bit (Lookup.qAt R i) b <;> cases h2 : v.testBit i <;>
            simp_all
        · have h1 := RegEncoding.toNat_lt_ASize R b
          simp only [ASize, regSize] at h1
          have hle : 2 ^ R.width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)])
  exact LinearMap.congr_fun this φ

/-- N5c: register projectors commute. -/
theorem measProj_comm {W : Gate} {Q : List ℕ} (h : ActsOff qs W Q) (R : Reg)
    (hR : ∀ q ∈ R.qubits, q ∈ Q) (v : ℕ) (φ : qs.State) :
    MeasureClass.measProj (qs := qs) R v (qs.eval W φ) =
      qs.eval W (MeasureClass.measProj (qs := qs) R v φ) := by
  by_cases hv : v < 2 ^ R.width
  · rw [measProj_eq_projL R v hv, measProj_eq_projL R v hv]
    apply projL_comm h
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    exact hR _ (Lookup.qAt_mem R (List.mem_range.1 hk))
  · have h0 : ∀ ψ : qs.State, MeasureClass.measProj (qs := qs) R v ψ = 0 := fun ψ =>
      MeasureClass.measProj_zero_outOfRange R v ψ (by simpa [regSize] using not_lt.1 hv)
    rw [h0, h0]
    exact (Frame.eval_zero W).symm

theorem xsReg_eq (R : Reg) (t : ℕ) : xsReg R t = Lookup.xorConst R t :=
  (Step.xorConst_eq_xs R t).symm

omit [LowerGateClass qs] [MeasureClass qs] in
/-- N6(i). -/
theorem eval_xsReg_ket [LowerGateClass qs] [MeasureClass qs] (R : Reg) (t : ℕ) (ht : t < 2 ^ R.width) (b : qs.Basis)
    (hb : RegEncoding.toNat R b = 0) :
    qs.eval (xsReg R t) (qs.ket b) = qs.ket (RegEncoding.writeNat R t b) := by
  rw [xsReg_eq, Lookup.eval_xorConst_ket R ht b]
  unfold Lookup.xorWrite; rw [hb, Nat.zero_xor]

/-- N6(ii). -/
theorem measProj_xsReg (R : Reg) (t : ℕ) (ht : t < 2 ^ R.width) (χ : qs.State)
    (hχ : MeasureClass.measProj (qs := qs) R 0 χ = χ) (y : ℕ) :
    MeasureClass.measProj (qs := qs) R y (qs.eval (xsReg R t) χ) =
      if y = t then qs.eval (xsReg R t) χ else 0 := by
  have key : ((MeasureClass.measProj (qs := qs) R y : qs.State →L[ℂ] qs.State) : qs.State →ₗ[ℂ] qs.State)
        ∘ₗ Frame.evalL (xsReg R t) ∘ₗ
        ((MeasureClass.measProj (qs := qs) R 0 : qs.State →L[ℂ] qs.State) : qs.State →ₗ[ℂ] qs.State)
      = (if y = t then Frame.evalL (xsReg R t) else 0) ∘ₗ
        ((MeasureClass.measProj (qs := qs) R 0 : qs.State →L[ℂ] qs.State) : qs.State →ₗ[ℂ] qs.State) := by
    apply Frame.linearMap_ext_ket
    intro b
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, MeasureClass.measProj_ket]
    by_cases h0 : RegEncoding.toNat R b = 0
    · simp only [h0, ite_true]
      have e : Frame.evalL (xsReg R t) (qs.ket b) = qs.ket (RegEncoding.writeNat R t b) :=
        eval_xsReg_ket R t ht b h0
      rw [e, MeasureClass.measProj_ket, RegEncoding.toNat_writeNat_of_lt R t b ht]
      by_cases hy : y = t
      · subst hy; simp [e]
      · have : ¬ t = y := fun h => hy h.symm
        simp [hy, this]
    · simp [h0]
  have := congrArg (fun f : qs.State →ₗ[ℂ] qs.State => f χ) key
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hχ] at this
  rw [show qs.eval (xsReg R t) χ = Frame.evalL (xsReg R t) χ from rfl]
  rw [this]
  split_ifs <;> simp

/-! ## Layer D: the coherent side -/

omit [LowerGateClass qs] [MeasureClass qs] in
theorem eval_seqList_append [LowerGateClass qs] [MeasureClass qs] (l₁ l₂ : List Gate) (ψ : qs.State) :
    qs.eval (Lookup.seqList (l₁ ++ l₂)) ψ =
      qs.eval (Lookup.seqList l₂) (qs.eval (Lookup.seqList l₁) ψ) := by
  induction l₁ generalizing ψ with
  | nil => simp [Lookup.seqList, Frame.eval_id]
  | cons g l ih => simp only [List.cons_append, Lookup.seqList, Frame.eval_seq, ih]

theorem eval_seqList_range_succ (U' : ℕ → Gate) (i : ℕ) (ψ : qs.State) :
    qs.eval (Lookup.seqList ((List.range (i + 1)).map U')) ψ =
      qs.eval (U' i) (qs.eval (Lookup.seqList ((List.range i).map U')) ψ) := by
  rw [List.range_succ, List.map_append, eval_seqList_append]
  simp [Lookup.seqList, Frame.eval_id]

theorem good_wordD {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S)
    (i : ℕ) (hi : i ≤ M) (P κ : ℕ) : Good qs S (Qlist x A M) (wordD V A i P κ) := by
  induction i with
  | zero =>
    refine ⟨actsOff_id _, fun φ hφ => ?_⟩
    simpa [wordD, Shor.W1.Frame.eval_id] using hφ
  | succ i ih =>
    have ih' := ih (by omega)
    have hi' : i < M := by omega
    refine ⟨actsOff_seq ih'.1 (H.hV i hi' _), fun φ hφ => ?_⟩
    simp only [wordD, Shor.W1.Frame.eval_seq]
    exact H.hVpres i hi' _ _ (ih'.2 φ hφ)

theorem windowOffset_succ (A : ℕ → Reg) (i : ℕ) :
    windowOffset A (i + 1) = windowOffset A i + (A i).width := by
  simp [windowOffset, Finset.sum_range_succ]

theorem windowOffset_mono (A : ℕ → Reg) {i j : ℕ} (h : i ≤ j) :
    windowOffset A i ≤ windowOffset A j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem xactive_mem_Qlist {x : ExtReg} {A : ℕ → Reg} {M : ℕ} {q : ℕ} (hq : q ∈ x.active.qubits) :
    q ∈ Qlist x A M := by
  simp [Qlist, hq]

/-- N7. -/
theorem coh_chain {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S)
    (k : ℕ) (hk : k < 2 ^ windowOffset A M) (i : ℕ) (hi : i ≤ M) :
    qs.eval (Lookup.seqList ((List.range i).map U'))
        (qs.ket (RegEncoding.writeNat x.active k b₀)) =
      qs.eval (wordD V A i (windowOffset A M) k) (qs.ket (RegEncoding.writeNat x.active k b₀)) := by
  have hxw : x.active.width = windowOffset A M := H.hL
  have hkx : k < 2 ^ x.active.width := by rw [hxw]; exact hk
  have hSk : S (RegEncoding.writeNat x.active k b₀) :=
    S_writeNat S (Qlist x A M) H.hUnc x.active (fun q hq => xactive_mem_Qlist hq) k hkx b₀ H.hx0 H.hS
  induction i with
  | zero => simp [Lookup.seqList, wordD, Frame.eval_id]
  | succ i ih =>
    have hi' : i < M := by omega
    have ih' := ih (by omega)
    have hG := good_wordD H i (by omega) (windowOffset A M) k
    rw [eval_seqList_range_succ, ih']
    set φ := qs.eval (wordD V A i (windowOffset A M) k)
      (qs.ket (RegEncoding.writeNat x.active k b₀)) with hφdef
    have hφ : CleanClosure S φ := hG.2 _ (CleanClosure.ket _ hSk)
    have hP1 := windowOffset_succ A i
    have hP2 := windowOffset_mono A (show i + 1 ≤ M by omega)
    -- the slice
    have hq : ∀ t < (X i).width,
        Lookup.qAt (X i) t = Lookup.qAt x.active
          (windowOffset A M - windowOffset A (i + 1) + t) := by
      intro t ht
      rw [H.hw i hi'] at ht
      rw [H.hX i hi' t ht]
      congr 1
      omega
    have hs : windowOffset A M - windowOffset A (i + 1) + (X i).width ≤ x.active.width := by
      rw [H.hw i hi', hxw]; omega
    have hdig : RegEncoding.toNat (X i) (RegEncoding.writeNat x.active k b₀) =
        digit A i (windowOffset A M) k := by
      rw [toNat_slice_write (X i) x.active _ hq hs k hkx b₀, H.hw i hi']
      rfl
    have hXQ : ∀ q ∈ (X i).qubits, q ∈ Qlist x A M := by
      intro q hq'
      obtain ⟨t, ht, rfl⟩ := (Lookup.mem_iff_qAt (X i)).1 hq'
      rw [hq t ht]
      apply xactive_mem_Qlist
      apply Lookup.qAt_mem
      omega
    have hmp : ∀ v, MeasureClass.measProj (qs := qs) (X i) v φ =
        if digit A i (windowOffset A M) k = v then φ else 0 := by
      intro v
      rw [hφdef, measProj_comm hG.1 (X i) hXQ v, MeasureClass.measProj_ket, hdig]
      split_ifs
      · rfl
      · exact Frame.eval_zero _
    have hbd := H.hU' i hi' φ hφ
    rw [H.hw i hi'] at hbd
    rw [hbd]
    simp only [hmp]
    have hd : digit A i (windowOffset A M) k < 2 ^ (A i).width := Nat.mod_lt _ (by positivity)
    rw [Finset.sum_eq_single_of_mem (digit A i (windowOffset A M) k) (Finset.mem_range.2 hd)]
    · simp only [wordD, Frame.eval_seq, ite_true]
      rfl
    · intro v _ hv
      rw [ite_eq_right (fun h => hv h.symm), Frame.eval_zero]

/-- N8. -/
theorem coh_shift {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S)
    (k : ℕ) (hk : k < 2 ^ windowOffset A M) (i : ℕ) (hi : i ≤ M) :
    qs.eval (wordD V A i (windowOffset A M) k) (qs.ket (RegEncoding.writeNat x.active k b₀)) =
      qs.eval (xsReg x.active k) (qs.eval (wordD V A i (windowOffset A M) k) (qs.ket b₀)) := by
  have hxw : x.active.width = windowOffset A M := H.hL
  have hkx : k < 2 ^ x.active.width := by rw [hxw]; exact hk
  rw [← eval_xsReg_ket x.active k hkx b₀ H.hx0]
  exact eval_comm_xsReg (good_wordD H i hi _ _).1 x.active (fun q hq => xactive_mem_Qlist hq) k _

/-- N9. -/
theorem iqft_shift (x : ExtReg) (χ : qs.State)
    (hχ : MeasureClass.measProj (qs := qs) x.active 0 χ = χ) (k : ℕ) (hk : k < ASize x.active) :
    qs.eval (IQFT x) (qs.eval (xsReg x.active k) χ) =
      ((1 / Real.sqrt (ASize x.active : ℝ) : ℝ) : ℂ) •
        ∑ y : Fin (ASize x.active),
          Readout.ph (regSize x.active) y.1 k • qs.eval (xsReg x.active y.1) χ := by
  classical
  have hk' : k < 2 ^ x.active.width := hk
  let P0 : qs.State →ₗ[ℂ] qs.State := (MeasureClass.measProj (qs := qs) x.active 0).toLinearMap
  have key : (Readout.gateL (qs := qs) (IQFT x)) ∘ₗ (Readout.gateL (qs := qs) (xsReg x.active k)) ∘ₗ P0 =
      ((1 / Real.sqrt (ASize x.active : ℝ) : ℝ) : ℂ) •
        ∑ y : Fin (ASize x.active),
          (Readout.ph (regSize x.active) y.1 k) •
            ((Readout.gateL (qs := qs) (xsReg x.active y.1)) ∘ₗ P0) := by
    apply Frame.linearMap_ext_ket
    intro b
    simp only [P0, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe, Readout.gateL_apply, MeasureClass.measProj_ket]
    by_cases hb : RegEncoding.toNat x.active b = 0
    · rw [ite_eq_left hb, eval_xsReg_ket x.active k hk' b hb]
      have h1 := QFTSemantics.eval_adj_QFT_ket (qs := qs) x (RegEncoding.writeNat x.active k b)
      have h2 : qs.eval (IQFT x) (qs.ket (RegEncoding.writeNat x.active k b)) = _ := h1
      rw [h2]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [eval_xsReg_ket x.active y.1 y.2 b hb]
      have h3 : ExtReg.toNat x (RegEncoding.writeNat x.active k b) = k :=
        RegEncoding.toNat_writeNat_of_lt _ _ _ hk
      rw [h3, RegEncoding.writeNat_overwrite, Readout.ph_eq_star_qftPhase]
      rfl
    · rw [ite_eq_right hb]
      simp
  have := LinearMap.congr_fun key χ
  simp only [P0, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe, Readout.gateL_apply, hχ] at this
  exact this

/-- N10: the coherent law. -/
theorem coh_law {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S) (o : ℕ) :
    MeasureClass.probMeas (qs := qs) x.active o (qs.eval (coherentWindows x U' M) (qs.ket b₀)) =
      if o < 2 ^ windowOffset A M then ‖Fvec qs V A M b₀ o‖ ^ 2 else 0 := by
  classical
  have hN : ASize x.active = 2 ^ windowOffset A M := by
    show 2 ^ regSize x.active = _
    rw [H.hL]
  by_cases ho : o < 2 ^ windowOffset A M
  swap
  · rw [ite_eq_right ho]
    have h0 : MeasureClass.measProj (qs := qs) x.active o
        (qs.eval (coherentWindows x U' M) (qs.ket b₀)) = 0 :=
      MeasureClass.measProj_zero_outOfRange _ _ _ (by rw [H.hL]; exact not_lt.1 ho)
    simp [MeasureClass.probMeas, h0]
  rw [ite_eq_left ho]
  have hoN : o < ASize x.active := by rw [hN]; exact ho
  set L := windowOffset A M with hLdef
  set c : ℂ := ((1 / Real.sqrt (ASize x.active : ℝ) : ℝ) : ℂ) with hc
  have hχ : ∀ t, MeasureClass.measProj (qs := qs) x.active 0
      (qs.eval (wordD V A M L t) (qs.ket b₀)) = qs.eval (wordD V A M L t) (qs.ket b₀) := by
    intro t
    rw [measProj_comm (good_wordD H M le_rfl L t).1 x.active (fun q hq => xactive_mem_Qlist hq) 0,
      MeasureClass.measProj_ket, ite_eq_left H.hx0]
  have hH : qs.eval (H_reg x.active) (qs.ket b₀) =
      c • ∑ t : Fin (ASize x.active), qs.ket (RegEncoding.writeNat x.active t.1 b₀) := by
    have := eval_Hreg_zero_uniform_sum (qs := qs) x b₀ H.hx0
    rw [hc]
    push_cast at this ⊢
    exact this
  have hstate : qs.eval (coherentWindows x U' M) (qs.ket b₀) =
      c • ∑ t : Fin (ASize x.active), c • ∑ y : Fin (ASize x.active),
        Readout.ph (regSize x.active) y.1 t.1 •
          qs.eval (xsReg x.active y.1) (qs.eval (wordD V A M L t.1) (qs.ket b₀)) := by
    simp only [coherentWindows, Frame.eval_seq]
    rw [hH]
    simp only [Frame.eval_smul, Frame.eval_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have htL : t.1 < 2 ^ L := by rw [← hN]; exact t.2
    rw [coh_chain H t.1 htL M le_rfl, coh_shift H t.1 htL M le_rfl,
      iqft_shift x _ (hχ t.1) t.1 t.2]
  have hinner : ∀ t : Fin (ASize x.active),
      ∑ y : Fin (ASize x.active), Readout.ph (regSize x.active) y.1 t.1 •
        MeasureClass.measProj (qs := qs) x.active o
          (qs.eval (xsReg x.active y.1) (qs.eval (wordD V A M L t.1) (qs.ket b₀))) =
      Readout.ph (regSize x.active) o t.1 •
        qs.eval (xsReg x.active o) (qs.eval (wordD V A M L t.1) (qs.ket b₀)) := by
    intro t
    rw [Finset.sum_eq_single (⟨o, hoN⟩ : Fin (ASize x.active))]
    · rw [measProj_xsReg x.active o hoN (qs.eval (wordD V A M L t.1) (qs.ket b₀)) (hχ t.1) o]
      simp
    · intro y _ hy
      have hne : o ≠ y.1 := fun h => hy (Fin.ext h.symm)
      rw [measProj_xsReg x.active y.1 y.2 _ (hχ t.1) o, ite_eq_right hne, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcc : c * c = 1 / 2 ^ L := by
    rw [hc, ← Complex.ofReal_mul]
    have : (1 / Real.sqrt (ASize x.active : ℝ)) * (1 / Real.sqrt (ASize x.active : ℝ)) =
        1 / (ASize x.active : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [this, hN]
    push_cast
    rfl
  have hsum : ∀ f : ℕ → qs.State, ∑ t : Fin (ASize x.active), f t.1 =
      ∑ k ∈ Finset.range (2 ^ L), f k := by
    intro f
    rw [Fin.sum_univ_eq_sum_range f (ASize x.active), hN]
  have hmeas : MeasureClass.measProj (qs := qs) x.active o
      (qs.eval (coherentWindows x U' M) (qs.ket b₀)) =
      qs.eval (xsReg x.active o) (Fvec qs V A M b₀ o) := by
    rw [hstate]
    simp only [map_smul, map_sum]
    simp only [hinner]
    simp only [Fvec, Frame.eval_smul, Frame.eval_sum]
    rw [← hsum (fun k => Readout.ph L o k • qs.eval (xsReg x.active o)
      (qs.eval (wordD V A M L k) (qs.ket b₀)))]
    have hph : regSize x.active = L := H.hL
    rw [hph, ← Finset.smul_sum, smul_smul, hcc]
  simp only [MeasureClass.probMeas]
  rw [hmeas, norm_eval_gate]

/-! ## Layer E: the semiclassical side -/

/-- N11: one bit of the readout on one vector. -/
theorem bit_step {W : Gate} {q : ℕ} (hW : ActsOff qs W [q]) (b : qs.Basis) (b' : Bool) (j : ℕ)
    (ψ : MState qs) (r : Record) (hψ : ψ r = qs.eval W (qs.ket b)) :
    (MGate.seq (.ffPhase q j) (.seq (.unitary (Gate.H q)) (.measureReset q))).eval ψ (r ++ [b']) =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (if RegEncoding.bit q b then
            Readout.outcomeSign b' * Complex.exp (((Angle.toReal (ffAngle j r) : ℝ) : ℂ) * Complex.I)
          else 1)) •
        qs.eval W (qs.ket (RegEncoding.writeNat (qubitReg q) 0 b)) := by
  have hWq := hW q (by simp)
  set b0 := RegEncoding.writeNat (qubitReg q) 0 b with hb0
  set ξ := qs.eval W (qs.ket b0) with hξ
  set E := Complex.exp (((Angle.toReal (ffAngle j r) : ℝ) : ℂ) * Complex.I) with hE
  set k : ℂ := 1 / (Real.sqrt 2 : ℂ) with hk
  have hkc : (((1 / Real.sqrt 2 : ℝ) : ℂ)) = k := by rw [hk]; push_cast; rfl
  have hbit0 : RegEncoding.bit q b0 = false := by
    rw [hb0, Readout.bit_qubitReg_writeNat q 0 b (by norm_num)]; simp
  -- F1
  have F1 : MeasureClass.measProj (qs := qs) (qubitReg q) 0 ξ = ξ := by
    rw [hξ, (hWq (qs.ket b0)).1 0, Readout.measProj_qubitReg_ket, hbit0]; simp
  have F2 : MeasureClass.measProj (qs := qs) (qubitReg q) 1 (qs.eval (Gate.X q) ξ)
      = qs.eval (Gate.X q) ξ := by
    have := Readout.measProj_one_X_measProj_zero q ξ; rwa [F1] at this
  have F20 := Readout.measProj_of_measProj_ne q 0 1 _ F2 (by decide)
  have F10 := Readout.measProj_of_measProj_ne q 1 0 ξ F1 (by decide)
  have F3 := Readout.gate_X_X q ξ
  have hE0 : MGate.eval (MGate.seq (.ffPhase q j) (.seq (.unitary (Gate.H q)) (.measureReset q))) ψ
      (r ++ [b']) = measureResetBranch q b'
        (qs.eval (Gate.H q) (LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)) (ψ r))) := by
    simp only [MGate.eval_seq, MGate.eval_measureReset_append,
      MGate.eval_unitary, MGate.eval_ffPhase]
  rw [hE0, hψ, hkc]
  cases hbq : RegEncoding.bit q b with
  | false =>
    have hbb : b0 = b := by
      have := Readout.writeNat_qubitReg_self q b
      rw [hbq] at this; simpa using this
    have hin : qs.eval W (qs.ket b) = ξ := by rw [hξ, hbb]
    rw [hin]
    have p1 : LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)) ξ = ξ := by
      have := Readout.phase_measProj_zero (qs := qs) q (ffAngle j r) ξ
      rwa [F1] at this
    have h1 : qs.eval (Gate.H q) ξ = k • (ξ + qs.eval (Gate.X q) ξ) := by
      have := Readout.H_measProj_zero (qs := qs) q ξ; rwa [F1] at this
    rw [p1, h1]
    cases b'
    · simp only [measureResetBranch, Bool.false_eq_true, ite_false, map_smul, map_add, F1, F20]
      simp
    · simp only [measureResetBranch, ite_true, map_smul, map_add, F10, F2]
      simp only [zero_add, Readout.gate_eval_smul, F3]
      simp
  | true =>
    have hbb : qs.ket b = qs.eval (Gate.X q) (qs.ket b0) := by
      rw [PauliXSemantics.eval_X_ket, hbit0]
      have h1 := Readout.writeNat_qubitReg_writeNat (qs := qs) q 1 0 b (by norm_num) (by norm_num)
      have h2 := Readout.writeNat_qubitReg_self q b
      rw [hbq] at h2
      simp only [ite_true, ite_false, Bool.false_eq_true] at h2 ⊢
      rw [hb0, h1, h2]
    have hin : qs.eval W (qs.ket b) = qs.eval (Gate.X q) ξ := by
      rw [hbb, hξ, ← (hWq _).2.1]
    rw [hin]
    have p1 : LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)) (qs.eval (Gate.X q) ξ)
        = E • qs.eval (Gate.X q) ξ := by
      have := Readout.phase_measProj_one (qs := qs) q (ffAngle j r) (qs.eval (Gate.X q) ξ)
      rwa [F2] at this
    have h1 : qs.eval (Gate.H q) (qs.eval (Gate.X q) ξ) = k • (ξ - qs.eval (Gate.X q) ξ) := by
      have := Readout.H_X_measProj_zero (qs := qs) q ξ; rwa [F1] at this
    rw [p1, Readout.gate_eval_smul, h1]
    cases b'
    · simp only [measureResetBranch, Bool.false_eq_true, ite_false, map_smul, map_sub, F1, F20,
        Readout.outcomeSign]
      simp
      module
    · simp only [measureResetBranch, ite_true, map_smul, map_sub, F10, F2, Readout.outcomeSign]
      simp only [zero_sub, Readout.gate_eval_smul, Readout.gate_eval_neg, F3]
      simp
      module

/-- Arithmetic of the index update (N12). -/
theorem step_idx (K j m t : Nat) :
    K * 2 ^ (j + 1) + t / 2 ^ m = 2 * (K * 2 ^ j + t / 2 ^ (m + 1)) + (t / 2 ^ m) % 2 := by
  have h : t / 2 ^ (m + 1) = t / 2 ^ m / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have e : K * 2 ^ (j + 1) = 2 * (K * 2 ^ j) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (K * 2 ^ j) 2]
  rw [h, e]; generalize K * 2 ^ j = a; generalize t / 2 ^ m = x; omega

/-- Coefficient bookkeeping of one bit step (N12). -/
theorem coef_step (c s : ℂ) (k v K κ t m j : ℕ) (b' : Bool) (θ : Angle)
    (hθ : θ = -((v : ℚ) / 2 ^ k))
    (hidx : κ * 2 ^ (j + 1) + t / 2 ^ m = 2 * K + (t / 2 ^ m) % 2) :
    c * s ^ j * Readout.ph k v K *
        (s * (if t.testBit m then
          Readout.outcomeSign b' * Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) else 1)) =
      c * s ^ (j + 1) * Readout.ph (k + 1) (v + Readout.bitVal b' * 2 ^ k)
        (κ * 2 ^ (j + 1) + t / 2 ^ m) := by
  rw [hidx, pow_succ]
  have hb : t.testBit m = decide (t / 2 ^ m % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ m) with h | h
  · rw [hb, h]
    simp only [Nat.add_zero, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ite_false]
    rw [Readout.ph_succ_even]; ring
  · rw [hb, h]
    simp only [decide_true, ite_true]
    rw [Readout.ph_succ_odd, hθ]; ring

theorem bits_closed_form (A : Reg) (P : ℕ) (b₀ : qs.Basis) :
    (hA0 : RegEncoding.toNat A b₀ = 0) →
    (Wt : ℕ → ℕ → Gate) → (hW : ∀ κ t, ActsOff qs (Wt κ t) A.qubits) → (c : ℂ) →
    (ψ : MState qs) → (r : Record) → (hr : r.length = P) →
    (hψ : ψ r = ∑ κ ∈ Finset.range (2 ^ P), ∑ t ∈ Finset.range (2 ^ A.width),
      (c * Readout.ph P (readoutOfRecord r) κ) •
        qs.eval (Wt κ t) (qs.ket (RegEncoding.writeNat A t b₀))) →
    (j : ℕ) → (hj : j ≤ A.width) → (bs : Record) → (hbs : bs.length = j) →
    (windowBits A P j).eval ψ (r ++ bs) =
      ∑ κ ∈ Finset.range (2 ^ P), ∑ t ∈ Finset.range (2 ^ A.width),
        (c * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ j *
            Readout.ph (P + j) (readoutOfRecord (r ++ bs)) (κ * 2 ^ j + t / 2 ^ (A.width - j))) •
          qs.eval (Wt κ t) (qs.ket (RegEncoding.writeNat A (t % 2 ^ (A.width - j)) b₀)) := by
  intro _ Wt hW c ψ r hr hψ j hj bs hbs
  induction j generalizing bs with
  | zero =>
    have hbs0 : bs = [] := List.length_eq_zero_iff.mp hbs
    subst hbs0
    simp only [windowBits, MGate.eval_unitary, QSemantics.eval_id, List.append_nil, hψ]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    simp [Nat.div_eq_of_lt ht', Nat.mod_eq_of_lt ht']
  | succ j ih =>
    obtain ⟨m, hm⟩ : ∃ m, A.width = j + 1 + m := ⟨A.width - (j + 1), by omega⟩
    rcases List.eq_nil_or_concat bs with h | ⟨L, b', hL⟩
    · subst h; simp at hbs
    subst hL
    simp only [List.concat_eq_append] at hbs ⊢
    have hLlen : L.length = j := by simpa using hbs
    have ih' := ih (by omega) L hLlen
    have e1 : A.width - j = m + 1 := by omega
    have e2 : A.width - (j + 1) = m := by omega
    have e3 : A.width - 1 - j = m := by omega
    have hmA : m < A.width := by omega
    rw [e1] at ih'
    rw [e2, ← List.append_assoc]
    simp only [windowBits, e3, MGate.eval_seq, MGate.eval_measureReset_append,
      MGate.eval_unitary, MGate.eval_ffPhase]
    rw [ih']
    set q := Lookup.qAt A m with hq
    set θ := ffAngle (P + j) (r ++ L) with hθdef
    have hlen : (r ++ L).length = P + j := by simp [hr, hLlen]
    -- one bit on one vector
    have step1 : ∀ (W : Gate) (hW' : ActsOff qs W [q]) (b : qs.Basis),
        measureResetBranch q b' (qs.eval (Gate.H q)
            (LowerGateClass.evalL (LowGate.Phase q θ) (qs.eval W (qs.ket b)))) =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (if RegEncoding.bit q b then
              Readout.outcomeSign b' * Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
            else 1)) • qs.eval W (qs.ket (RegEncoding.writeNat (qubitReg q) 0 b)) := by
      intro W hW' b
      have := bit_step (qs := qs) (j := P + j) hW' b b' (fun _ => qs.eval W (qs.ket b)) (r ++ L)
        rfl
      rw [← this]
      simp only [MGate.eval_seq, MGate.eval_measureReset_append,
        MGate.eval_unitary, MGate.eval_ffPhase]
      rfl
    -- the step as a linear map
    let stepL : qs.State →ₗ[ℂ] qs.State :=
      { toFun := fun φ => measureResetBranch q b'
          (qs.eval (Gate.H q) (LowerGateClass.evalL (LowGate.Phase q θ) φ))
        map_add' := by
          intro x y
          simp only [LowerGateClass.evalL_add, Readout.gate_eval_add,
            Readout.measureResetBranch_add_loc]
        map_smul' := by
          intro a x
          simp only [LowerGateClass.evalL_smul, Readout.gate_eval_smul,
            Readout.measureResetBranch_smul_loc, RingHom.id_apply] }
    have hstep : ∀ φ, stepL φ = measureResetBranch q b'
        (qs.eval (Gate.H q) (LowerGateClass.evalL (LowGate.Phase q θ) φ)) := fun _ => rfl
    rw [← hstep, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [map_smul, hstep]
    have hWq : ActsOff qs (Wt κ t) [q] := by
      intro q' hq'
      have : q' = q := by simpa using hq'
      rw [this]
      exact hW κ t q (Lookup.qAt_mem A hmA)
    rw [step1 _ hWq]
    have hu : t % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbit : RegEncoding.bit q (RegEncoding.writeNat A (t % 2 ^ (m + 1)) b₀) = t.testBit m := by
      rw [hq, reset_step_bit A m hmA _ hu, Nat.testBit_mod_two_pow]; simp
    have hwr : RegEncoding.writeNat (qubitReg q)
        0 (RegEncoding.writeNat A (t % 2 ^ (m + 1)) b₀) =
        RegEncoding.writeNat A (t % 2 ^ m) b₀ := by
      rw [hq, reset_step_write A m hmA _ hu,
        Nat.mod_mod_of_dvd t (Nat.pow_dvd_pow 2 (Nat.le_succ m))]
    rw [hbit, hwr, smul_smul]
    congr 1
    have hθ' : θ = -(((readoutOfRecord (r ++ L) : ℕ) : ℚ) / 2 ^ (P + j)) :=
      Readout.ffAngle_eq_neg_readout_div (P + j) (r ++ L) hlen
    have hro : readoutOfRecord (r ++ L ++ [b']) =
        readoutOfRecord (r ++ L) + Readout.bitVal b' * 2 ^ (P + j) := by
      rw [Readout.readoutOfRecord_append, hlen]
    rw [hro]
    exact coef_step c _ (P + j) (readoutOfRecord (r ++ L)) (κ * 2 ^ j + t / 2 ^ (m + 1)) κ t m j b' θ
      hθ' (step_idx κ j m t)

theorem sqrt_pow_two (w : ℕ) : Real.sqrt ((2 ^ w : ℕ) : ℝ) = (Real.sqrt 2) ^ w := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  push_cast; rfl

theorem coef_merge (P w : ℕ) :
    (1 / (2:ℂ) ^ P) * (1 / (Real.sqrt ((2 ^ w : ℕ) : ℝ) : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) ^ w = 1 / (2:ℂ) ^ (P + w) := by
  rw [sqrt_pow_two]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hw : ((Real.sqrt 2 : ℂ)) ^ w * ((Real.sqrt 2 : ℂ)) ^ w = 2 ^ w := by rw [← mul_pow, hs]
  push_cast
  rw [pow_add, one_div_pow]
  field_simp
  linear_combination (-1:ℂ) * hw

/-- N13, decomposed form (hypotheses as in `proofs/N13.md`). -/
theorem window_step_core
    (S : qs.Basis → Prop) (Q : List ℕ) (A : Reg) (U : Gate) (V : ℕ → Gate) (P : ℕ) (b0 : qs.Basis)
    (hAQ : ∀ q ∈ A.qubits, q ∈ Q) (hA0 : RegEncoding.toNat A b0 = 0)
    (hBD : BlockDiagOn qs S A U V)
    (hVQ : ∀ v, ActsOff qs (V v) Q)
    (hSt : ∀ t < 2 ^ A.width, S (RegEncoding.writeNat A t b0))
    (Wf : ℕ → Gate) (hWQ : ∀ κ, ActsOff qs (Wf κ) Q)
    (hWS : ∀ κ φ, CleanClosure S φ → CleanClosure S (qs.eval (Wf κ) φ))
    (ψ : MState qs) (r : Record) (hr : r.length = P)
    (hψ : ψ r = (1 / (2 : ℂ) ^ P) • ∑ κ ∈ Finset.range (2 ^ P),
        Shor.Readout.ph P (readoutOfRecord r) κ • qs.eval (Wf κ) (qs.ket b0))
    (bs : Record) (hbs : bs.length = A.width) :
    (windowRound A U P).eval ψ (r ++ bs)
      = (1 / (2 : ℂ) ^ (P + A.width)) • ∑ κ ∈ Finset.range (2 ^ P), ∑ t ∈ Finset.range (2 ^ A.width),
          Shor.Readout.ph (P + A.width) (readoutOfRecord (r ++ bs)) (κ * 2 ^ A.width + t) •
            qs.eval (Wf κ ;; V t) (qs.ket b0) := by
  -- T1
  have T1 : ∀ κ, ∀ t < 2 ^ A.width,
      qs.eval U (qs.eval (Wf κ) (qs.ket (RegEncoding.writeNat A t b0))) =
        qs.eval (Wf κ ;; V t) (qs.ket (RegEncoding.writeNat A t b0)) := by
    intro κ t ht
    have hφ : CleanClosure S (qs.eval (Wf κ) (qs.ket (RegEncoding.writeNat A t b0))) :=
      hWS κ _ (CleanClosure.ket _ (hSt t ht))
    rw [hBD _ hφ, QSemantics.eval_seq]
    rw [Finset.sum_eq_single t]
    · rw [measProj_comm (hWQ κ) A hAQ, MeasureClass.measProj_ket,
        RegEncoding.toNat_writeNat_of_lt A t b0 (by simpa [ASize, regSize] using ht)]
      simp
    · intro v _ hv
      rw [measProj_comm (hWQ κ) A hAQ, MeasureClass.measProj_ket,
        RegEncoding.toNat_writeNat_of_lt A t b0 (by simpa [ASize, regSize] using ht)]
      rw [ite_eq_right (Ne.symm hv)]
      simp
    · intro h; exact absurd (Finset.mem_range.mpr ht) h
  -- Hadamard layer
  have hH : ∀ κ, qs.eval (H_reg A) (qs.eval (Wf κ) (qs.ket b0)) =
      (1 / Real.sqrt ((2 ^ A.width : ℕ) : ℝ) : ℂ) •
        ∑ t ∈ Finset.range (2 ^ A.width),
          qs.eval (Wf κ) (qs.ket (RegEncoding.writeNat A t b0)) := by
    intro κ
    rw [← eval_comm_Hreg (hWQ κ) A hAQ]
    have := eval_Hreg_zero_uniform_sum (qs := qs) (ExtReg.ofReg A) b0 hA0
    simp only [ExtReg.ofReg] at this
    rw [this, Readout.gate_eval_smul, _root_.eval_finset_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun t => qs.eval (Wf κ) (qs.ket (RegEncoding.writeNat A t b0))) (2 ^ A.width)
  -- after `U`
  set c : ℂ := (1 / (2 : ℂ) ^ P) * (1 / (Real.sqrt ((2 ^ A.width : ℕ) : ℝ) : ℂ)) with hc
  have hψ₂ : ((MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ)) r =
      ∑ κ ∈ Finset.range (2 ^ P), ∑ t ∈ Finset.range (2 ^ A.width),
        (c * Readout.ph P (readoutOfRecord r) κ) •
          qs.eval (Wf κ ;; V t) (qs.ket (RegEncoding.writeNat A t b0)) := by
    simp only [MGate.eval_unitary]
    rw [hψ]
    simp only [Readout.gate_eval_smul, _root_.eval_finset_sum, hH]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [T1 κ t (Finset.mem_range.mp ht), smul_smul, smul_smul, hc]
    congr 1
    ring
  have hWt : ∀ κ t, ActsOff qs (Wf κ ;; V t) A.qubits := fun κ t q hq =>
    actsOff_seq (hWQ κ) (hVQ t) q (hAQ q hq)
  have hbc := bits_closed_form (qs := qs) A P b0 hA0 (fun κ t => Wf κ ;; V t) hWt c
    ((MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ)) r hr hψ₂ A.width le_rfl bs hbs
  have hrd : (windowRound A U P).eval ψ = (windowBits A P A.width).eval
      ((MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ)) := rfl
  rw [hrd, hbc]
  have hw0 : RegEncoding.writeNat A 0 b0 = b0 := by
    have := RegEncoding.writeNat_toNat A b0
    rwa [hA0] at this
  have hcc : c * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ A.width = 1 / (2 : ℂ) ^ (P + A.width) := by
    rw [← coef_merge P A.width, hc]; push_cast; ring
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_one, hw0, smul_smul, hcc]

/-- N13: one window round. -/
theorem window_step {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S)
    (i : ℕ) (hi : i < M) (W : ℕ → Gate) (hW : ∀ κ, Good qs S (Qlist x A M) (W κ))
    (ψ : MState qs) (r : Record) (hr : r.length = windowOffset A i)
    (hψ : ψ r = ∑ κ ∈ Finset.range (2 ^ windowOffset A i),
      ((1 / 2 ^ windowOffset A i : ℂ) * Readout.ph (windowOffset A i) (readoutOfRecord r) κ) •
        qs.eval (W κ) (qs.ket b₀))
    (bs : Record) (hbs : bs.length = (A i).width) :
    (windowRound (A i) (U i) (windowOffset A i)).eval ψ (r ++ bs) =
      ∑ κ ∈ Finset.range (2 ^ windowOffset A i), ∑ t ∈ Finset.range (2 ^ (A i).width),
        ((1 / 2 ^ (windowOffset A i + (A i).width) : ℂ) *
            Readout.ph (windowOffset A i + (A i).width) (readoutOfRecord (r ++ bs))
              (κ * 2 ^ (A i).width + t)) •
          qs.eval (W κ ;; V i t) (qs.ket b₀) := by
  have hAQ : ∀ q ∈ (A i).qubits, q ∈ Qlist x A M := by
    intro q hq
    simp only [Qlist, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨i, hi, hq⟩
  have hSt : ∀ t < 2 ^ (A i).width, S (RegEncoding.writeNat (A i) t b₀) := fun t ht =>
    S_writeNat S (Qlist x A M) H.hUnc (A i) hAQ t ht b₀ (H.hA0 i hi) H.hS
  have key := window_step_core (qs := qs) S (Qlist x A M) (A i) (U i) (V i) (windowOffset A i) b₀
    hAQ (H.hA0 i hi) (H.hU i hi) (H.hV i hi) hSt W (fun κ => (hW κ).1) (fun κ => (hW κ).2)
    ψ r hr (by rw [hψ, Finset.smul_sum]; simp only [smul_smul]) bs hbs
  rw [key, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul]

/-- N15: arithmetic of the digits. -/
theorem wordD_extend (V : ℕ → ℕ → Gate) (A : ℕ → Reg) (i P w κ t : ℕ)
    (hP : windowOffset A i ≤ P) (ht : t < 2 ^ w) :
    wordD V A i (P + w) (κ * 2 ^ w + t) = wordD V A i P κ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hP' : windowOffset A i ≤ P := le_trans (windowOffset_mono A (Nat.le_succ i)) hP
    have hs := windowOffset_succ A i
    simp only [wordD]
    have hle : windowOffset A (i + 1) ≤ P := hP
    have hdig : digit A i (P + w) (κ * 2 ^ w + t) = digit A i P κ := by
      unfold digit
      have e : P + w - windowOffset A (i + 1) = w + (P - windowOffset A (i + 1)) := by omega
      have hdiv : (κ * 2 ^ w + t) / 2 ^ w = κ := by
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ht, Nat.add_zero]
      rw [e, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
    rw [ih hP', hdig]

/-- N15. -/
theorem wordD_succ (V : ℕ → ℕ → Gate) (A : ℕ → Reg) (i κ t : ℕ) (ht : t < 2 ^ (A i).width) :
    wordD V A (i + 1) (windowOffset A (i + 1)) (κ * 2 ^ (A i).width + t) =
      wordD V A i (windowOffset A i) κ ;; V i t := by
  have hs := windowOffset_succ A i
  simp only [wordD]
  have h := wordD_extend V A i (windowOffset A i) (A i).width κ t le_rfl ht
  rw [← hs] at h
  rw [h]
  congr 1
  unfold digit
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- N15b: splitting a sum. -/
theorem sum_split {G : Type*} [AddCommMonoid G] (f : ℕ → G) (a b : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (a + b)), f k =
      ∑ κ ∈ Finset.range (2 ^ a), ∑ t ∈ Finset.range (2 ^ b), f (κ * 2 ^ b + t) := by
  rw [pow_add]
  induction (2 ^ a) with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- N16: the semiclassical branches. -/
theorem sc_branch {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S)
    (i : ℕ) (hi : i ≤ M) (r : Record) (hr : r.length = windowOffset A i) :
    (windowReadout A U i).eval (MState.init (qs.ket b₀)) r =
      ((1 / 2 ^ windowOffset A i : ℂ)) •
        ∑ κ ∈ Finset.range (2 ^ windowOffset A i),
          Readout.ph (windowOffset A i) (readoutOfRecord r) κ •
            qs.eval (wordD V A i (windowOffset A i) κ) (qs.ket b₀) := by
  induction i generalizing r with
  | zero =>
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by simpa [windowOffset] using hr)
    subst hr0
    simp [windowReadout, MState.init, windowOffset, wordD, Readout.ph,
      Shor.W1.Frame.eval_id]
  | succ i ih =>
    have hi' : i < M := by omega
    have hlen : (A i).width + windowOffset A i = windowOffset A (i + 1) := by
      simp [windowOffset, Finset.sum_range_succ, add_comm]
    set P := windowOffset A i with hP
    have hr' : r = r.take P ++ r.drop P := (List.take_append_drop P r).symm
    have hl1 : (r.take P).length = P := by simp; omega
    have hl2 : (r.drop P).length = (A i).width := by simp; omega
    have key := window_step H i hi' (fun κ => wordD V A i P κ)
      (fun κ => good_wordD H i (by omega) P κ)
      ((windowReadout A U i).eval (MState.init (qs.ket b₀))) (r.take P) hl1
      (by
        rw [ih (by omega) _ hl1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [smul_smul])
      (r.drop P) hl2
    rw [← hr'] at key
    simp only [windowReadout, MGate.eval_seq]
    rw [key]
    have e : windowOffset A (i + 1) = windowOffset A i + (A i).width := by omega
    calc _ = (1 / 2 ^ (windowOffset A i + (A i).width) : ℂ) •
          ∑ κ ∈ Finset.range (2 ^ windowOffset A i), ∑ t ∈ Finset.range (2 ^ (A i).width),
            Readout.ph (windowOffset A i + (A i).width) (readoutOfRecord r) (κ * 2 ^ (A i).width + t) •
              qs.eval (wordD V A i (windowOffset A i) κ ;; V i t) (qs.ket b₀) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [smul_smul]
      _ = (1 / 2 ^ (windowOffset A i + (A i).width) : ℂ) •
          ∑ k ∈ Finset.range (2 ^ (windowOffset A i + (A i).width)),
            Readout.ph (windowOffset A i + (A i).width) (readoutOfRecord r) k •
              qs.eval (wordD V A (i + 1) (windowOffset A (i + 1)) k) (qs.ket b₀) := by
          congr 1
          rw [sum_split (fun k => Readout.ph (windowOffset A i + (A i).width) (readoutOfRecord r) k •
              qs.eval (wordD V A (i + 1) (windowOffset A (i + 1)) k) (qs.ket b₀))
            (windowOffset A i) (A i).width]
          refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun t ht => ?_
          rw [wordD_succ V A i κ t (Finset.mem_range.mp ht)]
      _ = _ := by rw [e]

/-- N17: the semiclassical law. -/
theorem sc_law {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S) (o : ℕ) :
    scLaw qs A U M b₀ o =
      if o < 2 ^ windowOffset A M then ‖Fvec qs V A M b₀ o‖ ^ 2 else 0 := by
  unfold scLaw
  set m := windowOffset A M with hm
  by_cases ho : o < 2 ^ m
  · rw [ite_eq_left ho]
    obtain ⟨r₀, hl, hv⟩ := Readout.exists_record_of_lt m o ho
    rw [tsum_eq_single r₀]
    · simp only [hl, hv, and_self, ite_true]
      rw [recordProb, sc_branch H M le_rfl r₀ hl, hv]
      rfl
    · intro r hne
      rw [ite_eq_right_iff]
      rintro ⟨hrl, hrv⟩
      exact absurd (Readout.readoutOfRecord_inj (hrl.trans hl.symm) (hrv.trans hv.symm)) hne
  · rw [ite_eq_right ho]
    have hzero : ∀ r : Record, (if r.length = m ∧ readoutOfRecord r = o then
        recordProb ((windowReadout A U M).eval (MState.init (qs.ket b₀))) r else 0) = 0 := by
      intro r
      rw [ite_eq_right_iff]
      rintro ⟨hrl, hrv⟩
      have := Readout.readoutOfRecord_lt r
      rw [hrl, hrv] at this
      exact absurd this ho
    simp only [hzero, tsum_zero]

/-! ## Layer F: assembly -/

/-- N18. -/
theorem sc_eq_coh {M : ℕ} {A X : ℕ → Reg} {U U' : ℕ → Gate} {V : ℕ → ℕ → Gate} {x : ExtReg}
    {b₀ : qs.Basis} {S : qs.Basis → Prop} (H : WinHyps qs M A X U U' V x b₀ S) (o : ℕ) :
    scLaw qs A U M b₀ o =
      MeasureClass.probMeas (qs := qs) x.active o (qs.eval (coherentWindows x U' M) (qs.ket b₀)) := by
  rw [sc_law H o, coh_law H o]

end Shor.W1.WindowEq

namespace Shor.W1

/-- **VE-P1 / C1: the windowed semiclassical readout equals the coherent IQFT readout** (subspace form). -/
theorem scWindowEqIQFTOn_holds (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : Shor.W1.SCWindowEqIQFTOn qs := by
  intro M A X U U' V x b₀ S hL hw hX hU hU' hV hVpres hUnc hS hdisj hx0 hA0 o
  exact Shor.W1.WindowEq.sc_eq_coh ⟨hL, hw, hX, hU, hU', hV, hVpres, hUnc, hS, hdisj, hx0, hA0⟩ o

/-- The global form (`S = True`). -/
theorem scWindowEqIQFT_holds (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : SCWindowEqIQFT qs :=
  scWindowEqIQFT_of_on qs (scWindowEqIQFTOn_holds qs)

namespace Reference

/-- Reference-name alias (`packages/VE-P1/_judge/Reference.lean`). -/
theorem ve_p1_main (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] : SCWindowEqIQFTOn qs := scWindowEqIQFTOn_holds qs

/-- Reference-name alias. -/
theorem ve_p1_global (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] : SCWindowEqIQFT qs := scWindowEqIQFT_holds qs

end Reference

end Shor.W1

/-- info: 'Shor.W1.scWindowEqIQFTOn_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.scWindowEqIQFTOn_holds

