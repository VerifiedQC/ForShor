import Hybrid.Retained
import ApproxQFT.Model.Bridge
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Registers

/-!
# Frame lemmas in ForShor's model (support for adapter lemma 16)

A gate whose named qubits avoid `q` commutes with `X q`, for every state (`evalG_comm`,
`evalLG_comm`). From this, two transfer lemmas move a statement proved on the states where a
finite list `S` of spectator qubits is zero to every state of a code that does not constrain `S`:

* `ket_eq_of_clean`: equality of two linear maps on the code;
* `norm_le_of_clean`: a homogeneous error bound on the code, with an orthogonality argument
  (each split along one qubit of `S` is a sum of two states with disjoint supports).

The basis lemmas (`flipBit`, `*_flipBit`) are copies of ForShor's
`Readout/Proofs/Locality.lean` (not in this package's prebuilt ForShor closure). The gate-level
lemmas are proved here on ForShor's model `Model.evalG` / `Model.evalLG`, whose primitives are
basis permutations, diagonal phases and register blocks.
-/

namespace Hybrid.Frame

open Shor Model

/-! ## Flipping one basis bit (copied from ForShor `Readout/Proofs/Locality.lean`) -/

section Basis
variable {B : Type*} [RegEncoding B]

/-- `b` with bit `q` flipped. -/
def flipBit (q : ℕ) (b : B) : B :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

theorem not_mem_qubitReg {p q : ℕ} : q ∉ (qubitReg p).qubits ↔ q ≠ p := by
  simp [qubitReg, Reg.singleton]

theorem bit_flipBit_self (q : ℕ) (b : B) :
    RegEncoding.bit q (flipBit q b) = !RegEncoding.bit q b := by
  unfold flipBit
  rw [bit_writeNat_qubitReg q _ b (by split <;> omega)]
  cases RegEncoding.bit q b <;> simp

theorem bit_flipBit_ne {p q : ℕ} (h : p ≠ q) (b : B) :
    RegEncoding.bit p (flipBit q b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg.mpr h)

theorem bit_flipBit (p q : ℕ) (b : B) :
    RegEncoding.bit p (flipBit q b)
      = if p = q then !RegEncoding.bit p b else RegEncoding.bit p b := by
  split_ifs with h
  · subst h; exact bit_flipBit_self p b
  · exact bit_flipBit_ne h b

theorem flipBit_flipBit (q : ℕ) (b : B) : flipBit q (flipBit q b) = b :=
  RegEncoding.basis_ext _ _ fun p => by
    rw [bit_flipBit, bit_flipBit]; split_ifs <;> simp

theorem flipBit_comm (p q : ℕ) (b : B) : flipBit p (flipBit q b) = flipBit q (flipBit p b) :=
  RegEncoding.basis_ext _ _ fun s => by
    rw [bit_flipBit, bit_flipBit, bit_flipBit, bit_flipBit]
    split_ifs <;> subst_vars <;> simp

theorem toNat_congr_bits' (r : Reg) {b b' : B}
    (h : ∀ p ∈ r.qubits, RegEncoding.bit p b = RegEncoding.bit p b') :
    RegEncoding.toNat r b = RegEncoding.toNat r b' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < regSize r
  · rw [← RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩,
      ← RegEncoding.bit_eq_testBit_toNat r b' ⟨i, hi⟩]
    exact h _ (List.getElem_mem _)
  · push Not at hi
    have l1 := RegEncoding.toNat_lt_ASize r b
    have l2 := RegEncoding.toNat_lt_ASize r b'
    rw [ASize] at l1 l2
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by norm_num) hi))]

theorem toNat_flipBit {r : Reg} {q : ℕ} (h : q ∉ r.qubits) (b : B) :
    RegEncoding.toNat r (flipBit q b) = RegEncoding.toNat r b :=
  toNat_congr_bits' r fun p hp => bit_flipBit_ne (fun e : p = q => h (e ▸ hp)) b

theorem writeNat_flipBit {r : Reg} {q : ℕ} (h : q ∉ r.qubits) (v : ℕ) (b : B) :
    RegEncoding.writeNat r v (flipBit q b) = flipBit q (RegEncoding.writeNat r v b) := by
  refine RegEncoding.basis_ext _ _ fun p => ?_
  by_cases hp : p ∈ r.qubits
  · rw [bit_flipBit_ne (fun e : p = q => h (e ▸ hp))]
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ hp
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ hp, bit_flipBit, bit_flipBit,
      RegEncoding.bit_writeNat_out _ _ _ _ hp]

theorem extToInt_flipBit {e : ExtReg} {q : ℕ} (h : q ∉ e.active.qubits) (b : B) :
    extToInt e (flipBit q b) = extToInt e b := by
  simp only [extToInt, ExtReg.toNat, toNat_flipBit h]

theorem not_mem_active {e : ExtReg} {q : ℕ} (h : q ∉ e.ownedQubits) : q ∉ e.active.qubits :=
  fun h' => h (List.mem_append_left _ h')

theorem not_mem_reserve {e : ExtReg} {q : ℕ} (h : q ∉ e.ownedQubits) : q ∉ e.reserve.qubits :=
  fun h' => h (List.mem_append_right _ h')

theorem cnotBasis_flipBit {a t q : ℕ} (ha : q ≠ a) (ht : q ≠ t) (b : B) :
    cnotBasis a t (flipBit q b) = flipBit q (cnotBasis a t b) := by
  unfold cnotBasis
  rw [bit_flipBit_ne (Ne.symm ha), bit_flipBit_ne (Ne.symm ht),
    writeNat_flipBit (not_mem_qubitReg.mpr ht)]
  split_ifs <;> rfl

theorem toffoliBasis_flipBit {a a' t q : ℕ} (ha : q ≠ a) (ha' : q ≠ a') (ht : q ≠ t) (b : B) :
    toffoliBasis a a' t (flipBit q b) = flipBit q (toffoliBasis a a' t b) := by
  unfold toffoliBasis
  rw [bit_flipBit_ne (Ne.symm ha), bit_flipBit_ne (Ne.symm ha'), bit_flipBit_ne (Ne.symm ht),
    writeNat_flipBit (not_mem_qubitReg.mpr ht)]
  split_ifs <;> rfl

theorem cmpGeConstBasis_flipBit {N : ℕ} {data : Reg} {f q : ℕ} (hd : q ∉ data.qubits)
    (hf : q ≠ f) (b : B) :
    cmpGeConstBasis N data f (flipBit q b) = flipBit q (cmpGeConstBasis N data f b) := by
  unfold cmpGeConstBasis
  rw [bit_flipBit_ne (Ne.symm hf), toNat_flipBit hd, writeNat_flipBit (not_mem_qubitReg.mpr hf)]
  split_ifs <;> rfl

theorem csubConstBasis_flipBit {N : ℕ} {data : Reg} {f q : ℕ} (hd : q ∉ data.qubits)
    (hf : q ≠ f) (b : B) :
    csubConstBasis N data f (flipBit q b) = flipBit q (csubConstBasis N data f b) := by
  unfold csubConstBasis
  rw [bit_flipBit_ne (Ne.symm hf), toNat_flipBit hd, writeNat_flipBit hd]
  split_ifs <;> rfl

theorem negateBasis_flipBit {r : ExtReg} {q : ℕ} (h : q ∉ r.active.qubits) (b : B) :
    negateBasis r (flipBit q b) = flipBit q (negateBasis r b) := by
  unfold negateBasis
  rw [extToInt_flipBit h, writeNat_flipBit h]

theorem addScaledBasis_flipBit {d s : ExtReg} {ng : Bool} {sh q : ℕ} (hd : q ∉ d.active.qubits)
    (hs : q ∉ s.active.qubits) (b : B) :
    addScaledBasis d s ng sh (flipBit q b) = flipBit q (addScaledBasis d s ng sh b) := by
  unfold addScaledBasis
  by_cases hdis : ExtReg.ActiveDisjoint d s
  · simp only [hdis, ↓reduceDIte, extToInt_flipBit hd, extToInt_flipBit hs, writeNat_flipBit hd]
  · simp only [hdis, ↓reduceDIte]

theorem shiftLBasis_flipBit {r : ExtReg} {n q : ℕ} (h : q ∉ r.active.qubits) (b : B) :
    shiftLBasis r n (flipBit q b) = flipBit q (shiftLBasis r n b) := by
  unfold shiftLBasis shiftLBasisRaw
  rw [extToInt_flipBit h]
  simp only [ExtReg.toNat, toNat_flipBit h, writeNat_flipBit h]
  split_ifs <;> rfl

theorem shiftRBasis_flipBit {r : ExtReg} {n q : ℕ} (h : q ∉ r.active.qubits) (b : B) :
    shiftRBasis r n (flipBit q b) = flipBit q (shiftRBasis r n b) := by
  unfold shiftRBasis shiftRBasisRaw
  rw [extToInt_flipBit h]
  simp only [ExtReg.toNat, toNat_flipBit h, writeNat_flipBit h]
  split_ifs <;> rfl

theorem signExtendBasis_flipBit {r : ExtReg} {n q : ℕ} (h : q ∉ r.ownedQubits) (b : B) :
    signExtendBasis r n (flipBit q b) = flipBit q (signExtendBasis r n b) := by
  have hn : q ∉ (r.newBits n).qubits := fun h' =>
    not_mem_reserve h (List.mem_of_mem_take h')
  unfold signExtendBasis signExtendNewValue
  rw [extToInt_flipBit (not_mem_active h), toNat_flipBit hn, writeNat_flipBit hn]

theorem radixReverseBasis_flipBit {r : Reg} {m q : ℕ} (h : q ∉ r.qubits) (b : B) :
    radixReverseBasis r m (flipBit q b) = flipBit q (radixReverseBasis r m b) := by
  unfold radixReverseBasis
  split_ifs with hm
  · have hL : q ∉ (splitLeft r ⟨m, hm⟩).qubits := fun h' => h (List.mem_of_mem_take h')
    have hR : q ∉ (splitRight r ⟨m, hm⟩).qubits := fun h' => h (List.mem_of_mem_drop h')
    simp only [toNat_flipBit hL, toNat_flipBit hR, writeNat_flipBit h]
  · rfl

end Basis

/-! ## The model: `X q`, flips and the ideal multiplier -/

theorem flipBit_eq_xBasis (q : ℕ) (b : ModelBasis) : flipBit q b = xBasis q b := by
  funext p
  rw [xBasis_eq]
  change mWriteNat (qubitReg q) (if b q then 0 else 1) b p = _
  by_cases hp : p = q
  · subst hp
    cases h : b p <;> simp [mWriteNat]
  · simp [mWriteNat, hp]

@[simp] theorem flipBit_apply_self (q : ℕ) (b : ModelBasis) : flipBit q b q = !b q :=
  bit_flipBit_self (B := ModelBasis) q b

theorem flipBit_apply_ne {p q : ℕ} (h : p ≠ q) (b : ModelBasis) : flipBit q b p = b p :=
  bit_flipBit_ne (B := ModelBasis) h b

theorem idealCtrlModMulBasis_flipBit {c N ctrl q : ℕ} {data : Reg} (hd : q ∉ data.qubits)
    (hc : q ≠ ctrl) (b : ModelBasis) :
    idealCtrlModMulBasis c N data ctrl (flipBit q b) =
      flipBit q (idealCtrlModMulBasis c N data ctrl b) := by
  have ht : mToNat data (flipBit q b) = mToNat data b := toNat_flipBit (B := ModelBasis) hd b
  have hctl : flipBit q b ctrl = b ctrl := flipBit_apply_ne (Ne.symm hc) b
  have hg : IdealGuard c N data ctrl (flipBit q b) ↔ IdealGuard c N data ctrl b := by
    simp only [IdealGuard, ht]
  unfold idealCtrlModMulBasis
  by_cases h : IdealGuard c N data ctrl b
  · rw [ite_eq_left (hg.mpr h), ite_eq_left h, ht, hctl]
    exact writeNat_flipBit (B := ModelBasis) hd _ b
  · rw [ite_eq_right (fun h' => h (hg.mp h')), ite_eq_right h]

/-- `X q` on the model state space. -/
noncomputable abbrev Xq (q : ℕ) : State ≃ₗᵢ[ℂ] State := permLift (xPerm q)

theorem Xq_ket (q : ℕ) (b : ModelBasis) : Xq q (ket b) = ket (flipBit q b) := by
  rw [permLift_ket, xPerm_apply, flipBit_eq_xBasis]

theorem evalG_X (q : ℕ) : evalG (Gate.X q) = Xq q := rfl

theorem evalLG_X (q : ℕ) : evalLG (LowGate.X q) = Xq q := rfl

theorem Xq_Xq (q : ℕ) (ψ : State) : Xq q (Xq q ψ) = ψ := by
  have h := lift_ext (F := (Xq q).toLinearMap ∘ₗ (Xq q).toLinearMap) (G := LinearMap.id)
    (fun b => by simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_coe, LinearMap.id_apply]; rw [Xq_ket, Xq_ket, flipBit_flipBit])
  exact LinearMap.congr_fun h ψ

/-! ## Commutation with `X q` -/

/-- `U` commutes with `X q` on every state. -/
def Comm (U : State ≃ₗᵢ[ℂ] State) (q : ℕ) : Prop := ∀ ψ, U (Xq q ψ) = Xq q (U ψ)

theorem comm_of_ket {U : State ≃ₗᵢ[ℂ] State} {q : ℕ}
    (h : ∀ b, U (ket (flipBit q b)) = Xq q (U (ket b))) : Comm U q := by
  intro ψ
  have e := lift_ext (F := U.toLinearMap ∘ₗ (Xq q).toLinearMap) (G := (Xq q).toLinearMap ∘ₗ U.toLinearMap)
    (fun b => by
      simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
      rw [Xq_ket]; exact h b)
  exact LinearMap.congr_fun e ψ

theorem comm_refl (q : ℕ) : Comm (LinearIsometryEquiv.refl ℂ State) q := fun _ => rfl

theorem comm_trans {U V : State ≃ₗᵢ[ℂ] State} {q : ℕ} (hU : Comm U q) (hV : Comm V q) :
    Comm (U.trans V) q := fun ψ => by
  simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply]
  rw [hU, hV]

theorem comm_symm {U : State ≃ₗᵢ[ℂ] State} {q : ℕ} (hU : Comm U q) : Comm U.symm q := fun ψ => by
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hU, LinearIsometryEquiv.apply_symm_apply]

theorem comm_perm {σ : Equiv.Perm ModelBasis} {q : ℕ}
    (h : ∀ b, σ (flipBit q b) = flipBit q (σ b)) : Comm (permLift σ) q :=
  comm_of_ket fun b => by rw [permLift_ket, permLift_ket, h, Xq_ket]

theorem comm_diag {φ : ModelBasis → ℂ} {hφ : ∀ b, ‖φ b‖ = 1} {q : ℕ}
    (h : ∀ b, φ (flipBit q b) = φ b) : Comm (diagLift φ hφ) q :=
  comm_of_ket fun b => by rw [diagLift_ket, diagLift_ket, h, map_smul, Xq_ket]

theorem comm_block {r : Reg} {M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ}
    {hM : M ∈ Matrix.unitaryGroup (Fin (ASize r)) ℂ} {q : ℕ} (hq : q ∉ r.qubits) :
    Comm (blockLift r M hM) q :=
  comm_of_ket fun b => by
    have hi : blockIdx r (flipBit q b) = blockIdx r b :=
      Fin.ext (toNat_flipBit (B := ModelBasis) hq b)
    rw [blockLift_ket, blockLift_ket, hi, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, Xq_ket]
    exact congrArg (fun c => M y (blockIdx r b) • ket c)
      (writeNat_flipBit (B := ModelBasis) hq y.1 b)

theorem comm_hadamard {p q : ℕ} (h : q ≠ p) : Comm (hadamardLift p) q := by
  unfold hadamardLift
  exact comm_block (not_mem_qubitReg.mpr h)

/-! ## Named qubits, as finite sets -/

/-- Every qubit a high-level gate names (owned qubits of extension registers; active ones
elsewhere). A finite over-approximation of ForShor's `Gate.qubitSupport`. -/
def gfoot : Gate → Finset ℕ
  | .id => ∅
  | .seq U V => gfoot U ∪ gfoot V
  | .adj U => gfoot U
  | .H q => {q}
  | .X q => {q}
  | .CNOT a t => {a, t}
  | .Toffoli a a' t => {a, a', t}
  | .QFT r => r.active.qubits.toFinset
  | .RadixReverse r _ => r.qubits.toFinset
  | .SignedPhaseProd _ x z => x.active.qubits.toFinset ∪ z.active.qubits.toFinset
  | .CSignedPhaseProd c _ x z => insert c (x.active.qubits.toFinset ∪ z.active.qubits.toFinset)
  | .CmpGeConst _ d _ f => insert f d.active.qubits.toFinset
  | .CSubConst _ d _ f => insert f d.active.qubits.toFinset
  | .ShiftL r _ => r.active.qubits.toFinset
  | .ShiftR r _ => r.active.qubits.toFinset
  | .Negate r => r.active.qubits.toFinset
  | .AddScaled d s _ _ => d.active.qubits.toFinset ∪ s.active.qubits.toFinset
  | .zeroExtend _ _ => ∅
  | .signExtend r _ => r.ownedQubits.toFinset
  | .zeroDealloc _ _ => ∅
  | .signDealloc r _ => r.ownedQubits.toFinset
  | .idealCtrlModMul _ _ data ctrl => insert ctrl data.qubits.toFinset

/-- Every qubit a low-level gate names (ForShor's `LowGate.lowFootprint`, with the owned qubits
of `signExtend`/`signDealloc` registers). -/
def lfoot : LowGate → Finset ℕ
  | .id => ∅
  | .seq U V => lfoot U ∪ lfoot V
  | .adj U => lfoot U
  | .H q => {q}
  | .X q => {q}
  | .Phase q _ => {q}
  | .CNOT a t => {a, t}
  | .Toffoli a a' t => {a, a', t}
  | .ShiftL r _ => r.active.qubits.toFinset
  | .ShiftR r _ => r.active.qubits.toFinset
  | .Negate r => r.active.qubits.toFinset
  | .AddScaled d s _ _ => d.active.qubits.toFinset ∪ s.active.qubits.toFinset
  | .zeroExtend _ _ => ∅
  | .signExtend r _ => r.ownedQubits.toFinset
  | .zeroDealloc _ _ => ∅
  | .signDealloc r _ => r.ownedQubits.toFinset
  | .RadixReverse r _ => r.qubits.toFinset

private theorem nm {q : ℕ} {l : List ℕ} (h : q ∉ l.toFinset) : q ∉ l := fun h' =>
  h (List.mem_toFinset.mpr h')

/-- **Locality of the model's high-level gates.** A gate commutes with `X q` on every state
whenever it names no qubit `q`. -/
theorem evalG_comm (U : Gate) {q : ℕ} (hq : q ∉ gfoot U) : Comm (evalG U) q := by
  induction U with
  | id => exact comm_refl q
  | seq U V ihU ihV =>
    simp only [gfoot, Finset.mem_union, not_or] at hq
    exact comm_trans (ihU hq.1) (ihV hq.2)
  | adj U ih => exact comm_symm (ih hq)
  | H p =>
    exact comm_hadamard (by simpa [gfoot] using hq)
  | X p =>
    exact comm_perm fun b => by
      rw [xPerm_apply, xPerm_apply, ← flipBit_eq_xBasis, ← flipBit_eq_xBasis, flipBit_comm]
  | CNOT a t =>
    simp only [gfoot, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact comm_perm fun b => by
      rw [cnotPerm_apply, cnotPerm_apply]; exact cnotBasis_flipBit hq.1 hq.2 b
  | Toffoli a a' t =>
    simp only [gfoot, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact comm_perm fun b => by
      rw [toffoliPerm_apply, toffoliPerm_apply]; exact toffoliBasis_flipBit hq.1 hq.2.1 hq.2.2 b
  | QFT r => exact comm_block (M := qftMatrix r.width) (hM := qftMatrix_unitary r.width) (nm hq)
  | RadixReverse r m =>
    exact comm_perm fun b => by
      rw [radixReversePerm_apply, radixReversePerm_apply]; exact radixReverseBasis_flipBit (nm hq) b
  | SignedPhaseProd phi x z =>
    simp only [gfoot, Finset.mem_union, not_or] at hq
    exact comm_diag fun b => by
      simp only [phaseProdDiag, extToInt_flipBit (nm hq.1), extToInt_flipBit (nm hq.2)]
  | CSignedPhaseProd c phi x z =>
    simp only [gfoot, Finset.mem_insert, Finset.mem_union, not_or] at hq
    exact comm_diag fun b => by
      simp only [cPhaseProdDiag, phaseProdDiag, extToInt_flipBit (nm hq.2.1),
        extToInt_flipBit (nm hq.2.2), flipBit_apply_ne (Ne.symm hq.1)]
  | CmpGeConst N d s f =>
    simp only [gfoot, Finset.mem_insert, not_or] at hq
    exact comm_perm fun b => by
      rw [cmpGeConstPerm_apply, cmpGeConstPerm_apply]; exact cmpGeConstBasis_flipBit (nm hq.2) hq.1 b
  | CSubConst N d s f =>
    simp only [gfoot, Finset.mem_insert, not_or] at hq
    exact comm_perm fun b => by
      rw [csubConstPerm_apply, csubConstPerm_apply]; exact csubConstBasis_flipBit (nm hq.2) hq.1 b
  | ShiftL r n =>
    exact comm_perm fun b => by
      rw [shiftLPerm_apply, shiftLPerm_apply]; exact shiftLBasis_flipBit (nm hq) b
  | ShiftR r n =>
    exact comm_perm fun b => by
      rw [shiftRPerm_apply, shiftRPerm_apply]; exact shiftRBasis_flipBit (nm hq) b
  | Negate r =>
    exact comm_perm fun b => by
      rw [negatePerm_apply, negatePerm_apply]; exact negateBasis_flipBit (nm hq) b
  | AddScaled d s ng sh =>
    simp only [gfoot, Finset.mem_union, not_or] at hq
    exact comm_perm fun b => by
      rw [addScaledPerm_apply, addScaledPerm_apply]
      exact addScaledBasis_flipBit (nm hq.1) (nm hq.2) b
  | zeroExtend r n => exact comm_refl q
  | signExtend r n =>
    exact comm_perm fun b => by
      rw [signExtendPerm_apply, signExtendPerm_apply]; exact signExtendBasis_flipBit (nm hq) b
  | zeroDealloc r n => exact comm_refl q
  | signDealloc r n =>
    exact comm_perm fun b => by
      rw [signExtendPerm_apply, signExtendPerm_apply]; exact signExtendBasis_flipBit (nm hq) b
  | idealCtrlModMul c N data ctrl =>
    simp only [gfoot, Finset.mem_insert, not_or] at hq
    exact comm_perm fun b => by
      rw [idealCtrlModMulPerm_apply, idealCtrlModMulPerm_apply]
      exact idealCtrlModMulBasis_flipBit (nm hq.2) hq.1 b

/-- **Locality of the model's low-level gates.** -/
theorem evalLG_comm (L : LowGate) {q : ℕ} (hq : q ∉ lfoot L) : Comm (evalLG L) q := by
  induction L with
  | id => exact comm_refl q
  | seq U V ihU ihV =>
    simp only [lfoot, Finset.mem_union, not_or] at hq
    exact comm_trans (ihU hq.1) (ihV hq.2)
  | adj U ih => exact comm_symm (ih hq)
  | H p =>
    exact comm_hadamard (by simpa [lfoot] using hq)
  | X p =>
    exact comm_perm fun b => by
      rw [xPerm_apply, xPerm_apply, ← flipBit_eq_xBasis, ← flipBit_eq_xBasis, flipBit_comm]
  | Phase p θ =>
    have hp : q ≠ p := by simpa [lfoot] using hq
    exact comm_diag fun b => by simp only [lowPhaseDiag, flipBit_apply_ne (Ne.symm hp)]
  | CNOT a t =>
    simp only [lfoot, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact comm_perm fun b => by
      rw [cnotPerm_apply, cnotPerm_apply]; exact cnotBasis_flipBit hq.1 hq.2 b
  | Toffoli a a' t =>
    simp only [lfoot, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    exact comm_perm fun b => by
      rw [toffoliPerm_apply, toffoliPerm_apply]; exact toffoliBasis_flipBit hq.1 hq.2.1 hq.2.2 b
  | ShiftL r n =>
    exact comm_perm fun b => by
      rw [shiftLPerm_apply, shiftLPerm_apply]; exact shiftLBasis_flipBit (nm hq) b
  | ShiftR r n =>
    exact comm_perm fun b => by
      rw [shiftRPerm_apply, shiftRPerm_apply]; exact shiftRBasis_flipBit (nm hq) b
  | Negate r =>
    exact comm_perm fun b => by
      rw [negatePerm_apply, negatePerm_apply]; exact negateBasis_flipBit (nm hq) b
  | AddScaled d s ng sh =>
    simp only [lfoot, Finset.mem_union, not_or] at hq
    exact comm_perm fun b => by
      rw [addScaledPerm_apply, addScaledPerm_apply]
      exact addScaledBasis_flipBit (nm hq.1) (nm hq.2) b
  | zeroExtend r n => exact comm_refl q
  | signExtend r n =>
    exact comm_perm fun b => by
      rw [signExtendPerm_apply, signExtendPerm_apply]; exact signExtendBasis_flipBit (nm hq) b
  | zeroDealloc r n => exact comm_refl q
  | signDealloc r n =>
    exact comm_perm fun b => by
      rw [signExtendPerm_apply, signExtendPerm_apply]; exact signExtendBasis_flipBit (nm hq) b
  | RadixReverse r m =>
    exact comm_perm fun b => by
      rw [radixReversePerm_apply, radixReversePerm_apply]; exact radixReverseBasis_flipBit (nm hq) b

#print axioms evalG_comm
#print axioms evalLG_comm

/-! ## Codes as supports -/

theorem retainedCode_eq_supported (p : ModelBasis → Prop) :
    retainedCode p = Finsupp.supported ℂ ℂ {b | p b} := by
  rw [Finsupp.supported_eq_span_single]
  unfold retainedCode
  congr 1
  ext ψ
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

/-- A state lies in `retainedCode p` iff every basis state it charges satisfies `p`. -/
theorem mem_retainedCode {p : ModelBasis → Prop} {ψ : State} :
    ψ ∈ retainedCode p ↔ ∀ b, ψ b ≠ 0 → p b := by
  rw [retainedCode_eq_supported, Finsupp.mem_supported]
  constructor
  · intro h b hb
    exact h (Finsupp.mem_support_iff.mpr hb)
  · intro h b hb
    exact h b (Finsupp.mem_support_iff.mp hb)

theorem retainedCode_mono {p p' : ModelBasis → Prop} (h : ∀ b, p b → p' b) :
    retainedCode p ≤ retainedCode p' := fun _ hψ =>
  mem_retainedCode.mpr fun b hb => h b (mem_retainedCode.mp hψ b hb)

theorem ket_mem_retainedCode {p : ModelBasis → Prop} {b : ModelBasis} (h : p b) :
    ket b ∈ retainedCode p :=
  Submodule.subset_span ⟨b, h, rfl⟩

theorem Xq_apply (q : ℕ) (ψ : State) (c : ModelBasis) : Xq q ψ c = ψ (flipBit q c) := by
  have e : (Xq q).toLinearMap = Finsupp.lmapDomain ℂ ℂ (flipBit q) := lift_ext fun b => by
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
    rw [Xq_ket, ket, ket, Finsupp.mapDomain_single]
  have h := LinearMap.congr_fun e ψ
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    Finsupp.lmapDomain_apply] at h
  have hinj : Function.Injective (flipBit (B := ModelBasis) q) :=
    Function.LeftInverse.injective (flipBit_flipBit q)
  rw [h, ← Finsupp.mapDomain_apply_of_injective hinj ψ (flipBit q c), flipBit_flipBit]

theorem Xq_mem {p p' : ModelBasis → Prop} (q : ℕ) (h : ∀ b, p b → p' (flipBit q b))
    {ψ : State} (hψ : ψ ∈ retainedCode p) : Xq q ψ ∈ retainedCode p' :=
  mem_retainedCode.mpr fun c hc => by
    rw [Xq_apply] at hc
    simpa [flipBit_flipBit] using h _ (mem_retainedCode.mp hψ _ hc)

theorem inner_eq_zero_of_disjoint {p p' : ModelBasis → Prop} (h : ∀ b, p b → p' b → False)
    {ψ φ : State} (hψ : ψ ∈ retainedCode p) (hφ : φ ∈ retainedCode p') :
    inner ℂ ψ φ = 0 := by
  rw [inner_eq_innerS, innerS]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hpb := mem_retainedCode.mp hψ b (Finsupp.mem_support_iff.mp hb)
  have hφb : φ b = 0 := by
    by_contra hne
    exact h b hpb (mem_retainedCode.mp hφ b hne)
  show _ * φ b = 0
  rw [hφb, mul_zero]

theorem norm_sq_add_of_disjoint {p p' : ModelBasis → Prop} (h : ∀ b, p b → p' b → False)
    {ψ φ : State} (hψ : ψ ∈ retainedCode p) (hφ : φ ∈ retainedCode p') :
    ‖ψ + φ‖ ^ 2 = ‖ψ‖ ^ 2 + ‖φ‖ ^ 2 := by
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) ψ φ
    (inner_eq_zero_of_disjoint h hψ hφ)
  nlinarith [e]

/-! ## Transfer from the spectator-clean states -/

section Transfer

variable (S : List ℕ) (C : ModelBasis → Prop)

/-- Peel the spectators of `L` off a statement about basis states, one qubit at a time: if a
statement holds on the basis states of `C` that are zero on `L ++ R`, and flipping a qubit of `L`
carries it from a basis state to its flip, then it holds on those zero on `R`. -/
private theorem peel {Q : ModelBasis → Prop}
    (hstep : ∀ q ∈ S, ∀ b, C b → b q = true → Q (flipBit q b) → Q b) (hC : ∀ q ∈ S, ∀ b, C b → C (flipBit q b)) :
    ∀ L R : List ℕ, (∀ q ∈ L, q ∈ S) →
      (∀ b, C b → (∀ p ∈ L ++ R, b p = false) → Q b) →
      ∀ b, C b → (∀ p ∈ R, b p = false) → Q b := by
  intro L
  induction L with
  | nil => intro R _ h; simpa using h
  | cons q L ih =>
    intro R hLS h
    apply ih R (fun p hp => hLS p (List.mem_cons_of_mem _ hp))
    intro b hb hcl
    have hq := hLS q List.mem_cons_self
    by_cases hbq : b q = false
    · exact h b hb fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hbq
        · exact hcl p hp
    · have hbt : b q = true := by simpa using hbq
      refine hstep q hq b hb hbt (h _ (hC q hq b hb) fun p hp => ?_)
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hbt]
      · have hpq : p ≠ q := fun e => hbq (e ▸ hcl p hp)
        rw [flipBit_apply_ne hpq]
        exact hcl p hp

/-- **Exactness transfer.** Two linear maps commuting with every `X q`, `q ∈ S`, that agree on
the basis states of `C` zero on `S`, agree on the whole code `C` (when `C` ignores `S`). -/
theorem eq_of_clean (F G : State →ₗ[ℂ] State)
    (hC : ∀ q ∈ S, ∀ b, C b → C (flipBit q b))
    (hF : ∀ q ∈ S, ∀ ψ, F (Xq q ψ) = Xq q (F ψ)) (hG : ∀ q ∈ S, ∀ ψ, G (Xq q ψ) = Xq q (G ψ))
    (h : ∀ b, C b → (∀ q ∈ S, b q = false) → F (ket b) = G (ket b)) :
    ∀ ψ ∈ retainedCode C, F ψ = G ψ := by
  have hk : ∀ b, C b → F (ket b) = G (ket b) := by
    refine fun b hb => peel S C (Q := fun b => F (ket b) = G (ket b)) ?_ hC S [] (fun _ h => h)
      (by simpa using h) b hb (by simp)
    intro q hq b _ _ e
    have hk : ket b = Xq q (ket (flipBit q b)) := by rw [Xq_ket, flipBit_flipBit]
    rw [hk, hF q hq, hG q hq, e]
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, hb, rfl⟩ := hm
    exact hk b hb
  | zero => simp
  | add _ _ _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | smul a _ _ ih => rw [map_smul, map_smul, ih]

/-- **Error transfer.** A linear map `D` commuting with every `X q`, `q ∈ S`, that keeps the
basis states of `C` zero on `S` zero on `S`, and is bounded by `ε` on the `S`-clean part of `C`, is
bounded by `ε` on the whole code `C`. -/
theorem norm_le_of_clean (D : State →ₗ[ℂ] State)
    (hC : ∀ q ∈ S, ∀ b, C b → C (flipBit q b))
    (hD : ∀ q ∈ S, ∀ ψ, D (Xq q ψ) = Xq q (D ψ))
    (hclean : ∀ b, C b → (∀ q ∈ S, b q = false) →
      D (ket b) ∈ retainedCode (fun c => ∀ q ∈ S, c q = false))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ψ ∈ retainedCode (fun b => C b ∧ ∀ q ∈ S, b q = false), ‖D ψ‖ ≤ ε * ‖ψ‖) :
    ∀ ψ ∈ retainedCode C, ‖D ψ‖ ≤ ε * ‖ψ‖ := by
  -- `D` keeps one spectator zero, from any basis state of `C` with that spectator zero
  have hq0 : ∀ q ∈ S, ∀ b, C b → b q = false → D (ket b) ∈ retainedCode (fun c => c q = false) := by
    intro q hq b hb hbq
    refine peel S C (Q := fun b => b q = false → D (ket b) ∈ retainedCode (fun c => c q = false))
      ?_ hC S [] (fun _ h => h) ?_ b hb (by simp) hbq
    · intro p hp b _ hbp hflip hbq'
      have hpq : p ≠ q := fun e => by rw [e, hbq'] at hbp; exact Bool.false_ne_true hbp
      have hk : ket b = Xq p (ket (flipBit p b)) := by rw [Xq_ket, flipBit_flipBit]
      rw [hk, hD p hp]
      refine Xq_mem p (p := fun c => c q = false) (fun c hc => ?_) (hflip ?_)
      · rw [flipBit_apply_ne (Ne.symm hpq)]; exact hc
      · rw [flipBit_apply_ne (Ne.symm hpq)]; exact hbq'
    · intro b hb hcl _
      exact retainedCode_mono (fun c hc => hc q hq) (hclean b hb (by simpa using hcl))
  have hq0' : ∀ q ∈ S, ∀ φ ∈ retainedCode (fun b => C b ∧ b q = false),
      D φ ∈ retainedCode (fun c => c q = false) := by
    intro q hq φ hφ
    induction hφ using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨b, ⟨hb, hbq⟩, rfl⟩ := hm
      exact hq0 q hq b hb hbq
    | zero => simp
    | add _ _ _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
    | smul a _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ a ih
  -- one spectator at a time
  have step : ∀ q ∈ S, ∀ L : List ℕ,
      (∀ ψ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ q :: L, b p = false), ‖D ψ‖ ≤ ε * ‖ψ‖) →
      ∀ ψ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ L, b p = false), ‖D ψ‖ ≤ ε * ‖ψ‖ := by
    intro q hq L hL ψ hψ
    let ψ₀ := ψ.filter (fun b => b q = false)
    let ψ₁ := ψ.filter (fun b => b q = true)
    let φ := Xq q ψ₁
    have e₀ : ∀ b, ψ₀ b = if b q = false then ψ b else 0 := fun b => Finsupp.filter_apply _ _ _
    have e₁ : ∀ b, ψ₁ b = if b q = true then ψ b else 0 := fun b => Finsupp.filter_apply _ _ _
    have hsplit : ψ = ψ₀ + ψ₁ := by
      ext b
      rw [Finsupp.add_apply, e₀, e₁]
      cases b q <;> simp
    have hψ' := mem_retainedCode.mp hψ
    have h₀ : ψ₀ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ q :: L, b p = false) := by
      refine mem_retainedCode.mpr fun b hb => ?_
      rw [e₀] at hb
      by_cases hbq : b q = false
      · rw [ite_eq_left hbq] at hb
        obtain ⟨hC', hcl⟩ := hψ' b hb
        exact ⟨hC', fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hbq
          · exact hcl p hp⟩
      · rw [ite_eq_right hbq] at hb; exact absurd rfl hb
    have h₁ : φ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ q :: L, b p = false) := by
      refine mem_retainedCode.mpr fun c hc => ?_
      rw [Xq_apply, e₁] at hc
      by_cases hcq : flipBit q c q = true
      · rw [ite_eq_left hcq] at hc
        obtain ⟨hC', hcl⟩ := hψ' _ hc
        have hcq' : c q = false := by simpa using hcq
        refine ⟨by simpa [flipBit_flipBit] using hC q hq _ hC', fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hcq'
        · by_cases hpq : p = q
          · rw [hpq]; exact hcq'
          · rw [← flipBit_apply_ne hpq c]; exact hcl p hp
      · rw [ite_eq_right hcq] at hc; exact absurd rfl hc
    have hψ₁ : ψ₁ = Xq q φ := (Xq_Xq q ψ₁).symm
    have hsub : ∀ φ', φ' ∈ retainedCode (fun b => C b ∧ ∀ p ∈ q :: L, b p = false) →
        φ' ∈ retainedCode (fun b => C b ∧ b q = false) :=
      fun φ' h' => retainedCode_mono (fun b hb => ⟨hb.1, hb.2 q List.mem_cons_self⟩) h'
    have hD₀ := hq0' q hq ψ₀ (hsub ψ₀ h₀)
    have hD₁ : Xq q (D φ) ∈ retainedCode (fun c => c q = true) :=
      Xq_mem q (p := fun c => c q = false) (fun c hc => by simp [hc]) (hq0' q hq φ (hsub φ h₁))
    have hdis : ∀ b : ModelBasis, b q = false → b q = true → False := fun _ h h' => by
      rw [h] at h'; exact Bool.false_ne_true h'
    have hψ₀' : ψ₀ ∈ retainedCode (fun b => b q = false) :=
      retainedCode_mono (fun b hb => hb.2 q List.mem_cons_self) h₀
    have hψ₁' : ψ₁ ∈ retainedCode (fun b => b q = true) := mem_retainedCode.mpr fun b hb => by
      rw [e₁] at hb
      by_contra hne
      rw [ite_eq_right hne] at hb
      exact hb rfl
    have nψ : ‖ψ‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 := by
      rw [hsplit]; exact norm_sq_add_of_disjoint hdis hψ₀' hψ₁'
    have nD : ‖D ψ‖ ^ 2 = ‖D ψ₀‖ ^ 2 + ‖D φ‖ ^ 2 := by
      rw [hsplit, map_add, hψ₁, hD q hq, norm_sq_add_of_disjoint hdis hD₀ hD₁,
        LinearIsometryEquiv.norm_map]
    have nφ : ‖φ‖ = ‖ψ₁‖ := LinearIsometryEquiv.norm_map _ _
    have b₀ := hL ψ₀ h₀
    have b₁ := hL φ h₁
    rw [nφ] at b₁
    have hn0 := norm_nonneg (D ψ₀)
    have hn1 := norm_nonneg (D φ)
    have hsq : ‖D ψ‖ ^ 2 ≤ (ε * ‖ψ‖) ^ 2 := by
      rw [nD, mul_pow, nψ]
      nlinarith [mul_le_mul b₀ b₀ hn0 (by positivity), mul_le_mul b₁ b₁ hn1 (by positivity)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have main : ∀ L R : List ℕ, (∀ q ∈ L, q ∈ S) →
      (∀ ψ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ L ++ R, b p = false), ‖D ψ‖ ≤ ε * ‖ψ‖) →
      ∀ ψ ∈ retainedCode (fun b => C b ∧ ∀ p ∈ R, b p = false), ‖D ψ‖ ≤ ε * ‖ψ‖ := by
    intro L
    induction L with
    | nil => intro R _ h; simpa using h
    | cons q L ih =>
      intro R hLS hh
      exact ih R (fun p hp => hLS p (List.mem_cons_of_mem _ hp))
        (step q (hLS q List.mem_cons_self) (L ++ R) hh)
  intro ψ hψ
  refine main S [] (fun _ h => h) (by simpa using h) ψ ?_
  exact retainedCode_mono (fun b hb => ⟨hb, by simp⟩) hψ

end Transfer

#print axioms eq_of_clean
#print axioms norm_le_of_clean

end Hybrid.Frame
