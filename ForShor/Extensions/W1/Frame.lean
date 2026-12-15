/-
Provenance (W1 port, frame): verbatim copy of
`projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Frame.lean`
(repository `extensions/shortdlp_submissions`, file commit a335b6c, HEAD 6fb11a4; written against ForShor a4628e5),
with the namespace `ShortDLPBridge.Frame` renamed `Shor.W1.Frame`. No proof changed.
-/
import ForShor.ShorVerification.Framework.Semantics.GateSemantics
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Registers
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# Frame lemmas for ForShor's high-level `Gate` language

For every gate `G` without `idealCtrlModMul`:

* `eval_frame`: `G` sends a basis ket `|b⟩` into the span of the kets that agree with `b` off
  `G.writes` (the qubits `G` may change);
* `eval_adj_right_inv`: `eval (adj G)` is a two-sided inverse of `eval G` (ForShor only states
  the left-inverse law `eval_adj_apply`);
* `eval_X_comm`: `G` commutes with `X q` for every `q` outside `G.support = G.writes ++ G.reads`;
* `cleanClosure_eval`: `G` preserves `CleanClosure P` for every `P` that only looks at qubits
  outside `G.writes`.

Compiled like `PTPJoin.lean`: bare `lean` against the read-only ForShor `a4628e5` build.
-/

namespace Shor
namespace Gate

/-- The qubits a gate may change. Backed by `eval_frame` for every gate with `noIdeal`; the entry
for `idealCtrlModMul` (whose ForShor ket law holds only for data below `N`) is a convention that no
lemma here uses. -/
def writes : Gate → List ℕ
  | .id => []
  | .seq a b => a.writes ++ b.writes
  | .adj a => a.writes
  | .H q => [q]
  | .X q => [q]
  | .CNOT _ t => [t]
  | .Toffoli _ _ t => [t]
  | .QFT r => r.active.qubits
  | .RadixReverse r _ => r.qubits
  | .SignedPhaseProd _ _ _ => []
  | .CSignedPhaseProd _ _ _ _ => []
  | .CmpGeConst _ _ _ flag => [flag]
  | .CSubConst _ data _ _ => data.active.qubits
  | .ShiftL r _ => r.active.qubits
  | .ShiftR r _ => r.active.qubits
  | .Negate r => r.active.qubits
  | .AddScaled dst _ _ _ => dst.active.qubits
  | .zeroExtend _ _ => []
  | .signExtend r n => (r.newBits n).qubits
  | .zeroDealloc _ _ => []
  | .signDealloc r n => (r.newBits n).qubits
  | .idealCtrlModMul _ _ data _ => data.qubits

/-- The qubits, other than `writes`, that a gate's ket law reads. -/
def reads : Gate → List ℕ
  | .id => []
  | .seq a b => a.reads ++ b.reads
  | .adj a => a.reads
  | .H _ => []
  | .X _ => []
  | .CNOT c _ => [c]
  | .Toffoli c₁ c₂ _ => [c₁, c₂]
  | .QFT _ => []
  | .RadixReverse _ _ => []
  | .SignedPhaseProd _ x z => x.active.qubits ++ z.active.qubits
  | .CSignedPhaseProd c _ x z => c :: (x.active.qubits ++ z.active.qubits)
  | .CmpGeConst _ data _ _ => data.active.qubits
  | .CSubConst _ _ _ flag => [flag]
  | .ShiftL _ _ => []
  | .ShiftR _ _ => []
  | .Negate _ => []
  | .AddScaled _ src _ _ => src.active.qubits
  | .zeroExtend _ _ => []
  | .signExtend r _ => r.active.qubits
  | .zeroDealloc _ _ => []
  | .signDealloc r _ => r.active.qubits
  | .idealCtrlModMul _ _ data ctrl => ctrl :: data.qubits

/-- Every qubit a gate touches. -/
def support (G : Gate) : List ℕ := G.writes ++ G.reads

/-- No `idealCtrlModMul` occurs in the gate. -/
def noIdeal : Gate → Bool
  | .seq a b => a.noIdeal && b.noIdeal
  | .adj a => a.noIdeal
  | .idealCtrlModMul _ _ _ _ => false
  | _ => true

/-- `X q₁ ;; X q₂ ;; … ;; id`. -/
def xs : List ℕ → Gate
  | [] => .id
  | q :: l => .X q ;; xs l

end Gate
end Shor

namespace Shor.W1.Frame

open Shor

/-! ## Basis-level lemmas -/

section Basis

variable {Basis : Type*} [RegEncoding Basis]

/-- `b'` agrees with `b` off `S`. -/
def Agree (S : List ℕ) (b b' : Basis) : Prop :=
  ∀ q, q ∉ S → RegEncoding.bit q b' = RegEncoding.bit q b

theorem Agree.refl (S : List ℕ) (b : Basis) : Agree S b b := fun _ _ => rfl

theorem Agree.symm {S : List ℕ} {b b' : Basis} (h : Agree S b b') : Agree S b' b :=
  fun q hq => (h q hq).symm

theorem Agree.trans {S : List ℕ} {b b' b'' : Basis} (h : Agree S b b') (h' : Agree S b' b'') :
    Agree S b b'' := fun q hq => (h' q hq).trans (h q hq)

theorem Agree.mono {S T : List ℕ} {b b' : Basis} (hST : S ⊆ T) (h : Agree S b b') :
    Agree T b b' := fun q hq => h q (fun hS => hq (hST hS))

theorem agree_writeNat (r : Reg) (v : ℕ) (b : Basis) :
    Agree r.qubits b (RegEncoding.writeNat r v b) :=
  fun q hq => RegEncoding.bit_writeNat_out r v b q hq

/-- A register's value is determined by its own qubits. -/
theorem toNat_congr (r : Reg) {b b' : Basis}
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = RegEncoding.bit q b') :
    RegEncoding.toNat r b = RegEncoding.toNat r b' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < regSize r
  · have e1 := RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩
    have e2 := RegEncoding.bit_eq_testBit_toNat r b' ⟨i, hi⟩
    rw [← e1, ← e2]
    exact h _ (List.getElem_mem _)
  · push Not at hi
    have l1 := RegEncoding.toNat_lt_ASize r b
    have l2 := RegEncoding.toNat_lt_ASize r b'
    rw [ASize] at l1 l2
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by norm_num) hi))]

theorem extToInt_congr (e : ExtReg) {b b' : Basis}
    (h : ∀ q ∈ e.active.qubits, RegEncoding.bit q b = RegEncoding.bit q b') :
    extToInt e b = extToInt e b' := by
  unfold extToInt ExtReg.toNat
  rw [toNat_congr e.active h]

/-- `writeNat r v` commutes with any change of `b` outside `r`: two bases that agree off a set
`S` disjoint from `r` still agree off `S` after writing `v` into `r`, and writing into `r` is
determined by the bits outside `r`. -/
theorem writeNat_congr_out (r : Reg) (v : ℕ) {b b' : Basis}
    (h : ∀ q, q ∉ r.qubits → RegEncoding.bit q b = RegEncoding.bit q b') :
    ∀ q, q ∉ r.qubits →
      RegEncoding.bit q (RegEncoding.writeNat r v b) =
        RegEncoding.bit q (RegEncoding.writeNat r v b') := by
  intro q hq
  rw [RegEncoding.bit_writeNat_out r v b q hq, RegEncoding.bit_writeNat_out r v b' q hq]
  exact h q hq

/-- Writing the same value into the same register preserves agreement off any `S`. -/
theorem Agree.writeNat {S : List ℕ} {b b' : Basis} (h : Agree S b b') (r : Reg) (v : ℕ) :
    Agree S (RegEncoding.writeNat r v b) (RegEncoding.writeNat r v b') := by
  intro q hq
  by_cases hr : q ∈ r.qubits
  · exact RegEncoding.bit_writeNat_in r v b' b q hr
  · rw [RegEncoding.bit_writeNat_out r v b q hr, RegEncoding.bit_writeNat_out r v b' q hr]
    exact h q hq

/-! ### Flipping one qubit -/

/-- The basis map of `X q`. -/
def flipB (q : ℕ) (b : Basis) : Basis :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

theorem not_mem_qubitReg {p q : ℕ} (h : p ≠ q) : p ∉ (qubitReg q).qubits := by
  simpa [qubitReg, Reg.singleton] using h

theorem bit_flipB_ne {p q : ℕ} (h : p ≠ q) (b : Basis) :
    RegEncoding.bit p (flipB q b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg h)

theorem bit_flipB_self (q : ℕ) (b : Basis) :
    RegEncoding.bit q (flipB q b) = !RegEncoding.bit q b := by
  unfold flipB
  rw [bit_writeNat_qubitReg _ _ _ (by split <;> norm_num)]
  cases RegEncoding.bit q b <;> rfl

theorem toNat_flipB {q : ℕ} {r : Reg} (h : q ∉ r.qubits) (b : Basis) :
    RegEncoding.toNat r (flipB q b) = RegEncoding.toNat r b :=
  toNat_congr r fun p hp => bit_flipB_ne (by rintro rfl; exact h hp) b

theorem extToNat_flipB {q : ℕ} {e : ExtReg} (h : q ∉ e.active.qubits) (b : Basis) :
    ExtReg.toNat e (flipB q b) = ExtReg.toNat e b :=
  toNat_flipB h b

theorem extToInt_flipB {q : ℕ} {e : ExtReg} (h : q ∉ e.active.qubits) (b : Basis) :
    extToInt e (flipB q b) = extToInt e b :=
  extToInt_congr e fun p hp => bit_flipB_ne (by rintro rfl; exact h hp) b

theorem writeNat_flipB {q : ℕ} {W : Reg} (h : q ∉ W.qubits) (v : ℕ) (b : Basis) :
    RegEncoding.writeNat W v (flipB q b) = flipB q (RegEncoding.writeNat W v b) := by
  unfold flipB
  rw [RegEncoding.bit_writeNat_out W v b q h]
  refine writeNat_comm_of_disjoint W (qubitReg q) ?_ _ _ _
  intro a ha hb
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hb
  subst hb
  exact h ha

end Basis

/-! ## Local subspaces -/

section Local

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- The span of the kets agreeing with `b` off `S`. -/
def Local (S : List ℕ) (b : qs.Basis) : Submodule ℂ qs.State :=
  Submodule.span ℂ {ψ | ∃ b', Agree S b b' ∧ ψ = qs.ket b'}

variable {qs}

theorem ket_mem_local {S : List ℕ} {b b' : qs.Basis} (h : Agree S b b') :
    qs.ket b' ∈ Local qs S b :=
  Submodule.subset_span ⟨b', h, rfl⟩

theorem local_le_of_agree {S T : List ℕ} {b b' : qs.Basis} (hST : S ⊆ T) (h : Agree T b b') :
    Local qs S b' ≤ Local qs T b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b'', h', rfl⟩
  exact ket_mem_local (h.trans (h'.mono hST))

theorem local_mono {S T : List ℕ} (hST : S ⊆ T) (b : qs.Basis) :
    Local qs S b ≤ Local qs T b :=
  local_le_of_agree hST (Agree.refl T b)

theorem agree_set_finite (S : List ℕ) (b : qs.Basis) : {b' | Agree S b b'}.Finite := by
  classical
  let f : qs.Basis → ({q // q ∈ S.toFinset} → Bool) := fun b' q => RegEncoding.bit q.1 b'
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro b₁ h₁ b₂ h₂ he
  have h₁ : Agree S b b₁ := h₁
  have h₂ : Agree S b b₂ := h₂
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ S
  · exact congrFun he ⟨q, List.mem_toFinset.mpr hq⟩
  · rw [h₁ q hq, h₂ q hq]

instance local_finiteDimensional (S : List ℕ) (b : qs.Basis) :
    FiniteDimensional ℂ (Local qs S b) := by
  have hset : {ψ | ∃ b', Agree S b b' ∧ ψ = qs.ket b'} = qs.ket '' {b' | Agree S b b'} := by
    ext ψ
    constructor
    · rintro ⟨b', h, rfl⟩
      exact ⟨b', h, rfl⟩
    · rintro ⟨b', h, rfl⟩
      exact ⟨b', h, rfl⟩
  unfold Local
  rw [hset]
  exact FiniteDimensional.span_of_finite ℂ ((agree_set_finite S b).image _)

/-- Membership in a local space around a `P`-clean ket, with `P` invariant under agreement off
`S`, gives `CleanClosure P`. -/
theorem cleanClosure_of_mem_local {P : qs.Basis → Prop} {S : List ℕ} {b : qs.Basis}
    (hP : ∀ b₁ b₂, Agree S b₁ b₂ → (P b₁ ↔ P b₂)) (hb : P b) {ψ : qs.State}
    (hψ : ψ ∈ Local qs S b) : CleanClosure P ψ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', hb', rfl⟩ := hx
    exact CleanClosure.ket b' ((hP b b' hb').mp hb)
  | zero => exact CleanClosure.zero
  | add x y _ _ hx hy => exact CleanClosure.add hx hy
  | smul a x _ hx => exact CleanClosure.smul a hx

end Local

/-! ## Evaluation as a linear map -/

section Eval

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_add (G : Gate) (ψ φ : qs.State) : qs.eval G (ψ + φ) = qs.eval G ψ + qs.eval G φ :=
  GateSemanticsCore.eval_add G ψ φ

theorem eval_smul (G : Gate) (a : ℂ) (ψ : qs.State) : qs.eval G (a • ψ) = a • qs.eval G ψ :=
  GateSemanticsCore.eval_smul G a ψ

theorem eval_id (ψ : qs.State) : qs.eval Gate.id ψ = ψ := GateSemanticsCore.eval_id ψ

theorem eval_seq (A B : Gate) (ψ : qs.State) : qs.eval (A ;; B) ψ = qs.eval B (qs.eval A ψ) :=
  GateSemanticsCore.eval_seq A B ψ

theorem eval_adj_apply (G : Gate) (ψ : qs.State) : qs.eval (Gate.adj G) (qs.eval G ψ) = ψ :=
  GateSemanticsCore.eval_adj_apply G ψ

/-- `qs.eval G` as a linear map. -/
noncomputable def evalL (G : Gate) : qs.State →ₗ[ℂ] qs.State where
  toFun := qs.eval G
  map_add' := eval_add G
  map_smul' := eval_smul G

@[simp] theorem evalL_apply (G : Gate) (ψ : qs.State) : evalL G ψ = qs.eval G ψ := rfl

theorem eval_zero (G : Gate) : qs.eval G (0 : qs.State) = 0 := (evalL G).map_zero

theorem eval_sum {ι : Type*} (G : Gate) (s : Finset ι) (f : ι → qs.State) :
    qs.eval G (∑ i ∈ s, f i) = ∑ i ∈ s, qs.eval G (f i) :=
  map_sum (evalL G) f s

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] in
/-- Two linear maps that agree on kets are equal. -/
theorem linearMap_ext_ket {f g : qs.State →ₗ[ℂ] qs.State}
    (h : ∀ b, f (qs.ket b) = g (qs.ket b)) : f = g := by
  ext ψ
  refine qs.state_induction (fun ψ => f ψ = g ψ) ?_ ?_ ?_ h ψ
  · simp
  · intro ψ φ h1 h2
    simp [h1, h2]
  · intro a ψ h1
    simp [h1]

theorem eval_comm_of_ket {G K : Gate}
    (h : ∀ b, qs.eval G (qs.eval K (qs.ket b)) = qs.eval K (qs.eval G (qs.ket b)))
    (ψ : qs.State) : qs.eval G (qs.eval K ψ) = qs.eval K (qs.eval G ψ) := by
  have := linearMap_ext_ket (f := (evalL G).comp (evalL K)) (g := (evalL K).comp (evalL G)) h
  exact congrArg (fun f : qs.State →ₗ[ℂ] qs.State => f ψ) this

theorem eval_mem_local_of_kets {G : Gate} {S : List ℕ} {b : qs.Basis}
    (h : ∀ b', Agree S b b' → qs.eval G (qs.ket b') ∈ Local qs S b) :
    ∀ ψ ∈ Local qs S b, qs.eval G ψ ∈ Local qs S b := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', hb', rfl⟩ := hx
    exact h b' hb'
  | zero => rw [eval_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [eval_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [eval_smul]; exact Submodule.smul_mem _ _ hx

theorem eval_local_of_ketFrame {G : Gate}
    (hk : ∀ b : qs.Basis, qs.eval G (qs.ket b) ∈ Local qs G.writes b)
    {S : List ℕ} (hS : G.writes ⊆ S) {b : qs.Basis} {ψ : qs.State} (hψ : ψ ∈ Local qs S b) :
    qs.eval G ψ ∈ Local qs S b :=
  eval_mem_local_of_kets (fun b' hb' => local_le_of_agree hS hb' (hk b')) ψ hψ

/-- An evaluation that maps a local space into itself maps it onto itself. -/
theorem surj_of_local {A : Gate} {S : List ℕ} {b : qs.Basis}
    (hA : ∀ ψ ∈ Local qs S b, qs.eval A ψ ∈ Local qs S b) :
    ∀ ψ ∈ Local qs S b, ∃ φ ∈ Local qs S b, qs.eval A φ = ψ := by
  intro ψ hψ
  let f : Local qs S b →ₗ[ℂ] Local qs S b := (evalL A).restrict (fun x hx => hA x hx)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h1 : qs.eval A x.1 = qs.eval A y.1 := congrArg Subtype.val hxy
    have := congrArg (qs.eval (Gate.adj A)) h1
    rwa [eval_adj_apply, eval_adj_apply] at this
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨ψ, hψ⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

end Eval

/-! ## Basis maps change only their written qubits -/

section BasisAgree

variable {Basis : Type*} [RegEncoding Basis]

theorem agree_flipB (q : ℕ) (b : Basis) : Agree [q] b (flipB q b) :=
  agree_writeNat (qubitReg q) _ b

theorem agree_cnotBasis (c t : ℕ) (b : Basis) : Agree [t] b (cnotBasis c t b) := by
  unfold cnotBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat (qubitReg t) _ b

theorem agree_toffoliBasis (c₁ c₂ t : ℕ) (b : Basis) : Agree [t] b (toffoliBasis c₁ c₂ t b) := by
  unfold toffoliBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat (qubitReg t) _ b

theorem agree_radixReverseBasis (r : Reg) (m : ℕ) (b : Basis) :
    Agree r.qubits b (radixReverseBasis r m b) := by
  unfold radixReverseBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat r _ b

theorem agree_cmpGeConstBasis (N : ℕ) (data : Reg) (flag : ℕ) (b : Basis) :
    Agree [flag] b (cmpGeConstBasis N data flag b) := by
  unfold cmpGeConstBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat (qubitReg flag) _ b

theorem agree_csubConstBasis (N : ℕ) (data : Reg) (flag : ℕ) (b : Basis) :
    Agree data.qubits b (csubConstBasis N data flag b) := by
  unfold csubConstBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat data _ b

theorem agree_shiftLBasis (r : ExtReg) (n : ℕ) (b : Basis) :
    Agree r.active.qubits b (shiftLBasis r n b) := by
  unfold shiftLBasis shiftLBasisRaw
  dsimp only
  split_ifs
  · exact agree_writeNat r.active _ b
  · exact agree_writeNat r.active _ b

theorem agree_shiftRBasis (r : ExtReg) (n : ℕ) (b : Basis) :
    Agree r.active.qubits b (shiftRBasis r n b) := by
  unfold shiftRBasis shiftRBasisRaw
  split_ifs
  · exact agree_writeNat r.active _ b
  · exact agree_writeNat r.active _ b

theorem agree_negateBasis (r : ExtReg) (b : Basis) :
    Agree r.active.qubits b (negateBasis r b) :=
  agree_writeNat r.active _ b

theorem agree_addScaledBasis (dst src : ExtReg) (neg : Bool) (sh : ℕ) (b : Basis) :
    Agree dst.active.qubits b (addScaledBasis dst src neg sh b) := by
  unfold addScaledBasis
  split_ifs <;> first | exact Agree.refl _ b | exact agree_writeNat dst.active _ b

theorem agree_signExtendBasis (r : ExtReg) (n : ℕ) (b : Basis) :
    Agree (r.newBits n).qubits b (signExtendBasis r n b) :=
  agree_writeNat (r.newBits n) _ b

end BasisAgree

/-! ## Lemma 4: the frame property -/

section FrameProof

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_X_ket' (q : ℕ) (b : qs.Basis) :
    qs.eval (Gate.X q) (qs.ket b) = qs.ket (flipB q b) :=
  PauliXSemantics.eval_X_ket q b

theorem frame_basis {G : Gate} {W : List ℕ} {f : qs.Basis → qs.Basis}
    (hG : ∀ b, qs.eval G (qs.ket b) = qs.ket (f b)) (hf : ∀ b, Agree W b (f b)) (b : qs.Basis) :
    qs.eval G (qs.ket b) ∈ Local qs W b := by
  rw [hG]
  exact ket_mem_local (hf b)

theorem frame_H (q : ℕ) (b : qs.Basis) : qs.eval (Gate.H q) (qs.ket b) ∈ Local qs [q] b := by
  rw [HadamardSemantics.eval_H_ket]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (ket_mem_local (agree_writeNat (qubitReg q) _ b))
    (Submodule.smul_mem _ _ (ket_mem_local (agree_writeNat (qubitReg q) _ b))))

theorem frame_QFT (r : ExtReg) (b : qs.Basis) :
    qs.eval (Gate.QFT r) (qs.ket b) ∈ Local qs r.active.qubits b := by
  rw [QFTSemantics.eval_QFT_ket]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
  exact Submodule.smul_mem _ _ (ket_mem_local (agree_writeNat r.active _ b))

theorem frame_SignedPhaseProd (phi : Angle) (x z : ExtReg) (b : qs.Basis) :
    qs.eval (Gate.SignedPhaseProd phi x z) (qs.ket b) ∈ Local qs [] b := by
  rw [PhaseSemantics.eval_SignedPhaseProd_ket]
  exact Submodule.smul_mem _ _ (ket_mem_local (Agree.refl _ _))

theorem frame_CSignedPhaseProd (c : ℕ) (phi : Angle) (x z : ExtReg) (b : qs.Basis) :
    qs.eval (Gate.CSignedPhaseProd c phi x z) (qs.ket b) ∈ Local qs [] b := by
  rw [PhaseSemantics.eval_CSignedPhaseProd_ket]
  split
  · exact Submodule.smul_mem _ _ (ket_mem_local (Agree.refl _ _))
  · exact ket_mem_local (Agree.refl _ _)

theorem frame_zeroExtend (r : ExtReg) (n : ℕ) (b : qs.Basis) :
    qs.eval (Gate.zeroExtend r n) (qs.ket b) ∈ Local qs [] b := by
  rw [ExtensionSemantics.eval_zeroExtend]
  exact ket_mem_local (Agree.refl _ _)

theorem frame_zeroDealloc (r : ExtReg) (n : ℕ) (b : qs.Basis) :
    qs.eval (Gate.zeroDealloc r n) (qs.ket b) ∈ Local qs [] b := by
  rw [ExtensionSemantics.eval_zeroDealloc]
  exact ket_mem_local (Agree.refl _ _)

/-- **Lemma 4, invariance form.** A gate without `idealCtrlModMul` maps every local space
`Local qs S b` with `G.writes ⊆ S` into itself. -/
theorem eval_local (G : Gate) (hG : G.noIdeal = true) {S : List ℕ} (hS : G.writes ⊆ S)
    {b : qs.Basis} {ψ : qs.State} (hψ : ψ ∈ Local qs S b) :
    qs.eval G ψ ∈ Local qs S b := by
  induction G generalizing S b ψ with
  | id => rwa [eval_id]
  | seq A B ihA ihB =>
    simp only [Gate.noIdeal, Bool.and_eq_true] at hG
    simp only [Gate.writes, List.append_subset] at hS
    rw [eval_seq]
    exact ihB hG.2 hS.2 (ihA hG.1 hS.1 hψ)
  | adj A ih =>
    obtain ⟨φ, hφ, rfl⟩ := surj_of_local (fun χ hχ => ih hG hS hχ) ψ hψ
    rwa [eval_adj_apply]
  | H q => exact eval_local_of_ketFrame (G := (Gate.H q)) (frame_H q) hS hψ
  | X q =>
    exact eval_local_of_ketFrame (G := (Gate.X q)) (frame_basis (eval_X_ket' q) (agree_flipB q)) hS hψ
  | CNOT c t =>
    exact eval_local_of_ketFrame (G := (Gate.CNOT c t))
      (frame_basis (ClassicalReversibleSemantics.eval_CNOT_ket c t) (agree_cnotBasis c t)) hS hψ
  | Toffoli c₁ c₂ t =>
    exact eval_local_of_ketFrame (G := (Gate.Toffoli c₁ c₂ t))
      (frame_basis (ClassicalReversibleSemantics.eval_Toffoli_ket c₁ c₂ t)
        (agree_toffoliBasis c₁ c₂ t)) hS hψ
  | QFT r => exact eval_local_of_ketFrame (G := (Gate.QFT r)) (frame_QFT r) hS hψ
  | RadixReverse r m =>
    exact eval_local_of_ketFrame (G := (Gate.RadixReverse r m))
      (frame_basis (RadixReverseSemantics.eval_RadixReverse_ket_total r m)
        (agree_radixReverseBasis r m)) hS hψ
  | SignedPhaseProd phi x z =>
    exact eval_local_of_ketFrame (G := (Gate.SignedPhaseProd phi x z)) (frame_SignedPhaseProd phi x z) hS hψ
  | CSignedPhaseProd c phi x z =>
    exact eval_local_of_ketFrame (G := (Gate.CSignedPhaseProd c phi x z)) (frame_CSignedPhaseProd c phi x z) hS hψ
  | CmpGeConst N data scratch flag =>
    exact eval_local_of_ketFrame (G := (Gate.CmpGeConst N data scratch flag))
      (frame_basis (ModularArithmeticSemantics.eval_CmpGeConst_ket N data scratch flag)
        (agree_cmpGeConstBasis N data.active flag)) hS hψ
  | CSubConst N data scratch flag =>
    exact eval_local_of_ketFrame (G := (Gate.CSubConst N data scratch flag))
      (frame_basis (ModularArithmeticSemantics.eval_CSubConst_ket N data scratch flag)
        (agree_csubConstBasis N data.active flag)) hS hψ
  | ShiftL r n =>
    exact eval_local_of_ketFrame (G := (Gate.ShiftL r n))
      (frame_basis (ArithmeticSemantics.eval_ShiftL_ket_total r n) (agree_shiftLBasis r n)) hS hψ
  | ShiftR r n =>
    exact eval_local_of_ketFrame (G := (Gate.ShiftR r n))
      (frame_basis (ArithmeticSemantics.eval_ShiftR_ket_total r n) (agree_shiftRBasis r n)) hS hψ
  | Negate r =>
    exact eval_local_of_ketFrame (G := (Gate.Negate r))
      (frame_basis (ArithmeticSemantics.eval_Negate_ket_total r) (agree_negateBasis r)) hS hψ
  | AddScaled dst src neg sh =>
    exact eval_local_of_ketFrame (G := (Gate.AddScaled dst src neg sh))
      (frame_basis (ArithmeticSemantics.eval_AddScaled_ket_total dst src neg sh)
        (agree_addScaledBasis dst src neg sh)) hS hψ
  | zeroExtend r n => exact eval_local_of_ketFrame (G := (Gate.zeroExtend r n)) (frame_zeroExtend r n) hS hψ
  | signExtend r n =>
    exact eval_local_of_ketFrame (G := (Gate.signExtend r n))
      (frame_basis (ExtensionSemantics.eval_signExtend_ket_total r n)
        (agree_signExtendBasis r n)) hS hψ
  | zeroDealloc r n => exact eval_local_of_ketFrame (G := (Gate.zeroDealloc r n)) (frame_zeroDealloc r n) hS hψ
  | signDealloc r n =>
    exact eval_local_of_ketFrame (G := (Gate.signDealloc r n))
      (frame_basis (ExtensionSemantics.eval_signDealloc_ket_total r n)
        (agree_signExtendBasis r n)) hS hψ
  | idealCtrlModMul => simp [Gate.noIdeal] at hG

/-- **Lemma 4.** A gate without `idealCtrlModMul` sends `|b⟩` into the span of the kets that
agree with `b` off `G.writes`. -/
theorem eval_frame (G : Gate) (hG : G.noIdeal = true) (b : qs.Basis) :
    qs.eval G (qs.ket b) ∈ Local qs G.writes b :=
  eval_local G hG (List.Subset.refl _) (ket_mem_local (Agree.refl _ _))

end FrameProof

/-! ## Lemma 5: `adj` is a two-sided inverse -/

section Inverse

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **Lemma 5.** For a gate without `idealCtrlModMul`, `eval (adj G)` is also a right inverse of
`eval G`. Route: `eval G` maps the finite-dimensional space `Local qs G.writes b` injectively
into itself, hence onto itself, so every ket is `eval G φ`. -/
theorem eval_adj_right_inv (G : Gate) (hG : G.noIdeal = true) (ψ : qs.State) :
    qs.eval G (qs.eval (Gate.adj G) ψ) = ψ := by
  have h := linearMap_ext_ket (f := (evalL G).comp (evalL (Gate.adj G))) (g := LinearMap.id)
    (fun b => by
      obtain ⟨φ, -, hφ⟩ := surj_of_local (S := G.writes) (b := b)
        (fun χ hχ => eval_local G hG (List.Subset.refl _) hχ)
        (qs.ket b) (ket_mem_local (Agree.refl _ b))
      simp only [LinearMap.comp_apply, evalL_apply, LinearMap.id_apply]
      rw [← hφ, eval_adj_apply])
  exact congrArg (fun f : qs.State →ₗ[ℂ] qs.State => f ψ) h

/-- `eval (adj G)` is the two-sided inverse of `eval G`. -/
theorem eval_adj_eq_inv (G : Gate) (hG : G.noIdeal = true) :
    Function.LeftInverse (qs.eval (Gate.adj G)) (qs.eval G) ∧
      Function.RightInverse (qs.eval (Gate.adj G)) (qs.eval G) :=
  ⟨eval_adj_apply G, eval_adj_right_inv G hG⟩

theorem eval_adj_seq (A B : Gate) (hA : A.noIdeal = true) (hB : B.noIdeal = true)
    (ψ : qs.State) :
    qs.eval (Gate.adj (A ;; B)) ψ = qs.eval (Gate.adj A) (qs.eval (Gate.adj B) ψ) := by
  have h : qs.eval (A ;; B) (qs.eval (Gate.adj A) (qs.eval (Gate.adj B) ψ)) = ψ := by
    rw [eval_seq, eval_adj_right_inv A hA, eval_adj_right_inv B hB]
  conv_lhs => rw [← h]
  exact eval_adj_apply _ _

/-- Holds for every gate (no `noIdeal` hypothesis needed). -/
theorem eval_adj_adj (A : Gate) : qs.eval (Gate.adj (Gate.adj A)) = qs.eval A := by
  funext ψ
  conv_lhs => rw [← eval_adj_apply A ψ]
  exact eval_adj_apply (Gate.adj A) (qs.eval A ψ)

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] in
theorem phase_neg_mul (phi : Angle) (u : ℂ) :
    Complex.exp (((Angle.toReal (-phi) : ℝ) : ℂ) * Complex.I * u) *
      Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I * u) = 1 := by
  rw [← Complex.exp_add, Angle.toReal_neg]
  convert Complex.exp_zero using 2
  push_cast
  ring

/-- The inverse of `SignedPhaseProd φ` acts on kets as `SignedPhaseProd (-φ)`. Holds for every
`φ`, `x`, `z` (no hypothesis). -/
theorem eval_adj_SignedPhaseProd_ket (phi : Angle) (x z : ExtReg) (b : qs.Basis) :
    qs.eval (Gate.adj (Gate.SignedPhaseProd phi x z)) (qs.ket b) =
      Complex.exp
        (((Angle.toReal (-phi) : ℝ) : ℂ) * Complex.I *
          (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) •
        qs.ket b := by
  have h : qs.eval (Gate.SignedPhaseProd phi x z)
      (Complex.exp
        (((Angle.toReal (-phi) : ℝ) : ℂ) * Complex.I *
          (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) • qs.ket b) = qs.ket b := by
    rw [eval_smul, PhaseSemantics.eval_SignedPhaseProd_ket, smul_smul, phase_neg_mul, one_smul]
  conv_lhs => rw [← h]
  exact eval_adj_apply _ _

/-- The inverse of `CSignedPhaseProd c φ` acts on kets as `CSignedPhaseProd c (-φ)`. Holds for
every `c`, `φ`, `x`, `z` (no hypothesis). -/
theorem eval_adj_CSignedPhaseProd_ket (c : ℕ) (phi : Angle) (x z : ExtReg) (b : qs.Basis) :
    qs.eval (Gate.adj (Gate.CSignedPhaseProd c phi x z)) (qs.ket b) =
      if RegEncoding.bit c b then
        Complex.exp
          (((Angle.toReal (-phi) : ℝ) : ℂ) * Complex.I *
            (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) •
          qs.ket b
      else
        qs.ket b := by
  split_ifs with hc
  · have h : qs.eval (Gate.CSignedPhaseProd c phi x z)
        (Complex.exp
          (((Angle.toReal (-phi) : ℝ) : ℂ) * Complex.I *
            (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) • qs.ket b) = qs.ket b := by
      rw [eval_smul, PhaseSemantics.eval_CSignedPhaseProd_ket, ite_eq_left hc, smul_smul,
        phase_neg_mul, one_smul]
    conv_lhs => rw [← h]
    exact eval_adj_apply _ _
  · have h : qs.eval (Gate.CSignedPhaseProd c phi x z) (qs.ket b) = qs.ket b := by
      rw [PhaseSemantics.eval_CSignedPhaseProd_ket, ite_eq_right hc]
    conv_lhs => rw [← h]
    exact eval_adj_apply _ _

end Inverse

/-! ## Lemma 6: commuting with `X` outside the support -/

section FlipComm

variable {Basis : Type*} [RegEncoding Basis]

theorem not_mem_take {q : ℕ} {r : Reg} (h : q ∉ r.qubits) (n : ℕ) : q ∉ (r.take n).qubits :=
  fun hh => h (List.mem_of_mem_take hh)

theorem not_mem_drop {q : ℕ} {r : Reg} (h : q ∉ r.qubits) (n : ℕ) : q ∉ (r.drop n).qubits :=
  fun hh => h (List.mem_of_mem_drop hh)

theorem flipB_comm {q q' : ℕ} (h : q ≠ q') (b : Basis) :
    flipB q' (flipB q b) = flipB q (flipB q' b) := by
  show RegEncoding.writeNat (qubitReg q') (if RegEncoding.bit q' (flipB q b) then 0 else 1)
    (flipB q b) = _
  rw [bit_flipB_ne (Ne.symm h), writeNat_flipB (not_mem_qubitReg h)]
  rfl

theorem cnotBasis_flipB {q c t : ℕ} (hc : c ≠ q) (ht : t ≠ q) (b : Basis) :
    cnotBasis c t (flipB q b) = flipB q (cnotBasis c t b) := by
  unfold cnotBasis
  rw [bit_flipB_ne hc, bit_flipB_ne ht]
  split_ifs <;> first | rfl | exact writeNat_flipB (not_mem_qubitReg ht.symm) _ b

theorem toffoliBasis_flipB {q c₁ c₂ t : ℕ} (h₁ : c₁ ≠ q) (h₂ : c₂ ≠ q) (ht : t ≠ q) (b : Basis) :
    toffoliBasis c₁ c₂ t (flipB q b) = flipB q (toffoliBasis c₁ c₂ t b) := by
  unfold toffoliBasis
  rw [bit_flipB_ne h₁, bit_flipB_ne h₂, bit_flipB_ne ht]
  split_ifs <;> first | rfl | exact writeNat_flipB (not_mem_qubitReg ht.symm) _ b

theorem radixReverseBasis_flipB {q : ℕ} {r : Reg} (h : q ∉ r.qubits) (m : ℕ) (b : Basis) :
    radixReverseBasis r m (flipB q b) = flipB q (radixReverseBasis r m b) := by
  unfold radixReverseBasis
  split_ifs with hm
  · dsimp only
    have hL : q ∉ (splitLeft r ⟨m, hm⟩).qubits := not_mem_take h m
    have hR : q ∉ (splitRight r ⟨m, hm⟩).qubits := not_mem_drop h m
    rw [toNat_flipB hL, toNat_flipB hR, writeNat_flipB h]
  · rfl

theorem cmpGeConstBasis_flipB {q N flag : ℕ} {data : Reg} (hf : flag ≠ q) (hd : q ∉ data.qubits)
    (b : Basis) :
    cmpGeConstBasis N data flag (flipB q b) = flipB q (cmpGeConstBasis N data flag b) := by
  unfold cmpGeConstBasis
  rw [bit_flipB_ne hf, toNat_flipB hd]
  split_ifs <;> first | rfl | exact writeNat_flipB (not_mem_qubitReg hf.symm) _ b

theorem csubConstBasis_flipB {q N flag : ℕ} {data : Reg} (hf : flag ≠ q) (hd : q ∉ data.qubits)
    (b : Basis) :
    csubConstBasis N data flag (flipB q b) = flipB q (csubConstBasis N data flag b) := by
  unfold csubConstBasis
  rw [bit_flipB_ne hf, toNat_flipB hd]
  split_ifs <;> first | rfl | exact writeNat_flipB hd _ b

/-- The value `shiftLBasis` writes, as a function of `extToInt r b` and `ExtReg.toNat r b`. -/
noncomputable def shiftLVal (r : ExtReg) (n : ℕ) (e : ℤ) (t : ℕ) : ℕ := by
  classical
  exact if FitsSignedWidth r.width ((2 : ℤ) ^ n * e) then tcModWidth r.width ((2 : ℤ) ^ n * e)
    else signedShiftLWord r.width n t

theorem shiftLBasis_eq (r : ExtReg) (n : ℕ) (b : Basis) :
    shiftLBasis r n b =
      RegEncoding.writeNat r.active (shiftLVal r n (extToInt r b) (ExtReg.toNat r b)) b := by
  unfold shiftLBasis shiftLVal shiftLBasisRaw
  dsimp only
  split_ifs <;> rfl

/-- The value `shiftRBasis` writes, as a function of `extToInt r b` and `ExtReg.toNat r b`. -/
noncomputable def shiftRVal (r : ExtReg) (n : ℕ) (e : ℤ) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ q : ℤ, e = (2 : ℤ) ^ n * q ∧ FitsSignedWidth r.width q then
      tcModWidth r.width (Classical.choose h)
    else signedShiftRWord r.width n t

theorem shiftRBasis_eq (r : ExtReg) (n : ℕ) (b : Basis) :
    shiftRBasis r n b =
      RegEncoding.writeNat r.active (shiftRVal r n (extToInt r b) (ExtReg.toNat r b)) b := by
  unfold shiftRBasis shiftRVal shiftRBasisRaw
  split_ifs <;> rfl

theorem shiftLBasis_flipB {q : ℕ} {r : ExtReg} (h : q ∉ r.active.qubits) (n : ℕ) (b : Basis) :
    shiftLBasis r n (flipB q b) = flipB q (shiftLBasis r n b) := by
  rw [shiftLBasis_eq, shiftLBasis_eq, extToInt_flipB h, extToNat_flipB h, writeNat_flipB h]

theorem shiftRBasis_flipB {q : ℕ} {r : ExtReg} (h : q ∉ r.active.qubits) (n : ℕ) (b : Basis) :
    shiftRBasis r n (flipB q b) = flipB q (shiftRBasis r n b) := by
  rw [shiftRBasis_eq, shiftRBasis_eq, extToInt_flipB h, extToNat_flipB h, writeNat_flipB h]

theorem negateBasis_flipB {q : ℕ} {r : ExtReg} (h : q ∉ r.active.qubits) (b : Basis) :
    negateBasis r (flipB q b) = flipB q (negateBasis r b) := by
  unfold negateBasis
  rw [extToInt_flipB h, writeNat_flipB h]

theorem addScaledBasis_flipB {q : ℕ} {dst src : ExtReg} (hd : q ∉ dst.active.qubits)
    (hs : q ∉ src.active.qubits) (neg : Bool) (sh : ℕ) (b : Basis) :
    addScaledBasis dst src neg sh (flipB q b) = flipB q (addScaledBasis dst src neg sh b) := by
  unfold addScaledBasis
  split_ifs <;> first | rfl | rw [extToInt_flipB hd, extToInt_flipB hs, writeNat_flipB hd]

theorem signExtendBasis_flipB {q : ℕ} {r : ExtReg} {n : ℕ} (hn : q ∉ (r.newBits n).qubits)
    (ha : q ∉ r.active.qubits) (b : Basis) :
    signExtendBasis r n (flipB q b) = flipB q (signExtendBasis r n b) := by
  unfold signExtendBasis signExtendNewValue
  dsimp only
  rw [toNat_flipB hn, extToInt_flipB ha, writeNat_flipB hn]

end FlipComm

section XComm

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_X_comm_basis {G : Gate} {f : qs.Basis → qs.Basis} {q : ℕ}
    (hG : ∀ b, qs.eval G (qs.ket b) = qs.ket (f b)) (hf : ∀ b, f (flipB q b) = flipB q (f b))
    (ψ : qs.State) :
    qs.eval G (qs.eval (Gate.X q) ψ) = qs.eval (Gate.X q) (qs.eval G ψ) :=
  eval_comm_of_ket (fun b => by rw [eval_X_ket', hG, hG, eval_X_ket', hf]) ψ

/-- **Lemma 6.** A gate without `idealCtrlModMul` commutes with `X q` for `q` outside its
support. -/
theorem eval_X_comm (G : Gate) (hG : G.noIdeal = true) {q : ℕ} (hq : q ∉ G.support)
    (ψ : qs.State) :
    qs.eval G (qs.eval (Gate.X q) ψ) = qs.eval (Gate.X q) (qs.eval G ψ) := by
  induction G generalizing ψ with
  | id => rw [eval_id, eval_id]
  | seq A B ihA ihB =>
    simp only [Gate.noIdeal, Bool.and_eq_true] at hG
    simp only [Gate.support, Gate.writes, Gate.reads, List.mem_append, not_or] at hq
    rw [eval_seq, eval_seq,
      ihA hG.1 (by simp only [Gate.support, List.mem_append, not_or]; exact ⟨hq.1.1, hq.2.1⟩),
      ihB hG.2 (by simp only [Gate.support, List.mem_append, not_or]; exact ⟨hq.1.2, hq.2.2⟩)]
  | adj A ih =>
    obtain ⟨φ, rfl⟩ : ∃ φ, ψ = qs.eval A φ := ⟨_, (eval_adj_right_inv A hG ψ).symm⟩
    rw [eval_adj_apply A φ, ← ih hG hq φ, eval_adj_apply]
  | H q' =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    have hne : q' ≠ q := Ne.symm hq
    refine eval_comm_of_ket (fun b => ?_) ψ
    rw [eval_X_ket', HadamardSemantics.eval_H_ket, HadamardSemantics.eval_H_ket, bit_flipB_ne hne,
      writeNat_flipB (not_mem_qubitReg hq), writeNat_flipB (not_mem_qubitReg hq),
      eval_smul, eval_add, eval_smul, eval_X_ket', eval_X_ket']
  | X q' =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (eval_X_ket' q') (fun b => flipB_comm hq b) ψ
  | CNOT c t =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ClassicalReversibleSemantics.eval_CNOT_ket c t)
      (cnotBasis_flipB (Ne.symm hq.2) (Ne.symm hq.1)) ψ
  | Toffoli c₁ c₂ t =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ClassicalReversibleSemantics.eval_Toffoli_ket c₁ c₂ t)
      (toffoliBasis_flipB (Ne.symm hq.2.1) (Ne.symm hq.2.2) (Ne.symm hq.1)) ψ
  | QFT r =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    refine eval_comm_of_ket (fun b => ?_) ψ
    rw [eval_X_ket', QFTSemantics.eval_QFT_ket, QFTSemantics.eval_QFT_ket, eval_smul, eval_sum,
      extToNat_flipB hq]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [eval_smul, eval_X_ket', writeNat_flipB hq]
  | RadixReverse r m =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (RadixReverseSemantics.eval_RadixReverse_ket_total r m)
      (radixReverseBasis_flipB hq m) ψ
  | SignedPhaseProd phi x z =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    refine eval_comm_of_ket (fun b => ?_) ψ
    rw [eval_X_ket', PhaseSemantics.eval_SignedPhaseProd_ket,
      PhaseSemantics.eval_SignedPhaseProd_ket, eval_smul, eval_X_ket', extToInt_flipB hq.1,
      extToInt_flipB hq.2]
  | CSignedPhaseProd c phi x z =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    refine eval_comm_of_ket (fun b => ?_) ψ
    rw [eval_X_ket', PhaseSemantics.eval_CSignedPhaseProd_ket,
      PhaseSemantics.eval_CSignedPhaseProd_ket, extToInt_flipB hq.2.1,
      extToInt_flipB hq.2.2, bit_flipB_ne (Ne.symm hq.1)]
    split_ifs
    · rw [eval_smul, eval_X_ket']
    · rw [eval_X_ket']
  | CmpGeConst N data scratch flag =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ModularArithmeticSemantics.eval_CmpGeConst_ket N data scratch flag)
      (cmpGeConstBasis_flipB (Ne.symm hq.1) hq.2) ψ
  | CSubConst N data scratch flag =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ModularArithmeticSemantics.eval_CSubConst_ket N data scratch flag)
      (csubConstBasis_flipB (Ne.symm hq.2) hq.1) ψ
  | ShiftL r n =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ArithmeticSemantics.eval_ShiftL_ket_total r n)
      (shiftLBasis_flipB hq n) ψ
  | ShiftR r n =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ArithmeticSemantics.eval_ShiftR_ket_total r n)
      (shiftRBasis_flipB hq n) ψ
  | Negate r =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ArithmeticSemantics.eval_Negate_ket_total r)
      (negateBasis_flipB hq) ψ
  | AddScaled dst src neg sh =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ArithmeticSemantics.eval_AddScaled_ket_total dst src neg sh)
      (addScaledBasis_flipB hq.1 hq.2 neg sh) ψ
  | zeroExtend r n =>
    rw [ExtensionSemantics.eval_zeroExtend, ExtensionSemantics.eval_zeroExtend]
  | signExtend r n =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ExtensionSemantics.eval_signExtend_ket_total r n)
      (signExtendBasis_flipB hq.1 hq.2) ψ
  | zeroDealloc r n =>
    rw [ExtensionSemantics.eval_zeroDealloc, ExtensionSemantics.eval_zeroDealloc]
  | signDealloc r n =>
    simp [Gate.support, Gate.writes, Gate.reads] at hq
    exact eval_X_comm_basis (ExtensionSemantics.eval_signDealloc_ket_total r n)
      (signExtendBasis_flipB hq.1 hq.2) ψ
  | idealCtrlModMul => simp [Gate.noIdeal] at hG

/-- **Lemma 6, list form.** `Gate.xs l = X l₀ ;; X l₁ ;; … ;; id`. -/
theorem eval_xs_comm (G : Gate) (hG : G.noIdeal = true) (l : List ℕ)
    (hl : ∀ q ∈ l, q ∉ G.support) (ψ : qs.State) :
    qs.eval G (qs.eval (Gate.xs l) ψ) = qs.eval (Gate.xs l) (qs.eval G ψ) := by
  induction l generalizing ψ with
  | nil => simp only [Gate.xs, eval_id]
  | cons q l ih =>
    simp only [Gate.xs, eval_seq]
    rw [ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)), eval_X_comm G hG (hl q (by simp))]

end XComm

/-! ## Lemma 7: clean closures -/

section Clean

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **Lemma 7.** A gate without `idealCtrlModMul` preserves `CleanClosure P` for every `P` that
only depends on qubits outside `G.writes`. -/
theorem cleanClosure_eval (G : Gate) (hG : G.noIdeal = true) {P : qs.Basis → Prop}
    (hP : ∀ b b', Agree G.writes b b' → (P b ↔ P b')) {ψ : qs.State}
    (hψ : CleanClosure P ψ) : CleanClosure P (qs.eval G ψ) := by
  induction hψ with
  | zero => rw [eval_zero]; exact CleanClosure.zero
  | ket b h => exact cleanClosure_of_mem_local hP h (eval_frame G hG b)
  | add _ _ ih₁ ih₂ => rw [eval_add]; exact CleanClosure.add ih₁ ih₂
  | smul a _ ih => rw [eval_smul]; exact CleanClosure.smul a ih

end Clean

/-! ## Axiom pins -/

/-- info: 'Shor.W1.Frame.eval_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_frame

/-- info: 'Shor.W1.Frame.eval_adj_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_adj_right_inv

/-- info: 'Shor.W1.Frame.eval_X_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_X_comm

/-- info: 'Shor.W1.Frame.cleanClosure_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cleanClosure_eval

end Shor.W1.Frame
