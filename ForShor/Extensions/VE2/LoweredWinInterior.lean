/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). Interior invariants of the window (RUN_API §1): the
catalyst-prepared spans `Prep cat Q`, their propagation, and the QFT agreement fields on them.
-/
import ForShor.Extensions.VE2.LoweredWinLinked

/-!
# Interior propagation

Every interior invariant `I₁ … I₁₂`, `Ia`, `Ib` is `Prep cat Q` for a ket predicate `Q` that leaves data, work and
address arbitrary. So each propagation field `p*` reduces (`Prep.map`) to two facts about lane ve's step:
* **catalyst frame**: the step commutes with `prepGrad cat`. Sources: VE-frame `gate_comm`, `compact_comm`,
  `piece_comm`, `site_step`, and the pending LowGate frame for `pgQFT`;
* **ket cleanliness**: the step maps each `Q`-ket into the span of `Q'` (`cc_map_of_ket`), from its ket law.

The agreement fields need the plain clean span of `φ = prepGrad cat χ`. `prep_cc` provides it for predicates
stable under catalyst writes. `aQ_of` discharges `aQ1`–`aQ4` from `NativeQFTGrad` (VE-Q1d, approved:
`nativeQFTGrad_proof`).
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

variable (qs) in
/-- The catalyst-prepared span of `Q` (VE-frame's `GradFrame.Prepared cat Q`). -/
def Prep (cat : Reg) (Q : qs.Basis → Prop) (φ : qs.State) : Prop :=
  ∃ χ, CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) χ ∧ φ = LowerGateClass.evalL (Grad.prepGrad cat) χ

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- A linear map sending every `P`-ket into the span of `P'` maps the span of `P` into it. -/
theorem cc_map_of_ket {P P' : qs.Basis → Prop} (F : qs.State → qs.State)
    (hFa : ∀ φ χ, F (φ + χ) = F φ + F χ) (hFs : ∀ (a : ℂ) φ, F (a • φ) = a • F φ)
    (hk : ∀ b, P b → CleanClosure P' (F (qs.ket b))) {χ : qs.State} (h : CleanClosure P χ) :
    CleanClosure P' (F χ) := by
  induction h with
  | zero => have h0 := hFs 0 0; rw [zero_smul, zero_smul] at h0; rw [h0]; exact .zero
  | ket b hb => exact hk b hb
  | add _ _ ih₁ ih₂ => rw [hFa]; exact .add ih₁ ih₂
  | smul a _ ih => rw [hFs]; exact .smul a ih

omit [GateSemanticsFacts qs] [MeasureClass qs] in
/-- **Propagation**: a catalyst-commuting step that maps the clean preimage span of `Q` into that of `Q'`. -/
theorem Prep.map {cat : Reg} {Q Q' : qs.Basis → Prop} (F : qs.State → qs.State)
    (hcomm : ∀ χ, F (LowerGateClass.evalL (Grad.prepGrad cat) χ) = LowerGateClass.evalL (Grad.prepGrad cat) (F χ))
    (hcc : ∀ χ, CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) χ →
      CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q' b) (F χ))
    {φ : qs.State} (h : Prep qs cat Q φ) : Prep qs cat Q' (F φ) := by
  obtain ⟨χ, hχ, rfl⟩ := h
  exact ⟨F χ, hcc χ hχ, hcomm χ⟩

theorem Prep.mono {cat : Reg} {Q Q' : qs.Basis → Prop} (hQ : ∀ b, Q b → Q' b) {φ : qs.State}
    (h : Prep qs cat Q φ) : Prep qs cat Q' φ := by
  obtain ⟨χ, hχ, rfl⟩ := h
  exact ⟨χ, cc_mono (fun b hb => ⟨hb.1, hQ b hb.2⟩) hχ, rfl⟩

omit [GateSemanticsFacts qs] [MeasureClass qs] in
/-- **The prepared state is in the plain clean span** of any predicate stable under catalyst writes (VE-P8). -/
theorem prep_cc {cat : Reg} {Q : qs.Basis → Prop} (hQ : ∀ b k, Q b → Q (RegEncoding.writeNat cat k b))
    {χ : qs.State} (h : CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) χ) :
    CleanClosure Q (LowerGateClass.evalL (Grad.prepGrad cat) χ) := by
  refine cc_map_of_ket _ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _) (fun b hb => ?_) h
  rw [Shor.VE2.Reference.ve_p8_prep qs cat b hb.1, Grad.gradState]
  exact Finset.sum_induction _ (CleanClosure Q) (fun _ _ h₁ h₂ => .add h₁ h₂) .zero
    (fun k _ => .smul _ (.ket _ (hQ b k hb.2)))

omit [GateSemanticsFacts qs] [MeasureClass qs] in
omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem Prep.cc {cat : Reg} {Q : qs.Basis → Prop} (hQ : ∀ b k, Q b → Q (RegEncoding.writeNat cat k b))
    {φ : qs.State} (h : Prep qs cat Q φ) : CleanClosure Q φ := by
  obtain ⟨χ, hχ, rfl⟩ := h
  exact prep_cc hQ hχ

/-- **`aQ1`–`aQ4`** from VE-Q1d (`NativeQFTGrad`): forward and adjoint native QFT on wires `Rw` agree with
`pgQFT` on the prepared span of any `Q` forcing the carries `hel` clean. -/
theorem aQ_of (hQ : NativeQFTGrad qs) (Rw cat hel : Reg) (b : ℕ) (h1 : 1 ≤ Rw.width) (h3 : 3 ≤ b)
    (hb : b ≤ cat.width) (hh : hel.width = b - 2) (hnd : (Rw.qubits ++ cat.qubits ++ hel.qubits).Nodup)
    {Q : qs.Basis → Prop} (hQh : ∀ x, Q x → RegEncoding.toNat hel x = 0) {φ : qs.State} (h : Prep qs cat Q φ) :
    (LowerGateClass.evalL (NProg.coh (qftN Rw.qubits b cat.qubits.reverse hel.qubits)) φ =
        LowerGateClass.evalL (GradQFT.pgQFT Rw.qubits b) φ ∧ AndOK (qftN Rw.qubits b cat.qubits.reverse hel.qubits) φ) ∧
    (LowerGateClass.evalL (NProg.coh (NProg.adj (qftN Rw.qubits b cat.qubits.reverse hel.qubits))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT Rw.qubits b)) φ ∧
      AndOK (NProg.adj (qftN Rw.qubits b cat.qubits.reverse hel.qubits)) φ) := by
  obtain ⟨χ, hχ, rfl⟩ := h
  exact qft_agree hQ Rw cat hel b h1 h3 hb hh hnd (cc_mono (fun x hx => ⟨hx.1, hQh x hx.2⟩) hχ)

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem boundary_prep {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (φ : qs.State) :
    R.Boundary qs S i φ ↔ Prep qs R.cat (R.Scratch qs S i) φ := Iff.rfl

end

end Shor.VE2.Native
