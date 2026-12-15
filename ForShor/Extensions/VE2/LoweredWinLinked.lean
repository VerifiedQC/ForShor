/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). The shared window-boundary predicates of
`scope/handoffs/Q1/RUN_API.md` §1, and the first exact `WinHyp` discharges.
-/
import ForShor.Extensions.VE2.LoweredWinSim

/-!
# Window boundaries and `WinHyp` discharges

* `RunLayout.Scratch R S i b`: helpers, bank, flag, lookup ancillas, erase helper and U4 workspace read 0. Data,
  carry, work and address are **arbitrary**: no ideal valid span, so this is an exact forward invariant of the
  actual compact prefix.
* `RunLayout.Boundary R S i φ`: the catalyst-prepared span of `Scratch` (a preimage `χ` with `cat = 0 ∧ Scratch`
  and `φ = prepGrad cat χ`). This is definitionally VE-frame's `GradFrame.Prepared R.cat (R.Scratch S i)`.
* `aLk_of`, `aU3_of`: the `WinHyp.aLk` / `aU3` fields from the lookup and U3 package statements. They are
  `NativeLookupKet` / `NativeU3Ket` hypotheses, discharged at integration by VE-Q1a's approved `sf_C3 qs` and
  VE-U3lint's `sf_NativeU3Ket qs`.
* `window_sim_boundary`: `window_sim` with `I₀ = I₁₃ = Boundary`.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

variable (qs) in
/-- **Scratch clean at a window boundary** (RUN_API §1). -/
def RunLayout.Scratch {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (b : qs.Basis) : Prop :=
  RegEncoding.toNat R.hp b = 0 ∧ RegEncoding.toNat R.bank b = 0 ∧ RegEncoding.bit R.flag b = false ∧
    RegEncoding.toNat (S i).w.anc b = 0 ∧ RegEncoding.bit (S i).fq b = false ∧ (S i).U4Clean qs b

variable (qs) in
/-- **The window boundary** `I₀ = I₁₃` (RUN_API §1). -/
def RunLayout.Boundary {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (φ : qs.State) : Prop :=
  ∃ χ, CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ R.Scratch qs S i b) χ ∧
    φ = LowerGateClass.evalL (Grad.prepGrad R.cat) χ

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem RunLayout.Boundary.zero {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    R.Boundary qs S i 0 :=
  ⟨0, .zero, (MGate.lowGate_evalL_zero_state _).symm⟩

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem RunLayout.Boundary.smul {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} (a : ℂ) {φ : qs.State}
    (h : R.Boundary qs S i φ) : R.Boundary qs S i (a • φ) := by
  obtain ⟨χ, hχ, rfl⟩ := h
  exact ⟨a • χ, .smul a hχ, (LowerGateClass.evalL_smul _ _ _).symm⟩

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem RunLayout.Boundary.add {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {φ ψ : qs.State}
    (h₁ : R.Boundary qs S i φ) (h₂ : R.Boundary qs S i ψ) : R.Boundary qs S i (φ + ψ) := by
  obtain ⟨χ, hχ, rfl⟩ := h₁
  obtain ⟨ξ, hξ, rfl⟩ := h₂
  exact ⟨χ + ξ, .add hχ hξ, (LowerGateClass.evalL_add _ _ _).symm⟩

/-- **`WinHyp.aLk` from the lookup package** (`NativeLookupKet`, discharged by VE-Q1a `sf_C3`), given that
the invariant `I₁` lies in the clean span of the bank and both lookup ancilla registers. -/
theorem aLk_of (hN : NativeLookupKet qs) {η : ℝ} (R : RunLayout) (i : ℕ) (s : Setup η) (I1 : qs.State → Prop)
    (hAhi : R.Ahi (R.sched.getD i 0) = s.Ahi) (hAlo : R.Alo (R.sched.getD i 0) = s.Alo) (hbank : R.bank = s.bank)
    (hW : R.W = s.Wd) (hT : R.T i = s.w.Tj)
    (d1 : s.Ahi.qubits.Disjoint s.Alo.qubits) (d2 : s.Ahi.qubits.Disjoint s.bank.qubits)
    (d3 : s.Ahi.qubits.Disjoint (R.hp.take (R.sched.getD i 0 - R.k - 1)).qubits)
    (d4 : s.Alo.qubits.Disjoint s.bank.qubits)
    (d5 : s.Alo.qubits.Disjoint (R.hp.take (R.sched.getD i 0 - R.k - 1)).qubits)
    (d6 : s.bank.qubits.Disjoint (R.hp.take (R.sched.getD i 0 - R.k - 1)).qubits)
    (e3 : s.Ahi.qubits.Disjoint s.w.anc.qubits) (e5 : s.Alo.qubits.Disjoint s.w.anc.qubits)
    (e6 : s.bank.qubits.Disjoint s.w.anc.qubits)
    (hw : s.bank.width = 2 ^ s.Alo.width * s.Wd)
    (ha : s.Ahi.width = (R.hp.take (R.sched.getD i 0 - R.k - 1)).width + 1)
    (ha1 : 1 ≤ (R.hp.take (R.sched.getD i 0 - R.k - 1)).width) (haV : s.Ahi.width ≤ s.w.anc.width + 1)
    (hTb : ∀ v, s.w.Tj v < 2 ^ s.Wd)
    (hI : ∀ φ, I1 φ → CleanClosure (fun b => RegEncoding.toNat s.bank b = 0 ∧
      RegEncoding.toNat (R.hp.take (R.sched.getD i 0 - R.k - 1)) b = 0 ∧ RegEncoding.toNat s.w.anc b = 0) φ) :
    ∀ φ, I1 φ → LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ = qs.eval s.qroamG φ ∧
      AndOK (R.lookupP i (R.sched.getD i 0)) φ := by
  intro φ hφ
  have := lookup_agree hN s.Ahi s.Alo s.bank _ s.w.anc s.Wd s.w.Tj d1 d2 d3 d4 d5 d6 e3 e5 e6 hw ha ha1 haV hTb
    (hI φ hφ)
  unfold RunLayout.lookupP
  rw [hAhi, hAlo, hbank, hW, hT]
  exact this

/-- **`WinHyp.aU3` from the U3 package** (`NativeU3Ket`, discharged by VE-U3lint `sf_NativeU3Ket`). -/
theorem aU3_of (hU : NativeU3Ket qs) {η : ℝ} (R : RunLayout) (s : Setup η) (I7 : qs.State → Prop) (dc : Reg)
    (hdcq : dc.qubits = R.dc) (hflag : R.flag = s.w.flag) (hN : R.N = s.w.env.N)
    (h1 : 1 ≤ R.n) (hdc : dc.width = R.n + 1) (hH : (R.hp.take (2 * R.n + 1)).width = 2 * R.n + 1)
    (hNlt : R.N < 2 ^ (R.n + 1)) (hnd : (dc.qubits ++ (R.hp.take (2 * R.n + 1)).qubits ++ [R.flag]).Nodup)
    (hxe : (s.w.env.data.grow 1).active = dc) (hout : QubitOutside s.w.flag (s.w.env.data.grow 1).active)
    (hI : ∀ φ, I7 φ → CleanClosure (fun x => RegEncoding.toNat (qubitReg R.flag) x = 0 ∧
      RegEncoding.toNat (R.hp.take (2 * R.n + 1)) x = 0) φ) :
    ∀ φ, I7 φ → LowerGateClass.evalL (NProg.coh R.u3P) φ = qs.eval s.w.G3 φ ∧ AndOK R.u3P φ := by
  intro φ hφ
  have := u3_agree hU R.n R.N dc (R.hp.take (2 * R.n + 1)) R.flag (s.w.env.data.grow 1) s.w.env.scratch
    h1 hdc hH hNlt hnd hxe (hflag ▸ hout) (hI φ hφ)
  have e : R.u3P = u3N R.n R.N dc.qubits R.flag (R.hp.take (2 * R.n + 1)).qubits := by
    unfold RunLayout.u3P; rw [hdcq]; rfl
  rw [e]
  show _ = qs.eval (step3 s.w.env.N (s.w.env.data.grow 1) s.w.env.scratch s.w.flag) φ ∧ _
  rw [← hN, ← hflag]
  exact this

/-- **`window_sim` at the run boundary** (RUN_API §3.1): `I₀ = I₁₃ = R.Boundary S i`. -/
theorem window_sim_boundary (hE : NativeEraseBlock qs) {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i K : ℕ}
    {π : List Bool} (H : WinHyp (qs := qs) R i (S i) K π) (h0 : H.I 0 = R.Boundary qs S i)
    (h13 : H.I 13 = R.Boundary qs S i) {amp : Record → ℂ} {Ψ Φ : MState qs}
    (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp) (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∃ amp' : Record → ℂ,
      Sim K (π ++ winTail R i) amp' ((R.window i).bodyX.eval Ψ)
        ((MGateX.seq (.unitary (H_reg (S i).w.A)) (S i).winX).eval Φ) ∧ FiberNorm K (π ++ winTail R i) amp' ∧
      ∀ y, R.Boundary qs S i ((MGateX.seq (.unitary (H_reg (S i).w.A)) (S i).winX).eval Φ y) := by
  obtain ⟨a, s1, s2, s3⟩ := window_sim hE H hs hn (fun y => h0 ▸ hb y)
  exact ⟨a, s1, s2, fun y => h13 ▸ s3 y⟩

end

end Shor.VE2.Native
