/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). Composition of the step lemmas along the exact executed
window `R.window i` (`LoweredWindow`, `NWindow.bodyX`), against lane ve's `H_reg A ;; winX` (`Setup`, VE-run's
`Run.round` body).
-/
import ForShor.Extensions.VE2.LoweredClifford
import ForShor.Extensions.VE2.LoweredWindow
import ForShor.Extensions.VE2.LoweredFibers

/-!
# The window composition (conditional)

`window_sim` assumes a branch relation `Sim K π amp Ψ Φ` at window entry. It concludes the relation between the
native window body `(R.window i).bodyX` (the counted program) on `Ψ` and lane ve's `H_reg A ;; (S i).winX` on `Φ`.
The pattern is extended by `winTail`: the lookup, QFT and U3 AND slots, the flag slot, the U4 and work-QFT AND
slots, the bank slots and the erase AND slots. This is VE-native-slots' `Slots.block` without the readout.

**Hypotheses, all explicit (`WinHyp`):**
* lane-ve state invariants `I₀ … I₁₃` with `I₀` on every input branch, each propagated by lane ve's own step;
* at each native component, agreement with lane ve's step and `AndOK` on the invariant. These are discharged in
  `LoweredWinLinked` from the bridges (VE-Q1a–e), VE-layout's `Linked` and VE-frame;
* the layout identifications the step lemmas rewrite with: the flag, address, bank, junk, record offsets and the
  erase leases.

No hypothesis concerns the native run. Every native-side fact is a theorem: `Sim.*`, `pureAnd`, `guardedAnd`, and
`pre_agree`/`post_agree` for the Clifford layers.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [GateSemanticsFacts qs] in
theorem eval_toX_hList (l : List ℕ) (Ψ : MState qs) (x : Record) :
    (NProg.toX (l.map NOp.h)).eval Ψ x = LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (Ψ x) := by
  induction l generalizing Ψ with
  | nil => rfl
  | cons q l ih =>
    show (NProg.toX (l.map NOp.h)).eval (fun r => LowerGateClass.evalL (LowGate.H q) (Ψ r)) x = _
    rw [ih]
    exact (LowerGateClass.evalL_seq _ _ _).symm

/-- The AND-slot tail of window `i` (before the readout). -/
def winTail (R : RunLayout) (i : ℕ) : List Bool :=
  let c := R.sched.getD i 0
  List.replicate (NProg.numMeas (R.lookupP i c)) true ++
    List.replicate (NProg.numMeas (NProg.adj (R.qftP R.workQ))) true ++
    List.replicate (NProg.numMeas (R.qftP R.dcQ)) true ++
    List.replicate (NProg.numMeas (NProg.adj (R.qftP R.dcQ))) true ++
    List.replicate (NProg.numMeas R.u3P) true ++ [false] ++
    List.replicate (NProg.numMeas (u4Block R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
      ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1))
      ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1)))) true ++
    List.replicate (NProg.numMeas (R.qftP R.workQ)) true ++
    List.replicate R.bank.width false ++ List.replicate (eraseAndSlots (R.A c).width) true

/-- The native U4 conditional block of the layout. -/
def RunLayout.u4B (R : RunLayout) : NProg :=
  u4Block R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
    ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1)) ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1))

/-- The erase leases of a width-`c` window. -/
def RunLayout.eOh (R : RunLayout) (c : ℕ) : Reg := R.hp.take (2 ^ (c / 2 + 1) - 2)
def RunLayout.eAnc (R : RunLayout) (c : ℕ) : Reg := (R.hp.drop (2 ^ (c / 2 + 1) - 2)).take (c - c / 2 - 1)

/-- The lane-ve U4 correction of the setup. -/
def u4G {η : ℝ} (s : Setup η) : LowGate :=
  lowC s.L (Gate.X s.w.flag) trivial ;; LowGate.H s.w.flag ;; lowC s.L s.sU4 s.sU4_classical ;;
    LowGate.H s.w.flag ;; lowC s.L (Gate.X s.w.flag) trivial

/-- **The window hypotheses** (all on lane ve's side or layout identifications). -/
structure WinHyp {η : ℝ} (R : RunLayout) (i : ℕ) (s : Setup η) (K : ℕ) (π : List Bool) where
  I : Fin 14 → qs.State → Prop
  Ia : qs.State → Prop
  Ib : Bool → qs.State → Prop
  /-- Layout identifications. -/
  hA : R.A (R.sched.getD i 0) = s.w.A
  hW : R.work = s.w.env.work.active
  hflag : R.flag = s.w.flag
  hbank : R.bank = s.bank
  hB : R.B i = s.B
  hoF : R.oFlag i = K + π.length + (NProg.numMeas (R.lookupP i (R.sched.getD i 0)) +
    NProg.numMeas (NProg.adj (R.qftP R.workQ)) + NProg.numMeas (R.qftP R.dcQ) +
    NProg.numMeas (NProg.adj (R.qftP R.dcQ)) + NProg.numMeas R.u3P)
  hoE : R.oErase i = K + π.length + (NProg.numMeas (R.lookupP i (R.sched.getD i 0)) +
    NProg.numMeas (NProg.adj (R.qftP R.workQ)) + NProg.numMeas (R.qftP R.dcQ) +
    NProg.numMeas (NProg.adj (R.qftP R.dcQ)) + NProg.numMeas R.u3P + 1 + NProg.numMeas R.u4B +
    NProg.numMeas (R.qftP R.workQ))
  /-- Erase leases (as `Sim.erase`). -/
  eA2 : 2 ≤ s.w.A.width
  eoh : (R.eOh (R.sched.getD i 0)).width = 2 ^ (s.w.A.width / 2 + 1) - 2
  eanc : (R.eAnc (R.sched.getD i 0)).width + 1 = s.w.A.width - s.w.A.width / 2
  ed1 : s.w.A.qubits.Disjoint s.bank.qubits
  ed2 : s.w.A.qubits.Disjoint (R.eOh (R.sched.getD i 0)).qubits
  ed3 : s.w.A.qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  ed4 : s.bank.qubits.Disjoint (R.eOh (R.sched.getD i 0)).qubits
  ed5 : s.bank.qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  ed6 : (R.eOh (R.sched.getD i 0)).qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  eB : ∀ v, s.B v < 2 ^ s.bank.width
  /-- Invariant propagation by lane ve's steps. -/
  p0 : ∀ φ, I 0 φ → I 1 (qs.eval s.w.GH (qs.eval (H_reg s.w.A) φ))
  p1 : ∀ φ, I 1 φ → I 2 (qs.eval s.qroamG φ)
  p2 : ∀ φ, I 2 φ → I 3 (LowerGateClass.evalL s.site1 φ)
  p3 : ∀ φ, I 3 φ → I 4 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.workQ s.p)) φ)
  p4 : ∀ φ, I 4 φ → I 5 (LowerGateClass.evalL (GradQFT.pgQFT s.dcQ s.p) φ)
  p5 : ∀ φ, I 5 φ → I 6 (LowerGateClass.evalL s.site2 φ)
  p6 : ∀ φ, I 6 φ → I 7 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.dcQ s.p)) φ)
  p7 : ∀ φ, I 7 φ → I 8 (qs.eval s.w.G3 φ)
  p8 : ∀ φ, I 8 φ → Ia (qs.eval (Gate.H s.w.flag) φ)
  p8m : ∀ φ b, Ia φ → Ib b (measureResetBranch s.w.flag b φ)
  p8z : ∀ b, Ib b 0
  p8t : ∀ φ, Ib true φ → I 9 (LowerGateClass.evalL (u4G s) φ)
  p8f : ∀ φ, Ib false φ → I 9 φ
  p9 : ∀ φ, I 9 φ → I 10 (LowerGateClass.evalL (GradQFT.pgQFT s.workQ s.p) φ)
  p10 : ∀ φ, I 10 φ → I 11 (LowerGateClass.evalL s.site5 φ)
  p11 : ∀ (a : ℂ) φ, I 11 φ → I 12 (a • qs.eval (Gate.adj s.qroamG) φ)
  p11z : I 12 0
  p12 : ∀ φ, I 12 φ → I 13 (qs.eval (Gate.adj s.w.GH) φ)
  /-- Sites: the executed gate is lane ve's (D4 identity, VE-layout `MatchWindow.site*`). -/
  s1 : R.site1 i = s.site1
  s2 : R.site2 i = s.site2
  s5 : R.site5 i = s.site5
  /-- Native-component agreement and the inverse-AND relation on the invariant. -/
  aLk : ∀ φ, I 1 φ → LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ = qs.eval s.qroamG φ ∧
    AndOK (R.lookupP i (R.sched.getD i 0)) φ
  aQ1 : ∀ φ, I 3 φ → LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.workQ))) φ =
    LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.workQ s.p)) φ ∧ AndOK (NProg.adj (R.qftP R.workQ)) φ
  aQ2 : ∀ φ, I 4 φ → LowerGateClass.evalL (NProg.coh (R.qftP R.dcQ)) φ =
    LowerGateClass.evalL (GradQFT.pgQFT s.dcQ s.p) φ ∧ AndOK (R.qftP R.dcQ) φ
  aQ3 : ∀ φ, I 6 φ → LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.dcQ))) φ =
    LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.dcQ s.p)) φ ∧ AndOK (NProg.adj (R.qftP R.dcQ)) φ
  aU3 : ∀ φ, I 7 φ → LowerGateClass.evalL (NProg.coh R.u3P) φ = qs.eval s.w.G3 φ ∧ AndOK R.u3P φ
  aU4 : ∀ φ, Ib true φ → LowerGateClass.evalL (NProg.coh R.u4B) φ = LowerGateClass.evalL (u4G s) φ ∧
    AndOK R.u4B φ
  aU4f : ∀ φ, Ib false φ → ∀ t ∈ adjTargets R.u4B, CleanClosure (fun b => RegEncoding.bit t b = false) φ
  aQ4 : ∀ φ, I 9 φ → LowerGateClass.evalL (NProg.coh (R.qftP R.workQ)) φ =
    LowerGateClass.evalL (GradQFT.pgQFT s.workQ s.p) φ ∧ AndOK (R.qftP R.workQ) φ
  aE : ∀ φ, I 11 φ → CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat (R.eOh (R.sched.getD i 0)) b = 0 ∧
    RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) b = 0) φ

theorem branch_last (q : ℕ) (Φ : MState qs) (P : Bool → qs.State → Prop) (hz : ∀ b, P b 0)
    (hm : ∀ y b, P b (measureResetBranch q b (Φ y))) (y : Record) :
    P (y.getLastD false) ((MGateX.measureReset q).eval Φ y) := by
  rcases List.eq_nil_or_concat y with h0 | ⟨y0, b, h1⟩
  · subst h0; exact hz _
  · rw [h1, List.concat_eq_append]
    show P _ (if hy : y0 ++ [b] = [] then 0 else measureResetBranch q ((y0 ++ [b]).getLast hy) (Φ (y0 ++ [b]).dropLast))
    rw [dite_eq_right (by simp)]
    simp only [List.getLastD_concat, List.getLast_append_singleton, List.dropLast_concat]
    exact hm y0 b

theorem Sim.measure' {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ)
    {L : PhaseProductLowerer} (hL : L.policy.Admissible) (q q' : ℕ) (e : q = q') :
    Sim K (π ++ [false]) (fun x => amp x.dropLast) ((MLowGateX.measureReset q).eval Ψ)
      ((MGateX.measureReset q').eval Φ) := e ▸ Sim.measure h hL q

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem Sim.cast_pat {K : ℕ} {π π' : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ)
    (e : π = π') : Sim K π' amp Ψ Φ := e ▸ h

theorem FiberNorm.cast_pat {K : ℕ} {π π' : List Bool} {amp : Record → ℂ} (h : FiberNorm K π amp)
    (e : π = π') : FiberNorm K π' amp := e ▸ h

theorem Sim.hlist {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ) (l : List ℕ)
    (Fm : qs.State → qs.State) (hm0 : Fm 0 = 0)
    (hagree : ∀ y, LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (Φ y) = Fm (Φ y)) :
    Sim K π amp ((NProg.toX (l.map NOp.h)).eval Ψ) (fun y => Fm (Φ y)) := by
  rw [show (NProg.toX (l.map NOp.h)).eval Ψ = fun x => LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (Ψ x) from
    funext (eval_toX_hList l Ψ)]
  exact Sim.map h _ Fm (MGate.lowGate_evalL_zero_state _) hm0 (LowerGateClass.evalL_smul _) hagree

theorem Sim.guard' {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h : Sim K (π ++ [false]) amp Ψ Φ) (q : NProg) (hq : NProg.Pure q) (G : LowGate) (o : ℕ) (ho : o = K + π.length)
    (hT : ∀ y : Record, y.getLastD false = true →
      LowerGateClass.evalL (NProg.coh q) (Φ y) = LowerGateClass.evalL G (Φ y) ∧ AndOK q (Φ y))
    (hF : ∀ y : Record, y.getLastD false = false → ∀ t ∈ adjTargets q,
      CleanClosure (fun b => RegEncoding.bit t b = false) (Φ y)) (hn : FiberNorm K (π ++ [false]) amp) :
    ∃ amp', Sim K (π ++ [false] ++ List.replicate (NProg.numMeas q) true) amp'
      ((NProg.when (fun r => r.getD o false) q).toX.eval Ψ)
      ((MGateX.ffLow fun r => if r.getLastD false then G else LowGate.id).eval Φ) ∧
      FiberNorm K (π ++ [false] ++ List.replicate (NProg.numMeas q) true) amp' := by
  subst ho; exact ⟨_, Sim.guard h q hq G hT hF, hn.guard _⟩

theorem Sim.erase' (hE : NativeEraseBlock qs) {η : ℝ} (s : Setup η) (A' bk oh anc : Reg) (B' : ℕ → ℕ) (o : ℕ)
    (hA' : A' = s.w.A) (hbk : bk = s.bank) (hB' : B' = s.B)
    (hA2 : 2 ≤ s.w.A.width) (hoh : oh.width = 2 ^ (s.w.A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = s.w.A.width - s.w.A.width / 2)
    (d1 : s.w.A.qubits.Disjoint s.bank.qubits) (d2 : s.w.A.qubits.Disjoint oh.qubits)
    (d3 : s.w.A.qubits.Disjoint anc.qubits) (d4 : s.bank.qubits.Disjoint oh.qubits)
    (d5 : s.bank.qubits.Disjoint anc.qubits) (d6 : oh.qubits.Disjoint anc.qubits)
    (hB : ∀ v, s.B v < 2 ^ s.bank.width) {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h : Sim K π amp Ψ Φ) (ho : o = K + π.length)
    (hcl : ∀ y, CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0)
      (Φ y)) (hn : FiberNorm K π amp) :
    ∃ amp', Sim K (π ++ List.replicate s.bank.width false ++ List.replicate (eraseAndSlots s.w.A.width) true) amp'
      ((NProg.toX (eraseN A' bk oh anc B' o)).eval Ψ)
      ((eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval Φ) ∧
      FiberNorm K (π ++ List.replicate s.bank.width false ++ List.replicate (eraseAndSlots s.w.A.width) true) amp' := by
  subst hA' hbk hB' ho
  exact ⟨_, Sim.erase hE s oh anc hA2 hoh hanc d1 d2 d3 d4 d5 d6 hB h hcl, hn.erase _ _⟩

/-- Lane ve's erase output satisfies `I₁₂` on every branch. -/
theorem erase_inv {η : ℝ} (s : Setup η) (k : ℕ) (Φ : MState qs) (hsupp : ∀ r : Record, r.length ≠ k → Φ r = 0)
    (hP : ∀ r, CleanClosure (s.sf_P qs) (Φ r)) (J I12 : qs.State → Prop) (hJ : ∀ r, J (Φ r))
    (p : ∀ (a : ℂ) φ, J φ → I12 (a • qs.eval (Gate.adj s.qroamG) φ)) (pz : I12 0) (y : Record) :
    I12 ((eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval Φ y) := by
  by_cases hy : y.length = k + s.bank.width
  · rw [← List.take_append_drop k y, eraseX_branch s k Φ hsupp hP _ _ (by simp; omega)]
    exact p _ _ (hJ _)
  · rw [Shor.VE2.eval_support _ hsupp y (by
      rw [Shor.VE2.numMeas_eraseX s.L s.bank s.fix (Shor.VE2.classical_fixGate _ _ _ _)]; exact hy)]
    exact pz

set_option maxHeartbeats 1600000 in
/-- **The window composition** (conditional on VE-Q1b's `NativeEraseBlock` and the explicit `WinHyp`). The
squared-weight normalisation of the deleted AND slots (VE-fibers' `FiberNorm`) is carried along. -/
theorem window_sim (hE : NativeEraseBlock qs) {η : ℝ} {R : RunLayout} {i : ℕ} {s : Setup η} {K : ℕ}
    {π : List Bool} (H : WinHyp (qs := qs) R i s K π) {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h0 : Sim K π amp Ψ Φ) (hn0 : FiberNorm K π amp) (hI : ∀ y, H.I 0 (Φ y)) :
    ∃ amp' : Record → ℂ,
      Sim K (π ++ winTail R i) amp' ((R.window i).bodyX.eval Ψ)
        ((MGateX.seq (.unitary (H_reg s.w.A)) s.winX).eval Φ) ∧ FiberNorm K (π ++ winTail R i) amp' ∧
      ∀ y, H.I 13 ((MGateX.seq (.unitary (H_reg s.w.A)) s.winX).eval Φ y) := by
  have z0 : ∀ g : LowGate, LowerGateClass.evalL g (0 : qs.State) = 0 := fun g => MGate.lowGate_evalL_zero_state _
  have zg : ∀ U : Gate, qs.eval U (0 : qs.State) = 0 := eval_zero'
  have sm : ∀ g : LowGate, ∀ (a : ℂ) (v : qs.State), LowerGateClass.evalL g (a • v) = a • LowerGateClass.evalL g v :=
    fun g => LowerGateClass.evalL_smul g
  -- 0. pre: `H(A ++ work)` against `H_reg A ;; GH`
  have s1 := Sim.hlist h0 ((R.A (R.sched.getD i 0)).qubits ++ R.work.qubits)
    (fun φ => qs.eval s.w.GH (qs.eval (H_reg s.w.A) φ)) (by simp only [zg]) (fun y => by
      show _ = qs.eval (H_reg s.w.env.work.active) _
      rw [H.hA, H.hW]; exact pre_agree _ _ _)
  have i1 : ∀ y, H.I 1 (qs.eval s.w.GH (qs.eval (H_reg s.w.A) (Φ y))) := fun y => H.p0 _ (hI y)
  -- 1. lookup
  have s2 := Sim.pure s1 _ (pure_lookupN _ _ _ _ _ _) (qs.eval s.qroamG) (zg _)
    (fun y => (H.aLk _ (i1 y)).1) (fun y => (H.aLk _ (i1 y)).2)
  have n2 := hn0.pure (NProg.numMeas (R.lookupP i (R.sched.getD i 0)))
  have i2 := fun y => H.p1 _ (i1 y)
  -- 2. U1
  have s3 := Sim.map s2 (LowerGateClass.evalL (R.site1 i)) (LowerGateClass.evalL s.site1) (z0 _) (z0 _) (sm _)
    (fun y => by rw [H.s1])
  have i3 := fun y => H.p2 _ (i2 y)
  -- 3–5. F_M†, F_D, U2, F_D†
  have s4 := Sim.pure s3 _ (pure_qftN _ _ _ _).2 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.workQ s.p)))
    (z0 _) (fun y => (H.aQ1 _ (i3 y)).1) (fun y => (H.aQ1 _ (i3 y)).2)
  have n4 := n2.pure (NProg.numMeas (NProg.adj (R.qftP R.workQ)))
  have i4 := fun y => H.p3 _ (i3 y)
  have s5 := Sim.pure s4 _ (pure_qftN _ _ _ _).1 (LowerGateClass.evalL (GradQFT.pgQFT s.dcQ s.p))
    (z0 _) (fun y => (H.aQ2 _ (i4 y)).1) (fun y => (H.aQ2 _ (i4 y)).2)
  have n5 := n4.pure (NProg.numMeas (R.qftP R.dcQ))
  have i5 := fun y => H.p4 _ (i4 y)
  have s6 := Sim.map s5 (LowerGateClass.evalL (R.site2 i)) (LowerGateClass.evalL s.site2) (z0 _) (z0 _) (sm _)
    (fun y => by rw [H.s2])
  have i6 := fun y => H.p5 _ (i5 y)
  have s7 := Sim.pure s6 _ (pure_qftN _ _ _ _).2 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.dcQ s.p)))
    (z0 _) (fun y => (H.aQ3 _ (i6 y)).1) (fun y => (H.aQ3 _ (i6 y)).2)
  have n7 := n5.pure (NProg.numMeas (NProg.adj (R.qftP R.dcQ)))
  have i7 := fun y => H.p6 _ (i6 y)
  -- 6. U3
  have s8 := Sim.pure s7 _ (pure_u3N _ _ _ _ _) (qs.eval s.w.G3) (zg _)
    (fun y => (H.aU3 _ (i7 y)).1) (fun y => (H.aU3 _ (i7 y)).2)
  have n8 := n7.pure (NProg.numMeas R.u3P)
  have i8 := fun y => H.p7 _ (i7 y)
  -- 7. U4: H flag, measure, guarded block
  have s9a := Sim.map s8 (LowerGateClass.evalL (LowGate.H R.flag)) (qs.eval (Gate.H s.w.flag)) (z0 _) (zg _) (sm _)
    (fun y => by rw [H.hflag]; exact evalL_H_eq _ _)
  have s9b := Sim.measure' s9a s.L_adm R.flag s.w.flag H.hflag
  have ib : ∀ y, H.Ib (y.getLastD false) ((MGateX.measureReset s.w.flag).eval (fun y => qs.eval (Gate.H s.w.flag)
        (qs.eval s.w.G3 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.dcQ s.p))
          (LowerGateClass.evalL s.site2 (LowerGateClass.evalL (GradQFT.pgQFT s.dcQ s.p)
            (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.workQ s.p)) (LowerGateClass.evalL s.site1
              (qs.eval s.qroamG (qs.eval s.w.GH (qs.eval (H_reg s.w.A) (Φ y))))))))))) y) :=
    branch_last s.w.flag _ H.Ib H.p8z (fun y b => H.p8m _ b (H.p8 _ (i8 y)))
  obtain ⟨a9, s9, n9⟩ := Sim.guard' s9b R.u4B (pure_u4Block _ _ _ _ _ _ _ _ _ _) (u4G s) (R.oFlag i)
    (by rw [H.hoF]; simp only [List.length_append, List.length_replicate, RunLayout.lookupP, RunLayout.u3P, RunLayout.qftP]; omega)
    (fun y hy => H.aU4 _ (hy ▸ ib y)) (fun y hy => H.aU4f _ (hy ▸ ib y)) n8.measure
  have i9 : ∀ y, H.I 9 ((MGateX.ffLow fun r => if r.getLastD false then u4G s else LowGate.id).eval
      ((MGateX.measureReset s.w.flag).eval (fun y => qs.eval (Gate.H s.w.flag)
        (qs.eval s.w.G3 (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.dcQ s.p))
          (LowerGateClass.evalL s.site2 (LowerGateClass.evalL (GradQFT.pgQFT s.dcQ s.p)
            (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT s.workQ s.p)) (LowerGateClass.evalL s.site1
              (qs.eval s.qroamG (qs.eval s.w.GH (qs.eval (H_reg s.w.A) (Φ y)))))))))))) y) := by
    intro y
    have := ib y
    show H.I 9 (LowerGateClass.evalL (if y.getLastD false = true then u4G s else LowGate.id) _)
    cases hy : y.getLastD false
    · rw [hy] at this; rw [ite_eq_right (by simp), LowerGateClass.evalL_id]; exact H.p8f _ this
    · rw [hy] at this; rw [ite_eq_left rfl]; exact H.p8t _ this
  -- 8. F_M, U5
  have s10 := Sim.pure s9 _ (pure_qftN _ _ _ _).1 (LowerGateClass.evalL (GradQFT.pgQFT s.workQ s.p))
    (z0 _) (fun y => (H.aQ4 _ (i9 y)).1) (fun y => (H.aQ4 _ (i9 y)).2)
  have n10 := n9.pure (NProg.numMeas (R.qftP R.workQ))
  have i10 := fun y => H.p9 _ (i9 y)
  have s11 := Sim.map s10 (LowerGateClass.evalL (R.site5 i)) (LowerGateClass.evalL s.site5) (z0 _) (z0 _) (sm _)
    (fun y => by rw [H.s5])
  have i11 := fun y => H.p10 _ (i10 y)
  -- 9. erase
  obtain ⟨a12, s12, n12⟩ := Sim.erase' hE s _ _ (R.eOh (R.sched.getD i 0)) (R.eAnc (R.sched.getD i 0)) _ (R.oErase i)
    H.hA H.hbank H.hB H.eA2 H.eoh H.eanc H.ed1 H.ed2 H.ed3 H.ed4 H.ed5 H.ed6 H.eB s11
    (by rw [H.hoE]; simp only [List.length_append, List.length_replicate, List.length_singleton, RunLayout.lookupP, RunLayout.u3P, RunLayout.qftP, RunLayout.u4B]; omega)
    (fun y => H.aE _ (i11 y)) n10
  have i12 := erase_inv s _ _ s11.main (fun y => cc_mono (fun b hb => hb.1) (H.aE _ (i11 y))) _ _ i11 H.p11 H.p11z
  -- the components' terminal `unitary id`, then post: `H(work)` against `adj GH`
  have s13 := Sim.map s12 (LowerGateClass.evalL LowGate.id) id (z0 _) rfl (sm _)
    (fun y => LowerGateClass.evalL_id _)
  have s14 := Sim.hlist s13 R.work.qubits (qs.eval (Gate.adj s.w.GH)) (zg _) (fun y => by
    show _ = qs.eval (Gate.adj (H_reg s.w.env.work.active)) _
    rw [H.hW]; exact post_agree _ _)
  refine ⟨_, Sim.cast_pat s14 ?_, FiberNorm.cast_pat n12 ?_, fun y => H.p12 _ (i12 y)⟩ <;>
    simp only [winTail, List.append_assoc, H.hbank, H.hA, RunLayout.u4B, RunLayout.lookupP, RunLayout.qftP,
      RunLayout.u3P]

end

end Shor.VE2.Native
