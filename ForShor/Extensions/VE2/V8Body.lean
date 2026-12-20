/-
Handoff (lane ve, uncommitted): V8, the run-level body bound and lifetime composition on the compact interface.
Intended path: ForShor/Extensions/VE2/V8Body.lean. Inputs:
- VE-layout `Inputs`, `Inputs.round_ready`, `Inputs.prefix_step`, `idealX_isom`, `Inputs.lifetime`;
- VE-cat `BlockBound`, `BlockBound.append`, `BlockBound.readout`, `BodyBound.of_round_blocks`;
- VE-run `Run.*`;
- the window step `∀ i < M, (S i).WinStepClaim qs` (ve `WindowStep.winStep` with VE-P21–P24).
-/
import ForShor.Extensions.VE2.IdealEntry
import ForShor.Extensions.VE2.CompactExact
import ForShor.Extensions.VE2.Proofs.QFTLayers
import ForShor.Extensions.VE2.Proofs.GradQFT

open Shor Shor.W1 Shor.VE2 Shor.VE2.Leaf Shor.VE2.GradQFT Compose

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem v8_adj_iso {L : LowGate} (hL : sf_IsoFrag L) (x : qs.State) :
    ‖LowerGateClass.evalL (LowGate.adj L) x‖ = ‖x‖ := by
  obtain ⟨ξ, rfl⟩ := sf_Surj_Frag (qs := qs) hL x
  rw [LowerGateClass.evalL_adj_apply, sf_norm_evalL_IsoFrag hL]

/-- The measured window is a record-respecting isometry (`MGateX.Isom`), given the diagonal sites. -/
theorem winX_isom {D1 D2 D5 : DiagPhase qs} (h1 : ∀ ψ, LowerGateClass.evalL s.site1 ψ = D1.op ψ)
    (h2 : ∀ ψ, LowerGateClass.evalL s.site2 ψ = D2.op ψ) (h5 : ∀ ψ, LowerGateClass.evalL s.site5 ψ = D5.op ψ) :
    s.winX.Isom qs := by
  have site : ∀ {g : LowGate} {D : DiagPhase qs}, (∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) →
      (lowX g).Isom qs := fun e _ ψ => by rw [e]; exact QFTLayers.sf_diag_isometry _ ψ
  have pg : ∀ ws : List ℕ, (lowX (pgQFT ws s.p)).Isom qs := fun ws _ ψ =>
    sf_norm_evalL_IsoFrag (sf_Frag_pgQFT ws s.p) ψ
  have pga : ∀ ws : List ℕ, (lowX (LowGate.adj (pgQFT ws s.p))).Isom qs := fun ws _ ψ =>
    v8_adj_iso (sf_Frag_pgQFT ws s.p) ψ
  have hm (l : List ℕ) : (measureList l).Isom qs := by
    induction l with
    | nil => trivial
    | cons q l ih => exact ⟨trivial, ih⟩
  have lc : ∀ (G : Gate) (hc : Lowered.Classical G) (ψ : qs.State),
      ‖LowerGateClass.evalL (lowC s.L G hc) ψ‖ = ‖ψ‖ := fun G hc ψ => by
    rw [evalL_lowC s.L_adm, norm_eval_gate]
  have u4 : (u4X s.L s.w.flag s.sU4 s.sU4_classical).Isom qs := by
    refine ⟨trivial, trivial, fun r ψ => ?_⟩
    dsimp only
    split_ifs
    · simp only [LowerGateClass.evalL_seq]
      rw [lc (Gate.X s.w.flag) trivial, sf_norm_evalL_H, lc s.sU4 s.sU4_classical, sf_norm_evalL_H,
        lc (Gate.X s.w.flag) trivial]
    · rw [LowerGateClass.evalL_id]
  have er : (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).Isom qs :=
    ⟨trivial, hm _, isom_lowC s.L_adm _ _⟩
  exact ⟨trivial, trivial, site h1, pga _, pg _, site h2, pga _, trivial, u4, pg _, site h5, er, trivial⟩

end Shor.VE2.Setup

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- The per-round charge: the window budget at `εe` with the selected31 allowances, plus the readout cutoff. -/
noncomputable def roundCharge (S : ℕ → Setup η) (i : ℕ) : ℝ :=
  (S i).winBudget W1.RunSharp.εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) +
    ∑ t ∈ Finset.range (Run.addr S i).width, Real.pi * (Cutoff.dropW 25 (Run.offset S i + t) : ℝ)

/-- The per-round charge list: the window (slot 0) and the readout (slot 1). -/
noncomputable def roundEps (S : ℕ → Setup η) (i : ℕ) : ℕ → ℝ :=
  Catalyst.splice 1 (fun _ => (S i).winBudget W1.RunSharp.εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5))
    (fun _ => ∑ t ∈ Finset.range (Run.addr S i).width, Real.pi * (Cutoff.dropW 25 (Run.offset S i + t) : ℝ))

theorem sum_roundEps (S : ℕ → Setup η) (i : ℕ) :
    ∑ k ∈ Finset.range 2, roundEps S i k = roundCharge S i := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, roundEps, Catalyst.sum_splice]
  simp [roundCharge]

/-- **V8, body bound.** Every round of the actual body is within `roundCharge` of the ideal round on the
ideal prefix, given the window step for every window. -/
theorem ComparisonInputs.body (h : R.ComparisonInputs S qs b) (step : ∀ i < R.sched.length, (S i).WinStepClaim qs) :
    Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length) (Run.actualBody S R.sched.length)
      (fun i => ∑ k ∈ Finset.range 2, roundEps S i k) := by
  set M := R.sched.length
  have hsites : ∀ i < M, ∃ D1 D2 D5 : DiagPhase qs,
      (∀ ψ, LowerGateClass.evalL (S i).site1 ψ = D1.op ψ) ∧ (∀ ψ, LowerGateClass.evalL (S i).site2 ψ = D2.op ψ) ∧
      (∀ ψ, LowerGateClass.evalL (S i).site5 ψ = D5.op ψ) := by
    intro i hi
    obtain ⟨D1, D2, D5, e1, e2, e5, -⟩ := (h.phases i hi).diagonal
    have w := h.route.link.window i hi
    refine ⟨D1, D2, D5, ?_, ?_, ?_⟩
    · intro ψ; rw [← w.site1]; exact e1 ψ
    · intro ψ; rw [← w.site2]; exact e2 ψ
    · intro ψ; rw [← w.site5]; exact e5 ψ
  have iso : ∀ (t : Bool) i, i < M → (if t then (S i).idealX else (S i).winX).Isom qs := by
    intro t i hi
    cases t
    · obtain ⟨D1, D2, D5, e1, e2, e5⟩ := hsites i hi
      exact (S i).winX_isom e1 e2 e5
    · exact idealX_isom (S i)
  have hlen : ∀ i, ([Run.pre S true i, Readout.readout (Run.addr S) (Run.bank S) M id i] : List MGateX).length = 2 :=
    fun _ => rfl
  have key := Catalyst.BodyBound.of_round_blocks (S := S) (M := M)
    (fun i => [Run.pre S true i, Readout.readout (Run.addr S) (Run.bank S) M id i])
    (fun i => [Run.pre S false i, Readout.readout (Run.addr S) (Run.bank S) M (fun _ => 25) i])
    (roundEps S) iso (fun i hi => by
      have ready := h.round_ready hi
      have hpre : Catalyst.BlockBound (R.idealPrefix S qs b i) [Run.pre S true i] [Run.pre S false i]
          (fun _ => (S i).winBudget W1.RunSharp.εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5)) := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro g hg; obtain rfl := List.mem_singleton.mp hg; exact ⟨trivial, iso true i hi⟩
        · intro g hg; obtain rfl := List.mem_singleton.mp hg; exact ⟨trivial, iso false i hi⟩
        · intro k hk
          have hk0 : k = 0 := by simpa using hk
          subst hk0
          simpa [prefixState, runSteps] using h.prefix_step hi (step i hi)
      have hro := Catalyst.BlockBound.readout (qs := qs) S M i ready.pre_mass
      exact ⟨hpre.append hro, rfl, rfl⟩)
  simpa only [hlen] using key

theorem Inputs.body (h : R.Inputs S inst qs b) (step : ∀ i < R.sched.length, (S i).WinStepClaim qs) :
    Catalyst.BodyBound qs R.cat b (Run.idealBody S R.sched.length) (Run.actualBody S R.sched.length)
      (fun i => ∑ k ∈ Finset.range 2, roundEps S i k) := h.comparison.body step

/-- **V8 on the compact exact-gradient interface** (VE-words `Inputs.compact_exact_lifetime`). The synthesised
readout words are charged once (`assignedReadout`); the catalyst preparation is **not** charged here. It is
charged once on the native side, between the synthesised and the exact preparation (VE-cat). -/
theorem Inputs.compact_exact_tv (h : R.Inputs S inst qs b)
    (step : ∀ i < R.sched.length, (S i).WinStepClaim qs) :
    Compose.lawDist qs ((R.compactExactPulses S).eval (MState.init (qs.ket b)))
      ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) / 2 ≤
      (∑ i ∈ Finset.range R.sched.length, roundCharge S i) + (assignedReadout R.run : ℝ) := by
  have hl := h.compact_exact_lifetime (h.body step)
  simpa only [sum_roundEps] using hl

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.compact_exact_tv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.compact_exact_tv
