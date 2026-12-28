import ForShor.Lowering.Tree.Connector.Statements

/-!
# `Ctrl` connector proofs

The control connector statements of `Connector/Statements.lean`, proved. The
proofs are the accepted AP-2b run03 proofs (strict sketch-first, hardened check
PASS, audit PASS, 6/6 faithful), moved here with the statements unchanged
(`runs/AP-2b/run03/lean/Final.lean`, against library `cc9bba1`).

`ctrlSem_X_CNOT` is new: a `CNOT` is the exact controlled form of an
`X` on another qubit, in every low-gate semantics. Its concrete instance at the
standard model is in `ForShor/Lowering/Tree/NonVacuity.lean`.
-/

namespace ForShor.Lowering.Tree

open Shor
/-- **`ctrlSem_id`.** The identity's controlled form is the identity. -/
theorem ctrlSem_id (q : ℕ) : CtrlSem q (.unitary .id) (.unitary .id) := by
  refine ⟨.id, .id, rfl, rfl, fun qs _ _ _ ψ => ⟨?_, ?_, ?_⟩⟩
  · simp [LowerGateClass.evalL_id]
  · simp [LowerGateClass.evalL_id]
  · rw [LowerGateClass.evalL_id]
    exact MeasureClass.measProj_idempotent qs (qubitReg q) 1 ψ


/-- **`ctrlSem_X_CNOT`.** `CNOT c t` is the exact `c`-controlled form of `X t`, for `c ≠ t`. -/
theorem ctrlSem_X_CNOT (c t : ℕ) (hct : c ≠ t) :
    CtrlSem c (.unitary (.X t)) (.unitary (.CNOT c t)) := by
  have hct' : c ∉ (qubitReg t).qubits := by
    simpa [Shor.Readout.mem_qubitReg] using hct
  have h0 : ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (L : LowGate),
      LowerGateClass.evalL (qs := qs) L 0 = 0 := fun qs _ _ L =>
    map_zero (Shor.Readout.lowL (qs := qs) L)
  refine ⟨.X t, .CNOT c t, rfl, rfl, fun qs _ _ _ ψ => ⟨?_, ?_, ?_⟩⟩
  · have := Shor.Readout.linearMap_ext_ket
      (Shor.Readout.lowL (.CNOT c t) ∘ₗ (MeasureClass.measProj (qubitReg c) 0).toLinearMap)
      (MeasureClass.measProj (qubitReg c) 0).toLinearMap (fun x => ?_) ψ
    · simpa using this
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Shor.Readout.lowL_apply,
        Shor.Readout.measProj_qubitReg_ket]
      cases hx : RegEncoding.bit c x
      · simp [LowerGateClass.evalL_CNOT_ket, Shor.cnotBasis, hct, hx]
      · simp [h0, hx]
  · have := Shor.Readout.linearMap_ext_ket
      (Shor.Readout.lowL (.CNOT c t) ∘ₗ (MeasureClass.measProj (qubitReg c) 1).toLinearMap)
      (Shor.Readout.lowL (.X t) ∘ₗ (MeasureClass.measProj (qubitReg c) 1).toLinearMap)
      (fun x => ?_) ψ
    · simpa using this
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Shor.Readout.lowL_apply,
        Shor.Readout.measProj_qubitReg_ket]
      cases hx : RegEncoding.bit c x
      · simp [h0]
      · simp [LowerGateClass.evalL_CNOT_ket, LowerGateClass.evalL_X_ket, Shor.cnotBasis, hct, hx]
  · have := Shor.Readout.linearMap_ext_ket
      ((MeasureClass.measProj (qubitReg c) 1).toLinearMap ∘ₗ Shor.Readout.lowL (.X t) ∘ₗ
        (MeasureClass.measProj (qubitReg c) 1).toLinearMap)
      (Shor.Readout.lowL (.X t) ∘ₗ (MeasureClass.measProj (qubitReg c) 1).toLinearMap)
      (fun x => ?_) ψ
    · simpa using this
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Shor.Readout.lowL_apply,
        Shor.Readout.measProj_qubitReg_ket]
      cases hx : RegEncoding.bit c x
      · simp [h0]
      · simp [LowerGateClass.evalL_X_ket, Shor.Readout.measProj_qubitReg_ket,
          RegEncoding.bit_writeNat_out _ _ _ _ hct', hx]


/-- **`conn_ctrl_seq`.** Control composes with `Seq`, exactly costed by `Cost.seq`. -/
theorem conn_ctrl_seq {E : CostEnv} {q : ℕ} {L : Finset ℕ} {a b a' b' : MLowGate}
    {ca cb : Cost}
    (ha : CtrlSem q a a') (hb : CtrlSem q b b')
    (hsa : Sat E (insert q L) ca a')
    (hsb : Sat E (MLowGate.after a' (insert q L)) cb b') :
    CtrlSem q (.seq a b) (.seq a' b') ∧
      Sat E (insert q L) (Cost.seq ca cb) (.seq a' b') := by
  refine ⟨?_, conn_seq hsa hsb⟩
  obtain ⟨ua, ua', hua, hua', ha'⟩ := ha
  obtain ⟨ub, ub', hub, hub', hb'⟩ := hb
  refine ⟨LowGate.seq ua ub, LowGate.seq ua' ub', by simp [unitaryOf, hua, hub],
    by simp [unitaryOf, hua', hub'], ?_⟩
  intro qs _ _ _ ψ
  obtain ⟨aA, aB, aC⟩ := ha' qs ψ
  obtain ⟨bA, -, -⟩ := hb' qs ψ
  obtain ⟨-, bB, bC⟩ := hb' qs (LowerGateClass.evalL ua (MeasureClass.measProj (qubitReg q) 1 ψ))
  simp only [LowerGateClass.evalL_seq]
  refine ⟨by rw [aA, bA], ?_, ?_⟩
  · rw [aB]
    rw [aC] at bB
    exact bB
  · rw [aC] at bC
    exact bC


/-- **`conn_ctrl_lib`.** A `PhaseProductLowerer`'s controlled plan is ready and lowers to the controlled gate. -/
theorem conn_ctrl_lib (P : PhaseProductLowerer) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] (hP : P.policy.Admissible)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : CWorkspaceOKOf P.need ctrl x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    PhaseLoweringOffersReady qs (P.cplan ctrl phi x z) ψ ∧
    LowerGateClass.evalL (qs := qs) (P.lowerCSignedPhaseProd ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ := by
  exact ⟨P.cready qs hP ctrl phi x z ψ hws hclean,
    P.lowerCSignedPhaseProd_correct qs hP ctrl phi x z ψ hws hclean⟩


/-- A construction with a single `LowGate` is measurement-free. -/
private theorem sf_unitaryOf_coherent (g : MLowGate) (u : LowGate) (h : unitaryOf g = some u) :
    coherentM g = true := by
  induction g generalizing u with
  | unitary g => simp [coherentM]
  | seq a b iha ihb =>
    simp only [unitaryOf] at h
    rcases hA : unitaryOf a with _ | ua <;> rcases hB : unitaryOf b with _ | ub <;> simp [hA, hB] at h
    simp [coherentM, iha ua hA, ihb ub hB]
  | measureReset _ => simp [unitaryOf] at h
  | ffPhase _ _ => simp [unitaryOf] at h

/-- Both sides of a `CtrlSem` pair are measurement-free. -/
theorem CtrlSem.coherent {q : ℕ} {g g' : MLowGate} (h : CtrlSem q g g') :
    coherentM g = true ∧ coherentM g' = true := by
  obtain ⟨u, u', hu, hu', _⟩ := h
  exact ⟨sf_unitaryOf_coherent g u hu, sf_unitaryOf_coherent g' u' hu'⟩


/-- `CtrlSem.coherent`, local copy used below. -/
private theorem sf_ctrlSem_coherent {q : ℕ} {g g' : MLowGate} (h : CtrlSem q g g') :
    coherentM g = true ∧ coherentM g' = true := by
  obtain ⟨u, u', hu, hu', _⟩ := h
  exact ⟨sf_unitaryOf_coherent g u hu, sf_unitaryOf_coherent g' u' hu'⟩

/-- **`conn_ctrl_refuses_measured`.** A measured body has no controlled form. -/
theorem conn_ctrl_refuses_measured {E : CostEnv} (c : NodeContract)
    (hspec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc)
    (hm : coherentM c.den = false) :
    c.ctrl? = none := by
  rcases h : c.ctrl? with _ | cc
  · rfl
  · rw [h] at hspec
    obtain ⟨q, hsp⟩ := hspec cc (by simp)
    have := (sf_ctrlSem_coherent hsp.sem).1
    change coherentM c.den = true at this
    simp [hm] at this


/-- **`conn_ctrl`.** Under `Ctrl`, the tree charges exactly the controlled form's contract. -/
theorem conn_ctrl {E : CostEnv} (q : ℕ) (c : NodeContract) (cc : CoreContract)
    (hctrl : c.ctrl? = some cc)
    (hc : Honours E c.toCoreContract)
    (hspec : CtrlSpec E q c.toCoreContract cc) :
    Honours E cc ∧ cc.controlled = true ∧ cc.inLive = insert q c.inLive ∧
      coherentM c.den = true ∧ coherentM cc.den = true ∧
      Sat E cc.inLive cc.cost cc.den := by
  have hs := sf_ctrlSem_coherent hspec.sem
  exact ⟨hspec.honours, hspec.controlled, hspec.in_live, hs.1, hs.2, hspec.honours.cost_exact⟩

end ForShor.Lowering.Tree
