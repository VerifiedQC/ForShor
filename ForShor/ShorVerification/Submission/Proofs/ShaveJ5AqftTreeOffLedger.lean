import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeOff

/-! No-scope ledger. Even an ordinary phase on the sentinel would be counted, so the
zero result uses the layout bound. The circuit identities themselves do not need it. -/

set_option autoImplicit false

namespace Hybrid.J5Aqft.TreePlain

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickLower Shor.AF.SF16 Shor.AF.KickCert TreeKickWalk

private theorem ledger_unused (g : LowGate) (h : sentinel ∉ g.usedQubits) : ledgerUnits g = 0 := by
  induction g with
  | seq a b ia ib =>
    simp only [LowGate.usedQubits, Finset.mem_union, not_or] at h
    rw [ledgerUnits, ia h.1, ib h.2, add_zero]
  | adj a ia => exact ia h
  | Phase q θ =>
    have hq : q ≠ sentinel := fun he => h (Finset.mem_singleton.mpr he.symm)
    simp [ledgerUnits, hq]
  | _ => rfl

private theorem choice_zero (P : ShorLoweringPolicy) (t : ShorLoweringTree) (r : ExtReg)
    (h : (ofTreeShaved P t).QFTReserveOK r) (c : FourierChoice)
    (fits : c.Fits (ofTreeShaved P t) r) (hs : sentinel ∉ r.ownedQubits) :
    ledgerUnits (c.circuit (ofTreeShaved P t) r h) = 0 := by
  have ha : sentinel ∉ r.active.qubits.toFinset := fun hx => hs (List.mem_append_left _ (List.mem_toFinset.mp hx))
  cases c with
  | exact =>
    apply sf16r2_ledger_eq_zero
    exact fun hq => hs (sf_N7_printed_footprintTq t P (.QFT r) h (Finset.mem_coe.mpr hq))
  | classic n => exact ledger_unused _ (fun hq => ha (lowerPlan_owned (truncPlan r.active n) hq))
  | directCT n => exact ledger_unused _ (fun hq => ha (lowerPlan_owned (leadingPlan r.active n) hq))
  | arithmeticCT n =>
    apply ledger_unused
    intro hq
    have hf : TableReserveOK (ofTreeShaved P t) n r := fits.2
    rcases Finset.mem_union.mp (tableCT_owned (ofTreeShavedFacts P t) hf.explicitWorkspace hq) with hx | hw
    · exact ha hx
    · exact hs (List.mem_append_right _ (tableReserve_subset _ n r (List.mem_toFinset.mp hw)))

private theorem plan_zero (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (q : ArithmeticPlan) (h : (ofTreeShaved P t).GateWorkspaceOK (q.erase ctx))
    (hs : sentinel ∉ (q.erase ctx).qubitSupport) :
    ledgerUnits (j5LowerR ⟨ofTreeShaved P t, ch⟩ ctx q (j5Erase_wsOK _ rfl ctx q h)) = 0 := by
  induction q with
  | atom g _ =>
    exact sf16r2_ledger_eq_zero (sf_printedTq t P g h) (fun hq => hs (sf_printed_foot_subTq t P g h _ hq))
  | qft s =>
    have hz := choice_zero P t (siteRegister ctx s) h (ch (siteRole s)) (fits s) hs
    dsimp only [j5LowerR]
    unfold scratchRelease
    split <;> first | exact hz | exact (zero_add _).trans hz
  | seq a b ia ib =>
    have ha := ia h.1 (fun hq => hs (Or.inl hq))
    have hb := ib h.2 (fun hq => hs (Or.inr hq))
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  | adj a ia => exact ia h hs

theorem core_zero (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate)
    (fits : ∀ s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister ctx s))
    (x : ExtReg) (hc : ctx.ctrl ∈ x.active.qubits) (ht : layoutTop (layout x ctx) < sentinel) :
    ledgerUnits (j5AqftTreeCoreR P t ch ctx hw) = 0 := by
  refine plan_zero P t ch ctx fits (corePlan ctx) hw ?_
  intro hq
  apply not_lt_of_ge ht.le
  apply sf_layoutTop_gt (layout x ctx) sentinel
  rcases cmodMul_qubitSupport (c := ctx.ctrl) ctx.c ctx.N ctx.hworkspace ctx.hstep4 hq with h | h
  · exact Or.inl (h.symm ▸ List.mem_append_left _ hc)
  · exact Or.inr h

private theorem init_zero (r : Reg) : ledgerUnits (initY1Low r) = 0 := by
  unfold initY1Low
  split <;> rfl

private theorem hadamards_zero (r : Reg) : ledgerUnits (hRegLow r) = 0 := by
  suffices aux : ∀ (qs : List ℕ) (g : LowGate), ledgerUnits g = 0 →
      ledgerUnits (qs.foldl (fun a q => LowGate.seq (.H q) a) g) = 0 from aux r.qubits .id rfl
  intro qs
  induction qs with
  | nil => exact fun _ h => h
  | cons q qs ih =>
    intro g hg
    exact ih (.seq (.H q) g) (by simp [ledgerUnits, hg])

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {inst : ShorOrderFindingInstance} {m : ℕ}

set_option maxRecDepth 8192 in
theorem measured_ledger_zero (hP : P.Admissible) (p : KParams) (hsize : KickSizeOK inst m)
    (ch : Role → FourierChoice) (hw : scWorkspace P t inst m)
    (fits : ∀ j s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (scContext P t inst m j) s)) :
    ledgerUnitsM (scOffMode P t p .ledger ch inst m hw) = 0 := by
  rw [scOffMode_eq hP]
  let rl := scLayout P t inst m
  let U := fun j => j5AqftTreeCoreR P t ch (scContext P t inst m j) (hw j)
  have hc : scControl P t inst m ∈ rl.x.active.qubits := List.get_mem _ _
  have ht := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hsize).1
  have hU : ∀ j, ledgerUnits (U j) = 0 := fun j =>
    core_zero P t ch (scContext P t inst m j) (hw j) (fits j) rl.x hc ht
  have hr : ∀ n, ledgerUnitsM (lowRounds U (scControl P t inst m) n) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [lowRounds_succ, lowRound, ledgerUnitsM, ih, hU, ledgerUnits, add_zero]
  exact (congrArg₂ (· + ·) (init_zero rl.data.active) (hr (regSize rl.x.active))).trans (zero_add _)

set_option maxRecDepth 8192 in
theorem coherent_ledger_zero (hP : P.Admissible) (p : KParams) (hsize : KickSizeOK inst m)
    (ch : Role → FourierChoice) (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m)
    (fits : ∀ e q, q ∈ (coLayout P t inst m).x.active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (coContext P t inst m e q) s)) :
    ledgerUnits (coOffMode P t p .ledger ch inst m hq hw) = 0 := by
  rw [coOffMode_eq hP]
  let rl := coLayout P t inst m
  let A := fun e q => if h : q ∈ rl.x.active.qubits then
    j5AqftTreeCoreR P t ch (coContext P t inst m e q) (hw e q h) else LowGate.id
  have ht := (sf16r2_layoutTop_lt_sentinelTq t P hP inst m hsize).2
  have hA : ∀ e q, ledgerUnits (A e q) = 0 := by
    intro e q
    unfold A
    split
    · next h => exact core_zero P t ch (coContext P t inst m e q) _ (fits e q h) rl.x h ht
    · rfl
  have hs : ∀ qs e, ledgerUnits (lowSteps A e qs) = 0 := by
    intro qs
    induction qs with
    | nil => exact fun _ => rfl
    | cons q qs ih => intro e; rw [lowSteps, ledgerUnits, hA, ih, add_zero]
  have hz : ledgerUnits ((ofTreeShaved P t).lowerGate (IQFT rl.x) hq) = 0 := by
    apply sf16r2_ledger_eq_zero
    intro h
    have hx : sentinel ∈ rl.x.ownedQubits := sf_N7_printed_footprintTq t P (IQFT rl.x) hq (Finset.mem_coe.mpr h)
    exact (not_lt_of_ge ht.le) (sf_layoutTop_gt rl _ (Or.inl hx))
  change ledgerUnits (coherentCircuit rl.x.active rl.data.active A ((ofTreeShaved P t).lowerGate (IQFT rl.x) hq)) = 0
  rw [coherentCircuit, ledgerUnits, ledgerUnits, ledgerUnits, hadamards_zero, init_zero, hs, hz, add_zero,
    add_zero, add_zero]

end Hybrid.J5Aqft.TreePlain
