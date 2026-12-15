import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickEligible
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftRun
import ForShor.ShorVerification.Submission.OptIn

/-! # Policy kick-driver eligibility on the actual J5 round and step contexts -/

namespace Hybrid.J5Aqft.KickCert.PolicyFit

open Shor Shor.Readout ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickLower Shor.AF.KickBoards
open Shor.AFSym.Driver (roleChoice toFourier)

/-- The actual menu tests only the approximated roles of the canonical driver. -/
theorem parameters {raw : Option AqftDriver} {a : AqftDriver} (ha : AqftDriver.canon raw = some a)
    (hp : OptIn.aqftParameter raw = true) (r : Role) : (roleChoice a r).ParameterOK := by
  unfold OptIn.aqftParameter OptIn.aqftRoles at hp
  rw [ha] at hp
  have choice (name : String) (c : AqftChoice) (hm : (name, c) ∈ a.roles) : (toFourier c).ParameterOK := by
    by_cases he : c.isExact = true
    · cases c <;> simp_all [AqftChoice.isExact, toFourier, FourierChoice.ParameterOK]
    have h : c.parameterOK = true := List.all_eq_true.mp hp (name, c)
      (List.mem_filter.mpr ⟨hm, by simpa using he⟩)
    cases c <;> simp_all [AqftChoice.parameterOK, toFourier, FourierChoice.ParameterOK, PositiveParameter] <;> omega
  cases r with
  | work => exact choice "work" a.work (by simp [AqftDriver.roles])
  | dataCarry => exact choice "dataCarry" a.dataCarry (by simp [AqftDriver.roles])
  | scratch => exact choice "scratch" a.scratch (by simp [AqftDriver.roles])

section Preparation

variable {P : ShorLoweringPolicy} {inst : ShorOrderFindingInstance} {m : ℕ}
  (b : Board P inst m)

private theorem read_zero (r : Reg) : RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis)) = 0 :=
  (read_zero_iff _ _).mpr (fun _ _ => rfl)

private theorem data_pos : 0 < regSize b.rl.data.active :=
  regSize_pos_of_log2 inst.N (by have := inst.range; omega) _ b.dataWidth

noncomputable def zeroKet : Model.qs.State := Model.qs.ket RegEncoding.zero

theorem measured_start : LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active) zeroKet = b.start := by
  rw [evalL_initY1Low, zeroKet, eval_initY1_start b.rl.data _ (data_pos b) (read_zero _)]
  rfl

/-- The coherent chain receives the real Hadamard-then-initialization state. -/
noncomputable def prepared : Model.qs.State :=
  LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active)
    (LowerGateClass.evalL (qs := Model.qs) (hRegLow b.rl.x.active) zeroKet)

theorem prepared_mem : prepared b ∈ b.span := by
  have hyx : Shor.Disjoint b.rl.data.active b.rl.x.active :=
    Shor.Disjoint.symm (ExtReg.activeDisjoint_of_ownedDisjoint b.space.exponent_data_disjoint)
  rw [prepared, evalL_hRegLow, evalL_initY1Low, zeroKet,
    eval_Hreg_zero_uniform_sum b.rl.x _ (read_zero _), ← gateL_apply (qs := Model.qs), map_smul, map_sum]
  apply b.span.smul_mem
  refine Submodule.sum_mem _ fun i _ => ?_
  let x : Model.qs.Basis := RegEncoding.writeNat b.rl.x.active i.val RegEncoding.zero
  have hy : RegEncoding.toNat b.rl.data.active x = 0 := by
    unfold x
    rw [toNat_left_write_right _ _ hyx, read_zero]
  have hx : b.side x := by
    intro q hq _
    exact (RegEncoding.bit_writeNat_out _ _ _ _ hq).trans (RegEncoding.bit_zero q)
  have hn : 1 < inst.N := by have := inst.range; omega
  rw [gateL_apply, eval_initY1_start b.rl.data x (data_pos b) hy]
  exact Submodule.subset_span ⟨_, ⟨(RegEncoding.toNat_writeNat_of_lt _ _ x (hn.trans_le b.capacity)).trans_lt hn,
    b.write_data x 1 hx⟩, rfl⟩

/-- Both pre-attachment preparations are clean on the kick workspace. -/
theorem initial_clean (σ : KScopes) (p : KParams) :
    AFP12.sf_Cl Model.qs (coreT σ p b.rl)
      (LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active) zeroKet) ∧
    AFP12.sf_Cl Model.qs (coreT σ p b.rl) (prepared b) := by
  rw [measured_start]
  exact ⟨b.span_clean _ _ _ b.start_mem, b.span_clean _ _ _ (prepared_mem b)⟩

end Preparation

local notation "lvl" => Shor.Reference.m2048

variable (P : ShorLoweringPolicy) (hP : P.Admissible)
  (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)

/-! The correctness API takes a total configuration. The peak API uses the real control at
each round and only asks for coherent workspaces on the active exponent. -/

theorem sc_context (j : ℕ) :
    let b := scBoard P hP inst lvl (size2048 inst hN)
    configContext (b.cfg (regSize b.rl.x.active - 1 - j) b.first) = scCtx P inst lvl j := by
  intro b
  change Shor.IR.HRSHybrid.refContextL (ofPolicyShaved P) inst lvl
    (inst.a ^ (2 ^ (regSize b.rl.x.active - 1 - j)) % inst.N) (b.control b.first) = _
  rw [b.control_eq b.mem]
  rfl

theorem co_context (e q : ℕ) (hq : q ∈ (ReferenceAF.allocateLayout (ofPolicyShaved P) inst lvl).x.active.qubits) :
    let b := coBoard P hP inst lvl (size2048 inst hN)
    configContext (b.cfg e q) = coCtx P inst lvl e q := by
  intro b
  change coCtx P inst lvl e (b.control q) = _
  rw [b.control_eq hq]

include hP hN in
theorem sc_workspace : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst lvl j).coreGate := by
  intro j
  rw [← sc_context P hP inst hN j]
  exact Board.workspace _ _ _

include hP hN in
theorem co_workspace : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst lvl).active.qubits →
      (ofPolicyShaved P).GateWorkspaceOK (coCtx P inst lvl e q).coreGate := by
  intro e q hq
  rw [← co_context P hP inst hN e q hq]
  exact Board.workspace _ _ _

include hP hN in
theorem iqft_workspace : (ofPolicyShaved P).GateWorkspaceOK (IQFT (ReferenceAF.x (ofPolicyShaved P) inst lvl)) :=
  (coBoard P hP inst lvl (size2048 inst hN)).ws.2.2.2

include hP hN in
theorem sc_fits (ch : Role → FourierChoice) (hc : ∀ r, (ch r).ParameterOK) (j : ℕ) (s : Site) :
    (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (scCtx P inst lvl j) s) := by
  rw [← sc_context P hP inst hN j]
  exact Board.fits _ ch hc _ _ s

include hP hN in
theorem co_fits (ch : Role → FourierChoice) (hc : ∀ r, (ch r).ParameterOK) (e q : ℕ)
    (hq : q ∈ (ReferenceAF.allocateLayout (ofPolicyShaved P) inst lvl).x.active.qubits) (s : Site) :
    (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (coCtx P inst lvl e q) s) := by
  rw [← co_context P hP inst hN e q hq]
  exact Board.fits _ ch hc _ _ s

private theorem core_eq {P : ShorLoweringPolicy} {k : KRun} {cls : Classifier} {ch : Role → FourierChoice}
    {x y : ArithmeticContext} {hx : (ofPolicyShaved P).GateWorkspaceOK x.coreGate}
    {hy : (ofPolicyShaved P).GateWorkspaceOK y.coreGate} (h : x = y) :
    j5AqftCoreRK P k cls ch x hx = j5AqftCoreRK P k cls ch y hy := by
  subst y
  rfl

variable (σ : KScopes) (p : KParams) (ch : Role → FourierChoice)

/-- The measured estimate uses exactly the rounds of `j5AqftSemiclassicalK` after data initialization. -/
theorem sc_rounds :
    let b := scBoard P hP inst lvl (size2048 inst hN)
    let n := regSize b.rl.x.active
    lowRounds (fun j => b.gate σ p ch (n - 1 - j) b.first) b.first n =
      lowRounds (fun j => j5AqftCoreRK P (j5Run σ p b.rl) (j5Classifier b.rl) ch
        (scCtx P inst lvl j) (sc_workspace P hP inst hN j)) b.first n := by
  intro b n
  apply congrArg (fun f => lowRounds f b.first n)
  funext j
  exact core_eq (sc_context P hP inst hN j)

private theorem steps_eq {A B : ℕ → ℕ → LowGate} (xs : List ℕ) (e : ℕ)
    (h : ∀ i q, q ∈ xs → A i q = B i q) : lowSteps A e xs = lowSteps B e xs := by
  induction xs generalizing e with
  | nil => rfl
  | cons q qs ih =>
    rw [lowSteps_cons, lowSteps_cons, h e q List.mem_cons_self,
      ih (e + 1) (fun i c hc => h i c (List.mem_cons_of_mem _ hc))]

/-- The total configuration and `j5AqftCoherentK`'s guarded family give identical multiplier
chains. The inactive branch never runs. This says nothing about the following exponent IQFT. -/
theorem co_steps :
    let b := coBoard P hP inst lvl (size2048 inst hN)
    let xs := b.rl.x.active.qubits
    lowSteps (b.gate σ p ch) 0 xs = lowSteps (fun e q => if h : q ∈ xs then
      j5AqftCoreRK P (j5Run σ p b.rl) (j5Classifier b.rl) ch (coCtx P inst lvl e q)
        (co_workspace P hP inst hN e q h) else .id) 0 xs := by
  intro b xs
  apply steps_eq
  intro e q hq
  rw [dite_eq_left hq]
  exact core_eq (co_context P hP inst hN e q hq)

end Hybrid.J5Aqft.KickCert.PolicyFit
