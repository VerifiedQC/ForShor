import ForShor.Extensions.HRSHybrid.ShaveKick
import ForShor.Emit.Reflect.AFKickBoardQ
import ForShor.Extensions.HRSHybrid.AFKickRouteDoc

/-! # Live HRS Step-4 regression theorems

These theorems target the **live** `afProviderK` and `AF.KickBoardQ` definitions directly,
rather than a separate copy of the Step-4 provider.

Reference scopes are instantiated with the leaf `cma8`, so
`refScopes .step4 = refScopes .hybridSite = some (.b2r 8)` holds by reduction.  The direct
override `{ step4 := some .direct }` resolves `.step4` to `none` while `.hybridSite` stays
`some (.b2r 8)`; the non-vacuity theorem observes an actual P4 gate and separates the two.
-/

namespace Shor.IR.HRSHybrid.Step4Live

open Hybrid Hybrid.AFProvider ArithmeticAQFT Reference AF AF.KickLower AF.KickBoards
open Shor.AF.KickBoardQ
open Shor.IR.HRSHybrid.ShaveKick

/-- The leaf used by the parent `ScopeProbe` (`cma8`). -/
def refLeaf : PhaseLeaf := .cma ⟨25, 5, by decide, by decide, by decide⟩ (some 8) .rossSelinger

/-- Reference declaration scopes for the leaf `cma8`. -/
def refScopes : KScopes := KScopes.ofDecl false .rossSelinger refLeaf .reference

/-- A declaration that overrides Step 4 with the plain AF lowering. -/
def direct4 : FullRunDesign := { step4 := some .direct }

/-- Declaration scopes for the leaf `cma8`. -/
def scopes (d : FullRunDesign) : KScopes := KScopes.ofDecl false .rossSelinger refLeaf d

/-- The pre-repair live provider: P4 reads `.hybridSite`. -/
def afProviderKPreStep4 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (L : PhaseProductLowerer)
    (k : KRun) (ctx : ArithmeticContext) : SiteProvider :=
  { afProviderK P t L k ctx with site4 := middleK P t L k .hybridSite }

/-- The pre-repair live core, for reference-preservation statements. -/
def afCoreAtKPreStep4 (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) (mode : KMode) : LowGate :=
  let Lw := PhaseProductLowerer.ofPolicyShaved P
  let ctx := refContextL Lw inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (afProviderKPreStep4 P .bands Lw (hybridRun P σ p inst m mode) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- P4 now reads the declaration's `.step4` scope. -/
theorem afProviderK_site4_step4 (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (L : PhaseProductLowerer) (k : KRun) (ctx : ArithmeticContext) :
    (afProviderK P t L k ctx).site4 = middleK P t L k .step4 := rfl

/-- P3 keeps the leaf's `.hybridSite` scope. -/
theorem site3_hybridSite (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (L : PhaseProductLowerer) (k : KRun) (ctx : ArithmeticContext) :
    (afProviderK P t L k ctx).site3 = middleK P t L k .hybridSite := rfl

/-- Generic reference-preservation shape: equal scope resolutions give the old P4. -/
theorem afProviderK_site4_of_scopes_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (L : PhaseProductLowerer) (k : KRun) (ctx : ArithmeticContext)
    (h : k.σ .step4 = k.σ .hybridSite) :
    (afProviderK P t L k ctx).site4 = middleK P t L k .hybridSite := by
  rw [afProviderK_site4_step4]
  unfold middleK
  rw [h]

theorem refScopes_step4 : refScopes .step4 = refScopes .hybridSite := rfl

theorem refScopes_values :
    refScopes .step4 = some (.b2r 8) ∧ refScopes .hybridSite = some (.b2r 8) := ⟨rfl, rfl⟩

theorem direct4_scopes :
    scopes direct4 .step4 = none ∧ scopes direct4 .hybridSite = some (.b2r 8) := ⟨rfl, rfl⟩

/-- Reference P4 is exactly the pre-repair P4 (`middleK … .hybridSite`). -/
theorem afProviderK_reference_site4 (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (ctx : ArithmeticContext) :
    (afProviderK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P refScopes p inst m) ctx).site4 =
    middleK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P refScopes p inst m) .hybridSite := by
  exact afProviderK_site4_of_scopes_eq P .bands _ _ ctx (by rfl)

/-- **Reference equality for the live provider.** -/
theorem afProviderK_reference_unchanged (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (ctx : ArithmeticContext) :
    afProviderK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P refScopes p inst m) ctx =
    afProviderKPreStep4 P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P refScopes p inst m) ctx := by
  unfold afProviderKPreStep4
  rw [← afProviderK_reference_site4 P p inst m ctx]

/-- **Reference equality for the live core** (published `.gadget` mode). -/
theorem afCoreAtK_reference_unchanged (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) :
    afCoreAtK P refScopes p inst m c ctrl .gadget =
      afCoreAtKPreStep4 P refScopes p inst m c ctrl .gadget := by
  simp only [afCoreAtK, afCoreAtKPreStep4, afProviderK_reference_unchanged]

/-- Observe only the outer `LowGate.sequence` spine. -/
private def hasFourEntries : LowGate → Bool
  | .seq _ (.seq _ (.seq _ (.seq _ _))) => true
  | _ => false

/-- Direct4 non-vacuity at an actual emitted P4 operation: the live direct site is the plain AF
middle, while the pre-repair site is the kicked B2r middle. -/
theorem direct4_emitted_gate_nonvacuity (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (ctx : ArithmeticContext) :
    (afProviderK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx).site4
        (Reg.interval 0 2) (Reg.interval 2 2) (-2 / 16) ≠
    (afProviderKPreStep4 P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx).site4
        (Reg.interval 0 2) (Reg.interval 2 2) (-2 / 16) := by
  intro h
  have bad := congrArg hasFourEntries h
  change false = true at bad
  cases bad

/-- The direct Step-4 declaration changes the live P4 site. -/
theorem direct4_site4_nonvacuity (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (ctx : ArithmeticContext) :
    (afProviderK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx).site4 ≠
    (afProviderKPreStep4 P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx).site4 := by
  intro h
  exact direct4_emitted_gate_nonvacuity P p inst m ctx
    (congrArg (fun f : Middle => f (Reg.interval 0 2) (Reg.interval 2 2) (-2 / 16)) h)

/-- The direct Step-4 declaration changes the live provider. -/
theorem direct4_provider_nonvacuity (P : ShorLoweringPolicy) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (ctx : ArithmeticContext) :
    afProviderK P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx ≠
    afProviderKPreStep4 P .bands (PhaseProductLowerer.ofPolicyShaved P)
      (hybridRun P (scopes direct4) p inst m) ctx := by
  intro h
  exact direct4_site4_nonvacuity P p inst m ctx (congrArg SiteProvider.site4 h)

/-- The hybrid board offers `.step4`. -/
theorem boardScopes_step4 : (boardScopes .hybrid false).contains .step4 = true := rfl

/-- The uncontrolled product rows: P3 remains on `.hybridSite`, P4 is keyed `.step4`;
widths and multiplicities are unchanged. -/
theorem hybridRows_P4_step4 :
    (hybridRows.filterMap fun
      | (s, true, false, x, z, n) => some (s, x - 1, z - 1, n)
      | _ => none) =
    [(.step2, workW, dataW + 1, 1),
     (.hybridSite, 1, dataW + 1, 1),
     (.step4, workW, dataW + 1, 4)] := rfl

/-- The cut/flag census's P4 row is keyed `.step4` for both Step-3 variants. -/
theorem cutRows_P4_step4 (flag : Bool) :
    ((cutRows flag).filterMap fun r => if r.1 = .site4 then some r.2.1 else none) = [.step4] := by
  cases flag <;> rfl

end Shor.IR.HRSHybrid.Step4Live