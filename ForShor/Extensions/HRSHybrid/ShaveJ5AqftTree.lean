import ForShor.Extensions.HRSHybrid.ShaveJ5AqftBand
import ForShor.Emit.Reflect.AFTreeShorDoc
import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFKickFullDoc

/-!
# The tree's J5 with the approximate-QFT driver (owner ruling M1 group 2, 2026-12-13; lane B, build 20)

`.grow` offers the approximate-QFT driver on a tree's scratch comparator, so `.shave` prints it.

* **Construction.** `j5AqftTreeCoreR P t ch ctx hw` is the repaired driver core (`j5LowerR`) through the tree
  lowerer `ofTreeShaved P t`. It is P-AF21's `j5AqftCoreR` with the tree's lowerer: the atoms are the tree's J5 sites,
  and the approximated roles' sites are their choice's circuit. `arithmeticCT` is forshor_aqft's `tableCT` through the
  tree lowerer. The release `zeroDealloc scratch 1` sits in front of the first Step-4 site when the scratch role is not
  exact.
* With banded families (A4) on the families the driver leaves exact: `j5AqftTreeCoreRB` (`j5LowerRB`, A4's
  `bandedQFT` through the tree lowerer).
* In kick form: `j5AqftTreeCoreRK` (`j5LowerRK` with the tree, `lowerGateK P t (ofTreeShaved P t)`). The driver's
  sites are never kicked. Its kick templates are not printed (`kick_ir` omitted), as for the tree's J5 itself.
* **Printed form.** `AFSym.Driver.treeDriverDoc P t a banded` is the tree's full board (`treeFullDoc`'s
  construction), with the entry templates rewritten by the driver (`driverTemplate`) and then by A4's band rewrite
  (`bandTemplate`). The direct-phase, classic and table templates are added. Every product call is renamed to the tree
  (`renameCalls treeTarget`); the tree's own templates are kept.
* **Status: derived.** P-AF21's correctness and P-AF21p's peak are proved through `ofPolicyShaved`
  (`sf_J5Atoms_corePlan`, `sf_pk_*`, `ofPolicyShavedFacts`). Lane K2's tree twins cover J5 itself
  (`j5Tree_*_correct`, `j5TreeCoherentPeak2048`), not the driver core. So no theorem names the tree driver core, and
  the certificate and label read `derived` (`treeCertificate`, `treeLabelStatus`). The figure is J5's tree figure.
  Cells: `ShaveJ5AqftTreeTests.lean`.
-/

namespace Hybrid
namespace J5Aqft

open Shor ArithmeticAQFT ArithmeticAQFT.Submission

/-- **The repaired J5 driver core through the tree lowerer.** -/
def j5AqftTreeCoreR (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerR ⟨PhaseProductLowerer.ofTreeShaved P t, ch⟩ ctx (corePlan ctx) (j5Erase_wsOK _ rfl ctx (corePlan ctx) hw)

/-- The same with banded families (`cuts`, family ↦ cut) on the exact sites the driver leaves (`j5LowerRB`). -/
def j5AqftTreeCoreRB (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (cuts : List (String × ℕ)) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRB ⟨PhaseProductLowerer.ofTreeShaved P t, ch⟩ cuts ctx (corePlan ctx) (j5Erase_wsOK _ rfl ctx (corePlan ctx) hw)

/-- `j5LowerRK` (B17a) through a tree `t`: lane K's kick lowering of the atoms and the exact sites with tree `t`. -/
def j5LowerRKT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : AF.KickLower.KRun) (cls : AF.KickLower.Classifier)
    (A : ArithmeticPolicy) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (p.erase ctx) → LowGate
  | .atom g _, h => AF.KickLower.lowerGateK P t A.compiler k 1 cls g h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s
      (match A.choice (siteRole s) with
       | .exact => AF.KickLower.lowerGateK P t A.compiler k 1 cls (.QFT (siteRegister ctx s)) h
       | c => c.circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerRKT P t k cls A ctx a h.1) (j5LowerRKT P t k cls A ctx b h.2)
  | .adj a, h => .adj (j5LowerRKT P t k cls A ctx a h)

/-- **The tree's repaired J5 driver core in kick form.** -/
def j5AqftTreeCoreRK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : AF.KickLower.KRun)
    (cls : AF.KickLower.Classifier) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRKT P t k cls ⟨PhaseProductLowerer.ofTreeShaved P t, ch⟩ ctx (corePlan ctx) hw

/-- `j5LowerRKT` with banded families (`cuts`): the banded families' exact sites are A4's `bandedQFT`, unkicked (as
the printed `shave_qft_band_ext`). -/
def j5LowerRKBT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : AF.KickLower.KRun) (cls : AF.KickLower.Classifier)
    (A : ArithmeticPolicy) (cuts : List (String × ℕ)) (ctx : ArithmeticContext) :
    (p : ArithmeticPlan) → A.compiler.GateWorkspaceOK (p.erase ctx) → LowGate
  | .atom g _, h => AF.KickLower.lowerGateK P t A.compiler k 1 cls g h
  | .qft s, h => scratchRelease ctx (A.choice (siteRole s)) s
      (match A.choice (siteRole s), cuts.lookup (roleFamily (siteRole s)) with
       | .exact, some c => Hybrid.QftBand.bandedQFT A.compiler c (siteRegister ctx s) h
       | .exact, none => AF.KickLower.lowerGateK P t A.compiler k 1 cls (.QFT (siteRegister ctx s)) h
       | c, _ => c.circuit A.compiler (siteRegister ctx s) h)
  | .seq a b, h => .seq (j5LowerRKBT P t k cls A cuts ctx a h.1) (j5LowerRKBT P t k cls A cuts ctx b h.2)
  | .adj a, h => .adj (j5LowerRKBT P t k cls A cuts ctx a h)

/-- **The tree's driver core with banded families, in kick form.** -/
def j5AqftTreeCoreRKB (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : AF.KickLower.KRun)
    (cls : AF.KickLower.Classifier) (ch : Role → FourierChoice) (cuts : List (String × ℕ)) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : LowGate :=
  j5LowerRKBT P t k cls ⟨PhaseProductLowerer.ofTreeShaved P t, ch⟩ cuts ctx (corePlan ctx) hw

/-- J5's round core through the tree lowerer (the tree board's printed `shave_readout_round`). -/
def j5TreeCore (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ctx : ArithmeticContext)
    (hw : (PhaseProductLowerer.ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) : LowGate :=
  (PhaseProductLowerer.ofTreeShaved P t).lowerGate (AF.fullBoardAF 1 ctx.coreGate) (AF.fullBoardAF_wsOK _ rfl 1 _ hw)

end J5Aqft
end Hybrid

namespace Shor
namespace AFSym
namespace Driver

open IR
open Lean (Json)

/-- **The tree's J5 + driver full board**, with banded families `banded` (A4) on the families the driver leaves exact. -/
def treeDriverDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : AqftDriver) (banded : List String) : Doc :=
  let base := treeDoc P t
  let ent := [shaveShorTemplate, shaveReadoutRoundTemplate].map fun tm =>
    let tm := driverTemplate a tm
    if banded.isEmpty then tm else bandTemplate banded tm
  let extra := addTemplates
    (if a.roles.all (·.2.isExact) then [] else
      [HRSHybrid.leadingQftTemplate, HRSHybrid.classicQftTemplate, qftBandTemplate, qftBandExtTemplate])
    (if banded.isEmpty then [] else [qftBandTemplate, qftBandExtTemplate])
  { templates := (base.templates ++ ent ++ extra).map fun tm =>
      if treeKeeps P tm.name then tm else { tm with body := renameCalls treeTarget tm.body }
    opaqueFns := (fullDoc P).opaqueFns
    entry := "shave_shor" }

/-- The kick templates at threshold `m` through a tree. They are `KSym.kickTemplatesAt` with lane K's tree product
(`KSym.treeDocK`: `kick_tree`, `kick_ctree` and the tree's nodes) in place of the policy's dispatcher. The kicked sites
and the kicked QFT (`kick_using`, `kick_cusing`, `kick_qft`) call the tree (`KickLower.prodOps P t`). The tree's own
nodes keep their `kick_product` calls on `.bands` children. -/
def treeKickTemplatesAt (P : ShorLoweringPolicy) (t : ShorLoweringTree) (m : ℕ) : List Template :=
  let caller (n : String) : Bool := n.startsWith "kick_using" || n.startsWith "kick_cusing" || n.startsWith "kick_qft"
  let tr : String → String := fun n =>
    if n == "kick_product" then "kick_tree" else if n == "kick_cproduct" then "kick_ctree" else n
  (((KSym.treeDocK P t m).templates ++ [KSym.qftTemplateK, KSym.qftExtTemplateK]).filter (·.name.startsWith "kick_")).map
    (fun tm => KSym.renameTemplate s!"_m{m}" (if caller tm.name then { tm with body := renameCalls tr tm.body } else tm))

/-- **The tree's J5 + driver kick document**: `treeDriverDoc` plus `kick_shor` / `kick_readout_round`. The entries go
through the driver rewrite, the band rewrite and lane K's `KSym.retarget`, and are renamed to the tree. The tree's
kick templates are added at every threshold a kicked scope uses (`treeKickTemplatesAt`). The construction is
`Hybrid.J5Aqft.j5AqftTreeCoreRK` (`…RKB` with bands). -/
def treeDriverDocK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (a : AqftDriver) (banded : List String)
    (σ : AF.KickLower.KScopes) (p : AF.KickLower.KParams) : Doc :=
  let scopes : List AF.KickLower.KScope := [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent]
  let ms := (scopes.filterMap fun s => (σ s).map (·.mstar p)).eraseDups
  let base := treeDriverDoc P t a banded
  let rt (tm : Template) (nm : String) : Template :=
    let t1 : Template := { tm with body := (driverNode a true false tm.body).1 }
    let t2 := if banded.isEmpty then t1 else bandTemplate banded t1
    { name := nm, wParams := t2.wParams, aParams := t2.aParams, rParams := t2.rParams,
      body := renameCalls treeTarget (KSym.retarget σ p t2.body),
      provenance := tm.provenance ++ " (tree, driver, kick form)" }
  { base with
    templates := base.templates ++ [rt shaveShorTemplate "kick_shor", rt shaveReadoutRoundTemplate "kick_readout_round"] ++
      ms.flatMap (treeKickTemplatesAt P t)
    entry := "kick_shor" }

/-- The symbolic `kick_ir` of the tree's J5 + driver board (`treeDriverDocK`). An automatic AF-B2r threshold depends on
the board's W and is omitted, as on the policy board (`driverBandKickIr`). -/
def treeDriverKickIr (P : ShorLoweringPolicy) (t : ShorLoweringTree) (board : String) (a : AqftDriver)
    (banded : List String) (σ : AF.KickLower.KScopes) : Json :=
  let kicked := (AF.KickDoc.fullBoardScopes board).filterMap σ
  if kicked.any (fun f => match f with | .b2r 0 => true | _ => false) then
    Json.mkObj [("schema", Json.str "forshor.kick-ir/v1"), ("representation", Json.str "omitted"),
      ("why", Json.str "an automatic threshold mstar_for(W, g) depends on the full board's W, which K4 chooses")]
  else
    (KSym.kickIrSymbolicOf (treeDriverDocK P t a banded σ { W := 4, g := 0 }) 0).mergeObj (Json.mkObj [("mstar",
      Json.str "per scope (shave_kick_full_board.mstar); the kick templates of threshold m are suffixed _m<m>"),
      ("entry", Json.str "kick_shor (coherent) / kick_readout_round (semiclassical round)"),
      ("driver", Json.str "Shor.AFSym.Driver.treeDriverDocK: the tree's J5 kick board with the driver's sites (and the banded families' shave_qft_band_ext at cut_<family>), never kicked; the products of the kicked sites through the tree (kick_tree / kick_ctree); the construction Hybrid.J5Aqft.j5AqftTreeCoreRK (j5AqftTreeCoreRKB banded)")])

/-- The tree driver board's certificate: derived. -/
def treeCertificate : String × String :=
  ("derived", "derived (not Lean-certified): the tree's J5 with the approximate-QFT driver (Hybrid.J5Aqft.j5AqftTreeCoreR per multiplication, through ofTreeShaved); P-AF21's driver certificates (j5AqftR_measured / j5AqftR_coherent) are proved through ofPolicyShaved and the tree's J5 twins (j5Tree_*_correct) do not cover the driver core; no tree theorem composes them yet")

/-- The tree driver board's certificate where D4tree's applicability test holds, semiclassical readout. It is lanes
D1tree/D2tree/D4tree's measured estimate (`Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured`, applied to the menu cell by
`TreeMenu.measured` / `TreeMenu.cell`). -/
def treeKickMeasuredCertificate : String × String :=
  ("Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured", "certified (error estimate, not a peak): Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured : J5AqftTreeKickMeasuredStmt P t, applied to this cell by Hybrid.J5Aqft.KickCert.TreeMenu.measured (TreeMenu.Eligible: reference multiplier, no banded family, a driver passing R:aqft-parameter, one non-B3 kick form on every scope). The measured readout of the kicked tree driver cores (Hybrid.J5Aqft.j5AqftTreeCoreRK), from the catalyst-attached input, is within 2 sum_j (kickEpsT_j + coreQFTBudget_j + stepErr 1600 eta) of the ideal readout (record distribution). It holds for every gradient with 4 <= W <= 64; the full board's W is the consumer's choice. The serialized kick_ir reads back to the construction (Lean cells, ShaveJ5AqftTreeTests); the consumer's price gate is separate")

/-- The tree driver board's qubit label: derived. -/
def treeLabelStatus : String :=
  "derived (not Lean-certified): the figure is the tree's J5 figure (theorem_plain); the driver core's peak is proved through ofPolicyShaved (j5AqftR_peakA, j5AqftR_runPeak2048), not through the tree lowerer"

/-- The tree driver record's `circuit`: the tree's driver core actually lowered per multiplication (never the policy
core `j5AqftCoreR`), by whether the board is in kick form and whether it has banded families. -/
def treeCircuitName (kicked banded : Bool) : String :=
  match kicked, banded with
  | false, false => "Hybrid.J5Aqft.j5AqftTreeCoreR (per multiplication; the tree's J5 core through ofTreeShaved P t with each approximated role's sites by its choice)"
  | false, true => "Hybrid.J5Aqft.j5AqftTreeCoreRB (per multiplication; the tree's J5 core through ofTreeShaved P t with each approximated role's sites by its choice and the banded families' exact sites by Hybrid.QftBand.bandedQFT)"
  | true, false => "Hybrid.J5Aqft.j5AqftTreeCoreRK (per multiplication; KickLower.lowerGateK P t (ofTreeShaved P t) on the atoms and exact sites, the driver's sites by their choice, never kicked)"
  | true, true => "Hybrid.J5Aqft.j5AqftTreeCoreRKB (per multiplication; KickLower.lowerGateK P t (ofTreeShaved P t) on the atoms and exact sites, the driver's sites by their choice and the banded families' by Hybrid.QftBand.bandedQFT, never kicked)"

/-- The tree driver board's qubit label in kick form, where no peak theorem applies: derived. The kick census excludes transforms supplied by the driver or a band. The baseline is the tree's J5 figure (that one is `qubits_plain`, beside `theorem_plain`). -/
def treeKickLabelStatus : String :=
  "derived (not Lean-certified): the peak is computed from the kick census (shave_kick_full_board.qubits: the tree's J5 kick board with the driver's and the banded families' transforms out of the kick census, the kick-form peak at Lean's W by the window rule KickBoardQ.boardQ); qubits_plain is the unkicked tree J5 figure (theorem_plain). No peak theorem covers this configuration through the tree lowerer"

/-- D4tree's exact peak of the measured tree driver in kick form, on any tree matching the T-20jk guard. -/
def t20jkPeakTheorem : String := "Hybrid.J5Aqft.KickCert.TreeMenu.t20jk_covered_peak"

/-- The tree driver board's qubit label on T-20jk's configuration, at the printed gradient width `W` and figure `Q`
(the printer checks `Q = 8792 + 2 W` and `4 ≤ W ≤ 64` before printing it). -/
def t20jkPeakStatus (W Q : Nat) : String :=
  s!"Lean-certified: Q = {Q} = 8792 + 2W at Lean's W = {W}: {t20jkPeakTheorem} c hc inst hN p hw. The measured tree driver (Hybrid.J5Aqft.j5AqftTreeSemiclassicalK) restores its live set Hybrid.J5Aqft.TreeKickWalk.scLive. The total peak includes that live set. Conditions: any resolved tree passing t20jkCovered (one-qubit negation, shave, semiclassical readout, scratch comparator, Ross-Selinger primitive, uniform leaf with AF-B2u on every scope, reference design, no approximate-CT cut, scratch directCT 40 with work and data carry exact), every 2048-bit modulus, 4 <= W <= 64 and any g. The theorem does not choose W or estimate the error."

end Driver
end AFSym
end Shor
