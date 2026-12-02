import ApproxQFT.Integration.ArithmeticContext
import ApproxQFT.Step5Residue

namespace ArithmeticAQFT

open Shor Gate

/-- Trace explicit QFT constructors in execution order on the high-level Gate syntax. -/
def qftTrace : Gate → List (Direction × ExtReg)
  | .QFT r => [(.forward, r)]
  | .seq a b => qftTrace a ++ qftTrace b
  | .adj g => (qftTrace g).reverse.map (fun (dir, r) => (dir.flip, r))
  | _ => []

/-- A tagged arithmetic circuit. An atom may contain no explicit untagged QFT. -/
inductive ArithmeticPlan where
  | atom (gate : Gate) (noQft : qftTrace gate = [])
  | qft (site : Site)
  | seq (first last : ArithmeticPlan)
  | adj (body : ArithmeticPlan)

namespace ArithmeticPlan

def erase (ctx : ArithmeticContext) : ArithmeticPlan → Gate
  | .atom gate _ => gate
  | .qft site => .QFT (siteRegister ctx site)
  | .seq first last => .seq (first.erase ctx) (last.erase ctx)
  | .adj body => .adj (body.erase ctx)

/-- Site and direction in execution order. Adjoint reverses the order and flips direction. -/
def calls : ArithmeticPlan → List (Site × Direction)
  | .atom _ _ => []
  | .qft site => [(site, .forward)]
  | .seq first last => first.calls ++ last.calls
  | .adj body => body.calls.reverse.map (fun (site, dir) => (site, dir.flip))

/-- Erasing tags preserves the complete recursive trace. -/
theorem qftTrace_erase (ctx : ArithmeticContext) (plan : ArithmeticPlan) :
    qftTrace (plan.erase ctx) =
      plan.calls.map (fun (site, dir) => (dir, siteRegister ctx site)) := by
  induction plan with
  | atom g h => exact h
  | qft site => rfl
  | seq first last ihFirst ihLast =>
    simp [erase, calls, qftTrace, ihFirst, ihLast]
  | adj body ih =>
    simp [erase, calls, qftTrace, ih, List.map_reverse, List.map_map, Function.comp_def]

end ArithmeticPlan

private theorem qftTrace_H_reg (r : Reg) : qftTrace (H_reg r) = [] := by
  have fold_trace (qs : List ℕ) (acc : Gate) (h : qftTrace acc = []) :
      qftTrace (qs.foldl (fun gate q => Gate.H q ;; gate) acc) = [] := by
    induction qs generalizing acc with
    | nil => exact h
    | cons q qs ih => exact ih (Gate.H q ;; acc) h
  exact fold_trace (regQubits r) Gate.id rfl

private def step1Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let phi : Angle := (2 * (((ctx.c + ctx.N - 1) % ctx.N : ℕ) : ℚ)) / (ctx.N : ℚ)
  .seq (.atom (H_reg ctx.work.active) (qftTrace_H_reg ctx.work.active)) <|
    .seq (.atom (CPhaseProdUsing ctx.ctrl phi ctx.data.active ctx.work.active
      ctx.hworkspace.step1Workspace) rfl) <|
    .adj (.qft .step1)

private def step2Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let dataCarry := ctx.data.grow 1
  let phi : Angle :=
    (2 * (ctx.N : ℚ)) / (2 : ℚ) ^ (regSize ctx.work.active + regSize dataCarry.active)
  .seq (.qft .step2Enter) <|
    .seq (.atom (PhaseProdUsing phi ctx.work.active dataCarry.active ctx.hworkspace.step2Workspace)
      rfl) <|
    .adj (.qft .step2Exit)

private def comparatorMulPlan (ctx : ArithmeticContext) (enter exit : Site) : ArithmeticPlan :=
  let ws := ctx.hstep4.mulWorkspace
  let phi : Angle := (2 * (ctx.N : ℚ)) / (ASize ws.zExt.active : ℚ)
  .seq (.qft enter) <|
    .seq (.atom (PhaseProdUsing phi ctx.work.active ctx.scratch.active ws) rfl) <|
    .adj (.qft exit)

private def step4Plan (ctx : ArithmeticContext) : ArithmeticPlan :=
  let diff : ArithmeticPlan :=
    .atom (cmpLtNWDifference (ctx.data.grow 1) ctx.work ctx.scratch ctx.hstep4.data_can_grow) rfl
  let sign := cmpLtNWSignQubit ctx.scratch
    (ctx.hstep4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))
  .seq (comparatorMulPlan ctx .step4ComputeEnter .step4ComputeExit) <|
    .seq diff <|
    .seq (.atom (Gate.CNOT sign ctx.flag) rfl) <|
    .seq (.adj diff) <|
    -- Assign the sites in reverse inside the adjoint to recover their execution order.
    .adj (comparatorMulPlan ctx .step4UncomputeExit .step4UncomputeEnter)

private def step5Plan (ctx : ArithmeticContext) (residue : ℕ) : ArithmeticPlan :=
  let phi : Angle := (2 * (residue : ℚ)) / (ctx.N : ℚ)
  .adj <|
    .seq (.atom (H_reg ctx.work.active) (qftTrace_H_reg ctx.work.active)) <|
    .seq (.atom (CPhaseProdUsing ctx.ctrl phi (ctx.data.grow 1).active ctx.work.active
      ctx.hworkspace.step5Workspace) rfl) <|
    .adj (.qft .step5)

/-- The five upstream steps, including the multiplier inside each side of the comparator. -/
private def corePlanWithResidue (ctx : ArithmeticContext) (residue : ℕ) : ArithmeticPlan :=
  .seq (step1Plan ctx) <|
  .seq (step2Plan ctx) <|
  .seq (.atom (step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag) rfl) <|
  .seq (step4Plan ctx) (step5Plan ctx residue)

/-- Plan with the pinned Step 5 constant on the full upstream domain. -/
def corePlan (ctx : ArithmeticContext) : ArithmeticPlan :=
  corePlanWithResidue ctx (step5Constant ctx.c ctx.N % ctx.N)

/-- Compute the reduced Step 5 coefficient by extended Euclid. -/
def corePlanFast (ctx : ArithmeticContext) : ArithmeticPlan :=
  corePlanWithResidue ctx (step5Residue ctx.c ctx.N)

theorem corePlanFast_eq (ctx : ArithmeticContext) (hN : 1 < ctx.N) (hc : ctx.c.Coprime ctx.N) :
    corePlanFast ctx = corePlan ctx :=
  congrArg (corePlanWithResidue ctx) (step5Residue_eq ctx.c ctx.N hN hc)

theorem corePlan_erase (ctx : ArithmeticContext) : (corePlan ctx).erase ctx = ctx.coreGate := rfl

/-- Sites of one arithmetic core, in execution order. -/
def coreSites : List Site :=
  [.step1, .step2Enter, .step2Exit, .step4ComputeEnter, .step4ComputeExit,
    .step4UncomputeEnter, .step4UncomputeExit, .step5]

theorem corePlan_calls (ctx : ArithmeticContext) :
    (corePlan ctx).calls = coreSites.map (fun site => (site, siteDirection site)) := rfl

/-- The actual upstream core has exactly the tagged calls, including register and direction. -/
theorem coreGate_qftTrace (ctx : ArithmeticContext) :
    qftTrace ctx.coreGate = coreSites.map (fun site => (siteDirection site, siteRegister ctx site)) := by
  rw [← corePlan_erase ctx, ArithmeticPlan.qftTrace_erase, corePlan_calls, List.map_map]
  rfl

/-- One core per round, including when every round reuses the same control qubit. -/
def coreCallCount (rounds : ℕ) : ℕ := rounds * coreSites.length

end ArithmeticAQFT
