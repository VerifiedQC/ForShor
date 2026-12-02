import ApproxQFT.Integration.ArithmeticPlan

namespace ArithmeticAQFT

open Shor

example : coreSites.length = 8 := by decide

example : coreSites.countP (fun s => siteDirection s == .forward) = 4 := by decide
example : coreSites.countP (fun s => siteDirection s == .inverse) = 4 := by decide

example : coreSites.countP (fun s => siteRole s == .work) = 2 := by decide
example : coreSites.countP (fun s => siteRole s == .dataCarry) = 2 := by decide
example : coreSites.countP (fun s => siteRole s == .scratch) = 4 := by decide

example : coreSites.Nodup := by decide

example : siteDirection .step5 = .forward := rfl

example :
    coreSites = [.step1, .step2Enter, .step2Exit, .step4ComputeEnter, .step4ComputeExit,
      .step4UncomputeEnter, .step4UncomputeExit, .step5] := rfl

example (ctx : ArithmeticContext) :
    (corePlan ctx).calls = coreSites.map (fun site => (site, siteDirection site)) :=
  corePlan_calls ctx

example (ctx : ArithmeticContext) :
    qftTrace ctx.coreGate = coreSites.map (fun site => (siteDirection site, siteRegister ctx site)) :=
  coreGate_qftTrace ctx

example : widthFormula 4 7 3 .work = 7 ∧
    widthFormula 4 7 3 .dataCarry = 5 ∧ widthFormula 4 7 3 .scratch = 14 := by decide

example : coreCallCount 0 = 0 := rfl
example : coreCallCount 3 = 24 := rfl

-- All three invocations use the same control in ctx.
example (ctx : ArithmeticContext) :
    (qftTrace (Gate.seq ctx.coreGate (Gate.seq ctx.coreGate ctx.coreGate))).length = 24 := by
  simp only [qftTrace, coreGate_qftTrace, List.length_append, List.length_map]
  rfl

#print axioms siteRegister_width
#print axioms WorkWidthCertificate.extra_eq
#print axioms roleWidth_eq_formula
#print axioms roleWidth_eq_precision_formula
#print axioms ArithmeticPlan.qftTrace_erase
#print axioms corePlan_erase
#print axioms corePlan_calls
#print axioms coreGate_qftTrace

end ArithmeticAQFT
