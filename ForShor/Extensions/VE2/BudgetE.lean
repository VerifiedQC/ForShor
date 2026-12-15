/-
Provenance (VE-2, V8 numerics: the selected31 total with VE-P9 discharged; by hand). `BudgetTotal.total_e` with
C7/C8 supplied by the promoted VE-P9 (`Proofs/Leaf`: `Shor.VE2.Reference.ve_p9_bound`, `ve_p9_real`).
-/
import ForShor.Extensions.VE2.BudgetTotal
import ForShor.Extensions.VE2.Proofs.Leaf

/-!
# VE-2 error total at selected31, unconditional except H_syn

`total_e_Hsyn`: `157 · Efin + Ephase + Eqft + Eom + Esyn + Ecat ≤ 0.0046373` (IF's admitted total). The only
hypotheses are the two bounds of the labelled hypothesis **H_syn** (rotation synthesis): the readout-synthesis
words `Esyn ≤ 1.26e-8` and the catalyst prep/inverse-prep words `Ecat ≤ 8.6e-12`. Ekerå's Theorem 3 does not enter
the budget; it stays a labelled hypothesis of the success statement only.
-/

namespace Shor.VE2.Budget

open Shor.W1.RunSharp

/-- **The selected31 error total**, H_syn the only hypothesis. -/
theorem total_e_Hsyn {Esyn Ecat : ℝ} (H_syn_readout : Esyn ≤ 1.26e-8) (H_syn_catalyst : Ecat ≤ 8.6e-12) :
    157 * winVal_e + ephaseReal + eqftReal + eomReal + Esyn + Ecat ≤ 0.0046373 :=
  total_e Shor.VE2.Reference.ve_p9_bound Shor.VE2.Reference.ve_p9_real H_syn_readout H_syn_catalyst

end Shor.VE2.Budget

/-- info: 'Shor.VE2.Budget.total_e_Hsyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Budget.total_e_Hsyn
