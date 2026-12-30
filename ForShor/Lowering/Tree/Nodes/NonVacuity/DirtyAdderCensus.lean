import ForShor.Lowering.Tree.Nodes.DirtyAdderCensus

/-!
# Concrete witnesses for the dirty-adder census bridge
-/

namespace ForShor.Lowering.Tree.NonVacuityDirtyAdderCensus

open Shor.AF.Quotient ForShor.Lowering.Tree.CensusBridge

theorem nv_inRange_128 : inRangeWidth 128 := ⟨by decide, by decide⟩
theorem nv_inRange_2048 : inRangeWidth 2048 := ⟨by decide, by decide⟩
theorem nv_inRange_16384 : inRangeWidth 16384 := ⟨by decide, by decide⟩

theorem nv_ctrlModAddUB_128 : RustSpec.ctrlModAddUB 128 = 14082 := by
  rw [dirty_adder_census_eq 128 nv_inRange_128]
  exact numerals_agree.2.2.2.2.1

theorem nv_ctrlModAddUB_2048 : RustSpec.ctrlModAddUB 2048 = 356354 := by
  rw [dirty_adder_census_eq 2048 nv_inRange_2048]
  exact numerals_agree.2.2.2.2.2.1

theorem nv_ctrlModAddUB_16384 : RustSpec.ctrlModAddUB 16384 = 3637250 := by
  rw [dirty_adder_census_eq 16384 nv_inRange_16384]
  exact numerals_agree.2.2.2.2.2.2

theorem nv_carry_strict_lt_ub : Census.carry 2 0 false < Census.carryUB 2 false := by
  decide

#print axioms census_spec_agrees
#print axioms dirty_adder_census_eq
#print axioms numerals_agree
#print axioms bound_is_not_count
#print axioms nv_ctrlModAddUB_2048

end ForShor.Lowering.Tree.NonVacuityDirtyAdderCensus
