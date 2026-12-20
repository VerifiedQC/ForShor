import ForShor.Extensions.VE2.Windowed.VisitForward
import ForShor.Extensions.VE2.Windowed.VisitTrip

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

#print axioms visit_static
#print axioms passes_static
#print axioms ready_of_clean
#print axioms ready_tail
#print axioms table_lookup
#print axioms visit_run
#print axioms forward_run
#print axioms borrowed_query
#print axioms trip

namespace Fixture

open GeneralLeaf

def lo : Block := ⟨0, [1], [5], [5]⟩
def hi : Block := ⟨2, [3], [6], [7]⟩
def src : Source := fun B j => (if B = [0, 1] then 4 else 5) + j

def input (dirty : Bool) : Model.qs.Basis := fun q =>
  if q = 8 then dirty else decide (q = 1 ∨ q = 3)

-- Both visits read [true, false]. Wire 5 becomes live only after lo releases it.
set_option maxRecDepth 4096 in
theorem nonvacuity (dirty : Bool) :
    Good src 4 1 6 1 8 [lo, hi] ∧ Ready src 1 (input dirty) [lo, hi] ∧
    lo.fwd = R src 1 hi ∧ hi.rev ≠ hi.fwd ∧
    RegEncoding.bit 8 (input dirty) = dirty ∧
    table (2 / 3) 4 1 lo.B ((D 4 lo).map fun q => RegEncoding.bit q (input dirty)) = 1 ∧
    table (2 / 3) 4 1 hi.B ((D 4 hi).map fun q => RegEncoding.bit q (input dirty)) = 1 ∧
    EncodeY.Runs Model.qs
      (Q src (2 / 3) 4 1 [lo, hi] ++ U src (2 / 3) 4 1 [lo, hi])
      (input dirty) (input dirty) := by
  have good : Good src 4 1 6 1 8 [lo, hi] := by
    refine ⟨⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_,
      ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_, trivial⟩
    all_goals simp [Apart, ports, R, D, src, lo, hi, Block.B, zWire, List.range_succ] <;> decide
  have ready : Ready src 1 (input dirty) [lo, hi] := by
    refine ⟨?_, ?_, trivial⟩
    · intro q hq
      change q ∈ [4, 5, 5] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    · intro q hq
      change q ∈ [5, 6, 7] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
  refine ⟨good, ready, rfl, by decide, rfl, ?_, ?_,
    trip src (2 / 3) 4 1 6 1 8 [lo, hi] good (input dirty) ready⟩
  · change table (2 / 3) 4 1 [0, 1] [true, false] = 1
    decide +kernel
  · change table (2 / 3) 4 1 [2, 3] [true, false] = 1
    decide +kernel

#print axioms nonvacuity

end Fixture
end Shor.VE2.Native.Visit
