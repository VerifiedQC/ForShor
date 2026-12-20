import ForShor.Extensions.VE2.Windowed.ChunkResult

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

def fixtureTable : List Bool → ℕ
  | true :: false :: _ => 3
  | false :: true :: _ => 2
  | _ => 0

def fixtureInput : Model.ModelBasis := fun q => (q == 0) || (q == 3)

theorem query_nonvacuous :
    RegEncoding.bit 0 fixtureInput = true ∧
    RegEncoding.bit 1 fixtureInput = false ∧
    RegEncoding.bit 2 fixtureInput = false ∧
    RegEncoding.bit 3 fixtureInput = true ∧
    RegEncoding.bit 4 fixtureInput = false ∧
    ∃ y : Model.qs.Basis,
      EncodeY.Runs Model.qs (query 0 [1] [2] [3, 4] fixtureTable) fixtureInput y ∧
      RegEncoding.bit 3 y = false ∧ RegEncoding.bit 4 y = true ∧
      RegEncoding.bit 2 y = false := by
  have clean : ∀ q ∈ ([2] : List ℕ), RegEncoding.bit q fixtureInput = false := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    rfl
  obtain ⟨_, _, _, _, _, _, _, run⟩ :=
    query_correct 0 [1] [2] [3, 4] fixtureTable (by decide) (by decide)
  obtain ⟨y, runs, word, frame⟩ := run fixtureInput clean
  exact ⟨rfl, rfl, rfl, rfl, rfl, y, runs, word 0 (by decide),
    word 1 (by decide), frame 2 (by decide)⟩

-- Compare the entire native list by definitional equality, including both CXs of row 3.
theorem fixture_order : query 0 [1] [2] [3, 4] fixtureTable =
    [NOp.x 0, NOp.x 1,
     NOp.and 0 1 2 true true, NOp.andAdj 0 1 2 true true,
     NOp.x 1, NOp.and 0 1 2 true true, NOp.cx 2 4, NOp.andAdj 0 1 2 true true,
     NOp.x 0, NOp.x 1,
     NOp.and 0 1 2 true true, NOp.cx 2 3, NOp.cx 2 4, NOp.andAdj 0 1 2 true true,
     NOp.x 1, NOp.and 0 1 2 true true, NOp.andAdj 0 1 2 true true] := by
  rfl

set_option maxRecDepth 4096 in
theorem fixture_counts_2 :
    let p := query 0 [1] [2] [3, 4] fixtureTable
    cnt NOp.nAnd p = 4 ∧ cnt NOp.nAdj p = 4 ∧ p.numMeas = 4 ∧ p.tcost = 16 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem fixture_counts_4 :
    let p := query 0 [1, 2, 3] [4, 5, 6] [7, 8] fixtureTable
    cnt NOp.nAnd p = 28 ∧ cnt NOp.nAdj p = 28 ∧ p.numMeas = 28 ∧ p.tcost = 112 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem fixture_counts_5 :
    let p := query 0 [1, 2, 3, 4] [5, 6, 7, 8] [9, 10] fixtureTable
    cnt NOp.nAnd p = 60 ∧ cnt NOp.nAdj p = 60 ∧ p.numMeas = 60 ∧ p.tcost = 240 := by
  decide +kernel

#print axioms query_correct
#print axioms query_bits
#print axioms query_nonvacuous

end Shor.VE2.Native.ChunkProgram
