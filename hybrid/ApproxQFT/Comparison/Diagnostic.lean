import ApproxQFT.Comparison.Report

namespace ArithmeticAQFT.Comparison.Diagnostic
open Submission.Fixtures

def frame : Frame := ⟨exactFixture, 517/896, 29, 29 + 517/896⟩

def allExact := Candidate.uniform "exact" .exact
def classic := Candidate.uniform "classic-8" (.classic 8)
def direct := Candidate.uniform "direct-5" (.directCT 5)
def arithmetic := Candidate.uniform "arithmetic-5" (.arithmeticCT 5)
def mixed : Candidate := ⟨"mixed", .classic 5, .directCT 2, .arithmeticCT 5⟩
def zeroCarry : Candidate := ⟨"zero-carry", .exact, .directCT 0, .exact⟩
def overBudget := Candidate.uniform "classic-1" (.classic 1)

def candidates := [allExact, classic, direct, arithmetic, mixed, zeroCarry, overBudget]

end ArithmeticAQFT.Comparison.Diagnostic
