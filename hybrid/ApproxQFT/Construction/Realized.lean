import ApproxQFT.Proofs.Permutation

namespace ArithmeticAQFT
open Shor

theorem balancedSwaps_length (r : Reg) :
    (balancedSwaps r).length = regSize r - Nat.gcd (regSize r) (regSize r / 2) := by
  let n := regSize r
  let a := n / 2
  have hl : (leftReg r).qubits.length = a := regSize_leftReg r
  have ht : (rightReg r).qubits.length = n - a := regSize_rightReg r
  unfold balancedSwaps blockSwaps
  split
  · rename_i he
    have hn : n = 2*a := by omega
    have hg : Nat.gcd n a = a := by rw [hn]; simp
    simp only [List.length_zip, hl, ht]
    change min a (n-a) = n - Nat.gcd n a
    rw [hg, min_eq_left (by omega)]
    omega
  · rename_i he
    have hn : n = 2*a+1 := by dsimp [a] at *; omega
    have hg : Nat.gcd n a = 1 := by rw [hn]; simp
    simp only [List.length_append, reverseSwaps_length, hl, ht]
    change _ = n - Nat.gcd n a
    rw [hg]
    omega

theorem WireSwaps.resources (M : LowGateResourceModel) (s : WireSwaps) :
    LowGate.resources M s.circuit = { cnot := 3*s.length } := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change GateResources.seq (LowGate.resources M (swapCircuit p.1 p.2)) (LowGate.resources M (WireSwaps.circuit s)) = _
    rw [ih]
    simp [swapCircuit, LowGate.resources, GateResources.seq, Nat.mul_succ, Nat.add_comm]

theorem balancedPermutation_resources (M : LowGateResourceModel) (r : Reg) :
    LowGate.resources M (balancedPermutation r) = fixedWireBlockSwapPrice r (regSize r / 2) := by
  rw [balancedPermutation, WireSwaps.resources, balancedSwaps_length]
  rfl

def realizedPlan {r : Reg} (p : QFTPlan r) : LowGate :=
  p.lowerWith directMiddle (fun r _ => balancedPermutation r)

theorem eval_realizedPlan {r : Reg} (p : QFTPlan r) (ψ : Model.State) :
    evalLowCLM (realizedPlan p) ψ = evalLowCLM (lowerPlan p) ψ := by
  induction p generalizing ψ with
  | empty | singleton => rfl
  | split r _ right pairs left ihr ihl =>
    change evalLowCLM (balancedPermutation r) (evalLowCLM (realizedPlan left)
      (evalLowCLM (phaseProgram pairs) (evalLowCLM (realizedPlan right) ψ))) = _
    rw [ihr, ihl, eval_balancedPermutation]
    rfl

private theorem directMiddle_resources (P : ShorLoweringPolicy) (r : Reg) (pairs : List (CrossPair r)) :
    LowGate.resources P.resourceModel (phaseProgram pairs) =
      LowGate.resources (fixedWireBlockSwapModel P) (phaseProgram pairs) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [phaseProgram, List.map_cons, LowGate.sequence, LowGate.resources] at *
    rw [ih]
    simp [CrossPair.gate, LowGate.CPhase, p.distinct, LowGate.resources]

def realizedReport (P : ShorLoweringPolicy) {r : Reg} (p : QFTPlan r) : GateResources :=
  LowGate.resources P.resourceModel (realizedPlan p)

theorem realizedReport_eq (P : ShorLoweringPolicy) {r : Reg} (p : QFTPlan r) :
    realizedReport P p = fixedWireBlockSwapReport P p := by
  induction p with
  | empty | singleton => rfl
  | split r h right pairs left ihr ihl =>
    change (realizedReport P right).seq ((LowGate.resources _ (phaseProgram pairs)).seq
      ((realizedReport P left).seq (LowGate.resources _ (balancedPermutation r)))) = _
    rw [ihr,ihl,balancedPermutation_resources,directMiddle_resources]
    rfl

end ArithmeticAQFT
