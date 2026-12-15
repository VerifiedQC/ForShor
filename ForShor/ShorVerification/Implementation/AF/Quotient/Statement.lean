import ForShor.ShorVerification.Implementation.AF.Quotient.Ops
import ForShor.ShorVerification.Implementation.AF.Quotient.Census
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# W1 quotient stream: the correctness, census and support statements (Props only; lane Q)

Each `…Stmt` is a `Prop`, proved by the sketch-first packages P-Q1a/P-Q1b/P-Q2/P-Q3 (`build_scope/lanes/Q/packages/`).
Registers are lists of qubits, least significant first, read by `Model.toNatList`. Every statement holds for every
basis state on the *dirty* qubits: nothing is assumed about the work register's contents.

The hypotheses are the ones the oracle needs and no more (counterexample-first): `offset` needs one dirty bit beyond
`g` (with none it fails at width 2: `out/boundary_checks.txt`), Step 4 needs `3 ≤ m` and `d ≤ m + 2` (it fails at
`d = 3, m = 2`) and an odd `N < 2^(d-1)`.
-/

namespace Shor
namespace AF
namespace Quotient

open Model

/-- Write `v` into the qubits of `ws`, least significant first. -/
def writeList : List ℕ → ℕ → ModelBasis → ModelBasis
  | [], _, b => b
  | q :: qs, v, b => Function.update (writeList qs (v / 2) b) q (v % 2 = 1)

/-! ## The `LowGate` bridge -/

/-- The `LowGate` of a W1 list acts on `Model.qs` basis states as `run`. -/
def LowStmt : Prop :=
  ∀ (ops : List QOp) (b : ModelBasis),
    LowerGateClass.evalL (qs := Model.qs) (toLow ops) (Model.qs.ket b) = Model.qs.ket (run ops b)

/-! ## Primitives (P-Q1a, P-Q1b) -/

def McxStmt : Prop :=
  ∀ (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (b : ModelBasis),
    (ctrls ++ t :: dirty).Nodup → ctrls.length - 2 ≤ dirty.length →
    run (mcx ctrls t dirty) b = Function.update b t (xor (b t) (ctrls.all b))

def CarryStmt : Prop :=
  ∀ (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis),
    (a ++ t :: dirty ++ ctrl.toList).Nodup →
    a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length →
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length)))

def GeConstStmt : Prop :=
  ∀ (x : List ℕ) (C t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis),
    (x ++ t :: dirty ++ ctrl.toList).Nodup →
    x.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length →
    run (geConst x C t dirty ctrl) b = Function.update b t (xor (b t) (ctrl.all b && decide (C ≤ toNatList x b)))

def TakahashiStmt : Prop :=
  ∀ (a bw : List ℕ) (b : ModelBasis), (a ++ bw).Nodup → a.length = bw.length →
    run (takahashiAdd a bw) b = writeList bw ((toNatList a b + toNatList bw b) % 2 ^ bw.length) b

def IncrementStmt : Prop :=
  ∀ (x dirty : List ℕ) (b : ModelBasis), (x ++ dirty).Nodup → x.length ≤ dirty.length →
    run (increment x dirty) b = writeList x ((toNatList x b + 1) % 2 ^ x.length) b

def OffsetStmt : Prop :=
  ∀ (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis),
    (x ++ g :: dirty ++ ctrl.toList).Nodup → 1 ≤ dirty.length →
    run (offset x c g dirty ctrl) b =
      writeList x ((toNatList x b + (if ctrl.all b then c else 0)) % 2 ^ x.length) b

/-! ## Steps 3 and 4 against ForShor's maps (P-Q2) -/

/-- ForShor's `step3Basis` (`hybrid/Hybrid/Step3.lean`): `flag ^= [N ≤ D]`, then `D ← D - N·flag mod 2^d`. -/
def step3Spec (N : ℕ) (data : List ℕ) (flag : ℕ) (b : ModelBasis) : ModelBasis :=
  let d := data.length
  let f := xor (b flag) (decide (N ≤ toNatList data b))
  let b1 := Function.update b flag f
  if f then writeList data ((toNatList data b + (2 ^ d - N % 2 ^ d)) % 2 ^ d) b1 else b1

/-- The `cmpLtNW` predicate (`ModularExponentiation/Statement.lean`): `flag ^= [data · 2^|work| < N · work]`. -/
def step4Spec (N : ℕ) (data work : List ℕ) (flag : ℕ) (b : ModelBasis) : ModelBasis :=
  Function.update b flag (xor (b flag) (decide (toNatList data b * 2 ^ work.length < N * toNatList work b)))

def Step3Stmt : Prop :=
  ∀ (N : ℕ) (data work : List ℕ) (flag : ℕ) (b : ModelBasis),
    (data ++ work ++ [flag]).Nodup → 2 ≤ work.length → data.length ≤ work.length + 2 →
    run (step3 N data work flag) b = step3Spec N data flag b

/-- The quotient identity behind Step 4: for odd `N < 2^(d-1)`, every `d`-bit `D` and `m`-bit `w`. The iff is
parenthesised (fixed 2026-12-12, P-Q2): unparenthesised, `↔` binds weaker than `→`, so the statement read
`(0 < N → w < 2 ^ m → A) ↔ B`, false at `N = D = w = m = 0`. -/
def QuotientIdentityStmt : Prop :=
  ∀ (N D w m : ℕ), 0 < N → w < 2 ^ m →
    ((D < N ∧ D * 2 ^ m / N < w) ↔ D * 2 ^ m < N * w)

/-- A layout of Step 4: every qubit distinct, the index of the right width, the widths the pools need. -/
structure Step4Layout (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ) : Prop where
  nodup : (data ++ work ++ [flag, valid, greater] ++ idx).Nodup
  idxWidth : idx.length = indexWidth work.length
  dataWide : 3 ≤ data.length
  workWide : 3 ≤ work.length
  pools : data.length ≤ work.length + 2
  odd : N % 2 = 1
  gt1 : 1 < N
  fits : N < 2 ^ (data.length - 1)

def Step4Stmt : Prop :=
  ∀ (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ) (b : ModelBasis),
    Step4Layout N data work flag valid greater idx →
    b valid = false → b greater = false → (∀ q ∈ idx, b q = false) →
    run (step4 N data work flag valid greater idx) b = step4Spec N data work flag b

/-! ## Census, bounds, support (P-Q3) -/

/-- The Toffoli census of Steps 3 and 4. Step 3's half takes `2 ≤ work.length` (amended 2026-12-12, P-Q3): with one work
qubit the offset's incrementer finds its dirty pool one bit short and the count drops (`N = 63`, six data qubits: 78
Toffolis, `Census.step3 63 6 = 86`). -/
def CensusStmt : Prop :=
  (∀ (N : ℕ) (data work : List ℕ) (flag : ℕ), (data ++ work ++ [flag]).Nodup → 2 ≤ work.length →
      (step3 N data work flag).countP QOp.isTof = Census.step3 N data.length) ∧
  (∀ (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ),
      Step4Layout N data work flag valid greater idx →
      (step4 N data work flag valid greater idx).countP QOp.isTof = Census.step4 N data.length work.length)

def BoundStmt : Prop :=
  ∀ (N d m : ℕ), Census.step3 N d ≤ Census.step3UB d ∧ Census.step4 N d m ≤ Census.step4UB d m

/-- The 2048-bit numerals (dataCarry 2,049, work 2,347): Toffolis per round for every modulus. -/
def Numerals2048Stmt : Prop :=
  Census.step3UB 2049 = 178276 ∧ Census.step4UB 2049 2347 = 836740653 ∧ indexWidth 2347 = 12

/-- Steps 3 and 4 touch only their registers: Step 4's clean qubits beyond (data, work, flag) are exactly `valid`,
`greater` and the `indexWidth m` index qubits, which `Step4Stmt` returns clean. -/
def SupportStmt : Prop :=
  (∀ (N : ℕ) (data work : List ℕ) (flag : ℕ), (data ++ work ++ [flag]).Nodup → 2 ≤ work.length →
      data.length ≤ work.length + 2 →
      ∀ o ∈ step3 N data work flag, ∀ q ∈ o.wires, q ∈ data ++ work ++ [flag]) ∧
  (∀ (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ),
      Step4Layout N data work flag valid greater idx →
      ∀ o ∈ step4 N data work flag valid greater idx, ∀ q ∈ o.wires, q ∈ data ++ work ++ [flag, valid, greater] ++ idx)

end Quotient
end AF
end Shor
