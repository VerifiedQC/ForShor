import ForShor.ShorVerification.Implementation.AF.Quotient.Ops

/-!
# The Toffoli census of W1 (lane Q), in closed form

The recursion of `build_scope/lanes/Q/src/qs_census.py`, which `tests/test_qs_census.py` checks against the explicit
lists and Qualtran's `QECGatesCost` matches at every width checked, n = 2048 included (`out/qualtran_v4*.json`). The
statement that each closed form counts the Toffolis of its `Ops` list is `Quotient.Statement` (`CensusStmt`). The
modulus-free bounds (`*UB`: every constant bit set) give the 2048-bit numerals for every modulus.
-/

namespace Shor
namespace AF
namespace Quotient
namespace Census

def mcx (k : ℕ) : ℕ := if 2 < k then 4 * (k - 2) else if k = 2 then 1 else 0

def ctrlTof (controlled : Bool) : ℕ := if controlled then mcx 3 else 1

def chain (i : ℕ) (k0 : Bool) : ℕ := 2 * (i - 1) + (if k0 then 1 else 0)

def carry (n k : ℕ) (controlled : Bool) : ℕ :=
  let k := k % 2 ^ n
  let k0 := k.testBit 0
  let ktop := k.testBit (n - 1)
  if n = 0 then 0
  else if n = 1 then (if controlled && k0 then 1 else 0)
  else
    let pre := if controlled && ktop then 1 else 0
    if n = 2 then pre + (if k0 then ctrlTof controlled else 0)
    else pre + 2 * ctrlTof controlled + 2 * chain (n - 2) k0

def geConst (n C : ℕ) (controlled : Bool) : ℕ :=
  if C = 0 ∨ 2 ^ n ≤ C then 0 else carry n (2 ^ n - C) controlled

def takahashi (n : ℕ) : ℕ := if n ≤ 1 then 0 else 2 * n - 2

def increment (n : ℕ) : ℕ := if n ≤ 1 then 0 else 2 * takahashi n

def offsetAux : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, n, c, controlled =>
    let c := c % 2 ^ n
    if c = 0 ∨ n ≤ 1 then 0
    else
      let L := (n + 1) / 2
      let cL := c % 2 ^ L
      let cH := c / 2 ^ L
      (if cL = 0 then 0 else 2 * carry L cL controlled + 2 * increment (n - L + 1)) +
        offsetAux fuel L cL controlled + offsetAux fuel (n - L) cH controlled

def offset (n c : ℕ) (controlled : Bool) : ℕ := offsetAux n n c controlled

def negMod (n c : ℕ) : ℕ := (2 ^ n - c % 2 ^ n) % 2 ^ n

def visit (N d m : ℕ) : ℕ :=
  let ib := indexWidth m
  let half := (N + 1) / 2
  geConst (d - 1) half false + offset (d - 1) (negMod (d - 1) half) true + mcx ib + mcx (ib + 1)

def step3 (N d : ℕ) : ℕ := geConst d N false + offset d (negMod d N) true

def step4 (N d m : ℕ) : ℕ := 2 * geConst d N false + 2 * m * visit N d m + 1

/-! ## Modulus-free bounds -/

def carryUB (n : ℕ) (controlled : Bool) : ℕ :=
  let c := if controlled then 1 else 0
  if n = 0 then 0 else if n = 1 then c else if n = 2 then c + ctrlTof controlled
  else c + 2 * ctrlTof controlled + 2 * chain (n - 2) true

def offsetUBAux : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, controlled =>
    if n ≤ 1 then 0
    else
      let L := (n + 1) / 2
      2 * carryUB L controlled + 2 * increment (n - L + 1) + offsetUBAux fuel L controlled +
        offsetUBAux fuel (n - L) controlled

def offsetUB (n : ℕ) (controlled : Bool) : ℕ := offsetUBAux n n controlled

def visitUB (d m : ℕ) : ℕ :=
  let ib := indexWidth m
  carryUB (d - 1) false + offsetUB (d - 1) true + mcx ib + mcx (ib + 1)

def step3UB (d : ℕ) : ℕ := carryUB d false + offsetUB d true

def step4UB (d m : ℕ) : ℕ := 2 * carryUB d false + 2 * m * visitUB d m + 1

end Census
end Quotient
end AF
end Shor
