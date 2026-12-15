import ForShor.ShorVerification.Implementation.AF.Kick

/-!
# The kick gadgets: the oracle's O1 lemma check, re-run in Lean at small `W`

`build_scope/b2b3/kick.py` (`check_site_kick`, `check_reg_kick`), by the same lane method: the circuit is a
permutation with diagonal phases, so on the lane `(v, k)` (control or register value `v`, catalyst basis
value `k`) it ends at `(v', k')` with phase `φ(v, k)`. It realises `exp(2πiΘ(v))` on `|v⟩ ⊗ catalyst`
exactly when `v' = v`, the carries are clean, and `Θ = φ + (k' − k) / 2^W (mod 1)` is the same for every `k`.

* Site kick: `W = 4, 5, 6`, every `K < 2^W`, `q ∈ {0, 1}`; `Θ = K q / 2^W`; ANDs `≤ W − 3`.
* Register kick: `(m, W, G) = (3, 4, 0), (3, 4, 2), (4, 5, 1)`, unsigned and signed, every `K < 2^(W+G)`,
  every register value; `Θ = realisedTurns`; ANDs `≤ andsStar W G`.

These are the oracle's first three register cases and its site range up to 6 (it runs to 9). They are
the evidence for P-AF11's `SiteKickStmt` / `RegKickStmt`, not a proof.
-/

namespace Shor.AF.Kick.Tests

open Shor.AF.Kick

def siteOK (W K : ℕ) : Bool :=
  let L := W - 3
  let D := 2 ^ W
  let ops := siteKickOps 0 K W (fun i => 1 + i) (fun i => L + i)
  decide (andCount (fun w => decide (L < w)) ops ≤ L) &&
  (List.range 2).all fun qv =>
    (List.range (2 ^ L)).all fun k =>
      let r := lanes D ops (qv + 2 * k)
      let k' := (r.1 / 2) % 2 ^ L
      r.1 / 2 ^ (L + 1) == 0 && r.1 % 2 == qv && (r.2 + k' + D - k) % D == (K * qv) % D

#guard (List.range (2 ^ 4)).all (siteOK 4)
#guard (List.range (2 ^ 5)).all (siteOK 5)
#guard (List.range (2 ^ 6)).all (siteOK 6)

/-- The realised phase in units of `2^-W`. -/
def realisedUnits (v : ℤ) (rows : List (ℕ × ℤ)) (W G : ℕ) : ℕ :=
  let tot : ℤ := rows.foldl (fun acc r =>
    let s : ℤ := (r.1 : ℤ) - G
    acc + r.2 * (if 0 ≤ s then v * 2 ^ s.toNat else v / 2 ^ (-s).toNat)) 0
  (tot % 2 ^ W).toNat

def regOK (m W G : ℕ) (signed : Bool) (K : ℕ) : Bool :=
  let D := 2 ^ W
  let rows := rowsOfK K W G
  let ops := regKickOps (List.range m) signed rows W G (fun i => m + i) (fun i => m + W + i - 1)
  decide (andCount (fun w => decide (m + W ≤ w)) ops ≤ andsStar W G) &&
  (List.range (2 ^ m)).all fun v =>
    let val : ℤ := if signed && v.testBit (m - 1) then (v : ℤ) - 2 ^ m else v
    let want := realisedUnits val rows W G
    (List.range (2 ^ W)).all fun k =>
      let r := lanes D ops (v + 2 ^ m * k)
      let k' := (r.1 / 2 ^ m) % 2 ^ W
      r.1 / 2 ^ (m + W) == 0 && r.1 % 2 ^ m == v && (r.2 + k' + D - k) % D == want

#guard [false, true].all fun s => (List.range (2 ^ 4)).all (regOK 3 4 0 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regOK 3 4 2 s)
#guard [false, true].all fun s => (List.range (2 ^ 6)).all (regOK 4 5 1 s)
-- A negative control: a wrong claimed phase (one unit off) is refused.
#guard !((List.range (2 ^ 4)).all fun K =>
  let ops := siteKickOps 0 K 4 (fun i => 1 + i) (fun i => 1 + i)
  (lanes 16 ops 1).2 == (K + 1) % 16)

end Shor.AF.Kick.Tests
