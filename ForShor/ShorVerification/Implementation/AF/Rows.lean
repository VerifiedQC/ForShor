import ForShor.ShorVerification.Framework.ToomCookTable

/-!
# Ancilla-free phase products: rows from the points, destinations and NAF terms (D6)

The shaved node lowers a table point by point from `pts` (never from `ops`): point `pt` has the
row `expectedRow pt` (`int z ↦ [z^j]`, `frac m ↦ [m^(k-1-j)]`). A row with more than one non-zero
entry is summed in place into a **destination** limb `d` with `|r_d| = 1` (the least such limb,
preferring an unsigned one), after normalising the row by `σ = r_d`; every other entry is written in
non-adjacent form, one in-place adder per term (BUILD_SCOPE A §1.2–1.3, oracle `pp_af.plan_row`).

Every ForShor point has a `±1` entry (`int z`: `r₀ = 1`; `frac m`: `r_{k-1} = 1`), so `planRow` is
`some` on every row of every table; `none` only for rows outside the point language.
-/

namespace Shor
namespace AF

open Operations

/-- The row of a point, as a list of `k` integers. -/
def row (k : ℕ) (pt : Point) : List ℤ := (List.finRange k).map (expectedRow (k := k) pt)

/-- The support of a row: the limbs with a non-zero entry. -/
def support (r : List ℤ) : List ℕ := ((List.range r.length).filter fun j => r.getD j 0 ≠ 0)

/-- Non-adjacent form of `v`, `v = Σ s · 2^h` with `s = ±1` and no two adjacent non-zero digits,
as `(h, s)` in ascending `h`; `fuel` bounds the digit count (`v + 1` suffices). -/
def nafAux : ℕ → ℕ → ℕ → List (ℕ × ℤ)
  | 0, _, _ => []
  | fuel + 1, v, h =>
      if v = 0 then []
      else if v % 2 = 1 then
        if v % 4 = 1 then (h, 1) :: nafAux fuel ((v - 1) / 2) (h + 1)
        else (h, -1) :: nafAux fuel ((v + 1) / 2) (h + 1)
      else nafAux fuel (v / 2) (h + 1)

/-- Non-adjacent form of a natural number (`oracle/tables.naf`). -/
def naf (v : ℕ) : List (ℕ × ℤ) := nafAux (v + 1) v 0

/-- One adder of a departure: add `s · 2^h · (limb j)` into the destination residue. -/
structure Term where
  j : ℕ
  h : ℕ
  s : ℤ
  deriving DecidableEq, Repr

/-- The destination of a row under the limb sign flags: the least limb with `|r_j| = 1`, an
unsigned one if there is one. -/
def dest? (r : List ℤ) (flags : List Bool) : Option ℕ :=
  let cand := (support r).filter fun j => (r.getD j 0).natAbs = 1
  match cand.filter (fun j => !flags.getD j false) with
  | d :: _ => some d
  | [] => cand.head?

/-- A planned row (`oracle/pp_af.plan_row`): destination `d`, normalisation `σ = r_d`, and the NAF
terms of every other entry of `σ · r`, in ascending `(j, h)`. -/
structure RowPlan where
  d : ℕ
  sigma : ℤ
  terms : List Term
  deriving Repr

/-- Plan a multi-entry row. -/
def planRow (r : List ℤ) (flags : List Bool) : Option RowPlan :=
  match dest? r flags with
  | none => none
  | some d =>
      let sigma := r.getD d 0
      let terms := ((support r).filter (· ≠ d)).flatMap fun j =>
        let v := sigma * r.getD j 0
        (naf v.natAbs).map fun hs => ⟨j, hs.1, if 0 < v then hs.2 else -hs.2⟩
      some ⟨d, sigma, terms⟩

end AF
end Shor
