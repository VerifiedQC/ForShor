/-
Provenance (VE-2 Q1 (e), lane VE-Q1, D8; by hand). IF source (read-only): `variant_e_of_t_gate_levers…/u4_signed/
candidate.py` (`naf`, `row_plan`, `SignedU4.build_composite_bloq`, `recipe_counts`: `T = 8 Σ_rows (wᵢ − 1) +
4 (2 wc − 1)`, physical peak inputs + `5 wc − n − 2`), `DERIVATION.md` there (measured reset: `H`, measure, reset
the flag; on outcome 1 prepare `|−⟩`, run the XOR body, `H`, `X`); Qualtran `bloqs/arithmetic/comparison.py`
(`GreaterThan` = `LessThanEqual` then `X`; `LessThanEqual._decompose_via_tree`, `BiQubitsMixer` with its 4T
`_cswap`, `SingleQubitCompare`) and `addition.py` (`Add`, `LoweredArith.addN`). Transcribed gate for gate; lists are
least significant first. Deviation: inside the measured reset the body's AND-adjoint measurements are always
performed (on clean qubits when the body is skipped), where IF's emitted program conditions them; T is unchanged
(IF counts the worst case).
-/
import ForShor.Extensions.VE2.LoweredQFT
import ForShor.Extensions.VE2.U4Glue

/-!
# IF's signed U4 with the measured reset (Q1 (e))

* `u4RowPlan n m N g`: IF's `row_plan` (NAF digits whose operand bound `v_i = ⌊(2^m − 1)·2^{i+g−m}⌋` is nonzero,
  with the interval widths).
* `u4BodyN`: the rows added into a growing two's-complement accumulator (sign-extended by CNOTs), the
  accumulator extended to `wc = max(n + g + 2, final width)`, both sign bits biased, Qualtran `GreaterThan(wc, wc)`
  of the accumulator against `dc·2^g` into the flag, everything undone.
* `u4MeasN`: the measured reset (`H`, measure the flag at record slot `o`, then the body between `X; H` and `H; X`
  guarded on that slot).

**Claims.**
* `NativeU4Spec` (package (e)): the coherent body meets lane ve's `U4.SignedU4Spec` on kets with the accumulator,
  pads, rhs pads and helpers clean, and every AND-adjoint precondition is met.
* Counts (by hand, `decide +kernel` at the fixture): `tcost (u4BodyN …) = u4NativeT = 5,748,596`; helpers
  `5 wc − n − 2 = 8,270`.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- Bit length (`Nat.size`), by fuel (kernel-evaluable on large numerals). -/
def blen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else 1 + blen f (x / 2)

/-- IF's operand bound `⌊(2^m − 1)·2^s⌋` for shift `s = i + g − m`. -/
def rowBound (m g i : ℕ) : ℕ :=
  if m ≤ i + g then (2 ^ m - 1) * 2 ^ (i + g - m) else (2 ^ m - 1) / 2 ^ (m - (i + g))

/-- One row of the plan: digit position, sign, accumulator width after the row. -/
structure U4Row where
  i : ℕ
  pos : Bool
  w : ℕ

/-- IF's `row_plan` (fold state: `lo ≤ 0 ≤ hi`, kept as the naturals `−lo`, `hi`, and the width). -/
def u4RowPlanFrom (m g fuel : ℕ) : List (ℕ × ℤ) → ℕ → ℕ → ℕ → List U4Row
  | [], _, _, _ => []
  | (i, d) :: ds, nlo, hi, w =>
    let v := rowBound m g i
    if v = 0 then u4RowPlanFrom m g fuel ds nlo hi w
    else
      let nlo' := if d < 0 then nlo + v else nlo
      let hi' := if 0 < d then hi + v else hi
      let w' := max w (max (1 + blen fuel hi') (if nlo' = 0 then 1 else 1 + blen fuel (nlo' - 1)))
      ⟨i, decide (0 < d), w'⟩ :: u4RowPlanFrom m g fuel ds nlo' hi' w'

/-- **IF's row plan** (fuel `n + m + g + 4` bounds every bit length). -/
def u4RowPlan (n m N g : ℕ) : List U4Row := u4RowPlanFrom m g (n + m + g + 4) (Shor.Cma.naf N) 0 0 0

/-- IF's comparison width `max(n + g + 2, final row width)`. -/
def u4Wc (n m N g : ℕ) : ℕ := max (n + g + 2) (((u4RowPlan n m N g).getLast?.map U4Row.w).getD 1)

/-- IF's T formula `8 Σ (wᵢ − 1) + 4 (2 wc − 1)`. -/
def u4TFormula (n m N g : ℕ) : ℕ :=
  8 * ((u4RowPlan n m N g).map fun r => r.w - 1).sum + 4 * (2 * u4Wc n m N g - 1)

/-- Sign-extend the accumulator from `a` to `b` bits: `CNOT(acc[a−1], acc[t])`, `a ≤ t < b` (none from width 0). -/
def extendN (acc : List ℕ) (a b : ℕ) : NProg :=
  if a = 0 then [] else ((List.range (b - a)).map fun t => NOp.cx (gq acc (a - 1)) (gq acc (a + t)))

/-- The operand of row `r` (`w` bits, least significant first): the top `k = min(m, i+g)` work bits shifted to
`low = max(0, i+g−m)`, the other positions on pads. -/
def operandN (m g : ℕ) (work pd : List ℕ) (r : U4Row) : List ℕ :=
  let k := min m (r.i + g)
  let low := r.i + g - m
  (List.range r.w).map fun j => if low ≤ j ∧ j < low + k then gq work (m - k + (j - low)) else gq pd j

/-- Apply row `r` (add for a positive digit, subtract for a negative one; the reverse when undoing). -/
def applyRowN (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool) : NProg :=
  let A := addN (operandN m g work pd r) (acc.take r.w) car
  if (!r.pos) != rev then NProg.adj A else A

/-- Qualtran `BiQubitsMixer` on `(x_msb, x_lsb)`, `(y_msb, y_lsb)` with ancillas `a₀ a₁ a₂`. -/
def mixerN (xm xl ym yl a₀ a₁ a₂ : ℕ) : NProg :=
  let cswap := fun (c a b aux : ℕ) => [NOp.cx a b, NOp.and c b aux true true, NOp.cx aux a, NOp.cx a b]
  [NOp.x a₀, NOp.cx ym xm, NOp.cx yl xl] ++ cswap xm xl a₀ a₁ ++ cswap xm ym yl a₂ ++ [NOp.cx yl xl]

/-- Qualtran `LessThanEqual._decompose_via_tree` on big-endian `X`, `Y`, mixer ancillas from `gh` at `off`. -/
def treeN (gh : List ℕ) : ℕ → List ℕ → List ℕ → ℕ → NProg
  | 0, _, _, _ => []
  | f + 1, X, Y, off =>
    if X.length ≤ 1 then []
    else if X.length = 2 then mixerN (gq X 0) (gq X 1) (gq Y 0) (gq Y 1) (gq gh off) (gq gh (off + 1)) (gq gh (off + 2))
    else
      let k := X.length / 2
      treeN gh f (X.take k) (Y.take k) off ++ treeN gh f (X.drop k) (Y.drop k) (off + 3 * (k - 1)) ++
        mixerN (gq X (k - 1)) (gq X (X.length - 1)) (gq Y (k - 1)) (gq Y (Y.length - 1))
          (gq gh (off + 3 * (X.length - 2))) (gq gh (off + 3 * (X.length - 2) + 1))
          (gq gh (off + 3 * (X.length - 2) + 2))

/-- Qualtran `SingleQubitCompare` on `a`, `b` into `less`, `greater`. -/
def sqcN (a b less greater : ℕ) : NProg :=
  [NOp.and a b less false true, NOp.cx less greater, NOp.cx b greater, NOp.cx a b, NOp.cx a greater, NOp.x b]

/-- **Qualtran `GreaterThan(w, w)`** of `a` against `b` (least significant first) into `tgt`, helpers `gh`
(`3w − 1`): `LessThanEqual` (mixer tree, single-qubit compare, `X; CNOT` into the target, everything undone),
then `X tgt`. -/
def greaterN (a b : List ℕ) (tgt : ℕ) (gh : List ℕ) : NProg :=
  let w := a.length
  let X := a.reverse
  let Y := b.reverse
  let fwd := treeN gh w X Y 0 ++ sqcN (gq X (w - 1)) (gq Y (w - 1)) (gq gh (3 * (w - 1))) (gq gh (3 * (w - 1) + 1))
  fwd ++ [NOp.x tgt, NOp.cx (gq gh (3 * (w - 1) + 1)) tgt] ++ NProg.adj fwd ++ [NOp.x tgt]

/-- Shrink the accumulator from `b` to `a` bits: `CNOT(acc[a−1], acc[t])` clears the sign copies (none to width 0). -/
def shrinkN (acc : List ℕ) (a b : ℕ) : NProg := extendN acc a b

/-- **IF's signed U4 XOR body** (`SignedU4.build_composite_bloq`). Registers: `dc` (`n+1`), `work` (`m`), `flag`,
accumulator `acc` (`wc`), rhs pads `rp` (`wc − n − 1`: the low `g` then the top), helpers `gh` (`3 wc − 1`): the
comparator's, reused (IF's static pool) for the operand pads (`gh[0, wc)`) and the adder carries
(`gh[wc, 2wc − 1)`) while the rows run. -/
def u4BodyN (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) : NProg :=
  let pd := gh.take (u4Wc n m N g)
  let car := (gh.drop (u4Wc n m N g)).take (u4Wc n m N g - 1)
  let rows := u4RowPlan n m N g
  let wc := u4Wc n m N g
  let ws := rows.map U4Row.w
  let wl := ws.getLastD 0
  let fwdRows := ((List.range rows.length).flatMap fun ix =>
    extendN acc (if ix = 0 then 0 else ws.getD (ix - 1) 0) (ws.getD ix 0) ++
      applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) false)
  let rhs := rp.take g ++ dc ++ rp.drop g
  let revRows := ((List.range rows.length).reverse.flatMap fun ix =>
    applyRowN m g work acc pd car (rows.getD ix ⟨0, true, 0⟩) true ++
      shrinkN acc (if ix = 0 then 0 else ws.getD (ix - 1) 0) (ws.getD ix 0))
  fwdRows ++ extendN acc wl wc ++ [NOp.x (gq acc (wc - 1)), NOp.x (gq rhs (wc - 1))] ++
    greaterN (acc.take wc) (rhs.take wc) flag gh ++
    [NOp.x (gq rhs (wc - 1)), NOp.x (gq acc (wc - 1))] ++ shrinkN acc wl wc ++ revRows

/-- **IF's measured U4 reset**, the flag measured at record slot `o`. -/
def u4MeasN (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) (o : ℕ) : NProg :=
  [NOp.h flag, NOp.meas flag] ++
    NProg.when (fun r => r.getD o false)
      ([NOp.x flag, NOp.h flag] ++ u4BodyN n m N g dc work flag acc rp gh ++ [NOp.h flag, NOp.x flag])

/-! ## Claim -/

section Claim

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **Qualtran's `GreaterThan(w, w)` ket law.** Distinct `a`, `b` (width `w ≥ 1`), `tgt` and helpers `gh`
(`3w − 1`): on a ket with clean helpers, `tgt ⊕= [a > b]`, everything else unchanged, preconditions met. -/
def GreaterKet : Prop :=
  ∀ (a b gh : Reg) (tgt : ℕ), a.width = b.width → 1 ≤ a.width → gh.width = 3 * a.width - 1 →
    (a.qubits ++ b.qubits ++ gh.qubits ++ [tgt]).Nodup →
    ∀ x : qs.Basis, RegEncoding.toNat gh x = 0 →
      LowerGateClass.evalL (NProg.coh (greaterN a.qubits b.qubits tgt gh.qubits)) (qs.ket x) =
          qs.ket (RegEncoding.writeNat (qubitReg tgt)
            (if (RegEncoding.bit tgt x != decide (RegEncoding.toNat b x < RegEncoding.toNat a x)) then 1 else 0) x) ∧
        AndOK (greaterN a.qubits b.qubits tgt gh.qubits) (qs.ket x)

/-- **(e) IF's signed U4 body meets lane ve's signed ket law** (package). For pairwise disjoint registers with
`|dc| = n + 1`, `|work| = m`, `N < 2^n`, `n + g + 2 ≥` the final row width (so `wc = n + g + 2`), `|acc| = wc`, `|rp| = wc − n − 1`, `|gh| = 3 wc − 1`, and the flag outside them: on every ket with `acc`, `rp`, `gh`
clean, the coherent body XORs `u4Pred` into the flag (lane ve's `U4.SignedU4Spec` read through the
coherent semantics), restores the helpers, and meets every AND-adjoint precondition. -/
def NativeU4Spec : Prop :=
  ∀ (n m N g : ℕ) (dc work acc rp gh : Reg) (flag : ℕ),
    N < 2 ^ n → 1 ≤ n → 1 ≤ m → dc.width = n + 1 → work.width = m →
    u4Wc n m N g = n + g + 2 → acc.width = n + g + 2 →
    rp.width = g + 1 → gh.width = 3 * (n + g + 2) - 1 →
    (dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup →
    flag ∉ dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits →
    ∀ x : qs.Basis,
      RegEncoding.toNat acc x = 0 →
      RegEncoding.toNat rp x = 0 → RegEncoding.toNat gh x = 0 →
      LowerGateClass.evalL
          (NProg.coh (u4BodyN n m N g dc.qubits work.qubits flag acc.qubits rp.qubits gh.qubits))
          (qs.ket x) =
        qs.ket (RegEncoding.writeNat (qubitReg flag)
          (if (RegEncoding.bit flag x != U4.u4Pred N m g (RegEncoding.toNat dc x) (RegEncoding.toNat work x))
            then 1 else 0) x) ∧
      AndOK (u4BodyN n m N g dc.qubits work.qubits flag acc.qubits rp.qubits gh.qubits)
        (qs.ket x)

end Claim

end Shor.VE2.Native
