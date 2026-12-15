/-
Provenance (VE-2 Q1 (d), lane VE-Q1, D8; by hand). IF source (read-only): `coherent_qft_search.2026-10-09T081700Z/
gradient/gradient_rows.2026-10-09T101000Z.py` (`GradientQFT` with `ParityRow`, the QFT IF's window uses through
`coord/selected_construction.2026-10-09T121000Z.py`), `gradient_msb.2026-10-09T085100Z.py` (`AddOnGradientMSB`:
the gradient adder with the last carry replaced by `CZ` and `Z` on the catalyst's `|−⟩` most significant bit;
`NegativeGradient` = its adjoint into the top `L` catalyst bits; `S†`/`T†` directly when `L ≤ 3`),
`gradient_census_msb.2026-10-09T090000Z.py` (`L − 2` ANDs per layer with `L ≥ 4`). Transcribed gate for gate.
-/
import ForShor.Extensions.VE2.LoweredArith
import ForShor.Extensions.VE2.Gradient

/-!
# The native parity-gradient QFT on the shared catalyst (Q1 (d))

`qftN qs b cat hel` is IF's `GradientQFT(n, b, B)` on wires `qs` (lane ve's `GradQFT.pgQFT qs b` gate for gate),
with every negative gradient `negGrad xs p` realised on the catalyst `cat` (most significant first, `B` qubits):
* `L = p + |xs| − 1 ≤ 3`: `S†` / `T†` directly (rotation words 2, 3);
* `L ≥ 4`: `AddOnGradientMSB(|xs|, L)†` (`gradSubN`): subtract `xs` (most significant first) from the top `L`
  catalyst bits, with `L − 2` clean carries from `hel`.

`NProg.adj` is the adjoint program (reversed; an AND becomes its measured adjoint and conversely; rotations
negated); IF's `GradientQFT(…).adjoint()` is `NProg.adj (qftN …)`.

**Claim** `NativeQFTGrad` (package (d)): with the catalyst in the phase-gradient state (VE-P8 `Grad.gradState`)
and the carries clean, the coherent native QFT acts as lane ve's `pgQFT` (VE-P18), and every AND-adjoint
precondition is met; likewise for the adjoint.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- The adjoint of a primitive (unitary primitives only). -/
def NOp.adjOp : NOp → NOp
  | .rot q j ng => .rot q j (!ng)
  | .and c₁ c₂ t v₁ v₂ => .andAdj c₁ c₂ t v₁ v₂
  | .andAdj c₁ c₂ t v₁ v₂ => .and c₁ c₂ t v₁ v₂
  | .When f o => .When f o.adjOp
  | o => o

/-- The adjoint program. -/
def NProg.adj (p : NProg) : NProg := p.reverse.map NOp.adjOp

/-- The top block of `AddOnGradientMSB` (position `d = L − 2`): the last carry replaced by `CZ` and `Z`. -/
def gradAddTop (a b cs : List ℕ) : NProg :=
  let m := a.length
  let d := b.length - 2
  let ctl := if d < m then gq a d else gq cs (d - 1)
  (if d < m then [NOp.cx (gq cs (d - 1)) (gq a d)] else []) ++
    [NOp.cx (gq cs (d - 1)) (gq b d), NOp.cz ctl (gq b d), NOp.rot (gq cs (d - 1)) 1 false] ++
    (if d < m then [NOp.cx (gq cs (d - 1)) (gq a d), NOp.cx (gq a d) (gq b d)] else [])

/-- **IF's `AddOnGradientMSB(m, L)`** on `a` (`m` bits) and `b` (`L` bits), both least significant first, carries
`cs` (`L − 2`). -/
def gradAddN (a b cs : List ℕ) : NProg :=
  let m := a.length
  let L := b.length
  let ctl := fun d => if d < m then gq a d else gq cs (d - 1)
  [NOp.and (gq a 0) (gq b 0) (gq cs 0) true true] ++
  ((List.range (L - 3)).flatMap fun d' =>
    let d := d' + 1
    (if d < m then [NOp.cx (gq cs (d - 1)) (gq a d)] else []) ++
      [NOp.cx (gq cs (d - 1)) (gq b d), NOp.and (ctl d) (gq b d) (gq cs d) true true,
        NOp.cx (gq cs (d - 1)) (gq cs d)]) ++
  gradAddTop a b cs ++
  ((List.range (L - 3)).reverse.flatMap fun d' =>
    let d := d' + 1
    [NOp.cx (gq cs (d - 1)) (gq cs d)] ++
      (if d < m then
        [NOp.andAdj (gq a d) (gq b d) (gq cs d) true true, NOp.cx (gq cs (d - 1)) (gq a d),
          NOp.cx (gq a d) (gq b d)]
      else [NOp.andAdj (gq cs (d - 1)) (gq b d) (gq cs d) true true])) ++
  [NOp.andAdj (gq a 0) (gq b 0) (gq cs 0) true true, NOp.cx (gq a 0) (gq b 0)]

/-- **IF's `NegativeGradient(|xs|, p)`** on wires `xs` (most significant first) with the catalyst `cat` (most
significant first) and carries `hel`. -/
def negGradN (xs : List ℕ) (p : ℕ) (cat hel : List ℕ) : NProg :=
  let L := p + xs.length - 1
  if xs = [] then []
  else if L ≤ 3 then (List.range xs.length).map fun i => NOp.rot (gq xs i) (p + i) true
  else NProg.adj (gradAddN xs.reverse (cat.take L).reverse (hel.take (L - 2)))

/-- `S` on every wire. -/
def sLayerN (qs : List ℕ) : NProg := qs.map fun q => NOp.rot q 2 false

/-- IF's `ParityRow` rows: `H qᵢ`, fan-out onto the next `b − 2` wires, the negative gradient at 3, un-fan-out. -/
def rowsN (b : ℕ) (cat hel : List ℕ) : List ℕ → NProg
  | [] => []
  | q :: rest =>
    let js := rest.take (b - 2)
    [NOp.h q] ++ js.map (NOp.cx q) ++ negGradN js 3 cat hel ++ js.reverse.map (NOp.cx q) ++ rowsN b cat hel rest

/-- **IF's parity-gradient QFT** (`gradient_rows.GradientQFT(n, b, B)`) on wires `qs`. -/
def qftN (qs : List ℕ) (b : ℕ) (cat hel : List ℕ) : NProg :=
  sLayerN qs ++ negGradN (qs.take (b - 1)) 2 cat hel ++ rowsN b cat hel qs ++ sLayerN qs ++
    negGradN (qs.reverse.take (b - 1)) 2 cat hel

/-! ## Claim -/

section Claim

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- **(d) The native QFT on the gradient catalyst** (package). For a wire register `R` (width `n ≥ 1`), a catalyst
`cat` (width `B`) and carries `hel` (`b − 2`), pairwise disjoint, `3 ≤ b ≤ B`: on `gradState cat x` with the
carries clean, the coherent native QFT equals lane ve's `pgQFT R.qubits b` (VE-P18's circuit), and so does its
adjoint program to `pgQFT`'s adjoint; all AND-adjoint preconditions are met. -/
def NativeQFTGrad : Prop :=
  ∀ (R cat hel : Reg) (b : ℕ), 1 ≤ R.width → 3 ≤ b → b ≤ cat.width → hel.width = b - 2 →
    (R.qubits ++ cat.qubits ++ hel.qubits).Nodup →
    ∀ x : qs.Basis, RegEncoding.toNat cat x = 0 → RegEncoding.toNat hel x = 0 →
      (LowerGateClass.evalL (NProg.coh (qftN R.qubits b cat.qubits.reverse hel.qubits)) (Grad.gradState cat x) =
          LowerGateClass.evalL (GradQFT.pgQFT R.qubits b) (Grad.gradState cat x) ∧
        AndOK (qftN R.qubits b cat.qubits.reverse hel.qubits) (Grad.gradState cat x)) ∧
      (LowerGateClass.evalL (NProg.coh (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)))
            (Grad.gradState cat x) =
          LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT R.qubits b)) (Grad.gradState cat x) ∧
        AndOK (NProg.adj (qftN R.qubits b cat.qubits.reverse hel.qubits)) (Grad.gradState cat x))

end Claim

end Shor.VE2.Native
