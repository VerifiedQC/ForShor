import ForShor.ShorVerification.Implementation.AF.Node
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# Catalytic kicks: the B2 site kick and the CMA-row register kick (M8; package P-AF11)

The two phase gadgets of AF-B2u / AF-B2r (`build_scope/b2b3/B2B3_REPORT.md` §2, oracle
`build_scope/b2b3/kick.py`), as gate lists over CNOT, Toffoli, X, Z, CZ and phases. Here `ph q num` is a
phase of `num / 2^W` turns on `q`.

* `siteKickOps q K W g c` adds `K mod 2^L` (`L = W − 3`), controlled by `q`, into the low `L` qubits of
  the phase-gradient catalyst `g`. It uses Gidney-style ANDs onto the clean carries `c 1 … c L`, puts
  `1/8` turn on the carry-out and `K_top / 8` turn on `q`. The claimed effect is
  `exp(2πi K q / 2^W)`, catalyst returned, carries clean (`SiteKickStmt`). Its ANDs are at most
  `L = W − 3`, the contract's `b − 3`.
* `regKickOps V signed rows W G g c` gives the rows of `NAF(K)`, `K = round(frac(τ) · 2^(W+G))`. Row
  `(j, d)` adds `d · ⌊val(V) · 2^(j−G)⌋` into the gradient slice `[max(j − G, 0), W)` with a ripple
  adder. The slice's top wire is the gradient's `|−⟩` qubit, so its flip is a `Z`. Subtraction is
  complement, add, complement. The effect is `exp(2πi · realisedTurns)` (`RegKickStmt`), and the ANDs
  are at most `andsStar W G`.

**Ported from the oracle line by line.** The O1 lemma check (every constant, every control or register
value, every catalyst basis value, by the lane method) is re-run here in Lean at small `W`
(`Emit/Tests/ShaveKick.lean`). The claims for every `W` are P-AF11's.
-/

namespace Shor
namespace AF
namespace Kick

/-- A gate of a kick circuit (the oracle's vocabulary). `ph q num`: `num / 2^W` turns on `q`. -/
inductive KG where
  | cnot (c t : ℕ)
  | tof (a b t : ℕ)
  | x (q : ℕ)
  | z (q : ℕ)
  | cz (a b : ℕ)
  | ph (q num : ℕ)
  deriving BEq, Repr, Inhabited

/-- A kick gate as a `LowGate` (`Phase` angles in units of `π`: `num / 2^W` turns is `2 num / 2^W`). -/
def KG.low (W : ℕ) : KG → LowGate
  | .cnot c t => .CNOT c t
  | .tof a b t => .Toffoli a b t
  | .x q => .X q
  | .z q => .Phase q 1
  | .cz a b => LowGate.CPhase a b 1
  | .ph q num => .Phase q (2 * (num : ℚ) / 2 ^ W)

def lower (W : ℕ) (ops : List KG) : LowGate := LowGate.sequence (ops.map (KG.low W))

/-! ## The site kick -/

/-- `siteKickOps q K W g c` (`kick.site_kick_ops`). `g i` is gradient qubit `i < W − 3`, and `c i` is the
carry into position `i` (`1 ≤ i ≤ W − 3`; `c (W − 3)` is the carry-out). -/
def siteKickOps (q K W : ℕ) (g c : ℕ → ℕ) : List KG :=
  let L := W - 3
  let K := K % 2 ^ W
  let Klo := K % 2 ^ L
  let Ktop := K / 2 ^ L
  let step (i : ℕ) : List KG × List KG :=
    if i = 0 then
      if Klo.testBit 0 then ([.tof q (g 0) (c 1)], [.tof q (g 0) (c 1), .cnot q (g 0)]) else ([], [])
    else if Klo.testBit i then
      ([.cnot (c i) q, .cnot (c i) (g i), .tof q (g i) (c (i + 1)), .cnot (c i) (c (i + 1)), .cnot (c i) q],
       [.cnot (c i) (c (i + 1)), .cnot (c i) q, .tof q (g i) (c (i + 1)), .cnot (c i) q, .cnot q (g i)])
    else ([.tof (g i) (c i) (c (i + 1))], [.tof (g i) (c i) (c (i + 1)), .cnot (c i) (g i)])
  let steps := (List.range L).map step
  let D := 2 ^ W
  steps.flatMap (·.1) ++ (if 1 ≤ L then [.ph (c L) (D / 8)] else []) ++ steps.reverse.flatMap (·.2) ++
    (if Ktop ≠ 0 then [.ph q (Ktop * (D / 8))] else [])

/-! ## The register kick -/

/-- Non-adjacent form digits `(j, d)`, `d = ±1` (`kick.naf_digits`). -/
def nafDigitsAux : ℕ → ℤ → ℕ → List (ℕ × ℤ)
  | 0, _, _ => []
  | fuel + 1, k, j =>
      if k = 0 then []
      else if k % 2 = 1 then
        let d : ℤ := 2 - k % 4
        (j, d) :: nafDigitsAux fuel ((k - d) / 2) (j + 1)
      else nafDigitsAux fuel (k / 2) (j + 1)

def nafDigits (k : ℕ) : List (ℕ × ℤ) := nafDigitsAux (k + 2) k 0

/-- The constant of a register kick: `round_half_up(frac(τ) · 2^(W+G)) mod 2^(W+G)`. -/
def kConst (tau : ℚ) (W G : ℕ) : ℕ :=
  let F := W + G
  let fr := tau - (⌊tau⌋ : ℚ)
  (⌊fr * (2 : ℚ) ^ F + 1 / 2⌋.toNat) % 2 ^ F

/-- The live rows of `NAF(K)`: `j − G < W`. -/
def rowsOfK (K W G : ℕ) : List (ℕ × ℤ) := (nafDigits K).filter fun r => r.1 < W + G

/-- One row: `slice += d · ⌊val(V) / 2^t⌋ (mod 2^L)` (`kick._row_ops`). `a i` is the addend bit
(`none`: the constant `0`). -/
def rowOps (a : ℕ → Option ℕ) (L : ℕ) (d : ℤ) (x c : ℕ → ℕ) : List KG :=
  let flip : List KG := if d < 0 then (List.range (L - 1)).map fun i => .x (x i) else []
  if L = 1 then flip ++ (match a 0 with | some q => [.z q] | none => []) ++ flip
  else
    let mm := L - 2
    let step (i : ℕ) : List KG × List KG :=
      match a i with
      | some ai =>
          if i = 0 then ([.tof ai (x 0) (c 1)], [.tof ai (x 0) (c 1), .cnot ai (x 0)])
          else
            ([.cnot (c i) ai, .cnot (c i) (x i), .tof ai (x i) (c (i + 1)), .cnot (c i) (c (i + 1)),
              .cnot (c i) ai],
             [.cnot (c i) ai, .cnot (c i) (c (i + 1)), .tof ai (x i) (c (i + 1)), .cnot (c i) ai,
              .cnot ai (x i)])
      | none =>
          if i = 0 then ([], []) else ([.tof (x i) (c i) (c (i + 1))], [.tof (x i) (c i) (c (i + 1)), .cnot (c i) (x i)])
    let steps := (List.range mm).map step
    let qd := L - 2
    let mid : List KG :=
      (if qd = 0 then
        match a qd with
        | some aq => [.cz aq (x 0), .cnot aq (x 0)]
        | none => []
      else match a qd with
        | some aq => [.cnot (c qd) aq, .cnot (c qd) (x qd), .cz aq (x qd), .z (c qd), .cnot (c qd) aq, .cnot aq (x qd)]
        | none => [.cz (x qd) (c qd), .cnot (c qd) (x qd)]) ++
      (match a (L - 1) with | some t => [.z t] | none => [])
    flip ++ (steps.flatMap (·.1) ++ mid ++ steps.reverse.flatMap (·.2)) ++ flip

/-- `regKickOps V signed rows W G g c` (`kick.reg_kick_ops`). -/
def regKickOps (V : List ℕ) (signed : Bool) (rows : List (ℕ × ℤ)) (W G : ℕ) (g c : ℕ → ℕ) : List KG :=
  rows.flatMap fun r =>
    let s : ℤ := (r.1 : ℤ) - G
    let lo := s.toNat
    let L := W - lo
    let t := (-s).toNat
    let m := V.length
    let a (i : ℕ) : Option ℕ :=
      if i + t < m then some (V.getD (i + t) 0) else if signed then some (V.getD (m - 1) 0) else none
    rowOps a L r.2 (fun i => g (lo + i)) c

/-- The phase a register kick realises on the value `v` (turns, in `[0, 1)`; `kick.realised_turns`). -/
def realisedTurns (v : ℤ) (rows : List (ℕ × ℤ)) (W G : ℕ) : ℚ :=
  let tot : ℤ := rows.foldl (fun acc r =>
    let s : ℤ := (r.1 : ℤ) - G
    acc + r.2 * (if 0 ≤ s then v * 2 ^ s.toNat else v / 2 ^ (-s).toNat)) 0
  ((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W

/-- The worst-case ANDs of one register kick (`kick.ands_star`). -/
def andsStar (W G : ℕ) : ℕ :=
  let tail (v : ℕ) : ℕ := if v = 0 then 0 else let t := (v + 1) / 2; t * v - t * (t - 1)
  if W < 3 then 0 else (G / 2 + 1) * (W - 2) + tail (W - 4 + G % 2)

/-! ## The catalyst and the claims -/

/-- **The W-qubit phase-gradient catalyst** on `g`: `2^(−W/2) Σ_k exp(−2πik/2^W) |k⟩`, every wire outside
`g` as in `b`. -/
noncomputable def gradient (qs : QSemantics) [RegEncoding qs.Basis] (W : ℕ) (g : Reg) (b : qs.Basis) :
    qs.State :=
  ∑ k ∈ Finset.range (2 ^ W),
    ((Real.sqrt (2 ^ W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ) •
      qs.ket (RegEncoding.writeNat g k b)

/-- **Statement (P-AF11, `siteKick_gradient`).** On distinct wires, with clean carries, the site kick
multiplies `ket b ⊗ catalyst` by `exp(2πi K · q / 2^W)`. -/
def SiteKickStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (W K q : ℕ) (g car : Reg) (b : qs.Basis), 4 ≤ W → g.width = W →
    q ∉ g.qubits → q ∉ car.qubits → Disjoint g car → W - 3 ≤ car.width →
    (∀ p ∈ car.qubits, RegEncoding.bit p b = false) →
    LowerGateClass.evalL (qs := qs)
        (lower W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))) (gradient qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I * ((K * (if RegEncoding.bit q b then 1 else 0) : ℕ) : ℂ) / 2 ^ W) •
        gradient qs W g b

/-- **Statement (P-AF11, `regKick_gradient`).** The register kick multiplies by `exp(2πi · realisedTurns)`
of the register's value. A signed register is nonempty (`signed = true → 0 < V.width`): `regKickOps` reads the
sign bit `V[m - 1]`, which for `m = 0` is the `getD` fallback, physical qubit `0` (the first statement omitted the
hypothesis and was false there, P-AF11 run 1; the oracle `kick.reg_kick_ops` raises on it, and no kick form
builds it: `KickForm.block` drops empty registers before any `kreg`). -/
def RegKickStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (W G : ℕ) (V : Reg) (signed : Bool) (K : ℕ) (g car : Reg) (b : qs.Basis), 3 ≤ W → g.width = W →
    (signed = true → 0 < V.width) →
    Disjoint V g → Disjoint V car → Disjoint g car → W - 1 ≤ car.width →
    (∀ p ∈ car.qubits, RegEncoding.bit p b = false) →
    LowerGateClass.evalL (qs := qs)
        (lower W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits) (fun i => qAt car.qubits (i - 1))))
        (gradient qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I *
          ((realisedTurns (if signed then extToInt (ExtReg.ofReg V) b else (RegEncoding.toNat V b : ℤ))
            (rowsOfK K W G) W G : ℚ) : ℂ)) •
        gradient qs W g b

/-- **Statement (P-AF11).** ANDs: at most `W − 3` per site kick (the contract's `b − 3`), at most
`andsStar W G` per register kick. `ands` counts the Toffolis onto a carry that is clean before them (the
first of each mirror pair). -/
def andCount (isCarry : ℕ → Bool) (ops : List KG) : ℕ :=
  (ops.foldl (fun (st : List ℕ × ℕ) o =>
    match o with
    | .tof _ _ t =>
        if isCarry t then (if st.1.contains t then (st.1.erase t, st.2) else (t :: st.1, st.2 + 1)) else st
    | _ => st) ([], 0)).2

def SiteKickAndsStmt : Prop :=
  ∀ (q K W : ℕ) (g c : ℕ → ℕ) (isCarry : ℕ → Bool),
    andCount isCarry (siteKickOps q K W g c) ≤ W - 3

def RegKickAndsStmt : Prop :=
  ∀ (V : List ℕ) (signed : Bool) (K W G : ℕ) (g c : ℕ → ℕ) (isCarry : ℕ → Bool),
    andCount isCarry (regKickOps V signed (rowsOfK K W G) W G g c) ≤ andsStar W G

/-! ## The lane check (`kick.lanesim`): what the canaries run -/

/-- Run kick gates on a bit mask: the final mask and the phase in units of `1 / D`. -/
def lanes (D : ℕ) (ops : List KG) (v : ℕ) : ℕ × ℕ :=
  ops.foldl (fun (st : ℕ × ℕ) o =>
    let (s, ph) := st
    let bit (q : ℕ) : Bool := s.testBit q
    match o with
    | .cnot c t => (if bit c then s ^^^ (1 <<< t) else s, ph)
    | .tof a b t => (if bit a && bit b then s ^^^ (1 <<< t) else s, ph)
    | .x q => (s ^^^ (1 <<< q), ph)
    | .z q => (s, if bit q then (ph + D / 2) % D else ph)
    | .cz a b => (s, if bit a && bit b then (ph + D / 2) % D else ph)
    | .ph q num => (s, if bit q then (ph + num) % D else ph)) (v, 0)

end Kick
end AF
end Shor
