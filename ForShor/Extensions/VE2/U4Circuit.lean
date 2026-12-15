/-
Provenance (VE-2, V4'': the signed-U4 circuit; by hand, definitions and the VE-P13 statement). IF source: U4
DERIVATION (`SignedU4(n,m,N,g)`: NAF rows added into a signed accumulator, the operand `dc·2^g` zero-extended, compare,
reverse every row), candidate.py `row_plan`/`build_composite_bloq`; the adder is Gidney's ripple structure (arXiv
1709.06648) with the AND-uncompute coherent here (Q1 lowers it to IF's measured uncompute). Reference simulation:
`lean/sanity/u4circuit_check.py` (255,872 cases, every input incl. flag, all ancillas restored: 0 violations).
-/
import ForShor.Extensions.VE2.Setup

/-!
# The signed-U4 circuit (VE-P13 target)

`u4Gate N m g work dc acc pad car flag` computes `acc := dc·2^g − B_g(t)` in two's complement (`wc = |acc|` bits),
XORs the sign bit of `acc` into `flag` (`[B_g(t) > dc·2^g]`, IF's predicate `u4Pred`) and reverses the computation.

* Operands are addressed in place. Bit `j` of row `(i, d)`'s operand `⌊t·2^{i+g}/2^m⌋` is work bit `j − s`
  (`s = i + g − m`) when `0 ≤ j − s < m`, else the clean pad qubit `pad_j`. Bit `j` of `dc·2^g` is `dc_{j−g}`
  or `pad_j`.
* `adderOps a b c`: `b += a (mod 2^w)` with `w − 1` clean carries `c`. Gidney's ripple: forward computes the
  carries with Toffolis, then the top sum bit, then backward uncomputes. Only X, CNOT, Toffoli (`Op`).
* Positive digits are subtracted, as `X^{⊗}; add; X^{⊗}`.

`U4CircuitClaim` (VE-P13): for disjoint registers with `|work| = m`, `|dc| = n + 1`, `|acc| = |pad| = wc ≥ n + g + 3`,
`|car| = wc − 1`, `N < 2^n`, the gate meets `U4.SignedU4Spec` with `Clean` = `acc`, `pad`, `car` zero.
-/

namespace Shor.VE2.U4C

open Shor Shor.W1 Shor.Cma

/-- The classical primitive operations of the circuit. -/
inductive Op : Type
  | x (q : ℕ)
  | cx (c t : ℕ)
  | ccx (c₁ c₂ t : ℕ)

/-- An operation as a ForShor `Gate`. -/
def Op.gate : Op → Gate
  | .x q => Gate.X q
  | .cx c t => Gate.CNOT c t
  | .ccx c₁ c₂ t => Gate.Toffoli c₁ c₂ t

/-- An operation list as a `Gate`. -/
def opsGate (l : List Op) : Gate := Lookup.seqList (l.map Op.gate)

/-- Bit `j` of a shifted operand: register qubit `j − s` if in range, else the pad qubit. -/
def opQ (src pad : List ℕ) (s : ℤ) (j : ℕ) : ℕ :=
  if 0 ≤ (j : ℤ) - s ∧ (j : ℤ) - s < src.length then src.getD ((j : ℤ) - s).toNat 0 else pad.getD j 0

/-- The shifted operand's qubit list, `wc` bits. -/
def opList (src pad : List ℕ) (s : ℤ) (wc : ℕ) : List ℕ := (List.range wc).map (opQ src pad s)

/-- **Gidney-structured ripple adder** `b += a (mod 2^w)`, `w = |a| = |b|`, carries `c` (`w − 1`, clean). -/
def adderOps (a b c : List ℕ) : List Op :=
  let w := a.length
  let A := fun i => a.getD i 0
  let Bq := fun i => b.getD i 0
  let C := fun i => c.getD i 0
  if w = 0 then []
  else if w = 1 then [.cx (A 0) (Bq 0)]
  else
    ((List.range (w - 1)).flatMap fun i =>
        (if 0 < i then [.cx (C (i - 1)) (A i), .cx (C (i - 1)) (Bq i)] else []) ++
        [.ccx (A i) (Bq i) (C i)] ++
        (if 0 < i then [.cx (C (i - 1)) (C i)] else [])) ++
    [.cx (C (w - 2)) (Bq (w - 1)), .cx (A (w - 1)) (Bq (w - 1))] ++
    ((List.range (w - 1)).reverse.flatMap fun i =>
        (if 0 < i then [.cx (C (i - 1)) (C i)] else []) ++
        [.ccx (A i) (Bq i) (C i)] ++
        (if 0 < i then [.cx (C (i - 1)) (A i)] else []) ++
        [.cx (A i) (Bq i)])

/-- `X` on every qubit of a list. -/
def xAll (l : List ℕ) : List Op := l.map Op.x

/-- One NAF row `(i, d)`: `acc −= d · ⌊t · 2^{i+g} / 2^m⌋`. -/
def rowOps (m g : ℕ) (work acc pad car : List ℕ) (x : ℕ × ℤ) : List Op :=
  let A := adderOps (opList work pad ((x.1 : ℤ) + g - m) acc.length) acc car
  if 0 < x.2 then xAll acc ++ A ++ xAll acc else A

/-- The compute part: `acc := dc·2^g − B_g(t)`. -/
def computeOps (N m g : ℕ) (work dc acc pad car : List ℕ) : List Op :=
  adderOps (opList dc pad (g : ℤ) acc.length) acc car ++ (naf N).flatMap (rowOps m g work acc pad car)

/-- **The signed-U4 gate.** -/
def u4Gate (N m g : ℕ) (work dc acc pad car : List ℕ) (flag : ℕ) : Gate :=
  opsGate (computeOps N m g work dc acc pad car) ;;
    Gate.CNOT (acc.getD (acc.length - 1) 0) flag ;;
    Gate.adj (opsGate (computeOps N m g work dc acc pad car))

theorem classical_opsGate (l : List Op) : Lowered.Classical (opsGate l) := by
  refine Lowered.classical_seqList _ fun G hG => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hG
  cases o <;> trivial

theorem classical_u4Gate (N m g : ℕ) (work dc acc pad car : List ℕ) (flag : ℕ) :
    Lowered.Classical (u4Gate N m g work dc acc pad car flag) :=
  ⟨classical_opsGate _, trivial, classical_opsGate _⟩

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **VE-P13: the signed-U4 circuit meets the signed ket law**, on every ket whose accumulator, pad and carries are
zero (full space otherwise: any `work`, `dc`, flag). -/
def U4CircuitClaim : Prop :=
  ∀ (N n m g : ℕ) (work dc acc pad car : Reg) (flag : ℕ),
    N < 2 ^ n → work.width = m → dc.width = n + 1 → n + g + 3 ≤ acc.width → pad.width = acc.width →
    car.width = acc.width - 1 →
    (work.qubits ++ dc.qubits ++ acc.qubits ++ pad.qubits ++ car.qubits).Nodup →
    flag ∉ work.qubits ++ dc.qubits ++ acc.qubits ++ pad.qubits ++ car.qubits →
    U4.SignedU4Spec qs (u4Gate N m g work.qubits dc.qubits acc.qubits pad.qubits car.qubits flag) N m g
      (ExtReg.ofReg dc) (ExtReg.ofReg work) flag
      (fun b => RegEncoding.toNat acc b = 0 ∧ RegEncoding.toNat pad b = 0 ∧ RegEncoding.toNat car b = 0)

end Shor.VE2.U4C

namespace Shor.VE2.Setup

open Shor Shor.W1

variable {η : ℝ}

/-- **The signed-U4 instance of a VE-2 setup**: IF's circuit on `work`, `dc = carry ‖ data` and the setup's
accumulator, pad and carries; `sU4` is this gate. -/
structure U4Inst (s : Setup η) where
  n : ℕ
  N_lt : s.w.env.N < 2 ^ n
  dc_width : (s.w.env.data.grow 1).active.width = n + 1
  acc_width : n + s.g + 3 ≤ s.acc.width
  pad_width : s.pad.width = s.acc.width
  car_width : s.car.width = s.acc.width - 1
  sU4_eq : s.sU4 = U4C.u4Gate s.w.env.N (regSize s.w.env.work.active) s.g s.w.env.work.active.qubits
    (s.w.env.data.grow 1).active.qubits s.acc.qubits s.pad.qubits s.car.qubits s.w.flag
  nodup : (s.w.env.work.active.qubits ++ (s.w.env.data.grow 1).active.qubits ++ s.acc.qubits ++ s.pad.qubits ++
    s.car.qubits).Nodup
  flag_out : s.w.flag ∉ s.w.env.work.active.qubits ++ (s.w.env.data.grow 1).active.qubits ++ s.acc.qubits ++
    s.pad.qubits ++ s.car.qubits
  /-- The U4 workspace lies outside everything else the window touches. -/
  ws_out : ∀ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits,
    ¬ s.w.own q ∧ q ∉ s.w.A.qubits ∧ q ∉ s.w.anc.qubits ∧ q ∉ s.bank.qubits ∧ q ≠ s.fq ∧ q ∉ s.w.Lj.qubits

end Shor.VE2.Setup
