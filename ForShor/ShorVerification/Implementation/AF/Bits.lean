import ForShor.ShorVerification.Framework.AbstractMachine.Gates

/-!
# Ancilla-free phase products: the bit-level model of the gate fragment (D5)

The ancilla-free (AF, "shaved") lowering emits only `X`, `CNOT`, `Toffoli` and signed phase
products (`SignedPhaseProd`, `CSignedPhaseProd`; the 1×1 ones are the taps). On a basis state such
a program permutes the bits and adds a phase. `AF.run` is that action, computed on bit vectors
`s : ℕ → Bool`, with the phase in units of `π` (ForShor's `Angle`); `AF.sval` is the two's-complement
value of a register's active qubits.

Nothing here is a semantics: the transport to `QSemantics` (`AF.run` agrees with `qs.eval` on every
ket of every model with `GateSemanticsFacts`) is claim T1.1 of the build plan, and `AF.sval` agreeing
with `extToInt` is T1.2. The file imports only the gate language, so the bit-level proofs (T2) can be
checked against a light import.
-/

namespace Shor
namespace AF

/-- The gates of the ancilla-free fragment: identity, sequencing, `X`, `CNOT`, `Toffoli` and the
(controlled) signed phase products. -/
def Frag : Gate → Prop
  | .id => True
  | .seq U V => Frag U ∧ Frag V
  | .X _ => True
  | .CNOT _ _ => True
  | .Toffoli _ _ _ => True
  | .SignedPhaseProd _ _ _ => True
  | .CSignedPhaseProd _ _ _ _ => True
  | _ => False

/-- Weight of bit `i` of a `w`-bit two's-complement register (the same weights as
`signedBitWeight`). -/
def bitWeight (w i : ℕ) : ℤ :=
  if i + 1 = w then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i

/-- `Σ_{t} bitWeight w (i + t) · s qₜ` over the qubit list. -/
def svalAux (s : ℕ → Bool) (w : ℕ) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | i, q :: qs => (if s q then bitWeight w i else 0) + svalAux s w (i + 1) qs

/-- Two's-complement value of the active qubits of `x` on the bit vector `s`. -/
def sval (x : ExtReg) (s : ℕ → Bool) : ℤ :=
  svalAux s x.width 0 x.active.qubits

/-- Unsigned value of a qubit list on `s` (bit `i` has weight `2^i`). -/
def uvalAux (s : ℕ → Bool) : ℕ → List ℕ → ℤ
  | _, [] => 0
  | i, q :: qs => (if s q then (2 : ℤ) ^ i else 0) + uvalAux s (i + 1) qs

/-- Unsigned value of a register on `s`. -/
def uval (r : Reg) (s : ℕ → Bool) : ℤ := uvalAux s 0 r.qubits

/-- Flip bit `q` of `s`. -/
def flip (q : ℕ) (s : ℕ → Bool) : ℕ → Bool := Function.update s q (!s q)

/-- The action of a fragment gate on a bit vector: the output bits and the phase it adds, in units
of `π`. The degenerate `CNOT c c` and Toffolis with a repeated wire act as the identity, as
`cnotBasis` and `toffoliBasis` do. Gates outside `Frag` are given the identity action. -/
def run : Gate → (ℕ → Bool) → (ℕ → Bool) × ℚ
  | .id, s => (s, 0)
  | .seq U V, s =>
      let r₁ := run U s
      let r₂ := run V r₁.1
      (r₂.1, r₁.2 + r₂.2)
  | .X q, s => (flip q s, 0)
  | .CNOT c t, s =>
      if c = t then (s, 0) else if s c then (flip t s, 0) else (s, 0)
  | .Toffoli a b t, s =>
      if a = b ∨ a = t ∨ b = t then (s, 0)
      else if s a && s b then (flip t s, 0) else (s, 0)
  | .SignedPhaseProd phi x z, s => (s, phi * (sval x s : ℚ) * (sval z s : ℚ))
  | .CSignedPhaseProd c phi x z, s =>
      (s, if s c then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0)
  | _, s => (s, 0)

end AF
end Shor
