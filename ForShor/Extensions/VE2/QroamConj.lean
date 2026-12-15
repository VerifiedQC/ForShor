/-
Provenance (VE-2, V0 window decomposition (b): QROAM conjugation; by hand, statement layer). IF source: JL:86–115
(the QROAM lookup before U1 and the erase after U5; between them only word 0 = `angle ‖ angle5` is read, and only
diagonally), JD ("the junk words are idle until the erase"). W1: `ActsOff` (`W1/Statement`), the joint lookup `LKJ`.
-/
import ForShor.Extensions.VE2.Setup

/-!
# QROAM conjugation (VE-P22 target)

`QroamConjClaim`: if the middle `M` (a linear map: the window's steps 3–11 mix `Gate`s and `LowGate`s) acts off the junk words (bank qubits past word 0), the address and the lookup
ancillas (`MapActsOff`, the linear-map form of `W1.ActsOff`), and is diagonal on the joint word `Lj` (it commutes with `Lj`'s outcome projectors), then
on every state whose bank and lookup ancillas are zero,

  `qroam ;; M ;; †qroam = LKJ ;; M ;; LKJ`.

The QROAM's junk is loaded and unloaded around an `M` that never sees it, and word 0 carries W1's joint word
`Tj(v)` (`QroamWord0`). This is how VE-2's window reduces to W1's.
-/

open Shor Shor.W1

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)

/-- The junk qubits: the bank past word 0. -/
def junkQ : List ℕ := s.bank.qubits.drop s.Wd

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [MeasureClass qs]

/-- `M` (any linear map, e.g. a composite of `Gate`s and `LowGate`s) acts as the identity on the qubits `S`: it
commutes with their outcome projectors, `X` and `H` (the linear-map form of `W1.ActsOff`). -/
def MapActsOff (M : qs.State →ₗ[ℂ] qs.State) (S : List ℕ) : Prop :=
  ∀ q ∈ S, ∀ φ : qs.State,
    (∀ o, MeasureClass.measProj (qs := qs) (qubitReg q) o (M φ) = M (MeasureClass.measProj (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (M φ) = M (qs.eval (Gate.X q) φ) ∧ qs.eval (Gate.H q) (M φ) = M (qs.eval (Gate.H q) φ)

/-- **VE-P22: QROAM conjugation.** For a middle linear map `M` acting off the junk, the address and the lookup
ancillas, and diagonal on `Lj`: on bank- and ancilla-zero states, `†qroam ∘ M ∘ qroam = LKJ ∘ M ∘ LKJ`. -/
def QroamConjClaim : Prop :=
  ∀ (M : qs.State →ₗ[ℂ] qs.State), MapActsOff qs M (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits) →
    (∀ q ∈ s.w.Lj.qubits, ∀ (o : ℕ) (φ : qs.State),
      MeasureClass.measProj (qubitReg q) o (M φ) = M (MeasureClass.measProj (qubitReg q) o φ)) →
    ∀ ψ ∈ Submodule.span ℂ {φ | ∃ b : qs.Basis, RegEncoding.toNat s.bank b = 0 ∧
        RegEncoding.toNat s.w.anc b = 0 ∧ φ = qs.ket b},
      qs.eval (Gate.adj s.qroamG) (M (qs.eval s.qroamG ψ)) = qs.eval s.w.LKJ (M (qs.eval s.w.LKJ ψ))

end Shor.VE2.Setup
