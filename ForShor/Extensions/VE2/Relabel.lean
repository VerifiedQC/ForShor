/-
Provenance (VE-2, V0 window decomposition (c): the bit-reversal relabelling; by hand, statement layer). Source:
lane ve2 R2 (`sanity/rv01_bitorder.py`: of the 16 read orders exactly one reproduces W1's chain, up to a final work
reversal). VE-P18's specs `QFTRevOp`/`QFTRevInvOp` (IF's parity-gradient QFT = ForShor QFT then bit reversal).
-/
import ForShor.Extensions.VE2.QroamConj
import ForShor.Extensions.VE2.WinParts

/-!
# Bit-reversal relabelling (VE-P23 targets)

* `revGate r`: the in-place reversal of register `r` (a SWAP network of CNOT triples); classical.
* `RevGateClaim` (C1): `revGate r` reads `r`'s value and writes it to `revReg r`.
* `QFTRevBuildClaim` (C2): VE-P18's specs are realised: `QFTRevOp R` by ForShor's `QFT` on `revReg R` then
  `revGate (revReg R)`, and `QFTRevInvOp R` by `revGate R` then `IQFT`.
* `WinRelabelClaim` (C3, main): the coherent VE-2 window with exact components (`chainG`: W1's exact phase sites
  conjugated by the reversals as R2 reads them, ForShor's QFTs with the reversal, and `LKJ` in QROAM's place) equals
  `revGate work ∘ WG4 sU4` on W1's valid span. The reversals cancel in pairs (`Rw ∘ Rw = id`), the first `Rw` acts on
  work `= |+…+⟩`, and the last commutes past `LKJ` and `†GH`.
-/

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2

/-- A SWAP from three CNOTs. -/
def swapG (a b : ℕ) : Gate := Gate.CNOT a b ;; Gate.CNOT b a ;; Gate.CNOT a b

/-- **The in-place reversal of a register.** -/
def revGate (r : Reg) : Gate :=
  Lookup.seqList ((List.range (r.width / 2)).map fun i => swapG (Lookup.qAt r i) (Lookup.qAt r (r.width - 1 - i)))

theorem classical_revGate (r : Reg) : Lowered.Classical (revGate r) :=
  Lowered.classical_seqList _ fun g hg => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    exact ⟨trivial, trivial, trivial⟩

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **C1.** -/
def RevGateClaim : Prop :=
  ∀ (r : Reg) (b : qs.Basis),
    qs.eval (revGate r) (qs.ket b) = qs.ket (RegEncoding.writeNat (GradQFT.revReg r) (RegEncoding.toNat r b) b)

/-- **C2: the QFT specs are realised by ForShor's QFT and the reversal.** For every register `R` there are
`QFTRevOp R` and `QFTRevInvOp R` acting as `revGate (revReg R) ∘ QFT (revReg R)` and `IQFT (revReg R) ∘ revGate R`. -/
def QFTRevBuildClaim : Prop :=
  ∀ R : Reg,
    (∃ U : GradQFT.QFTRevOp qs R, ∀ ψ : qs.State,
      U.op ψ = qs.eval (revGate (GradQFT.revReg R)) (qs.eval (Gate.QFT (ExtReg.ofReg (GradQFT.revReg R))) ψ)) ∧
    (∃ V : GradQFT.QFTRevInvOp qs R, ∀ ψ : qs.State,
      V.op ψ = qs.eval (IQFT (ExtReg.ofReg (GradQFT.revReg R))) (qs.eval (revGate R) ψ))

end Shor.VE2

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)

/-- `workQ` as a register (the wire list `pgQFT` runs on). -/
def workQR : Reg := GradQFT.revReg s.w.env.work.active

/-- `dcQ` as a register. -/
def dcQR : Reg := GradQFT.revReg (s.w.env.data.grow 1).active

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The coherent window with exact components, as a `Gate`. The phase sites are W1's exact `U1g`, `U5g` and
step 2's phase product, conjugated by the reversals as IF's circuit reads them (R2). The QFTs are ForShor's, with the
reversal (`QFTRevBuildClaim`), and the joint lookup `LKJ` stands in QROAM's place (`QroamConjClaim`). -/
def chainG : Gate :=
  let Rw := revGate s.w.env.work.active
  let Rd := revGate (s.w.env.data.grow 1).active
  s.w.GH ;; s.w.LKJ ;; (Rw ;; s.w.U1g ;; Rw) ;; (Rw ;; s.w.GQ1) ;;
    (Gate.QFT s.w.env.circuit_workspace.step2Workspace.zExt ;; Rd) ;;
    (Rd ;; Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
      s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;; Rd) ;;
    (Rd ;; IQFT s.w.env.circuit_workspace.step2Workspace.zExt) ;; s.w.G3 ;; s.sU4 ;;
    (Gate.adj s.w.GQ1 ;; Rw) ;; (Rw ;; s.w.U5g ;; Rw) ;; s.w.LKJ ;; Gate.adj s.w.GH

/-- **C3 (main): the relabelling.** The exact coherent window is W1's window with step 4 swapped, followed by the
work reversal, on W1's valid span. -/
def WinRelabelClaim : Prop :=
  ∀ ψ ∈ Submodule.span ℂ {φ | ∃ b, s.w.Valid qs b ∧ φ = qs.ket b},
    qs.eval s.chainG ψ = qs.eval (revGate s.w.env.work.active) (qs.eval (s.w.WG4 s.sU4) ψ)

end Shor.VE2.Setup
