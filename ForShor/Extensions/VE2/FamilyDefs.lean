import ForShor.Extensions.VE2.Catalyst
import ForShor.Extensions.VE2.PhaseFamily
import ForShor.Extensions.VE2.HeapFamily
import ForShor.Extensions.VE2.RevGate
import ForShor.Extensions.W1.Proofs.RunENV

/- Ordered native phase geometry and direct-encoder contract. -/
open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

/- Shared interface. H.bits is little-endian; x, z and the row window are indexed MSB first. -/
def base (w i : ℕ) := min i (w - 77)
def slot (w i : ℕ) := i - base w i
def slice (A Y a : ℕ) := Y / 2 ^ (A - 117 - a) % 2 ^ 117
def xWire (w : ℕ) (H : Wired.Heap) (i : ℕ) := H.next + (w - 1 - i)
def zWire (wz j : ℕ) := wz - 1 - j
def yWire (A : ℕ) (H : Wired.Heap) (j : ℕ) := H.bits.getD (A - 1 - j) 0
def catStart (w : ℕ) (H : Wired.Heap) := H.next + w
def cat (w : ℕ) (H : Wired.Heap) := GradQFT.revReg (Reg.interval (catStart w H) 33)

def view (w A : ℕ) (H : Wired.Heap) (i j : ℕ) : ℕ :=
  if j < 77 then H.next + (w - 77 - base w i + j)
  else if j < 194 then yWire A H (base w i + (j - 77))
  else catStart w H + (j - 194)

def emitRow (w A : ℕ) (H : Wired.Heap) (i : ℕ) (corr : Bool) : NProg :=
  Fused60.row (view w A H i) (slot w i) corr

def inputRow (w A Y : ℕ) (x : ℕ → Bool) (i : ℕ) (corr : Bool) :=
  if corr then PhaseFamily.operand A Y i true else PhaseFamily.dataRow w A Y x i

def rows (w A : ℕ) (H : Wired.Heap) (is : List ℕ) : NProg :=
  is.flatMap (fun i => emitRow w A H i false) ++ emitRow w A H 0 true

def parity (A : ℕ) (H : Wired.Heap) (js : List ℕ) : NProg :=
  js.map fun j => NOp.rot (yWire A H j) 1 false

def body (w A : ℕ) (H : Wired.Heap) : NProg :=
  rows w A H (List.range w) ++ parity A H (List.range (w - 1))

def program (w A : ℕ) (H : Wired.Heap) : NProg :=
  H.prog ++ body w A H ++ NProg.adj H.prog

def direct (τ : ℚ) (wz A : ℕ) : Wired.Heap := Wired.compileHeap (zWire wz) τ wz A wz

def directAnds (τ : ℚ) (wz A : ℕ) : ℕ :=
  (HeapSweep.sweep (HeapCopies.columns τ wz A (fun _ => false)) []
    (HeapCopies.offset τ wz A).toNat).ands

structure Ports (A : ℕ) (H : Wired.Heap) : Prop where
  length : H.bits.length = A
  nodup : H.bits.Nodup
  bound : ∀ q ∈ H.bits, q < H.next

structure BodyReads (w A : ℕ) (H : Wired.Heap) (x : ℕ → Bool) (Y : ℕ)
    (s : Model.qs.Basis) : Prop where
  control : ∀ i < w, RegEncoding.bit (xWire w H i) s = x i
  heap : ∀ j < A, RegEncoding.bit (yWire A H j) s = Y.testBit (A - 1 - j)
  scratch : ∀ d < 31, RegEncoding.bit (catStart w H + 33 + d) s = false

structure Live (w wz : ℕ) (H : Wired.Heap) (x z : ℕ → Bool) (s : Model.qs.Basis) : Prop where
  control : ∀ i < w, RegEncoding.bit (xWire w H i) s = x i
  source : ∀ j < wz, RegEncoding.bit (zWire wz j) s = z j
  clean : ∀ q, wz ≤ q → q < H.next → RegEncoding.bit q s = false
  scratch : ∀ d < 31, RegEncoding.bit (catStart w H + 33 + d) s = false

/- Only a clean forward implementation is required. No price, body, phase,
   live-state run, inverse run or trace is part of this interface. -/
structure Realized (τ : ℚ) (wz A : ℕ) (H : Wired.Heap) : Prop where
  mono : wz ≤ H.next
  ports : Ports A H
  fresh : ∀ q ∈ H.bits, wz ≤ q
  pure : H.prog.Pure
  cl : ∀ o ∈ H.prog, sf_Cl o
  bound : Within (fun q => q < H.next) H.prog
  encode : ∀ a : Model.qs.Basis, Wired.Clean wz a → ∃ b,
    EncodeY.Runs Model.qs H.prog a b ∧
    HeapSweep.value (Wired.readBits b H.bits) =
      encY τ wz A (fun j => RegEncoding.bit (zWire wz j) a)

def shiftAmount (w A Y : ℕ) (x : ℕ → Bool) : ℕ :=
  ((PhaseFamily.inputs w A Y x).map fun p => p.1 + p.2.toNat).sum

def bodyFactor (w A Y L : ℕ) (x : ℕ → Bool) : ℂ :=
  (PhaseFuse.run L (PhaseFamily.inputs w A Y x)).2 *
    Grad.kick 33 ((PhaseFamily.finalParity w A Y : ℤ) * 2 ^ 32)

def Measured (τ : ℚ) (w wz A precision : ℕ) (H : Wired.Heap) (m : ℕ) : Prop :=
  ∀ (b : Model.qs.Basis) (x z : ℕ → Bool), Live w wz H x z b → ∀ (pre : Record) (c : ℂ),
    let p := program w A H
    let target := Borrowed.word 33 (leafTurn τ w wz A precision x z)
    let φ := Grad.gradState (qs := Model.qs) (cat w H) b
    let Ψ : MState Model.qs := fun r => if r = pre then c • φ else 0
    p.Pure ∧ AndOK p φ ∧ Forward.CohOK p φ ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh φ = Grad.kick 33 target • φ ∧
      Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + m ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m • (c • (Grad.kick 33 target • φ))
        else 0

def DirectClaim (τ : ℚ) (w wz A precision : ℕ) : Prop :=
  let H := direct τ wz A
  let k := directAnds τ wz A
  let p := program w A H
  Realized τ wz A H ∧ Within (fun q => q < catStart w H + 64) p ∧
    p.tcost = 4 * k + 122 * (w + 1) ∧ p.numMeas = k + 30 * (w + 1) ∧
    Measured τ w wz A precision H (k + 30 * (w + 1))

def dimensions (r : Leaf.Rec) := (r.wx, r.wz, r.A, r.b)
def admissible (d : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (77 ≤ d.1 ∧ 0 < d.2.1 ∧ d.1 + 40 ≤ d.2.2.1 ∧ d.2.2.2 = 32)

end
end Shor.VE2.Native.GeneralLeaf
