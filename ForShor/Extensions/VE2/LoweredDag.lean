/-
Provenance (VE-2 Q1/Q2b/T1, lane VE-Q1, D6–D8; by hand). The allocation convention is VE-P10's `TreePeak` (IF's
leased-frame allocator, `ROOT_REVIEW.json` "all local imported helpers leased clean"); the T convention is VE-P17's
`TCount`. Here both are read off the **lowered circuit** instead of IF's data.
-/
import ForShor.Extensions.VE2.LoweredLang
import ForShor.Extensions.VE2.TreePeakData
import ForShor.Extensions.VE2.TCountData

/-!
# The lowered circuit's allocation and T structure (Q2b, T1)

A lowered VE-2 window is IF's component sequence (FLOW, JL:59–60)
`lookup, U1, F_M†, F_D, U2, F_D†, U3, U4, F_M, U5, erase`, framed by `prepare_work`/`unprepare_work` (Clifford, no
helpers) and followed by its readout round. A component is

* `native p iface`: an IF-native program `p` (`LoweredLang`); its **helpers** are the qubits it touches outside the
  interface `iface` (the qubits live in the window), and its **T** is `NProg.tcost p`; or
* `site g inp s t`: an abstract phase site `g` (owner decision D4) with input qubits `inp`; its allocation summary
  `s` and T count `t` are those of IF's selected source tree (a labelled model, D4).

**Allocation semantics (IF's convention).** A native component is a leaf `(0, 0, helpers)`, called with a frame of
its helpers; a site is called with a frame of its inputs plus `s.peak − s.nin` helpers. A window allocates the
bank beyond the angle port, runs its components in order (each: allocate the helpers, call), releases the bank;
`windowSummary` is TreePeak's `bodySummary` of that trace. The run allocates the exponent pool, calls every window
with a frame of everything live, and releases the pool.

**T semantics.** A window's T is the sum of its components' T; the run's T is the windows' T plus every readout
round's and the catalyst preparation and cleanup.

Q2b/T2 (`LoweredWindow`) prove that these, for the lowered selected31 circuit, are IF's certified DAGs read
node by node, hence peak 887,083 and T 7,949,344,108.
-/

open Shor Shor.VE2.TreePeak

namespace Shor.VE2.Native

/-- A window component. -/
inductive NComp : Type
  | native (p : NProg) (iface : Finset ℕ)
  | site (g : LowGate) (inp : Finset ℕ) (s : Summary) (t : ℕ)

namespace NComp

/-- The component's allocation summary under IF's convention. -/
def summ : NComp → Summary
  | .native p iface => ⟨0, 0, p.helpers iface⟩
  | .site _ _ s _ => s

/-- The frame's input count. -/
def ins : NComp → ℕ
  | .native _ _ => 0
  | .site _ inp _ _ => inp.card

/-- The frame's helper count. -/
def hlp : NComp → ℕ
  | .native p iface => p.helpers iface
  | .site _ _ s _ => s.peak - s.nin

/-- T under IF's convention. -/
def tcost : NComp → ℕ
  | .native p _ => p.tcost
  | .site _ _ _ t => t

/-- The component as a lowered circuit (the site is its abstract gate, D4). -/
def toX : NComp → MLowGateX
  | .native p _ => p.toX
  | .site g _ _ _ => .unitary g

end NComp

/-- One lowered window. -/
structure NWindow where
  /-- `prepare_work` (Hadamards on work). -/
  pre : NProg
  /-- The components, in IF's order. -/
  comps : List NComp
  /-- `unprepare_work`. -/
  post : NProg
  /-- The window's readout round (Hadamards, measurements, feed-forward rotation words). -/
  readout : NProg
  /-- The qubits live at window entry (retained ports, catalyst, exponent pool). -/
  live : Finset ℕ
  /-- The bank qubits allocated by the window (beyond the angle port). -/
  bank : Finset ℕ

namespace NWindow

/-- The window body as a lowered circuit. -/
def bodyX (w : NWindow) : MLowGateX :=
  .seq w.pre.toX (.seq ((w.comps.map NComp.toX).foldr MLowGateX.seq (.unitary LowGate.id)) w.post.toX)

/-- The whole window (body then readout) as a lowered circuit. -/
def toX (w : NWindow) : MLowGateX := .seq w.bodyX w.readout.toX

/-- The allocation trace of the components: helpers, then the call with its frame. -/
def compItems : ℕ → List NComp → List It
  | _, [] => []
  | k, c :: cs => [.one (.alloc c.hlp), .one (.call k (c.ins + c.hlp))] ++ compItems (k + 1) cs

/-- The window's allocation trace: bank, components, release. -/
def items (w : NWindow) : List It :=
  [.one (.alloc w.bank.card)] ++ compItems 0 w.comps ++ [.one (.release w.bank.card)]

/-- **The window's allocation summary under IF's convention.** -/
def summary (w : NWindow) : Option Summary :=
  bodySummary (w.comps.map NComp.summ) w.live.card w.live.card w.items

/-- The window body's T (the components; `pre`/`post` included, they are Clifford). -/
def bodyT (w : NWindow) : ℕ := w.pre.tcost + (w.comps.map NComp.tcost).sum + w.post.tcost

end NWindow

/-- The lowered run: catalyst preparation, the windows, catalyst cleanup. -/
structure NRun where
  prep : NProg
  windows : List NWindow
  unprep : NProg
  /-- Run-level live qubits (retained ports and catalyst) and the exponent pool. -/
  live : Finset ℕ
  pool : Finset ℕ

namespace NRun

/-- The run as a lowered circuit. -/
def toX (R : NRun) : MLowGateX :=
  .seq R.prep.toX (.seq ((R.windows.map NWindow.toX).foldr MLowGateX.seq (.unitary LowGate.id)) R.unprep.toX)

/-- The run's allocation trace: the pool, every window called with a frame of everything live, release. -/
def items (R : NRun) : List It :=
  [.one (.alloc R.pool.card)] ++
    ((List.range R.windows.length).map fun i => .one (.call i (R.live.card + R.pool.card))) ++
    [.one (.release R.pool.card)]

/-- **The run's allocation summary under IF's convention** (`none` if a window's trace is ill-formed). -/
def summary (R : NRun) : Option Summary :=
  match (R.windows.map NWindow.summary).allSome with
  | some ws => bodySummary ws R.live.card R.live.card R.items
  | none => none

/-- **The run's T under IF's convention.** -/
def tcount (R : NRun) : ℕ :=
  R.prep.tcost + (R.windows.map fun w => w.bodyT + w.readout.tcost).sum + R.unprep.tcost

end NRun

end Shor.VE2.Native
