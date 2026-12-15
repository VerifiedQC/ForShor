/-
Provenance (VE-2 Q1/Q2b/Q3/T2, lane VE-Q1, D6–D8; by hand). IF source (read-only): the window `JointWindow`
(`variant_e_of_t_gate_levers…/lookup_share/joint_lookup.2026-10-11T081500.py`, FLOW JL:59–60, JL:87–115: ports
`window, data, carry, work, flag, angle, catalyst`; `angle5` and the junk words allocated in the window, freed after
the erase), the run (`rsa_full_construction…/coord/streamed_full.2026-10-08T211000.py`: the catalyst prepared once,
`H` then `ZPow(−2^{−i})` per bit, the exponent pool recycled, the selected31 schedule `14×27 + 143×26`), and the
semiclassical readout with cutoff 26 (NX:52–65, `ReadoutReset`; IF's cutoff 26 is distance ≤ 25 here, as in
`VE2/Cutoff`). The phase sites stay abstract (owner decision D4): their allocation and T are IF's selected-tree
data (VE-P10, VE-P17), a labelled model.
-/
import ForShor.Extensions.VE2.LoweredFixture
import ForShor.Extensions.VE2.LoweredPure
import ForShor.Extensions.VE2.LoweredDag

/-!
# The lowered VE-2 run (Q1) and its counts (Q2b, Q3, T2)

`RunLayout` fixes the physical registers of IF's run: the ports (data `n`, carry, work `m`, flag), the bank
(`2^k · 2n`; its first `n` qubits are the angle port `L1`, the next `n` are `angle5 = L5`, the rest the junk), the
catalyst (`B`), the exponent pool (`c_max`) and one shared helper pool `hp` (every native component leases a prefix).
Per window `i` it gives the joint table, the junk, the three abstract sites (D4), the record offsets of the U4
flag and the erase, and the record slot of every readout bit.

`RunLayout.window i` is IF's window as an `NWindow`:
`H(window, work); lookup; U1; F_M†; F_D; U2; F_D†; U3; U4 (measured reset); F_M; U5; erase; H(work)`, then the
readout round. `RunLayout.run` is catalyst preparation, the windows, and the cleanup.

**Claims** (`Prop`s, proved in `LoweredCounts`):
* `RunPeakClaim887` (Q3, D6): under IF's convention the lowered run peaks at **887,083**.
* `RunRealisesDagClaim` (Q2b): every window's components have IF's certified DAG summaries, node by node, and
  every window and the run have IF's certified summaries.
* `RunTClaim` (T2, D7): the lowered run's T count under IF's convention is **7,949,344,108**.
-/

open Shor Shor.W1 Shor.VE2.TreePeak

namespace Shor.VE2.Native

/-- IF's selected31 schedule: 14 windows of width 27, then 143 of width 26. -/
def sched31 : List ℕ := List.replicate 14 27 ++ List.replicate 143 26

/-- The physical layout of IF's run. -/
structure RunLayout where
  n : ℕ
  m : ℕ
  k : ℕ
  g : ℕ
  p : ℕ
  N : ℕ
  data : Reg
  carry : ℕ
  work : Reg
  flag : ℕ
  bank : Reg
  cat : Reg
  pool : Reg
  hp : Reg
  /-- Window widths. -/
  sched : List ℕ
  /-- Window `i`'s joint table and bank junk. -/
  T : ℕ → ℕ → ℕ
  /-- The abstract phase sites (D4). -/
  site1 : ℕ → LowGate
  site2 : ℕ → LowGate
  site5 : ℕ → LowGate
  /-- Record positions: window `i`'s U4 flag slot, its erase start, and readout bit `t`'s slot. -/
  oFlag : ℕ → ℕ
  oErase : ℕ → ℕ
  slot : ℕ → ℕ

namespace RunLayout

variable (R : RunLayout)

/-- `dc = data ‖ carry`, least significant first. -/
def dc : List ℕ := R.data.qubits ++ [R.carry]

/-- The angle port `L1` (first `n` bank qubits) and `angle5 = L5` (the next `n`). -/
def L1 : List ℕ := R.bank.qubits.take R.n
def L5 : List ℕ := (R.bank.qubits.drop R.n).take R.n

/-- The joint word width `2n`. -/
def W : ℕ := 2 * R.n

/-- The window register of a width-`c` window: the first `c` pool qubits; low `k` bits `Alo`, high bits `Ahi`. -/
def A (c : ℕ) : Reg := R.pool.take c
def Alo (c : ℕ) : Reg := (R.A c).take R.k
def Ahi (c : ℕ) : Reg := (R.A c).drop R.k

/-- The signed-U4 comparison width. -/
def wc : ℕ := u4Wc R.n R.m R.N R.g

/-- The retained ports and the catalyst (IF's 6,237), and the window live set (plus the pool). -/
def ports : Finset ℕ :=
  (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1 ++ R.cat.qubits).toFinset
def winLive : Finset ℕ := R.ports ∪ R.pool.qubits.toFinset

/-- The bank beyond the angle port (allocated by each window, IF's `2n·2^k − n`). -/
def bankRest : Finset ℕ := (R.bank.qubits.drop R.n).toFinset

/-- The interface of every native component: everything live in the window. -/
def iface : Finset ℕ := R.winLive ∪ R.bankRest

/-- The bank junk of window `i` (lane ve's `bankJunk`). -/
def B (i : ℕ) : ℕ → ℕ := bankJunk R.k R.W (R.T i)

/-! ### IF's phase-site data (D4, labelled model): VE-P10 / VE-P17 values -/

def siteS1 : Summary := ⟨6235, 6235, 364814⟩
def siteS2 : Summary := ⟨4188, 4188, 101074⟩
def siteS5 : Summary := ⟨6236, 6236, 364464⟩
def siteT1 : ℕ := 18381624
def siteT2 : ℕ := 2635376
def siteT5 : ℕ := 18382260

/-! ### The components of window `i` (width `c`) -/

/-- Lookup (`LazyBlockedLookup`): unary-iteration ancillas `hp[0, c−k−1)`. -/
def lookupP (i c : ℕ) : NProg := lookupN (R.Ahi c) (R.Alo c) R.bank (R.hp.take (c - R.k - 1)) R.W (R.T i)

/-- The QFT on wires `qs` (`GradientQFT(·, p, B)`), carries `hp[0, p−2)`. -/
def qftP (qs : List ℕ) : NProg := qftN qs R.p R.cat.qubits.reverse (R.hp.qubits.take (R.p - 2))

/-- The QFT wires (MSB first, lane ve's `workQ`, `dcQ`). -/
def workQ : List ℕ := R.work.qubits.reverse
def dcQ : List ℕ := R.dc.reverse

/-- U3 (`NativeU3`): helpers `hp[0, 2n+1)`. -/
def u3P : NProg := u3N R.n R.N R.dc R.flag (R.hp.qubits.take (2 * R.n + 1))

/-- U4 (`MeasuredU4Reset(SignedU4)`): accumulator `hp[0, wc)`, rhs pads `hp[wc, 2wc−n−1)`, helpers the next
`3wc − 1`. -/
def u4P (i : ℕ) : NProg :=
  u4MeasN R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
    ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1))
    ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1)) (R.oFlag i)

/-- Erase (`BlockedCoefficientErase`): one-hot wires `hp[0, 2^{u+1}−2)`, unary ancillas the next `c − u − 1`. -/
def eraseP (i c : ℕ) : NProg :=
  eraseN (R.A c) R.bank (R.hp.take (2 ^ (c / 2 + 1) - 2)) ((R.hp.drop (2 ^ (c / 2 + 1) - 2)).take (c - c / 2 - 1))
    (R.B i) (R.oErase i)

/-- The components of window `i`, in IF's order. -/
def comps (i c : ℕ) : List NComp :=
  [.native (R.lookupP i c) R.iface,
    .site (R.site1 i) (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset siteS1 siteT1,
    .native (NProg.adj (R.qftP R.workQ)) R.iface,
    .native (R.qftP R.dcQ) R.iface,
    .site (R.site2 i) (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset siteS2 siteT2,
    .native (NProg.adj (R.qftP R.dcQ)) R.iface,
    .native R.u3P R.iface,
    .native (R.u4P i) R.iface,
    .native (R.qftP R.workQ) R.iface,
    .site (R.site5 i) (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset siteS5 siteT5,
    .native (R.eraseP i c) R.iface]

/-- The readout round of a width-`c` window whose first bit has chain index `P`: bit `j` (window qubit
`A[c−1−j]`) gets one record-controlled rotation word per earlier bit at distance `d ≤ 25` (word `d + 1`), then `H`
and measurement. IF NX:55–64 visits retained outcomes oldest first, so exponents descend to 2. -/
def readoutP (c P : ℕ) : NProg :=
  (List.range c).flatMap fun j =>
    let q := Lookup.qAt (R.A c) (c - 1 - j)
    ((List.range (min 25 (P + j))).reverse.map fun d' =>
        NOp.ffrot (fun r => r.getD (R.slot (P + j - (d' + 1))) false) q (d' + 2) true) ++
      [NOp.h q, NOp.meas q]

/-- The chain index of window `i`'s first bit. -/
def offset (i : ℕ) : ℕ := (R.sched.take i).sum

/-- **Window `i`** of the lowered run. -/
def window (i : ℕ) : NWindow :=
  let c := R.sched.getD i 0
  { pre := ((R.A c).qubits ++ R.work.qubits).map NOp.h
    comps := R.comps i c
    post := R.work.qubits.map NOp.h
    readout := R.readoutP c (R.offset i)
    live := R.winLive
    bank := R.bankRest }

/-- IF's catalyst preparation: `H`, then the rotation word `B − i` (negative) on catalyst bit `i`. -/
def prepP : NProg :=
  (List.range R.cat.width).flatMap fun i =>
    [NOp.h (Lookup.qAt R.cat i), NOp.rot (Lookup.qAt R.cat i) (R.cat.width - i) true]

/-- **The lowered run.** -/
def run : NRun :=
  { prep := R.prepP
    windows := (List.range R.sched.length).map R.window
    unprep := NProg.adj R.prepP
    live := R.ports
    pool := R.pool.qubits.toFinset }

/-! ### Shape of IF's selected31 run -/

/-- The master list of the layout's qubits. -/
def allQubits : List ℕ :=
  R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++ R.pool.qubits ++
    R.hp.qubits

/-- **IF's selected31 shape** (D2): `n = 2048`, `m = 2106`, `k = 7`, `g = 14`, `p = 31`, `B = 33`, pool 27, bank
`2^k · 2n`, a helper pool of at least the largest native lease (16,395), the selected31 schedule, the fixture
modulus, and all qubits distinct. -/
structure Shape : Prop where
  n : R.n = 2048
  m : R.m = 2106
  k : R.k = 7
  g : R.g = 14
  p : R.p = 31
  N : R.N = ifN
  data : R.data.width = 2048
  work : R.work.width = 2106
  bank : R.bank.width = 2 ^ 7 * 4096
  cat : R.cat.width = 33
  pool : R.pool.width = 27
  hp : 16395 ≤ R.hp.width
  sched : R.sched = sched31
  nodup : R.allQubits.Nodup

end RunLayout

/-! ## Claims -/

/-- **Q3 (D6): the lowered run's allocation peak under IF's convention is 887,083.** -/
def RunPeakClaim887 : Prop :=
  ∀ R : RunLayout, R.Shape → R.run.summary = some ⟨6237, 6237, 887083⟩

/-- IF's window callee order (`windowNode`'s `comp` sequence): DAG indices of the components of a width-`c` window. -/
def ifWindowCallees (c : ℕ) : List ℕ :=
  [if c = 27 then 764 else 765, u1Root, 766, 766, u2Root, 766, 767, 768, 766, u5Root, if c = 27 then 769 else 770]

/-- **Q2b: the lowered run realises IF's certified allocation DAG**, node by node: each window component's
summary is the summary of the corresponding node of IF's DAG (`runDag`, VE-P10) in IF's window order, each window's
summary is that of IF's window node of its width, and the run's is IF's run root's. -/
def RunRealisesDagClaim : Prop :=
  ∀ R : RunLayout, R.Shape →
    (∀ i < R.sched.length,
      (R.window i).comps.map (some ∘ NComp.summ) = (ifWindowCallees (R.sched.getD i 0)).map (summary runDag) ∧
      (R.window i).summary = summary runDag (if R.sched.getD i 0 = 27 then 771 else 772)) ∧
    R.run.summary = summary runDag runRoot

/-- **T2 (D7): the lowered run's T count under IF's convention is IF's published 7,949,344,108**, and it is the T of
IF's certified T DAG (VE-P17). -/
def RunTClaim : Prop :=
  ∀ R : RunLayout, R.Shape →
    some R.run.tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧ R.run.tcount = 7949344108

end Shor.VE2.Native
