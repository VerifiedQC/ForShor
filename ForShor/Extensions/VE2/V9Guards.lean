/-
Handoff (lane ve, uncommitted): source guards for the V9 headline. They are theorems about the actual definitions,
so any closure built on the base-2 seed or the newest-first feedback order fails to elaborate.
- **H1 (oldest first).** `readoutP` (LoweredWindow), `rotations` (WordReadout) and `pulseBit` (WordFeedback) all
  visit `oldestFirst t`. `ifOrder t` is the computable (record slot, word) list; it equals `build/ve2t_checks/
  IF_ORDERS.json` `readout_by_global_bit` for all 4096 bits (sha256 9f55be1c241e6a39…, compared by
  `checks/if_orders_cmp.py`). Three bits are pinned here literally.
- **C1 (base 51).** `fixture.a = 51`, and the last window's first multiplier is 51 (the review's `lastPower` probe,
  inverted).
-/
import ForShor.Extensions.VE2.LoweredFixture
import ForShor.Extensions.VE2.LoweredLang
import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.LoweredWindow
import ForShor.Extensions.VE2.LayoutSeed
import ForShor.Extensions.VE2.WordReadout
import ForShor.Extensions.VE2.WordFeedback

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Words

/-- Oldest-first distances at global readout index `t`: `d = min 25 t − 1, …, 0`. -/
def oldestFirst (t : ℕ) : List ℕ := (List.range (min 25 t)).reverse

/-- IF's order at global bit `t`: (prior record index, word index), oldest record first. -/
def ifOrder (t : ℕ) : List (ℕ × ℕ) := (oldestFirst t).map fun d => (t - (d + 1), d + 2)

theorem ifOrder_3 : ifOrder 3 = [(0, 4), (1, 3), (2, 2)] := by decide
theorem ifOrder_26 : (ifOrder 26).head? = some (1, 26) ∧ (ifOrder 26).getLast? = some (25, 2) := by decide
theorem ifOrder_4095 : (ifOrder 4095).head? = some (4070, 26) ∧ (ifOrder 4095).getLast? = some (4094, 2) ∧
    (ifOrder 4095).length = 25 := by decide

/-- `rotations` is IF's order, word by word. -/
theorem rotations_ifOrder (slot : ℕ → ℕ) (q t : ℕ) :
    rotations slot q t = (ifOrder t).map fun sk => NOp.ffrot (fun r => r.getD (slot sk.1) false) q sk.2 true := by
  simp only [rotations, ifOrder, oldestFirst, List.map_map]
  rfl

/-- `pulseBit` feeds `rotBlock` the oldest-first distance list. -/
theorem pulseBit_oldestFirst (slot : ℕ → ℕ) (A : Reg) (P j : ℕ) :
    pulseBit slot A P j =
      .seq (rotBlock true slot (Lookup.qAt A (A.width - 1 - j)) (P + j) (oldestFirst (P + j)))
        (.seq (.unitary (Gate.H (Lookup.qAt A (A.width - 1 - j))))
          (.measureReset (Lookup.qAt A (A.width - 1 - j)))) := rfl

end Shor.VE2.Native.Words

namespace Shor.VE2.Native.RunLayout

/-- The lowered readout round uses `rotations` at every bit, so it follows IF's order. -/
theorem readoutP_ifOrder (R : RunLayout) (c P : ℕ) :
    R.readoutP c P = (List.range c).flatMap fun j =>
      Words.rotations R.slot (Lookup.qAt (R.A c) (c - 1 - j)) (P + j) ++
        [NOp.h (Lookup.qAt (R.A c) (c - 1 - j)), NOp.meas (Lookup.qAt (R.A c) (c - 1 - j))] := rfl

end Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.LayoutNV

/-- The admitted base. -/
theorem guard_base : fixture.a = 51 ∧ fixture.N = ifN := ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
/-- Every linked fixture layout's last window starts with multiplier 51 (the inverse of the review's `lastPower`). -/
theorem guard_lastPower {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} (h : R.ForInstance S fixture) :
    (S 156).w.k 0 = 51 := by
  have hi : 156 < R.sched.length := by rw [h.linked.shape.sched]; decide +kernel
  have hj : 0 < R.sched.getD 156 0 := by rw [h.linked.shape.sched]; decide +kernel
  rw [h.powers 156 hi 0 hj, RunLayout.offset, h.linked.shape.sched]
  decide +kernel

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.Words.rotations_ifOrder' depends on axioms: [propext] -/
#guard_msgs in #print axioms Shor.VE2.Native.Words.rotations_ifOrder

/-- info: 'Shor.VE2.Native.LayoutNV.guard_lastPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.guard_lastPower
