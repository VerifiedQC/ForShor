import ForShor.Extensions.VE2.ParticipantPeak
import ForShor.Extensions.VE2.LoweredSlots

/-! Schedule selection on the native source model. The registers and phase-site
interfaces come from the fixed hardware. Table entries and record slots are rebuilt. -/

namespace Shor.VE2.Native.Participant

/-- Base 51, one modular squaring per exponent bit. -/
def bitPower : ℕ → ℕ
  | 0 => 51 % ifN
  | j + 1 => (bitPower j) ^ 2 % ifN

theorem bitPower_eq (j : ℕ) : bitPower j = 51 ^ (2 ^ j) % ifN := by
  induction j with
  | zero => simp [bitPower]
  | succ j ih => rw [bitPower, ih, ← Nat.pow_mod, pow_succ 2 j, pow_mul]

/-- Address bit zero is the low bit of the current slice, not the number of bits already read. -/
def multiplier (ws : List ℕ) (i v : ℕ) : ℕ :=
  (∏ j ∈ (Finset.range (ws.getD i 0)).filter (fun j => v.testBit j),
    bitPower ((ws.drop (i + 1)).sum + j)) % ifN

/-- Joint word in the native register convention: step 1 low, step 5 high. -/
noncomputable def table (ws : List ℕ) (i : ℕ) : ℕ → ℕ :=
  W1.Lookup.jointTable 2048 (fun v => (multiplier ws i v + ifN - 1) % ifN)
    (fun v => step5Constant (multiplier ws i v) ifN)

noncomputable def select (R : RunLayout) (ws : List ℕ) : RunLayout :=
  ({ R with sched := ws, T := table ws } : RunLayout).routed

theorem bitPower_at (R : RunLayout) (ws : List ℕ) (i : ℕ) (hi : i < ws.length) (j : ℕ) :
    bitPower ((ws.drop (i + 1)).sum + j) =
      51 ^ (2 ^ (ws.sum - (select R ws).offset i - ws.getD i 0 + j)) % ifN := by
  have h := (select R ws).provider_suffix i hi
  change ws.sum - (select R ws).offset i - ws.getD i 0 = (ws.drop (i + 1)).sum at h
  rw [h, bitPower_eq]

/-- The physical registers are independent of table contents and classical record indices. -/
private theorem reroute_hardware (R : RunLayout) (h : R.FixedHardware) (ws : List ℕ)
    (t : ℕ → ℕ → ℕ) (flag erase bit : ℕ → ℕ) :
    ({ R with sched := ws, T := t, oFlag := flag, oErase := erase, slot := bit } : RunLayout).FixedHardware :=
  ⟨h.n, h.m, h.k, h.g, h.p, h.N, h.data, h.work, h.bank, h.cat, h.pool, h.hp, rfl, h.nodup⟩

theorem hardware (R : RunLayout) (h : R.FixedHardware) (ws : List ℕ) :
    (select R ws).FixedHardware := by
  let B : RunLayout := { R with sched := ws, T := table ws }
  exact reroute_hardware R h ws (table ws) B.rawFlag B.rawErase B.routeBit

/-- Resources and native feedback positions refer to the same selected run. This does
not assert correctness of the installed phase gates or of a physical decoder. -/
theorem resources (R : RunLayout) (hw : R.FixedHardware) (ws : List ℕ) (fits : FitsWindows ws) :
    let selected := select R ws
    selected.sched = ws ∧ selected.T = table ws ∧ selected.Slots ∧
      selected.run.tcount = scheduleT ws ∧ selected.run.summary = some ⟨6237, 6237, 887083⟩ := by
  have h := hardware R hw ws
  exact ⟨rfl, rfl, RunLayout.routed_slots _, RunLayout.schedule_tcount _ h fits,
    RunLayout.schedule_peak _ h fits⟩

end Shor.VE2.Native.Participant
