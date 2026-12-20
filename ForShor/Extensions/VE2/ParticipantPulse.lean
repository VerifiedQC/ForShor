import ForShor.Extensions.VE2.ParticipantCausal
import ForShor.Extensions.VE2.NativePulse

/-! # W04 · participant pulse/replay simulation, schedule-general

Port of `NativePulse` from `R.Linked S` (fixed selected31) to
`R.LinkedOn S ws`.  Raw readout positions are the executed schedule's
`rawBits`; compact positions are `Run.pos` on the same schedule. -/

namespace Shor.VE2.Native.Participant.Pulse

open Shor.VE2.Native
open Shor.VE2.Native.Words
open Shor.VE2.Native.RunLayout
open Shor.VE2.Native.Participant.Tape

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}
  {ws : List ℕ} {i j : ℕ} {Ψ Φ : MState qs} {amp : Record → ℂ}

theorem live_succ_on (R : RunLayout) (i j : ℕ) :
    live R i (j + 1) = live R i j ++ [false] := by
  rw [live, live, List.replicate_add, List.append_assoc]
  rfl

theorem mask_succ_live (R : RunLayout) (i : ℕ) :
    live R i (R.sched.getD i 0) = mask R (i + 1) := by
  rw [mask_succ, tail_eq]
  rfl

theorem rotations_sim_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (q : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, d < min 25 (R.offset i + j))
    (hs : Sim 0 (live R i j) amp Ψ Φ) :
    Sim 0 (live R i j) amp ((rotBlock true R.slot q (R.offset i + j) ds).eval Ψ)
      ((rotBlock true (Run.pos S R.sched.length) q (R.offset i + j) ds).eval Φ) := by
  induction ds generalizing Ψ Φ with
  | nil => exact hs.ffLow_proj (fun _ => .id) (fun _ => .id) (fun _ _ => rfl)
  | cons d ds ih =>
    rw [rotBlock, rotBlock, eval_seq, eval_seq]
    apply ih (fun k hk => hd k (List.mem_cons_of_mem d hk))
    unfold conditional
    apply Sim.ffLow_proj hs
    intro x hx
    rw [zero_add] at hx
    have e := (live_word_on h hE hi hj (hd d List.mem_cons_self) x hx).2
    simp only [Words.control, e]

theorem bit_sim_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hs : Sim 0 (live R i j) amp Ψ Φ) (hn : FiberNorm 0 (live R i j) amp) :
    Sim 0 (live R i (j + 1)) (fun x => amp x.dropLast)
      ((pulseBit R.slot (Run.addr S i) (R.offset i) j).eval Ψ)
      ((pulseBit (Run.pos S R.sched.length) (Run.addr S i) (R.offset i) j).eval Φ) ∧
    FiberNorm 0 (live R i (j + 1)) (fun x => amp x.dropLast) := by
  let q := W1.Lookup.qAt (Run.addr S i) ((Run.addr S i).width - 1 - j)
  have rot := rotations_sim_on h hE hi hj q (List.range (min 25 (R.offset i + j))).reverse
    (fun _ hd => List.mem_range.mp (List.mem_reverse.mp hd)) hs
  have had := rot.map (qs.eval (Gate.H q)) (qs.eval (Gate.H q))
    (MGate.gate_eval_zero_state _) (MGate.gate_eval_zero_state _) (GateSemanticsCore.eval_smul _) (fun _ => rfl)
  have meas := had.measure (S i).L_adm q
  have e : ∀ ψ : MState qs, (MLowGateX.measureReset q).eval ψ = (MGateX.measureReset q).eval ψ := by
    intro ψ; funext x
    simp only [MLowGateX.eval, MGateX.eval, PhaseProductLowerer.measureResetBranchL_eq (S i).L_adm]
  rw [e] at meas
  rw [live_succ_on]
  exact ⟨meas, hn.measure⟩

theorem pulse_prefix_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hs : Sim 0 (back R i) amp Ψ Φ)
    (hn : FiberNorm 0 (back R i) amp) (n : ℕ) (hl : n ≤ R.sched.getD i 0) :
    ∃ a : Record → ℂ, Sim 0 (live R i n) a
      ((pulseWindow R.slot (Run.addr S i) (R.offset i) n).eval Ψ)
      ((pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (R.offset i) n).eval Φ) ∧
      FiberNorm 0 (live R i n) a := by
  induction n with
  | zero =>
    have e (ψ : MState qs) : (MGateX.unitary Gate.id).eval ψ = ψ :=
      funext fun r => GateSemanticsCore.eval_id (ψ r)
    simp only [pulseWindow, e, live, List.replicate_zero, List.append_nil]
    exact ⟨amp, hs, hn⟩
  | succ j ih =>
    obtain ⟨a, s, t⟩ := ih (by omega)
    rw [pulseWindow, pulseWindow, eval_seq, eval_seq]
    exact ⟨_, bit_sim_on h hE hi hl s t⟩

theorem replay_sim_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hs : Sim 0 (back R i) amp Ψ Φ)
    (hn : FiberNorm 0 (back R i) amp) :
    ∃ a : Record → ℂ, Sim 0 (mask R (i + 1)) a
      ((replay (R.window i).readout).eval Ψ)
      ((pulseWindow (Run.pos S R.sched.length) (Run.addr S i) (Run.offset S i)
        (Run.addr S i).width).eval Φ) ∧
      FiberNorm 0 (mask R (i + 1)) a := by
  have hw := Run.width_eq h.aligned hi
  have wa : (R.A (R.sched.getD i 0)).width = R.sched.getD i 0 := by
    rw [← h.aligned.addr_eq i hi, hw]
  have pat : live R i (R.sched.getD i 0) = mask R (i + 1) := mask_succ_live R i
  have step := pulse_prefix_on h hE hi hs hn (R.sched.getD i 0) le_rfl
  rw [pat] at step
  change ∃ a : Record → ℂ, Sim 0 (mask R (i + 1)) a
    ((replay (R.readoutP (R.sched.getD i 0) (R.offset i))).eval Ψ) _ ∧ _
  rw [native_readout (S i).L_adm _ _ _ wa, ← h.aligned.addr_eq i hi,
    Run.offset_eq h.aligned hi.le, hw]
  exact step

end Shor.VE2.Native.Participant.Pulse