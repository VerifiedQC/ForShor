import ForShor.Extensions.VE2.ParticipantRunSim
import ForShor.Extensions.VE2.ScratchReadout

/-! # W04 · shared-scratch transition on the executed schedule

`LinkedOn` forms of `Linked.pool_free`, `Linked.pulse_preserves` and
`SharedScratch.readout_next`, plus the `PulseWindowsOn.of_shared` constructor.
The generic boundary-preservation helpers are reproduced here because the
baseline versions are private to `ScratchReadout`. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words W1.Frame GradQFT
open Shor.VE2.Native.Participant.Tape
open Shor.VE2.Native.Participant.Pulse

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i q : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

theorem LinkedOn.pool_free (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {q : ℕ} (hq : q ∈ R.pool.qubits) :
    q ∉ R.cat.qubits ∧ q ∉ R.scratchWires S i := by
  have n := List.nodup_append.mp hw.nodup
  have p := (List.nodup_append.mp n.1).2.2
  have off : q ∉ privateWires (S i) := (h.window i hi).separate (List.mem_append_right _ hq)
  refine ⟨fun hc => p _ (List.mem_append_right _ hc) _ hq rfl, ?_⟩
  intro hm
  simp only [scratchWires, List.mem_append, List.mem_singleton] at hm
  rcases hm with ((hh | hb) | hf) | ha
  · exact n.2.2 _ (List.mem_append_right _ hq) _ hh rfl
  · exact p _ (by simp [hb]) _ hq rfl
  · exact p q (by simp [hf]) _ hq rfl
  · simp only [privateWires, auxScratch, List.mem_cons, List.mem_append] at ha off
    tauto

private theorem prep_frame (B : Reg) (hq : q ∉ B.qubits) :
    sf_IsoFrag (Grad.prepGrad B) ∧ q ∉ fragWires (Grad.prepGrad B) := by
  have aux (j : ℕ) (hj : j ≤ B.width) : sf_IsoFrag (Grad.sf_pre B j) ∧
      q ∉ fragWires (Grad.sf_pre B j) := by
    induction j with
    | zero => exact ⟨.id, List.not_mem_nil⟩
    | succ j ih =>
      obtain ⟨hf, hn⟩ := ih (by omega)
      have ne : q ≠ W1.Lookup.qAt B j := fun e => hq (e.symm ▸ W1.Lookup.qAt_mem B hj)
      rw [Grad.sf_pre_succ]
      exact ⟨.seq hf (.seq (.h _) (.phase _ _)), by simp [Grad.sf_step, fragWires, hn, ne]⟩
  exact aux B.width le_rfl

variable {φ : qs.State}

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem one_wire (hc : q ∉ R.cat.qubits) (hs : q ∉ R.scratchWires S i) :
    ∀ x y : qs.Basis, Agree [q] x y →
      (RegEncoding.toNat R.cat x = 0 ∧ R.Scratch qs S i x ↔
        RegEncoding.toNat R.cat y = 0 ∧ R.Scratch qs S i y) := by
  intro x y a
  have e := toNat_congr R.cat (b := y) (b' := x) fun p hp =>
    a p (fun h => hc (List.mem_singleton.mp h ▸ hp))
  rw [e, scratch_iff, scratch_iff]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => by
    rw [a p (fun h => hs (List.mem_singleton.mp h ▸ hp))]

private theorem primitives (hc : q ∉ R.cat.qubits) (hs : q ∉ R.scratchWires S i)
    (hφ : R.Boundary qs S i φ) :
    R.Boundary qs S i (qs.eval (Gate.H q) φ) ∧ R.Boundary qs S i (qs.eval (Gate.X q) φ) ∧
    (∀ θ, R.Boundary qs S i (LowerGateClass.evalL (LowGate.Phase q θ) φ)) ∧
    ∀ z, R.Boundary qs S i (measureResetBranch q z φ) := by
  obtain ⟨χ, hx, rfl⟩ := hφ
  obtain ⟨frag, notin⟩ := prep_frame R.cat hc
  have comm := fragOff (qs := qs) _ frag q notin
  have a := one_wire (qs := qs) hc hs
  refine ⟨⟨qs.eval (Gate.H q) χ, W1.Low.cc_gate a (Gate.H q) rfl (fun _ h => h) hx, (comm χ).2.2⟩,
    ⟨qs.eval (Gate.X q) χ, W1.Low.cc_gate a (Gate.X q) rfl (fun _ h => h) hx, (comm χ).2.1⟩, ?_, ?_⟩
  · intro θ
    refine ⟨LowerGateClass.evalL (LowGate.Phase q θ) χ, W1.Low.cc_phase q θ hx, ?_⟩
    rw [W1.WindowEq.evalL_Phase_split, W1.WindowEq.evalL_Phase_split (φ := χ),
      LowerGateClass.evalL_add, LowerGateClass.evalL_smul, (comm χ).1 0, (comm χ).1 1]
  · intro z
    refine ⟨measureResetBranch q z χ, W1.Low.cc_measureResetBranch a (by simp) z hx, ?_⟩
    unfold measureResetBranch
    split <;> rw [(comm χ).1]
    exact (comm _).2.1

private theorem word (hc : q ∉ R.cat.qubits) (hs : q ∉ R.scratchWires S i)
    (k : ℕ) (hφ : R.Boundary qs S i φ) :
    R.Boundary qs S i (LowerGateClass.evalL (actualWord q k) φ) := by
  unfold actualWord
  split
  · exact (primitives hc hs hφ).2.2.1 _
  · induction (entry k).pulses.toList generalizing φ with
    | nil => rw [List.foldr_nil, LowerGateClass.evalL_id]; exact hφ
    | cons c cs ih =>
      rw [List.foldr_cons, LowerGateClass.evalL_seq]
      apply ih
      change R.Boundary qs S i (LowerGateClass.evalL (match c with
        | 'h' => LowGate.H q
        | 'x' => LowGate.X q
        | 's' => LowGate.Phase q (1 / 2)
        | 't' => LowGate.Phase q (1 / 4)
        | 'z' => LowGate.Phase q 1
        | _ => LowGate.id) φ)
      obtain ⟨a, b, d, _⟩ := primitives hc hs hφ
      split
      · rw [LowerGateClass.evalL_H]; exact a
      · rw [LowerGateClass.evalL_X]; exact b
      · exact d _
      · exact d _
      · exact d _
      · rw [LowerGateClass.evalL_id]; exact hφ

private theorem rotations (hc : q ∉ R.cat.qubits) (hs : q ∉ R.scratchWires S i)
    (slot : ℕ → ℕ) (t : ℕ) (ds : List ℕ) (Φ : MState qs)
    (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∀ y, R.Boundary qs S i ((rotBlock true slot q t ds).eval Φ y) := by
  induction ds generalizing Φ with
  | nil => simpa only [rotBlock, MGateX.eval, LowerGateClass.evalL_id] using hb
  | cons d ds ih =>
    rw [rotBlock, eval_seq]
    apply ih
    intro y
    simp only [conditional, MGateX.eval, ite_true]
    split
    · exact word hc hs _ (hb y)
    · rw [LowerGateClass.evalL_id]; exact hb y

theorem LinkedOn.pulse_preserves (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (slot : ℕ → ℕ) (p : ℕ) (Φ : MState qs)
    (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∀ y, R.Boundary qs S i ((pulseWindow slot (Run.addr S i) p (Run.addr S i).width).eval Φ y) := by
  let A := Run.addr S i
  have aux (n : ℕ) (hn : n ≤ A.width) : ∀ y,
      R.Boundary qs S i ((pulseWindow slot A p n).eval Φ y) := by
    induction n with
    | zero => simpa only [pulseWindow, MGateX.eval, QSemantics.eval_id] using hb
    | succ n ih =>
      let q := W1.Lookup.qAt A (A.width - 1 - n)
      have hm : q ∈ R.pool.qubits := by
        have e : q ∈ (S i).w.A.qubits := W1.Lookup.qAt_mem A (by omega)
        rw [← (h.window i hi).addr] at e
        exact List.mem_of_mem_take e
      obtain ⟨hc, hs⟩ := LinkedOn.pool_free hw h hi hm
      have hr := rotations hc hs slot (p + n) (List.range (min 25 (p + n))).reverse _ (ih (by omega))
      intro y
      rw [pulseWindow, eval_seq, pulseBit]
      simp only [MGateX.eval]
      split
      · exact Boundary.zero R S i
      · exact (primitives hc hs (primitives hc hs (hr _)).1).2.2.2 _
  exact aux A.width le_rfl

theorem SharedScratch.readout_next_on (shared : R.SharedScratch S) (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (i : ℕ) (hi : i + 1 < R.sched.length) (Φ : MState qs)
    (hb : ∀ y, R.Boundary qs S i (Φ y)) :
    ∀ y, R.Boundary qs S (i + 1) ((pulseWindow (Run.pos S R.sched.length) (Run.addr S i)
      (Run.offset S i) (Run.addr S i).width).eval Φ y) :=
  fun y => shared.boundary_next i hi _ (LinkedOn.pulse_preserves hw h (by omega) _ _ Φ hb y)

/-- Q1 supplies only its window witnesses; layout supplies the transition. -/
theorem PulseWindowsOn.of_shared (hw : R.FixedHardware) (hl : R.LinkedOn S ws)
    (shared : R.SharedScratch S)
    (windows : ∀ i < R.sched.length, ∃ H : WinHyp (qs := qs) R i (S i) 0 (mask R i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i) :
    R.PulseWindowsOn S qs :=
  ⟨windows, fun i hi Φ hb => shared.readout_next_on hw hl i hi Φ hb⟩

end Shor.VE2.Native.RunLayout