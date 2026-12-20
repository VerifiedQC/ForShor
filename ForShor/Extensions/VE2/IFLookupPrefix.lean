import ForShor.Extensions.VE2.IFLookupSpectators
import ForShor.Extensions.VE2.M1Cut

/-! The comparison ancillas of the destination window are spectators of the entire
preceding measured pulse execution. No statement about an ideal catalyst is used. -/
set_option warningAsError true

namespace Shor.VE2.Native.IFLookup

open W1 RunLayout Words Forward Forward.Pulse M1

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i t : ℕ} {b : qs.Basis}

variable [GateSemanticsFacts qs]

theorem spectators_clean_on (h : R.PulseLink S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (hp : R.Prepared S qs b) :
    Z (spectators (S i)) ((R.window i).pre.toX.eval (incoming R b i)) := by
  intro t ht
  have w := h.link.window i hi
  have priv : t ∈ privateWires (S i) := by
    simp only [spectators, privateWires, List.mem_cons, List.mem_append] at ht ⊢
    tauto
  have mid : t ∉ middleBits R := fun hm => middle_off_on h hi hm (by
    simp only [spectators, protectedBits, List.mem_cons, List.mem_append] at ht ⊢
    tauto)
  have bank : t ∉ R.bank.qubits := by
    rw [w.bank]
    rcases List.mem_cons.mp ht with rfl | ha
    · exact (S i).fq_bank
    · exact fun hx => (S i).bank_anc hx ha
  let a : Away R t := ⟨middleBits R, mid, bank,
    fun hq => w.separate (List.mem_append_right _ hq) priv,
    fun hq => mid (by simp [middleBits, hq]), fun hq => mid (by simp [middleBits, hq]),
    fun hq => mid (by simp [middleBits, hq]),
    middle_within (R := { R with sched := sched31 }) h.geometry⟩
  have hz : RegEncoding.bit t b = false := by
    rcases List.mem_cons.mp ht with rfl | ha
    · exact (hp.valid i hi).2.2.1
    · exact (sf_toNat_eq_zero_iff _ b).mp (hp.valid i hi).1.2.2 _ ha
  rw [incoming_eq_on h.fixed]
  exact spectator_prefix_on h hi phases a hz

theorem at_erase_on (h : R.PulseLink S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i < R.sched.length) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) :=
  pairOfSpectators_on h hi phases hp (spectators_clean_on h hi phases hp)

/-- The reachable low-first guard and the two erase cuts use the same prefix. -/
theorem same_output_on (h : R.PulseLink S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) :
    aligned R b = R.nativePulses.eval (MState.init (qs.ket b)) := by
  have pair := at_erase_on h phases hp
  exact aligned_state_on h (fun j hj => (pair j hj).1) (fun j hj => (pair j hj).2)

theorem spectators_clean (h : R.Linked S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (hp : R.Prepared S qs b) :
    Z (spectators (S i)) ((R.window i).pre.toX.eval (incoming R b i)) :=
  spectators_clean_on h.pulseLink hi phases hp

theorem at_erase (h : R.Linked S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i < R.sched.length) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) :=
  at_erase_on h.pulseLink phases hp i hi

theorem matching_erase (h : R.Linked S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (hp : R.Prepared S qs b) :
    (lowWindow R i).pulseX.eval (incoming R b i) = (R.window i).pulseX.eval (incoming R b i) :=
  window_eq h hi (at_erase h phases hp i hi).1

/-- After matched erase and readout the entire branching states agree on virtual histories. -/
theorem same_output (h : R.Linked S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) :
    aligned R b = R.nativePulses.eval (MState.init (qs.ket b)) :=
  same_output_on h.pulseLink phases hp

end Shor.VE2.Native.IFLookup

#print axioms Shor.VE2.Native.IFLookup.spectators_clean
#print axioms Shor.VE2.Native.IFLookup.at_erase
#print axioms Shor.VE2.Native.IFLookup.matching_erase
#print axioms Shor.VE2.Native.IFLookup.same_output
