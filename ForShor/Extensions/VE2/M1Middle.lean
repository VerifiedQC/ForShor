import ForShor.Extensions.VE2.M1TagOps
import ForShor.Extensions.VE2.LoweredHelperFrame
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.ParticipantPulseLink

set_option warningAsError true

namespace Shor.VE2.Native.M1
open W1 RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

def middleBits (R : RunLayout) := R.dc ++ R.work.qubits ++ [R.flag] ++ R.cat.qubits ++ R.hp.qubits

theorem middle_off_on (h : R.PulseLink S) (hi : i < R.sched.length) :
    (middleBits R).Disjoint (protectedBits (S i)) := by
  intro q hq ht
  have w := h.link.window i hi
  have out : ¬ (S i).w.own q := by
    simp only [protectedBits, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | (hb | ha) | hc
    · exact (S i).fq_own
    · exact (S i).bank_own _ hb
    · exact (S i).w.A_not_own ha
    · exact (S i).w.anc_not_own hc
  have aux : q ∉ R.cat.qubits ++ R.hp.qubits := by
    intro hx
    apply LinkedOn.separation h.fixed h.link hi hx
    simp only [protectedBits, privateWires, compactWires, List.mem_cons, List.mem_append] at ht ⊢
    tauto
  rw [middleBits, List.append_assoc _ R.cat.qubits, w.dc, w.work, w.flag] at hq
  rcases List.mem_append.mp hq with hm | hm
  · simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (a | a) | a
    · exact out (.inl ((S i).w.dataGrow_owned a))
    · exact out (.inr (.inl ((S i).w.work_owned a)))
    · exact out (.inr (.inr (.inr a)))
  · exact aux hm

theorem middle_off (h : R.Linked S) (hi : i < R.sched.length) :
    (middleBits R).Disjoint (protectedBits (S i)) := middle_off_on h.pulseLink hi

theorem middle_within (hs : R.Shape) (i : ℕ) :
    (∀ l, l = R.workQ ∨ l = R.dcQ → Within (· ∈ middleBits R) (R.qftP l)) ∧
    Within (· ∈ middleBits R) R.u3P ∧ Within (· ∈ middleBits R) (R.u4P i) := by
  have hp := len_hp hs
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    refine within_qftN _ _ _ _ (by rw [hs.p]; decide) (by rw [List.length_reverse, len_cat hs, hs.p]; decide)
      (by rw [List.length_take, hs.p]; omega) ?_ ?_ ?_
    · intro q hq
      rcases hl with rfl | rfl <;> simp [middleBits, List.mem_reverse.mp hq]
    · intro q hq; simp [middleBits, List.mem_reverse.mp hq]
    · intro q hq; simp [middleBits, List.mem_of_mem_take hq]
  · have e := (support_u3N R.n R.N R.dc R.flag (R.hp.qubits.take (2 * R.n + 1))
      (by rw [len_dc hs, hs.n]) (by rw [List.length_take, hs.n]; omega)
      (by
        rw [hs.N, hs.n]
        have step (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
        exact lt_of_lt_of_le ifN_bits.2 (step 2048))
      (by rw [hs.n]; decide)).1
    intro o ho q hq
    have a := e (mem_support.mpr ⟨o, ho, hq⟩)
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton] at a
    rcases a with (a | a) | a
    · simp [middleBits, a]
    · simp [middleBits, a]
    · simp [middleBits, List.mem_of_mem_take a]
  · have hw := wc_eq hs
    have e := (support_u4MeasN R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
      ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1)) ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1))
      (R.oFlag i) (by rw [len_dc hs, hs.n]) (by rw [len_work hs, hs.m]) (by rw [← wc, hw]; decide)
      (by rw [List.length_take, ← wc, hw]; omega)
      (by rw [List.length_take, List.length_drop, ← wc, hw, hs.n]; omega)
      (by rw [List.length_take, List.length_drop, hw, hs.n, hs.g]; omega)
      (by rw [List.length_take, List.length_drop, ← wc, hw, hs.n]; omega)
      (by intro r hr; rw [← wc, hw]; rw [hs.n, hs.m, hs.N, hs.g] at hr; exact u4Rows_fixture r hr)).1
    intro o ho q hq
    have a := e (mem_support.mpr ⟨o, ho, hq⟩)
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton] at a
    rcases a with ((a | a) | a) | ((a | a) | a)
    · simp [middleBits, a]
    · simp [middleBits, a]
    · simp [middleBits, a]
    · simp [middleBits, List.mem_of_mem_take a]
    · simp [middleBits, List.mem_of_mem_drop (List.mem_of_mem_take a)]
    · simp [middleBits, List.mem_of_mem_drop (List.mem_of_mem_take a)]

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

noncomputable def middle (R : RunLayout) (i : ℕ) (φ : MState qs) :=
  (((R.comps i (R.sched.getD i 0)).drop 1).take 9).foldl (fun χ c => c.toX.eval χ) φ

/-- The exact nine components, including both branches of the measured U4. -/
theorem transport_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {B : ℕ → ℕ} (m : Mask (S i) B) {u v : MState qs} (start : Tags (S i) B u v) :
    Tags (S i) B (middle R i u) (middle R i v) := by
  obtain ⟨qft, u3, u4⟩ := middle_within h.geometry i
  have step {p : NProg} (hp : Within (· ∈ middleBits R) p) {a b : MState qs} (e : Tags (S i) B a b) :=
    e.prog m p (within_mono (fun _ hq => middle_off_on h hi hq) hp)
  have site {g : LowGate} (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) {a b : MState qs} (e : Tags (S i) B a b) :
      Tags (S i) B ((MLowGateX.unitary g).eval a) ((MLowGateX.unitary g).eval b) := fun x => (e x).site m d hg
  have w := qft R.workQ (.inl rfl)
  have c := qft R.dcQ (.inr rfl)
  have z1 := site (g := R.site1 i) (by simp) start
  have z4 := site (g := R.site2 i) (by simp) (step c (step (within_adj w) z1))
  have z7 := step u4 (step u3 (step (within_adj c) z4))
  exact site (g := R.site5 i) (by simp) (step w z7)

theorem transport (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {B : ℕ → ℕ} (m : Mask (S i) B) {u v : MState qs} (start : Tags (S i) B u v) :
    Tags (S i) B (middle R i u) (middle R i v) :=
  transport_on h.pulseLink hi d m start

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.transport
