import ForShor.Extensions.VE2.LoweredLowFrame
import ForShor.Extensions.VE2.LoweredHelperFrame

/-! Exact Q1 compact-branch frames for `WinHyp.p3,p4,p6,p9`. No constraints
on the active data, carry, work, or address values. -/
namespace Shor.VE2.Native.RunLayout
open GradFrame GradQFT LowerGateClass

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {g : LowGate}

def pgSteps (s : Setup η) : List LowGate :=
  [.adj (pgQFT s.workQ s.p), pgQFT s.dcQ s.p, .adj (pgQFT s.dcQ s.p), pgQFT s.workQ s.p]

/-- Protect the address too: the loaded bank is correlated with it. -/
def pgBits (R : RunLayout) (s : Setup η) : List ℕ :=
  R.hp.qubits ++ R.bank.qubits ++ [R.flag] ++ s.w.anc.qubits ++ [s.fq] ++
    s.acc.qubits ++ s.pad.qubits ++ s.car.qubits ++ s.w.A.qubits

theorem Linked.pg_operands (h : R.Linked S) (hi : i < R.sched.length) :
    R.workQ = (S i).workQ ∧ R.dcQ = (S i).dcQ := by
  have w := h.window i hi
  unfold workQ dcQ
  rw [w.work, w.dc]
  exact ⟨rfl, rfl⟩

theorem Linked.pg_disjoint (h : R.Linked S) (hi : i < R.sched.length) :
    (R.cat.qubits ++ R.pgBits (S i)).Disjoint ((S i).workQ ++ (S i).dcQ) := by
  intro q hq hw
  have w := h.window i hi
  have own : (S i).w.own q := by
    rcases List.mem_append.mp hw with hm | hm
    · exact .inr (.inl ((S i).w.work_owned (List.mem_reverse.mp hm)))
    · exact .inl ((S i).w.dataGrow_owned (List.mem_reverse.mp hm))
  obtain ⟨u⟩ := w.signed
  rw [pgBits, w.bank, w.flag] at hq
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hc | ((((((((hp | hb) | hf) | ha) | hq) | hx) | hy) | hz) | he)
  · exact h.not_own hi (List.mem_append_left _ hc) own
  · exact h.not_own hi (List.mem_append_right _ hp) own
  · exact (S i).bank_own q hb own
  · subst q
    rcases List.mem_append.mp hw with hm | hm
    · exact (S i).w.flag_not_work ((S i).w.work_owned (List.mem_reverse.mp hm))
    · exact (S i).w.flag_not_data ((S i).w.dataGrow_owned (List.mem_reverse.mp hm))
  · exact (S i).w.anc_not_own ha own
  · subst q; exact (S i).fq_own own
  · exact (u.ws_out _ (by simp [hx])).1 own
  · exact (u.ws_out _ (by simp [hy])).1 own
  · exact (u.ws_out _ (by simp [hz])).1 own
  · exact (S i).w.A_not_own he own

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- Q1's clean scratch with arbitrary bank function. Use `(S i).B` while
loaded, or `fun _ => 0` at a boundary. -/
def pgScratch (R : RunLayout) (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    (bankValue : ℕ → ℕ) (b : qs.Basis) : Prop :=
  RegEncoding.toNat R.hp b = 0 ∧ RegEncoding.toNat R.bank b = bankValue (RegEncoding.toNat s.w.A b) ∧
    RegEncoding.bit R.flag b = false ∧ RegEncoding.toNat s.w.anc b = 0 ∧
    RegEncoding.bit s.fq b = false ∧ s.U4Clean qs b

theorem pgScratch_reads (R : RunLayout) (s : Setup η) (bankValue : ℕ → ℕ) :
    Reads (R.pgBits s) (R.pgScratch s qs bankValue) := by
  intro b c eq hb
  have same (r : Reg) (hr : r.qubits ⊆ R.pgBits s) :
      RegEncoding.toNat r c = RegEncoding.toNat r b :=
    W1.Frame.toNat_congr r fun q hq => eq q (hr hq)
  unfold pgScratch Setup.U4Clean at hb ⊢
  rw [same R.hp (by intro q hq; simp [pgBits, hq]), same R.bank (by intro q hq; simp [pgBits, hq]),
    same s.w.A (by intro q hq; simp [pgBits, hq]), eq R.flag (by simp [pgBits]),
    same s.w.anc (by intro q hq; simp [pgBits, hq]), eq s.fq (by simp [pgBits]),
    same s.acc (by intro q hq; simp [pgBits, hq]), same s.pad (by intro q hq; simp [pgBits, hq]),
    same s.car (by intro q hq; simp [pgBits, hq])]
  exact hb

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {Q : qs.Basis → Prop} {ψ : qs.State}

theorem Linked.pg_off (h : R.Linked S) (hi : i < R.sched.length) (hg : g ∈ pgSteps (S i)) :
    Compose.SiteOff qs g (R.cat.qubits ++ R.pgBits (S i)) := by
  have disj := h.pg_disjoint hi
  have work := GradFrame.pg_off (qs := qs) (ws := (S i).workQ) (T := R.cat.qubits ++ R.pgBits (S i))
    (fun _ hq hm => disj hq (List.mem_append_left _ hm)) (S i).p
  have dc := GradFrame.pg_off (qs := qs) (ws := (S i).dcQ) (T := R.cat.qubits ++ R.pgBits (S i))
    (fun _ hq hm => disj hq (List.mem_append_right _ hm)) (S i).p
  simp only [pgSteps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact work.2
  · exact dc.1
  · exact dc.2
  · exact work.1

theorem Linked.pg_comm (h : R.Linked S) (hi : i < R.sched.length) (hg : g ∈ pgSteps (S i)) (χ : qs.State) :
    evalL g (evalL (Grad.prepGrad R.cat) χ) = evalL (Grad.prepGrad R.cat) (evalL g χ) :=
  low_comm (fun q hq => h.pg_off hi hg q (List.mem_append_left _ hq)) χ

theorem Linked.pg_step (h : R.Linked S) (hi : i < R.sched.length) (hg : g ∈ pgSteps (S i))
    (reads : Reads (R.pgBits (S i)) Q)
    (hc : CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b) ψ) :
    CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b) (evalL g ψ) ∧
    evalL g (evalL (Grad.prepGrad R.cat) ψ) = evalL (Grad.prepGrad R.cat) (evalL g ψ) :=
  low_step (h.pg_off hi hg) reads hc

theorem Linked.pg_prepared (h : R.Linked S) (hi : i < R.sched.length) (hg : g ∈ pgSteps (S i))
    {bankValue : ℕ → ℕ} (hc : GradFrame.Prepared R.cat (R.pgScratch (S i) qs bankValue) ψ) :
    GradFrame.Prepared R.cat (R.pgScratch (S i) qs bankValue) (evalL g ψ) :=
  hc.low (h.pg_off hi hg) (pgScratch_reads R (S i) bankValue)

end Shor.VE2.Native.RunLayout
