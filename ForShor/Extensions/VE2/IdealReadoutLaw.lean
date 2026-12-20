/- VE-2 compact ideal record law. Each insertion is at the actual prefix
length. No assumptions about the measured aux amplitudes or the output law. -/
import ForShor.Extensions.VE2.IdealPrefix
import ForShor.Extensions.VE2.IdealInsertion
import ForShor.Extensions.VE2.IdealCatalyst
import ForShor.Extensions.VE2.IdealTail

namespace Shor.VE2.Run

open Compose Native W1.Step

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {qs : QSemantics}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {b : qs.Basis} {n : ℕ}

/-- `n` leading compact ideal windows, then the same ideal arithmetic and
readouts without any new auxiliary blocks. One preparation and one inverse. -/
noncomputable def retained (R : RunLayout) (S : ℕ → Setup η) (b : qs.Basis) (n : ℕ) : MState qs :=
  (Catalyst.step (LowGate.adj (Grad.prepGrad R.cat))).eval
    ((bareTail S R.sched.length n).eval (R.idealPrefix S qs b n))

theorem retained_mass (init : R.Prepared S qs b) (n : ℕ) :
    HasSum (recordProb (retained R S b n)) 1 := by
  rw [retained, Catalyst.cleanup_records (Catalyst.prep_isom R.cat)]
  exact bareTail_mass S _ _ (init.prefix_mass n)

theorem retained_full (init : R.Prepared S qs b) :
    retained R S b R.sched.length = (idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b)) := by
  have ht : ((idealBody S R.sched.length).take R.sched.length) = idealBody S R.sched.length :=
    List.take_of_length_le (by simp [idealBody])
  rw [retained, bareTail, eval_chain, List.drop_of_length_le (by simp), List.map_nil, runSteps,
    RunLayout.idealPrefix, prefixState, ht, eval_idealRunX, Catalyst.lifetime, runSteps,
    Catalyst.prep_init _ _ init.cat]

theorem retained_zero_on (h : R.PulseLink S) (init : R.Prepared S qs b) :
    retained R S b 0 = (W1.windowReadout (addr S) (idealG S) R.sched.length).eval (MState.init (qs.ket b)) := by
  have h0 := h.nonempty
  have hx : RegEncoding.toNat R.data b < R.N := by
    rw [(h.link.window 0 h0).data, (h.link.window 0 h0).modulus]
    exact (init.valid 0 h0).1.1.1.1
  rw [retained, RunLayout.idealPrefix, sf_prefixState_zero, bareTail_zero]
  have sep : R.data.qubits.Disjoint R.cat.qubits := h.geometry.cat_data.symm
  apply bare_cleanup S _ b init.cat hx sep
  intro i hi
  exact ⟨(h.link.window i hi).data.symm, (h.link.window i hi).modulus.symm,
    fun _ hq => h.geometry.pool_cat (h.addr_sub hi hq)⟩

theorem retained_zero (h : R.Linked S) (init : R.Prepared S qs b) :
    retained R S b 0 = (W1.windowReadout (addr S) (idealG S) R.sched.length).eval (MState.init (qs.ket b)) :=
  retained_zero_on h.pulseLink init

/-- `Linked.prefix_support` keeps the data bounded and every wire outside
data, catalyst and active address fixed. Thus after the ideal multiplication
both the flag and the full bank are still clean, on every branch. -/
theorem ideal_pre_emb_on (h : R.PulseLink S) (init : R.Prepared S qs b) (hn : n < R.sched.length) :
    let ψ := R.idealPrefix S qs b n
    Emb (flag S n) (1 + (bank S n).width) (auxAmp (1 + (bank S n).width))
      ((pre S true n).eval ψ) ((barePre S n).eval ψ) := by
  let μ := (barePre S n).eval (R.idealPrefix S qs b n)
  have sub := h.addr_sub hn
  have hc (r : Record) : CleanClosure (R.IdealLive qs b (S n).w.A.qubits) (μ r) :=
    h.ideal_live hn (RunLayout.Shape.hadamard_live (R := {R with sched := sched31}) (A := (S n).w.A)
      h.geometry sub (h.prefix_support init hn.le r))
  have hs (r : Record) (hr : r.length ≠ flag S n) : μ r = 0 := by
    have he : R.idealPrefix S qs b n r = 0 := prefix_support S true hn.le (Grad.gradState R.cat b) r hr
    change qs.eval _ (qs.eval _ (R.idealPrefix S qs b n r)) = 0
    rw [he, QSemantics.eval_zero, QSemantics.eval_zero]
  exact insert_aux (S n).w.flag (bank S n) hs
    (fun r => W1.Step.cc_mono (fun _ hx => (h.live_valid init hn sub hx).1.1.1.2.2.2.2) (hc r))
    (fun r => W1.Step.cc_mono (fun _ hx => (h.live_valid init hn sub hx).2.1) (hc r))

theorem ideal_pre_emb (h : R.Linked S) (init : R.Prepared S qs b) (hn : n < R.sched.length) :
    let ψ := R.idealPrefix S qs b n
    Emb (flag S n) (1 + (bank S n).width) (auxAmp (1 + (bank S n).width))
      ((pre S true n).eval ψ) ((barePre S n).eval ψ) := ideal_pre_emb_on h.pulseLink init hn

/-- The entire final branching state, including cleanup, embeds its predecessor. -/
theorem retained_emb_on (h : R.PulseLink S) (init : R.Prepared S qs b) (hn : n < R.sched.length) :
    Emb (flag S n) (1 + (bank S n).width) (auxAmp (1 + (bank S n).width))
      (retained R S b (n + 1)) (retained R S b n) := by
  have next : R.idealPrefix S qs b (n + 1) = (round S R.sched.length true n).eval (R.idealPrefix S qs b n) := by
    have hl : n < (idealBody S R.sched.length).length := by simpa [idealBody] using hn
    have he : (idealBody S R.sched.length)[n] = round S R.sched.length true n := by simp [idealBody, body]
    rw [RunLayout.idealPrefix, prefixState, List.take_succ_eq_append_getElem hl, he, Catalyst.run_append]
    rfl
  unfold retained
  rw [next]
  exact bareTail_emb S hn _ (ideal_pre_emb_on h init hn)

theorem retained_emb (h : R.Linked S) (init : R.Prepared S qs b) (hn : n < R.sched.length) :
    Emb (flag S n) (1 + (bank S n).width) (auxAmp (1 + (bank S n).width))
      (retained R S b (n + 1)) (retained R S b n) := retained_emb_on h.pulseLink init hn

/-- Compact ideal projected law equals the W1 law for the *same* setup
addresses and ideal multipliers, including the W1 record length guard. -/
theorem idealRunX_scLaw_on (h : R.PulseLink S) (init : R.Prepared S qs b) :
    logicalLaw S R.sched.length ((idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) =
      W1.scLaw qs (addr S) (idealG S) R.sched.length b := by
  rw [← retained_full init]
  exact logicalLaw_eq_scLaw_of_emb S R.sched.length (idealG S) b (retained R S b)
    (fun i => auxAmp (1 + (bank S i).width)) (retained_zero_on h init)
    (fun _ hi => retained_emb_on h init hi) (fun _ _ => auxAmp_normalized _)
    (fun i _ => (retained_mass init i).summable)

theorem idealRunX_scLaw (h : R.Linked S) (init : R.Prepared S qs b) :
    logicalLaw S R.sched.length ((idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) =
      W1.scLaw qs (addr S) (idealG S) R.sched.length b := idealRunX_scLaw_on h.pulseLink init

/-- Selected31. Also discharge the ideal unit-mass premise of `run_event_e`. -/
theorem idealRunX_scLaw_e (h : R.Linked S) (init : R.Prepared S qs b) :
    let v := (idealRunX S 157 R.cat).eval (MState.init (qs.ket b))
    offset S 157 = 4096 ∧ HasSum (recordProb v) 1 ∧
      logicalLaw S 157 v = W1.scLaw qs (addr S) (idealG S) 157 b := by
  have hm : R.sched.length = 157 := by simp [h.shape.sched, sched31]
  rw [← hm]
  refine ⟨h.length_eq, ?_, idealRunX_scLaw h init⟩
  rw [← retained_full init]
  exact retained_mass init _

end Shor.VE2.Run

/-- info: 'Shor.VE2.Run.retained_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.retained_emb

/-- info: 'Shor.VE2.Run.idealRunX_scLaw_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.idealRunX_scLaw_e
