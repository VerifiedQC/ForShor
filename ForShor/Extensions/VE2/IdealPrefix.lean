import ForShor.Extensions.VE2.IdealAux
import ForShor.Extensions.VE2.IdealReadout
import ForShor.Extensions.VE2.CatalystBody

/-! V8 support on the actual ideal trajectory used by `BodyBound.of_round_blocks`.
All results up to and including `Linked.round_ready` need only `Linked` and
`Prepared`: no operator accuracy, approximation, or successful run hypothesis. -/
namespace Shor.VE2.Native.RunLayout
open Compose W1.Step

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics)
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  (b : qs.Basis) (i : ℕ)

noncomputable def idealPrefix : MState qs :=
  prefixState qs (Run.idealBody S R.sched.length) (MState.init (Grad.gradState R.cat b)) i

noncomputable def idealEntry : MState qs :=
  (MGateX.unitary (H_reg (Run.addr S i))).eval (R.idealPrefix S qs b i)

structure RoundReady : Prop where
  prefix_mass : HasSum (recordProb (R.idealPrefix S qs b i)) 1
  support : ∀ r : Record, r.length ≠ Run.flag S i → R.idealEntry S qs b i r = 0
  valid : ∀ r, R.idealEntry S qs b i r ∈ (S i).ValidSpan qs
  clean : ∀ r, CleanClosure (fun x => (S i).Valid qs x ∧ RegEncoding.toNat R.hp x = 0)
    (R.idealEntry S qs b i r)
  mass : HasSum (recordProb (R.idealEntry S qs b i)) 1
  pre_mass : HasSum (recordProb ((Run.pre S true i).eval (R.idealPrefix S qs b i))) 1

variable {R S qs b i}

theorem PulseLink.nonempty (h : R.PulseLink S) : 0 < R.sched.length := by
  by_contra hn
  have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hn)
  have total := h.fit.1
  simp [empty] at total

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem gradient_live (h : R.PulseLink S) (init : R.Prepared S qs b) :
    CleanClosure (R.IdealLive qs b []) (Grad.gradState R.cat b) := by
  have h0 := h.nonempty
  have hd : RegEncoding.toNat R.data b < R.N := by
    rw [(h.link.window 0 h0).data, (h.link.window 0 h0).modulus]
    exact (init.valid 0 h0).1.1.1.1
  unfold Grad.gradState
  refine Finset.sum_induction _ _ (fun _ _ ha hb => CleanClosure.add ha hb) .zero (fun k _ => ?_)
  refine .smul _ (.ket _ ⟨?_, fun q _ hc _ => RegEncoding.bit_writeNat_out _ _ _ _ hc⟩)
  have sep : R.data.qubits.Disjoint R.cat.qubits := h.geometry.cat_data.symm
  rw [W1.Lookup.toNat_writeNat_disjoint sep]
  exact hd

private theorem prefix_next (hi : i < R.sched.length) :
    R.idealPrefix S qs b (i + 1) = (Run.round S R.sched.length true i).eval (R.idealPrefix S qs b i) := by
  have hl : i < (Run.idealBody S R.sched.length).length := by simpa [Run.idealBody] using hi
  have he : (Run.idealBody S R.sched.length)[i] = Run.round S R.sched.length true i := by
    simp [Run.idealBody, Run.body]
  rw [idealPrefix, prefixState, List.take_succ_eq_append_getElem hl, he, Catalyst.run_append]
  rfl

theorem PulseLink.prefix_support (h : R.PulseLink S) (init : R.Prepared S qs b)
    (hi : i ≤ R.sched.length) :
    ∀ r, CleanClosure (R.IdealLive qs b []) (R.idealPrefix S qs b i r) := by
  induction i with
  | zero =>
    intro r
    rw [idealPrefix, sf_prefixState_zero]
    unfold MState.init
    split
    · exact gradient_live h init
    · exact .zero
  | succ i ih =>
    have hi' : i < R.sched.length := hi
    have sub := h.addr_sub hi'
    have live (x : qs.Basis) := h.live_valid (x := x) init hi' sub
    let ψ := R.idealPrefix S qs b i
    let χ := R.idealEntry S qs b i
    let μ := (MGateX.unitary (S i).w.idealWindow).eval χ
    have hc : ∀ r, CleanClosure (R.IdealLive qs b (S i).w.A.qubits) (μ r) := fun r =>
      h.ideal_live hi' (Shape.hadamard_live (R := {R with sched := sched31}) (A := (S i).w.A)
        h.geometry sub (ih (by omega) r))
    have hs : ∀ r : Record, r.length ≠ Run.flag S i → μ r = 0 := by
      intro r hr
      have e : ψ r = 0 := Run.prefix_support S true hi'.le (Grad.gradState R.cat b) r hr
      change qs.eval _ (qs.eval _ (ψ r)) = 0
      rw [e, QSemantics.eval_zero, QSemantics.eval_zero]
    have hf := auxFlag_clean (S i).w.flag (fun x hx => (live x hx).1.1.1.2.2.2.2) hs hc
    have hk := auxBank_clean (S i).bank (fun x hx => (live x hx).2.1)
      (eval_support (auxFlag (S i).w.flag) hs) hf
    rw [prefix_next hi']
    exact Shape.readout_live (R := {R with sched := sched31}) (A := (S i).w.A) h.geometry sub init.pool
      (Run.pos S R.sched.length) id (Run.offset S i) hk

theorem Linked.prefix_support (h : R.Linked S) (init : R.Prepared S qs b)
    (hi : i ≤ R.sched.length) :
    ∀ r, CleanClosure (R.IdealLive qs b []) (R.idealPrefix S qs b i r) :=
  h.pulseLink.prefix_support init hi

theorem Prepared.prefix_mass (init : R.Prepared S qs b) (i : ℕ) :
    HasSum (recordProb (R.idealPrefix S qs b i)) 1 := by
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hg := hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) h0
  rw [Catalyst.prep_init _ _ init.cat] at hg
  have iso := Run.body_isom (qs := qs) (M := R.sched.length) S true (fun j _ => idealX_isom (S j))
  exact sf_hasSum_runSteps qs ((Run.idealBody S R.sched.length).take i)
    (fun g hg => iso g (List.mem_of_mem_take hg)) hg

/-- Pool reuse, including the 27-to-26 transition and the final prefix. -/
theorem Linked.pool_reset (h : R.Linked S) (init : R.Prepared S qs b) (hi : i ≤ R.sched.length)
    (r : Record) : CleanClosure (fun x => RegEncoding.toNat R.pool x = 0)
      (R.idealPrefix S qs b i r) := by
  refine cc_mono (fun x hx => ?_) (h.prefix_support init hi r)
  refine (W1.Frame.toNat_congr _ ?_).trans init.pool
  exact fun q hq => hx.2 q (h.shape.pool_data hq) (h.shape.pool_cat hq) (by simp)

theorem PulseLink.round_ready (h : R.PulseLink S) (init : R.Prepared S qs b) (hi : i < R.sched.length) :
    R.RoundReady S qs b i := by
  have hp := init.prefix_mass i
  have hm := hasSum_recordProb_eval (.unitary (H_reg (Run.addr S i))) trivial hp
  have sub := h.addr_sub hi
  have clean : ∀ r, CleanClosure (fun x => (S i).Valid qs x ∧ RegEncoding.toNat R.hp x = 0)
      (R.idealEntry S qs b i r) := by
    intro r
    have live : CleanClosure (R.IdealLive qs b (S i).w.A.qubits) (R.idealEntry S qs b i r) :=
      Shape.hadamard_live (R := {R with sched := sched31}) (A := (S i).w.A)
        h.geometry sub (h.prefix_support init hi.le r)
    refine cc_mono (fun x hx => ⟨h.live_valid init hi sub hx, ?_⟩) live
    exact (IdealLive.hp (R := {R with sched := sched31}) (qs := qs) (b := b) (x := x)
      (T := (S i).w.A.qubits) hx h.geometry sub).trans init.hp
  refine ⟨hp, ?_, fun r => mem_span_of_cc (cc_mono (fun _ hx => hx.1) (clean r)), clean, hm,
    hasSum_recordProb_eval (S i).idealX (idealX_isom _) hm⟩
  exact eval_support (.unitary (H_reg (Run.addr S i)))
    (Run.prefix_support S true hi.le (Grad.gradState R.cat b))

theorem Linked.round_ready (h : R.Linked S) (init : R.Prepared S qs b) (hi : i < R.sched.length) :
    R.RoundReady S qs b i := h.pulseLink.round_ready init hi

theorem RoundReady.norm_one (h : R.RoundReady S qs b i) : mnorm qs (R.idealEntry S qs b i) = 1 := by
  have hm := h.mass.tsum_eq
  unfold recordProb at hm
  rw [mnorm, hm, Real.sqrt_one]

#print axioms Linked.prefix_support
#print axioms Prepared.prefix_mass
#print axioms Linked.pool_reset
#print axioms Linked.round_ready
#print axioms RoundReady.norm_one
end Shor.VE2.Native.RunLayout
