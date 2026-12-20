import ForShor.Extensions.VE2.M1Middle
import ForShor.Extensions.VE2.M1Live
import ForShor.Extensions.VE2.IFLookupLive
import ForShor.Extensions.VE2.M1Entrance

set_option warningAsError true

namespace Shor.VE2.Native.M1
open Forward Forward.Pulse RunLayout

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {b : qs.Basis}

omit [LowerGateClass qs] [GateSemanticsFacts qs] in
/-- Intersect a correlated loaded span with simultaneous helper zeros. -/
theorem jointWith {P : qs.Basis → Prop} {φ : qs.State} (hc : CleanClosure P φ) (l : List ℕ)
    (hz : ∀ t ∈ l, ZeroAt t φ) :
    CleanClosure (fun b => P b ∧ ∀ t ∈ l, RegEncoding.bit t b = false) φ := by
  induction l with
  | nil => exact W1.Step.cc_mono (fun _ hb => ⟨hb, by simp⟩) hc
  | cons t l ih =>
    have ht := hz t List.mem_cons_self
    have fix : MeasureClass.measProj (qubitReg t) 0 φ = φ := by
      clear hz hc ih
      unfold ZeroAt at ht
      induction ht with
      | zero => exact map_zero _
      | ket x hx => simp [Readout.measProj_qubitReg_ket, hx]
      | add _ _ a b => rw [map_add, a, b]
      | smul _ _ a => rw [map_smul, a]
    have htail := ih (fun _ hx => hz _ (List.mem_cons_of_mem _ hx))
    rw [← fix]
    refine W1.Step.cc_map (MeasureClass.measProj (qs := qs) (qubitReg t) 0).toLinearMap (fun x hx => ?_) htail
    change CleanClosure _ (MeasureClass.measProj (qubitReg t) 0 (qs.ket x))
    rw [Readout.measProj_qubitReg_ket]
    cases he : RegEncoding.bit t x
    · exact .ket _ ⟨hx.1, List.forall_mem_cons.mpr ⟨he, hx.2⟩⟩
    · exact CleanClosure.zero

set_option maxHeartbeats 1600000 in
theorem tagAtErase_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {ψ : MState qs} (hs : Len (R.rawStart i) ((R.window i).pre.toX.eval ψ))
    (hc : ∀ x, CleanClosure (IFLookup.Entry qs (S i) R.hp) ((R.window i).pre.toX.eval ψ x)) :
    Tags (S i) (lowBank R i) (beforeErase (lowWindow R i) ψ) (beforeErase (R.window i) ψ) := by
  obtain ⟨_, _, tag, clean⟩ := IFLookup.live_on h hi _ _ hs hc
  have m : Mask (S i) (lowBank R i) := by
    refine ⟨lowBank_fits_on h hi, fun v => ?_⟩
    rw [← (h.link.window i hi).word, ← (h.link.window i hi).junk]
    exact lowBank_angle_on h hi v
  let c := R.sched.getD i 0
  let φ := (R.window i).pre.toX.eval ψ
  have start : Tags (S i) (lowBank R i) ((lowLookup R i c).toX.eval φ) ((R.lookupP i c).toX.eval φ) :=
    fun x => ⟨cc_mono (fun _ hx => hx.1) (clean x), tag x⟩
  let rest := ((R.comps i c).drop 1).take 9
  rw [beforeErase, beforeErase,
    show (lowWindow R i).comps.take 10 = NComp.native (lowLookup R i c) R.iface :: rest from rfl,
    show (R.window i).comps.take 10 = NComp.native (R.lookupP i c) R.iface :: rest from rfl,
    List.foldl_cons, List.foldl_cons]
  exact transport_on h hi d m start

theorem tagAtErase (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {ψ : MState qs} (hs : Len (R.rawStart i) ((R.window i).pre.toX.eval ψ))
    (hc : ∀ x, CleanClosure (IFLookup.Entry qs (S i) R.hp) ((R.window i).pre.toX.eval ψ x)) :
    Tags (S i) (lowBank R i) (beforeErase (lowWindow R i) ψ) (beforeErase (R.window i) ψ) :=
  tagAtErase_on h.pulseLink hi d hs hc

def spectators (s : Setup η) := s.fq :: s.w.anc.qubits

set_option maxHeartbeats 1600000 in
/-- All bank-sensitive obligations, given only the two virtual comparison registers
untouched at the prelude. Neither the flag value nor the catalyst is constrained. -/
theorem pairOfSpectators_on (h : R.PulseLink S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (hp : R.Prepared S qs b)
    (sp : Z (spectators (S i)) ((R.window i).pre.toX.eval (incoming R b i))) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) := by
  obtain ⟨hl, hz⟩ := incoming_clean_on h phases hp i hi.le
  obtain ⟨pl, pz⟩ := prelude_on h.fixed i hl hz
  have entry : ∀ x, CleanClosure (IFLookup.Entry qs (S i) R.hp)
      ((R.window i).pre.toX.eval (incoming R b i) x) := by
    intro x
    refine cc_mono (fun z hz => ?_) (jointWith (pz.span x) (spectators (S i)) (fun _ ht => sp _ ht x))
    rw [IFLookup.Entry, ← (h.link.window i hi).bank]
    exact ⟨(sf_toNat_eq_zero_iff _ _).mpr (fun q hq => hz.1 q (List.mem_append_right _ hq)),
      (sf_toNat_eq_zero_iff _ _).mpr (fun q hq => hz.1 q (List.mem_append_left _ (List.mem_cons_of_mem _ hq))),
      (sf_toNat_eq_zero_iff _ _).mpr (fun q hq => hz.2 q (List.mem_cons_of_mem _ hq)), hz.2 _ List.mem_cons_self⟩
  have t := tagAtErase_on h hi (phases i hi) pl entry
  have z := (live_on h hi (phases i hi) hl hz).2.2.2
  refine live_pair_on h hi (phases i hi) hl hz (fun x _ => (t x).2) ?_
  intro x
  refine cc_mono (fun y hy => ?_) (jointWith (t x).1 R.hp.qubits (fun _ ht => hp_of_idle z _ ht x))
  exact ⟨hy.1, (sf_toNat_eq_zero_iff _ _).mpr (fun _ hq => hy.2 _ (List.mem_of_mem_take hq)),
    (sf_toNat_eq_zero_iff _ _).mpr (fun _ hq => hy.2 _ (List.mem_of_mem_drop (List.mem_of_mem_take hq)))⟩

theorem pairOfSpectators (h : R.Linked S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (hp : R.Prepared S qs b)
    (sp : Z (spectators (S i)) ((R.window i).pre.toX.eval (incoming R b i))) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) :=
  pairOfSpectators_on h.pulseLink hi phases hp sp

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.tagAtErase
#print axioms Shor.VE2.Native.M1.pairOfSpectators
