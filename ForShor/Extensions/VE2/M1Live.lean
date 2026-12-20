import ForShor.Extensions.VE2.M1LookupCut
import ForShor.Extensions.VE2.M1Projected

/-! Consume VE-and-clean's actual pulsed cuts on both junk conventions. -/
namespace Shor.VE2.Native.M1
open Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  [GateSemanticsFacts qs] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} {b : qs.Basis}

omit [GateSemanticsFacts qs] in
theorem before_low (R : RunLayout) (i : ℕ) (ψ : MState qs) :
    beforeErase (lowWindow R i) ψ = cutFrom R i
      ((lowLookup R i (R.sched.getD i 0)).toX.eval ((R.window i).pre.toX.eval ψ)) 10 := by
  let c := R.sched.getD i 0
  have e : (lowWindow R i).comps.take 10 = .native (lowLookup R i c) R.iface ::
      ((R.comps i c).drop 1).take 9 := rfl
  rw [beforeErase, e, List.foldl_cons]
  rfl

omit [GateSemanticsFacts qs] in
theorem before_ref (R : RunLayout) (i : ℕ) (ψ : MState qs) :
    beforeErase (R.window i) ψ = cutFrom R i
      ((R.lookupP i (R.sched.getD i 0)).toX.eval ((R.window i).pre.toX.eval ψ)) 10 := by
  let c := R.sched.getD i 0
  have e : (R.window i).comps.take 10 = .native (R.lookupP i c) R.iface ::
      ((R.comps i c).drop 1).take 9 := rfl
  rw [beforeErase, e, List.foldl_cons]
  rfl

omit [GateSemanticsFacts qs] in
private theorem flag_low (R : RunLayout) (i : ℕ) (ψ : MState qs) :
    flagExit R i ψ = flagOut R (cutFrom R i
      ((lowLookup R i (R.sched.getD i 0)).toX.eval ((R.window i).pre.toX.eval ψ)) 7) := by
  let c := R.sched.getD i 0
  have e : (lowWindow R i).comps.take 7 = .native (lowLookup R i c) R.iface ::
      ((R.comps i c).drop 1).take 6 := rfl
  dsimp only [flagExit]
  rw [e, List.foldl_cons]
  rfl

/-- Neither length nor the guard lease requires an exact prepared gradient.
The post-lookup predicates constrain no bank value. -/
theorem live_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i)) :
    Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (lowWindow R i) (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (R.window i) (incoming R b i)) ∧
    Z (idle R) (beforeErase (R.window i) (incoming R b i)) := by
  obtain ⟨ll, zl⟩ := lowLookup_exit_on h hi hl hz
  have low := cuts_on h hi d ll zl
  obtain ⟨_, length, _, inverse, skipped⟩ := u4_return h.geometry i low.u4Len low.u4
  obtain ⟨pl, pz⟩ := prelude_on h.fixed i hl hz
  have w := h.link.window i hi
  have table : ∀ v, R.T i v < 2 ^ R.W := by
    rw [w.table, w.word]
    exact fun v => (S i).w.Tj_ASize v
  have zr := select_keep_width h.geometry i (R.sched.getD i 0) (h.width hi) table pl pz
  have ref := cuts_on h hi d (len_prog pl (R.lookupP i (R.sched.getD i 0))) zr
  rw [flag_low, before_low, before_ref]
  exact ⟨⟨length, fun x _ _ => inverse x, fun x _ _ => skipped x⟩,
    low.eraseLen, ref.eraseLen, ref.erase⟩

theorem live (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i)) :
    Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (lowWindow R i) (incoming R b i)) ∧
    Len (R.oErase i) (beforeErase (R.window i) (incoming R b i)) ∧
    Z (idle R) (beforeErase (R.window i) (incoming R b i)) :=
  live_on h.pulseLink hi d hl hz

/-- A single common prefix and only the bank-sensitive obligations. -/
theorem live_pair_on (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i))
    (tag : ∀ x : Record, x.length = R.oErase i →
      beforeErase (lowWindow R i) (incoming R b i) x = qs.eval (PhysicalErase.retag (S i) (lowBank R i))
        (beforeErase (R.window i) (incoming R b i) x))
    (clean : ∀ x, CleanClosure (fun z => (S i).sf_P qs z ∧
      RegEncoding.toNat (R.eOh (R.sched.getD i 0)) z = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) z = 0) (beforeErase (R.window i) (incoming R b i) x)) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) := by
  obtain ⟨guard, physical, reference, _⟩ := live_on h hi d hl hz
  exact ⟨⟨physical, reference, tag, clean⟩, guard⟩

theorem live_pair (h : R.Linked S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (hl : Len (R.rawStart i) (incoming R b i)) (hz : Z (ready R) (incoming R b i))
    (tag : ∀ x : Record, x.length = R.oErase i →
      beforeErase (lowWindow R i) (incoming R b i) x = qs.eval (PhysicalErase.retag (S i) (lowBank R i))
        (beforeErase (R.window i) (incoming R b i) x))
    (clean : ∀ x, CleanClosure (fun z => (S i).sf_P qs z ∧
      RegEncoding.toNat (R.eOh (R.sched.getD i 0)) z = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) z = 0) (beforeErase (R.window i) (incoming R b i) x)) :
    AtErase R S qs b i ∧ Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)) :=
  live_pair_on h.pulseLink hi d hl hz tag clean

end Shor.VE2.Native.M1
