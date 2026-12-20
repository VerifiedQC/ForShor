import ForShor.Extensions.VE2.PulsePrefix
import ForShor.Extensions.VE2.M1Execution

namespace Shor.VE2.Native.M1

open Forward.Pulse RunLayout Words W1.Lookup

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {b : qs.Basis}

/-- Identify the *input* states, before taking any step or dropping any
records. Only the physical data X is commuted past actual synthesis. -/
theorem entry_eq_on (hw : R.FixedHardware) (b : qs.Basis) : entry R b = Forward.Pulse.init R (qs := qs) b := by
  have hs : ({ R with sched := sched31 } : RunLayout).Shape := hw
  have off : qAt R.data 0 ∉ (substitutePrep R.run.prep).lowFootprint := fun h =>
    Finset.disjoint_left.mp (external_ports hs).2.2.1 (lsb_external hs)
      (R.prepFoot (LowGate.lowFootprint_subset_ownedFoot _ h))
  have comm := Shor.Readout.lowGate_commX (qs := qs) _ off
  funext r
  by_cases hr : r = []
  · simp only [entry, Forward.Pulse.init, dataX, NOp.toX, MLowGateX.eval, MState.init, hr, ↓reduceIte]
    rw [← comm, evalL_X_flip, flipB_flipB]
  · simp [entry,Forward.Pulse.init,dataX,NOp.toX,MLowGateX.eval,MState.init,hr]

theorem entry_eq (hs : R.Shape) (b : qs.Basis) : entry R b = Forward.Pulse.init R (qs := qs) b :=
  entry_eq_on (R := R) (by unfold FixedHardware; rw [← hs.sched]; exact hs) b

theorem incoming_eq_on (hw : R.FixedHardware) (b : qs.Basis) (i : ℕ) :
    incoming R b i = prefixState R (Forward.Pulse.init R (qs := qs) b) i := by
  rw [incoming, entry_eq_on hw]; rfl

/-- Exact bridge to the common M1 entrance at all raw prefixes. -/
theorem incoming_eq (hs : R.Shape) (b : qs.Basis) (i : ℕ) :
    incoming R b i = prefixState R (Forward.Pulse.init R (qs := qs) b) i := by
  rw [incoming,entry_eq hs]; rfl

variable [GateSemanticsFacts qs]

theorem incoming_clean_on (h : R.PulseLink S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i ≤ R.sched.length) :
    Len (R.rawStart i) (incoming R b i) ∧ Z (ready R) (incoming R b i) := by
  rw [incoming_eq_on h.fixed]
  obtain ⟨hl,hz⟩ := initial_on h.fixed hp
  exact entrance_on h phases hl hz i hi

/-- Supply `hl` and `hz` of `M1.live`, including at the right endpoint. -/
theorem incoming_clean (h : R.Linked S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i ≤ R.sched.length) :
    Len (R.rawStart i) (incoming R b i) ∧ Z (ready R) (incoming R b i) :=
  incoming_clean_on h.pulseLink phases hp i hi

/-- Consumer using the literal reference `beforeErase` and the same raw
entrance. The tag transport and the `sf_P` part are separate obligations. -/
theorem reference_cuts (h : R.Linked S) (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (hp : R.Prepared S qs b) (i : ℕ) (hi : i < R.sched.length) :
    Len (R.oErase i) (beforeErase (R.window i) (incoming R b i)) ∧
      Z (idle R) (beforeErase (R.window i) (incoming R b i)) := by
  obtain ⟨hl,hz⟩ := incoming_clean h phases hp i hi.le
  obtain ⟨pl,pz⟩ := prelude h.shape i hl hz
  have w := h.window i hi
  have ht : ∀ v, R.T i v < 2 ^ R.W := by
    rw [w.table,w.word]; exact fun v => (S i).w.Tj_ASize v
  have zero := select_keep h.shape i _ (Forward.Pulse.width h.shape hi) ht pl pz
  have cut := cuts h hi (phases i hi) (len_prog pl _) zero
  let c := R.sched.getD i 0
  have e : (R.window i).comps.take 10 = .native (R.lookupP i c) R.iface ::
      ((R.comps i c).drop 1).take 9 := rfl
  rw [beforeErase, e, List.foldl_cons]
  exact ⟨cut.eraseLen, cut.erase⟩

end Shor.VE2.Native.M1

#check @Shor.VE2.Native.M1.incoming_clean
#print axioms Shor.VE2.Native.M1.incoming_clean
#print axioms Shor.VE2.Native.M1.reference_cuts
