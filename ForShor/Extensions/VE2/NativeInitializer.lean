/- VE-independent M1. IF streamed_full.2026-10-08T211000.py:46–63:
allocate a clean catalyst, prepare it, allocate the pool, X the last data bit,
run the windows, then unprepare and retain the catalyst. Allocation in the
fixed-wire model means fresh zero wires plus the corresponding live-set trace. -/
import ForShor.Extensions.VE2.NativeCatalystInputs
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.ParticipantPulseLink

namespace Shor.VE2.Native.RunLayout

open W1.Lookup Words TreePeak

variable (R : RunLayout)

/-- IF's left signature: angle is the first `n` wires of bank word zero. -/
def externalPorts : Finset ℕ := (R.data.qubits ++ [R.carry] ++ R.work.qubits ++ [R.flag] ++ R.L1).toFinset

/-- IF `db[-1]` is the least significant wire, index zero in ForShor. -/
def dataX : NOp := .x (qAt R.data 0)

/-- Source order, with the same readout pulse list and terminal inverse as `nativePulses`. -/
def sourcePulses : MLowGateX :=
  let g := substitutePrep R.run.prep
  .seq (.unitary g) (.seq R.dataX.toX (.seq R.run.pulseBody (.unitary (LowGate.adj g))))

/-- The counted inner call already includes the pool lease and both boundary words.
The externally allocated catalyst is retained as a right-only output. -/
def externalSummary : Option Summary :=
  R.run.summary.bind fun inner => bodySummary [inner] R.externalPorts.card R.ports.card
    [.one (.alloc R.cat.width), .one (.call 0 R.ports.card)]

variable {R} {η : ℝ} {S : ℕ → Setup η}

theorem external_ports (hs : R.Shape) :
    R.externalPorts.card = 6204 ∧ R.cat.width = 33 ∧
    _root_.Disjoint R.externalPorts R.cat.qubits.toFinset ∧ R.externalPorts ∪ R.cat.qubits.toFinset = R.ports ∧
    R.ports.card = 6237 := by
  have hn := (R.ports_list_sub.nodup (nodup_main hs)).sublist (List.sublist_append_left _ _)
  have hd : _root_.Disjoint R.externalPorts R.cat.qubits.toFinset := by
    rw [Finset.disjoint_left]
    exact fun _ hx hy => List.disjoint_of_nodup_append hn (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have he : R.externalPorts ∪ R.cat.qubits.toFinset = R.ports := by
    simp only [externalPorts, ports, List.toFinset_append]
  refine ⟨?_, hs.cat, hd, he, card_ports hs⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [he, card_ports hs, card_toFinset_of_nodup R.cat.nodup, len_cat hs] at hc
  omega

theorem lsb_external (hs : R.Shape) : qAt R.data 0 ∈ R.externalPorts := by
  have h := qAt_mem R.data (i := 0) (by rw [hs.data]; decide)
  simp [externalPorts, h]

/-- X has no helpers on the live frame and no T charge. The outer allocation
followed by the actual framed call has the very same peak. -/
theorem initializer_cost (hs : R.Shape) :
    NProg.helpers [R.dataX] R.winLive = 0 ∧ R.dataX.tcost = 0 ∧
    R.externalSummary = some ⟨6204, 6237, 887083⟩ ∧
    R.dataX.tcost + R.run.tcount = 7949344108 := by
  obtain ⟨he, hc, _, hp, hn⟩ := external_ports hs
  have hx : qAt R.data 0 ∈ R.winLive := by
    rw [winLive, ← hp]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (lsb_external hs))
  refine ⟨?_, rfl, ?_, ?_⟩
  · have sub : NProg.support [R.dataX] ⊆ R.winLive := by
      simpa [NProg.support, dataX, NOp.qubits] using hx
    rw [NProg.helpers, Finset.sdiff_eq_empty_iff_subset.mpr sub, Finset.card_empty]
  · rw [externalSummary, runPeak R hs, he, hc, hn]
    decide
  · rw [show R.dataX.tcost = 0 from rfl, zero_add, (runT R hs).2]

section Basis

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] {b : qs.Basis}

/-- Select a canonical prepared basis even if the supplied `Prepared` witness
has arbitrary bits outside the run. -/
def dataOne (R : RunLayout) (qs : QSemantics) [RegEncoding qs.Basis] : qs.Basis :=
  flipB (qs := qs) (qAt R.data 0) RegEncoding.zero

private theorem data_bits (size : R.data.width = 2048) (h : R.Prepared S qs b) :
    ∀ q ∈ R.data.qubits, RegEncoding.bit q b = RegEncoding.bit q (R.dataOne qs) := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := (mem_iff_qAt R.data).mp hq
  rw [bit_qAt R.data b hi, h.data, dataOne]
  have hw : 0 < R.data.width := by rw [size]; decide
  by_cases he : i = 0
  · subst i
    rw [bit_flipB_self, RegEncoding.bit_zero]
    rfl
  · have hn : qAt R.data i ≠ qAt R.data 0 := fun e => he (qAt_inj R.data hi hw e)
    rw [bit_flipB_ne hn, RegEncoding.bit_zero, Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) he)]

/-- Zeroing all spectators preserves every clean-register predicate in `Valid`.
In particular the canonical ket is valid for the very same window family. -/
theorem Prepared.canonical_on (h : R.Prepared S qs b) (link : R.PulseLink S) :
    R.Prepared S qs (R.dataOne qs) := by
  have size : R.data.width = 2048 := link.fixed.data
  have data : RegEncoding.toNat R.data (R.dataOne qs) = RegEncoding.toNat R.data b :=
    toNat_eq_of_bits R.data fun i hi => (data_bits size h _ (qAt_mem _ hi)).symm
  have bit (q) (hq : RegEncoding.bit q b = false) : RegEncoding.bit q (R.dataOne qs) = false := by
    by_cases he : q = qAt R.data 0
    · subst q
      exact (data_bits size h _ (qAt_mem _ (by rw [size]; decide))).symm.trans hq
    · rw [dataOne, bit_flipB_ne he, RegEncoding.bit_zero]
  have zero (r : Reg) (hr : RegEncoding.toNat r b = 0) : RegEncoding.toNat r (R.dataOne qs) = 0 :=
    W1.Setup.toNat_zero_of_bits r fun q hq => bit q (W1.Setup.bits_zero_of_toNat_zero r hr q hq)
  refine ⟨data.trans h.data, bit _ h.carry, zero _ h.work, bit _ h.flag, zero _ h.bank,
    zero _ h.cat, zero _ h.pool, zero _ h.hp, ?_⟩
  intro i hi
  obtain ⟨⟨⟨⟨hd, hdf, hw, hwf, hf⟩, hs, hsf⟩, hl, ha⟩, hk, hq, hac, hpad, hcar⟩ := h.valid i hi
  rw [(link.link.window i hi).data] at data
  exact ⟨⟨⟨⟨data.trans_lt hd, zero _ hdf, zero _ hw, zero _ hwf, zero _ hf⟩,
    zero _ hs, zero _ hsf⟩, zero _ hl, zero _ ha⟩, zero _ hk, bit _ hq,
    zero _ hac, zero _ hpad, zero _ hcar⟩

theorem Prepared.canonical (h : R.Prepared S qs b) (link : R.Linked S) :
    R.Prepared S qs (R.dataOne qs) := h.canonical_on link.pulseLink

/-- For an existing witness, undo its one data bit to exhibit a clean source
input on every physical run wire. Unused spectators are preserved. -/
theorem Prepared.clean_source (h : R.Prepared S qs b) (hs : R.Shape) :
    ∀ q ∈ R.allQubits, RegEncoding.bit q (flipB (qs := qs) (qAt R.data 0) b) = false := by
  intro q hq
  by_cases hd : q ∈ R.data.qubits
  · by_cases hl : q = qAt R.data 0
    · subst q
      rw [bit_flipB_self, data_bits hs.data h _ hd, dataOne, bit_flipB_self, Bool.not_not, RegEncoding.bit_zero]
    · rw [bit_flipB_ne hl, data_bits hs.data h q hd, dataOne, bit_flipB_ne hl, RegEncoding.bit_zero]
  have hn : q ≠ qAt R.data 0 := fun e => hd (e ▸ qAt_mem R.data (by rw [hs.data]; decide))
  rw [bit_flipB_ne hn]
  simp only [allQubits, List.mem_append, List.mem_singleton, hd, false_or] at hq
  rcases hq with ((((((rfl | hw) | rfl) | hb) | hc) | hp) | hh)
  · exact h.carry
  · exact W1.Setup.bits_zero_of_toNat_zero _ h.work _ hw
  · exact h.flag
  · exact W1.Setup.bits_zero_of_toNat_zero _ h.bank _ hb
  · exact W1.Setup.bits_zero_of_toNat_zero _ h.cat _ hc
  · exact W1.Setup.bits_zero_of_toNat_zero _ h.pool _ hp
  · exact W1.Setup.bits_zero_of_toNat_zero _ h.hp _ hh

variable [MeasureClass qs]

/-- Commute X past the synthesized preparation only, not through a window. -/
theorem source_eval (hs : R.Shape) (x : qs.Basis) :
    R.sourcePulses.eval (MState.init (qs.ket x)) =
      R.nativePulses.eval (MState.init (qs.ket (flipB (qs := qs) (qAt R.data 0) x))) := by
  have off : qAt R.data 0 ∉ (substitutePrep R.run.prep).lowFootprint := fun h =>
    Finset.disjoint_left.mp (external_ports hs).2.2.1 (lsb_external hs)
      (R.prepFoot (LowGate.lowFootprint_subset_ownedFoot _ h))
  have comm := Shor.Readout.lowGate_commX (qs := qs) _ off
  have entry : R.dataX.toX.eval ((MLowGateX.unitary (substitutePrep R.run.prep)).eval
      (MState.init (qs.ket x))) = (MLowGateX.unitary (substitutePrep R.run.prep)).eval
        (MState.init (qs.ket (flipB (qs := qs) (qAt R.data 0) x))) := by
    funext r
    by_cases hr : r = []
    · simp only [dataX, NOp.toX, MLowGateX.eval, MState.init, hr, ↓reduceIte]
      rw [← comm, evalL_X_flip]
    · simp [dataX, NOp.toX, MLowGateX.eval, MState.init, hr]
  exact congrArg (MLowGateX.seq R.run.pulseBody (.unitary (LowGate.adj (substitutePrep R.run.prep)))).eval entry

theorem source_zero (hs : R.Shape) :
    R.sourcePulses.eval (MState.init (qs.ket RegEncoding.zero)) =
      R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))) := source_eval hs _

theorem source_prepared (hs : R.Shape) (b : qs.Basis) :
    R.sourcePulses.eval (MState.init (qs.ket (flipB (qs := qs) (qAt R.data 0) b))) =
      R.nativePulses.eval (MState.init (qs.ket b)) := by
  rw [source_eval hs, flipB_flipB]

variable [GateSemanticsFacts qs] {inst : ShorOrderFindingInstance}

theorem Inputs.canonical (h : R.Inputs S inst qs b) : R.Inputs S inst qs (R.dataOne qs) :=
  ⟨h.instanceFit, h.initial.canonical h.instanceFit.linked, h.phases, h.synthesis⟩

/-- The exact-entry comparison starts at the same data value even when the
source starts with all zero wires. The initializer adds no synthesis error. -/
theorem Inputs.source_transfer (h : R.Inputs S inst qs b) :
    Compose.lawDist qs (R.sourcePulses.eval (MState.init (qs.ket RegEncoding.zero)))
      (R.run.pulseBody.eval (MState.init (Grad.gradState R.cat (R.dataOne qs)))) / 2 ≤ prepError := by
  have ht := h.canonical.native_transfer
  rw [exactEntry_eval R _ h.canonical.initial.cat] at ht
  rw [source_zero h.instanceFit.linked.shape]
  exact ht

/-- Cleanup is present in the source state and invisible on full records. -/
theorem source_zero_records (hs : R.Shape) :
    recordProb (R.sourcePulses.eval (MState.init (qs.ket RegEncoding.zero))) =
      recordProb (R.run.pulseBody.eval ((Catalyst.step (substitutePrep R.run.prep)).eval
        (MState.init (qs.ket (R.dataOne qs))))) := by
  rw [source_zero hs, native_cleanup]

end Basis
end Shor.VE2.Native.RunLayout
