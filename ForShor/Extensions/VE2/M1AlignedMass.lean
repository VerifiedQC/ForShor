import ForShor.Extensions.VE2.M1CallMass
import ForShor.Extensions.VE2.M1LookupCut
import ForShor.Extensions.VE2.M1Valid
import ForShor.Extensions.VE2.M1Tape
import ForShor.Extensions.VE2.ParticipantLink

/-! Support and unit mass of the actual low-first run. The proof follows
`entry`, `flagExit`, `call`, `step` and `aligned` without replacing them by the
reference program. No assertion about correctness of the decoded answer. -/
namespace Shor.VE2.Native.M1

open Forward.Pulse RunLayout Participant.Tape Words GradQFT

variable {qs : QSemantics.{0}} {R : RunLayout} {η : ℝ} {S : ℕ → Setup η}
  {ws : List ℕ} {i : ℕ}

private structure UnitAt (n : ℕ) (ψ : MState qs) : Prop where
  len : Len n ψ
  mass : HasSum (recordProb ψ) 1

private theorem lookup_length_on (link : R.LinkedOn S ws) (hi : i < R.sched.length) :
    (lowLookup R i (R.sched.getD i 0)).numMeas =
      (R.lookupP i (R.sched.getD i 0)).numMeas := by
  have w := link.window i hi
  have bank : R.bank.width = 2 ^ (R.Alo (R.sched.getD i 0)).width * R.W := by
    rw [w.bank, w.lo, w.word, (S i).bank_width]
  rw [lowLookup_eq, RunLayout.lookupP]
  exact IFLookup.lookup_meas _ _ _ _ _ _ bank

private theorem erase_length_on (fit : EraseFits R) (hi : i < R.sched.length) :
    (lowErase R i (R.sched.getD i 0)).numMeas =
      (R.eraseP i (R.sched.getD i 0)).numMeas := by
  rw [Participant.Tape.erase_count fit hi, lowErase, ← Slots.wire_count, Slots.erase_wires,
    List.length_append, Slots.wire_count, ← Reg.width]
  let c := R.sched.getD i 0
  exact congrArg (R.bank.width + ·) (Slots.fix_count (R.A c) R.bank (R.eOh c) (R.eAnc c)
    (lowBank R i) (R.oErase i) (fit i hi).1 (fit i hi).2).1

variable [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
  {L : PhaseProductLowerer} {ψ : MState qs} {n : ℕ}

private theorem UnitAt.program (h : UnitAt n ψ) (hL : L.policy.Admissible) (p : NProg) :
    UnitAt (n + p.numMeas) (p.toX.eval ψ) :=
  ⟨len_prog h.len p, eval_mass hL p.toX (Cat.program_iso p) h.mass⟩

private theorem UnitAt.unitary (h : UnitAt n ψ) (hL : L.policy.Admissible)
    (g : LowGate) (iso : sf_Iso qs g) : UnitAt n ((MLowGateX.unitary g).eval ψ) :=
  ⟨len_eval h.len (.unitary g), eval_mass hL (.unitary g) (fun _ => iso) h.mass⟩

private theorem UnitAt.hadamards (h : UnitAt n ψ) (hL : L.policy.Admissible) (wires : List ℕ) :
    UnitAt n ((NProg.toX (wires.map NOp.h)).eval ψ) := by
  simpa only [numMeas_hList, Nat.add_zero] using h.program hL (wires.map NOp.h)

private theorem entry_unit (R : RunLayout) (hL : L.policy.Admissible) (b : qs.Basis) :
    UnitAt 0 (entry R b) := by
  let v := qs.ket (flipB (qs := qs) (W1.Lookup.qAt R.data 0) b)
  have init : UnitAt 0 (MState.init v) := by
    constructor
    · intro x hx
      have ne : x ≠ [] := fun e => hx (by rw [e]; rfl)
      simp [MState.init, ne]
    · simpa [v, ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) v
  have prep := init.unitary hL (substitutePrep R.run.prep) (pulses_iso (qs := qs) R [])
  exact prep.unitary hL (LowGate.X (W1.Lookup.qAt R.data 0)) (Cat.op_iso (qs := qs) R.dataX [])

private theorem flag_unit (link : R.LinkedOn S ws) (sites : R.SiteIso qs)
    (hi : i < R.sched.length) (h : UnitAt (R.rawStart i) ψ) :
    UnitAt (R.oFlag i + 1) (flagExit R i ψ) := by
  let c := R.sched.getD i 0
  have adm := (S i).L_adm
  obtain ⟨iso1, iso2, _⟩ := sites i hi
  have pre := h.hadamards adm ((R.A c).qubits ++ R.work.qubits)
  have lookup := pre.program adm (lowLookup R i c)
  have one := lookup.unitary adm (R.site1 i) iso1
  have work := one.program adm (R.qftP R.workQ).adj
  have dc := work.program adm (R.qftP R.dcQ)
  have two := dc.unitary adm (R.site2 i) iso2
  have back := two.program adm (R.qftP R.dcQ).adj
  have three := back.program adm R.u3P
  have rotated := three.unitary adm (LowGate.H R.flag) (Cat.op_iso (qs := qs) (.h R.flag) [])
  refine ⟨?_, eval_mass adm (.measureReset R.flag) (Cat.op_iso (.meas R.flag)) rotated.mass⟩
  have length := len_eval rotated.len (.measureReset R.flag)
  rw [link.slots.flag i hi, rawFlag, beforeFlag, ← lookup_length_on link hi]
  simp only [← Nat.add_assoc]
  exact length

private theorem step_unit (link : R.LinkedOn S ws) (fit : EraseFits R) (sites : R.SiteIso qs)
    (hi : i < R.sched.length) (h : UnitAt (R.rawStart i) ψ) :
    UnitAt (R.rawStart (i+1)) (step R i ψ) := by
  let c := R.sched.getD i 0
  have adm := (S i).L_adm
  have flag := flag_unit link sites hi h
  have guard : UnitAt (R.oFlag i + 1 + R.u4B.numMeas)
      (call R.u4B (R.oFlag i) (flagExit R i ψ)) :=
    ⟨call_length _ _ _, call_mass adm R.u4B (R.oFlag i) flag.len flag.mass⟩
  have work := guard.program adm (R.qftP R.workQ)
  have five := work.unitary adm (R.site5 i) (sites i hi).2.2
  have erased := five.program adm (lowErase R i c)
  have endBody := erased.unitary adm LowGate.id (sf_Iso_Frag .id)
  have post := endBody.hadamards adm R.work.qubits
  let rd := R.readoutP c (R.offset i)
  refine ⟨?_, eval_mass adm (replay rd) (replay_iso rd) post.mass⟩
  have length := len_eval post.len (replay rd)
  rw [replay_writes, progWrites, show rd.numMeas = c from readout_count R c (R.offset i)] at length
  -- Rewrite only the clock, not the guard address inside the evaluated call.
  have clock : R.rawStart (i+1) = R.oFlag i + 1 + R.u4B.numMeas +
      (R.qftP R.workQ).numMeas + (lowErase R i c).numMeas + c := by
    rw [R.rawStart_succ, rawBits, beforeBits, RunLayout.beforeErase, Participant.Tape.u4_count,
      ← erase_length_on fit hi, link.slots.flag i hi, rawFlag]
    simp only [c, Nat.add_assoc]
  rw [clock]
  exact length

/-- Joint induction keeps the call's flag offset tied to the current nonzero
prefixes. Padding is supplied independently by `aligned_valid`. -/
theorem aligned_supported_mass_on (link : R.LinkedOn S ws) (fit : EraseFits R)
    (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) (b : qs.Basis) :
    SupportedOn R (aligned R b) ∧ HasSum (recordProb (aligned R b)) 1 := by
  have sites := site_iso_of_phases phases
  let body (m : ℕ) : MState qs := (List.range m).foldl (fun φ j => step R j φ) (entry R b)
  have prefixLaw (m : ℕ) (hm : m ≤ R.sched.length) : UnitAt (R.rawStart m) (body m) := by
    induction m with
    | zero =>
      rw [show R.rawStart 0 = 0 by simp [rawStart]]
      exact entry_unit (qs := qs) R (S 0).L_adm b
    | succ m ih =>
      have hi : m < R.sched.length := hm
      unfold body
      rw [List.range_succ, List.foldl_append]
      exact step_unit link fit sites hi (ih hi.le)
  have finalBody := prefixLaw R.sched.length le_rfl
  constructor
  · intro x hx
    refine ⟨?_, aligned_valid R b x hx⟩
    rw [mask_length fit le_rfl]
    by_contra ne
    have zero := finalBody.len x ne
    change LowerGateClass.evalL (LowGate.adj (substitutePrep R.run.prep))
      (body R.sched.length x) ≠ 0 at hx
    exact hx (by rw [zero, MGate.lowGate_evalL_zero_state])
  · have cleanup : recordProb (aligned R b) = recordProb (body R.sched.length) :=
      Catalyst.cleanup_records (pulses_iso R) (body R.sched.length)
    rw [cleanup]
    exact finalBody.mass

/-- No fixed length, ready-guard, erase-action, record-support or unit-mass
hypothesis is passed to the physical transfer theorem by the caller. -/
theorem executeOn_law (link : R.LinkedOn S ws) (hw : R.FixedHardware) (fit : FitsWindows ws)
    (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) :
    HasSum (recordProb (fun y => executeOn R y qs)) 1 ∧ ∀ z,
      Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y qs)) z =
      Cat.push (proj 0 (mask R R.sched.length)) (recordProb (aligned R (R.dataOne qs))) z := by
  have erase := eraseFits_of_fits hw (by rw [link.sched]; exact fit)
  obtain ⟨supported, mass⟩ := aligned_supported_mass_on link erase phases (R.dataOne qs)
  exact executeOn_transfer R supported mass

end Shor.VE2.Native.M1
