import ForShor.Extensions.VE2.D4Reference

/-! Replace only the three abstract phase-site fields, in both projections.
    Reference syntax is chosen by the D4 oracle. No resource assertion for
    those arbitrary-rational reference gates is made here. -/
namespace Shor.VE2.Native.RunLayout
open D4

variable {η : ℝ} {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance} {b : qs.Basis}

/-- A family of arithmetic certificates is required only on executed indices. -/
abbrev ArithmeticAt (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics) [RegEncoding qs.Basis] :=
  ∀ i, i < R.sched.length → SiteArithmetic (S i) qs

noncomputable def referenceSetup (h : R.Linked S) (a : R.ArithmeticAt S qs) (i : ℕ) : Setup η :=
  let s := S i
  if hi : i < R.sched.length then
    let p := (a i hi).plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    { s with site1 := circuit p.u1.cells, site2 := circuit p.u2.cells, site5 := circuit p.u5.cells }
  else s

def withSites (R : RunLayout) (T : ℕ → Setup η) : RunLayout :=
  { R with site1 := fun i => (T i).site1, site2 := fun i => (T i).site2, site5 := fun i => (T i).site5 }

variable (h : R.Linked S) (a : R.ArithmeticAt S qs)

theorem referenceSetup_eq (i : ℕ) (hi : i < R.sched.length) :
    let p := (a i hi).plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    referenceSetup h a i = { S i with
      site1 := circuit p.u1.cells, site2 := circuit p.u2.cells, site5 := circuit p.u5.cells } := by
  simp [referenceSetup, hi]

private theorem physical (i : ℕ) (hi : i < R.sched.length) :
    (R.withSites (referenceSetup h a)).LocalSites i := by
  have w := h.window i hi
  have hw : 0 < (S i).w.env.work.active.width := by rw [← w.work, h.shape.work]; decide
  obtain ⟨f1, f2, f5⟩ := (a i hi).foot hw
  have grow (l : List ℕ) : l.toFinset ⊆ (l ++ R.cat.qubits).toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hq))
  constructor
  · change (referenceSetup h a i).site1.ownedFoot ⊆
      (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset
    rw [w.data, w.angle, w.work, referenceSetup_eq h a i hi]
    exact f1.trans (grow _)
  · change (referenceSetup h a i).site2.ownedFoot ⊆
      (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset
    rw [w.work, w.dc, referenceSetup_eq h a i hi]
    exact f2.trans (grow _)
  · change (referenceSetup h a i).site5.ownedFoot ⊆
      (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset
    rw [w.dc, w.angle5, w.work, referenceSetup_eq h a i hi]
    exact f5.trans (grow _)

theorem Linked.install_reference :
    (R.withSites (referenceSetup h a)).Linked (referenceSetup h a) := by
  have hs := h.shape
  refine ⟨⟨hs.n, hs.m, hs.k, hs.g, hs.p, hs.N, hs.data, hs.work, hs.bank, hs.cat, hs.pool,
    hs.hp, hs.sched, hs.nodup⟩, ⟨h.slots.flag, h.slots.erase, h.slots.bit⟩, ?_⟩
  intro i hi
  have w := h.window i hi
  have hu : Nonempty (referenceSetup h a i).U4Inst := by
    obtain ⟨u⟩ := w.signed
    rw [referenceSetup_eq h a i hi]
    exact ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width, u.sU4_eq,
      u.nodup, u.flag_out, u.ws_out⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu, ?_,
    rfl, rfl, rfl, physical h a i hi⟩
  all_goals rw [referenceSetup_eq h a i hi]
  · exact w.modulus
  · exact w.data
  · exact w.dc
  · exact w.work
  · exact w.flag
  · exact w.bank
  · exact w.addr
  · exact w.width
  · exact w.lo
  · exact w.hi
  · exact w.split
  · exact w.word
  · exact w.angle
  · exact w.angle5
  · exact w.table
  · exact w.precision
  · exact w.guardBits
  · exact w.separate

theorem ForInstance.install_reference (f : R.ForInstance S inst) :
    (R.withSites (referenceSetup f.linked a)).ForInstance (referenceSetup f.linked a) inst := by
  refine ⟨f.linked.install_reference a, f.modulus, ?_⟩
  intro i hi j hj
  rw [referenceSetup_eq f.linked a i hi]
  exact f.powers i hi j hj

theorem Prepared.install_reference (p : R.Prepared S qs b) :
    (R.withSites (referenceSetup h a)).Prepared (referenceSetup h a) qs b := by
  refine ⟨p.data, p.carry, p.work, p.flag, p.bank, p.cat, p.pool, p.hp, ?_⟩
  intro i hi
  rw [referenceSetup_eq h a i hi]
  exact p.valid i hi

theorem Linked.reference_phases [GateSemanticsFacts qs] [MeasureClass qs] (i : ℕ) (hi : i < R.sched.length) :
    (R.withSites (referenceSetup h a)).PhaseInputs (referenceSetup h a) qs i := by
  have linked := h.install_reference a
  let u := a i hi
  have cert : ∃ v : SiteArithmetic (referenceSetup h a i) qs,
      ∀ hw : 0 < (referenceSetup h a i).w.env.work.active.width,
        let p := v.plans hw
        (referenceSetup h a i).site1 = circuit p.u1.cells ∧
        (referenceSetup h a i).site2 = circuit p.u2.cells ∧
        (referenceSetup h a i).site5 = circuit p.u5.cells := by
    rw [referenceSetup_eq h a i hi]
    exact ⟨⟨u.u1, u.u2, u.u5⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨v, hv⟩ := cert
  have hw : 0 < (referenceSetup h a i).w.env.work.active.width := by
    rw [← (linked.window i hi).work, linked.shape.work]; decide
  obtain ⟨h1, h2, h5⟩ := hv hw
  exact linked.referenceInputs hi v h1 h2 h5

#print axioms Linked.install_reference
#print axioms ForInstance.install_reference
#print axioms Prepared.install_reference
#print axioms Linked.reference_phases
end Shor.VE2.Native.RunLayout
