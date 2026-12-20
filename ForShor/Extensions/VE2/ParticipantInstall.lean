import ForShor.Extensions.VE2.LayoutInstall
import ForShor.Extensions.VE2.D4Selected
import ForShor.Extensions.VE2.ParticipantLink
import ForShor.Extensions.VE2.ScratchWires
import ForShor.Extensions.VE2.SiteCensus

/-! # Real-site installation on a changed schedule

`LayoutInstall` installs the D4 reference gates only after a full `Linked`
(hence the selected31 `Shape`).  The participant route has `LinkedOn` plus
`FixedHardware`, whose `sched` field is deliberately not the executed one.
This module ports the same installation to that interface.

The installed setup family differs from the input family only in
`site1`/`site2`/`site5`.  Consequently the environment, ancilla register,
private wires, U4 instance and validity predicate are preserved.  The proof of
`PhaseInputs` is the `LinkedOn + FixedHardware` port of `D4Realization`; the
only shape fact it uses is `FixedHardware.nodup`. -/

namespace Shor.VE2.Native.RunLayout

open D4
open Leaf

variable {η : ℝ} {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ}

private theorem work_width_on (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (i : ℕ) (hi : i < R.sched.length) : (S i).w.env.work.active.width = 2106 := by
  have hw' : R.work.width = 2106 := hw.work
  rw [← (h.window i hi).work]
  exact hw'

private theorem work_pos_on (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (i : ℕ) (hi : i < R.sched.length) : 0 < (S i).w.env.work.active.width := by
  rw [work_width_on hw h i hi]
  decide

/-- Replace only the three abstract phase-site fields, using arithmetic
certificates on the executed indices.  `FixedHardware` supplies the work
width needed by `SiteArithmetic.plans`; no selected31 schedule is required. -/
noncomputable def referenceSetupOn (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) : Setup η :=
  let s := S i
  if hi : i < R.sched.length then
    let p := (a i hi).plans (work_pos_on hw h i hi)
    { s with site1 := circuit p.u1.cells, site2 := circuit p.u2.cells, site5 := circuit p.u5.cells }
  else s

theorem referenceSetupOn_eq (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) (hi : i < R.sched.length) :
    let p := (a i hi).plans (work_pos_on hw h i hi)
    referenceSetupOn h hw a i = { S i with
      site1 := circuit p.u1.cells, site2 := circuit p.u2.cells, site5 := circuit p.u5.cells } := by
  simp [referenceSetupOn, hi]

theorem referenceSetupOn_w (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) :
    (referenceSetupOn h hw a i).w = (S i).w := by
  by_cases hi : i < R.sched.length
  · rw [referenceSetupOn_eq h hw a i hi]
  · simp [referenceSetupOn, hi]

theorem referenceSetupOn_env (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) :
    (referenceSetupOn h hw a i).w.env = (S i).w.env := by
  rw [referenceSetupOn_w]

theorem referenceSetupOn_anc (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) :
    (referenceSetupOn h hw a i).w.anc = (S i).w.anc := by
  rw [referenceSetupOn_w]

theorem referenceSetupOn_private (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) :
    privateWires (referenceSetupOn h hw a i) = privateWires (S i) := by
  by_cases hi : i < R.sched.length
  · rw [referenceSetupOn_eq h hw a i hi]
    simp only [privateWires]
  · simp [referenceSetupOn, hi, privateWires]

theorem referenceSetupOn_valid (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) (b : qs.Basis) :
    (referenceSetupOn h hw a i).Valid qs b ↔ (S i).Valid qs b := by
  by_cases hi : i < R.sched.length
  · apply Iff.of_eq
    rw [referenceSetupOn_eq h hw a i hi]
    simp only [Shor.VE2.Setup.Valid, Shor.VE2.Setup.U4Clean]
  · simp [referenceSetupOn, hi, Shor.VE2.Setup.Valid, Shor.VE2.Setup.U4Clean]

theorem referenceSetupOn_u4 (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) :
    Nonempty (referenceSetupOn h hw a i).U4Inst ↔ Nonempty (S i).U4Inst := by
  by_cases hi : i < R.sched.length
  · rw [referenceSetupOn_eq h hw a i hi]
    constructor <;> rintro ⟨u⟩
    · exact ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width,
        u.sU4_eq, u.nodup, u.flag_out, u.ws_out⟩
    · exact ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width,
        u.sU4_eq, u.nodup, u.flag_out, u.ws_out⟩
  · simp [referenceSetupOn, hi]

/-- The installation facts that downstream physical and price arguments are
allowed to use. -/
structure InstallFacts (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) : Prop where
  w : ∀ i, (referenceSetupOn h hw a i).w = (S i).w
  env : ∀ i, (referenceSetupOn h hw a i).w.env = (S i).w.env
  anc : ∀ i, (referenceSetupOn h hw a i).w.anc = (S i).w.anc
  privateWires : ∀ i, privateWires (referenceSetupOn h hw a i) = privateWires (S i)
  valid : ∀ i b, (referenceSetupOn h hw a i).Valid qs b ↔ (S i).Valid qs b
  u4 : ∀ i, Nonempty (referenceSetupOn h hw a i).U4Inst ↔ Nonempty (S i).U4Inst

theorem installFacts (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) : InstallFacts h hw a :=
  ⟨referenceSetupOn_w h hw a, referenceSetupOn_env h hw a,
    referenceSetupOn_anc h hw a, referenceSetupOn_private h hw a,
    referenceSetupOn_valid h hw a, referenceSetupOn_u4 h hw a⟩

theorem capacity_install (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (cap : 27 ≤ (S 0).w.anc.width) :
    27 ≤ (referenceSetupOn h hw a 0).w.anc.width := by
  rw [referenceSetupOn_w]
  exact cap

/-- `FixedHardware` does not look at the three site fields. -/
theorem FixedHardware.withSites (hw : R.FixedHardware) (T : ℕ → Setup η) :
    (R.withSites T).FixedHardware := by
  unfold FixedHardware
  exact ⟨hw.n, hw.m, hw.k, hw.g, hw.p, hw.N, hw.data, hw.work, hw.bank, hw.cat,
    hw.pool, hw.hp, hw.sched, hw.nodup⟩

private theorem physicalOn (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) (i : ℕ) (hi : i < R.sched.length) :
    (R.withSites (referenceSetupOn h hw a)).LocalSites i := by
  have w := h.window i hi
  obtain ⟨f1, f2, f5⟩ := (a i hi).foot (work_pos_on hw h i hi)
  have grow (l : List ℕ) : l.toFinset ⊆ (l ++ R.cat.qubits).toFinset := by
    intro q hq
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hq))
  constructor
  · change (referenceSetupOn h hw a i).site1.ownedFoot ⊆
      (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset
    rw [w.data, w.angle, w.work, referenceSetupOn_eq h hw a i hi]
    exact f1.trans (grow _)
  · change (referenceSetupOn h hw a i).site2.ownedFoot ⊆
      (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset
    rw [w.work, w.dc, referenceSetupOn_eq h hw a i hi]
    exact f2.trans (grow _)
  · change (referenceSetupOn h hw a i).site5.ownedFoot ⊆
      (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset
    rw [w.dc, w.angle5, w.work, referenceSetupOn_eq h hw a i hi]
    exact f5.trans (grow _)

/-- Install the real D4 reference sites on the executed schedule. -/
theorem LinkedOn.install_reference (h : R.LinkedOn S ws) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) :
    (R.withSites (referenceSetupOn h hw a)).LinkedOn (referenceSetupOn h hw a) ws := by
  refine ⟨h.sched, ⟨h.slots.flag, h.slots.erase, h.slots.bit⟩, ?_⟩
  intro i hi
  have w := h.window i hi
  have hu : Nonempty (referenceSetupOn h hw a i).U4Inst := by
    obtain ⟨u⟩ := w.signed
    rw [referenceSetupOn_eq h hw a i hi]
    exact ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width, u.sU4_eq,
      u.nodup, u.flag_out, u.ws_out⟩
  have hp := physicalOn h hw a i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu, ?_,
    rfl, rfl, rfl, hp⟩
  all_goals rw [referenceSetupOn_eq h hw a i hi]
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

theorem ForInstanceOn.install_reference {inst : ShorOrderFindingInstance}
    (f : R.ForInstanceOn S ws inst) (hw : R.FixedHardware)
    (a : R.ArithmeticAt S qs) :
    (R.withSites (referenceSetupOn f.linked hw a)).ForInstanceOn
      (referenceSetupOn f.linked hw a) ws inst := by
  refine ⟨f.linked.install_reference hw a, f.modulus, ?_⟩
  intro i hi j hj
  rw [referenceSetupOn_eq f.linked hw a i hi]
  exact f.powers i hi j hj

theorem Prepared.install_reference_on {b : qs.Basis} (p : R.Prepared S qs b)
    (h : R.LinkedOn S ws) (hw : R.FixedHardware) (a : R.ArithmeticAt S qs) :
    (R.withSites (referenceSetupOn h hw a)).Prepared (referenceSetupOn h hw a) qs b := by
  refine ⟨p.data, p.carry, p.work, p.flag, p.bank, p.cat, p.pool, p.hp, ?_⟩
  intro i hi
  rw [referenceSetupOn_eq h hw a i hi]
  exact p.valid i hi

theorem SharedScratch.install_reference_on (shared : R.SharedScratch S)
    (h : R.LinkedOn S ws) (hw : R.FixedHardware) (a : R.ArithmeticAt S qs) :
    (R.withSites (referenceSetupOn h hw a)).SharedScratch (referenceSetupOn h hw a) := by
  intro i hi
  have hnext : i + 1 < R.sched.length := hi
  rw [scratchWires, scratchWires, referenceSetupOn_eq h hw a _ hnext,
    referenceSetupOn_eq h hw a i (by omega)]
  exact shared i hnext

/-! ## `PhaseInputs` on `LinkedOn + FixedHardware` -/

private theorem external_on (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.hp.qubits ∨ q ∈ R.cat.qubits ∨ q ∈ R.pool.qubits) :
    q ∉ ((S i).w.env.data.grow 1).active.qubits ++ (S i).w.env.work.active.qubits ++
      [(S i).w.flag] ++ (S i).bank.qubits := by
  have w := h.window i hi
  rw [← w.dc, ← w.work, ← w.flag, ← w.bank]
  have hn : R.allQubits.Nodup := hw.nodup
  change (R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++
    R.pool.qubits ++ R.hp.qubits).Nodup at hn
  rw [List.append_assoc _ _ R.hp.qubits, List.append_assoc _ R.cat.qubits] at hn
  intro hin
  exact (List.nodup_append.mp hn).2.2 q hin q (by simp only [List.mem_append]; tauto) rfl

private theorem word0On (s : Setup η) : s.w.Lj.qubits = s.bank.qubits.take s.Wd := by
  simpa [QROAM.word, Reg.take, Reg.drop, Setup.Wd] using s.word0.symm

private theorem d4_outside_on (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.protectedWires (S i)) :
    q ∉ ((S i).w.env.data.grow 1).active.qubits ∧ q ∉ (S i).w.env.work.active.qubits ∧
      q ∉ (S i).w.Lj.qubits := by
  let s := S i
  obtain ⟨u⟩ := (h.window i hi).signed
  have own (ho : ¬ s.w.own q) (hl : q ∉ s.w.Lj.qubits) :
      q ∉ (s.w.env.data.grow 1).active.qubits ∧ q ∉ s.w.env.work.active.qubits ∧
        q ∉ s.w.Lj.qubits :=
    ⟨fun hd => ho (.inl (s.w.dataGrow_owned hd)),
      fun hw' => ho (.inr (.inl (s.w.work_owned hw'))), hl⟩
  have bank (hl : q ∈ s.w.Lj.qubits) : q ∈ s.bank.qubits :=
    List.mem_of_mem_take (word0On s ▸ hl : q ∈ s.bank.qubits.take s.Wd)
  have ext (he : q ∈ R.hp.qubits ∨ q ∈ R.cat.qubits ∨ q ∈ R.pool.qubits) :
      q ∉ (s.w.env.data.grow 1).active.qubits ∧ q ∉ s.w.env.work.active.qubits ∧
        q ∉ s.w.Lj.qubits := by
    have hx := external_on hw h hi he
    simp only [List.mem_append, not_or] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, fun hl => hx.2 (bank hl)⟩
  change q ∈ R.protectedWires s at hq
  simp only [protectedWires, List.mem_append] at hq
  rcases hq with (((hf | hp) | hc) | hp) | ha
  · change q ∈ s.w.flag :: s.fq :: (s.bank.qubits.drop s.Wd ++ s.acc.qubits ++
      s.pad.qubits ++ s.car.qubits) at hf
    rw [List.append_assoc _ _ s.car.qubits, List.append_assoc _ s.acc.qubits] at hf
    rcases List.mem_cons.mp hf with eq | hf
    · subst q
      have hu := u.flag_out
      simp only [List.mem_append, not_or] at hu
      exact ⟨hu.1.1.1.2, hu.1.1.1.1, s.w.flag_L⟩
    rcases List.mem_cons.mp hf with eq | hf
    · subst q
      exact own s.fq_own (fun hl => s.fq_bank (bank hl))
    rcases List.mem_append.mp hf with hj | hw'
    · apply own (s.bank_own _ (List.mem_of_mem_drop hj))
      rw [word0On]
      have hn := s.bank.nodup
      rw [← List.take_append_drop s.Wd s.bank.qubits] at hn
      exact fun hl => (List.nodup_append.mp hn).2.2 q hl q hj rfl
    · rw [← List.append_assoc] at hw'
      exact own (u.ws_out q hw').1 (u.ws_out q hw').2.2.2.2.2
  · exact ext (.inl hp)
  · exact ext (.inr (.inl hc))
  · exact ext (.inr (.inr hp))
  · exact own (s.w.anc_not_own ha) (fun hl => s.w.Lj_anc hl ha)

variable {B : Type} [RegEncoding B]

theorem LinkedOn.d4_reads_on (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.protectedWires (S i)) (b : B) :
    read1 (S i) (W1.Frame.flipB q b) = read1 (S i) b ∧
    read2 (S i) (W1.Frame.flipB q b) = read2 (S i) b ∧
    read5 (S i) (W1.Frame.flipB q b) = read5 (S i) b := by
  obtain ⟨hd, hw', hl⟩ := d4_outside_on hw h hi hq
  have hd' : q ∉ (S i).w.env.data.active.qubits := fun hm => hd (List.mem_append_left _ hm)
  have hwR : q ∉ (S i).workR.qubits := fun hm => hw' (List.mem_reverse.mp hm)
  have hdR : q ∉ (S i).dcR.qubits := fun hm => hd (List.mem_reverse.mp hm)
  have h1 : q ∉ (S i).w.L1.qubits := fun hm => hl ((S i).w.L1_sub hm)
  have h5 : q ∉ (S i).w.L5.qubits := fun hm => hl ((S i).w.L5_sub hm)
  simp only [read1, read2, read5, W1.Frame.toNat_flipB hd, W1.Frame.toNat_flipB hd',
    W1.Frame.toNat_flipB hw', W1.Frame.toNat_flipB hwR, W1.Frame.toNat_flipB hdR,
    W1.Frame.toNat_flipB h1, W1.Frame.toNat_flipB h5, and_self]

/-- The `LinkedOn` form of `Linked.phaseInputs`. -/
theorem LinkedOn.phaseInputs_on [GateSemanticsFacts qs] [MeasureClass qs]
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (p : SitePlans (S i) qs)
    (e1 : (S i).site1 = circuit p.u1.cells)
    (e2 : (S i).site2 = circuit p.u2.cells)
    (e5 : (S i).site5 = circuit p.u5.cells) : R.PhaseInputs S qs i := by
  have w := h.window i hi
  constructor
  · rw [w.site1, w.site2, w.site5, e1, e2, e5]
    exact ⟨diagonal p.u1.cells, diagonal p.u2.cells, diagonal p.u5.cells,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, p.u1.within, p.u2.within, p.u5.within⟩
  · rw [w.site1, w.site2, w.site5, e1, e2, e5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact circuit_off _ _ fun _ hq b => (LinkedOn.d4_reads_on hw h hi hq b).1
    · exact circuit_off _ _ fun _ hq b => (LinkedOn.d4_reads_on hw h hi hq b).2.1
    · exact circuit_off _ _ fun _ hq b => (LinkedOn.d4_reads_on hw h hi hq b).2.2

/-- Arithmetic-only route for a setup populated with the reference gates. -/
theorem LinkedOn.referenceInputs_on [GateSemanticsFacts qs] [MeasureClass qs]
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (a : SiteArithmetic (S i) qs) :
    let p := a.plans (work_pos_on hw h i hi)
    (S i).site1 = circuit p.u1.cells → (S i).site2 = circuit p.u2.cells →
    (S i).site5 = circuit p.u5.cells → R.PhaseInputs S qs i := by
  intro p
  exact LinkedOn.phaseInputs_on hw h hi p

/-- `PhaseInputs` for the installed real sites, on the actual changed
schedule. -/
theorem LinkedOn.reference_phasesOn [GateSemanticsFacts qs] [MeasureClass qs]
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (a : R.ArithmeticAt S qs)
    (i : ℕ) (hi : i < R.sched.length) :
    (R.withSites (referenceSetupOn h hw a)).PhaseInputs (referenceSetupOn h hw a) qs i := by
  let T := referenceSetupOn h hw a
  have linked : (R.withSites T).LinkedOn T ws := h.install_reference hw a
  have hw' : (R.withSites T).FixedHardware := hw.withSites T
  let u := a i hi
  have cert : ∃ v : SiteArithmetic (T i) qs,
      ∀ hw'' : 0 < (T i).w.env.work.active.width,
        let p := v.plans hw''
        (T i).site1 = circuit p.u1.cells ∧
        (T i).site2 = circuit p.u2.cells ∧
        (T i).site5 = circuit p.u5.cells := by
    dsimp [T]
    rw [referenceSetupOn_eq h hw a i hi]
    exact ⟨⟨u.u1, u.u2, u.u5⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨v, hv⟩ := cert
  have hwpos : 0 < (T i).w.env.work.active.width := by
    dsimp [T]
    rw [referenceSetupOn_w, work_width_on hw h i hi]
    decide
  obtain ⟨h1, h2, h5⟩ := hv hwpos
  exact LinkedOn.phaseInputs_on hw' linked hi (v.plans hwpos) h1 h2 h5

/-! ## Non-identity control, ported from `LayoutIdentityControl` -/

private theorem smallOn (a b c : ℚ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 157 * (2 * Real.pi * ((a + b + c : ℚ) : ℝ)) ≤ 1.30400e-3) : a < 1 / 4 := by
  by_contra! ha
  have hx : (1 : ℝ) / 4 ≤ ((a + b + c : ℚ) : ℝ) := by
    have hx := (Rat.cast_le (K := ℝ)).mpr (show (1 : ℚ) / 4 ≤ a + b + c by linarith)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hx
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * Real.pi by positivity)
  linarith [Real.pi_gt_three]

private theorem totalOn : 157 * (2 * Real.pi *
    ((allowanceFor 1 + allowanceFor 2 + allowanceFor 5 : ℚ) : ℝ)) ≤ 1.30400e-3 := by
  unfold allowanceFor
  rw [selected31_phase]
  have h7 := (Rat.cast_le (K := ℝ)).mpr Shor.VE2.Reference.ve_p9_bound
  have h8 := Shor.VE2.Reference.ve_p9_real
  push_cast at h7
  unfold Budget.ephaseReal
  unfold EphaseRealClaim at h8
  push_cast at h8
  linarith

private theorem apartOn (x : ℚ) (n : ℤ) (lo : 1 / 4 ≤ x) (hi : x ≤ 1 / 2) :
    1 / 4 ≤ distZ (n - x) := by
  unfold distZ
  let k := round ((n : ℚ) - x)
  change 1 / 4 ≤ |(n : ℚ) - x - k|
  by_cases hn : n ≤ k
  · have hk : (n : ℚ) ≤ k := by exact_mod_cast hn
    exact le_trans (by linarith) (neg_le_abs _)
  · have hk : (k : ℚ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
    exact le_trans (by linarith) (le_abs_self _)

omit [LowerGateClass qs] in
private theorem halfOn (s : Setup η) (hwork : s.w.env.work.active.width = 2106) :
    ∃ b : qs.Basis,
      let t := ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N) b
      1 / 4 ≤ t ∧ t ≤ 1 / 2 := by
  have hn := s.w.env.modulus_gt_one
  have hn' : 0 < (s.w.env.N : ℚ) := by exact_mod_cast s.w.N_pos
  have hx : s.w.env.N / 2 < ASize s.w.L1 := by
    unfold ASize regSize
    rw [s.w.L1_width]
    exact (Nat.div_lt_self s.w.N_pos (by decide)).trans_le s.w.N_le_two_pow
  have hy : 1 < ASize s.w.env.data.active := hn.trans_le s.w.N_le_two_pow
  have hz : 1 < ASize s.workR := by
    unfold ASize regSize Setup.workR GradQFT.revReg Reg.width
    simp only [List.length_reverse]
    apply Nat.one_lt_two_pow
    exact ne_of_eq_of_ne hwork (by decide)
  have hd : s.w.L1.qubits.Disjoint s.w.env.data.active.qubits :=
    fun _ hl hd => s.w.L_data (s.w.L1_sub hl) (s.w.data_owned hd)
  have hl : s.w.L1.qubits.Disjoint s.workR.qubits := fun _ hl hw =>
    s.w.L_work (s.w.L1_sub hl) (s.w.work_owned (List.mem_reverse.mp hw))
  have hw : s.w.env.data.active.qubits.Disjoint s.workR.qubits := fun _ hd hw =>
    s.w.data_work_disj (s.w.data_owned hd) (s.w.work_owned (List.mem_reverse.mp hw))
  refine ⟨RegEncoding.writeNat s.workR 1 (RegEncoding.writeNat s.w.env.data.active 1
    (RegEncoding.writeNat s.w.L1 (s.w.env.N / 2) RegEncoding.zero)), ?_⟩
  simp only [ptpTurn, W1.Lookup.toNat_writeNat_disjoint hl,
    W1.Lookup.toNat_writeNat_disjoint hd, W1.Lookup.toNat_writeNat_disjoint hw,
    RegEncoding.toNat_writeNat_of_lt _ _ _ hx,
    RegEncoding.toNat_writeNat_of_lt _ _ _ hy,
    RegEncoding.toNat_writeNat_of_lt _ _ _ hz,
    Nat.cast_one, mul_one, one_div, inv_mul_eq_div]
  rw [le_div_iff₀ hn', div_le_iff₀ hn']
  have a : (s.w.env.N : ℚ) ≤ 4 * ↑(s.w.env.N / 2) := by exact_mod_cast
    (show s.w.env.N ≤ 4 * (s.w.env.N / 2) by omega)
  have c : 2 * (↑(s.w.env.N / 2) : ℚ) ≤ s.w.env.N := by exact_mod_cast
    (show 2 * (s.w.env.N / 2) ≤ s.w.env.N by omega)
  constructor <;> linarith

omit [RegEncoding qs.Basis] in
private theorem integralOn (D : DiagPhase qs) (id : ∀ φ, D.op φ = φ) (b : qs.Basis) :
    ∃ n : ℤ, D.turn b = n := by
  have he := D.op_ket b
  rw [id] at he
  have e : Complex.exp (2 * Real.pi * Complex.I * ((D.turn b : ℝ) : ℂ)) = 1 := by
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp (show (_ : ℂ) • qs.ket b = 0 by
      rw [sub_smul, one_smul, ← he, sub_self])).resolve_right
    exact qs.ket_ne_zero b
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e
  rw [mul_comm (n : ℂ)] at hn
  have ha : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨n, ?_⟩
  exact_mod_cast mul_left_cancel₀ ha hn

theorem reject_identity_on [GateSemanticsFacts qs] [MeasureClass qs]
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (bad : R.site1 i = .id) : ¬ R.PhaseInputs S qs i := by
  intro d
  obtain ⟨D, _, _, e, _, _, a, a2, a5⟩ := d.diagonal
  have hwork : (S i).w.env.work.active.width = 2106 := work_width_on hw h i hi
  have h := smallOn _ _ _ ((abs_nonneg _).trans (a2 RegEncoding.zero))
    ((abs_nonneg _).trans (a5 RegEncoding.zero)) totalOn
  obtain ⟨b, hlo, hhi⟩ := halfOn (qs := qs) (S i) hwork
  obtain ⟨n, hn⟩ := integralOn D (fun φ => by rw [← e, bad, LowerGateClass.evalL_id]) b
  have ha := a b
  rw [hn] at ha
  exact (not_le.mpr h) ((apartOn _ n hlo hhi).trans ha)

theorem LinkedOn.site1_ne_id [GateSemanticsFacts qs] [MeasureClass qs]
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (d : R.PhaseInputs S qs i) : R.site1 i ≠ .id :=
  fun bad => reject_identity_on hw h hi bad d

end Shor.VE2.Native.RunLayout