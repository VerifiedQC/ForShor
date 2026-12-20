import ForShor.Extensions.VE2.ParticipantWinStatic
import ForShor.Extensions.VE2.ParticipantScratch
import ForShor.Extensions.VE2.LoweredWinBank
import ForShor.Extensions.VE2.LoweredWinFrames
import ForShor.Extensions.VE2.LoweredWinFlag
import ForShor.Extensions.VE2.LoweredWinAgree
import ForShor.Extensions.VE2.LoweredWinU4
import ForShor.Extensions.VE2.NativeU4

/-!
# W05 · dynamic `WinHyp` fields on the executed schedule

This module contains both the interface and the leaf proofs:

* schedule-generic width and separation facts;
* bank, phase-site, QFT, flag, lookup, U3, U4, and erase propagation;
* a single `WinDynamicFields` record whose fields are exactly the dynamic
  `WinHyp` obligations `p0`–`p12`, `aLk`, `aQ1`–`aQ4`, `aU3`, `aU4`,
  `aU4f`, and `aE`;
* `LinkedOn.winDynamicFields`, which constructs that record for every executed
  index from `LinkedOn + FixedHardware + FitsWindows`;
* `LinkedOn.winHyp_of_fields`, which combines the dynamic fields with the
  parent `LinkedOn.winStatic`;
* `LinkedOn.winHyp_family_proved` and `LinkedOn.pulseWindowsOn_proved`, ending
  in the parent `PulseWindowsOn.of_shared`.

The only remaining physical premise is the real-site input

```
  d : ∀ i < R.sched.length, R.PhaseInputs S qs i
```

It is an explicit hypothesis of the closed family.  It is not discharged by
the structural G17/G37 witnesses, and this file contains no `sorry`, no added
axioms, and no identity-site construction.

The static `WinHyp` fields come from `ParticipantWinStatic` and the
shared-scratch transition from `ParticipantScratch`, both imported above.
-/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open W1.Pieces W1.Frame
open Shor.VE2.Native.Participant.Tape

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

/-! ## Schedule bounds and fixed-hardware separation -/

/-- Every executed width is in the `FitsWindows` range. -/
theorem fits_getD_bounds {widths : List ℕ} (fit : FitsWindows widths)
    {j : ℕ} (hj : j < widths.length) :
    9 ≤ widths.getD j 0 ∧ widths.getD j 0 ≤ 27 := by
  have mem : widths.getD j 0 ∈ widths := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  exact fit.2 _ mem

/-- The corresponding bounds for the setup installed at an executed index. -/
theorem LinkedOn.width_bounds (h : R.LinkedOn S ws) (fit : FitsWindows R.sched)
    (hi : i < R.sched.length) :
    9 ≤ (S i).w.A.width ∧ (S i).w.A.width ≤ 27 := by
  rw [← (h.window i hi).width]
  exact fits_getD_bounds fit hi

/-- `FitsWindows` rules out the empty schedule. -/
theorem fits_length_pos (fit : FitsWindows R.sched) : 0 < R.sched.length := by
  by_contra hn
  have hz : R.sched.length = 0 := Nat.eq_zero_of_not_pos hn
  have he : R.sched = [] := List.length_eq_zero_iff.mp hz
  have ht := fit.1
  simp [he] at ht

/-- `FixedHardware` supplies the geometry of the original `Shape` fields
without requiring `R.sched = sched31`. -/
theorem LinkedOn.not_own (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.cat.qubits ++ R.hp.qubits) : ¬ (S i).w.own q := by
  intro ho
  apply LinkedOn.separation hw h hi hq
  simp only [compactWires, privateWires, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases ho with hd | hw' | hs | hf
  · rw [← Gate.ExtReg.ownedQubits_grow (S i).w.env.data 1] at hd
    rcases List.mem_append.mp hd with hd | hd <;> tauto
  · rcases List.mem_append.mp hw' with hw' | hw' <;> tauto
  · tauto
  · tauto

theorem LinkedOn.pg_operands (h : R.LinkedOn S ws) (hi : i < R.sched.length) :
    R.workQ = (S i).workQ ∧ R.dcQ = (S i).dcQ := by
  have w := h.window i hi
  unfold workQ dcQ
  rw [w.work, w.dc]
  exact ⟨rfl, rfl⟩

theorem LinkedOn.pg_disjoint (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    (R.cat.qubits ++ R.pgBits (S i)).Disjoint ((S i).workQ ++ (S i).dcQ) := by
  intro q hq hwq
  have w := h.window i hi
  have own : (S i).w.own q := by
    rcases List.mem_append.mp hwq with hm | hm
    · exact .inr (.inl ((S i).w.work_owned (List.mem_reverse.mp hm)))
    · exact .inl ((S i).w.dataGrow_owned (List.mem_reverse.mp hm))
  obtain ⟨u⟩ := w.signed
  rw [pgBits, w.bank, w.flag] at hq
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hc | ((((((((hp | hb) | hf) | ha) | hq') | hx) | hy) | hz) | he)
  · exact LinkedOn.not_own hw h hi (List.mem_append_left _ hc) own
  · exact LinkedOn.not_own hw h hi (List.mem_append_right _ hp) own
  · exact (S i).bank_own q hb own
  · subst q
    rcases List.mem_append.mp hwq with hm | hm
    · exact (S i).w.flag_not_work ((S i).w.work_owned (List.mem_reverse.mp hm))
    · exact (S i).w.flag_not_data ((S i).w.dataGrow_owned (List.mem_reverse.mp hm))
  · exact (S i).w.anc_not_own ha own
  · subst q; exact (S i).fq_own own
  · exact (u.ws_out _ (by simp [hx])).1 own
  · exact (u.ws_out _ (by simp [hy])).1 own
  · exact (u.ws_out _ (by simp [hz])).1 own
  · exact (S i).w.A_not_own he own

/-- The QFT/frame `SiteOff` facts used by `p3`, `p4`, `p6`, and `p9`. -/
theorem LinkedOn.pg_off (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {g : LowGate} (hg : g ∈ pgSteps (S i)) :
    Compose.SiteOff qs g (R.cat.qubits ++ R.pgBits (S i)) := by
  have disj := LinkedOn.pg_disjoint hw h hi
  have work := GradFrame.pg_off (qs := qs) (ws := (S i).workQ)
    (T := R.cat.qubits ++ R.pgBits (S i))
    (fun _ hq hm => disj hq (List.mem_append_left _ hm)) (S i).p
  have dc := GradFrame.pg_off (qs := qs) (ws := (S i).dcQ)
    (T := R.cat.qubits ++ R.pgBits (S i))
    (fun _ hq hm => disj hq (List.mem_append_right _ hm)) (S i).p
  simp only [pgSteps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact work.2
  · exact dc.1
  · exact dc.2
  · exact work.1

theorem LinkedOn.pg_prepared (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {g : LowGate} (hg : g ∈ pgSteps (S i))
    {bankValue : ℕ → ℕ} {ψ : qs.State}
    (hc : GradFrame.Prepared R.cat (R.pgScratch (S i) qs bankValue) ψ) :
    GradFrame.Prepared R.cat (R.pgScratch (S i) qs bankValue)
      (LowerGateClass.evalL g ψ) :=
  hc.low (LinkedOn.pg_off hw h hi hg) (pgScratch_reads R (S i) bankValue)

/-- Site identities and the arbitrary-predicate diagonal frame. -/
theorem LinkedOn.siteFrame (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (d : R.PhaseInputs S qs i) : R.SiteFrame S qs i := by
  have w := h.window i hi
  refine ⟨by rw [w.site1, w.site2, w.site5], ?_⟩
  intro g hg Q φ hφ
  rw [← w.site1, ← w.site2, ← w.site5] at hg
  exact d.preserves hg hφ

/-- The next-QFT preimage form needed by `p2`, `p5`, and `p10`. -/
theorem LinkedOn.site_step (_hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {g : LowGate} (hg : g ∈ [(S i).site1, (S i).site2, (S i).site5])
    {Q : qs.Basis → Prop} {χ : qs.State}
    (hc : CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b) χ) :
    CleanClosure (fun b => RegEncoding.toNat R.cat b = 0 ∧ Q b)
        (LowerGateClass.evalL g χ) ∧
      LowerGateClass.evalL g (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
        LowerGateClass.evalL (Grad.prepGrad R.cat) (LowerGateClass.evalL g χ) := by
  have f := LinkedOn.siteFrame h hi d
  refine ⟨f.preserves g hg hc, ?_⟩
  rw [← f.same] at hg
  obtain ⟨_, e, ind⟩ := d.catalyst hg
  exact (GradFrame.site_step e ind hc).2

/-! ## Bank, boundary, and erase propagation -/

private theorem scratch_sub (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    R.scratchWires S i ⊆ R.pgBits (S i) := by
  intro q hq
  simp only [scratchWires, auxScratch, pgBits, List.mem_append, List.mem_cons] at hq ⊢
  tauto

private theorem LinkedOn.pg_cat_free (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) : (R.pgBits (S i)).Disjoint R.cat.qubits := by
  intro q hq hc
  have w := h.window i hi
  have hp : q ∉ R.hp.qubits := fun hm =>
    (List.nodup_append.mp hw.nodup).2.2 _ (List.mem_append_left _ (List.mem_append_right _ hc)) _ hm rfl
  apply LinkedOn.separation hw h hi (List.mem_append_left _ hc)
  rw [pgBits, w.bank, w.flag] at hq
  simp only [compactWires, privateWires, List.mem_append, List.mem_cons] at hq ⊢
  tauto

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem LinkedOn.pg_write_cat (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (f : ℕ → ℕ) (b : qs.Basis) (k : ℕ)
    (hb : R.pgScratch (S i) qs f b) :
    R.pgScratch (S i) qs f (RegEncoding.writeNat R.cat k b) :=
  pgScratch_reads R (S i) f b _ (fun q hq => agree_writeNat R.cat k b q
    (LinkedOn.pg_cat_free hw h hi hq)) hb

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem LinkedOn.pg_write_bank (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {f g : ℕ → ℕ} (b : qs.Basis)
    (hb : R.pgScratch (S i) qs f b)
    (hv : g (RegEncoding.toNat (S i).w.A b) < ASize (S i).bank) :
    R.pgScratch (S i) qs g
      (RegEncoding.writeNat (S i).bank (g (RegEncoding.toNat (S i).w.A b)) b) := by
  have w := h.window i hi
  obtain ⟨u⟩ := w.signed
  have hp : R.hp.qubits.Disjoint (S i).bank.qubits := fun _ hq hbk =>
    LinkedOn.separation hw h hi (List.mem_append_right _ hq) (by simp [compactWires, hbk])
  have hf : R.flag ∉ (S i).bank.qubits := by
    rw [w.flag]
    exact fun hq => (S i).bank_own _ hq own_f
  unfold pgScratch Setup.U4Clean at hb ⊢
  rw [w.bank, RegEncoding.toNat_writeNat_of_lt _ _ _ hv,
    W1.Lookup.toNat_writeNat_disjoint (S i).bank_A.symm,
    W1.Lookup.toNat_writeNat_disjoint hp, RegEncoding.bit_writeNat_out _ _ _ _ hf,
    W1.Lookup.toNat_writeNat_disjoint (S i).bank_anc.symm,
    RegEncoding.bit_writeNat_out _ _ _ _ (S i).fq_bank,
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).acc)
      (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).pad)
      (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1),
    W1.Lookup.toNat_writeNat_disjoint (r := (S i).car)
      (fun _ hq => (u.ws_out _ (by simp [hq])).2.2.2.1)]
  exact ⟨hb.1, rfl, hb.2.2⟩

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem LinkedOn.erase_ket (_hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (b : qs.Basis)
    (hb : R.pgScratch (S i) qs (S i).B b) : (S i).sf_P qs b := by
  refine ⟨?_, hb.2.2.2.1, hb.2.2.2.2.1⟩
  rw [← (h.window i hi).bank]
  exact hb.2.1

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem lease_zero {b : qs.Basis} {r : Reg}
    (hp : RegEncoding.toNat R.hp b = 0) (hr : r.qubits ⊆ R.hp.qubits) :
    RegEncoding.toNat r b = 0 :=
  W1.Setup.toNat_zero_of_bits r fun q hq => W1.Setup.bits_zero_of_toNat_zero _ hp q (hr hq)

-- The clean inputs of both lookup implementations.
omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem LinkedOn.win_lookup_domain (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 1 φ) : CleanClosure (fun b =>
      RegEncoding.toNat (S i).bank b = 0 ∧
      RegEncoding.toNat (R.hp.take (R.sched.getD i 0 - R.k - 1)) b = 0 ∧
      RegEncoding.toNat (S i).w.anc b = 0) φ := by
  rw [R.winInv_empty S i 1 (by decide)] at hφ
  have hc := Prep.cc (LinkedOn.pg_write_cat hw h hi (fun _ => 0)) hφ
  rw [← (h.window i hi).bank]
  exact W1.Step.cc_mono (fun _ hb => ⟨hb.2.1,
    lease_zero hb.1 (fun _ ht => List.mem_of_mem_take ht), hb.2.2.2.1⟩) hc

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem LinkedOn.win_p11z (_hw : R.FixedHardware) (_h : R.LinkedOn S ws)
    (_hi : i < R.sched.length) : R.winInv qs S i 12 0 :=
  Boundary.zero R S i

-- The loaded state meets P19's domain and both native erase leases.
omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem LinkedOn.win_aE (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 11 φ) :
    CleanClosure (fun b => (S i).sf_P qs b ∧
      RegEncoding.toNat (R.eOh (R.sched.getD i 0)) b = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) b = 0) φ := by
  rw [R.winInv_loaded S i 11 (by decide)] at hφ
  have hc := Prep.cc (LinkedOn.pg_write_cat hw h hi (S i).B) hφ
  exact W1.Step.cc_mono (fun b hb => ⟨LinkedOn.erase_ket hw h hi b hb,
    lease_zero hb.1 (fun _ ht => List.mem_of_mem_take ht),
    lease_zero hb.1 (fun _ ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))⟩) hc

private theorem boundary_H {r : Reg}
    (hd : ∀ q ∈ r.qubits, q ∉ R.cat.qubits ∧ q ∉ R.scratchWires S i)
    {φ : qs.State} (hφ : R.Boundary qs S i φ) :
    R.Boundary qs S i (qs.eval (H_reg r) φ) := by
  refine GradFrame.Prepared.gate (Q := R.Scratch qs S i) (H_reg_noIdeal r) ?_ ?_ hφ
  · intro q hq hm
    simp only [Gate.support, H_reg_reads, List.append_nil] at hm
    exact (hd q (H_reg_writes _ hm)).1 hq
  · intro x y he
    rw [scratch_iff, scratch_iff]
    exact forall_congr' fun q => forall_congr' fun hq => by
      rw [he q (fun hw' => (hd q (H_reg_writes _ hw')).2 hq)]

private theorem LinkedOn.boundary_work (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {φ : qs.State}
    (hφ : R.Boundary qs S i φ) : R.Boundary qs S i (qs.eval (S i).w.GH φ) := by
  refine boundary_H (r := (S i).w.env.work.active) ?_ hφ
  intro q hq
  have hw' : q ∈ (S i).workQ ++ (S i).dcQ :=
    List.mem_append_left _ (List.mem_reverse.mpr hq)
  exact ⟨fun hc => LinkedOn.pg_disjoint hw h hi (List.mem_append_left _ hc) hw',
    fun hs => LinkedOn.pg_disjoint hw h hi
      (List.mem_append_right _ (scratch_sub R S i hs)) hw'⟩

theorem LinkedOn.win_p0 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 0 φ) :
    R.winInv qs S i 1 (qs.eval (S i).w.GH (qs.eval (H_reg (S i).w.A) φ)) := by
  refine LinkedOn.boundary_work hw h hi (boundary_H ?_ hφ)
  intro q hq
  rw [← (h.window i hi).addr] at hq
  exact LinkedOn.pool_free hw h hi (List.mem_of_mem_take hq)

theorem LinkedOn.win_p12 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 12 φ) :
    R.winInv qs S i 13 (qs.eval (Gate.adj (S i).w.GH) φ) := by
  have he : qs.eval (Gate.adj (S i).w.GH) φ = qs.eval (S i).w.GH φ := by
    conv_lhs => rw [← Hreg_invol (S i).w.env.work.active φ]
    exact GateSemanticsCore.eval_adj_apply _ _
  rw [he]
  exact LinkedOn.boundary_work hw h hi hφ

omit [MeasureClass qs] in
private theorem LinkedOn.bank_step (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (G : Gate) (f g : ℕ → ℕ)
    (fit : ∀ b : qs.Basis, g (RegEncoding.toNat (S i).w.A b) < ASize (S i).bank)
    (ket : ∀ b : qs.Basis, R.pgScratch (S i) qs f b → qs.eval G (qs.ket b) =
      qs.ket (RegEncoding.writeNat (S i).bank (g (RegEncoding.toNat (S i).w.A b)) b))
    {φ : qs.State} (hφ : Prep qs R.cat (R.pgScratch (S i) qs f) φ) :
    Prep qs R.cat (R.pgScratch (S i) qs g) (qs.eval G φ) := by
  have hd : (S i).bank.qubits.Disjoint R.cat.qubits := fun _ hb hc =>
    LinkedOn.separation hw h hi (List.mem_append_left _ hc) (by simp [compactWires, hb])
  have ha : (S i).w.A.qubits.Disjoint R.cat.qubits := fun _ hq hc =>
    LinkedOn.separation hw h hi (List.mem_append_left _ hc) (by simp [compactWires, hq])
  obtain ⟨χ, hχ, rfl⟩ := hφ
  refine ⟨qs.eval G χ, ?_⟩
  induction hχ with
  | zero =>
      simp only [QSemantics.eval_zero, MGate.lowGate_evalL_zero_state, and_true]
      exact .zero
  | add _ _ x y =>
      simp only [LowerGateClass.evalL_add, QSemantics.eval_add, x.2, y.2, and_true]
      exact .add x.1 y.1
  | smul a _ x =>
      simp only [LowerGateClass.evalL_smul, QSemantics.eval_smul, x.2, and_true]
      exact .smul a x.1
  | ket b hb =>
      have hz : RegEncoding.toNat R.cat (RegEncoding.writeNat (S i).bank
          (g (RegEncoding.toNat (S i).w.A b)) b) = 0 :=
        (W1.Lookup.toNat_writeNat_disjoint hd.symm _ b).trans hb.1
      rw [ket b hb.2]
      refine ⟨.ket _ ⟨hz, LinkedOn.pg_write_bank hw h hi b hb.2 (fit b)⟩, ?_⟩
      rw [Reference.ve_p8_prep qs R.cat b hb.1,
        Reference.ve_p8_prep qs R.cat _ hz]
      unfold Grad.gradState
      rw [Grad.sf_eval_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [QSemantics.eval_smul, ket _ (LinkedOn.pg_write_cat hw h hi f b k hb.2),
        W1.Lookup.toNat_writeNat_disjoint ha,
        RegEncoding.writeNat_comm_of_disjoint _ R.cat hd]

/-- P5 lookup, retaining the full bank/address correlation. -/
theorem LinkedOn.win_p1 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 1 φ) : R.winInv qs S i 2 (qs.eval (S i).qroamG φ) := by
  rw [R.winInv_empty S i 1 (by decide)] at hφ
  rw [R.winInv_loaded S i 2 (by decide)]
  refine LinkedOn.bank_step hw h hi _ (fun _ => 0) (S i).B ?_ ?_ hφ
  · intro b
    rw [(S i).sf_N1_junk qs b]
    exact (S i).sf_J_lt qs b
  · intro b hb
    rw [(S i).sf_N1_junk qs b]
    apply (S i).sf_N2a qs b
    rw [Setup.sf_Z0, ← (h.window i hi).bank]
    exact ⟨hb.2.1, hb.2.2.2.1⟩

/-- P19 uncompute on the loaded domain, with the branch scalar left arbitrary. -/
theorem LinkedOn.win_p11 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (a : ℂ) (φ : qs.State)
    (hφ : R.winInv qs S i 11 φ) :
    R.winInv qs S i 12 (a • qs.eval (Gate.adj (S i).qroamG) φ) := by
  rw [R.winInv_loaded S i 11 (by decide)] at hφ
  rw [R.winInv_empty S i 12 (by decide)]
  exact Boundary.smul a (LinkedOn.bank_step hw h hi _ (S i).B (fun _ => 0)
    (fun _ => by simp [ASize])
    (fun b hb => (S i).sf_N3_adj qs b (LinkedOn.erase_ket hw h hi b hb)) hφ)

/-! ## Exact compact phase-site and QFT frames -/

private theorem win_site (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    {g : LowGate} (hg : g ∈ [(S i).site1, (S i).site2, (S i).site5]) :
    ∀ φ, Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) φ →
      Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false)
        (LowerGateClass.evalL g φ) := by
  rintro _ ⟨χ, hc, rfl⟩
  exact ⟨LowerGateClass.evalL g χ, LinkedOn.site_step hw h hi d hg hc⟩

private theorem win_pg (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {g : LowGate} (hg : g ∈ pgSteps (S i)) :
    ∀ φ, Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false) φ →
      Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false)
        (LowerGateClass.evalL g φ) := by
  rw [winJ_flag_eq_pgScratch]
  exact fun _ hc => LinkedOn.pg_prepared hw h hi hg hc

theorem LinkedOn.win_p2 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 2 φ →
      R.winInv qs S i 3 (LowerGateClass.evalL (S i).site1 φ) :=
  win_site hw h hi d (g := (S i).site1) (by simp)

theorem LinkedOn.win_p3 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 3 φ →
      R.winInv qs S i 4
        (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ) :=
  win_pg hw h hi (g := .adj (GradQFT.pgQFT (S i).workQ (S i).p)) (by simp [pgSteps])

theorem LinkedOn.win_p4 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 4 φ →
      R.winInv qs S i 5
        (LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ) :=
  win_pg hw h hi (g := GradQFT.pgQFT (S i).dcQ (S i).p) (by simp [pgSteps])

theorem LinkedOn.win_p5 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 5 φ →
      R.winInv qs S i 6 (LowerGateClass.evalL (S i).site2 φ) :=
  win_site hw h hi d (g := (S i).site2) (by simp)

theorem LinkedOn.win_p6 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 6 φ →
      R.winInv qs S i 7
        (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ) :=
  win_pg hw h hi (g := .adj (GradQFT.pgQFT (S i).dcQ (S i).p)) (by simp [pgSteps])

theorem LinkedOn.win_p9 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 9 φ →
      R.winInv qs S i 10
        (LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ) :=
  win_pg hw h hi (g := GradQFT.pgQFT (S i).workQ (S i).p) (by simp [pgSteps])

theorem LinkedOn.win_p10 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (d : R.PhaseInputs S qs i) :
    ∀ φ, R.winInv qs S i 10 φ →
      R.winInv qs S i 11 (LowerGateClass.evalL (S i).site5 φ) :=
  win_site hw h hi d (g := (S i).site5) (by simp)

/-! ## Flag propagation and the U4 correction -/

theorem LinkedOn.piece_cat (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {G : Gate}
    (hg : (S i).w.piece (S i).w.flag G) : R.cat.qubits.Disjoint G.support := by
  intro q hq hs
  apply LinkedOn.not_own hw h hi (List.mem_append_left _ hq)
  rcases W1.Pieces.Piece.support hg q hs with ho | rfl
  · exact ho
  · exact W1.Pieces.own_f

theorem LinkedOn.piece_comm (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {G : Gate}
    (hg : (S i).w.piece (S i).w.flag G) (χ : qs.State) :
    qs.eval G (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat) (qs.eval G χ) :=
  GradFrame.gate_comm hg.1 (LinkedOn.piece_cat hw h hi hg) χ

theorem LinkedOn.flag_cat (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) : (S i).w.flag ∉ R.cat.qubits :=
  fun hm => LinkedOn.not_own hw h hi (List.mem_append_left _ hm) W1.Pieces.own_f

private def held (R : RunLayout) (s : Setup η) :=
  R.cat.qubits ++ R.hp.qubits ++ R.bank.qubits ++ s.w.anc.qubits ++ [s.fq] ++
    s.acc.qubits ++ s.pad.qubits ++ s.car.qubits ++ s.w.A.qubits

private theorem held_flag (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    (held R (S i)).Disjoint (qubitReg (S i).w.flag).qubits := by
  intro q hm hq
  have own : (S i).w.own q := Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hq)))
  obtain ⟨u⟩ := (h.window i hi).signed
  rw [held, (h.window i hi).bank] at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with (((((((hc | hp) | hb) | ha) | hf) | hu) | hu) | hu) | ha
  · exact LinkedOn.not_own hw h hi (List.mem_append_left _ hc) own
  · exact LinkedOn.not_own hw h hi (List.mem_append_right _ hp) own
  · exact (S i).bank_own q hb own
  · exact (S i).w.anc_not_own ha own
  · exact (S i).fq_own (hf ▸ own)
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (S i).w.A_not_own ha own

private theorem held_dc (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    (held R (S i)).Disjoint ((S i).w.env.data.grow 1).active.qubits := by
  intro q hm hq
  refine LinkedOn.pg_disjoint hw h hi (a := q) ?_
    (List.mem_append_right _ (List.mem_reverse.mpr hq))
  simp only [held, pgBits, List.mem_append] at hm ⊢
  tauto

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem keep {r : Reg} (hd : (held R (S i)).Disjoint r.qubits)
    (x : qs.Basis) (v : ℕ)
    (hx : RegEncoding.toNat R.cat x = 0 ∧ R.winJ qs S i x) :
    RegEncoding.toNat R.cat (RegEncoding.writeNat r v x) = 0 ∧
      R.winJ qs S i (RegEncoding.writeNat r v x) := by
  have same (t : Reg) (ht : t.qubits ⊆ held R (S i)) :
      RegEncoding.toNat t (RegEncoding.writeNat r v x) = RegEncoding.toNat t x :=
    W1.Lookup.toNat_writeNat_disjoint (fun _ h => hd (ht h)) v x
  unfold winJ Setup.U4Clean
  rw [same R.cat (by intro q h; simp [held, h]),
    same R.hp (by intro q h; simp [held, h]),
    same R.bank (by intro q h; simp [held, h]),
    same (S i).w.A (by intro q h; simp [held, h]),
    same (S i).w.anc (by intro q h; simp [held, h]),
    RegEncoding.bit_writeNat_out _ _ _ _ (hd (by simp [held] : (S i).fq ∈ held R (S i))),
    same (S i).acc (by intro q h; simp [held, h]),
    same (S i).pad (by intro q h; simp [held, h]),
    same (S i).car (by intro q h; simp [held, h])]
  exact hx

private theorem LinkedOn.flag_support (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    R.cat.qubits.Disjoint (Gate.H (S i).w.flag).support := by
  intro q hq hw'
  simp only [Gate.support, Gate.writes, Gate.reads, List.append_nil,
    List.mem_singleton] at hw'
  exact LinkedOn.not_own hw h hi (List.mem_append_left _ hq) (.inr (.inr (.inr hw')))

private theorem prep_miss (cat : Reg) {q : ℕ} (hq : q ∉ cat.qubits) :
    q ∉ (Grad.prepGrad cat).lowFootprint := by
  have aux (j : ℕ) (hj : j ≤ cat.width) :
      q ∉ (Grad.sf_pre cat j).lowFootprint := by
    induction j with
    | zero => simp [Grad.sf_pre, LowGate.lowFootprint]
    | succ j ih =>
        have ne : q ≠ W1.Lookup.qAt cat j :=
          fun e => hq (e.symm ▸ W1.Lookup.qAt_mem cat hj)
        simp [Grad.sf_pre_succ, Grad.sf_step, LowGate.lowFootprint, ih (by omega), ne]
  exact aux cat.width le_rfl

private theorem LinkedOn.reset_comm (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (z : Bool) (χ : qs.State) :
    measureResetBranch (S i).w.flag z (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat)
        (measureResetBranch (S i).w.flag z χ) := by
  have miss : (S i).w.flag ∉ R.cat.qubits := LinkedOn.flag_cat hw h hi
  have proj := Shor.Readout.lowGate_commProj (qs := qs)
    (Grad.prepGrad R.cat) (prep_miss _ miss)
  have dx : R.cat.qubits.Disjoint (Gate.X (S i).w.flag).support :=
    LinkedOn.flag_support hw h hi
  cases z <;> simp only [measureResetBranch, Bool.false_eq_true, ite_false, ite_true,
    ← proj _ _, GradFrame.gate_comm (G := Gate.X _) rfl dx]

theorem LinkedOn.flag_p7 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hc : R.winInv qs S i 7 φ) :
    R.winInv qs S i 8 (qs.eval (S i).w.G3 φ) := by
  change Prep qs R.cat
    (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ at hc
  change Prep qs R.cat (R.winJ qs S i) _
  refine Prep.map _ (LinkedOn.piece_comm hw h hi
    ((S i).w.piece_G3 (S i).w.flag)) (fun χ hχ => ?_) hc
  refine cc_map_of_ket (qs.eval (S i).w.G3) (qs.eval_add _) (qs.eval_smul _)
    (fun x hx => ?_) hχ
  have hf : RegEncoding.toNat (qubitReg (S i).w.flag) x = 0 := by
    rw [sf_toNat_qubitReg, ← (h.window i hi).flag, hx.2.2]
    rfl
  have out : QubitOutside (S i).w.flag ((S i).w.env.data.grow 1).active :=
    fun hq => (S i).w.flag_not_data ((S i).w.dataGrow_owned hq)
  rw [W1.Setup.G3, eval_step3_clean_ket (qs := qs) _ _ _ _ x out hf]
  exact .ket _ (keep (held_flag hw h hi) _ _
    (keep (held_dc hw h hi) _ _ ⟨hx.1, hx.2.1⟩))

theorem LinkedOn.flag_p8 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hc : R.winInv qs S i 8 φ) :
    R.winIa qs S i (qs.eval (Gate.H (S i).w.flag) φ) := by
  change Prep qs R.cat (R.winJ qs S i) φ at hc
  refine Prep.map _ (GradFrame.gate_comm (G := Gate.H _) rfl
    (LinkedOn.flag_support hw h hi)) (fun χ hχ => ?_) hc
  refine cc_map_of_ket (qs.eval (Gate.H (S i).w.flag)) (qs.eval_add _)
    (qs.eval_smul _) (fun x hx => ?_) hχ
  rw [HadamardSemantics.eval_H_ket]
  exact .smul _ (.add (.ket _ (keep (held_flag hw h hi) x 0 hx))
    (.smul _ (.ket _ (keep (held_flag hw h hi) x 1 hx))))

theorem LinkedOn.flag_p8m (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State) (z : Bool)
    (hc : R.winIa qs S i φ) :
    R.winIb qs S i z (measureResetBranch (S i).w.flag z φ) := by
  refine Prep.map _ (LinkedOn.reset_comm hw h hi z) (fun χ hχ => ?_) hc
  refine cc_map_of_ket _ (Shor.Readout.measureResetBranch_add_loc _ _)
    (Shor.Readout.measureResetBranch_smul_loc _ _) (fun x hx => ?_) hχ
  rw [sf_mrb_ket]
  split
  · have hz := keep (held_flag hw h hi) x 0 hx
    refine .ket _ ⟨hz.1, hz.2, ?_⟩
    rw [(h.window i hi).flag, sf_bit_setq_self _ 0 (by decide)]
    rfl
  · exact .zero

private def pred4 (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    (b : qs.Basis) :=
  U4.u4Pred s.w.env.N (regSize s.w.env.work.active) s.g
    (RegEncoding.toNat (s.w.env.data.grow 1).active b)
    (RegEncoding.toNat s.w.env.work.active b)

private theorem correction_ket (u : (S i).U4Inst) (b : qs.Basis)
    (hb : (S i).U4Clean qs b)
    (hf : RegEncoding.bit (S i).w.flag b = false) :
    LowerGateClass.evalL (u4G (S i)) (qs.ket b) =
      (if pred4 (S i) qs b then (-1 : ℂ) else 1) • qs.ket b := by
  have out (r : Reg) (hr : r.qubits ⊆ (S i).w.env.work.active.qubits ++
      ((S i).w.env.data.grow 1).active.qubits ++ (S i).acc.qubits ++
      (S i).pad.qubits ++ (S i).car.qubits) :
      r.qubits.Disjoint (qubitReg (S i).w.flag).qubits := by
    intro q hq hflag
    exact u.flag_out (List.mem_singleton.mp hflag ▸ hr hq)
  have stable (x : qs.Basis) (v : ℕ) (hx : (S i).U4Clean qs x) :
      (S i).U4Clean qs (RegEncoding.writeNat (qubitReg (S i).w.flag) v x) := by
    unfold Setup.U4Clean
    rw [W1.Lookup.toNat_writeNat_disjoint
        (out (S i).acc (by intro q h; simp [h])),
      W1.Lookup.toNat_writeNat_disjoint
        (out (S i).pad (by intro q h; simp [h])),
      W1.Lookup.toNat_writeNat_disjoint
        (out (S i).car (by intro q h; simp [h]))]
    exact hx
  have indep (x : qs.Basis) (v : ℕ) :
      pred4 (S i) qs (RegEncoding.writeNat (qubitReg (S i).w.flag) v x) =
        pred4 (S i) qs x := by
    unfold pred4
    rw [W1.Lookup.toNat_writeNat_disjoint
        (out ((S i).w.env.data.grow 1).active (by intro q h; simp [h])),
      W1.Lookup.toNat_writeNat_disjoint
        (out (S i).w.env.work.active (by intro q h; simp [h]))]
  have xorLaw (x : qs.Basis) (hx : (S i).U4Clean qs x) :
      qs.eval (S i).sU4 (qs.ket x) =
        qs.ket (RegEncoding.writeNat (qubitReg (S i).w.flag)
          (if RegEncoding.bit (S i).w.flag x = pred4 (S i) qs x then 0 else 1) x) := by
    rw [signed_of_instance u x hx]
    unfold pred4
    cases RegEncoding.bit (S i).w.flag x <;>
      cases U4.u4Pred (S i).w.env.N (regSize (S i).w.env.work.active) (S i).g
        (RegEncoding.toNat ((S i).w.env.data.grow 1).active x)
        (RegEncoding.toNat (S i).w.env.work.active x) <;> rfl
  have reset : sf_setq (S i).w.flag 0 b = b := by
    have zero : RegEncoding.toNat (qubitReg (S i).w.flag) b = 0 := by
      rw [sf_toNat_qubitReg, hf]
      rfl
    rw [sf_setq, ← zero, RegEncoding.writeNat_toNat]
  have e := sf4_corr_w0 (qs := qs) (S i).L (S i).L_adm (S i).w.flag
    (S i).sU4 (S i).sU4_classical (pred4 (S i) qs) ((S i).U4Clean qs)
    stable indep xorLaw b hb
  rw [reset] at e
  exact e

private theorem LinkedOn.correction_comm (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (hi : i < R.sched.length) (χ : qs.State) :
    LowerGateClass.evalL (u4G (S i))
        (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat)
        (LowerGateClass.evalL (u4G (S i)) χ) := by
  obtain ⟨u⟩ := (h.window i hi).signed
  have good := (S i).sf_C2_good_sU4 u
  have disj : R.cat.qubits.Disjoint (S i).sU4.support := by
    intro q hq hs
    have hc : q ∈ R.cat.qubits ++ R.hp.qubits := List.mem_append_left _ hq
    rcases good.2.1 q hs with ho | hj | hw'
    · exact LinkedOn.not_own hw h hi hc ho
    · rw [← (S i).word0] at hj
      have hb : q ∈ (S i).bank.qubits :=
        List.mem_of_mem_drop (List.mem_of_mem_take hj)
      exact LinkedOn.separation hw h hi hc (by simp [compactWires, hb])
    · apply LinkedOn.separation hw h hi hc
      simp only [compactWires, privateWires, List.mem_append, List.mem_cons] at hw' ⊢
      tauto
  have dx : R.cat.qubits.Disjoint (Gate.X (S i).w.flag).support := by
    intro q hq hs
    simp [Gate.support, Gate.writes, Gate.reads] at hs
    exact LinkedOn.flag_cat hw h hi (hs ▸ hq)
  have dh : R.cat.qubits.Disjoint (Gate.H (S i).w.flag).support := dx
  have hx (φ : qs.State) :
      LowerGateClass.evalL (lowC (S i).L (Gate.X (S i).w.flag) trivial) φ =
        qs.eval (Gate.X (S i).w.flag) φ := LowerGateClass.evalL_X _ _
  simp only [u4G, LowerGateClass.evalL_seq, hx,
    evalL_lowC (S i).L_adm, LowerGateClass.evalL_H]
  rw [GradFrame.gate_comm (G := Gate.X _) rfl dx,
    GradFrame.gate_comm (G := Gate.H _) rfl dh,
    GradFrame.gate_comm good.1 disj,
    GradFrame.gate_comm (G := Gate.H _) rfl dh,
    GradFrame.gate_comm (G := Gate.X _) rfl dx]

theorem LinkedOn.correction_prepared (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    {Q : qs.Basis → Prop}
    (clean : ∀ x, Q x → (S i).U4Clean qs x ∧
      RegEncoding.bit (S i).w.flag x = false)
    {φ : qs.State} (hφ : Prep qs R.cat Q φ) :
    Prep qs R.cat Q (LowerGateClass.evalL (u4G (S i)) φ) := by
  obtain ⟨u⟩ := (h.window i hi).signed
  refine Prep.map _ (LinkedOn.correction_comm hw h hi) (fun χ hc => ?_) hφ
  refine cc_map_of_ket _ (LowerGateClass.evalL_add _)
    (LowerGateClass.evalL_smul _) (fun x hx => ?_) hc
  obtain ⟨hu, hf⟩ := clean x hx.2
  rw [correction_ket u x hu hf]
  exact .smul _ (.ket _ hx)

theorem LinkedOn.flagSteps (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) : R.FlagSteps S i qs := by
  refine ⟨LinkedOn.flag_p7 hw h hi, LinkedOn.flag_p8 hw h hi,
    LinkedOn.flag_p8m hw h hi, ?_, ?_, fun _ hφ => hφ⟩
  · exact fun _ => ⟨0, .zero, (MGate.lowGate_evalL_zero_state _).symm⟩
  · intro φ hφ
    change Prep qs R.cat
      (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ at hφ
    refine LinkedOn.correction_prepared hw h hi (fun x hx => ⟨hx.1.2.2.2.2, ?_⟩) hφ
    rw [← (h.window i hi).flag]
    exact hx.2

/-! ## Native agreement fields -/

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem take_hp_zero (k : ℕ) {x : qs.Basis}
    (hx : RegEncoding.toNat R.hp x = 0) :
    RegEncoding.toNat (R.hp.take k) x = 0 :=
  W1.Setup.toNat_zero_of_bits _ fun q hq =>
    W1.Setup.bits_zero_of_toNat_zero _ hx q (List.mem_of_mem_take hq)

private theorem cat_hp_hw (hw : R.FixedHardware) :
    R.cat.qubits.Disjoint R.hp.qubits := by
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  intro q hc hp
  exact hp_disj hB
    (mem_main.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))) hp

theorem LinkedOn.win_aLk (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (fit : FitsWindows R.sched) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 1 φ →
      LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ =
          qs.eval (S i).qroamG φ ∧
        AndOK (R.lookupP i (R.sched.getD i 0)) φ := by
  have w := h.window i hi
  obtain ⟨_, haV, ht, loAnc, hiAnc, loBank, hiBank⟩ := (S i).sf_N1_layout
  have sep : ((S i).w.A.qubits ++ (S i).bank.qubits).Disjoint
      (R.hp.take (R.sched.getD i 0 - R.k - 1)).qubits := by
    intro q hq ht'
    apply LinkedOn.separation hw h hi
      (List.mem_append_right _ (List.mem_of_mem_take ht'))
    rcases List.mem_append.mp hq with ha | hb
    · simp [compactWires, ha]
    · simp [compactWires, hb]
  rw [(S i).A_split, List.disjoint_append_left, List.disjoint_append_left] at sep
  have hc := fits_getD_bounds fit hi
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  have hp := hB.hp
  refine aLk_of (sf_C3 qs) R i (S i) (R.winInv qs S i 1) w.hi w.lo w.bank
    w.word w.table (S i).Alo_Ahi.symm hiBank sep.1.2 loBank sep.1.1 sep.2
    hiAnc loAnc (S i).bank_anc (S i).bank_width ?_ ?_ haV ht
    (LinkedOn.win_lookup_domain hw h hi)
  · have hpool : R.pool.width = 27 := hB.pool
    have hk : R.k = 7 := hB.k
    have hp' : 16395 ≤ R.hp.width := hp
    rw [← w.hi, Ahi, A, width_drop, width_take, width_take, hpool, hk,
      min_eq_left (by omega : R.sched.getD i 0 ≤ 27),
      min_eq_left (by omega : R.sched.getD i 0 - 7 - 1 ≤ R.hp.width)]
    omega
  · have hk : R.k = 7 := hB.k
    have hp' : 16395 ≤ R.hp.width := hp
    rw [width_take, hk,
      min_eq_left (by omega : R.sched.getD i 0 - 7 - 1 ≤ R.hp.width)]
    omega

private theorem LinkedOn.win_qft (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (ws' : List ℕ)
    (hw' : ws' = (S i).workQ ∨ ws' = (S i).dcQ) {φ : qs.State}
    (hφ : Prep qs R.cat
      (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ) :
    (LowerGateClass.evalL (NProg.coh (R.qftP ws')) φ =
        LowerGateClass.evalL (GradQFT.pgQFT ws' (S i).p) φ ∧
      AndOK (R.qftP ws') φ) ∧
    (LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP ws'))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT ws' (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP ws')) φ) := by
  have w := h.window i hi
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  have hs : ws'.Nodup ∧ 1 ≤ ws'.length := by
    have hwlen : R.work.qubits.length = 2106 := len_work (R := B) hB
    have hdlen : R.dc.length = 2049 := len_dc (R := B) hB
    rw [← (LinkedOn.pg_operands h hi).1, ← (LinkedOn.pg_operands h hi).2] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨List.nodup_reverse.mpr R.work.nodup, by simp [workQ, hwlen]⟩
    · have hd : R.dc.Nodup := by rw [w.dc]; exact Reg.nodup _
      exact ⟨List.nodup_reverse.mpr hd, by simp [dcQ, hdlen]⟩
  have sep : ws'.Disjoint (R.cat.qubits ++ R.pgBits (S i)) := by
    intro q hq hc
    apply LinkedOn.pg_disjoint hw h hi hc
    rcases hw' with rfl | rfl
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  let hel := R.hp.take (R.p - 2)
  have nd : (ws' ++ R.cat.qubits ++ hel.qubits).Nodup := by
    refine List.Nodup.append (List.Nodup.append hs.1 R.cat.nodup
      (fun _ hq hc => sep hq (List.mem_append_left _ hc))) hel.nodup ?_
    intro q hq ht'
    have hp : q ∈ R.hp.qubits := List.mem_of_mem_take ht'
    rcases List.mem_append.mp hq with hwq | hc
    · exact sep hwq (List.mem_append_right _ (by simp [pgBits, hp]))
    · exact cat_hp_hw hw hc hp
  have hh : hel.width = R.p - 2 := by
    have hp' : 16395 ≤ R.hp.width := hB.hp
    unfold hel
    rw [width_take, hB.p, min_eq_left (by omega : 31 - 2 ≤ R.hp.width)]
  rw [← w.precision]
  exact aQ_of (nativeQFTGrad_proof qs) ⟨ws', hs.1⟩ R.cat hel R.p hs.2
    (by rw [hB.p]; decide) (by rw [hB.p, hB.cat]; decide) hh nd
    (fun _ hx => take_hp_zero _ hx.1.1) hφ

theorem LinkedOn.win_aQ1 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 3 φ) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.workQ))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.workQ)) φ := by
  rw [(LinkedOn.pg_operands h hi).1]
  exact (LinkedOn.win_qft hw h hi _ (.inl rfl) hφ).2

theorem LinkedOn.win_aQ2 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 4 φ) :
    LowerGateClass.evalL (NProg.coh (R.qftP R.dcQ)) φ =
        LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ ∧
      AndOK (R.qftP R.dcQ) φ := by
  rw [(LinkedOn.pg_operands h hi).2]
  exact (LinkedOn.win_qft hw h hi _ (.inr rfl) hφ).1

theorem LinkedOn.win_aQ3 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 6 φ) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.dcQ))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.dcQ)) φ := by
  rw [(LinkedOn.pg_operands h hi).2]
  exact (LinkedOn.win_qft hw h hi _ (.inr rfl) hφ).2

theorem LinkedOn.win_aQ4 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 9 φ) :
    LowerGateClass.evalL (NProg.coh (R.qftP R.workQ)) φ =
        LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ ∧
      AndOK (R.qftP R.workQ) φ := by
  rw [(LinkedOn.pg_operands h hi).1]
  exact (LinkedOn.win_qft hw h hi _ (.inl rfl) hφ).1

theorem LinkedOn.win_aU3 (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 7 φ →
      LowerGateClass.evalL (NProg.coh R.u3P) φ = qs.eval (S i).w.G3 φ ∧
        AndOK R.u3P φ := by
  have w := h.window i hi
  let d := ((S i).w.env.data.grow 1).active
  have hf : (S i).w.flag ∉ d.qubits :=
    fun hm => (S i).w.flag_not_data ((S i).w.dataGrow_owned hm)
  have hf' : R.flag ∉ R.cat.qubits ++ R.hp.qubits := by
    rw [w.flag]
    exact fun hm => LinkedOn.not_own hw h hi hm (.inr (.inr (.inr rfl)))
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  refine aU3_of (sf_NativeU3Ket qs) R (S i) (R.winInv qs S i 7) d w.dc.symm
    w.flag w.modulus (by rw [hB.n]; decide) ?_ ?_ ?_ ?_ rfl hf ?_
  · have hdlen : R.dc.length = 2049 := len_dc (R := B) hB
    change ((S i).w.env.data.grow 1).active.qubits.length = _
    rw [← w.dc, hdlen, hB.n]
  · have hp' : 16395 ≤ R.hp.width := hB.hp
    rw [width_take, hB.n,
      min_eq_left (by omega : 2 * 2048 + 1 ≤ R.hp.width)]
  · have hn : R.N < 2 ^ R.n := by rw [hB.N, hB.n]; exact ifN_bits.2
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ R.n))
  · refine List.Nodup.append (List.Nodup.append d.nodup (Reg.nodup _) ?_) (by simp) ?_
    · exact fun _ hd ht => LinkedOn.not_own hw h hi
        (List.mem_append_right _ (List.mem_of_mem_take ht))
        (.inl ((S i).w.dataGrow_owned hd))
    · intro q hq hflag
      obtain rfl := List.mem_singleton.mp hflag
      rcases List.mem_append.mp hq with hd | ht
      · exact hf (w.flag ▸ hd)
      · exact hf' (List.mem_append_right _ (List.mem_of_mem_take ht))
  · intro φ hφ
    rw [R.winInv_loaded S i 7 (by decide)] at hφ
    refine Prep.cc ?_ (Prep.mono (Q := R.pgScratch (S i) qs (S i).B) ?_ hφ)
    · intro x k hx
      have hfc : (qubitReg R.flag).qubits.Disjoint R.cat.qubits := by
        intro q hq hc
        obtain rfl := List.mem_singleton.mp hq
        exact hf' (List.mem_append_left _ hc)
      have hhc : (R.hp.take (2 * R.n + 1)).qubits.Disjoint R.cat.qubits :=
        fun _ ht hc => cat_hp_hw hw hc (List.mem_of_mem_take ht)
      rw [W1.Lookup.toNat_writeNat_disjoint hfc,
        W1.Lookup.toNat_writeNat_disjoint hhc]
      exact hx
    · intro x hx
      refine ⟨W1.Setup.toNat_zero_of_bits _ ?_, take_hp_zero _ hx.1⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact hx.2.2.1

/-! ## U4 guard agreement and skipped-target cleanliness -/

private def bothClean (qs : QSemantics) [RegEncoding qs.Basis]
    (R : RunLayout) (s : Setup η) (x : qs.Basis) :=
  RegEncoding.toNat R.hp x = 0 ∧ s.U4Clean qs x

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem keepClean {s : Setup η} {r : Reg}
    (hoff : r.qubits.Disjoint (R.hp.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits))
    (x : qs.Basis) (v : ℕ) (hx : bothClean qs R s x) :
    bothClean qs R s (RegEncoding.writeNat r v x) := by
  have same (z : Reg)
      (hz : z.qubits ⊆ R.hp.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) :
      RegEncoding.toNat z (RegEncoding.writeNat r v x) = RegEncoding.toNat z x :=
    sf_toNat_writeNat_disj _ _ _ _ (fun _ h h' => hoff h' (hz h))
  unfold bothClean Setup.U4Clean
  rw [same R.hp (by intro q h; simp [h]), same s.acc (by intro q h; simp [h]),
    same s.pad (by intro q h; simp [h]), same s.car (by intro q h; simp [h])]
  exact hx

private theorem LinkedOn.catOff (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    R.cat.qubits.Disjoint
      (R.hp.qubits ++ (S i).acc.qubits ++ (S i).pad.qubits ++ (S i).car.qubits) := by
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  intro q hq hw'
  simp only [List.mem_append] at hw'
  rcases hw' with ((hp | ha) | hp) | hc
  · exact hp_disj hB (List.mem_toFinset.mp (R.iface_sub (R.cat_iface hq))) hp
  all_goals
    apply (h.window i hi).separate
      (List.mem_append_left _ (List.mem_append_left _ hq))
    simp only [privateWires, List.mem_cons, List.mem_append]
    tauto

private theorem LinkedOn.flagOff (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    (qubitReg R.flag).qubits.Disjoint
      (R.hp.qubits ++ (S i).acc.qubits ++ (S i).pad.qubits ++ (S i).car.qubits) := by
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  intro q hq hw'
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
  subst q
  obtain ⟨u⟩ := (h.window i hi).signed
  have out := u.flag_out
  rw [← (h.window i hi).flag] at out
  have hp : R.flag ∉ R.hp.qubits :=
    hp_disj hB (List.mem_toFinset.mp (R.iface_sub R.flag_iface))
  simp only [List.mem_append] at hw' out
  tauto

omit [LowerGateClass qs] [MeasureClass qs] in
private theorem LinkedOn.beforeBody (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) {φ : qs.State}
    (hc : CleanClosure (bothClean qs R (S i)) φ) :
    CleanClosure (bothClean qs R (S i))
      (qs.eval (.H R.flag) (qs.eval (.X R.flag) φ)) := by
  have stable := keepClean (qs := qs) (LinkedOn.flagOff hw h hi)
  have hx : CleanClosure (bothClean qs R (S i)) (qs.eval (.X R.flag) φ) := by
    refine cc_map_of_ket (qs.eval (.X R.flag)) (GateSemanticsCore.eval_add _)
      (GateSemanticsCore.eval_smul _) ?_ hc
    intro b hb
    rw [PauliXSemantics.eval_X_ket]
    exact .ket _ (stable _ _ hb)
  refine cc_map_of_ket (qs.eval (.H R.flag)) (GateSemanticsCore.eval_add _)
    (GateSemanticsCore.eval_smul _) ?_ hx
  intro b hb
  rw [HadamardSemantics.eval_H_ket]
  exact .smul _ (.add (.ket _ (stable _ _ hb)) (.smul _ (.ket _ (stable _ _ hb))))

omit [LowerGateClass qs] [MeasureClass qs] in
private theorem LinkedOn.classicalSpec (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (hi : i < R.sched.length) :
    U4.SignedU4Spec qs (S i).sU4 R.N R.m R.g
      ((S i).w.env.data.grow 1) (S i).w.env.work R.flag ((S i).U4Clean qs) := by
  let B : RunLayout := { R with sched := sched31 }
  have sh : B.Shape := hw
  have w := h.window i hi
  obtain ⟨u⟩ := w.signed
  have hm : (S i).w.env.work.active.width = R.m := by
    rw [← w.work, sh.work, sh.m]
  rw [w.modulus, w.guardBits, w.flag, u.sU4_eq, ← hm]
  exact Shor.VE2.Reference.ve_p13_main qs _ u.n _ _ _ _ _ _ _ _ u.N_lt rfl
    u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out

private theorem LinkedOn.bodyAgreement (hw : R.FixedHardware)
    (hU : NativeU4Spec qs) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    {φ : qs.State} (hc : CleanClosure (bothClean qs R (S i)) φ) :
    let p := u4BodyN R.n R.m R.N R.g R.dc R.work.qubits R.flag
      (R.hp.qubits.take R.wc)
      ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1))
      ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1))
    LowerGateClass.evalL (NProg.coh p) φ = qs.eval (S i).sU4 φ ∧ AndOK p φ := by
  let s := S i
  let dc := (s.w.env.data.grow 1).active
  let acc := R.hp.take R.wc
  let rp := (R.hp.drop R.wc).take (R.wc - R.n - 1)
  let gh := (R.hp.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1)
  have w := h.window i hi
  let B : RunLayout := { R with sched := sched31 }
  have sh : B.Shape := hw
  have hwc : R.wc = 2064 := wc_eq (R := B) sh
  have total : acc.qubits ++ rp.qubits ++ gh.qubits = R.hp.qubits.take 8270 := by
    change R.hp.qubits.take R.wc ++
      (R.hp.qubits.drop R.wc).take (R.wc - R.n - 1) ++
      (R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1) = _
    rw [hwc, sh.n, ← List.take_add]
    change R.hp.qubits.take 2079 ++ (R.hp.qubits.drop 2079).take 6191 = _
    rw [← List.take_add]
  have all : dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits =
      R.dc ++ R.work.qubits ++ R.hp.qubits.take 8270 := by
    rw [← total, w.dc]
    simp only [List.append_assoc]
    rfl
  have sub : (R.dc ++ R.work.qubits ++ [R.flag]).Sublist R.mainQubits :=
    ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have nd : (dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup := by
    rw [all]
    exact sh.nodup.sublist ((R.sub_dcw.trans sub).append (List.take_sublist _ _))
  have hmain : R.mainQubits.Nodup := nodup_main (R := B) sh
  have out : R.flag ∉ dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits := by
    rw [all, List.mem_append]
    have disj := List.disjoint_of_nodup_append (sub.nodup hmain)
    exact fun hm => hm.elim (fun hx => disj hx (List.mem_singleton_self _))
      (fun hx => hp_disj sh (List.mem_toFinset.mp (R.iface_sub R.flag_iface))
        (List.mem_of_mem_take hx))
  have clean : CleanClosure (fun x => s.U4Clean qs x ∧
      RegEncoding.toNat acc x = 0 ∧ RegEncoding.toNat rp x = 0 ∧
      RegEncoding.toNat gh x = 0) φ := by
    refine cc_mono (fun x hx => ?_) hc
    have bits := (sf_toNat_eq_zero_iff R.hp x).mp hx.1
    refine ⟨hx.2, ?_, ?_, ?_⟩
    all_goals
      rw [sf_toNat_eq_zero_iff]
      intro q hq
      apply bits q
      exact List.mem_of_mem_take (show q ∈ R.hp.qubits.take 8270 by
        rw [← total]
        simp [hq])
  dsimp only
  rw [w.dc]
  have hp' : 16395 ≤ R.hp.width := sh.hp
  refine u4body_agree hU (n := R.n) (m := R.m) (N := R.N) (g := R.g)
    (dc := dc) (work := R.work) (acc := acc) (rp := rp) (gh := gh)
    (flag := R.flag) (by rw [sh.N, sh.n]; exact ifN_bits.2)
    (by rw [sh.n]; decide) (by rw [sh.m]; decide) ?_
    (sh.work.trans sh.m.symm) (by change R.wc = _; rw [hwc, sh.n, sh.g])
    ?_ ?_ ?_ nd out s.sU4 (s.w.env.data.grow 1) s.w.env.work
    (s.U4Clean qs) (LinkedOn.classicalSpec hw h hi) rfl w.work.symm
    ⟨toNat_zero' _, toNat_zero' _, toNat_zero' _⟩ clean
  · have hdlen : R.dc.length = 2049 := len_dc (R := B) sh
    change (s.w.env.data.grow 1).active.qubits.length = _
    rw [← w.dc, hdlen, sh.n]
  · unfold acc
    rw [width_take, hwc, sh.n, sh.g]
    omega
  · unfold rp
    rw [width_take, width_drop, hwc, sh.n, sh.g]
    omega
  · unfold gh
    rw [width_take, width_drop, hwc, sh.n, sh.g]
    omega

/-- The actual guard-on field. -/
theorem LinkedOn.aU4_of (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hU : NativeU4Spec qs) (hi : i < R.sched.length) :
    ∀ φ, R.winIb qs S i true φ →
      LowerGateClass.evalL (NProg.coh R.u4B) φ =
          LowerGateClass.evalL (u4G (S i)) φ ∧
        AndOK R.u4B φ := by
  intro φ hφ
  unfold winIb at hφ
  have hpre : Prep qs R.cat (bothClean qs R (S i)) φ :=
    hφ.mono (fun _ hx => ⟨hx.1.1, hx.1.2.2.2.2⟩)
  have hc := LinkedOn.beforeBody hw h hi
    (hpre.cc (keepClean (LinkedOn.catOff hw h hi)))
  obtain ⟨eq, ok⟩ := LinkedOn.bodyAgreement hw hU h hi hc
  have start : LowerGateClass.evalL (NProg.coh [.x R.flag, .h R.flag]) φ =
      qs.eval (.H R.flag) (qs.eval (.X R.flag) φ) := by
    simp only [NProg.coh, NOp.coh, LowerGateClass.evalL_seq,
      LowerGateClass.evalL_id, evalL_X_eq, evalL_H_eq]
  unfold u4B u4Block
  constructor
  · rw [sf_coh_append, sf_coh_append, start, eq]
    have lx (ψ : qs.State) :
        LowerGateClass.evalL (lowC (S i).L (Gate.X (S i).w.flag) trivial) ψ =
          qs.eval (Gate.X (S i).w.flag) ψ := evalL_lowC (S i).L_adm _ _ ψ
    have lu (ψ : qs.State) :
        LowerGateClass.evalL (lowC (S i).L (S i).sU4 (S i).sU4_classical) ψ =
          qs.eval (S i).sU4 ψ := evalL_lowC (S i).L_adm _ _ ψ
    simp only [u4G, NProg.coh, NOp.coh, LowerGateClass.evalL_seq,
      LowerGateClass.evalL_id, lx, lu, evalL_X_eq, evalL_H_eq,
      (h.window i hi).flag]
  · rw [sf_andOK_append, sf_andOK_append, start]
    exact ⟨⟨⟨trivial, trivial, trivial⟩, ok⟩, trivial, trivial, trivial⟩

/-- All measured targets of the skipped guard start clean. -/
theorem LinkedOn.aU4f_of (hw : R.FixedHardware) (_h : R.LinkedOn S ws)
    (_hi : i < R.sched.length) :
    ∀ φ, R.winIb qs S i false φ →
      ∀ t ∈ adjTargets R.u4B,
        CleanClosure (fun b => RegEncoding.bit t b = false) φ := by
  intro φ hφ t ht
  let B : RunLayout := { R with sched := sched31 }
  have hB : B.Shape := hw
  unfold winIb at hφ
  have hm : t ∈ R.hp.qubits := u4B_adjTargets (R := B) hB t ht
  have off : t ∉ R.cat.qubits := fun hc =>
    hp_disj hB (List.mem_toFinset.mp (R.iface_sub (R.cat_iface hc))) hm
  have z : Prep qs R.cat (fun b => RegEncoding.bit t b = false) φ :=
    hφ.mono (fun x hx => (sf_toNat_eq_zero_iff R.hp x).mp hx.1.1 t hm)
  exact z.cc (fun b v hb => (RegEncoding.bit_writeNat_out R.cat v b t off).trans hb)

/-! ## The dynamic fields -/

/--
All non-static `WinHyp` fields at one executed window.

`I`, `Ia`, and `Ib` are fixed to the canonical `winInv`, `winIa`, and `winIb`.
The three site propagations quantify over the real-site `PhaseInputs` premise;
the final assembly supplies the actual witness `d`.  No field mentions
`Slots.pattern`, `sched31`, or a fixed 157-window ledger.
-/
structure WinDynamicFields (R : RunLayout) (S : ℕ → Setup η)
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (i : ℕ) : Prop where
  p0 : ∀ φ, R.winInv qs S i 0 φ →
    R.winInv qs S i 1 (qs.eval (S i).w.GH (qs.eval (H_reg (S i).w.A) φ))
  p1 : ∀ φ, R.winInv qs S i 1 φ →
    R.winInv qs S i 2 (qs.eval (S i).qroamG φ)
  p2 : ∀ (_d : R.PhaseInputs S qs i) (φ),
    R.winInv qs S i 2 φ →
      R.winInv qs S i 3 (LowerGateClass.evalL (S i).site1 φ)
  p3 : ∀ φ, R.winInv qs S i 3 φ →
    R.winInv qs S i 4
      (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ)
  p4 : ∀ φ, R.winInv qs S i 4 φ →
    R.winInv qs S i 5
      (LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ)
  p5 : ∀ (_d : R.PhaseInputs S qs i) (φ),
    R.winInv qs S i 5 φ →
      R.winInv qs S i 6 (LowerGateClass.evalL (S i).site2 φ)
  p6 : ∀ φ, R.winInv qs S i 6 φ →
    R.winInv qs S i 7
      (LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ)
  p7 : ∀ φ, R.winInv qs S i 7 φ →
    R.winInv qs S i 8 (qs.eval (S i).w.G3 φ)
  p8 : ∀ φ, R.winInv qs S i 8 φ →
    R.winIa qs S i (qs.eval (Gate.H (S i).w.flag) φ)
  p8m : ∀ φ b, R.winIa qs S i φ →
    R.winIb qs S i b (measureResetBranch (S i).w.flag b φ)
  p8z : ∀ b, R.winIb qs S i b 0
  p8t : ∀ φ, R.winIb qs S i true φ →
    R.winInv qs S i 9 (LowerGateClass.evalL (u4G (S i)) φ)
  p8f : ∀ φ, R.winIb qs S i false φ → R.winInv qs S i 9 φ
  p9 : ∀ φ, R.winInv qs S i 9 φ →
    R.winInv qs S i 10
      (LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ)
  p10 : ∀ (_d : R.PhaseInputs S qs i) (φ),
    R.winInv qs S i 10 φ →
      R.winInv qs S i 11 (LowerGateClass.evalL (S i).site5 φ)
  p11 : ∀ (a : ℂ) (φ), R.winInv qs S i 11 φ →
    R.winInv qs S i 12 (a • qs.eval (Gate.adj (S i).qroamG) φ)
  p11z : R.winInv qs S i 12 0
  p12 : ∀ φ, R.winInv qs S i 12 φ →
    R.winInv qs S i 13 (qs.eval (Gate.adj (S i).w.GH) φ)
  aLk : ∀ φ, R.winInv qs S i 1 φ →
    LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ =
        qs.eval (S i).qroamG φ ∧
      AndOK (R.lookupP i (R.sched.getD i 0)) φ
  aQ1 : ∀ φ, R.winInv qs S i 3 φ →
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.workQ))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.workQ)) φ
  aQ2 : ∀ φ, R.winInv qs S i 4 φ →
    LowerGateClass.evalL (NProg.coh (R.qftP R.dcQ)) φ =
        LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ ∧
      AndOK (R.qftP R.dcQ) φ
  aQ3 : ∀ φ, R.winInv qs S i 6 φ →
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.dcQ))) φ =
        LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.dcQ)) φ
  aQ4 : ∀ φ, R.winInv qs S i 9 φ →
    LowerGateClass.evalL (NProg.coh (R.qftP R.workQ)) φ =
        LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ ∧
      AndOK (R.qftP R.workQ) φ
  aU3 : ∀ φ, R.winInv qs S i 7 φ →
    LowerGateClass.evalL (NProg.coh R.u3P) φ = qs.eval (S i).w.G3 φ ∧
      AndOK R.u3P φ
  aU4 : ∀ φ, R.winIb qs S i true φ →
    LowerGateClass.evalL (NProg.coh R.u4B) φ =
        LowerGateClass.evalL (u4G (S i)) φ ∧
      AndOK R.u4B φ
  aU4f : ∀ φ, R.winIb qs S i false φ →
    ∀ t ∈ adjTargets R.u4B,
      CleanClosure (fun b => RegEncoding.bit t b = false) φ
  aE : ∀ φ, R.winInv qs S i 11 φ →
    CleanClosure (fun b => (S i).sf_P qs b ∧
      RegEncoding.toNat (R.eOh (R.sched.getD i 0)) b = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) b = 0) φ

/-- The six flag-propagation fields are the baseline `FlagSteps` package. -/
theorem WinDynamicFields.flagSteps (f : WinDynamicFields R S qs i) :
    R.FlagSteps S i qs :=
  { p7 := f.p7
    p8 := f.p8
    p8m := f.p8m
    p8z := f.p8z
    p8t := f.p8t
    p8f := f.p8f }

/-- Construct every dynamic field from the executed-schedule proofs. -/
theorem LinkedOn.winDynamicFields (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (fit : FitsWindows R.sched) (hi : i < R.sched.length) :
    WinDynamicFields R S qs i := by
  have fs := LinkedOn.flagSteps hw h hi
  exact {
    p0 := LinkedOn.win_p0 hw h hi
    p1 := LinkedOn.win_p1 hw h hi
    p2 := fun d => LinkedOn.win_p2 hw h hi d
    p3 := LinkedOn.win_p3 hw h hi
    p4 := LinkedOn.win_p4 hw h hi
    p5 := fun d => LinkedOn.win_p5 hw h hi d
    p6 := LinkedOn.win_p6 hw h hi
    p7 := fs.p7
    p8 := fs.p8
    p8m := fs.p8m
    p8z := fs.p8z
    p8t := fs.p8t
    p8f := fs.p8f
    p9 := LinkedOn.win_p9 hw h hi
    p10 := fun d => LinkedOn.win_p10 hw h hi d
    p11 := LinkedOn.win_p11 hw h hi
    p11z := LinkedOn.win_p11z hw h hi
    p12 := LinkedOn.win_p12 hw h hi
    aLk := LinkedOn.win_aLk hw h fit hi
    aQ1 := LinkedOn.win_aQ1 hw h hi
    aQ2 := LinkedOn.win_aQ2 hw h hi
    aQ3 := LinkedOn.win_aQ3 hw h hi
    aQ4 := LinkedOn.win_aQ4 hw h hi
    aU3 := LinkedOn.win_aU3 hw h hi
    aU4 := LinkedOn.aU4_of hw h (sf_NativeU4Spec qs) hi
    aU4f := LinkedOn.aU4f_of hw h hi
    aE := LinkedOn.win_aE hw h hi }

/-! ## Assembly -/

/-- Combine the dynamic fields with G38's static fields.  The resulting mask is
the executed schedule's own `mask R i`, not `Slots.pattern i`. -/
theorem LinkedOn.winHyp_of_fields (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (fit : FitsWindows R.sched) (hi : i < R.sched.length)
    (d : R.PhaseInputs S qs i) (f : WinDynamicFields R S qs i) :
    ∃ H : WinHyp (qs := qs) R i (S i) 0 (mask R i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i := by
  have st := LinkedOn.winStatic hw h fit hi
  let H : WinHyp (qs := qs) R i (S i) 0 (mask R i) := {
    I := R.winInv qs S i
    Ia := R.winIa qs S i
    Ib := R.winIb qs S i
    hA := st.hA
    hW := st.hW
    hflag := st.hflag
    hbank := st.hbank
    hB := st.hB
    hoF := st.hoF
    hoE := st.hoE
    eA2 := st.eA2
    eoh := st.eoh
    eanc := st.eanc
    ed1 := st.ed1
    ed2 := st.ed2
    ed3 := st.ed3
    ed4 := st.ed4
    ed5 := st.ed5
    ed6 := st.ed6
    eB := st.eB
    p0 := f.p0
    p1 := f.p1
    p2 := f.p2 d
    p3 := f.p3
    p4 := f.p4
    p5 := f.p5 d
    p6 := f.p6
    p7 := f.p7
    p8 := f.p8
    p8m := f.p8m
    p8z := f.p8z
    p8t := f.p8t
    p8f := f.p8f
    p9 := f.p9
    p10 := f.p10 d
    p11 := f.p11
    p11z := f.p11z
    p12 := f.p12
    s1 := st.s1
    s2 := st.s2
    s5 := st.s5
    aLk := f.aLk
    aQ1 := f.aQ1
    aQ2 := f.aQ2
    aQ3 := f.aQ3
    aU3 := f.aU3
    aU4 := f.aU4
    aU4f := f.aU4f
    aQ4 := f.aQ4
    aE := f.aE
  }
  exact ⟨H, R.winInv_zero qs S i, R.winInv_thirteen qs S i⟩

/-- The full local family on the executed schedule. -/
theorem LinkedOn.winHyp_family (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (fit : FitsWindows R.sched)
    (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (f : ∀ j, j < R.sched.length → WinDynamicFields R S qs j) :
    ∀ j < R.sched.length, ∃ H : WinHyp (qs := qs) R j (S j) 0 (mask R j),
      H.I 0 = R.Boundary qs S j ∧ H.I 13 = R.Boundary qs S j := by
  intro j hj
  exact LinkedOn.winHyp_of_fields hw h fit hj (d j hj) (f j hj)

/-- Terminal LAW assembly: the shared-scratch constructor supplies the
inter-window transitions; the fields above supply every local window. -/
theorem LinkedOn.pulseWindowsOn_of_fields (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (fit : FitsWindows R.sched)
    (shared : R.SharedScratch S)
    (d : ∀ j < R.sched.length, R.PhaseInputs S qs j)
    (f : ∀ j, j < R.sched.length → WinDynamicFields R S qs j) :
    R.PulseWindowsOn S qs :=
  PulseWindowsOn.of_shared hw h shared
    (LinkedOn.winHyp_family hw h fit d f)

/-- Closed local family: only the real-site `PhaseInputs` premise remains. -/
theorem LinkedOn.winHyp_family_proved (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (fit : FitsWindows R.sched)
    (d : ∀ j < R.sched.length, R.PhaseInputs S qs j) :
    ∀ j < R.sched.length, ∃ H : WinHyp (qs := qs) R j (S j) 0 (mask R j),
      H.I 0 = R.Boundary qs S j ∧ H.I 13 = R.Boundary qs S j :=
  LinkedOn.winHyp_family hw h fit d
    (fun _ hj => LinkedOn.winDynamicFields hw h fit hj)

/-- Closed pulse-window family, still conditional on the real-site premise. -/
theorem LinkedOn.pulseWindowsOn_proved (hw : R.FixedHardware)
    (h : R.LinkedOn S ws) (fit : FitsWindows R.sched)
    (shared : R.SharedScratch S)
    (d : ∀ j < R.sched.length, R.PhaseInputs S qs j) :
    R.PulseWindowsOn S qs :=
  LinkedOn.pulseWindowsOn_of_fields hw h fit shared d
    (fun _ hj => LinkedOn.winDynamicFields hw h fit hj)

end Shor.VE2.Native.RunLayout