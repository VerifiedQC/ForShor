import ForShor.Extensions.VE2.LayoutSeed
import ForShor.Extensions.VE2.ScratchWires
import ForShor.Extensions.VE2.ParticipantRun
import ForShor.Extensions.VE2.ParticipantLink

/-! A structural, data-one witness. The sites are deliberately identities;
    this proves neither `PhaseInputs` nor a success bound. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunNV

variable {η : ℝ} {s : Setup η} {b : Model.qs.Basis}

private theorem addr_private (u : s.U4Inst) : s.w.A.qubits.Disjoint (privateWires s) := by
  intro q hq h
  have ho := s.w.A_not_own hq
  simp only [privateWires, List.mem_cons, List.mem_append] at h
  rcases h with hf | (((((ha | ha) | ha) | ha) | hs) | hw) | hd
  · exact s.fq_A (hf ▸ hq)
  · exact s.w.A_anc hq ha
  · exact (u.ws_out q (by simp [ha])).2.1 hq
  · exact (u.ws_out q (by simp [ha])).2.1 hq
  · exact (u.ws_out q (by simp [ha])).2.1 hq
  · exact ho (.inr (.inr (.inl hs)))
  · exact ho (.inr (.inl (List.mem_append_right _ hw)))
  · exact ho (.inl (List.mem_append_right _ (List.mem_of_mem_drop hd)))

private theorem words (h : Seed s b) : s.Wd = 4096 ∧ s.bank.width = 524288 ∧
    s.bank.qubits.take 2048 = s.w.L1.qubits ∧ (s.bank.qubits.drop 2048).take 2048 = s.w.L5.qubits := by
  have ha : s.w.L1.qubits.length = 2048 := s.w.L1_width.trans h.data
  have hb : s.w.L5.qubits.length = 2048 := s.w.L5_width.trans h.data
  have hw : s.Wd = 4096 := by
    change (s.w.L1.qubits ++ s.w.L5.qubits).length = _
    rw [List.length_append, ha, hb]
  have he := s.word0
  change ((s.bank.qubits.drop (0 * s.Wd)).take s.Wd) = s.w.L1.qubits ++ s.w.L5.qubits at he
  rw [zero_mul, List.drop_zero, hw] at he
  have he1 := congrArg (List.take 2048) he
  rw [List.take_take, min_eq_left (by decide : 2048 ≤ 4096)] at he1
  have hx : (s.w.L1.qubits ++ s.w.L5.qubits).take 2048 = s.w.L1.qubits := by
    rw [← ha, List.take_left]
  rw [hx] at he1
  rw [show 4096 = 2048 + 2048 from rfl, List.take_add, he1] at he
  refine ⟨hw, ?_, he1, List.append_cancel_left he⟩
  rw [s.bank_width, h.split, show s.w.Lj.width = 4096 from hw]
  rfl

private theorem registers (h : Seed s b) :
    ∃ (carry : ℕ) (cat hp : Reg), s.w.env.data.active.qubits ++ [carry] =
        (s.w.env.data.grow 1).active.qubits ∧ cat.width = 33 ∧ hp.width = 16395 ∧
      (s.w.env.data.active.qubits ++ [carry] ++ s.w.env.work.active.qubits ++ [s.w.flag] ++
        s.bank.qubits ++ cat.qubits ++ s.w.A.qubits ++ hp.qubits).Nodup ∧
      (cat.qubits ++ hp.qubits ++ s.w.A.qubits).Disjoint (privateWires s) := by
  let d := (s.w.env.data.grow 1).active
  have hg : (s.w.env.data.reserve.qubits.take 1).length = 1 :=
    List.length_take.trans (min_eq_left s.w.env.circuit_workspace.data_canGrow_one)
  obtain ⟨carry, hc⟩ := List.length_eq_one_iff.mp hg
  have ed : s.w.env.data.active.qubits ++ [carry] = d.qubits := by rw [← hc]; rfl
  let core := d.qubits ++ s.w.env.work.active.qubits ++ [s.w.flag]
  have own : ∀ q ∈ core, s.w.own q := by
    intro q hq
    simp only [core, List.mem_append, List.mem_singleton] at hq
    rcases hq with (hd | hw) | hf
    · exact .inl (s.w.dataGrow_owned hd)
    · exact .inr (.inl (s.w.work_owned hw))
    · exact .inr (.inr (.inr hf))
  have n : core.Nodup := by
    refine List.Nodup.append (List.Nodup.append d.nodup s.w.env.work.active.nodup
      (fun _ hd hw => s.w.data_work_disj (s.w.dataGrow_owned hd) (s.w.work_owned hw)))
      (by simp) ?_
    intro q hq hf
    obtain rfl := List.mem_singleton.mp hf
    exact (List.mem_append.mp hq).elim (fun hd => s.w.flag_not_data (s.w.dataGrow_owned hd))
      (fun hw => s.w.flag_not_work (s.w.work_owned hw))
  let l := core ++ s.bank.qubits ++ s.w.A.qubits ++ privateWires s
  let a := l.toFinset.sup id + 1
  let cat := Reg.interval a 33
  let hp := Reg.interval (a + 33) 16395
  have outside : ∀ q, a ≤ q → q ∉ l := fun _ ha hq =>
    Nat.not_lt_of_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hq)) ha
  have co : cat.qubits.Disjoint l := fun _ hq => outside _ (mem_interval_bounds hq).1
  have po : hp.qubits.Disjoint l := fun _ hq => outside _ (le_trans (Nat.le_add_right _ _) (mem_interval_bounds hq).1)
  have cp : cat.qubits.Disjoint hp.qubits := interval_disjoint_of_end_le le_rfl
  obtain ⟨u⟩ := h.signed
  refine ⟨carry, cat, hp, ed, interval_width .., interval_width .., ?_, ?_⟩
  · rw [ed]
    have nb := List.Nodup.append n s.bank.nodup (fun q hc hb => s.bank_own q hb (own q hc))
    have nc := List.Nodup.append nb cat.nodup (fun q hq hcat => co hcat
      (List.mem_append_left _ (List.mem_append_left _ hq)))
    have na : (core ++ s.bank.qubits ++ cat.qubits).Disjoint s.w.A.qubits := by
      intro q hq ha
      rcases List.mem_append.mp hq with hq | hq
      · exact (List.mem_append.mp hq).elim (fun hx => s.w.A_not_own ha (own q hx)) (fun hx => s.bank_A hx ha)
      · exact co hq (List.mem_append_left _ (List.mem_append_right _ ha))
    refine List.Nodup.append (List.Nodup.append nc s.w.A.nodup na) hp.nodup ?_
    intro q hq hhp
    change q ∈ (core ++ s.bank.qubits ++ cat.qubits) ++ s.w.A.qubits at hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact po hhp (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact po hhp (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    · exact cp h hhp
    · exact po hhp (List.mem_append_left _ (List.mem_append_right _ h))
  · intro q hq hx
    rcases List.mem_append.mp hq with hq | hq
    · exact (List.mem_append.mp hq).elim (fun hc => co hc (List.mem_append_right _ hx))
        (fun hh => po hh (List.mem_append_right _ hx))
    · exact addr_private u hq hx

private theorem prepared {R : RunLayout} {S : ℕ → Setup η} (h : Seed s b)
    (hn : R.allQubits.Nodup) (hd : R.data = s.w.env.data.active)
    (hv : ∀ i < R.sched.length, (S i).Valid Model.qs b) : R.Prepared S Model.qs b := by
  simp only [allQubits, List.append_assoc] at hn
  have hz (r : Reg) (hr : ∀ q ∈ r.qubits, q = R.carry ∨ q ∈ R.work.qubits ∨ q = R.flag ∨
      q ∈ R.bank.qubits ∨ q ∈ R.cat.qubits ∨ q ∈ R.pool.qubits ∨ q ∈ R.hp.qubits) :
      RegEncoding.toNat r b = 0 := by
    apply h.off
    rw [← hd]
    intro q hq hdata
    refine (List.nodup_append.mp hn).2.2 _ hdata q ?_ rfl
    simpa only [List.mem_append, List.mem_singleton] using hr q hq
  refine ⟨by rw [hd]; exact h.one, ?_, hz _ ?_, ?_, hz _ ?_, hz _ ?_, hz _ ?_, hz _ ?_, hv⟩
  · exact W1.Setup.bits_zero_of_toNat_zero _ (hz (qubitReg R.carry)
      (fun _ hq => .inl (List.mem_singleton.mp hq))) _ (List.mem_singleton.mpr rfl)
  · exact fun _ hq => .inr (.inl hq)
  · exact W1.Setup.bits_zero_of_toNat_zero _ (hz (qubitReg R.flag)
      (fun _ hq => .inr (.inr (.inl (List.mem_singleton.mp hq))))) _ (List.mem_singleton.mpr rfl)
  · exact fun _ hq => .inr (.inr (.inr (.inl hq)))
  · exact fun _ hq => .inr (.inr (.inr (.inr (.inl hq))))
  · exact fun _ hq => .inr (.inr (.inr (.inr (.inr (.inl hq)))))
  · exact fun _ hq => .inr (.inr (.inr (.inr (.inr (.inr hq)))))

private theorem bounds {ws : List ℕ} (fit : FitsWindows ws) (i : ℕ) :
    7 ≤ ws.getD i 27 ∧ ws.getD i 27 ≤ 27 := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨lo, high⟩ := fit.2 _ (List.getElem_mem hi)
    exact ⟨le_trans (by decide : 7 ≤ 9) lo, high⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- Exponent of the low bit of this provider, as in IF `closure.py:46`.
    Distinct from the number of readout bits processed before this window. -/
def providerOffset (i : ℕ) := sched31.sum - (sched31.take i).sum - sched31.getD i 0

/-- The bit multipliers used by `resize` and therefore by the actual joint table. -/
def providerPower (i j : ℕ) := fixture.a ^ (2 ^ (providerOffset i + j)) % fixture.N

theorem providerPower_coprime (i j : ℕ) : Nat.Coprime (providerPower i j) ifN :=
  W1.Setup.coprime_mod (Nat.Coprime.pow_left _ fixture_unit.2.2)

private theorem same_aux {t : Setup η} (env : t.w.env = s.w.env)
    (priv : privateWires t = privateWires s) : auxScratch t = auxScratch s := by
  have split (u : Setup η) : privateWires u = auxScratch u ++ (u.w.env.scratch.ownedQubits ++
      u.w.env.work.reserve.qubits ++ (u.w.env.data.grow 1).reserve.qubits) := by
    simp only [privateWires, auxScratch, List.cons_append, List.append_assoc]
  rw [split, split s, env] at priv
  exact List.append_cancel_right priv

private theorem table_eq {ws : List ℕ} {i : ℕ} (hn : s.w.env.N = ifN)
    (hl : s.w.L1.width = 2048) (ha : s.w.A.width = ws.getD i 0)
    (hk : s.w.k = fun j => Participant.bitPower ((ws.drop (i + 1)).sum + j)) :
    Participant.table ws i = s.w.Tj := by
  funext v
  simp only [Participant.table, Participant.multiplier, W1.Setup.Tj, W1.Lookup.jointTable,
    W1.Setup.T₁, W1.Setup.T₂, W1.Setup.K, hl, ha, hk, hn]

/-- The executed schedule, table and slots use the same ordered list. The seed's
    lookup workspace is retained even when the first address is shorter. -/
theorem structural_on (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision W1.RunENV.ℓe)) (R : RunLayout) (b : Model.qs.Basis),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.Prepared S Model.qs b ∧
      R.SharedScratch S ∧ 27 ≤ (S 0).w.anc.width ∧
      (∀ q ∉ R.data.qubits, RegEncoding.bit q b = false) ∧
      ∀ i < ws.length, R.T i = Participant.table ws i := by
  obtain ⟨s, b, capacity, h⟩ := seed_with_capacity
  obtain ⟨carry, cat, hp, ed, hc, hh, hn, sep⟩ := registers h
  obtain ⟨hw, hb, h1, h5⟩ := words h
  let k := fun i j : ℕ => Participant.bitPower ((ws.drop (i + 1)).sum + j)
  have cop (i j : ℕ) : Nat.Coprime (k i j) ifN := by
    unfold k
    rw [Participant.bitPower_eq]
    exact W1.Setup.coprime_mod (Nat.Coprime.pow_left _ fixture_unit.2.2)
  choose S hs using fun i => resize_with_anc h (ws.getD i 27)
    (bounds fit i).1 (bounds fit i).2 (k i) (cop i)
  let R : RunLayout := {
    n := 2048, m := 2106, k := 7, g := 14, p := 31, N := ifN
    data := s.w.env.data.active, carry := carry, work := s.w.env.work.active, flag := s.w.flag
    bank := s.bank, cat := cat, pool := s.w.A, hp := hp, sched := ws
    T := Participant.table ws
    site1 := fun _ => .id, site2 := fun _ => .id, site5 := fun _ => .id
    oFlag := fun _ => 0, oErase := fun _ => 0, slot := fun _ => 0 }
  have fixed : R.routed.FixedHardware :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, h.data, h.work, hb, hc, h.addr, hh.ge, rfl, hn⟩
  refine ⟨S, R.routed, b, fixed, ⟨⟨rfl, R.routed_slots, ?_⟩, rfl, ?_⟩,
    prepared (R := R.routed) h hn rfl ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro i hi
    obtain ⟨_, env, fl, bank, l1, l5, addr, aw, lo, high, lw, hk, p, g, u, priv, e1, e2, e5, _⟩ := hs i
    change i < ws.length at hi
    have he : ws.getD i 27 = ws.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
    rw [he] at addr aw
    refine ⟨?_, ?_, ?_, ?_, fl.symm, bank.symm, addr.symm, aw.symm, ?_, ?_, lw.symm, ?_, ?_, ?_, ?_,
      p.symm, g.symm, u, ?_, e1.symm, e2.symm, e5.symm, ?_⟩
    · rw [env]; exact h.modulus.symm
    · rw [env]; rfl
    · rw [env]; exact ed
    · rw [env]; rfl
    · rw [lo, addr]; rfl
    · rw [high, addr]; rfl
    · change 4096 = ((S i).w.L1.qubits ++ (S i).w.L5.qubits).length
      rw [l1, l5]; exact hw.symm
    · rw [l1]; exact h1
    · rw [l5]; exact h5
    · exact table_eq (s := S i) (ws := ws) (i := i) (by rw [env]; exact h.modulus)
        (by rw [l1]; exact s.w.L1_width.trans h.data) aw hk
    · rw [priv]; exact sep
    · exact ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩
  · intro i hi j _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e, _⟩ := hs i
    exact (congrFun e j).trans (Participant.bitPower_at R ws i hi j)
  · intro i _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv⟩ := hs i
    exact hv
  · have same (j : ℕ) : auxScratch (S j) = auxScratch s := by
      obtain ⟨_, env, _, _, _, _, _, _, _, _, _, _, _, _, _, priv, _⟩ := hs j
      exact same_aux env priv
    intro i _
    rw [scratchWires, scratchWires, same, same i]
  · rw [(hs 0).1]
    exact capacity
  · intro q hq
    have hz := h.off (qubitReg q) (fun p hp hd => hq (List.mem_singleton.mp hp ▸ hd))
    exact W1.Setup.bits_zero_of_toNat_zero _ hz q (List.mem_singleton.mpr rfl)

set_option maxRecDepth 100000 in
/-- The seed construction fixes the actual auxiliary wires, even for the
    shorter address. It also initializes all off-data qubits to zero. -/
theorem structural_shared : ∃ (S : ℕ → Setup (referencePrecision W1.RunENV.ℓe))
    (R : RunLayout) (b : Model.qs.Basis), R.ForInstance S fixture ∧ R.Prepared S Model.qs b ∧
    R.SharedScratch S ∧ ∀ q ∉ R.data.qubits, RegEncoding.bit q b = false := by
  have fit : FitsWindows sched31 := by
    unfold FitsWindows
    decide +kernel
  obtain ⟨S, R, b, fixed, f, init, shared, _, off, _⟩ := structural_on sched31 fit
  exact ⟨S, R, b, selected_iff.mpr ⟨fixed, f⟩, init, shared, off⟩

/-- All 157 setups share one physical register layout, bank, U4 workspace and
    actual input. No D4 allowance or D5 synthesis promise is made here. -/
theorem structural : ∃ (S : ℕ → Setup (referencePrecision W1.RunENV.ℓe))
    (R : RunLayout) (b : Model.qs.Basis), R.ForInstance S fixture ∧ R.Prepared S Model.qs b := by
  obtain ⟨S, R, b, f, p, _⟩ := structural_shared
  exact ⟨S, R, b, f, p⟩

#print axioms structural_shared
#print axioms structural
end Shor.VE2.Native.LayoutNV
