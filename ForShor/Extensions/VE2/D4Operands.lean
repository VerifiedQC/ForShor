import ForShor.Extensions.VE2.LoweredSites
import ForShor.Extensions.W1.Frame

/-! The three decoders read the operands in `Setup.WinStepClaim` order.
This frame uses `Linked`, not a premise about the sites or the leaf tree. -/
namespace Shor.VE2.Native.RunLayout
variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

def protectedWires (R : RunLayout) (s : Setup η) :=
  offFrame s ++ R.hp.qubits ++ R.cat.qubits ++ R.pool.qubits ++ s.w.anc.qubits

private theorem word0 (s : Setup η) : s.w.Lj.qubits = s.bank.qubits.take s.Wd := by
  simpa [QROAM.word, Reg.take, Reg.drop, Setup.Wd] using s.word0.symm

private theorem external (h : R.Linked S) (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.hp.qubits ∨ q ∈ R.cat.qubits ∨ q ∈ R.pool.qubits) :
    q ∉ ((S i).w.env.data.grow 1).active.qubits ++ (S i).w.env.work.active.qubits ++
      [(S i).w.flag] ++ (S i).bank.qubits := by
  have w := h.window i hi
  rw [← w.dc, ← w.work, ← w.flag, ← w.bank]
  have hn := h.shape.nodup
  change (R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++
    R.pool.qubits ++ R.hp.qubits).Nodup at hn
  rw [List.append_assoc _ _ R.hp.qubits, List.append_assoc _ R.cat.qubits] at hn
  intro hin
  exact (List.nodup_append.mp hn).2.2 q hin q (by simp only [List.mem_append]; tauto) rfl

/-- No protected bit can occur in any of the three operand groups. -/
theorem Linked.d4_outside (h : R.Linked S) (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.protectedWires (S i)) :
    q ∉ ((S i).w.env.data.grow 1).active.qubits ∧ q ∉ (S i).w.env.work.active.qubits ∧
    q ∉ (S i).w.Lj.qubits := by
  let s := S i
  obtain ⟨u⟩ := (h.window i hi).signed
  have own (ho : ¬ s.w.own q) (hl : q ∉ s.w.Lj.qubits) :
      q ∉ (s.w.env.data.grow 1).active.qubits ∧ q ∉ s.w.env.work.active.qubits ∧
      q ∉ s.w.Lj.qubits :=
    ⟨fun hd => ho (.inl (s.w.dataGrow_owned hd)),
      fun hw => ho (.inr (.inl (s.w.work_owned hw))), hl⟩
  have bank (hl : q ∈ s.w.Lj.qubits) : q ∈ s.bank.qubits :=
    List.mem_of_mem_take (word0 s ▸ hl : q ∈ s.bank.qubits.take s.Wd)
  have ext (he : q ∈ R.hp.qubits ∨ q ∈ R.cat.qubits ∨ q ∈ R.pool.qubits) :
      q ∉ (s.w.env.data.grow 1).active.qubits ∧ q ∉ s.w.env.work.active.qubits ∧
      q ∉ s.w.Lj.qubits := by
    have hx := external h hi he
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
    rcases List.mem_append.mp hf with hj | hw
    · apply own (s.bank_own _ (List.mem_of_mem_drop hj))
      rw [word0]
      have hn := s.bank.nodup
      rw [← List.take_append_drop s.Wd s.bank.qubits] at hn
      exact fun hl => (List.nodup_append.mp hn).2.2 q hl q hj rfl
    · rw [← List.append_assoc] at hw
      exact own (u.ws_out q hw).1 (u.ws_out q hw).2.2.2.2.2
  · exact ext (.inl hp)
  · exact ext (.inr (.inl hc))
  · exact ext (.inr (.inr hp))
  · exact own (s.w.anc_not_own ha) (fun hl => s.w.Lj_anc hl ha)

variable {B : Type} [RegEncoding B]

def read1 (s : Setup η) (b : B) :=
  (RegEncoding.toNat s.w.L1 b, RegEncoding.toNat s.w.env.data.active b, RegEncoding.toNat s.workR b)

def read2 (s : Setup η) (b : B) :=
  (RegEncoding.toNat s.w.env.work.active b, RegEncoding.toNat s.dcR b)

def read5 (s : Setup η) (b : B) :=
  (RegEncoding.toNat (s.w.env.data.grow 1).active b, RegEncoding.toNat s.w.L5 b,
    RegEncoding.toNat s.workR b)

theorem Linked.d4_reads (h : R.Linked S) (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.protectedWires (S i)) (b : B) :
    read1 (S i) (W1.Frame.flipB q b) = read1 (S i) b ∧
    read2 (S i) (W1.Frame.flipB q b) = read2 (S i) b ∧
    read5 (S i) (W1.Frame.flipB q b) = read5 (S i) b := by
  obtain ⟨hd, hw, hl⟩ := h.d4_outside hi hq
  have hd' : q ∉ (S i).w.env.data.active.qubits := fun hm => hd (List.mem_append_left _ hm)
  have hwR : q ∉ (S i).workR.qubits := fun hm => hw (List.mem_reverse.mp hm)
  have hdR : q ∉ (S i).dcR.qubits := fun hm => hd (List.mem_reverse.mp hm)
  have h1 : q ∉ (S i).w.L1.qubits := fun hm => hl ((S i).w.L1_sub hm)
  have h5 : q ∉ (S i).w.L5.qubits := fun hm => hl ((S i).w.L5_sub hm)
  simp only [read1, read2, read5, W1.Frame.toNat_flipB hd, W1.Frame.toNat_flipB hd',
    W1.Frame.toNat_flipB hw, W1.Frame.toNat_flipB hwR, W1.Frame.toNat_flipB hdR,
    W1.Frame.toNat_flipB h1, W1.Frame.toNat_flipB h5, and_self]

end Shor.VE2.Native.RunLayout
