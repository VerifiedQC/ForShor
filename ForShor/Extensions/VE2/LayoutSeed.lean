import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.WindowWitness

/-! Structural nonvacuity only. Use the VE-witness lift for one width-27
window at the IF modulus, then take address prefixes over that shared bank. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout W1.RunNV W1.RunENV Shor.Reference

variable {η : ℝ}

structure Seed (s : Setup η) (b : Model.qs.Basis) : Prop where
  modulus : s.w.env.N = ifN
  data : s.w.env.data.active.width = 2048
  work : s.w.env.work.active.width = 2106
  addr : s.w.A.width = 27
  split : s.Alo.width = 7
  p : s.p = 31
  g : s.g = 14
  signed : Nonempty s.U4Inst
  valid : s.Valid Model.qs b
  one : RegEncoding.toNat s.w.env.data.active b = 1
  off : ∀ r : Reg, r.qubits.Disjoint s.w.env.data.active.qubits → RegEncoding.toNat r b = 0

/-- IF selected31. `PUBLIC_RSA_INSTANCE.json` field `g`, also the base
    in the admission and every coefficient provider (C1, `base51/lock.py`). -/
def fixture : ShorOrderFindingInstance where
  a := 51
  N := ifN
  range := ⟨by decide, by decide +kernel⟩
  coprime := by decide +kernel

theorem fixture_base : fixture.a = 51 := rfl
theorem fixture_modulus : fixture.N = ifN := rfl
theorem fixture_unit : 1 < 51 ∧ 51 < ifN ∧ Nat.Coprime 51 ifN :=
  ⟨by decide, fixture.range.2, Nat.coprime_iff_gcd_eq_one.mpr fixture.coprime⟩

#print axioms fixture_unit

set_option exponentiation.threshold 2049 in
theorem seed_with_capacity : ∃ (s : Setup (referencePrecision ℓe)) (b : Model.qs.Basis),
    27 ≤ s.w.anc.width ∧ Seed s b := by
  let P := standardPolicy 2 (by decide)
  have hP : P.Admissible := standardPolicy_admissible 2 (by decide)
  have hn : Nat.log2 fixture.N = 2047 := by
    rw [Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inl (by decide))]
    exact ⟨ifN_bits.1, ifN_bits.2⟩
  let w := (winS P hP fixture hn 0).setup
  have ha : w.A.width = 27 := interval_width _ _
  have hd : w.env.data.active.width = 2048 := by
    rw [show w.env.data.active.width = Nat.log2 (2 * fixture.N) from data_width P fixture ℓe,
        Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inl (by decide))]
    change 2 ^ 2048 ≤ 2 * ifN ∧ 2 * ifN < 2 ^ (2048+1)
    constructor
    · rw [pow_succ' 2 2047]
      exact Nat.mul_le_mul_left _ ifN_bits.1
    · rw [pow_succ' 2 2048]
      exact Nat.mul_lt_mul_of_pos_left ifN_bits.2 (by decide)
  obtain ⟨s, hw, hk, hg, hp, _, _, _, ⟨u⟩⟩ := Witness.liftWindow w (by omega) (by rw [hd]; exact ifN_bits.2)
  obtain ⟨hv, ho⟩ := Witness.start P fixture s u (by rw [hw]; rfl) (by rw [hw]; rfl)
    (by rw [hw]; rfl) (by rw [hw]; rfl)
  have capacity : 27 ≤ s.w.anc.width := by
    rw [hw]
    change 27 ≤ (W1.RunNV.anc P fixture ℓe).width
    rw [W1.RunNV.anc, interval_width, referenceXWidth]
    have h27 : 2 ^ 27 ≤ fixture.N :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (N_bounds fixture hn).1
    have hsq : fixture.N ≤ fixture.N ^ 2 := Nat.le_self_pow (by norm_num) _
    have hpos : 2 * fixture.N ^ 2 ≠ 0 := by have := fixture.range; positivity
    exact (Nat.le_log2 hpos).2 (by omega)
  refine ⟨s, b1 P fixture ℓe, capacity, by rw [hw]; rfl, by rw [hw]; exact hd, ?_, by rw [hw]; exact ha,
    hk, hp, hg, ⟨u⟩, hv, ho, ?_⟩
  · rw [hw]
    have e : w.env.work.active.width = w.env.data.active.width + 58 := pad_e P hP fixture
    omega
  · rw [hw]
    exact fun _ => toNat_b1_off P fixture ℓe

theorem seed : ∃ (s : Setup (referencePrecision ℓe)) (b : Model.qs.Basis), Seed s b := by
  obtain ⟨s, b, _, h⟩ := seed_with_capacity
  exact ⟨s, b, h⟩

theorem resize_with_anc {s : Setup η} {b : Model.qs.Basis} (h : Seed s b)
    (c : ℕ) (hc : 7 ≤ c) (hu : c ≤ 27)
    (k : ℕ → ℕ) (hk : ∀ j, Nat.Coprime (k j) ifN) :
    ∃ t : Setup η, t.w.anc = s.w.anc ∧ t.w.env = s.w.env ∧ t.w.flag = s.w.flag ∧ t.bank = s.bank ∧
      t.w.L1 = s.w.L1 ∧ t.w.L5 = s.w.L5 ∧ t.w.A = s.w.A.take c ∧ t.w.A.width = c ∧
      t.Alo = t.w.A.take 7 ∧ t.Ahi = t.w.A.drop 7 ∧ t.Alo.width = 7 ∧ t.w.k = k ∧
      t.p = 31 ∧ t.g = 14 ∧ Nonempty t.U4Inst ∧ privateWires t = privateWires s ∧
      t.site1 = .id ∧ t.site2 = .id ∧ t.site5 = .id ∧ t.Valid Model.qs b := by
  have ec : (s.w.A.take c).width = c := List.length_take.trans (min_eq_left (hu.trans h.addr.ge))
  have sub : ∀ q ∈ (s.w.A.take c).qubits, q ∈ s.w.A.qubits := fun _ hq => List.mem_of_mem_take hq
  let w : W1.Setup η := { s.w with
    A := s.w.A.take c
    A_pos := by omega
    anc_width := by rw [ec]; exact hu.trans (h.addr.ge.trans s.w.anc_width)
    k := k
    k_coprime := fun j _ => by rw [h.modulus]; exact hk j
    layout := fun j => by
      obtain ⟨l, e⟩ := s.w.mem_A_get (sub _ (List.get_mem _ j))
      change s.w.A.get l = (s.w.A.take c).get j at e
      rw [← e]
      exact s.w.layout l
    A_scratch := fun q hq => s.w.A_scratch q (sub _ hq)
    A_L := fun _ hq => s.w.A_L (sub _ hq)
    A_anc := fun _ hq => s.w.A_anc (sub _ hq) }
  have lo : (w.A.take 7).width = 7 := List.length_take.trans (min_eq_left (hc.trans ec.ge))
  let t : Setup η := { s with
    w := w
    Alo := w.A.take 7
    Ahi := w.A.drop 7
    A_split := (List.take_append_drop ..).symm
    bank_width := by rw [lo, ← h.split]; exact s.bank_width
    Alo_Ahi := List.disjoint_take_drop w.A.nodup le_rfl
    bank_A := fun _ hq ha => s.bank_A hq (sub _ ha)
    fq_A := fun ha => s.fq_A (sub _ ha)
    site1 := .id
    site2 := .id
    site5 := .id }
  obtain ⟨u⟩ := h.signed
  refine ⟨t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ec, rfl, rfl, lo, rfl, h.p, h.g,
    ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width, u.sU4_eq, u.nodup, u.flag_out, ?_⟩,
    rfl, rfl, rfl, rfl, h.valid⟩
  intro q hq
  obtain ⟨a, e, f, g, j, l⟩ := u.ws_out q hq
  exact ⟨a, fun ha => e (sub _ ha), f, g, j, l⟩

theorem resize {s : Setup η} {b : Model.qs.Basis} (h : Seed s b) (c : ℕ) (hc : 7 ≤ c) (hu : c ≤ 27)
    (k : ℕ → ℕ) (hk : ∀ j, Nat.Coprime (k j) ifN) :
    ∃ t : Setup η, t.w.env = s.w.env ∧ t.w.flag = s.w.flag ∧ t.bank = s.bank ∧
      t.w.L1 = s.w.L1 ∧ t.w.L5 = s.w.L5 ∧ t.w.A = s.w.A.take c ∧ t.w.A.width = c ∧
      t.Alo = t.w.A.take 7 ∧ t.Ahi = t.w.A.drop 7 ∧ t.Alo.width = 7 ∧ t.w.k = k ∧
      t.p = 31 ∧ t.g = 14 ∧ Nonempty t.U4Inst ∧ privateWires t = privateWires s ∧
      t.site1 = .id ∧ t.site2 = .id ∧ t.site5 = .id ∧ t.Valid Model.qs b := by
  obtain ⟨t, _, ht⟩ := resize_with_anc h c hc hu k hk
  exact ⟨t, ht⟩

#print axioms seed
#print axioms resize
end Shor.VE2.Native.LayoutNV
