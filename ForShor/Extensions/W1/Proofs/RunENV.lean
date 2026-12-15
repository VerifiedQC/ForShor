/-
Provenance (W1 round 7, by hand). Non-vacuity of `Shor.W1.RunSharp.w1_run_e` at variant (e)'s actual shape
(blind review VE-RUN2, MEDIUM 1).
-/
import ForShor.Extensions.W1.Proofs.RunSharpE
import ForShor.Extensions.W1.Proofs.RunNV

/-!
# `w1_run_e` at the (e) instance: all premises hold together

In ForShor's standard model `Model.qs`:
* the instance is `N = 2^2047 + 1` (2048 bits, odd, divisible by 3) and `a = 2`;
* the registers are ForShor's reference layout at precision level `ℓ = 2^30 − 7`, so `η = 1/(2^30 − 4)` and
  `|work| = |data| + 58` (pad 58), with `|data| = log₂(2N) = 2048`;
* the exponent register `x` has 4096 fresh qubits;
* the chain is variant (e)'s schedule of 157 windows, most significant first: 14 windows of width 27, then 143 of
  width 26 (`14·27 + 143·26 = 4096`). Window `i` addresses its slice of `x` and carries the constants
  `a^(2^(4096 − P_i − w_i + t)) mod N`;
* the pools are a recycled 27-qubit register, with window `i` using its first `w_i` qubits;
* `L1 | L5`, the lookup ancillas and the PTP policy (`AfPtp2048`) are as in `RunNV`.

`w1_run_e_nonvacuous` states every premise of `w1_run_e` and its conclusion (success `≥ 0.0112`).
`Shor.W1.Reference.w1_run_e_nonvacuous` is the instance at the standard arity-2 lowering policy.

No 2048-bit numeral is evaluated: the facts about `N` are proved from `Nat.log2 N = 2047` and `N = 2^2047 + 1`
symbolically.
-/

open Shor Shor.PTP Shor.Reference Shor.Readout
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run Shor.W1.Sharp
open Shor.W1.RunNV Shor.W1.RunSharp

namespace Shor.W1.RunENV

/-! ## The schedule -/

/-- Width of window `i` (most significant first): 14 windows of 27, then 26. -/
def wd (i : ℕ) : ℕ := if i < 14 then 27 else 26

/-- Offset of window `i`. -/
def Pd (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, wd j

theorem Pd_eq (i : ℕ) : Pd i = if i ≤ 14 then 27 * i else 378 + 26 * (i - 14) := by
  induction i with
  | zero => simp [Pd]
  | succ i ih =>
    have : Pd (i + 1) = Pd i + wd i := Finset.sum_range_succ _ _
    rw [this, ih]
    unfold wd
    split_ifs <;> omega

theorem Pd_157 : Pd 157 = 4096 := by rw [Pd_eq]; norm_num

theorem wd_pos (i : ℕ) : 0 < wd i := by unfold wd; split_ifs <;> omega

theorem wd_le (i : ℕ) : wd i ≤ 27 := by unfold wd; split_ifs <;> omega

theorem Pd_wd_le {i : ℕ} (hi : i < 157) : Pd i + wd i ≤ 4096 := by
  rw [Pd_eq]; unfold wd; split_ifs <;> omega

/-- The (e) precision level: `ℓ + 7 = 2^30`. -/
def ℓe : ℕ := 2 ^ 30 - 7

theorem extraBits_e : algorithm1ExtraBitsNat ℓe = 58 := by
  unfold algorithm1ExtraBitsNat ℓe
  rw [show 2 ^ 30 - 7 + 7 = 2 ^ 30 by norm_num, ← pow_mul, Nat.clog_pow 2 _ (by norm_num)]

section Layout

variable (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)

theorem N_bounds (h2048 : Nat.log2 inst.N = 2047) : 2 ^ 2047 ≤ inst.N ∧ inst.N < 2 ^ 2048 := by
  have hN0 : inst.N ≠ 0 := by have := inst.range; omega
  have h1 := Nat.log2_self_le hN0
  have h2 := Nat.lt_log2_self (n := inst.N)
  rw [show 2048 = 2047 + 1 from rfl, ← h2048]
  exact ⟨h1, h2⟩

theorem xw_ge (h2048 : Nat.log2 inst.N = 2047) : 26 ≤ referenceXWidth inst := by
  unfold referenceXWidth
  have hN := (N_bounds inst h2048).1
  have h26 : 2 ^ 26 ≤ inst.N := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hN
  have hsq : inst.N ≤ inst.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have hpos : 2 * inst.N ^ 2 ≠ 0 := by have := inst.range; positivity
  exact (Nat.le_log2 hpos).2 (by omega)

/-- Start of the pools (after the lookup ancillas of `RunNV.base`). -/
def PoolS : ℕ := F P inst ℓe + 2 * referenceDataWidth inst + referenceXWidth inst

/-- Start of the exponent register. -/
def X0 : ℕ := PoolS P inst + 27

/-- The exponent register: 4096 fresh qubits. -/
def xE : ExtReg := ExtReg.ofReg (Reg.interval (X0 P inst) 4096)

/-- A window of the (e) chain over `RunNV.base` at `ℓe`, on fresh qubits `[lo, lo + s)` with `s ≤ 27`. -/
noncomputable def mkWin (h2048 : Nat.log2 inst.N = 2047) (lo s : ℕ) (hs : 0 < s) (hs27 : s ≤ 27)
    (hlo : PoolS P inst ≤ lo) (k : ℕ → ℕ) (hk : ∀ t, Nat.Coprime (k t) inst.N) : Win (base P inst ℓe hP) where
  A := Reg.interval lo s
  A_pos := by rw [interval_width]; exact hs
  anc_width := by
    show (Reg.interval lo s).width ≤ (RunNV.anc P inst ℓe).width + 1
    rw [RunNV.anc, interval_width, interval_width]
    have := xw_ge inst h2048
    omega
  k := k
  k_coprime := fun t _ => hk t
  layout := fun i => by
    have hi : (Reg.interval lo s).get i ∈ (Reg.interval lo s).qubits := List.get_mem _ _
    have hb := (mem_interval_bounds hi).1
    have hf := flag_lt_F P inst ℓe
    unfold PoolS at hlo
    refine ⟨reference_data_work_disjoint P inst ℓe, reference_flag_outside_data P inst ℓe,
      reference_flag_outside_work P inst ℓe, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := data_lt P inst ℓe h; omega
    · have := work_lt P inst ℓe h; omega
    · change (Reg.interval lo s).get i = referenceFlag P inst ℓe at h; omega
  A_scratch := fun _ hq hsc => by
    have := (mem_interval_bounds hq).1; have := scratch_lt P inst ℓe hsc; have := flag_lt_F P inst ℓe
    unfold PoolS at hlo; omega
  A_L := disj_ge (F P inst ℓe + 2 * referenceDataWidth inst)
    (fun _ h => by have := (mem_interval_bounds h).1; unfold PoolS at hlo; omega)
    (fun _ h => (L_bounds P inst ℓe h).2)
  A_anc := disj_ge (F P inst ℓe + 2 * referenceDataWidth inst + referenceXWidth inst)
    (fun _ h => by have := (mem_interval_bounds h).1; unfold PoolS at hlo; omega)
    (fun _ h => (anc_bounds P inst ℓe h).2)

/-- The constants of window `i`. -/
def kE (i t : ℕ) : ℕ := inst.a ^ (2 ^ (4096 - Pd i - wd i + t)) % inst.N

theorem kE_coprime (i t : ℕ) : Nat.Coprime (kE inst i t) inst.N := by
  have hc : Nat.Coprime (inst.a ^ (2 ^ (4096 - Pd i - wd i + t))) inst.N :=
    Nat.Coprime.pow_left _ (Nat.coprime_iff_gcd_eq_one.2 inst.coprime)
  unfold kE Nat.Coprime at *
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

variable (h2048 : Nat.log2 inst.N = 2047)

/-- Window `i` of the coherent chain: the slice `x[4096 − P_i − w_i, 4096 − P_i)`. -/
noncomputable def winM (i : Fin 157) : Win (base P inst ℓe hP) :=
  mkWin P hP inst h2048 (X0 P inst + (4096 - Pd i - wd i)) (wd i) (wd_pos i) (wd_le i)
    (by unfold X0; omega) (kE inst i) (kE_coprime inst i)

/-- Window `i` of the semiclassical chain: the first `w_i` pool qubits. -/
noncomputable def winS (i : Fin 157) : Win (base P inst ℓe hP) :=
  mkWin P hP inst h2048 (PoolS P inst) (wd i) (wd_pos i) (wd_le i) le_rfl (kE inst i) (kE_coprime inst i)

noncomputable def wmE : List (Win (base P inst ℓe hP)) := List.ofFn (winM P hP inst h2048)
noncomputable def wsE : List (Win (base P inst ℓe hP)) := List.ofFn (winS P hP inst h2048)

theorem wmE_length : (wmE P hP inst h2048).length = 157 := List.length_ofFn
theorem wsE_length : (wsE P hP inst h2048).length = 157 := List.length_ofFn

theorem wmE_get (i : ℕ) (h : i < (wmE P hP inst h2048).length) :
    (wmE P hP inst h2048).get ⟨i, h⟩ = winM P hP inst h2048 ⟨i, by rw [wmE_length] at h; exact h⟩ := by
  rw [List.get_eq_getElem]; exact List.getElem_ofFn h

theorem wsE_get (i : ℕ) (h : i < (wsE P hP inst h2048).length) :
    (wsE P hP inst h2048).get ⟨i, h⟩ = winS P hP inst h2048 ⟨i, by rw [wsE_length] at h; exact h⟩ := by
  rw [List.get_eq_getElem]; exact List.getElem_ofFn h

theorem addrOf_wmE {i : ℕ} (hi : i < 157) :
    addrOf (wmE P hP inst h2048) i = Reg.interval (X0 P inst + (4096 - Pd i - wd i)) (wd i) := by
  unfold addrOf
  rw [dite_eq_left (by rw [wmE_length]; exact hi), wmE_get]
  rfl

theorem kOf_wmE {i : ℕ} (hi : i < 157) : kOf (wmE P hP inst h2048) i = kE inst i := by
  unfold kOf
  rw [dite_eq_left (by rw [wmE_length]; exact hi), wmE_get]
  rfl

theorem offset_wmE {i : ℕ} (hi : i ≤ 157) : windowOffset (addrOf (wmE P hP inst h2048)) i = Pd i := by
  unfold windowOffset Pd
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [addrOf_wmE P hP inst h2048 (by rw [Finset.mem_range] at hj; omega), interval_width]

theorem qAt_interval (lo s t : ℕ) (ht : t < s) : Lookup.qAt (Reg.interval lo s) t = lo + t := by
  unfold Lookup.qAt Reg.interval
  simp [List.getD_eq_getElem?_getD, ht]

/-! ## The witness -/

theorem pad_e :
    regSize (base P inst ℓe hP).env.work.active = regSize (base P inst ℓe hP).env.data.active + 58 := by
  have hw : regSize (referenceWork P inst ℓe).active = referenceWorkWidth inst ℓe := regSize_interval _ _
  have hd : regSize (referenceData P inst ℓe).active = referenceDataWidth inst := regSize_interval _ _
  show regSize (referenceWork P inst ℓe).active = regSize (referenceData P inst ℓe).active + 58
  rw [hw, hd, referenceWorkWidth, extraBits_e]

local notation "WM" => wmE P hP inst h2048
local notation "WS" => wsE P hP inst h2048
local notation "BB" => base P inst ℓe hP
local notation "XX" => xE P inst

include P hP h2048 in
/-- **Non-vacuity of `w1_run_e` at the (e) shape**, for any admissible lowering policy and any 2048-bit instance. -/
theorem w1_run_e_nonvacuous_at :
    ∃ (η : ℝ) (B : ChainBase η) (wm ws : List (Win B)) (x : ExtReg) (b0 b1 : Model.qs.Basis) (T : ℕ → ℕ),
      ContinuedFractionSearchComplete T ∧
      regSize B.env.work.active = regSize B.env.data.active + 58 ∧ wm.length = 157 ∧
      Nat.log2 inst.N = 2047 ∧
      (∀ i (hi : i < wm.length), (wm.get ⟨i, hi⟩).A.width = if i < 14 then 27 else 26) ∧
      ws.length = wm.length ∧
      (∀ j (hj : j < ws.length) (hj' : j < wm.length),
        (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k) ∧
      regSize x.active = windowOffset (addrOf wm) wm.length ∧
      (∀ i < wm.length, ∀ t < (addrOf wm i).width,
        Lookup.qAt (addrOf wm i) t =
          Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
            (addrOf wm i).width + t)) ∧
      (∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits) ∧
      Model.qs.eval (initY1 B.env.data.active) (Model.qs.ket b0) = Model.qs.ket b1 ∧
      BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
        (regSize B.env.data.active) ∧
      regSize B.env.data.active = Nat.log2 (2 * inst.N) ∧
      IdealOrderFindingInput Model.qs x B.env.data b0 ∧
      B.Valid Model.qs [] b1 ∧ (∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0) ∧
      W1ConstsMSB inst.a wm ∧ inst.N = B.env.N ∧
      weightedSuccess (ASize x.active)
          (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
            (ord inst.a inst.N inst.coprime))
          (scLaw Model.qs (addrOf ws) (gateOf ws) ws.length b1)
        ≥ 112 / 10000 := by
  obtain ⟨T, hT⟩ := exists_cf
  have hNb := N_bounds inst h2048
  have hN2 : 2 ≤ inst.N := by have := inst.range; omega
  have hpad := pad_e P hP inst
  have hM : (WM).length = 157 := wmE_length P hP inst h2048
  have hwd : ∀ i (hi : i < (WM).length), ((WM).get ⟨i, hi⟩).A.width = if i < 14 then 27 else 26 := by
    intro i hi
    rw [wmE_get]
    exact interval_width _ _
  have hlen : (WS).length = (WM).length := by rw [wsE_length, wmE_length]
  have hwk : ∀ j (hj : j < (WS).length) (hj' : j < (WM).length),
      ((WS).get ⟨j, hj⟩).A.width = ((WM).get ⟨j, hj'⟩).A.width ∧ ((WS).get ⟨j, hj⟩).k = ((WM).get ⟨j, hj'⟩).k := by
    intro j hj hj'
    rw [wsE_get, wmE_get]
    exact ⟨(interval_width _ _).trans (interval_width _ _).symm, rfl⟩
  have hx4096 : regSize (XX).active = 4096 := regSize_interval _ _
  have hoff : windowOffset (addrOf WM) (WM).length = 4096 := by
    rw [hM, offset_wmE P hP inst h2048 le_rfl, Pd_157]
  have hreg : regSize (XX).active = windowOffset (addrOf WM) (WM).length := by rw [hx4096, hoff]
  have hslice : ∀ i < (WM).length, ∀ t < (addrOf WM i).width,
      Lookup.qAt (addrOf WM i) t =
        Lookup.qAt (XX).active (windowOffset (addrOf WM) (WM).length - windowOffset (addrOf WM) i -
          (addrOf WM i).width + t) := by
    intro i hi t ht
    rw [hM] at hi
    rw [addrOf_wmE P hP inst h2048 hi, interval_width] at ht ⊢
    rw [hoff, offset_wmE P hP inst h2048 hi.le]
    have hle := Pd_wd_le hi
    rw [qAt_interval _ _ _ ht]
    show _ = Lookup.qAt (Reg.interval (X0 P inst) 4096) _
    rw [qAt_interval _ _ _ (by omega)]
    omega
  have hF : ∀ q, PoolS P inst ≤ q → F P inst ℓe ≤ q := fun q h => by unfold PoolS at h; omega
  have hxq : ∀ q ∈ (XX).active.qubits, X0 P inst ≤ q := fun q h => (mem_interval_bounds h).1
  have hdisjws : ∀ v ∈ WS, v.A.qubits.Disjoint (XX).active.qubits := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact disj_lt (X0 P inst)
      (fun q h => by
        have := (mem_interval_bounds h).2
        have := wd_le i
        unfold X0; omega)
      hxq
  obtain ⟨hinit, -, hy1, -, hside, -, -⟩ := Model.model_semiclassical_start P inst ℓe
  have hinit' : Model.qs.eval (initY1 (BB).env.data.active) (Model.qs.ket RegEncoding.zero) =
      Model.qs.ket (RunNV.b1 P inst ℓe) := hinit
  have hdw : regSize (BB).env.data.active = Nat.log2 (2 * inst.N) := data_width P inst ℓe
  have hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize (XX).active)
      (regSize (BB).env.data.active) := by
    refine ⟨inst.range.1, inst.range.2, ⟨Nat.coprime_iff_gcd_eq_one.2 inst.coprime, rfl⟩, ?_, ?_, ?_⟩
    · rw [hx4096, show 4096 = 2048 * 2 by norm_num, pow_mul]
      exact Nat.pow_lt_pow_left hNb.2 (by norm_num)
    · rw [hdw, Nat.log2_eq_log_two]
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * inst.N)
      rw [pow_succ] at this
      omega
    · rw [hdw, Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
  have hxd : ExtReg.OwnedDisjoint XX (BB).env.data :=
    disj_ge (F P inst ℓe)
      (fun q h => by
        simp only [xE, ExtReg.ofReg, ExtReg.ownedQubits, Reg.empty, List.append_nil] at h
        have := (mem_interval_bounds h).1; unfold X0 PoolS at this; omega)
      (fun q h => (data_lt P inst ℓe h).trans (flag_lt_F P inst ℓe))
  have hinput : IdealOrderFindingInput Model.qs XX (BB).env.data RegEncoding.zero :=
    ⟨NV.toNat_zero_basis _, NV.toNat_zero_basis _, hxd⟩
  have hvalid : (BB).Valid Model.qs [] (RunNV.b1 P inst ℓe) := by
    obtain ⟨hyF, hw0, hwF, hf0, hs0, hsF⟩ := hside
    refine ⟨⟨⟨?_, hyF, hw0, hwF, hf0⟩, hs0, hsF⟩, ?_, ?_, fun _ h => absurd h (List.not_mem_nil)⟩
    · show RegEncoding.toNat (referenceData P inst ℓe).active (RunNV.b1 P inst ℓe) < inst.N
      have : RegEncoding.toNat (referenceData P inst ℓe).active (RunNV.b1 P inst ℓe) = 1 := hy1
      omega
    · exact toNat_b1_off P inst ℓe (off_data P inst ℓe (fun _ h => (L_bounds P inst ℓe h).1))
    · exact toNat_b1_off P inst ℓe (off_data P inst ℓe (fun _ h => by have := anc_bounds P inst ℓe h; omega))
  have hpool : ∀ v ∈ WS, RegEncoding.toNat v.A (RunNV.b1 P inst ℓe) = 0 := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact toNat_b1_off P inst ℓe (off_data P inst ℓe (fun q h => by
      exact hF q (mem_interval_bounds h).1))
  have hk : W1ConstsMSB inst.a WM := by
    intro i hi t _
    rw [hM] at hi
    rw [kOf_wmE P hP inst h2048 hi, hoff, offset_wmE P hP inst h2048 hi.le, addrOf_wmE P hP inst h2048 hi,
      interval_width]
    rfl
  have hN : inst.N = (BB).env.N := rfl
  refine ⟨_, BB, WM, WS, XX, RegEncoding.zero, RunNV.b1 P inst ℓe, T, hT, hpad, hM, h2048, hwd, hlen, hwk, hreg,
    hslice, hdisjws, hinit', hbasic, hdw, hinput, hvalid, hpool, hk, hN, ?_⟩
  exact w1_run_e WM WS inst XX RegEncoding.zero (RunNV.b1 P inst ℓe) T hT hpad hM h2048 hlen hwk hreg hslice
    hdisjws hinit' hbasic hdw hinput hvalid hpool hk hN

end Layout

end Shor.W1.RunENV

theorem Shor.W1.RunENV.two_lt_pow_add_one (k : ℕ) (hk : 1 ≤ k) : 2 < 2 ^ k + 1 :=
  Nat.lt_succ_of_le (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

theorem Shor.W1.RunENV.coprime_two_pow_add_one (k : ℕ) (hk : k ≠ 0) : Nat.gcd 2 (2 ^ k + 1) = 1 :=
  Nat.coprime_two_left.mpr (Nat.even_pow.mpr ⟨even_two, hk⟩).add_one

theorem Shor.W1.RunENV.log2_pow_add_one (k : ℕ) (hk : 1 ≤ k) : Nat.log2 (2 ^ k + 1) = k := by
  rw [Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inl (by omega))]
  refine ⟨Nat.le_succ _, ?_⟩
  rw [pow_succ]
  have : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  omega

/-- A Shor instance `a = 2`, `N = 2^k + 1` (odd). -/
def Shor.W1.RunENV.mkI (k : ℕ) (hk : 1 ≤ k) : ShorOrderFindingInstance where
  a := 2
  N := 2 ^ k + 1
  range := ⟨by norm_num, Shor.W1.RunENV.two_lt_pow_add_one k hk⟩
  coprime := Shor.W1.RunENV.coprime_two_pow_add_one k (by omega)

/-- The (e) instance: `N = 2^2047 + 1` (2048 bits; odd; `3 ∣ N`), `a = 2`. -/
def Shor.W1.RunENV.instE : ShorOrderFindingInstance := Shor.W1.RunENV.mkI 2047 (by norm_num)

theorem Shor.W1.RunENV.instE_N : Shor.W1.RunENV.instE.N = 2 ^ 2047 + 1 := rfl

theorem Shor.W1.RunENV.instE_log2 : Nat.log2 Shor.W1.RunENV.instE.N = 2047 := by
  rw [Shor.W1.RunENV.instE_N]
  exact Shor.W1.RunENV.log2_pow_add_one 2047 (by norm_num)

open Shor.W1.RunENV in
/-- **`w1_run_e` is not vacuous at variant (e)'s instance.** Standard arity-2 lowering policy, `N = 2^2047 + 1`,
`a = 2`, pad 58, 157 windows `14 × 27 + 143 × 26`, `ε = 2⁻²¹`: every premise holds in `Model.qs`, and the success
probability is `≥ 0.0112`. -/
theorem Shor.W1.Reference.w1_run_e_nonvacuous :
    ∃ (η : ℝ) (B : Chain.ChainBase η) (wm ws : List (Chain.Win B)) (x : ExtReg) (b0 b1 : Model.qs.Basis)
      (T : ℕ → ℕ),
      ContinuedFractionSearchComplete T ∧
      regSize B.env.work.active = regSize B.env.data.active + 58 ∧ wm.length = 157 ∧
      Nat.log2 instE.N = 2047 ∧
      (∀ i (hi : i < wm.length), (wm.get ⟨i, hi⟩).A.width = if i < 14 then 27 else 26) ∧
      ws.length = wm.length ∧
      (∀ j (hj : j < ws.length) (hj' : j < wm.length),
        (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k) ∧
      regSize x.active = windowOffset (addrOf wm) wm.length ∧
      (∀ i < wm.length, ∀ t < (addrOf wm i).width,
        Lookup.qAt (addrOf wm i) t =
          Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
            (addrOf wm i).width + t)) ∧
      (∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits) ∧
      Model.qs.eval (initY1 B.env.data.active) (Model.qs.ket b0) = Model.qs.ket b1 ∧
      BasicSettingAnyM instE.a (ord instE.a instE.N instE.coprime) instE.N (regSize x.active)
        (regSize B.env.data.active) ∧
      regSize B.env.data.active = Nat.log2 (2 * instE.N) ∧
      IdealOrderFindingInput Model.qs x B.env.data b0 ∧
      B.Valid Model.qs [] b1 ∧ (∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0) ∧
      Run.W1ConstsMSB instE.a wm ∧ instE.N = B.env.N ∧
      F0.weightedSuccess (ASize x.active)
          (fun o => r_found (T := T) (fun d => decide ((instE.a ^ d) % instE.N = 1)) o (ASize x.active)
            (ord instE.a instE.N instE.coprime))
          (scLaw Model.qs (addrOf ws) (gateOf ws) ws.length b1)
        ≥ 112 / 10000 :=
  w1_run_e_nonvacuous_at (standardPolicy 2 (by norm_num)) (standardPolicy_admissible 2 (by norm_num)) instE
    instE_log2

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Reference.w1_run_e_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Reference.w1_run_e_nonvacuous
