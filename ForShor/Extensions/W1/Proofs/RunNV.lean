/-
Provenance (W1 run non-vacuity). New, by hand.
-/
import ForShor.Extensions.W1.Proofs.Run
import ForShor.Extensions.W1.Proofs.ReadoutNV
import ForShor.ShorVerification.Model.Standard.SemiclassicalShorModel
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# W1 run: non-vacuity

Every premise of `Shor.W1.Run.w1_run_CF` holds at once in ForShor's standard model `Model.qs`, and its lower bound
is positive there.

The witness is built on ForShor's reference layout `allocateReferenceLayout P inst ℓ` (registers and the all-zero
start). On top of it:
- the joint lookup word `L1 | L5`, the lookup ancillas and one pool register sit on fresh qubits above the flag;
- there is one window on the whole exponent register, with constants `a^(2^t) mod N`;
- the PTP policy is ForShor's `AfPtp2048`.

The precision level `ℓ` is chosen with `η ≤ shorPrecision`, so `2 · stepErr 1600 η ≤ κ / (2 log(log₂ N + 1))`.

* `w1_run_nonvacuous_at`: for every admissible lowering policy and every instance.
* `Shor.W1.Reference.w1_run_nonvacuous`: the concrete form, at the standard arity-2 policy and `N = 15`, `a = 2`.
-/

open Shor Shor.PTP Shor.Reference Shor.Readout
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run

namespace Shor.W1.RunNV

/-! ## Separation helpers -/

theorem disj_lt {l₁ l₂ : List ℕ} (c : ℕ) (h₁ : ∀ q ∈ l₁, q < c) (h₂ : ∀ q ∈ l₂, c ≤ q) : l₁.Disjoint l₂ := by
  intro q a b
  have := h₁ q a
  have := h₂ q b
  omega

theorem disj_ge {l₁ l₂ : List ℕ} (c : ℕ) (h₁ : ∀ q ∈ l₁, c ≤ q) (h₂ : ∀ q ∈ l₂, q < c) : l₁.Disjoint l₂ := by
  intro q a b
  have := h₁ q a
  have := h₂ q b
  omega

theorem interval_width (lo s : ℕ) : (Reg.interval lo s).width = s := regSize_interval lo s

theorem coprime_pow_mod (a N : ℕ) (h : Nat.gcd a N = 1) (t : ℕ) : Nat.Coprime (a ^ (2 ^ t) % N) N := by
  have hc : Nat.Coprime (a ^ (2 ^ t)) N := Nat.Coprime.pow_left _ (Nat.coprime_iff_gcd_eq_one.2 h)
  unfold Nat.Coprime at hc ⊢
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

/-! ## The reference layout sits below its flag -/

section Ref

variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ)

theorem owned_lt_flag {q : ℕ}
    (hq : q ∈ (referenceX P inst m).ownedQubits ∨ q ∈ (referenceData P inst m).ownedQubits ∨
      q ∈ (referenceWork P inst m).ownedQubits ∨ q ∈ (referenceScratch P inst m).ownedQubits) :
    q < referenceFlag P inst m := by
  have e1 : referenceXReserveStart inst = referenceXWidth inst := rfl
  have e2 : referenceDataStart P inst m = referenceXReserveStart inst + referenceXReserveSize P inst m := rfl
  have e3 : referenceDataReserveStart P inst m = referenceDataStart P inst m + referenceDataWidth inst := rfl
  have e4 : referenceWorkStart P inst m = referenceDataReserveStart P inst m + referenceDataReserveSize P inst m :=
    rfl
  have e5 : referenceWorkReserveStart P inst m = referenceWorkStart P inst m + referenceWorkWidth inst m := rfl
  have e6 : referenceScratchStart P inst m = referenceWorkReserveStart P inst m + referenceWorkReserveSize P inst m :=
    rfl
  have e7 : referenceScratchReserveStart P inst m = referenceScratchStart P inst m + referenceScratchWidth inst m :=
    rfl
  have e8 : referenceFlag P inst m = referenceScratchReserveStart P inst m + referenceScratchReserveSize P inst m :=
    rfl
  simp only [referenceX, referenceData, referenceWork, referenceScratch, ExtReg.ownedQubits, ExtReg.withReserve,
    List.mem_append] at hq
  rcases hq with (h | h) | (h | h) | (h | h) | (h | h)
  · have := (mem_interval_bounds (lo := 0) (size := referenceXWidth inst) h).2; omega
  · have := (mem_interval_bounds (lo := referenceXReserveStart inst) (size := referenceXReserveSize P inst m) h).2
    omega
  · have := (mem_interval_bounds (lo := referenceDataStart P inst m) (size := referenceDataWidth inst) h).2; omega
  · have := (mem_interval_bounds (lo := referenceDataReserveStart P inst m)
      (size := referenceDataReserveSize P inst m) h).2
    omega
  · have := (mem_interval_bounds (lo := referenceWorkStart P inst m) (size := referenceWorkWidth inst m) h).2; omega
  · have := (mem_interval_bounds (lo := referenceWorkReserveStart P inst m)
      (size := referenceWorkReserveSize P inst m) h).2
    omega
  · have := (mem_interval_bounds (lo := referenceScratchStart P inst m) (size := referenceScratchWidth inst m) h).2
    omega
  · have := (mem_interval_bounds (lo := referenceScratchReserveStart P inst m)
      (size := referenceScratchReserveSize P inst m) h).2
    omega

theorem x_lt {q : ℕ} (h : q ∈ (referenceX P inst m).active.qubits) : q < referenceFlag P inst m :=
  owned_lt_flag P inst m (Or.inl (List.mem_append_left _ h))

theorem data_lt {q : ℕ} (h : q ∈ (referenceData P inst m).ownedQubits) : q < referenceFlag P inst m :=
  owned_lt_flag P inst m (Or.inr (Or.inl h))

theorem work_lt {q : ℕ} (h : q ∈ (referenceWork P inst m).ownedQubits) : q < referenceFlag P inst m :=
  owned_lt_flag P inst m (Or.inr (Or.inr (Or.inl h)))

theorem scratch_lt {q : ℕ} (h : q ∈ (referenceScratch P inst m).ownedQubits) : q < referenceFlag P inst m :=
  owned_lt_flag P inst m (Or.inr (Or.inr (Or.inr h)))

theorem data_active_lt {q : ℕ} (h : q ∈ (referenceData P inst m).active.qubits) : q < referenceFlag P inst m :=
  data_lt P inst m (List.mem_append_left _ h)

theorem x_width : (referenceX P inst m).active.width = referenceXWidth inst := interval_width _ _

theorem data_width : (referenceData P inst m).active.width = referenceDataWidth inst := interval_width _ _

theorem xw_pos (P : ShorLoweringPolicy) : 0 < referenceXWidth inst := by
  have := referenceX_pos P inst 0
  rw [allocateReferenceLayout_x_width] at this
  exact this

/-! ## Fresh registers above the flag -/

/-- First fresh qubit. -/
def F : ℕ := referenceFlag P inst m + 1

def L1 : Reg := Reg.interval (F P inst m) (referenceDataWidth inst)
def L5 : Reg := Reg.interval (F P inst m + referenceDataWidth inst) (referenceDataWidth inst)
def anc : Reg := Reg.interval (F P inst m + 2 * referenceDataWidth inst) (referenceXWidth inst)
def pool : Reg :=
  Reg.interval (F P inst m + 2 * referenceDataWidth inst + referenceXWidth inst) (referenceXWidth inst)

theorem L_bounds {q : ℕ} (h : q ∈ (L1 P inst m).qubits ++ (L5 P inst m).qubits) :
    F P inst m ≤ q ∧ q < F P inst m + 2 * referenceDataWidth inst := by
  rcases List.mem_append.1 h with h | h
  · have := mem_interval_bounds h; omega
  · have := mem_interval_bounds h; omega

theorem anc_bounds {q : ℕ} (h : q ∈ (anc P inst m).qubits) :
    F P inst m + 2 * referenceDataWidth inst ≤ q ∧
      q < F P inst m + 2 * referenceDataWidth inst + referenceXWidth inst :=
  mem_interval_bounds h

theorem pool_bounds {q : ℕ} (h : q ∈ (pool P inst m).qubits) :
    F P inst m + 2 * referenceDataWidth inst + referenceXWidth inst ≤ q :=
  (mem_interval_bounds h).1

theorem flag_lt_F : referenceFlag P inst m < F P inst m := Nat.lt_succ_self _

/-! ## The environment, the chain base and the windows -/

/-- Algorithm 1's environment on the reference layout. -/
noncomputable def env : Algorithm1Env (referencePrecision m) where
  N := inst.N
  data := referenceData P inst m
  work := referenceWork P inst m
  scratch := referenceScratch P inst m
  modulus_gt_one := by have := inst.range; omega
  data_capacity := by
    have hn : regSize (referenceData P inst m).active = Nat.log2 (2 * inst.N) := data_width P inst m
    simpa [ASize, hn] using shor_data_capacity_from_log2 inst.N
  precision := reference_algorithm1Precision P inst m
  circuit_workspace := reference_modMulCircuitWorkspaceOK P inst m

/-- The chain base: the reference layout, fresh lookup word and ancillas, ForShor's `AfPtp2048` PTP policy. -/
noncomputable def base (hP : P.Admissible) : ChainBase (referencePrecision m) where
  env := env P inst m
  flag := referenceFlag P inst m
  step4 := reference_step4Workspace P inst m
  L1 := L1 P inst m
  L5 := L5 P inst m
  L1_width := (interval_width _ _).trans (data_width P inst m).symm
  L5_width := (interval_width _ _).trans (data_width P inst m).symm
  L15 := interval_disjoint_of_end_le (le_refl _)
  anc := anc P inst m
  L_anc := disj_lt (F P inst m + 2 * referenceDataWidth inst) (fun _ h => (L_bounds P inst m h).2)
    (fun _ h => (anc_bounds P inst m h).1)
  L_data := disj_ge (F P inst m) (fun _ h => (L_bounds P inst m h).1)
    (fun _ h => (data_lt P inst m h).trans (flag_lt_F P inst m))
  L_work := disj_ge (F P inst m) (fun _ h => (L_bounds P inst m h).1)
    (fun _ h => (work_lt P inst m h).trans (flag_lt_F P inst m))
  L_scratch := disj_ge (F P inst m) (fun _ h => (L_bounds P inst m h).1)
    (fun _ h => (scratch_lt P inst m h).trans (flag_lt_F P inst m))
  anc_data := disj_ge (F P inst m) (fun _ h => by have := anc_bounds P inst m h; omega)
    (fun _ h => (data_lt P inst m h).trans (flag_lt_F P inst m))
  anc_work := disj_ge (F P inst m) (fun _ h => by have := anc_bounds P inst m h; omega)
    (fun _ h => (work_lt P inst m h).trans (flag_lt_F P inst m))
  anc_scratch := disj_ge (F P inst m) (fun _ h => by have := anc_bounds P inst m h; omega)
    (fun _ h => (scratch_lt P inst m h).trans (flag_lt_F P inst m))
  flag_L := fun h => by have := L_bounds P inst m h; have := flag_lt_F P inst m; omega
  flag_anc := fun h => by have := anc_bounds P inst m h; have := flag_lt_F P inst m; omega
  Pt := PolicySubmission.Policies.AfPtp2048.policy
  Pt_check := PolicySubmission.Policies.AfPtp2048.check
  P := P
  P_adm := hP

variable (hP : P.Admissible)

/-- The constants `a^(2^t) mod N`. -/
def kc (t : ℕ) : ℕ := inst.a ^ (2 ^ t) % inst.N

/-- The one window: the whole exponent register. -/
noncomputable def winX : Win (base P inst m hP) where
  A := (referenceX P inst m).active
  A_pos := referenceX_pos P inst m
  anc_width := by
    show (referenceX P inst m).active.width ≤ (anc P inst m).width + 1
    rw [x_width, anc, interval_width]; omega
  k := kc inst
  k_coprime := fun t _ => coprime_pow_mod inst.a inst.N inst.coprime t
  layout := fun i => by
    have hi : (referenceX P inst m).active.get i ∈ (referenceX P inst m).active.qubits := List.get_mem _ _
    exact ⟨reference_data_work_disjoint P inst m, reference_flag_outside_data P inst m,
      reference_flag_outside_work P inst m,
      fun h => reference_exponent_data_disjoint P inst m (List.mem_append_left _ hi) h,
      reference_controls_outside_work P inst m _ hi,
      fun h => reference_flag_outside_controls P inst m (by
        rw [← show (referenceX P inst m).active.get i = referenceFlag P inst m from h]; exact hi)⟩
  A_scratch := fun _ hq hs => reference_exponent_scratch_disjoint P inst m (List.mem_append_left _ hq) hs
  A_L := disj_lt (F P inst m) (fun _ h => (x_lt P inst m h).trans (flag_lt_F P inst m))
    (fun _ h => (L_bounds P inst m h).1)
  A_anc := disj_lt (F P inst m) (fun _ h => (x_lt P inst m h).trans (flag_lt_F P inst m))
    (fun _ h => by have := anc_bounds P inst m h; omega)

/-- The pool window (fresh qubits, same width and constants). -/
noncomputable def winP : Win (base P inst m hP) where
  A := pool P inst m
  A_pos := by rw [pool, interval_width]; exact xw_pos inst P
  anc_width := by
    show (pool P inst m).width ≤ (anc P inst m).width + 1
    rw [pool, anc, interval_width, interval_width]; omega
  k := kc inst
  k_coprime := fun t _ => coprime_pow_mod inst.a inst.N inst.coprime t
  layout := fun i => by
    have hi : (pool P inst m).get i ∈ (pool P inst m).qubits := List.get_mem _ _
    have hb := pool_bounds P inst m hi
    have hf := flag_lt_F P inst m
    refine ⟨reference_data_work_disjoint P inst m, reference_flag_outside_data P inst m,
      reference_flag_outside_work P inst m, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := data_lt P inst m h; omega
    · have := work_lt P inst m h; omega
    · change (pool P inst m).get i = referenceFlag P inst m at h; omega
  A_scratch := fun _ hq hs => by
    have := pool_bounds P inst m hq; have := scratch_lt P inst m hs; have := flag_lt_F P inst m; omega
  A_L := disj_ge (F P inst m + 2 * referenceDataWidth inst) (fun _ h => by have := pool_bounds P inst m h; omega)
    (fun _ h => (L_bounds P inst m h).2)
  A_anc := disj_ge (F P inst m + 2 * referenceDataWidth inst + referenceXWidth inst)
    (fun _ h => pool_bounds P inst m h) (fun _ h => (anc_bounds P inst m h).2)

/-- The start ket: data `= 1`, everything else zero. -/
noncomputable def b1 : Model.qs.Basis :=
  semiclassicalStartKet (qs := Model.qs) (referenceData P inst m) RegEncoding.zero

theorem toNat_b1_off {r : Reg} (h : r.qubits.Disjoint (referenceData P inst m).active.qubits) :
    RegEncoding.toNat r (b1 P inst m) = 0 := by
  unfold b1 semiclassicalStartKet
  rw [Lookup.toNat_writeNat_disjoint h, NV.toNat_zero_basis]

theorem off_data {r : Reg} (h : ∀ q ∈ r.qubits, F P inst m ≤ q) :
    r.qubits.Disjoint (referenceData P inst m).active.qubits :=
  disj_ge (F P inst m) h (fun _ hq => (data_active_lt P inst m hq).trans (flag_lt_F P inst m))

theorem offset_one : windowOffset (addrOf [winX P inst m hP]) [winX P inst m hP].length =
    (referenceX P inst m).active.width := by
  simp [windowOffset, addrOf_cons_zero]
  rfl

end Ref

/-- A complete continued-fraction search bound (as `Model.exists_continuedFractionSearchComplete`). -/
theorem exists_cf : ∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T := by
  have h : ∀ Q o : ℕ, ∃ n, (GenContFract.of ((o : ℝ) / (Q : ℝ))).TerminatedAt n := fun Q o =>
    (GenContFract.terminates_iff_rat ((o : ℝ) / (Q : ℝ))).mpr
      ⟨(o : ℚ) / (Q : ℚ), by push_cast; rfl⟩
  classical
  refine ⟨fun Q => ∑ o ∈ Finset.range Q, (Classical.choose (h Q o) + 1), ?_⟩
  intro Q o ho
  refine ⟨Classical.choose (h Q o), ?_, Classical.choose_spec (h Q o)⟩
  have hle : Classical.choose (h Q o) + 1 ≤
      ∑ o' ∈ Finset.range Q, (Classical.choose (h Q o') + 1) :=
    Finset.single_le_sum (f := fun o' => Classical.choose (h Q o') + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ho)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hle

/-- At `η ≤ shorPrecision N x` the one-window error term is at most half the ideal bound. -/
theorem err_le (N : ℕ) (hN : 2 ≤ N) (x : Reg) (hx : 0 < regSize x) {η : ℝ}
    (hη : η ≤ shorPrecision N x) :
    2 * stepErr 1600 η ≤ κ / (2 * Real.log ((Nat.log2 N : ℝ) + 1)) := by
  have hlog : 0 < Nat.log2 N := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_pos Nat.one_lt_two hN
  have hL : (0 : ℝ) < Real.log ((Nat.log2 N : ℝ) + 1) := by
    apply Real.log_pos
    have : (0 : ℝ) < (Nat.log2 N : ℝ) := by exact_mod_cast hlog
    linarith
  have hκ := κ_pos
  have hm : (1 : ℝ) ≤ (regSize x : ℝ) := by exact_mod_cast hx
  unfold shorPrecision at hη
  generalize Real.log ((Nat.log2 N : ℝ) + 1) = L at hη hL ⊢
  generalize (regSize x : ℝ) = r at hη hm
  have hL0 : L ≠ 0 := hL.ne'
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hden : 51200 * L ^ 2 ≤ 51200 * r ^ 2 * L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg L)]
  have hq : κ ^ 2 / (51200 * r ^ 2 * L ^ 2) ≤ κ ^ 2 / (51200 * L ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hsq : (κ / (4 * L)) ^ 2 = 3200 * (κ ^ 2 / (51200 * L ^ 2)) := by field_simp; ring
  have h1 : 2 * (1600 * η) ≤ (κ / (4 * L)) ^ 2 := by rw [hsq]; linarith
  have h3 : stepErr 1600 η ≤ κ / (4 * L) := by
    unfold stepErr
    calc Real.sqrt (2 * (1600 * η)) ≤ Real.sqrt ((κ / (4 * L)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = κ / (4 * L) := Real.sqrt_sq (by positivity)
  have h4 : 2 * (κ / (4 * L)) = κ / (2 * L) := by field_simp; ring
  linarith

open RunNV in
/-- **W1 run non-vacuity, for every admissible lowering policy and every instance.** -/
theorem w1_run_nonvacuous_at (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) :
    ∃ (η : ℝ) (B : ChainBase η) (wm ws : List (Win B)) (x : ExtReg) (b0 b1 : Model.qs.Basis) (T : ℕ → ℕ),
      ContinuedFractionSearchComplete T ∧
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
      0 < κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - 2 * (wm.length * stepErr 1600 η) ∧
      weightedSuccess (ASize x.active)
          (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
            (ord inst.a inst.N inst.coprime))
          (scLaw Model.qs (addrOf ws) (gateOf ws) ws.length b1)
        ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - 2 * (wm.length * stepErr 1600 η) := by
  have hN2 : 2 ≤ inst.N := by have := inst.range; omega
  -- the precision level
  set s := shorPrecision inst.N (referenceXActive inst) with hs
  have hx0 : 0 < regSize (referenceXActive inst) := by
    have := referenceX_pos P inst 0; rwa [allocateReferenceLayout_x_active] at this
  have hspos : 0 < s := Model.shorPrecision_pos inst.N hN2 _ hx0
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (1 / s)
  have hprec : referencePrecision ℓ ≤ s := by
    unfold referencePrecision
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hspos] at hℓ
    nlinarith
  obtain ⟨T, hT⟩ := exists_cf
  set B := base P inst ℓ hP
  set w := winX P inst ℓ hP
  set p := winP P inst ℓ hP
  set x := referenceX P inst ℓ
  -- the premises
  have hlen : [p].length = [w].length := rfl
  have hwk : ∀ j (hj : j < [p].length) (hj' : j < [w].length),
      ([p].get ⟨j, hj⟩).A.width = ([w].get ⟨j, hj'⟩).A.width ∧ ([p].get ⟨j, hj⟩).k = ([w].get ⟨j, hj'⟩).k := by
    intro j hj hj'
    have : j = 0 := by simpa using hj
    subst this
    refine ⟨?_, rfl⟩
    show (pool P inst ℓ).width = (referenceX P inst ℓ).active.width
    rw [pool, interval_width, x_width]
  have hw1 := offset_one P inst ℓ hP
  have hreg : regSize x.active = windowOffset (addrOf [w]) [w].length := hw1.symm
  have hslice : ∀ i < [w].length, ∀ t < (addrOf [w] i).width,
      Lookup.qAt (addrOf [w] i) t =
        Lookup.qAt x.active (windowOffset (addrOf [w]) [w].length - windowOffset (addrOf [w]) i -
          (addrOf [w] i).width + t) := by
    intro i hi t _
    have : i = 0 := by simpa using hi
    subst this
    rw [hw1, windowOffset_zero, addrOf_cons_zero]
    show Lookup.qAt x.active t = Lookup.qAt x.active (x.active.width - 0 - x.active.width + t)
    congr 1
    omega
  have hdisjws : ∀ v ∈ [p], v.A.qubits.Disjoint x.active.qubits := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact disj_ge (F P inst ℓ) (fun _ h => by have := pool_bounds P inst ℓ h; omega)
      (fun _ h => (x_lt P inst ℓ h).trans (flag_lt_F P inst ℓ))
  obtain ⟨hinit, -, hy1, -, hside, -, -⟩ := Model.model_semiclassical_start P inst ℓ
  have hinit' : Model.qs.eval (initY1 B.env.data.active) (Model.qs.ket RegEncoding.zero) =
      Model.qs.ket (b1 P inst ℓ) := hinit
  have hdw : regSize B.env.data.active = Nat.log2 (2 * inst.N) := data_width P inst ℓ
  have hxw : regSize x.active = Nat.log2 (2 * inst.N ^ 2) := x_width P inst ℓ
  have hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active) := by
    refine ⟨inst.range.1, inst.range.2, ⟨Nat.coprime_iff_gcd_eq_one.2 inst.coprime, rfl⟩, ?_, ?_, ?_⟩
    · rw [hxw, Nat.log2_eq_log_two]
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * inst.N ^ 2)
      generalize inst.N ^ 2 = M at this ⊢
      rw [pow_succ] at this
      omega
    · rw [hdw, Nat.log2_eq_log_two]
      have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * inst.N)
      rw [pow_succ] at this
      omega
    · rw [hdw, Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
  have hinput : IdealOrderFindingInput Model.qs x B.env.data RegEncoding.zero :=
    ⟨NV.toNat_zero_basis _, NV.toNat_zero_basis _, reference_exponent_data_disjoint P inst ℓ⟩
  have hvalid : B.Valid Model.qs [] (b1 P inst ℓ) := by
    obtain ⟨hyF, hw0, hwF, hf0, hs0, hsF⟩ := hside
    refine ⟨⟨⟨?_, hyF, hw0, hwF, hf0⟩, hs0, hsF⟩, ?_, ?_, fun _ h => absurd h (List.not_mem_nil)⟩
    · show RegEncoding.toNat (referenceData P inst ℓ).active (b1 P inst ℓ) < inst.N
      have : RegEncoding.toNat (referenceData P inst ℓ).active (b1 P inst ℓ) = 1 := hy1
      omega
    · exact toNat_b1_off P inst ℓ (off_data P inst ℓ (fun _ h => (L_bounds P inst ℓ h).1))
    · exact toNat_b1_off P inst ℓ (off_data P inst ℓ (fun _ h => by have := anc_bounds P inst ℓ h; omega))
  have hpool : ∀ v ∈ [p], RegEncoding.toNat v.A (b1 P inst ℓ) = 0 := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact toNat_b1_off P inst ℓ (off_data P inst ℓ (fun _ h => by have := pool_bounds P inst ℓ h; omega))
  have hk : W1ConstsMSB inst.a [w] := by
    intro i hi t _
    have : i = 0 := by simpa using hi
    subst this
    rw [hw1, windowOffset_zero, kOf_cons_zero, addrOf_cons_zero]
    show inst.a ^ (2 ^ t) % inst.N = inst.a ^ (2 ^ (x.active.width - 0 - x.active.width + t)) % inst.N
    congr 3
    omega
  have hN : inst.N = B.env.N := rfl
  have hpos : 0 < κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - 2 * ([w].length * stepErr 1600 (referencePrecision ℓ)) := by
    have hlog : 0 < Nat.log2 inst.N := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_pos Nat.one_lt_two hN2
    have hL : (0 : ℝ) < Real.log ((Nat.log2 inst.N : ℝ) + 1) := by
      apply Real.log_pos
      have : (0 : ℝ) < (Nat.log2 inst.N : ℝ) := by exact_mod_cast hlog
      linarith
    have he := err_le inst.N hN2 (referenceXActive inst) hx0 hprec
    have hκ := κ_pos
    have hhalf : κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) < κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) := by
      apply div_lt_div_of_pos_left hκ hL; linarith
    rw [List.length_singleton, Nat.cast_one, one_mul]
    linarith
  exact ⟨_, B, [w], [p], x, RegEncoding.zero, b1 P inst ℓ, T, hT, hlen, hwk, hreg, hslice, hdisjws, hinit', hbasic,
    hdw, hinput, hvalid, hpool, hk, hN, hpos,
    w1_run_CF [w] [p] inst x RegEncoding.zero (b1 P inst ℓ) T hT hlen hwk hreg hslice hdisjws hinit' hbasic hdw
      hinput hvalid hpool hk hN⟩

end Shor.W1.RunNV

/-- The concrete instance `N = 15`, `a = 2`. -/
def Shor.W1.RunNV.inst15 : ShorOrderFindingInstance := ⟨2, 15, by norm_num, by norm_num⟩

/-- **W1 run non-vacuity (concrete).** At the standard arity-2 lowering policy and `N = 15`, `a = 2`: every premise
of `w1_run_CF` holds in `Model.qs`, the lower bound is positive, and W1 meets it. -/
theorem Shor.W1.Reference.w1_run_nonvacuous :
    ∃ (η : ℝ) (B : Chain.ChainBase η) (wm ws : List (Chain.Win B)) (x : ExtReg) (b0 b1 : Model.qs.Basis)
      (T : ℕ → ℕ),
      ContinuedFractionSearchComplete T ∧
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
      BasicSettingAnyM Shor.W1.RunNV.inst15.a
        (ord Shor.W1.RunNV.inst15.a Shor.W1.RunNV.inst15.N Shor.W1.RunNV.inst15.coprime)
        Shor.W1.RunNV.inst15.N (regSize x.active) (regSize B.env.data.active) ∧
      regSize B.env.data.active = Nat.log2 (2 * Shor.W1.RunNV.inst15.N) ∧
      IdealOrderFindingInput Model.qs x B.env.data b0 ∧
      B.Valid Model.qs [] b1 ∧ (∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0) ∧
      Run.W1ConstsMSB Shor.W1.RunNV.inst15.a wm ∧ Shor.W1.RunNV.inst15.N = B.env.N ∧
      0 < κ / Real.log ((Nat.log2 Shor.W1.RunNV.inst15.N : ℝ) + 1) - 2 * (wm.length * stepErr 1600 η) ∧
      F0.weightedSuccess (ASize x.active)
          (fun o => r_found (T := T)
            (fun d => decide ((Shor.W1.RunNV.inst15.a ^ d) % Shor.W1.RunNV.inst15.N = 1)) o (ASize x.active)
            (ord Shor.W1.RunNV.inst15.a Shor.W1.RunNV.inst15.N Shor.W1.RunNV.inst15.coprime))
          (scLaw Model.qs (addrOf ws) (gateOf ws) ws.length b1)
        ≥ κ / Real.log ((Nat.log2 Shor.W1.RunNV.inst15.N : ℝ) + 1) - 2 * (wm.length * stepErr 1600 η) :=
  Shor.W1.RunNV.w1_run_nonvacuous_at (standardPolicy 2 (by norm_num)) (standardPolicy_admissible 2 (by norm_num))
    Shor.W1.RunNV.inst15

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Reference.w1_run_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Reference.w1_run_nonvacuous
