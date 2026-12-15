/-
Provenance (W1 round 8, by hand). Non-vacuity of the lowered run statement `w1_run_e_low` at variant (e)'s
instance (the witness of `RunENV`, plus the lowering workspaces and the clean start).
-/
import ForShor.Extensions.W1.Proofs.RunLowRun
import ForShor.Extensions.W1.Proofs.RunENV

/-!
# The lowered W1 circuit at the (e) instance

* `gateWorkspaceOK_shaved`: ForShor's policy workspace implies the ancilla-free lowerer's
  (`ofPolicyShaved P` needs no phase-product reserve, and at most the policy's QFT reserve).
* `lowWS_base`: every window over `RunNV.base` (ForShor's standard reference layout) has its lowering workspace:
  the lookups and Hadamards are classical; the step-1/5 QFTs and steps 2–4 are pieces of ForShor's reference
  order-finding circuit, whose workspace ForShor proves (`reference_gateWorkspaceOK`).
* `w1_run_e_low_nonvacuous_at`, `Shor.W1.Reference.w1_run_e_low_nonvacuous`: every premise of `w1_run_e_low` holds
  in `Model.qs` at the (e) instance of `RunENV` (`N = 2^2047 + 1`, pad 58, 157 windows `14 × 27 + 143 × 26`), and the
  lowered circuit succeeds with probability `≥ 0.0112`.
-/

open Shor Shor.PTP Shor.Reference Shor.Readout
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run Shor.W1.Sharp
open Shor.W1.RunNV Shor.W1.RunSharp Shor.W1.RunENV Shor.W1.Lowered Shor.W1.Low Shor.W1.LowRun

namespace Shor.W1.LowENV

/-! ## The ancilla-free lowerer needs no more workspace than the policy -/

theorem qftNeed_mono (res : ℕ → ℕ → ℕ × ℕ) : ∀ n,
    (qftWorkspaceNeedOf AF.zeroNeed n).1 ≤ (qftWorkspaceNeedOf res n).1 ∧
      (qftWorkspaceNeedOf AF.zeroNeed n).2 ≤ (qftWorkspaceNeedOf res n).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [qftWorkspaceNeedOf]
    | 1 => simp [qftWorkspaceNeedOf]
    | k + 2 =>
      have hl := ih ((k + 2) / 2) (by omega)
      have hr := ih (k + 2 - (k + 2) / 2) (by omega)
      rw [qftWorkspaceNeedOf, qftWorkspaceNeedOf]
      simp only [AF.zeroNeed]
      constructor <;> omega

theorem gateWorkspaceOK_shaved (P : ShorLoweringPolicy) :
    ∀ G : Gate, Policy.GateWorkspaceOK P G → (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK G := by
  intro G
  induction G with
  | seq U V ihU ihV => exact fun h => ⟨ihU h.1, ihV h.2⟩
  | adj U ihU => exact fun h => ihU h
  | QFT r =>
    intro h
    refine ⟨?_⟩
    have h1 := h.reserve_large_enough
    have := qftNeed_mono (Policy.reserveNeed P) r.width
    show (qftWorkspaceNeedOf AF.zeroNeed r.width).1 + (qftWorkspaceNeedOf AF.zeroNeed r.width).2 ≤ r.capacity
    unfold Policy.qftWorkspaceNeed at h1
    omega
  | SignedPhaseProd _ x z =>
    intro h
    exact ⟨(workspaceOKOf_policy_iff.mpr h).owned_disjoint, Nat.zero_le _, Nat.zero_le _⟩
  | CSignedPhaseProd ctrl _ x z =>
    intro h
    have hw := cWorkspaceOKOf_policy_iff.mpr h
    exact ⟨⟨hw.owned_disjoint, Nat.zero_le _, Nat.zero_le _⟩, hw.control_disjoint⟩
  | CmpGeConst _ _ _ _ => exact fun h => h
  | CSubConst _ _ _ _ => exact fun h => h
  | idealCtrlModMul _ _ _ _ => exact fun h => h.elim
  | _ => exact fun _ => trivial

theorem ws_adj (L : PhaseProductLowerer) (G : Gate) (h : L.GateWorkspaceOK G) : L.GateWorkspaceOK (Gate.adj G) := h

/-! ## The lowering workspaces at the reference layout -/

section Ws

variable (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m : ℕ)

theorem core_ws : Policy.GateWorkspaceOK P
    (CmodMulInPlaceCore ((inst.a ^ (2 ^ 0)) % inst.N) inst.N (referenceControl P inst m)
      (referenceData P inst m) (referenceWork P inst m) (referenceScratch P inst m) (referenceFlag P inst m)
      (reference_modMulCircuitWorkspaceOK P inst m) (reference_step4Workspace P inst m)) := by
  have h := reference_gateWorkspaceOK P inst m
  have h3 := h.2.2.1
  unfold modExpApproxValid at h3
  rw [show (allocateReferenceLayout P inst m).x.active.qubits = _ from referenceX_qubits_eq P inst m] at h3
  exact h3.1

theorem ws_parts :
    let hw := reference_modMulCircuitWorkspaceOK P inst m
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (IQFT hw.step1Workspace.zExt) ∧
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (step2 inst.N (referenceData P inst m) (referenceWork P inst m) hw) ∧
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (step3 inst.N ((referenceData P inst m).grow 1) (referenceScratch P inst m) (referenceFlag P inst m)) ∧
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (Shor.step4 inst.N ((referenceData P inst m).grow 1) (referenceWork P inst m) (referenceScratch P inst m)
        (referenceFlag P inst m) (reference_step4Workspace P inst m)) ∧
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (Gate.adj (IQFT hw.step5Workspace.zExt)) := by
  intro hw
  have hc := core_ws P inst m
  have hS := gateWorkspaceOK_shaved P
  exact ⟨hS _ hc.1.2.2, hS _ hc.2.1, hS _ hc.2.2.1, hS _ hc.2.2.2.1, hS _ hc.2.2.2.2.2.2⟩

theorem lowWS_classical {η : ℝ} (s : Setup η) :
    s.Lw.GateWorkspaceOK s.LKJ ∧ s.Lw.GateWorkspaceOK s.GH ∧ s.Lw.GateWorkspaceOK (Gate.adj s.GH) :=
  ⟨classical_ws _ _ (classical_lookupGate _ _ _ _), classical_ws _ _ (classical_H_reg _),
    ws_adj _ _ (classical_ws _ _ (classical_H_reg _))⟩

variable {P inst m} in
include hP in
theorem ws_GQ1 (w : Win (base P inst m hP)) : w.setup.Lw.GateWorkspaceOK w.setup.GQ1 := (ws_parts P inst m).1
variable {P inst m} in
include hP in
theorem ws_G2 (w : Win (base P inst m hP)) : w.setup.Lw.GateWorkspaceOK w.setup.G2 := (ws_parts P inst m).2.1
variable {P inst m} in
include hP in
theorem ws_G3 (w : Win (base P inst m hP)) : w.setup.Lw.GateWorkspaceOK w.setup.G3 := (ws_parts P inst m).2.2.1
variable {P inst m} in
include hP in
theorem ws_G4 (w : Win (base P inst m hP)) : w.setup.Lw.GateWorkspaceOK w.setup.G4 :=
  (ws_parts P inst m).2.2.2.1
variable {P inst m} in
include hP in
theorem ws_GQ5 (w : Win (base P inst m hP)) : w.setup.Lw.GateWorkspaceOK w.setup.GQ5 :=
  (ws_parts P inst m).2.2.2.2

include hP in
theorem lowWS_base (w : Win (base P inst m hP)) : LowWS w.setup :=
  ⟨(lowWS_classical w.setup).1, (lowWS_classical w.setup).2.1, ws_GQ1 hP w, ws_G2 hP w, ws_G3 hP w, ws_G4 hP w,
    ws_GQ5 hP w, (lowWS_classical w.setup).2.2⟩

include hP in
theorem resClean_b1 : ResClean (base P inst m hP) (RunNV.b1 P inst m) := by
  have hsd := reference_data_scratch_disjoint P inst m
  have hdw := reference_data_work_disjoint P inst m
  have hdr := (referenceData P inst m).active_reserve_disjoint
  unfold Shor.Disjoint at hdr
  refine ⟨toNat_b1_off P inst m (fun q h1 h2 => ?_), toNat_b1_off P inst m (fun q h1 h2 => ?_),
    toNat_b1_off P inst m (fun q h1 h2 => ?_)⟩
  · have hq : q ∈ (base P inst m hP).env.scratch.ownedQubits := by
      simpa [exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, ExtReg.ownedQubits, x0, ExtReg.ofReg,
        Reg.empty] using h1
    exact hsd (List.mem_append_left _ h2) hq
  · exact hdr h2 (List.mem_of_mem_drop h1)
  · exact hdw (List.mem_append_left _ h2) (List.mem_append_right _ h1)

end Ws

/-! ## The witness -/

section Witness

variable (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
variable (h2048 : Nat.log2 inst.N = 2047)

local notation "WM" => wmE P hP inst h2048
local notation "WS" => wsE P hP inst h2048
local notation "BB" => base P inst ℓe hP
local notation "XX" => xE P inst

set_option maxHeartbeats 1000000 in
include P hP h2048 in
/-- **Non-vacuity of `w1_run_e_low` (the lowered circuit) at the (e) shape**, for any admissible lowering policy
and any 2048-bit instance. -/
theorem w1_run_e_low_nonvacuous_at :
    ∃ (η : ℝ) (B : ChainBase η) (wm ws : List (Win B)) (hws : AllLowWS ws) (x : ExtReg) (b0 b1 : Model.qs.Basis) (T : ℕ → ℕ),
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
      W1ConstsMSB inst.a wm ∧ inst.N = B.env.N ∧ ResClean B b1 ∧
      weightedSuccess (ASize x.active)
          (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
            (ord inst.a inst.N inst.coprime))
          (scLawL Model.qs (LB B) (addrOf ws) (lowOf ws hws) ws.length b1)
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
  have hws : AllLowWS WS := fun j hj => lowWS_base P hP inst ℓe _
  have hclean := resClean_b1 P hP inst ℓe
  refine ⟨_, BB, WM, WS, hws, XX, RegEncoding.zero, RunNV.b1 P inst ℓe, T, hT, hpad, hM, h2048, hwd, hlen, hwk, hreg,
    hslice, hdisjws, hinit', hbasic, hdw, hinput, hvalid, hpool, hk, hN, hclean, ?_⟩
  exact w1_run_e_low WM WS hws inst XX RegEncoding.zero (RunNV.b1 P inst ℓe) T hT hpad hM h2048 hlen hwk hreg
    hslice hdisjws hinit' hbasic hdw hinput hvalid hclean hpool hk hN

end Witness

end Shor.W1.LowENV

open Shor.W1.RunENV in
/-- **`w1_run_e_low` (the lowered W1 circuit) is not vacuous at variant (e)'s instance.** Standard arity-2 lowering policy, `N = 2^2047 + 1`,
`a = 2`, pad 58, 157 windows `14 × 27 + 143 × 26`, `ε = 2⁻²¹`: every premise holds in `Model.qs`, and the success
probability is `≥ 0.0112`. -/
theorem Shor.W1.Reference.w1_run_e_low_nonvacuous :
    ∃ (η : ℝ) (B : Chain.ChainBase η) (wm ws : List (Chain.Win B)) (hws : LowRun.AllLowWS ws) (x : ExtReg) (b0 b1 : Model.qs.Basis)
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
      Run.W1ConstsMSB instE.a wm ∧ instE.N = B.env.N ∧ LowRun.ResClean B b1 ∧
      F0.weightedSuccess (ASize x.active)
          (fun o => r_found (T := T) (fun d => decide ((instE.a ^ d) % instE.N = 1)) o (ASize x.active)
            (ord instE.a instE.N instE.coprime))
          (Low.scLawL Model.qs (LowRun.LB B) (addrOf ws) (LowRun.lowOf ws hws) ws.length b1)
        ≥ 112 / 10000 :=
  Shor.W1.LowENV.w1_run_e_low_nonvacuous_at (standardPolicy 2 (by norm_num)) (standardPolicy_admissible 2 (by norm_num)) instE
    instE_log2

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Reference.w1_run_e_low_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Reference.w1_run_e_low_nonvacuous
