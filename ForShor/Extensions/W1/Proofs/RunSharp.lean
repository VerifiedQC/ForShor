/-
Provenance (W1 round 6, by hand). The sharp W1 run statement: `Sharp.lean`'s window/chain/coherent bounds, the
factor-1 transfer (`event_bound_one`), and the record of `Proofs/Success.lean` (its nodes N6–N14, reused verbatim)
assembled with `Ewin = M · winErr ε`; plus the numeric evaluation at variant (e)'s parameters.
-/
import ForShor.Extensions.W1.Sharp
import ForShor.Extensions.W1.Proofs.Run

/-!
# W1 run, sharp error term

* `event_bound_one`: for unit states, `|P_ψ(S) − P_φ(S)| ≤ ‖ψ − φ‖` (ForShor's `event_bound_of_dist` has `2‖ψ − φ‖`;
  slack S1 of `scope/ERROR_TERM.md`).
* `w1_record_sharp`, `w1_run_CF_sharp`: **one W1 run succeeds with probability
  `≥ κ / log(log₂ N + 1) − M · winErr ε`** for every free window `ε` (`0 < ε < 1/2`, `2^|work| ε / 2^|data| > 1`),
  `winErr ε = 2√(1/(2(L − 1))) + 2πε`. Same premises as `w1_run_CF`.
* `w1_run_e`: at variant (e)'s shape (`|work| = |data| + 58`, `M = 157`, `N` of 2048 bits) with `ε = 2^-21`:
  **success `≥ 0.0112`** (`e_bound_numeric`: the bound is `≥ 0.0112`; its value is ≈ 0.01222).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run Shor.W1.Sharp

namespace Shor.W1.RunSharp

section Transfer

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]

/-- The event projector `P_S u = Σ_{o ∈ S} Π_o u`. -/
noncomputable def evP (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u : qs.State) : qs.State :=
  ∑ o ∈ S, MeasureClass.measProj (qs := qs) x o.1 u

theorem evP_sub (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u v : qs.State) :
    evP x S (u - v) = evP x S u - evP x S v := by
  unfold evP
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun o _ => map_sub _ _ _

theorem evP_orth (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u : qs.State) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      inner ℂ (MeasureClass.measProj (qs := qs) x i.1 u) (MeasureClass.measProj (qs := qs) x j.1 u) = 0 :=
  fun i _ j _ hij => measProj_inner_eq_zero_of_ne x i.1 j.1 u (fun h => hij (Fin.ext h))

theorem evP_norm_sq (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u : qs.State) :
    ‖evP x S u‖ ^ 2 = ∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 u := by
  unfold evP
  rw [norm_sq_sum_eq_sum_norm_sq_of_orthogonal S _ (evP_orth x S u)]
  rfl

theorem evP_inner_self (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u : qs.State) :
    inner ℂ (evP x S u) u = inner ℂ (evP x S u) (evP x S u) := by
  have h1 : ∀ o : Fin Q, inner ℂ (MeasureClass.measProj (qs := qs) x o.1 u) u =
      inner ℂ (MeasureClass.measProj (qs := qs) x o.1 u) (MeasureClass.measProj (qs := qs) x o.1 u) := by
    intro o
    conv_lhs => rw [← MeasureClass.measProj_idempotent qs x o.1 u]
    exact MeasureClass.measProj_selfAdjoint x o.1 _ u
  unfold evP
  rw [sum_inner, inner_sum]
  simp_rw [sum_inner]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [h1 o, Finset.sum_eq_single o (fun j hj hjo => ?_) (fun h => absurd ho h)]
  rw [measProj_inner_eq_zero_of_ne x j.1 o.1 u (fun h => hjo (Fin.ext h))]

/-- Pythagoras for the event projector. -/
theorem evP_pyth (x : Reg) {Q : ℕ} (S : Finset (Fin Q)) (u : qs.State) :
    ‖u‖ ^ 2 = ‖evP x S u‖ ^ 2 + ‖u - evP x S u‖ ^ 2 := by
  have h0 : inner ℂ (evP x S u) (u - evP x S u) = 0 := by
    rw [inner_sub_right, evP_inner_self, sub_self]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (evP x S u) (u - evP x S u) h0
  rw [add_sub_cancel] at this
  rw [sq, sq, sq]
  exact this

/-- The real inequality behind the factor-1 transfer. -/
theorem transfer_alg {a b c d D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (h1 : a ^ 2 + c ^ 2 = 1) (h2 : b ^ 2 + d ^ 2 = 1) (hDD : (a - b) ^ 2 + (c - d) ^ 2 ≤ D ^ 2) :
    |a ^ 2 - b ^ 2| ≤ D := by
  have key : (a ^ 2 - b ^ 2) ^ 2 ≤ (a - b) ^ 2 + (c - d) ^ 2 := by
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have : a ^ 2 - b ^ 2 = 0 := by rw [ha0, hb0]; ring
      rw [this]; nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]
    by_cases hcd : c + d = 0
    · have hc0 : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      have : a ^ 2 - b ^ 2 = 0 := by rw [hc0] at h1; rw [hd0] at h2; nlinarith
      rw [this]; nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]
    have hX : 0 < (a + b) ^ 2 := by positivity
    have hY : 0 < (c + d) ^ 2 := by positivity
    have hu : (a - b) ^ 2 * (a + b) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by ring
    have hv : (c - d) ^ 2 * (c + d) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by
      have : c ^ 2 - d ^ 2 = -(a ^ 2 - b ^ 2) := by linarith
      calc (c - d) ^ 2 * (c + d) ^ 2 = (c ^ 2 - d ^ 2) ^ 2 := by ring
        _ = (a ^ 2 - b ^ 2) ^ 2 := by rw [this]; ring
    have hsum : (a + b) ^ 2 + (c + d) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a - b), sq_nonneg (c - d)]
    have hXY : (a + b) ^ 2 * (c + d) ^ 2 ≤ (a + b) ^ 2 + (c + d) ^ 2 := by
      nlinarith [sq_nonneg ((a + b) ^ 2 - (c + d) ^ 2)]
    have e : ((a - b) ^ 2 + (c - d) ^ 2) * ((a + b) ^ 2 * (c + d) ^ 2) =
        (a ^ 2 - b ^ 2) ^ 2 * (c + d) ^ 2 + (a ^ 2 - b ^ 2) ^ 2 * (a + b) ^ 2 := by
      linear_combination (c + d) ^ 2 * hu + (a + b) ^ 2 * hv
    have hpos : 0 < (a + b) ^ 2 * (c + d) ^ 2 := mul_pos hX hY
    have hm : (a ^ 2 - b ^ 2) ^ 2 * ((a + b) ^ 2 * (c + d) ^ 2) ≤
        ((a - b) ^ 2 + (c - d) ^ 2) * ((a + b) ^ 2 * (c + d) ^ 2) := by
      rw [e]; nlinarith [mul_nonneg (sq_nonneg (a ^ 2 - b ^ 2)) (sub_nonneg.2 hXY)]
    exact le_of_mul_le_mul_right hm hpos
  have h3 : (a ^ 2 - b ^ 2) ^ 2 ≤ D ^ 2 := key.trans hDD
  have := Real.sqrt_le_sqrt h3
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hD] at this

/-- **Factor-1 transfer.** For unit states the event masses differ by at most the distance. -/
theorem event_bound_one (x : Reg) (Q : ℕ) (ψ φ : qs.State) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (S : Finset (Fin Q)) :
    |∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψ - ∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 φ|
      ≤ ‖ψ - φ‖ := by
  rw [← evP_norm_sq, ← evP_norm_sq]
  refine transfer_alg (norm_nonneg (evP x S ψ)) (norm_nonneg (evP x S φ)) (norm_nonneg (ψ - evP x S ψ))
    (norm_nonneg (φ - evP x S φ)) (norm_nonneg _) ?_ ?_ ?_
  · rw [← evP_pyth, hψ, one_pow]
  · rw [← evP_pyth, hφ, one_pow]
  · rw [evP_pyth x S (ψ - φ), evP_sub]
    have e : ψ - φ - (evP x S ψ - evP x S φ) = (ψ - evP x S ψ) - (φ - evP x S φ) := by abel
    rw [e]
    have k1 := abs_norm_sub_norm_le (evP x S ψ) (evP x S φ)
    have k2 := abs_norm_sub_norm_le (ψ - evP x S ψ) (φ - evP x S φ)
    have k1' := sq_le_sq' (abs_le.mp k1).1 (abs_le.mp k1).2
    have k2' := sq_le_sq' (abs_le.mp k2).1 (abs_le.mp k2).2
    linarith

end Transfer

variable {η : ℝ} {B : ChainBase η}
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The run record of W1 with the sharp error term and factor 1: `Ewin = M · winErr ε`. -/
theorem w1_record_sharp {ε : ℝ} (hε : WinOK ε B.env.data.active B.env.work.active) (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hvalid : B.Valid qs [] b1) (hpool : ∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0)
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N) :
    ∃ H : W1RunHyps qs x.active (ASize x.active) (ord inst.a inst.N inst.coprime)
        (wm.length * winErr ε B.env.data.active B.env.work.active),
      ∀ o, H.pPhys o = scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o := by
  have hx : wm.reverse.flatMap (fun w => w.A.qubits) = x.active.qubits :=
    slice_tiling wm x.active.qubits hreg (fun i hi t ht => hslice i hi t ht)
  have hCD := w1CoherentDistMSB_sharp hε wm inst x b0 b1 hx (consts_reverse inst.a wm hk) hN hinit hvalid
  obtain ⟨hL, hw, hX, hdisj, hVV⟩ := sf_N12_bookkeeping wm ws x hlen hwk hreg hslice hdisjws
  have hout := sf_N8_outside wm ws x hreg hslice
  obtain ⟨hV, hUnc⟩ := sf_N9_actsOff_unconstrained qs (sf_Q ws x wm.length) hout
  have hlaw := sf_N13_apply_SCWindowEq qs wm ws x b1 (scWindowEqIQFTOn_holds qs) hL hw hX
    (fun i hi => by
      have h : i < ws.length := by omega
      have e : sf_V ws i = sf_Vblk (ws.get ⟨i, h⟩).setup := funext fun v => by simp only [sf_V, dite_eq_left h]
      rw [e]
      simp only [addrOf, gateOf, dite_eq_left h]
      exact sf_N6_blockDiag qs _)
    (fun i hi => by
      have h : i < ws.length := by omega
      have h' : i < wm.length := hi
      have e : sf_V ws i = sf_V wm i := funext (fun v => (hVV i hi v).symm)
      have e2 : sf_V wm i = sf_Vblk (wm.get ⟨i, h'⟩).setup := funext fun v => by simp only [sf_V, dite_eq_left h']
      rw [e, e2]
      simp only [addrOf, gateOf, dite_eq_left h']
      exact sf_N6_blockDiag qs _)
    (fun i hi v => by
      have h : i < ws.length := by omega
      simp only [sf_V, dite_eq_left h]
      exact hV _ v)
    (fun i hi v φ hφ => by
      have h : i < ws.length := by omega
      simp only [sf_V, dite_eq_left h]
      exact sf_N7_Vblk_pres qs _ v φ hφ)
    hUnc (sf_N10_Sc_b1 qs b1 hvalid) hdisj (sf_N11_toNat_x_b1 qs x b0 b1 hinit hinput)
    (fun i hi => by
      have h : i < ws.length := by omega
      simp only [addrOf, dite_eq_left h]
      exact hpool _ (List.get_mem _ _))
  have hnorm := sf_N14_norms qs wm inst x b0 b1
  refine ⟨{ pPhys := scLaw qs (addrOf ws) (gateOf ws) ws.length b1
            ψW1 := qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)
            unit_W1 := hnorm.1
            H_W1 := ?_
            H_sc := ?_ }, fun _ => rfl⟩
  · intro S
    have h := event_bound_one x.active (ASize x.active) _ _ hnorm.1 hnorm.2 S
    have e : ∑ o ∈ S, MeasureClass.probMeas (qs := qs) x.active o.1
        (qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)) =
        ∑ o ∈ S, shorPaperOutcomeProb (ASize x.active) (ord inst.a inst.N inst.coprime) o.1 :=
      Finset.sum_congr rfl (fun o _ => idealLawAnyLength_holds qs inst x B.env.data b0 hbasic hinput o)
    rw [e] at h
    exact h.trans hCD
  · intro o _
    show scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o = _
    rw [hlen]; exact hlaw o

/-- **The sharp W1 run statement.** -/
theorem w1_run_CF_sharp {ε : ℝ} (hε : WinOK ε B.env.data.active B.env.work.active) (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hy : regSize B.env.data.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hvalid : B.Valid qs [] b1) (hpool : ∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0)
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        (scLaw qs (addrOf ws) (gateOf ws) ws.length b1)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - wm.length * winErr ε B.env.data.active B.env.work.active := by
  obtain ⟨H, hH⟩ := w1_record_sharp hε wm ws inst x b0 b1 hlen hwk hreg hslice hdisjws hinit hbasic hinput hvalid hpool
    hk hN
  have hp : scLaw qs (addrOf ws) (gateOf ws) ws.length b1 = H.pPhys := (funext hH).symm
  have hrf : (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
      (ord inst.a inst.N inst.coprime)) =
      hitWeight (fun o => OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active))
        (ord inst.a inst.N inst.coprime) := rfl
  rw [hp, hrf, weightedSuccess_congr _ _ H.pPhys (fun o => MeasureClass.probMeas (qs := qs) x.active o H.ψW1)
    H.H_sc, weightedSuccess_hit_eq_event]
  have hev := H.H_W1 (Finset.univ.filter (fun o : Fin (ASize x.active) =>
    OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1 (ASize x.active) =
      ord inst.a inst.N inst.coprime))
  have hlow := (abs_le.mp hev).1
  have hlaw : ∀ o, o < ASize x.active → MeasureClass.probMeas (qs := qs) x.active o
      (qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)) =
        shorPaperOutcomeProb (ASize x.active) (ord inst.a inst.N inst.coprime) o :=
    fun o ho => idealLawAnyLength_holds qs inst x B.env.data b0 hbasic hinput ⟨o, ho⟩
  have hid : ∑ o ∈ Finset.univ.filter (fun o : Fin (ASize x.active) =>
      OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1 (ASize x.active) =
        ord inst.a inst.N inst.coprime),
      shorPaperOutcomeProb (ASize x.active) (ord inst.a inst.N inst.coprime) o.1 =
      probability_of_success (qs := qs) (T := T) (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active) (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active) (evalC := qs.eval)
        (C := orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (ψ := qs.ket b0) := by
    rw [probability_of_success_eq_weighted, hrf, weightedSuccess_congr _ _ _ _ hlaw,
      weightedSuccess_hit_eq_event]
  have hCF := cfAnyLength_holds qs T hT inst x B.env.data b0 hbasic.2.2.2.1 hy hinput
  linarith

end Shor.W1.RunSharp
