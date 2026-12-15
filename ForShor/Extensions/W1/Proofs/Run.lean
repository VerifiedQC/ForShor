/-
Provenance (W1 assembly). New, by hand: the unconditional W1 run statement.
-/
import ForShor.Extensions.W1.Proofs.Success
import ForShor.Extensions.W1.CoherentMSB
import ForShor.Extensions.W1.Lowered

/-!
# W1: one run succeeds

**W1** is windowed ForShor Algorithm 1 on variant (e)'s schedule with the joint `A1 | A5` lookup, ancilla-free
phase triple products, a coherent erase and the windowed semiclassical readout. It is a stepping stone, not
IntegerFactorization's variant (e). Its constants are ForShor's: `stepErr 1600 η` per window, with the factor 2 of
the norm-to-event transfer.

* `w1_run_CF` (**the unconditional run statement**). The physical (semiclassical) outcome law of the W1 window Gates
  on the pools, post-processed by ForShor's continued fractions, finds the order with probability at least
  `κ / log(log₂ N + 1) − 2 · M · stepErr 1600 η`, at any exponent length `m` with `N² < 2^m` (no `2^m ≤ 2N²`).
  It discharges, with their proved theorems:
  - N3 (`idealLawAnyLength_holds`) and N3b (`cfAnyLength_holds`);
  - `SCWindowEqIQFTOn` (`scWindowEqIQFTOn_holds`);
  - `W1CoherentDistMSB` (`CoherentMSB.w1CoherentDistMSB_holds`);
  - `W1FamilyE2` (`sf_W1FamilyE2`).

  Its only premises are the layout and input facts, and the constants of the base (`W1ConstsMSB`).
* `w1_run_ekera` (**separately labelled, strong-bound corollary**). The same run with Ekerå's post-processing, under
  Ekerå 2024 Thm 3 as the named hypothesis `EkeraThm3` (not proved here): `≥ ekeraThm3Bound − 2 · M · stepErr`.
* `w1_lowered_windows`: every window's lowered circuit (`Wlow`) equals the window on reserve-clean valid states
  (`Setup.loweredWindowEq_holds`, T6).

Bookkeeping proved here:
- `slice_tiling`: the slice layout of `W1FamilyE2` implies that the reversed windows tile `x`;
- `consts_reverse`: the most-significant-first constants give `ConstsFrom a 0 wm.reverse`.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0

namespace Shor.W1.Run

variable {η : ℝ} {B : ChainBase η}

/-! ## Window offsets over a list of windows -/

theorem addrOf_cons_zero (w : Win B) (l : List (Win B)) : addrOf (w :: l) 0 = w.A := by
  simp [addrOf]

theorem addrOf_cons_succ (w : Win B) (l : List (Win B)) (i : ℕ) : addrOf (w :: l) (i + 1) = addrOf l i := by
  unfold addrOf
  by_cases h : i < l.length
  · rw [dite_eq_left (by simpa using h), dite_eq_left h]; rfl
  · rw [dite_eq_right (by simpa using h), dite_eq_right h]

theorem windowOffset_cons_succ (w : Win B) (l : List (Win B)) (i : ℕ) :
    windowOffset (addrOf (w :: l)) (i + 1) = w.A.width + windowOffset (addrOf l) i := by
  unfold windowOffset
  rw [Finset.sum_range_succ', addrOf_cons_zero, add_comm]
  simp only [addrOf_cons_succ]

theorem windowOffset_zero (A : ℕ → Reg) : windowOffset A 0 = 0 := by simp [windowOffset]

theorem windowOffset_succ_le (A : ℕ → Reg) {i M : ℕ} (h : i < M) :
    windowOffset A i + (A i).width ≤ windowOffset A M := by
  unfold windowOffset
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt h))

/-! ## The slice layout is a reverse tiling -/

/-- **Slice ⇒ reverse tiling.** If the address registers of `l` (window `0` first, most significant) sit at the
slices `X[L − P_i − w_i + t]` of a list `X` of length `L = P_M`, then the reversed windows' address qubits, in
order, are `X`. -/
theorem slice_tiling : ∀ (l : List (Win B)) (X : List ℕ),
    X.length = windowOffset (addrOf l) l.length →
    (∀ i < l.length, ∀ t < (addrOf l i).width,
      (addrOf l i).qubits.getD t 0 =
        X.getD (windowOffset (addrOf l) l.length - windowOffset (addrOf l) i - (addrOf l i).width + t) 0) →
    l.reverse.flatMap (fun w => w.A.qubits) = X
  | [], X, hlen, _ => by
    have : X.length = 0 := by simpa [windowOffset] using hlen
    simp [List.eq_nil_of_length_eq_zero this]
  | w :: l, X, hlen, hs => by
    have hL : windowOffset (addrOf (w :: l)) (w :: l).length = w.A.width + windowOffset (addrOf l) l.length :=
      windowOffset_cons_succ w l l.length
    set L' := windowOffset (addrOf l) l.length with hL'
    have hlenX : X.length = w.A.width + L' := by rw [hlen, hL]
    -- the low part: the remaining windows
    have h1 : l.reverse.flatMap (fun w => w.A.qubits) = X.take L' := by
      refine slice_tiling l (X.take L') (by rw [List.length_take]; omega) (fun i hi t ht => ?_)
      have := hs (i + 1) (by rw [List.length_cons]; omega) t (by rw [addrOf_cons_succ]; exact ht)
      rw [addrOf_cons_succ, hL, windowOffset_cons_succ] at this
      have hle := windowOffset_succ_le (addrOf l) hi
      have hidx : L' - windowOffset (addrOf l) i - (addrOf l i).width + t < L' := by omega
      rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx]
      congr 2
      omega
    -- the top part: window 0
    have h2 : w.A.qubits = X.drop L' := by
      apply List.ext_getElem
      · rw [List.length_drop]; simp [Reg.width] at hlenX ⊢; omega
      · intro t ht1 ht2
        have ht : t < w.A.width := ht1
        have := hs 0 (by rw [List.length_cons]; omega) t (by rw [addrOf_cons_zero]; exact ht)
        rw [addrOf_cons_zero, hL, windowOffset_zero, Nat.sub_zero] at this
        rw [List.getElem_drop]
        have hlt : L' + t < X.length := by omega
        rw [show w.A.width + L' - w.A.width + t = L' + t by omega, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem hlt] at this
        simp only [Option.getD_some] at this
        exact this
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h1, h2, List.take_append_drop]

/-! ## The constants of the base -/

/-- The constants of window `i` of `l` (zero past the end). -/
def kOf (l : List (Win B)) (i : ℕ) : ℕ → ℕ := if h : i < l.length then (l.get ⟨i, h⟩).k else fun _ => 0

theorem kOf_cons_zero (w : Win B) (l : List (Win B)) : kOf (w :: l) 0 = w.k := by simp [kOf]

theorem kOf_cons_succ (w : Win B) (l : List (Win B)) (i : ℕ) : kOf (w :: l) (i + 1) = kOf l i := by
  unfold kOf
  by_cases h : i < l.length
  · rw [dite_eq_left (by simpa using h), dite_eq_left h]; rfl
  · rw [dite_eq_right (by simpa using h), dite_eq_right h]

/-- **The constants premise, most significant window first:** window `i`'s bit `t` carries
`a^(2^(L − P_i − w_i + t)) mod N`, the exponent bit its slice of `x` holds. -/
def W1ConstsMSB (a : ℕ) (l : List (Win B)) : Prop :=
  ∀ i < l.length, ∀ t < (addrOf l i).width,
    kOf l i t = a ^ (2 ^ (windowOffset (addrOf l) l.length - windowOffset (addrOf l) i - (addrOf l i).width + t))
      % B.env.N

theorem constsFrom_append (a : ℕ) :
    ∀ (l₁ l₂ : List (Win B)) (e : ℕ), ConstsFrom a e l₁ →
      ConstsFrom a (e + (l₁.map fun w => w.A.width).sum) l₂ → ConstsFrom a e (l₁ ++ l₂)
  | [], l₂, e, _, h₂ => by simpa using h₂
  | w :: l₁, l₂, e, h₁, h₂ => by
    refine ⟨h₁.1, constsFrom_append a l₁ l₂ (e + w.A.width) h₁.2 ?_⟩
    simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using h₂

theorem windowOffset_eq_sum : ∀ (l : List (Win B)),
    windowOffset (addrOf l) l.length = (l.map fun w => w.A.width).sum
  | [] => by simp [windowOffset]
  | w :: l => by
    rw [List.length_cons, windowOffset_cons_succ, windowOffset_eq_sum l, List.map_cons, List.sum_cons]

/-- **MSB constants ⇒ `ConstsFrom a 0` of the reversed chain.** -/
theorem consts_reverse (a : ℕ) : ∀ (l : List (Win B)), W1ConstsMSB a l → ConstsFrom a 0 l.reverse
  | [], _ => trivial
  | w :: l, h => by
    rw [List.reverse_cons]
    refine constsFrom_append a l.reverse [w] 0 (consts_reverse a l fun i hi t ht => ?_) ⟨fun t ht => ?_, trivial⟩
    · have := h (i + 1) (by rw [List.length_cons]; omega) t (by rw [addrOf_cons_succ]; exact ht)
      rw [kOf_cons_succ, addrOf_cons_succ, List.length_cons, windowOffset_cons_succ, windowOffset_cons_succ] at this
      rw [this]
      congr 3
      omega
    · have := h 0 (by rw [List.length_cons]; omega) t (by rw [addrOf_cons_zero]; exact ht)
      rw [kOf_cons_zero, addrOf_cons_zero, List.length_cons, windowOffset_cons_succ, windowOffset_zero,
        Nat.sub_zero] at this
      rw [this, List.map_reverse, List.sum_reverse, ← windowOffset_eq_sum]
      congr 3
      omega

/-! ## The run -/

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The run record of W1 from the proved components. -/
theorem w1_record (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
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
        (2 * (wm.length * stepErr 1600 η)),
      ∀ o, H.pPhys o = scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o := by
  have hx : wm.reverse.flatMap (fun w => w.A.qubits) = x.active.qubits :=
    slice_tiling wm x.active.qubits hreg (fun i hi t ht => hslice i hi t ht)
  have hCD := CoherentMSB.w1CoherentDistMSB_holds B wm inst x b0 b1 hx (consts_reverse inst.a wm hk) hN hinit
    hvalid
  exact sf_W1FamilyE2 qs B wm ws inst x b0 b1 (idealLawAnyLength_holds qs) (scWindowEqIQFTOn_holds qs) hCD hlen
    hwk hreg hslice hdisjws hinit hbasic hinput hvalid hpool

/-- **The unconditional W1 run statement (continued-fraction post-processing).** -/
theorem w1_run_CF (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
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
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - 2 * (wm.length * stepErr 1600 η) := by
  obtain ⟨H, hH⟩ := w1_record wm ws inst x b0 b1 hlen hwk hreg hslice hdisjws hinit hbasic hinput hvalid hpool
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

/-- **Strong-bound corollary, labelled: conditional on Ekerå 2024 Thm 3 (`EkeraThm3`, a named hypothesis, not
proved).** The same W1 run with Ekerå's post-processing. -/
theorem w1_run_ekera (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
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
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N)
    (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ) (H_Thm3 : EkeraThm3 (ord inst.a inst.N inst.coprime) post)
    (m ℓ Bk : ℕ) (c : ℝ) (hQ : ASize x.active = 2 ^ (m + ℓ)) (hm0 : 0 < m) (hℓ0 : 0 < ℓ)
    (H_Carm : ord inst.a inst.N inst.coprime < 2 ^ m) (hr2 : ord inst.a inst.N inst.coprime ^ 2 < 2 ^ (m + ℓ))
    (hB : 1 ≤ Bk) (hBmax : (2 * Bk + 1) * ord inst.a inst.N inst.coprime < 2 ^ (m + ℓ)) (hc : 1 ≤ c) :
    weightedSuccess (ASize x.active) (hitWeight (post m ℓ Bk c) (ord inst.a inst.N inst.coprime))
        (scLaw qs (addrOf ws) (gateOf ws) ws.length b1)
      ≥ ekeraThm3Bound m ℓ Bk c (ord inst.a inst.N inst.coprime) - 2 * (wm.length * stepErr 1600 η) := by
  obtain ⟨H, hH⟩ := w1_record wm ws inst x b0 b1 hlen hwk hreg hslice hdisjws hinit hbasic hinput hvalid hpool
    hk hN
  rw [show scLaw qs (addrOf ws) (gateOf ws) ws.length b1 = H.pPhys from (funext hH).symm]
  exact w1_run x.active (ASize x.active) m ℓ Bk c _ post H_Thm3 hQ hm0 hℓ0 H_Carm hr2 hB hBmax hc H

omit [MeasureClass qs] in
/-- **T6 at every window:** each lowered W1 window equals the window on reserve-clean valid states. -/
theorem w1_lowered_windows [MeasureClass qs] (l : List (Win B)) : ∀ w ∈ l, LoweredWindowEq qs w.setup :=
  fun w _ => w.setup.loweredWindowEq_holds

end Shor.W1.Run

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Run.w1_run_CF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Run.w1_run_CF

/-- info: 'Shor.W1.Run.w1_run_ekera' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Run.w1_run_ekera
