import ForShor.Extensions.VE2.Windowed.TernaryRecovery

/-!
# W04 / W05 / R02 · Parametric Leaf Context, Pad-Slot Cleanliness & 155-Leaf Cut Lifting (`GeneralLeafContextV2`)

Parametric leaf context, version 2. It provides:

1. **Tightened & wired `LeafWireMap` + `PaidClean` (zero dead definitions):**
   * Enforces `0 < localRange`, `catStart + 33 ≤ localRange`, explicit `xLocal`/`zLocal` width,
     `Nodup`, range, and pairwise disjointness (`x`, `z`, `cat` non-overlapping inside `localRange`),
     plus `padWires`/`paidReg`/`R.cat` disjointness and `R.cat.width = 33`.
   * Proves `LeafWireMap.physical_disjoint` (injective placement lifts local disjointness to
     physical wire disjointness) and wires BOTH `LeafWireMap` and `PaidClean` (via
     `LeafWireMap.CleanInv b := PadClean wm.padWires b ∧ PaidClean wm.paidReg b`) directly into
     `MappedLeafStep` and `leafStep_of_wireMap` via `mapped_measured`.
   * Provides the concrete `rec56WireMap` instance for `rec56` (`Endpoint.place_range` + `cat_port`
     + `paid_disjoint`) and bridges `PaidClean (Lease.paid R extras)` to `Clean R extras`.
2. **Genuine compute–body–uncompute pad-cleanliness sandwiches (`NProg` / `MeasuredAction` level):**
   * `padClean_of_involution_sandwich` (& `_span`): for ANY `BasisTrace.Trace`-verified `prep`
     confined to `¬ S` and ANY real intervening `body : NProg` confined to `S` (with pads in `¬ S`),
     `prep ++ body ++ NProg.adj prep` preserves `body`'s full `MeasuredAction` (phase and basis
     transition on `S`) across single kets and arbitrary superpositions AND satisfies the exact
     equivalence `PadClean pads y ↔ PadClean pads b` on the post-body basis state `y`.
   * `padClean_of_cnot_sandwich` (& `_span`): specializes to `[NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p]`
     with `Within (fun q => q ∉ pads ∧ q ≠ ctrl) body`.
   * `padClean_of_cnot_read_sandwich`: covers bodies that actively *read* the computed pad wire `p`
     while preserving `ctrl`, `p`, and other pads, proving `PadClean pads w ↔ PadClean pads b`.
3. **Unified cut-lifting without dead lemmas or kernel `whnf` blowup:**
   * `leafSingle_cut` (parameterized by `target : Model.qs.Basis → Model.qs.State`) is the single-block
     base theorem used by BOTH `leafChain_cut` (arbitrary `L`-leaf chains) AND `cut_of_ternaryContext`
     (bridging `Ternary.Context` directly without delegating to `Ternary.cut` and without triggering
     kernel projection reduction on `Ternary.effect` or unfolding `Low.prog`).
   * `cut_of_context56` lifts `Context56` through `rec56Step` and `leafChain_cut`.
4. **Non-trivial concrete `NOp`-gate non-vacuity witnesses (`prog ≠ []`, `L = 2`, `tcost > 0`, `numMeas > 0`):**
   * `leafChain_nonvacuous`: concrete `demoRun : RunLayout`, concrete `demoWireMap : LeafWireMap demoRun`,
     a 2-step chain combining `leafStep_of_wireMap` (`NOp.x`, `NOp.and`, `NOp.rot`, `NOp.andAdj`)
     and `padClean_of_cnot_sandwich` (`NOp.cx` sandwich around `NOp.cx`/`NOp.rot`), proving
     `CutTerms`, `tcost = 4`, `numMeas = 1`, `chainPhase = -1 ≠ 1`, `chainBasis ≠ id`, and
     `demoWireMap.CleanInv` preservation via `leafChain_cut` and `leafChain_ledger`.
   * `cnot_read_sandwich_nonvacuous`: concrete pad-reading `NOp.cx`/`NOp.rot`/`NOp.cx` witness
     showing both clean restoration (phase `-1`) and dirty-pad survival via `↔`.
   * `exactCuts_nonvacuous`: concrete `(demoInstalled, demoRun, 0)` witness for `exactCuts_of_leafChains`
     with non-empty `u1`/`u2`/`u5`, `tcost = 2 > 0` per site, and non-identity `site1`/`site2`/`site5`.

## Scope
This module is a parametric compositional lifting layer. Concrete `LeafWireMap` and `MappedLeafStep`
instantiations for the 155 phase leaves (`55` U1 + `45` U2 + `55` U5) and concrete
full-run `before`/`after` program-splitting proofs (`hu1`/`hu2`/`hu5`) are not constructed in
this module. `rec55PadRoots` is a literal wire list
taken from the pad allocation of the `rec55 → rec56` handoff; the link between that allocation
and the literal is outside Lean's kernel.
-/

open Shor Shor.W1 Shor.VE2 Shor.VE2.Native Shor.VE2.Native.Installed
open Shor.VE2.Native.GeneralLeaf Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic
open Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Shor.Reference (referencePrecision)
open Shor.W1.RunENV (ℓe)

namespace Shor.VE2.Native.GeneralContext

/-! ## 1. Pad-slot and workspace cleanliness invariants -/

/-- Literal 10 reused pad root wires of the `rec55 → rec56` handoff. -/
def rec55PadRoots : List ℕ :=
  [4626, 4627, 4628, 4629, 4630, 4647, 4648, 4649, 4650, 4651]

/-- Every listed pad wire holds bit `false` in basis state `b`. -/
def PadClean (pads : List ℕ) (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ pads, RegEncoding.bit q b = false

/-- Every qubit in a paid workspace register holds bit `false` in basis state `b`. -/
def PaidClean (paidReg : Reg) (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ paidReg.qubits, RegEncoding.bit q b = false

/-- The all-zero basis state satisfies `PadClean` on any pad list. -/
theorem padClean_zero (pads : List ℕ) : PadClean pads (RegEncoding.zero : Model.qs.Basis) := by
  intro q _
  exact RegEncoding.bit_zero q

/-- The all-zero basis state satisfies `PadClean` on the 10 `rec55` pad roots. -/
theorem padClean_rec55_zero : PadClean rec55PadRoots (RegEncoding.zero : Model.qs.Basis) :=
  padClean_zero rec55PadRoots

/-- The all-zero basis state satisfies `PaidClean` on any paid register. -/
theorem paidClean_zero (paidReg : Reg) : PaidClean paidReg (RegEncoding.zero : Model.qs.Basis) := by
  intro q _
  exact RegEncoding.bit_zero q

/-- Exact definitional bridge between `PaidClean` and `Lease.Clean`. -/
theorem paidClean_iff_clean (R : RunLayout) (extras : List ℕ) (b : Model.qs.Basis) :
    PaidClean (Lease.paid R extras) b ↔ Clean R extras b :=
  Iff.rfl

/-! ### 1a. `BasisTrace.Trace` frame, transport, and adjoint infrastructure -/

/-- Relabelling by `id` leaves every `NOp` unchanged. -/
theorem relabel_id (o : NOp) : relabel id o = o := by
  induction o with
  | When _ _ ih => simp only [relabel, ih]
  | _ => rfl

/-- Mapping by `id` leaves every `NProg` unchanged. -/
theorem mapped_id (p : NProg) : mapped id p = p := by
  unfold mapped
  have h : relabel id = id := funext relabel_id
  rw [h, List.map_id]

/-- Every `BasisTrace.Trace` yields a full `MeasuredAction`. -/
theorem trace_to_measuredAction {p : NProg} {x y : Model.qs.Basis} {α : ℂ}
    (ht : BasisTrace.Trace p x y α) :
    MeasuredAction p (Model.qs.ket x) (α • Model.qs.ket y) := by
  obtain ⟨hp, he, hadj, hcoh⟩ := BasisTrace.Trace.sound (qs := Model.qs) ht
  exact ⟨hp, hadj, hcoh, he, BasisTrace.Trace.measured_at (qs := Model.qs) ht⟩

/-- Frame preservation for `BasisTrace.Trace`: any qubit outside `S` is left bit-for-bit
unchanged by any program satisfying `Within S p`. -/
theorem trace_frame {S : ℕ → Prop} {p : NProg} {x y : Model.qs.Basis} {α : ℂ}
    (ht : BasisTrace.Trace p x y α) (hw : Within S p) :
    ∀ q, ¬ S q → RegEncoding.bit q y = RegEncoding.bit q x := by
  induction ht with
  | nil => intro _ _; rfl
  | @bit o x _ =>
    intro q hq
    have hwo : Within (· ∈ o.qubits.toFinset) [o] := by
      intro o' ho' r hr
      rw [List.mem_singleton.mp ho'] at hr
      exact List.mem_toFinset.mpr hr
    have hf := mapped_step_frame (D := Model.qs.Basis) hwo id x q (by
      intro hmem
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
      change r = q at hreq
      subst hreq
      exact hq (hw o List.mem_cons_self r (List.mem_toFinset.mp hr)))
    rw [relabel_id] at hf
    exact hf
  | rot => intro _ _; rfl
  | @append p₁ p₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hw₁ : Within S p₁ := fun o ho => hw o (List.mem_append_left _ ho)
    have hw₂ : Within S p₂ := fun o ho => hw o (List.mem_append_right _ ho)
    intro q hq
    exact (ih₂ hw₂ q hq).trans (ih₁ hw₁ q hq)

/-- Disjoint-state transport for `BasisTrace.Trace`: if `p` satisfies `Within S p` and `u` agrees
with `x` on every wire in `S`, then `p` runs from `u` with the exact same phase `α`, producing a
state `v` agreeing with `y` on `S` and with `u` outside `S`. -/
theorem trace_transport_within {S : ℕ → Prop} {p : NProg} {x y u : Model.qs.Basis} {α : ℂ}
    (ht : BasisTrace.Trace p x y α) (hw : Within S p)
    (hagree : ∀ q, S q → RegEncoding.bit q u = RegEncoding.bit q x) :
    ∃ v : Model.qs.Basis,
      BasisTrace.Trace p u v α ∧
      (∀ q, S q → RegEncoding.bit q v = RegEncoding.bit q y) ∧
      (∀ q, ¬ S q → RegEncoding.bit q v = RegEncoding.bit q u) := by
  have hwSup : Within (· ∈ NProg.support p) p := fun o ho q hq => mem_support.mpr ⟨o, ho, hq⟩
  have hsub : ∀ q ∈ NProg.support p, S q := fun q hq => by
    obtain ⟨o, ho, hqo⟩ := mem_support.mp hq
    exact hw o ho q hqo
  have ha : MapAgree id (NProg.support p) x u := fun q hq => hagree q (hsub q hq)
  obtain ⟨v, hv, hav, hfv⟩ :=
    mapped_trace (ρ := id) (S := NProg.support p) ht hwSup (by intro _ _ _ _ h; exact h) ha
  rw [mapped_id] at hv
  refine ⟨v, hv, ?_, ?_⟩
  · intro q hq
    by_cases hm : q ∈ NProg.support p
    · exact hav q hm
    · have hnot : q ∉ (NProg.support p).image id := fun h => by
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp h
        change r = q at hreq
        subst hreq
        exact hm hr
      have hvu : RegEncoding.bit q v = RegEncoding.bit q u := hfv q hnot
      have hyx : RegEncoding.bit q y = RegEncoding.bit q x := trace_frame ht hwSup q hm
      rw [hvu, hagree q hq, hyx]
  · intro q hq
    have hnot : q ∉ (NProg.support p).image id := fun h => by
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp h
      change r = q at hreq
      subst hreq
      exact hq (hsub r hr)
    exact hfv q hnot

/-- Exact reversibility of `BasisTrace.Trace`: every traced program `p` admits a trace of
`NProg.adj p` inverting its basis transition and cancelling its phase (`α * α' = 1`). -/
theorem trace_adj {p : NProg} {x y : Model.qs.Basis} {α : ℂ}
    (ht : BasisTrace.Trace p x y α) :
    ∃ α' : ℂ, BasisTrace.Trace (NProg.adj p) y x α' ∧ α * α' = 1 := by
  induction ht with
  | nil x =>
    exact ⟨1, BasisTrace.Trace.nil x, mul_one 1⟩
  | @bit o x hr =>
    refine ⟨1, ?_, mul_one 1⟩
    have hready : BasisTrace.Ready (sf_stepB o x) o.adjOp ∧
        sf_stepB o.adjOp (sf_stepB o x) = x := by
      cases o with
      | x t =>
        refine ⟨trivial, ?_⟩
        apply RegEncoding.basis_ext
        intro r
        rw [sf_bit_stepB, sf_bits_stepB]
        by_cases hrt : r = t
        · subst hrt
          simp only [NOp.adjOp, sf_stepF_x, Function.update_self, sf_bits_apply]
          cases RegEncoding.bit r x <;> rfl
        · simp only [NOp.adjOp, sf_stepF_x, Function.update_of_ne hrt, sf_bits_apply]
      | cx c t =>
        have hct : c ≠ t := hr
        refine ⟨hct, ?_⟩
        apply RegEncoding.basis_ext
        intro r
        rw [sf_bit_stepB, sf_bits_stepB]
        by_cases hrt : r = t
        · subst hrt
          simp only [NOp.adjOp, sf_stepF_cx, Function.update_self,
            Function.update_of_ne hct, sf_bits_apply]
          cases RegEncoding.bit r x <;> cases RegEncoding.bit c x <;> rfl
        · simp only [NOp.adjOp, sf_stepF_cx, Function.update_of_ne hrt, sf_bits_apply]
      | and a b t v w =>
        cases v <;> cases w <;> try exact False.elim hr
        obtain ⟨⟨hab, hat, hbt⟩, hclean⟩ := hr
        refine ⟨⟨⟨hab, hat, hbt⟩, ?_⟩, ?_⟩
        · simp only [sf_bit_stepB, sf_stepF_and, Function.update_self,
            Function.update_of_ne hat, Function.update_of_ne hbt, sf_bits_apply, hclean]
          rcases Bool.eq_false_or_eq_true (RegEncoding.bit a x) with ha | ha <;>
            rcases Bool.eq_false_or_eq_true (RegEncoding.bit b x) with hb | hb <;>
            simp [ha, hb]
        · apply RegEncoding.basis_ext
          intro r
          rw [sf_bit_stepB, sf_bits_stepB]
          by_cases hrt : r = t
          · subst hrt
            simp only [NOp.adjOp, sf_stepF_andAdj, sf_stepF_and, Function.update_self,
              Function.update_of_ne hat, Function.update_of_ne hbt, sf_bits_apply]
            rcases Bool.eq_false_or_eq_true (RegEncoding.bit r x) with hrx | hrx <;>
              rcases Bool.eq_false_or_eq_true (RegEncoding.bit a x) with ha | ha <;>
              rcases Bool.eq_false_or_eq_true (RegEncoding.bit b x) with hb | hb <;>
              simp [hrx, ha, hb]
          · simp only [NOp.adjOp, sf_stepF_andAdj, sf_stepF_and,
              Function.update_of_ne hrt, sf_bits_apply]
      | andAdj a b t v w =>
        cases v <;> cases w <;> try exact False.elim hr
        obtain ⟨⟨hab, hat, hbt⟩, hholds⟩ := hr
        refine ⟨⟨⟨hab, hat, hbt⟩, ?_⟩, ?_⟩
        · simp only [sf_bit_stepB, sf_stepF_andAdj, Function.update_self,
            sf_bits_apply, hholds]
          rcases Bool.eq_false_or_eq_true (RegEncoding.bit a x) with ha | ha <;>
            rcases Bool.eq_false_or_eq_true (RegEncoding.bit b x) with hb | hb <;>
            simp [ha, hb]
        · apply RegEncoding.basis_ext
          intro r
          rw [sf_bit_stepB, sf_bits_stepB]
          by_cases hrt : r = t
          · subst hrt
            simp only [NOp.adjOp, sf_stepF_and, sf_stepF_andAdj, Function.update_self,
              Function.update_of_ne hat, Function.update_of_ne hbt, sf_bits_apply]
            rcases Bool.eq_false_or_eq_true (RegEncoding.bit r x) with hrx | hrx <;>
              rcases Bool.eq_false_or_eq_true (RegEncoding.bit a x) with ha | ha <;>
              rcases Bool.eq_false_or_eq_true (RegEncoding.bit b x) with hb | hb <;>
              simp [hrx, ha, hb]
          · simp only [NOp.adjOp, sf_stepF_and, sf_stepF_andAdj,
              Function.update_of_ne hrt, sf_bits_apply]
      | _ => exact False.elim hr
    change BasisTrace.Trace [o.adjOp] (sf_stepB o x) x 1
    have hbit : BasisTrace.Trace [o.adjOp] (sf_stepB o x) (sf_stepB o.adjOp (sf_stepB o x)) 1 :=
      BasisTrace.Trace.bit hready.1
    rw [hready.2] at hbit
    exact hbit
  | rot x q j ng =>
    refine ⟨BasisTrace.rotPhase x q j (!ng), BasisTrace.Trace.rot x q j (!ng), ?_⟩
    unfold BasisTrace.rotPhase
    split_ifs
    · rw [← Complex.exp_add]
      have hneg : rotAngle j (!ng) = -rotAngle j ng := by
        cases ng <;> simp [rotAngle] <;> ring
      rw [hneg, Angle.toReal_neg]
      have hzero : ((Angle.toReal (rotAngle j ng) : ℝ) : ℂ) * Complex.I +
          ((-Angle.toReal (rotAngle j ng) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [hzero, Complex.exp_zero]
    · exact mul_one 1
  | @append p₁ p₂ _ _ _ α β _ _ ih₁ ih₂ =>
    obtain ⟨α₁', ht₁, hmul₁⟩ := ih₁
    obtain ⟨α₂', ht₂, hmul₂⟩ := ih₂
    refine ⟨α₂' * α₁', ?_, ?_⟩
    · rw [adj_append]
      exact ht₂.append ht₁
    · calc
        (α * β) * (α₂' * α₁') = (α * α₁') * (β * α₂') := by ring
        _ = 1 * 1 := by rw [hmul₁, hmul₂]
        _ = 1 := mul_one 1

/-! ### 1b. Genuine compute–body–uncompute pad-cleanliness sandwiches -/

/-- **General compute–body–uncompute involution sandwich (`NProg` / `MeasuredAction`):**
Given any traced `prep : NProg` confined outside `S` (`Within (fun q => ¬ S q) prep`),
any real intervening leaf body `body : NProg` confined inside `S` (`Within S body`),
and pad wires outside `S` (`∀ r ∈ pads, ¬ S r`):
1. `prep ++ body ++ NProg.adj prep` executes the exact `MeasuredAction` of `body` (`|b⟩ ↦ β • |y⟩`),
   preserving `body`'s phase `β` and non-pad basis transition `b ↦ y` while uncomputing `prep`.
2. The post-body basis state `y` satisfies `PadClean pads y` **if and only if** `b` satisfied
   `PadClean pads b` (zero verbatim hypothesis pass-through; dirty pads survive). -/
theorem padClean_of_involution_sandwich {S : ℕ → Prop} (pads : List ℕ)
    (prep body : NProg) (b u y : Model.qs.Basis) (α β : ℂ)
    (hpad_disj : ∀ r ∈ pads, ¬ S r)
    (hprep_within : Within (fun q => ¬ S q) prep)
    (hbody_within : Within S body)
    (hprep : BasisTrace.Trace prep b u α)
    (hbody : BasisTrace.Trace body b y β) :
    MeasuredAction (prep ++ body ++ NProg.adj prep) (Model.qs.ket b) (β • Model.qs.ket y) ∧
    (PadClean pads y ↔ PadClean pads b) := by
  have hub : ∀ q, S q → RegEncoding.bit q u = RegEncoding.bit q b :=
    fun q hq => trace_frame hprep hprep_within q (not_not.mpr hq)
  obtain ⟨v, hv_trace, hv_S, hv_notS⟩ := trace_transport_within hbody hbody_within hub
  obtain ⟨α', hadj_trace, hα_cancel⟩ := trace_adj hprep
  obtain ⟨w, hw_trace, hw_notS, hw_S⟩ :=
    trace_transport_within hadj_trace (within_adj hprep_within) hv_notS
  have hwy : w = y := by
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : S q
    · exact (hw_S q (not_not.mpr hq)).trans (hv_S q hq)
    · exact (hw_notS q hq).trans (trace_frame hbody hbody_within q hq).symm
  rw [hwy] at hw_trace
  have hfull : BasisTrace.Trace (prep ++ body ++ NProg.adj prep) b y (α * β * α') :=
    (hprep.append hv_trace).append hw_trace
  have hphase : α * β * α' = β := by
    calc
      α * β * α' = (α * α') * β := by ring
      _ = 1 * β := by rw [hα_cancel]
      _ = β := one_mul β
  rw [hphase] at hfull
  refine ⟨trace_to_measuredAction hfull, ?_⟩
  have hpad_eq : ∀ r ∈ pads, RegEncoding.bit r y = RegEncoding.bit r b :=
    fun r hr => trace_frame hbody hbody_within r (hpad_disj r hr)
  constructor
  · intro hy r hr
    rw [← hpad_eq r hr]
    exact hy r hr
  · intro hb r hr
    rw [hpad_eq r hr]
    exact hb r hr

/-- Superposition lifting of `padClean_of_involution_sandwich` across any finite linear
combination `∑ j < n, a j • |b j⟩` (`0 < n`). -/
theorem padClean_of_involution_sandwich_span {S : ℕ → Prop} (pads : List ℕ)
    (prep body : NProg) (n : ℕ) (hn : 0 < n) (a : ℕ → ℂ)
    (b u y : ℕ → Model.qs.Basis) (α β : ℕ → ℂ)
    (hpad_disj : ∀ r ∈ pads, ¬ S r)
    (hprep_within : Within (fun q => ¬ S q) prep)
    (hbody_within : Within S body)
    (hprep : ∀ j < n, BasisTrace.Trace prep (b j) (u j) (α j))
    (hbody : ∀ j < n, BasisTrace.Trace body (b j) (y j) (β j)) :
    MeasuredAction (prep ++ body ++ NProg.adj prep)
      (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j))
      (∑ j ∈ Finset.range n, a j • (β j • Model.qs.ket (y j))) ∧
    ((∀ j < n, PadClean pads (y j)) ↔ (∀ j < n, PadClean pads (b j))) := by
  have hterm : ∀ j < n,
      MeasuredAction (prep ++ body ++ NProg.adj prep)
        (Model.qs.ket (b j)) (β j • Model.qs.ket (y j)) ∧
      (PadClean pads (y j) ↔ PadClean pads (b j)) :=
    fun j hj => padClean_of_involution_sandwich pads prep body (b j) (u j) (y j) (α j) (β j)
      hpad_disj hprep_within hbody_within (hprep j hj) (hbody j hj)
  refine ⟨measuredAction_linear hn a
    (fun j => Model.qs.ket (b j))
    (fun j => β j • Model.qs.ket (y j))
    (fun j hj => (hterm j hj).1), ?_⟩
  constructor
  · intro hy j hj
    exact (hterm j hj).2.mp (hy j hj)
  · intro hb j hj
    exact (hterm j hj).2.mpr (hb j hj)

/-- **CNOT compute–body–uncompute pad sandwich (`[NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p]`):**
For any pad wire `p ∈ pads`, control `ctrl ≠ p`, and intervening leaf body `body : NProg`
satisfying `Within (fun q => q ∉ pads ∧ q ≠ ctrl) body`:
the CNOT sandwich preserves `body`'s full `MeasuredAction` (`|b⟩ ↦ β • |y⟩`) and restores
`PadClean pads y` **if and only if** `PadClean pads b` held before entry. -/
theorem padClean_of_cnot_sandwich (pads : List ℕ) (ctrl p : ℕ)
    (hp : p ∈ pads) (hne : ctrl ≠ p) (body : NProg)
    (hbody_within : Within (fun q => q ∉ pads ∧ q ≠ ctrl) body)
    (b y : Model.qs.Basis) (β : ℂ)
    (hbody : BasisTrace.Trace body b y β) :
    MeasuredAction ([NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p])
      (Model.qs.ket b) (β • Model.qs.ket y) ∧
    (PadClean pads y ↔ PadClean pads b) := by
  have hprep_within : Within (fun q => ¬ (q ∉ pads ∧ q ≠ ctrl)) [NOp.cx ctrl p] := by
    intro o ho q hq
    rw [List.mem_singleton.mp ho] at hq
    simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · intro h; exact h.2 rfl
    · intro h; exact h.1 hp
  exact padClean_of_involution_sandwich (S := fun q => q ∉ pads ∧ q ≠ ctrl)
    pads [NOp.cx ctrl p] body b (sf_stepB (.cx ctrl p) b) y 1 β
    (fun _ hr h => h.1 hr) hprep_within hbody_within (BasisTrace.Trace.bit hne) hbody

/-- Superposition lifting of `padClean_of_cnot_sandwich` across any finite superposition
`∑ j < n, a j • |b j⟩` (`0 < n`). -/
theorem padClean_of_cnot_sandwich_span (pads : List ℕ) (ctrl p : ℕ)
    (hp : p ∈ pads) (hne : ctrl ≠ p) (body : NProg)
    (hbody_within : Within (fun q => q ∉ pads ∧ q ≠ ctrl) body)
    (n : ℕ) (hn : 0 < n) (a : ℕ → ℂ) (b y : ℕ → Model.qs.Basis) (β : ℕ → ℂ)
    (hbody : ∀ j < n, BasisTrace.Trace body (b j) (y j) (β j)) :
    MeasuredAction ([NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p])
      (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j))
      (∑ j ∈ Finset.range n, a j • (β j • Model.qs.ket (y j))) ∧
    ((∀ j < n, PadClean pads (y j)) ↔ (∀ j < n, PadClean pads (b j))) := by
  have hprep_within : Within (fun q => ¬ (q ∉ pads ∧ q ≠ ctrl)) [NOp.cx ctrl p] := by
    intro o ho q hq
    rw [List.mem_singleton.mp ho] at hq
    simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · intro h; exact h.2 rfl
    · intro h; exact h.1 hp
  exact padClean_of_involution_sandwich_span (S := fun q => q ∉ pads ∧ q ≠ ctrl)
    pads [NOp.cx ctrl p] body n hn a b (fun j => sf_stepB (.cx ctrl p) (b j)) y
    (fun _ => 1) β
    (fun _ hr h => h.1 hr) hprep_within hbody_within
    (fun _ _ => BasisTrace.Trace.bit hne) hbody

/-- **Pad-reading CNOT compute–use–uncompute sandwich:**
Covers bodies `body : NProg` that actively *read* the computed pad wire `p` (e.g., applying phase
rotations or read-only controls on `p`) while preserving the control bit `ctrl`, the computed pad
bit `p`, and all remaining pad wires. Proves full `MeasuredAction` and the exact cleanliness
equivalence `PadClean pads w ↔ PadClean pads b` on the uncomputed output `w`. -/
theorem padClean_of_cnot_read_sandwich (pads : List ℕ) (ctrl p : ℕ)
    (hne : ctrl ≠ p) (body : NProg)
    (b v : Model.qs.Basis) (β : ℂ)
    (hbody : BasisTrace.Trace body (sf_stepB (.cx ctrl p) b) v β)
    (hctrl : RegEncoding.bit ctrl v = RegEncoding.bit ctrl b)
    (hpad_keep : RegEncoding.bit p v = RegEncoding.bit p (sf_stepB (.cx ctrl p) b))
    (hother : ∀ r ∈ pads, r ≠ p → RegEncoding.bit r v = RegEncoding.bit r b) :
    let w := sf_stepB (.cx ctrl p) v
    MeasuredAction ([NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p])
      (Model.qs.ket b) (β • Model.qs.ket w) ∧
    (PadClean pads w ↔ PadClean pads b) := by
  intro w
  have h1 : BasisTrace.Trace [NOp.cx ctrl p] b (sf_stepB (.cx ctrl p) b) 1 :=
    BasisTrace.Trace.bit hne
  have h3 : BasisTrace.Trace [NOp.cx ctrl p] v w 1 :=
    BasisTrace.Trace.bit hne
  have hfull : BasisTrace.Trace ([NOp.cx ctrl p] ++ body ++ [NOp.cx ctrl p]) b w (1 * β * 1) :=
    (h1.append hbody).append h3
  rw [one_mul, mul_one] at hfull
  refine ⟨trace_to_measuredAction hfull, ?_⟩
  have hpad_eq : ∀ r ∈ pads, RegEncoding.bit r w = RegEncoding.bit r b := by
    intro r hr
    by_cases hrp : r = p
    · subst hrp
      simp only [w, sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply,
        hpad_keep, hctrl]
      cases RegEncoding.bit r b <;> cases RegEncoding.bit ctrl b <;> rfl
    · simp only [w, sf_bit_stepB, sf_stepF_cx, Function.update_of_ne hrp, sf_bits_apply]
      exact hother r hr hrp
  constructor
  · intro hw r hr
    rw [← hpad_eq r hr]
    exact hw r hr
  · intro hb r hr
    rw [hpad_eq r hr]
    exact hb r hr

/-! ## 2. Parametric Wire-Map Contract (`LeafWireMap`) -/

/-- Verified wire-map contract for a single phase leaf `(wx, wz, A, τ)` inside a run `R`.
Enforces non-empty local range (`0 < localRange`), full 33-wire catalyst containment
(`catStart + 33 ≤ localRange`), pairwise disjointness of `x`, `z`, and catalyst ports inside
`localRange`, injectivity of `place` on `Finset.range localRange`, and mutual disjointness of
`padWires`, `paidReg`, and `R.cat`. -/
structure LeafWireMap (R : RunLayout) where
  wx : ℕ
  wz : ℕ
  A : ℕ
  τ : ℚ
  localRange : ℕ
  catStart : ℕ
  xLocal : List ℕ
  zLocal : List ℕ
  padWires : List ℕ
  paidReg : Reg
  place : ℕ → ℕ
  posRange : 0 < localRange
  catInRange : catStart + 33 ≤ localRange
  xLen : xLocal.length = wx
  zLen : zLocal.length = wz
  xNodup : xLocal.Nodup
  zNodup : zLocal.Nodup
  xInRange : ∀ q ∈ xLocal, q < localRange
  zInRange : ∀ q ∈ zLocal, q < localRange
  xzDisjoint : xLocal.Disjoint zLocal
  xCatDisjoint : ∀ q ∈ xLocal, q < catStart ∨ catStart + 33 ≤ q
  zCatDisjoint : ∀ q ∈ zLocal, q < catStart ∨ catStart + 33 ≤ q
  padNodup : padWires.Nodup
  injOn : Set.InjOn place ↑(Finset.range localRange)
  paidDisjoint : paidReg.qubits.Disjoint R.allQubits
  padCatDisjoint : padWires.Disjoint R.cat.qubits
  padPaidDisjoint : padWires.Disjoint paidReg.qubits
  catPortRev : ∀ i < 33, place (catStart + (32 - i)) = W1.Lookup.qAt R.cat i
  catWidth : R.cat.width = 33

/-- Joint pad-slot and paid-workspace cleanliness invariant attached to a `LeafWireMap`. -/
def LeafWireMap.CleanInv {R : RunLayout} (wm : LeafWireMap R) (b : Model.qs.Basis) : Prop :=
  PadClean wm.padWires b ∧ PaidClean wm.paidReg b

/-- The all-zero basis state satisfies `wm.CleanInv` for every `LeafWireMap`. -/
theorem LeafWireMap.cleanInv_zero {R : RunLayout} (wm : LeafWireMap R) :
    wm.CleanInv (RegEncoding.zero : Model.qs.Basis) :=
  ⟨padClean_zero wm.padWires, paidClean_zero wm.paidReg⟩

/-- Injective placement lifts local `x`/`z`/`cat` disjointness to physical `Nodup` and pairwise
disjointness of the physical `x`, `z`, and `R.cat` wire sets. -/
theorem LeafWireMap.physical_disjoint {R : RunLayout} (wm : LeafWireMap R) :
    (wm.xLocal.map wm.place).Nodup ∧
    (wm.zLocal.map wm.place).Nodup ∧
    (wm.xLocal.map wm.place).Disjoint (wm.zLocal.map wm.place) ∧
    (wm.xLocal.map wm.place).Disjoint R.cat.qubits ∧
    (wm.zLocal.map wm.place).Disjoint R.cat.qubits := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.map_on
      (fun a ha b hb heq =>
        wm.injOn (Finset.mem_range.mpr (wm.xInRange a ha))
          (Finset.mem_range.mpr (wm.xInRange b hb)) heq)
      wm.xNodup
  · exact List.Nodup.map_on
      (fun a ha b hb heq =>
        wm.injOn (Finset.mem_range.mpr (wm.zInRange a ha))
          (Finset.mem_range.mpr (wm.zInRange b hb)) heq)
      wm.zNodup
  · intro q hqx hqz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqx
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hqz
    have hab : b = a :=
      wm.injOn (Finset.mem_range.mpr (wm.zInRange b hb))
        (Finset.mem_range.mpr (wm.xInRange a ha)) heq
    exact wm.xzDisjoint ha (hab ▸ hb)
  · intro q hqx hqc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqx
    obtain ⟨i, hi, heq⟩ := (W1.Lookup.mem_iff_qAt R.cat).mp hqc
    have hi33 : i < 33 := by rw [← wm.catWidth]; exact hi
    have hcat : wm.place (wm.catStart + (32 - i)) = wm.place a :=
      (wm.catPortRev i hi33).trans heq
    have hlt : wm.catStart + (32 - i) < wm.localRange := by
      have := wm.catInRange
      omega
    have heqa : wm.catStart + (32 - i) = a :=
      wm.injOn (Finset.mem_range.mpr hlt) (Finset.mem_range.mpr (wm.xInRange a ha)) hcat
    rcases wm.xCatDisjoint a ha with hlo | hhi <;> omega
  · intro q hqz hqc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hqz
    obtain ⟨i, hi, heq⟩ := (W1.Lookup.mem_iff_qAt R.cat).mp hqc
    have hi33 : i < 33 := by rw [← wm.catWidth]; exact hi
    have hcat : wm.place (wm.catStart + (32 - i)) = wm.place b :=
      (wm.catPortRev i hi33).trans heq
    have hlt : wm.catStart + (32 - i) < wm.localRange := by
      have := wm.catInRange
      omega
    have heqb : wm.catStart + (32 - i) = b :=
      wm.injOn (Finset.mem_range.mpr hlt) (Finset.mem_range.mpr (wm.zInRange b hb)) hcat
    rcases wm.zCatDisjoint b hb with hlo | hhi <;> omega

/-! ## 3. Parametric Sequential Leaf Chain (`LeafStep`, `MappedLeafStep`, `LeafSiteChain`) -/

/-- Nil program base case for `MeasuredAction`. -/
theorem measuredAction_nil (φ : Model.qs.State) : MeasuredAction [] φ φ := by
  have hp : NProg.Pure [] := fun _ h => absurd h List.not_mem_nil
  have ha : AndOK ([] : NProg) φ := trivial
  have hc : Forward.CohOK ([] : NProg) φ := trivial
  have he : LowerGateClass.evalL (qs := Model.qs) (NProg.coh []) φ = φ :=
    LowerGateClass.evalL_id φ
  exact ⟨hp, ha, hc, he, Fused60.catalyst_records [] hp φ φ ha hc he⟩

/-- One verified leaf step in a site's lowered program: acts on every basis state satisfying
`inv` by multiplying by phase `phase b` and transitioning basis state to `next b`, while
preserving the cleanliness invariant `inv` (e.g., `wm.CleanInv`). -/
structure LeafStep (inv : Model.qs.Basis → Prop) where
  prog : NProg
  phase : Model.qs.Basis → ℂ
  next : Model.qs.Basis → Model.qs.Basis
  preserves : ∀ b, inv b → inv (next b)
  action : ∀ b, inv b → MeasuredAction prog (Model.qs.ket b) (phase b • Model.qs.ket (next b))

/-- **Wire-map-checked local leaf specification (`MappedLeafStep`):**
Pairs a verified `wm : LeafWireMap R` with a local program `localProg` confined to
`q < wm.localRange` whose local `BasisTrace.Trace` on the pulled-back basis state updates only the
33 local catalyst wires `[wm.catStart, wm.catStart + 33)` under `wm.CleanInv` (`PadClean ∧ PaidClean`). -/
structure MappedLeafStep {R : RunLayout} (wm : LeafWireMap R) where
  localProg : NProg
  withinRange : Within (fun q => q < wm.localRange) localProg
  phase : Model.qs.Basis → ℂ
  catOut : Model.qs.Basis → ℕ
  localTrace : ∀ b : Model.qs.Basis, wm.CleanInv b →
    let pb : Model.qs.Basis := fun q => RegEncoding.bit (wm.place q) b
    let y : Model.qs.Basis :=
      fun q =>
        if wm.catStart ≤ q ∧ q < wm.catStart + 33 then
          (catOut b).testBit (32 - (q - wm.catStart))
        else pb q
    BasisTrace.Trace localProg pb y (phase b)

/-- **Wire-map-to-`LeafStep` lifting (`leafStep_of_wireMap`):**
Lifts any `MappedLeafStep wm` via `mapped_measured` into a physical `LeafStep wm.CleanInv`,
explicitly checking `wm.injOn`, `wm.catInRange`, `wm.catPortRev`, `wm.catWidth`,
`wm.padCatDisjoint`, `wm.paidDisjoint`, `PadClean`, and `PaidClean`. -/
noncomputable def leafStep_of_wireMap {R : RunLayout} (wm : LeafWireMap R)
    (m : MappedLeafStep wm) : LeafStep wm.CleanInv where
  prog := mapped wm.place m.localProg
  phase := m.phase
  next := fun b => RegEncoding.writeNat R.cat (m.catOut b) b
  preserves := fun b ⟨hpad, hpaid⟩ => by
    refine ⟨?_, ?_⟩
    · intro q hq
      have hnot : q ∉ R.cat.qubits := fun hc => wm.padCatDisjoint hq hc
      rw [RegEncoding.bit_writeNat_out _ _ _ _ hnot]
      exact hpad q hq
    · intro q hq
      have hnot : q ∉ R.cat.qubits := fun hc =>
        wm.paidDisjoint hq (by simp [RunLayout.allQubits, hc])
      rw [RegEncoding.bit_writeNat_out _ _ _ _ hnot]
      exact hpaid q hq
  action := fun b hb => by
    let pb : Model.qs.Basis := fun q => RegEncoding.bit (wm.place q) b
    let y : Model.qs.Basis :=
      fun q =>
        if wm.catStart ≤ q ∧ q < wm.catStart + 33 then
          (m.catOut b).testBit (32 - (q - wm.catStart))
        else pb q
    have hw : Within (· ∈ Finset.range wm.localRange) m.localProg :=
      fun o ho q hq => Finset.mem_range.mpr (m.withinRange o ho q hq)
    have ha : MapAgree wm.place (Finset.range wm.localRange) pb b := fun _ _ => rfl
    obtain ⟨v, hact, hav, hfv⟩ :=
      mapped_measured (u := b) (m.localTrace b hb) hw wm.injOn ha
    have readPort (i : ℕ) (hi : i < R.cat.width) :
        RegEncoding.bit (W1.Lookup.qAt R.cat i) (RegEncoding.writeNat R.cat (m.catOut b) b) =
          (m.catOut b).testBit i := by
      let q := W1.Lookup.qAt R.cat i
      change (if q ∈ R.cat.qubits then (m.catOut b).testBit (R.cat.qubits.idxOf q) else b q) = _
      rw [if_pos (W1.Lookup.qAt_mem R.cat hi)]
      have hl : i < R.cat.qubits.length := hi
      unfold q W1.Lookup.qAt
      rw [List.getD_eq_getElem _ _ hl, List.Nodup.idxOf_getElem R.cat.nodup i hl]
    have hveq : v = RegEncoding.writeNat R.cat (m.catOut b) b := by
      apply RegEncoding.basis_ext
      intro q
      by_cases hmem : q ∈ (Finset.range wm.localRange).image wm.place
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hmem
        rw [hav k hk]
        by_cases hkcat : wm.catStart ≤ k ∧ k < wm.catStart + 33
        · let i := 32 - (k - wm.catStart)
          have hi33 : i < 33 := by omega
          have hki : wm.catStart + (32 - i) = k := by omega
          have hport : wm.place k = W1.Lookup.qAt R.cat i := by
            rw [← hki]
            exact wm.catPortRev i hi33
          have hiw : i < R.cat.width := by rw [wm.catWidth]; exact hi33
          rw [hport, readPort i hiw]
          change (if wm.catStart ≤ k ∧ k < wm.catStart + 33 then
              (m.catOut b).testBit (32 - (k - wm.catStart)) else pb k) = _
          rw [if_pos hkcat]
        · have hout : wm.place k ∉ R.cat.qubits := by
            intro hcat
            obtain ⟨i, hi, heq⟩ := (W1.Lookup.mem_iff_qAt R.cat).mp hcat
            have hi33 : i < 33 := by rw [← wm.catWidth]; exact hi
            have hlt : wm.catStart + (32 - i) < wm.localRange := by
              have := wm.catInRange
              omega
            have hpeq : wm.place (wm.catStart + (32 - i)) = wm.place k :=
              (wm.catPortRev i hi33).trans heq
            have hkeq := wm.injOn (Finset.mem_range.mpr hlt) hk hpeq
            omega
          rw [RegEncoding.bit_writeNat_out _ _ _ _ hout]
          change (if wm.catStart ≤ k ∧ k < wm.catStart + 33 then
              (m.catOut b).testBit (32 - (k - wm.catStart)) else pb k) = _
          rw [if_neg hkcat]
      · have hout : q ∉ R.cat.qubits := by
          intro hcat
          obtain ⟨i, hi, heq⟩ := (W1.Lookup.mem_iff_qAt R.cat).mp hcat
          have hi33 : i < 33 := by rw [← wm.catWidth]; exact hi
          have hlt : wm.catStart + (32 - i) < wm.localRange := by
            have := wm.catInRange
            omega
          exact hmem (Finset.mem_image.mpr
            ⟨wm.catStart + (32 - i), Finset.mem_range.mpr hlt, (wm.catPortRev i hi33).trans heq⟩)
        rw [hfv q hmem, RegEncoding.bit_writeNat_out _ _ _ _ hout]
    rw [hveq] at hact
    exact hact

/-- Relabelling through `leafStep_of_wireMap` preserves exact `tcost` and `numMeas`. -/
theorem leafStep_of_wireMap_counts {R : RunLayout} (wm : LeafWireMap R)
    (m : MappedLeafStep wm) :
    NProg.tcost (leafStep_of_wireMap wm m).prog = NProg.tcost m.localProg ∧
    NProg.numMeas (leafStep_of_wireMap wm m).prog = NProg.numMeas m.localProg := by
  have hc := mapped_counts wm.place m.localProg
  exact ⟨hc.2.1, hc.2.2⟩

/-- Concatenated lowered program of a list of leaves. -/
def chainProg {inv : Model.qs.Basis → Prop} : List (LeafStep inv) → NProg
  | [] => []
  | s :: ss => s.prog ++ chainProg ss

/-- Cumulative complex phase scalar across a chain of leaves starting from basis state `b`. -/
def chainPhase {inv : Model.qs.Basis → Prop} : List (LeafStep inv) → Model.qs.Basis → ℂ
  | [], _ => 1
  | s :: ss, b => s.phase b * chainPhase ss (s.next b)

/-- Cumulative final basis state across a chain of leaves starting from basis state `b`. -/
def chainBasis {inv : Model.qs.Basis → Prop} :
    List (LeafStep inv) → Model.qs.Basis → Model.qs.Basis
  | [], b => b
  | s :: ss, b => chainBasis ss (s.next b)

theorem chainProg_tcost {inv : Model.qs.Basis → Prop} (steps : List (LeafStep inv)) :
    NProg.tcost (chainProg steps) = (steps.map fun s => NProg.tcost s.prog).sum := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [chainProg, NProg.tcost_append, List.map_cons, List.sum_cons, ih]

theorem chainProg_numMeas {inv : Model.qs.Basis → Prop} (steps : List (LeafStep inv)) :
    NProg.numMeas (chainProg steps) = (steps.map fun s => NProg.numMeas s.prog).sum := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
    simp only [chainProg, NProg.numMeas_append, List.map_cons, List.sum_cons, ih]

/-- **Per-basis chain composition:** composing any finite list of `L` clean leaves
yields ONE `MeasuredAction` accumulating exact product phases and basis transitions while
preserving `inv`. -/
theorem leafChain_basis {inv : Model.qs.Basis → Prop} (steps : List (LeafStep inv))
    (b : Model.qs.Basis) (hb : inv b) :
    MeasuredAction (chainProg steps) (Model.qs.ket b)
      (chainPhase steps b • Model.qs.ket (chainBasis steps b)) ∧
    inv (chainBasis steps b) := by
  induction steps generalizing b with
  | nil =>
    simp only [chainProg, chainPhase, chainBasis, one_smul]
    exact ⟨measuredAction_nil (Model.qs.ket b), hb⟩
  | cons s ss ih =>
    have h1 := s.action b hb
    have hnext := s.preserves b hb
    obtain ⟨h2, hinv⟩ := ih (s.next b) hnext
    have h2_scaled : MeasuredAction (chainProg ss)
        (s.phase b • Model.qs.ket (s.next b))
        ((s.phase b * chainPhase ss (s.next b)) • Model.qs.ket (chainBasis ss (s.next b))) := by
      simpa only [Finset.range_one, Finset.sum_singleton, mul_smul] using
        measuredAction_linear (p := chainProg ss) (n := 1) Nat.zero_lt_one
          (fun _ => s.phase b)
          (fun _ => Model.qs.ket (s.next b))
          (fun _ => chainPhase ss (s.next b) • Model.qs.ket (chainBasis ss (s.next b)))
          (fun _ _ => h2)
    exact ⟨(measuredAction_append h1 h2_scaled).1, hinv⟩

/-- **Single-block cut-lifting theorem (`leafSingle_cut`):**
Lifts any single middle block `prog` with input predicate `inv` and arbitrary basis-to-state
target map `target` across `before ++ prog ++ after` to `Installed.CutTerms`. Used directly by
BOTH `leafChain_cut` and `cut_of_ternaryContext`. -/
theorem leafSingle_cut {inv : Model.qs.Basis → Prop} {before prog after : NProg}
    {target : Model.qs.Basis → Model.qs.State}
    {g : LowGate} {Φ : MState Model.qs}
    (hact : ∀ b, inv b → MeasuredAction prog (Model.qs.ket b) (target b))
    (ctx : ∀ r, ∃ (n : ℕ) (a : ℕ → ℂ) (b : ℕ → Model.qs.Basis), 0 < n ∧
      MeasuredAction before (Φ r) (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j)) ∧
      (∀ j < n, inv (b j)) ∧
      MeasuredAction after
        (∑ j ∈ Finset.range n, a j • target (b j))
        (LowerGateClass.evalL (qs := Model.qs) g (Φ r))) :
    CutTerms (before ++ prog ++ after) g Φ := by
  intro r
  obtain ⟨n, a, b, hpos, henter, hclean, hleave⟩ := ctx r
  let x := Φ r
  let out := LowerGateClass.evalL (qs := Model.qs) g x
  refine ⟨1, fun _ => 1, fun _ => x, fun _ => out, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro _ _
    have hmid := measuredAction_linear hpos a
      (fun j => Model.qs.ket (b j))
      (fun j => target (b j))
      (fun j hj => hact (b j) (hclean j hj))
    exact (measuredAction_append (measuredAction_append henter hmid).1 hleave).1
  · simp only [Finset.range_one, Finset.sum_singleton, one_smul, x]
  · simp only [Finset.range_one, Finset.sum_singleton, one_smul, out, x]

/-- **Parametric site context (`LeafSiteChain`):** packages `enter`, uniform `inv` cleanliness,
and `leave` around an arbitrary `L`-leaf chain `steps : List (LeafStep inv)` for site `g` at
record `r`. -/
structure LeafSiteChain (inv : Model.qs.Basis → Prop) (before after : NProg)
    (steps : List (LeafStep inv)) (g : LowGate) (Φ : MState Model.qs) (r : Record) where
  n : ℕ
  a : ℕ → ℂ
  b : ℕ → Model.qs.Basis
  pos : 0 < n
  enter : MeasuredAction before (Φ r) (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j))
  clean : ∀ j < n, inv (b j)
  leave : MeasuredAction after
    (∑ j ∈ Finset.range n, a j • (chainPhase steps (b j) • Model.qs.ket (chainBasis steps (b j))))
    (LowerGateClass.evalL (qs := Model.qs) g (Φ r))

/-- **Universal Site Cut-Lifting Theorem:**
Lifts ANY `LeafSiteChain` (`before ++ chainProg steps ++ after`) to `Installed.CutTerms` by
routing through `leafSingle_cut` and `leafChain_basis`. -/
theorem leafChain_cut {inv : Model.qs.Basis → Prop} {before after : NProg}
    {steps : List (LeafStep inv)} {g : LowGate} {Φ : MState Model.qs}
    (ctx : ∀ r, LeafSiteChain inv before after steps g Φ r) :
    CutTerms (before ++ chainProg steps ++ after) g Φ := by
  refine leafSingle_cut
    (inv := inv) (before := before) (prog := chainProg steps) (after := after)
    (target := fun b => chainPhase steps b • Model.qs.ket (chainBasis steps b))
    (g := g) (Φ := Φ)
    (fun b hb => (leafChain_basis steps b hb).1) ?_
  intro r
  let c := ctx r
  exact ⟨c.n, c.a, c.b, c.pos, c.enter, c.clean, c.leave⟩

/-- Exact additive T-count and measurement ledger for `before ++ chainProg steps ++ after`. -/
theorem leafChain_ledger {inv : Model.qs.Basis → Prop} (before after : NProg)
    (steps : List (LeafStep inv)) :
    NProg.tcost (before ++ chainProg steps ++ after) =
      NProg.tcost before + (steps.map fun s => NProg.tcost s.prog).sum + NProg.tcost after ∧
    NProg.numMeas (before ++ chainProg steps ++ after) =
      NProg.numMeas before + (steps.map fun s => NProg.numMeas s.prog).sum +
        NProg.numMeas after := by
  constructor
  · rw [NProg.tcost_append, NProg.tcost_append, chainProg_tcost]
  · rw [NProg.numMeas_append, NProg.numMeas_append, chainProg_numMeas]

/-! ## 4. Specializations to `Context56` (U2) and `Ternary.Context` (U1/U5) -/

private theorem rec56_heap56_mono : 77 ≤ GeneralLeaf.Rec56.Dynamic.heap56.next := by
  rw [GeneralLeaf.Rec56.Dynamic.heap56_def]
  exact (GeneralLeaf.direct_realized Leaf.rec56.τ 77 117 (by decide)).1.mono

private theorem rec56_C_eq :
    Lease.C = GeneralLeaf.catStart 77 GeneralLeaf.Rec56.Dynamic.heap56 :=
  rfl

section Rec56WireMap

attribute [local irreducible] Lease.C

private theorem rec56_posRange (c : ℕ) : 0 < c + 64 := by
  omega

private theorem rec56_catInRange (c : ℕ) : c + 33 ≤ c + 64 := by
  omega

private theorem rec56_map_range_len (f : ℕ → ℕ) : ((List.range 77).map f).length = 77 := by
  simp only [List.length_map, List.length_range]

private theorem rec56_xNodup (H : Shor.VE2.Native.Wired.Heap) :
    ((List.range 77).map (xWire 77 H)).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb heq => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  unfold xWire at heq
  omega

private theorem rec56_zNodup : ((List.range 77).map (zWire 77)).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb heq => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  unfold zWire at heq
  omega

private theorem rec56_xInRange (H : Shor.VE2.Native.Wired.Heap) (c : ℕ)
    (hc : c = GeneralLeaf.catStart 77 H) :
    ∀ q ∈ (List.range 77).map (xWire 77 H), q < c + 64 := by
  subst hc
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  unfold xWire GeneralLeaf.catStart
  omega

private theorem rec56_zInRange (H : Shor.VE2.Native.Wired.Heap) (c : ℕ)
    (hc : c = GeneralLeaf.catStart 77 H) :
    ∀ q ∈ (List.range 77).map (zWire 77), q < c + 64 := by
  subst hc
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  unfold zWire GeneralLeaf.catStart
  omega

private theorem rec56_xzDisjoint (H : Shor.VE2.Native.Wired.Heap) (hmono : 77 ≤ H.next) :
    ((List.range 77).map (xWire 77 H)).Disjoint ((List.range 77).map (zWire 77)) := by
  intro q hqx hqz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hqx
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hqz
  rw [List.mem_range] at hi hj
  unfold xWire zWire at heq
  omega

private theorem rec56_xCatDisjoint (H : Shor.VE2.Native.Wired.Heap) (c : ℕ)
    (hc : c = GeneralLeaf.catStart 77 H) :
    ∀ q ∈ (List.range 77).map (xWire 77 H), q < c ∨ c + 33 ≤ q := by
  subst hc
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hi
  exact Or.inl (by unfold xWire GeneralLeaf.catStart; omega)

private theorem rec56_zCatDisjoint (H : Shor.VE2.Native.Wired.Heap) (c : ℕ)
    (hc : c = GeneralLeaf.catStart 77 H) :
    ∀ q ∈ (List.range 77).map (zWire 77), q < c ∨ c + 33 ≤ q := by
  subst hc
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  exact Or.inl (by unfold zWire GeneralLeaf.catStart; omega)

private theorem rec56_catPortRev (R : RunLayout) (extras : List ℕ) :
    ∀ i < 33, Lease.place R extras (Lease.C + (32 - i)) = W1.Lookup.qAt R.cat i := by
  intro i hi
  have hport : W1.Lookup.qAt (cat 77 GeneralLeaf.Rec56.Dynamic.heap56) i =
      Lease.C + (32 - i) := by
    rw [rec56_C_eq]
    exact (cat_ports 77 117 GeneralLeaf.Rec56.Dynamic.heap56).2.1 i hi
  rw [← hport]
  exact cat_port R extras i hi

/-- Verified `LeafWireMap` instance for `rec56` (`Lease.place` + `Endpoint.place_range` +
`LeaseMap.cat_port` + `LeaseMap.paid_disjoint`), given any `Nodup` pad list contained in `extras`
and disjoint from `R.cat`. -/
noncomputable def rec56WireMap (R : RunLayout) (extras pads : List ℕ)
    (hw : R.FixedHardware) (hpads_nd : pads.Nodup)
    (hpads_cat : pads.Disjoint R.cat.qubits)
    (hpads_sub : ∀ q ∈ pads, q ∈ extras) : LeafWireMap R where
  wx := 77
  wz := 77
  A := 117
  τ := Leaf.rec56.τ
  localRange := Lease.C + 64
  catStart := Lease.C
  xLocal := (List.range 77).map (xWire 77 GeneralLeaf.Rec56.Dynamic.heap56)
  zLocal := (List.range 77).map (zWire 77)
  padWires := pads
  paidReg := Lease.paid R extras
  place := Lease.place R extras
  posRange := rec56_posRange Lease.C
  catInRange := rec56_catInRange Lease.C
  xLen := rec56_map_range_len (xWire 77 GeneralLeaf.Rec56.Dynamic.heap56)
  zLen := rec56_map_range_len (zWire 77)
  xNodup := rec56_xNodup GeneralLeaf.Rec56.Dynamic.heap56
  zNodup := rec56_zNodup
  xInRange := rec56_xInRange GeneralLeaf.Rec56.Dynamic.heap56 Lease.C rec56_C_eq
  zInRange := rec56_zInRange GeneralLeaf.Rec56.Dynamic.heap56 Lease.C rec56_C_eq
  xzDisjoint := rec56_xzDisjoint GeneralLeaf.Rec56.Dynamic.heap56 rec56_heap56_mono
  xCatDisjoint := rec56_xCatDisjoint GeneralLeaf.Rec56.Dynamic.heap56 Lease.C rec56_C_eq
  zCatDisjoint := rec56_zCatDisjoint GeneralLeaf.Rec56.Dynamic.heap56 Lease.C rec56_C_eq
  padNodup := hpads_nd
  injOn := by
    unfold RunLayout.FixedHardware at hw
    exact (place_range extras hw.cat).1
  paidDisjoint := fun q hqp hqr => paid_disjoint R extras hqp (List.mem_append_left _ hqr)
  padCatDisjoint := hpads_cat
  padPaidDisjoint := fun q hqp hqpaid =>
    paid_disjoint R extras hqpaid (List.mem_append_right _ (hpads_sub q hqp))
  catPortRev := rec56_catPortRev R extras
  catWidth := by
    unfold RunLayout.FixedHardware at hw
    exact hw.cat

end Rec56WireMap

/-- `rec56` (`physical56 R extras`) as a single `LeafStep (PaidClean (Lease.paid R extras))`,
bridging `PaidClean` to `Lease.Clean` via `paidClean_iff_clean`. -/
noncomputable def rec56Step (R : RunLayout) {η : ℝ} (s : Setup η) (i : ℕ)
    (extras : List ℕ) (hw : R.FixedHardware) (hm : R.MatchWindow i s) :
    LeafStep (PaidClean (Lease.paid R extras)) where
  prog := physical56 R extras
  phase := fun b =>
    let v := RunLayout.read2 s b
    phase56 (GeneralLeaf.Rec56.Dynamic.padded v.1) (GeneralLeaf.Rec56.Dynamic.padded v.2)
      (RegEncoding.toNat R.cat b)
  next := fun b =>
    let v := RunLayout.read2 s b
    RegEncoding.writeNat R.cat
      (output56 (GeneralLeaf.Rec56.Dynamic.padded v.1) (GeneralLeaf.Rec56.Dynamic.padded v.2)
        (RegEncoding.toNat R.cat b)) b
  preserves := fun b hz => by
    intro q hq
    have hdisj : q ∉ R.cat.qubits := fun hcat =>
      paid_disjoint R extras hq (by simp [RunLayout.allQubits, hcat])
    rw [RegEncoding.bit_writeNat_out _ _ _ _ hdisj]
    exact hz q hq
  action := fun b hz => physical56_actual hw hm ((paidClean_iff_clean R extras b).mp hz)

/-- `rec56Step` preserves the full `CleanInv` (`PadClean pads ∧ PaidClean (Lease.paid R extras)`)
of `rec56WireMap`, because `rec56Step.next` writes only `R.cat`, which is disjoint from both
`pads` and `Lease.paid R extras`. -/
theorem rec56Step_preserves_wireMap_cleanInv (R : RunLayout) {η : ℝ} (s : Setup η) (i : ℕ)
    (extras pads : List ℕ) (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hpads_nd : pads.Nodup) (hpads_cat : pads.Disjoint R.cat.qubits)
    (hpads_sub : ∀ q ∈ pads, q ∈ extras) (b : Model.qs.Basis) :
    let wm := rec56WireMap R extras pads hw hpads_nd hpads_cat hpads_sub
    wm.CleanInv b → wm.CleanInv ((rec56Step R s i extras hw hm).next b) := by
  intro wm ⟨hpad, hpaid⟩
  refine ⟨?_, (rec56Step R s i extras hw hm).preserves b hpaid⟩
  intro q hq
  have hnot : q ∉ R.cat.qubits := fun hc => wm.padCatDisjoint hq hc
  simp only [rec56Step]
  rw [RegEncoding.bit_writeNat_out _ _ _ _ hnot]
  exact hpad q hq

/-- Every `Context56` (`connect-07/InstallDefs.lean`) lifts through `rec56Step` and
`leafChain_cut`, recovering `CutTerms` for U2 with zero definition drift. -/
theorem cut_of_context56 (d : Parts56) {R : RunLayout}
    {S : ℕ → Setup (referencePrecision ℓe)} {i : ℕ}
    (hw : R.FixedHardware) (hm : R.MatchWindow i (S i))
    (legs : ∀ r, Context56 d R S i r) :
    CutTerms (d.before i ++ physical56 R (d.extras i) ++ d.after i)
      (R.site2 i) (exactRefAt R i 4) := by
  let st := rec56Step R (S i) i (d.extras i) hw hm
  have hprog : d.before i ++ chainProg [st] ++ d.after i =
      d.before i ++ physical56 R (d.extras i) ++ d.after i := by
    simp only [chainProg, List.append_nil, st, rec56Step]
  rw [← hprog]
  refine leafChain_cut (inv := PaidClean (Lease.paid R (d.extras i))) (steps := [st]) fun r => ?_
  let c := legs r
  refine ⟨c.n, c.a, c.b, c.positive, c.enter,
    fun j hj => (paidClean_iff_clean R (d.extras i) (c.b j)).mpr (c.clean j hj), ?_⟩
  simpa only [chainPhase, chainBasis, mul_one, st, rec56Step, shiftedKet] using c.leave

private theorem nil_append_append (p q : NProg) : [] ++ p ++ q = p ++ q := rfl

/-- Every `Ternary.Context` (`TernaryDefs`) lifts directly through `leafSingle_cut`
(`before := []`, `prog := Ternary.block p R S i f`, `after := p.siblings i f`,
`target := Ternary.target R S i f`), avoiding both `Ternary.cut` delegation and kernel
projection reduction on `Ternary.effect` / `Low.prog`. -/
theorem cut_of_ternaryContext (p : Ternary.Parts) {R : RunLayout}
    {S : ℕ → Setup (referencePrecision ℓe)} {i : ℕ} (f : Bool)
    (hw : R.FixedHardware) (hm : R.MatchWindow i (S i))
    (legs : ∀ r, Ternary.Context p R S i f r) :
    CutTerms (Ternary.full p R S i f) (Ternary.site R i f) (Ternary.input R i f) := by
  have hfull : Ternary.full p R S i f = Ternary.block p R S i f ++ p.siblings i f := rfl
  rw [hfull, ← nil_append_append]
  refine leafSingle_cut
    (inv := fun b => PTPMultiply.Low.Clean (Ternary.addr p R S i) b ∧ Ternary.Middle p R S i f b)
    (before := []) (prog := Ternary.block p R S i f) (after := p.siblings i f)
    (target := Ternary.target R S i f)
    (g := Ternary.site R i f) (Φ := Ternary.input R i f)
    (fun b hb => Ternary.term p f hw hm b hb.1 hb.2) ?_
  intro r
  let c := legs r
  refine ⟨c.n, c.a, c.basis, c.pos, ?_, fun j hj => ⟨c.clean j hj, c.act j hj⟩, c.leave⟩
  rw [c.expand]
  exact measuredAction_nil _

/-- **Full-Window `ExactCuts` Assembly from Three `LeafSiteChain` Instances:**
Assembles `P.ExactCuts R i` across U1 (`site1`), U2 (`site2`), and U5 (`site5`) via `leafChain_cut`. -/
theorem exactCuts_of_leafChains {P : Installed} {R : RunLayout} {i : ℕ}
    {inv1 inv2 inv5 : Model.qs.Basis → Prop}
    {b1 a1 b2 a2 b5 a5 : NProg}
    {s1 : List (LeafStep inv1)} {s2 : List (LeafStep inv2)} {s5 : List (LeafStep inv5)}
    (hu1 : P.u1 i = b1 ++ chainProg s1 ++ a1)
    (hu2 : P.u2 i = b2 ++ chainProg s2 ++ a2)
    (hu5 : P.u5 i = b5 ++ chainProg s5 ++ a5)
    (c1 : ∀ r, LeafSiteChain inv1 b1 a1 s1 (R.site1 i) (exactRefAt R i 1) r)
    (c2 : ∀ r, LeafSiteChain inv2 b2 a2 s2 (R.site2 i) (exactRefAt R i 4) r)
    (c5 : ∀ r, LeafSiteChain inv5 b5 a5 s5 (R.site5 i) (exactRefAt R i 9) r) :
    P.ExactCuts R i := by
  intro j p g cut
  cases cut with
  | first => rw [hu1]; exact leafChain_cut c1
  | second => rw [hu2]; exact leafChain_cut c2
  | fifth => rw [hu5]; exact leafChain_cut c5

/-! ## 5. Non-trivial concrete `NOp`-gate non-vacuity witnesses (Route B Rule 8) -/

private theorem mem_reg_interval (lo sz q : ℕ) :
    q ∈ (Reg.interval lo sz).qubits ↔ lo ≤ q ∧ q < lo + sz := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨q - lo, by omega, by omega⟩

private theorem qAt_reg_interval (lo sz i : ℕ) (hi : i < sz) :
    W1.Lookup.qAt (Reg.interval lo sz) i = lo + i := by
  unfold W1.Lookup.qAt Reg.interval
  have hl : i < ((List.range sz).map fun j => lo + j).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hl, List.getElem_map, List.getElem_range]

private theorem evalL_sum {ι : Type*} (L : LowGate) (s : Finset ι) (f : ι → Model.qs.State) :
    LowerGateClass.evalL (qs := Model.qs) L (∑ i ∈ s, f i) =
      ∑ i ∈ s, LowerGateClass.evalL (qs := Model.qs) L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using
      LowerGateClass.evalL_smul (qs := Model.qs) L (0 : ℂ) (0 : Model.qs.State)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LowerGateClass.evalL_add, ih]

/-- Every state in `Model.qs.State` (`ModelBasis →₀ ℂ`) is a non-empty finite linear combination
of computational basis kets. -/
theorem state_eq_finite_ket_sum (ψ : Model.qs.State) :
    ∃ (n : ℕ) (a : ℕ → ℂ) (b : ℕ → Model.qs.Basis), 0 < n ∧
      ψ = ∑ j ∈ Finset.range n, a j • Model.qs.ket (b j) := by
  refine Finsupp.induction ψ ?_ ?_
  · refine ⟨1, fun _ => 0, fun _ => (RegEncoding.zero : Model.qs.Basis), Nat.zero_lt_one, ?_⟩
    simp
  · intro x c f _ _ ih
    obtain ⟨n, a, b, _, hf⟩ := ih
    refine ⟨n + 1,
      fun j => if j < n then a j else c,
      fun j => if j < n then b j else x,
      Nat.succ_pos n, ?_⟩
    dsimp only
    rw [Finset.sum_range_succ, if_neg (lt_irrefl n), if_neg (lt_irrefl n)]
    have hsum : ∑ j ∈ Finset.range n,
        (if j < n then a j else c) • Model.qs.ket (if j < n then b j else x) =
        ∑ j ∈ Finset.range n, a j • Model.qs.ket (b j) :=
      Finset.sum_congr rfl fun j hj => by
        have hlt : j < n := Finset.mem_range.mp hj
        rw [if_pos hlt, if_pos hlt]
    rw [hsum, ← hf, add_comm]
    congr 1
    change Finsupp.single x c = c • Finsupp.single x 1
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Non-empty concrete body (`NOp.cx` + `NOp.rot` at `j = 3`, `tcost = 1`) for the `ExactCuts`
witness. -/
def demoCutBody (a b : ℕ) : NProg :=
  [NOp.cx a b, NOp.rot b 3 false]

/-- Concrete CNOT compute–body–uncompute pad sandwich (`4` real `NOp` gates, `tcost = 1`). -/
def demoCutProg (ctrl p a b : ℕ) : NProg :=
  [NOp.cx ctrl p] ++ demoCutBody a b ++ [NOp.cx ctrl p]

def demoSiteProg1 : NProg := demoCutProg 3 300 10 11 ++ demoCutProg 3 301 11 12
def demoSiteProg2 : NProg := demoCutProg 3 300 12 13 ++ demoCutProg 3 301 13 14
def demoSiteProg5 : NProg := demoCutProg 3 300 14 15 ++ demoCutProg 3 301 15 16

/-- Concrete `RunLayout` with a genuine 33-qubit catalyst register (`10..42`), disjoint registers
below `47`, and non-identity `site1`/`site2`/`site5`. -/
def demoRun : RunLayout where
  n := 2
  m := 2
  k := 1
  g := 0
  p := 0
  N := 15
  data := Reg.interval 0 2
  carry := 2
  work := Reg.interval 3 2
  flag := 5
  bank := Reg.interval 6 2
  cat := Reg.interval 10 33
  pool := Reg.interval 43 2
  hp := Reg.interval 45 2
  sched := [2]
  T := fun _ _ => 0
  site1 := fun _ => NProg.coh demoSiteProg1
  site2 := fun _ => NProg.coh demoSiteProg2
  site5 := fun _ => NProg.coh demoSiteProg5
  oFlag := fun _ => 0
  oErase := fun _ => 0
  slot := fun _ => 0

private theorem demoRun_allQubits_lt {q : ℕ} (hq : q ∈ demoRun.allQubits) : q < 47 := by
  simp only [RunLayout.allQubits, demoRun, List.mem_append, List.mem_singleton,
    mem_reg_interval] at hq
  omega

/-- Concrete injective wire placement for `demoWireMap`: maps local `0..3` and `37..39` into
`paidReg = Reg.interval 200 7`, and maps local catalyst `4..36` in reverse order onto
`demoRun.cat = Reg.interval 10 33`. -/
def demoPlace (q : ℕ) : ℕ :=
  if q < 4 then 200 + q
  else if q < 37 then 10 + (32 - (q - 4))
  else 200 + (q - 33)

/-- Concrete unconditional `LeafWireMap demoRun` witness satisfying all 18 contract fields. -/
def demoWireMap : LeafWireMap demoRun where
  wx := 2
  wz := 2
  A := 4
  τ := 1 / 4
  localRange := 40
  catStart := 4
  xLocal := [0, 1]
  zLocal := [2, 3]
  padWires := [300, 301]
  paidReg := Reg.interval 200 7
  place := demoPlace
  posRange := by decide
  catInRange := by decide
  xLen := rfl
  zLen := rfl
  xNodup := by decide
  zNodup := by decide
  xInRange := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  zInRange := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  xzDisjoint := by
    intro q hx hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hz
    omega
  xCatDisjoint := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  zCatDisjoint := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  padNodup := by decide
  injOn := by
    intro a ha b hb heq
    have ha' : a < 40 := Finset.mem_range.mp ha
    have hb' : b < 40 := Finset.mem_range.mp hb
    unfold demoPlace at heq
    split_ifs at heq <;> omega
  paidDisjoint := by
    intro q hqp hqr
    have hlo : 200 ≤ q := ((mem_reg_interval 200 7 q).mp hqp).1
    have hhi : q < 47 := demoRun_allQubits_lt hqr
    omega
  padCatDisjoint := by
    intro q hqp hqc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
    have hlt : q < 43 := ((mem_reg_interval 10 33 q).mp hqc).2
    omega
  padPaidDisjoint := by
    intro q hqp hqpaid
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
    have hlt : q < 207 := ((mem_reg_interval 200 7 q).mp hqpaid).2
    omega
  catPortRev := by
    intro i hi
    change demoPlace (4 + (32 - i)) = W1.Lookup.qAt (Reg.interval 10 33) i
    rw [qAt_reg_interval 10 33 i hi]
    unfold demoPlace
    split_ifs <;> omega
  catWidth := by simp [demoRun, Reg.width, Reg.interval]

/-- Concrete local leaf program (`NOp.x`, `NOp.and`, `NOp.rot`, `NOp.andAdj`; `tcost = 4`,
`numMeas = 1`) operating on local catalyst ports `35, 36` and paid scratch wire `37`. -/
def demoLocalProg1 : NProg :=
  [NOp.x 36, NOp.and 36 35 37 true true, NOp.rot 37 1 false, NOp.andAdj 36 35 37 true true]

/-- Concrete `MappedLeafStep demoWireMap` exercising `NOp.x`, `NOp.and`, `NOp.rot`, `NOp.andAdj`
and genuinely consuming `PaidClean demoWireMap.paidReg` on paid scratch wire `204 = demoPlace 37`. -/
noncomputable def demoMapped1 : MappedLeafStep demoWireMap where
  localProg := demoLocalProg1
  withinRange := by
    intro o ho q hq
    change q < 40
    simp only [demoLocalProg1, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq <;> omega
  phase := fun b => if (!RegEncoding.bit 10 b && RegEncoding.bit 11 b) then (-1 : ℂ) else 1
  catOut := fun b => (RegEncoding.toNat demoRun.cat b) ^^^ 1
  localTrace := by
    intro b hb
    let pb : Model.qs.Basis := fun q => RegEncoding.bit (demoPlace q) b
    let y : Model.qs.Basis :=
      fun q =>
        if 4 ≤ q ∧ q < 4 + 33 then
          ((RegEncoding.toNat demoRun.cat b) ^^^ 1).testBit (32 - (q - 4))
        else pb q
    let s₁ := sf_stepB (.x 36) pb
    let s₂ := sf_stepB (.and 36 35 37 true true) s₁
    let s₃ := sf_stepB (.andAdj 36 35 37 true true) s₂
    have h204 : 204 ∈ demoWireMap.paidReg.qubits := (mem_reg_interval 200 7 204).mpr (by omega)
    have hclean37 : RegEncoding.bit 204 b = false := hb.2 204 h204
    have h37 : RegEncoding.bit 37 pb = false := by
      change RegEncoding.bit (demoPlace 37) b = false
      simpa [demoPlace] using hclean37
    have hs1_37 : RegEncoding.bit 37 s₁ = false := by
      simp only [s₁, sf_bit_stepB, sf_stepF_x,
        Function.update_of_ne (show (37 : ℕ) ≠ 36 by decide), sf_bits_apply, h37]
    have hs1_36 : RegEncoding.bit 36 s₁ = !RegEncoding.bit 10 b := by
      simp only [s₁, sf_bit_stepB, sf_stepF_x, Function.update_self, sf_bits_apply]
      change (!RegEncoding.bit (demoPlace 36) b) = !RegEncoding.bit 10 b
      simp [demoPlace]
    have hs1_35 : RegEncoding.bit 35 s₁ = RegEncoding.bit 11 b := by
      simp only [s₁, sf_bit_stepB, sf_stepF_x,
        Function.update_of_ne (show (35 : ℕ) ≠ 36 by decide), sf_bits_apply]
      change RegEncoding.bit (demoPlace 35) b = RegEncoding.bit 11 b
      simp [demoPlace]
    have hs2_36 : RegEncoding.bit 36 s₂ = !RegEncoding.bit 10 b := by
      simp only [s₂, sf_bit_stepB, sf_stepF_and,
        Function.update_of_ne (show (36 : ℕ) ≠ 37 by decide), sf_bits_apply, hs1_36]
    have hs2_35 : RegEncoding.bit 35 s₂ = RegEncoding.bit 11 b := by
      simp only [s₂, sf_bit_stepB, sf_stepF_and,
        Function.update_of_ne (show (35 : ℕ) ≠ 37 by decide), sf_bits_apply, hs1_35]
    have hs2_37 : RegEncoding.bit 37 s₂ = (!RegEncoding.bit 10 b && RegEncoding.bit 11 b) := by
      simp only [s₂, sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply,
        hs1_37, hs1_36, hs1_35]
      cases RegEncoding.bit 10 b <;> cases RegEncoding.bit 11 b <;> rfl
    have hsep : Forward.Separate 36 35 37 := by unfold Forward.Separate; decide
    have ht1 : BasisTrace.Trace [.x 36] pb s₁ 1 := BasisTrace.Trace.bit trivial
    have ht2 : BasisTrace.Trace [.and 36 35 37 true true] s₁ s₂ 1 :=
      BasisTrace.Trace.bit ⟨hsep, hs1_37⟩
    have ht3 : BasisTrace.Trace [.rot 37 1 false] s₂ s₂ (BasisTrace.rotPhase s₂ 37 1 false) :=
      BasisTrace.Trace.rot s₂ 37 1 false
    have ht4 : BasisTrace.Trace [.andAdj 36 35 37 true true] s₂ s₃ 1 := by
      refine BasisTrace.Trace.bit ⟨hsep, ?_⟩
      rw [hs2_37, hs2_36, hs2_35]
    have hangle : rotAngle 1 false = 1 := by norm_num [rotAngle]
    have hrot : BasisTrace.rotPhase s₂ 37 1 false =
        if (!RegEncoding.bit 10 b && RegEncoding.bit 11 b) then (-1 : ℂ) else 1 := by
      unfold BasisTrace.rotPhase
      rw [hs2_37, hangle]
      simp only [Angle.toReal, Rat.cast_one, one_mul, Complex.exp_pi_mul_I]
    have hs3_eq : s₃ = y := by
      apply RegEncoding.basis_ext
      intro q
      have hs3_bit : RegEncoding.bit q s₃ =
          if q = 36 then !RegEncoding.bit 10 b else RegEncoding.bit q pb := by
        by_cases hq37 : q = 37
        · subst hq37
          rw [if_neg (show (37 : ℕ) ≠ 36 by decide)]
          simp only [s₃, sf_bit_stepB, sf_stepF_andAdj, Function.update_self, sf_bits_apply,
            hs2_37, hs2_36, hs2_35, h37]
          cases RegEncoding.bit 10 b <;> cases RegEncoding.bit 11 b <;> rfl
        · by_cases hq36 : q = 36
          · subst hq36
            rw [if_pos rfl]
            simp only [s₃, sf_bit_stepB, sf_stepF_andAdj,
              Function.update_of_ne (show (36 : ℕ) ≠ 37 by decide), sf_bits_apply, hs2_36]
          · rw [if_neg hq36]
            simp only [s₃, s₂, s₁, sf_bit_stepB, sf_stepF_andAdj, sf_stepF_and, sf_stepF_x,
              Function.update_of_ne hq37, Function.update_of_ne hq36, sf_bits_apply]
      rw [hs3_bit]
      change (if q = 36 then !RegEncoding.bit 10 b else RegEncoding.bit q pb) =
        if 4 ≤ q ∧ q < 4 + 33 then
          ((RegEncoding.toNat demoRun.cat b) ^^^ 1).testBit (32 - (q - 4))
        else pb q
      by_cases hcat : 4 ≤ q ∧ q < 4 + 33
      · rw [if_pos hcat, Nat.testBit_xor]
        let i := 32 - (q - 4)
        have hi33 : i < 33 := by omega
        have hiw : i < demoRun.cat.width := by
          simp only [demoRun, Reg.width, Reg.interval, List.length_map, List.length_range]
          exact hi33
        have htb : (RegEncoding.toNat demoRun.cat b).testBit i = RegEncoding.bit (10 + i) b := by
          rw [← sf_bit_gq_toNat demoRun.cat b i hiw]
          change RegEncoding.bit (W1.Lookup.qAt demoRun.cat i) b = _
          rw [show demoRun.cat = Reg.interval 10 33 from rfl, qAt_reg_interval 10 33 i hi33]
        change (if q = 36 then !RegEncoding.bit 10 b else RegEncoding.bit q pb) =
          ((RegEncoding.toNat demoRun.cat b).testBit i ^^ (1 : ℕ).testBit i)
        rw [htb]
        by_cases hq36 : q = 36
        · subst hq36
          have hi0 : i = 0 := rfl
          rw [if_pos rfl, hi0]
          change (!RegEncoding.bit 10 b) = (RegEncoding.bit 10 b ^^ true)
          cases RegEncoding.bit 10 b <;> rfl
        · rw [if_neg hq36]
          have hi1 : 1 ≤ i := by omega
          have hpow : 1 < 2 ^ i := by
            calc
              1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi1
          rw [Nat.testBit_eq_false_of_lt hpow, Bool.xor_false]
          change RegEncoding.bit (demoPlace q) b = RegEncoding.bit (10 + i) b
          have hdp : demoPlace q = 10 + i := by
            unfold demoPlace
            split_ifs <;> omega
          rw [hdp]
      · rw [if_neg hcat]
        have hq36 : q ≠ 36 := by omega
        rw [if_neg hq36]
        rfl
    have hrun := ((ht1.append ht2).append ht3).append ht4
    rw [one_mul, one_mul, mul_one, hrot, hs3_eq] at hrun
    exact hrun

/-- Step 1 of the concrete 2-leaf chain: lifted directly from `demoWireMap` via
`leafStep_of_wireMap`. -/
noncomputable def demoStep1 : LeafStep demoWireMap.CleanInv :=
  leafStep_of_wireMap demoWireMap demoMapped1

/-- Concrete intervening body for Step 2 (`NOp.cx` + `NOp.rot` on catalyst wires `10, 11`). -/
def demoBody2 : NProg := [NOp.cx 10 11, NOp.rot 11 1 false]

/-- Step 2 of the concrete 2-leaf chain: a CNOT pad-cleanliness sandwich on pad wire `300`,
verified directly by `padClean_of_cnot_sandwich`. -/
noncomputable def demoStep2 : LeafStep demoWireMap.CleanInv where
  prog := [NOp.cx 3 300] ++ demoBody2 ++ [NOp.cx 3 300]
  phase := fun b => BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false
  next := fun b => sf_stepB (.cx 10 11) b
  preserves := fun b ⟨hpad, hpaid⟩ => by
    have hbody_within : Within (fun q => q ∉ demoWireMap.padWires ∧ q ≠ 3) demoBody2 := by
      intro o ho q hq
      simp only [demoBody2, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;>
        simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl <;> simp [demoWireMap]
      · subst hq; simp [demoWireMap]
    have hbody : BasisTrace.Trace demoBody2 b (sf_stepB (.cx 10 11) b)
        (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) := by
      have h1 : BasisTrace.Trace [.cx 10 11] b (sf_stepB (.cx 10 11) b) 1 :=
        BasisTrace.Trace.bit (show (10 : ℕ) ≠ 11 by decide)
      have h2 : BasisTrace.Trace [.rot 11 1 false] (sf_stepB (.cx 10 11) b)
          (sf_stepB (.cx 10 11) b) (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) :=
        BasisTrace.Trace.rot _ 11 1 false
      simpa only [demoBody2, List.cons_append, List.nil_append, one_mul] using h1.append h2
    have hsand := padClean_of_cnot_sandwich demoWireMap.padWires 3 300
      (by simp [demoWireMap]) (by decide) demoBody2 hbody_within b (sf_stepB (.cx 10 11) b)
      (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) hbody
    refine ⟨hsand.2.mpr hpad, ?_⟩
    intro q hq
    have hne11 : q ≠ 11 := by
      have hlo := ((mem_reg_interval 200 7 q).mp hq).1
      omega
    simp only [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne hne11, sf_bits_apply]
    exact hpaid q hq
  action := fun b _ => by
    have hbody_within : Within (fun q => q ∉ demoWireMap.padWires ∧ q ≠ 3) demoBody2 := by
      intro o ho q hq
      simp only [demoBody2, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;>
        simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl <;> simp [demoWireMap]
      · subst hq; simp [demoWireMap]
    have hbody : BasisTrace.Trace demoBody2 b (sf_stepB (.cx 10 11) b)
        (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) := by
      have h1 : BasisTrace.Trace [.cx 10 11] b (sf_stepB (.cx 10 11) b) 1 :=
        BasisTrace.Trace.bit (show (10 : ℕ) ≠ 11 by decide)
      have h2 : BasisTrace.Trace [.rot 11 1 false] (sf_stepB (.cx 10 11) b)
          (sf_stepB (.cx 10 11) b) (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) :=
        BasisTrace.Trace.rot _ 11 1 false
      simpa only [demoBody2, List.cons_append, List.nil_append, one_mul] using h1.append h2
    exact (padClean_of_cnot_sandwich demoWireMap.padWires 3 300
      (by simp [demoWireMap]) (by decide) demoBody2 hbody_within b (sf_stepB (.cx 10 11) b)
      (BasisTrace.rotPhase (sf_stepB (.cx 10 11) b) 11 1 false) hbody).1

/-- The concrete 2-leaf chain `[demoStep1, demoStep2]`. -/
noncomputable def demoSteps : List (LeafStep demoWireMap.CleanInv) :=
  [demoStep1, demoStep2]

/-- **Non-trivial 2-leaf chain non-vacuity witness:**
Exercises `demoWireMap` (`LeafWireMap`), `LeafWireMap.physical_disjoint`, `leafStep_of_wireMap`,
`padClean_of_cnot_sandwich`, `leafChain_cut`, and `leafChain_ledger` on a concrete 2-step chain
with `prog ≠ []`, `tcost = 4`, `numMeas = 1`, `chainPhase = -1 ≠ 1`, `chainBasis ≠ id`, and
preserved `PadClean ∧ PaidClean`. -/
theorem leafChain_nonvacuous :
    (demoWireMap.xLocal.map demoWireMap.place).Disjoint demoRun.cat.qubits ∧
    demoSteps.length = 2 ∧
    chainProg demoSteps ≠ [] ∧
    CutTerms ([] ++ chainProg demoSteps ++ []) (NProg.coh (chainProg demoSteps))
      (fun _ => Model.qs.ket (RegEncoding.zero : Model.qs.Basis)) ∧
    NProg.tcost ([] ++ chainProg demoSteps ++ []) = 4 ∧
    NProg.numMeas ([] ++ chainProg demoSteps ++ []) = 1 ∧
    chainPhase demoSteps (RegEncoding.zero : Model.qs.Basis) = (-1 : ℂ) ∧
    chainBasis demoSteps (RegEncoding.zero : Model.qs.Basis) ≠
      (RegEncoding.zero : Model.qs.Basis) ∧
    demoWireMap.CleanInv (chainBasis demoSteps (RegEncoding.zero : Model.qs.Basis)) := by
  let b₀ : Model.qs.Basis := RegEncoding.zero
  have hclean0 : demoWireMap.CleanInv b₀ := demoWireMap.cleanInv_zero
  have hbasis := leafChain_basis demoSteps b₀ hclean0
  have hledger := leafChain_ledger [] [] demoSteps
  have htcost : NProg.tcost ([] ++ chainProg demoSteps ++ []) = 4 := by
    rw [hledger.1]
    simp only [demoSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      demoStep1, demoMapped1, demoStep2, demoLocalProg1, demoBody2]
    rfl
  have hmeas : NProg.numMeas ([] ++ chainProg demoSteps ++ []) = 1 := by
    rw [hledger.2]
    simp only [demoSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      demoStep1, demoMapped1, demoStep2, demoLocalProg1, demoBody2]
    rfl
  let b₁ : Model.qs.Basis := demoStep1.next b₀
  have readCat (i : ℕ) (hi : i < 33) :
      RegEncoding.bit (10 + i) b₁ = (1 : ℕ).testBit i := by
    have hiw : i < demoRun.cat.width := by
      simp only [demoRun, Reg.width, Reg.interval, List.length_map, List.length_range]
      exact hi
    have hq : 10 + i = W1.Lookup.qAt demoRun.cat i :=
      (qAt_reg_interval 10 33 i hi).symm
    have hbit0 : (RegEncoding.toNat demoRun.cat b₀).testBit i = false := by
      rw [← sf_bit_gq_toNat demoRun.cat b₀ i hiw]
      exact RegEncoding.bit_zero _
    rw [hq]
    change RegEncoding.bit (W1.Lookup.qAt demoRun.cat i)
      (RegEncoding.writeNat demoRun.cat ((RegEncoding.toNat demoRun.cat b₀) ^^^ 1) b₀) = _
    let q := W1.Lookup.qAt demoRun.cat i
    change (if q ∈ demoRun.cat.qubits then
        ((RegEncoding.toNat demoRun.cat b₀) ^^^ 1).testBit (demoRun.cat.qubits.idxOf q)
      else b₀ q) = _
    rw [if_pos (W1.Lookup.qAt_mem demoRun.cat hiw)]
    have hl : i < demoRun.cat.qubits.length := hiw
    unfold q W1.Lookup.qAt
    rw [List.getD_eq_getElem _ _ hl, List.Nodup.idxOf_getElem demoRun.cat.nodup i hl,
      Nat.testBit_xor, hbit0, Bool.false_xor]
  have hb1_10 : RegEncoding.bit 10 b₁ = true :=
    (readCat 0 (by decide)).trans (by decide)
  have hb1_11 : RegEncoding.bit 11 b₁ = false :=
    (readCat 1 (by decide)).trans (by decide)
  let b₂ : Model.qs.Basis := sf_stepB (.cx 10 11) b₁
  have hb2_10 : RegEncoding.bit 10 b₂ = true := by
    simp only [b₂, sf_bit_stepB, sf_stepF_cx,
      Function.update_of_ne (show (10 : ℕ) ≠ 11 by decide), sf_bits_apply, hb1_10]
  have hb2_11 : RegEncoding.bit 11 b₂ = true := by
    simp only [b₂, sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply,
      hb1_10, hb1_11]
    rfl
  have hphase : chainPhase demoSteps b₀ = (-1 : ℂ) := by
    have hp1 : demoStep1.phase b₀ = 1 := by
      change (if (!RegEncoding.bit 10 b₀ && RegEncoding.bit 11 b₀) then (-1 : ℂ) else 1) = 1
      simp [b₀]
    have hangle : rotAngle 1 false = 1 := by norm_num [rotAngle]
    have hp2 : demoStep2.phase b₁ = (-1 : ℂ) := by
      change BasisTrace.rotPhase b₂ 11 1 false = -1
      simp [BasisTrace.rotPhase, hb2_11, hangle, Angle.toReal, Complex.exp_pi_mul_I]
    change demoStep1.phase b₀ * (demoStep2.phase b₁ * 1) = -1
    rw [hp1, hp2]
    ring
  have hne : chainBasis demoSteps b₀ ≠ b₀ := by
    intro heq
    have h10 : RegEncoding.bit 10 b₂ = RegEncoding.bit 10 b₀ := congrArg (RegEncoding.bit 10) heq
    rw [hb2_10, RegEncoding.bit_zero] at h10
    exact Bool.noConfusion h10
  refine ⟨demoWireMap.physical_disjoint.2.2.2.1, rfl, ?_, ?_, htcost, hmeas, hphase, hne, hbasis.2⟩
  · intro hnil
    simp [demoSteps, chainProg, demoStep1, leafStep_of_wireMap, demoMapped1, demoLocalProg1,
      mapped] at hnil
  · refine leafChain_cut (inv := demoWireMap.CleanInv) (before := []) (after := [])
      (steps := demoSteps) (g := NProg.coh (chainProg demoSteps))
      (Φ := fun _ => Model.qs.ket b₀) fun _ => ?_
    refine ⟨1, fun _ => 1, fun _ => b₀, Nat.zero_lt_one, ?_, fun _ _ => hclean0, ?_⟩
    · simpa only [Finset.range_one, Finset.sum_singleton, one_smul] using
        measuredAction_nil (Model.qs.ket b₀)
    · simpa only [Finset.range_one, Finset.sum_singleton, one_smul, hbasis.1.2.2.2.1] using
        measuredAction_nil (chainPhase demoSteps b₀ • Model.qs.ket (chainBasis demoSteps b₀))

/-- **Concrete pad-reading CNOT sandwich witness:**
On `[NOp.cx 3 300] ++ [NOp.rot 300 1 false] ++ [NOp.cx 3 300]`, the intervening body actively
reads the computed pad wire `300`, imparting phase `-1` when `bit 3 = true` and restoring
`PadClean [300, 301]` on a clean input while preserving dirtiness on a dirty input (`↔`). -/
theorem cnot_read_sandwich_nonvacuous :
    let prog : NProg := [NOp.cx 3 300] ++ [NOp.rot 300 1 false] ++ [NOp.cx 3 300]
    let bClean : Model.qs.Basis := fun q => decide (q = 3)
    let bDirty : Model.qs.Basis := fun q => decide (q = 300)
    MeasuredAction prog (Model.qs.ket bClean) ((-1 : ℂ) • Model.qs.ket bClean) ∧
    PadClean [300, 301] (sf_stepB (.cx 3 300) (sf_stepB (.cx 3 300) bClean)) ∧
    ¬ PadClean [300, 301] (sf_stepB (.cx 3 300) (sf_stepB (.cx 3 300) bDirty)) := by
  intro prog bClean bDirty
  have hsand_clean := padClean_of_cnot_read_sandwich [300, 301] 3 300 (by decide)
    [NOp.rot 300 1 false] bClean (sf_stepB (.cx 3 300) bClean)
    (BasisTrace.rotPhase (sf_stepB (.cx 3 300) bClean) 300 1 false)
    (BasisTrace.Trace.rot _ 300 1 false)
    (by simp only [sf_bit_stepB, sf_stepF_cx,
      Function.update_of_ne (show (3 : ℕ) ≠ 300 by decide), sf_bits_apply])
    rfl
    (fun r _ hrp => by simp only [sf_bit_stepB, sf_stepF_cx,
      Function.update_of_ne hrp, sf_bits_apply])
  have hsand_dirty := padClean_of_cnot_read_sandwich [300, 301] 3 300 (by decide)
    [NOp.rot 300 1 false] bDirty (sf_stepB (.cx 3 300) bDirty)
    (BasisTrace.rotPhase (sf_stepB (.cx 3 300) bDirty) 300 1 false)
    (BasisTrace.Trace.rot _ 300 1 false)
    (by simp only [sf_bit_stepB, sf_stepF_cx,
      Function.update_of_ne (show (3 : ℕ) ≠ 300 by decide), sf_bits_apply])
    rfl
    (fun r _ hrp => by simp only [sf_bit_stepB, sf_stepF_cx,
      Function.update_of_ne hrp, sf_bits_apply])
  have hbit300 : RegEncoding.bit 300 (sf_stepB (.cx 3 300) bClean) = true := by
    simp only [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply]
    rfl
  have hangle : rotAngle 1 false = 1 := by norm_num [rotAngle]
  have hphase : BasisTrace.rotPhase (sf_stepB (.cx 3 300) bClean) 300 1 false = (-1 : ℂ) := by
    simp [BasisTrace.rotPhase, hbit300, hangle, Angle.toReal, Complex.exp_pi_mul_I]
  have hundo : sf_stepB (.cx 3 300) (sf_stepB (.cx 3 300) bClean) = bClean := by
    apply RegEncoding.basis_ext
    intro r
    rw [sf_bit_stepB, sf_bits_stepB]
    by_cases h : r = 300
    · subst h
      simp only [sf_stepF_cx, Function.update_self,
        Function.update_of_ne (show (3 : ℕ) ≠ 300 by decide), sf_bits_apply]
      rfl
    · simp only [sf_stepF_cx, Function.update_of_ne h, sf_bits_apply]
  have hc0 : PadClean [300, 301] bClean := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  have hd0 : ¬ PadClean [300, 301] bDirty := by
    intro h
    have := h 300 (by simp)
    exact Bool.noConfusion this
  refine ⟨?_, hsand_clean.2.mpr hc0, fun h => hd0 (hsand_dirty.2.mp h)⟩
  have hact := hsand_clean.1
  rw [hphase, hundo] at hact
  exact hact

/-- Concrete universal CNOT-sandwich `LeafStep (fun _ => True)` (`tcost = 1`) for the
`ExactCuts` assembly witness. -/
noncomputable def demoCutStep (ctrl p a b : ℕ)
    (hne : ctrl ≠ p) (hab : a ≠ b) (hpa : a ≠ p) (hpb : b ≠ p)
    (hca : a ≠ ctrl) (hcb : b ≠ ctrl) : LeafStep (fun _ => True) where
  prog := demoCutProg ctrl p a b
  phase := fun x => BasisTrace.rotPhase (sf_stepB (.cx a b) x) b 3 false
  next := fun x => sf_stepB (.cx a b) x
  preserves := fun _ _ => trivial
  action := fun x _ => by
    have hwithin : Within (fun q => q ∉ [p] ∧ q ≠ ctrl) (demoCutBody a b) := by
      intro o ho q hq
      simp only [demoCutBody, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;>
        simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      · rcases hq with rfl | rfl
        · exact ⟨hpa, hca⟩
        · exact ⟨hpb, hcb⟩
      · subst hq
        exact ⟨hpb, hcb⟩
    have hbody : BasisTrace.Trace (demoCutBody a b) x (sf_stepB (.cx a b) x)
        (BasisTrace.rotPhase (sf_stepB (.cx a b) x) b 3 false) := by
      have h1 : BasisTrace.Trace [.cx a b] x (sf_stepB (.cx a b) x) 1 :=
        BasisTrace.Trace.bit hab
      have h2 : BasisTrace.Trace [.rot b 3 false] (sf_stepB (.cx a b) x)
          (sf_stepB (.cx a b) x) (BasisTrace.rotPhase (sf_stepB (.cx a b) x) b 3 false) :=
        BasisTrace.Trace.rot _ b 3 false
      simpa only [demoCutBody, List.cons_append, List.nil_append, one_mul] using h1.append h2
    exact (padClean_of_cnot_sandwich [p] ctrl p (by simp) hne (demoCutBody a b) hwithin
      x (sf_stepB (.cx a b) x) _ hbody).1

noncomputable def demoU1Steps : List (LeafStep (fun _ => True)) :=
  [demoCutStep 3 300 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   demoCutStep 3 301 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

noncomputable def demoU2Steps : List (LeafStep (fun _ => True)) :=
  [demoCutStep 3 300 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   demoCutStep 3 301 13 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

noncomputable def demoU5Steps : List (LeafStep (fun _ => True)) :=
  [demoCutStep 3 300 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   demoCutStep 3 301 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

/-- Concrete `Installed` program with non-empty `u1`, `u2`, `u5` (`8` `NOp` gates and `tcost = 2`
at every site). -/
def demoInstalled : Installed where
  u1 := fun _ => demoSiteProg1
  u2 := fun _ => demoSiteProg2
  u5 := fun _ => demoSiteProg5

private noncomputable def leafSiteChain_of_coh (steps : List (LeafStep (fun _ => True)))
    (Φ : MState Model.qs) (r : Record) :
    LeafSiteChain (fun _ => True) [] [] steps (NProg.coh (chainProg steps)) Φ r :=
  let h := state_eq_finite_ket_sum (Φ r)
  let n : ℕ := Classical.choose h
  let h1 := Classical.choose_spec h
  let a : ℕ → ℂ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let b : ℕ → Model.qs.Basis := Classical.choose h2
  have h3 : 0 < n ∧ Φ r = ∑ j ∈ Finset.range n, a j • Model.qs.ket (b j) :=
    Classical.choose_spec h2
  { n := n
    a := a
    b := b
    pos := h3.1
    enter := by
      rw [h3.2]
      exact measuredAction_nil _
    clean := fun _ _ => trivial
    leave := by
      have hlin : LowerGateClass.evalL (qs := Model.qs) (NProg.coh (chainProg steps)) (Φ r) =
          ∑ j ∈ Finset.range n,
            a j • (chainPhase steps (b j) • Model.qs.ket (chainBasis steps (b j))) := by
        rw [h3.2, evalL_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LowerGateClass.evalL_smul, (leafChain_basis steps (b j) trivial).1.2.2.2.1]
      rw [hlin]
      exact measuredAction_nil _ }

/-- **Full-window `exactCuts_of_leafChains` non-vacuity witness:**
Constructs concrete `(demoInstalled, demoRun, 0)` satisfying `demoInstalled.ExactCuts demoRun 0`
with non-empty 2-step `NOp` chains at U1, U2, U5 (`tcost = 2 > 0` each via `leafChain_ledger`)
and strictly non-identity `site1`/`site2`/`site5`. -/
theorem exactCuts_nonvacuous :
    demoInstalled.ExactCuts demoRun 0 ∧
    demoInstalled.u1 0 ≠ [] ∧
    demoInstalled.u2 0 ≠ [] ∧
    demoInstalled.u5 0 ≠ [] ∧
    NProg.tcost (demoInstalled.u1 0) = 2 ∧
    NProg.tcost (demoInstalled.u2 0) = 2 ∧
    NProg.tcost (demoInstalled.u5 0) = 2 ∧
    demoRun.site1 0 ≠ LowGate.id ∧
    demoRun.site2 0 ≠ LowGate.id ∧
    demoRun.site5 0 ≠ LowGate.id := by
  have h1 : chainProg demoU1Steps = demoSiteProg1 := by
    simp only [demoU1Steps, chainProg, demoCutStep, List.append_nil, demoSiteProg1]
  have h2 : chainProg demoU2Steps = demoSiteProg2 := by
    simp only [demoU2Steps, chainProg, demoCutStep, List.append_nil, demoSiteProg2]
  have h5 : chainProg demoU5Steps = demoSiteProg5 := by
    simp only [demoU5Steps, chainProg, demoCutStep, List.append_nil, demoSiteProg5]
  have hu1 : demoInstalled.u1 0 = [] ++ chainProg demoU1Steps ++ [] := by
    simp only [demoInstalled, h1, List.nil_append, List.append_nil]
  have hu2 : demoInstalled.u2 0 = [] ++ chainProg demoU2Steps ++ [] := by
    simp only [demoInstalled, h2, List.nil_append, List.append_nil]
  have hu5 : demoInstalled.u5 0 = [] ++ chainProg demoU5Steps ++ [] := by
    simp only [demoInstalled, h5, List.nil_append, List.append_nil]
  have hec : demoInstalled.ExactCuts demoRun 0 := by
    refine exactCuts_of_leafChains hu1 hu2 hu5 ?_ ?_ ?_
    · intro r
      change LeafSiteChain (fun _ => True) [] [] demoU1Steps
        (NProg.coh demoSiteProg1) (exactRefAt demoRun 0 1) r
      rw [← h1]
      exact leafSiteChain_of_coh demoU1Steps (exactRefAt demoRun 0 1) r
    · intro r
      change LeafSiteChain (fun _ => True) [] [] demoU2Steps
        (NProg.coh demoSiteProg2) (exactRefAt demoRun 0 4) r
      rw [← h2]
      exact leafSiteChain_of_coh demoU2Steps (exactRefAt demoRun 0 4) r
    · intro r
      change LeafSiteChain (fun _ => True) [] [] demoU5Steps
        (NProg.coh demoSiteProg5) (exactRefAt demoRun 0 9) r
      rw [← h5]
      exact leafSiteChain_of_coh demoU5Steps (exactRefAt demoRun 0 9) r
  have ht1 : NProg.tcost (demoInstalled.u1 0) = 2 := by
    rw [hu1, (leafChain_ledger [] [] demoU1Steps).1]
    simp only [demoU1Steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      demoCutStep, demoCutProg, demoCutBody]
    rfl
  have ht2 : NProg.tcost (demoInstalled.u2 0) = 2 := by
    rw [hu2, (leafChain_ledger [] [] demoU2Steps).1]
    simp only [demoU2Steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      demoCutStep, demoCutProg, demoCutBody]
    rfl
  have ht5 : NProg.tcost (demoInstalled.u5 0) = 2 := by
    rw [hu5, (leafChain_ledger [] [] demoU5Steps).1]
    simp only [demoU5Steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      demoCutStep, demoCutProg, demoCutBody]
    rfl
  refine ⟨hec, ?_, ?_, ?_, ht1, ht2, ht5, ?_, ?_, ?_⟩
  · simp [demoInstalled, demoSiteProg1, demoCutProg]
  · simp [demoInstalled, demoSiteProg2, demoCutProg]
  · simp [demoInstalled, demoSiteProg5, demoCutProg]
  · simp [demoRun, demoSiteProg1, demoCutProg, NProg.coh]
  · simp [demoRun, demoSiteProg2, demoCutProg, NProg.coh]
  · simp [demoRun, demoSiteProg5, demoCutProg, NProg.coh]

/-! ## 6. Complete axiom audit across EVERY exported theorem & proof-carrying definition -/

#print axioms padClean_zero
#print axioms padClean_rec55_zero
#print axioms paidClean_zero
#print axioms paidClean_iff_clean
#print axioms relabel_id
#print axioms mapped_id
#print axioms trace_to_measuredAction
#print axioms trace_frame
#print axioms trace_transport_within
#print axioms trace_adj
#print axioms padClean_of_involution_sandwich
#print axioms padClean_of_involution_sandwich_span
#print axioms padClean_of_cnot_sandwich
#print axioms padClean_of_cnot_sandwich_span
#print axioms padClean_of_cnot_read_sandwich
#print axioms LeafWireMap.cleanInv_zero
#print axioms LeafWireMap.physical_disjoint
#print axioms measuredAction_nil
#print axioms leafStep_of_wireMap
#print axioms leafStep_of_wireMap_counts
#print axioms chainProg_tcost
#print axioms chainProg_numMeas
#print axioms leafChain_basis
#print axioms leafSingle_cut
#print axioms leafChain_cut
#print axioms leafChain_ledger
#print axioms rec56WireMap
#print axioms rec56Step
#print axioms rec56Step_preserves_wireMap_cleanInv
#print axioms cut_of_context56
#print axioms cut_of_ternaryContext
#print axioms exactCuts_of_leafChains
#print axioms state_eq_finite_ket_sum
#print axioms demoWireMap
#print axioms demoMapped1
#print axioms demoStep1
#print axioms demoStep2
#print axioms leafChain_nonvacuous
#print axioms cnot_read_sandwich_nonvacuous
#print axioms exactCuts_nonvacuous

end Shor.VE2.Native.GeneralContext
