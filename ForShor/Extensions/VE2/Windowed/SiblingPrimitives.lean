import ForShor.Extensions.VE2.Windowed.SiblingLedgerDefs
import ForShor.Extensions.VE2.Windowed.SpanAppend
import ForShor.Extensions.VE2.Windowed.SpanLinear
import ForShor.Extensions.VE2.Windowed.SignedProduct

/-!
# W04 Off-Path Siblings · Semantics, Frame Preservation & Clean Return of All 4 Primitive Families (`SiblingPrimitives` v2)

Proves exact basis semantics, write-footprint frame preservation (`WritesWithin`), catalyst/spectator
frame preservation, zero-`Low` gradient catalyst invariance, and clean-return theorems for all
**4 parameterized quantum sibling primitive families**:
1. **`MultiTargetCNOT(d)` & Balanced CNOT-Swap Shifts (`shiftRProg` / `shiftLProg`)**:
   exact Qualtran log-depth binary tree (`multiTargetTree`, `2d - 1` CNOTs across all 7 archive
   widths `d ∈ {1, 2, 3, 5, 7, 23, 26}`), flat fanout equivalence, self-inverse clean-return for
   `SignExtend`/`SignTruncate`, AND concrete `shiftRProg`/`shiftLProg` wrappers with exact cyclic +
   sign-extended arithmetic shift basis semantics and exact round-trip clean return (`b'' = b`).
2. **`BitwiseNot(w)`** (`bitwiseNotProg`, exact bitwise-X involution and `(2^w - 1) - x` register
   complement, plus exact modular subtraction identity `complementSub_arith`).
3. **Deferred `Add(w)` & `ComplementSub(w)` & `ScaledAdd(w, k)`** (reusing ForShor's `addN`,
   `sf_AddKet`, `Forward.coh_addN`, `tcost_addN`, `cnt_addN`, `within_addN` — exact `4(w - 1)` T,
   `w - 1` M, clean carry reset, `Add ; ComplementSub` cancellation, and shift-zero wrapper clean
   return across `w ∈ {77, 89, 287, 327}`).
4. **`(KaratsubaProduct(w), Adj(KaratsubaProduct(w)))`**:
   - Generalized forward-only cost duality (`forward_only_adj_counts_cl` for arbitrary-polarity
     `FwdCl`, plus `forward_only_adj_counts` for `FwdPosCl`);
   - Basis & `Grad.gradState` clean-return sandwiches (both phase-leaf `v = u` and
     accumulator-updating `v ≠ u` via `product_pair_gradState_sandwich_frame`);
   - **Concrete parametric recursive 3-call `FwdPosCl` Karatsuba multiplier**
     (`karatsubaBaseProg`, `karatsubaBuild`, `karatsubaProg`, `karatsubaSandwich`, plus
     `multiTargetTree`-based `signedKaratsubaProg` and eager `addN` accumulation
     `karatsuba_eager_add_clean_return`) proving exact `EncodeY.Runs`, exact product
     `bitsVal out u = bitsVal a s * bitsVal b s`, exact `T_fwd = 4 * M_adj`, exact clean return
     `b'' = b` on product + all retained garbage wires, and `Grad.gradState` phase transfer.
   - *Archive seam:* `karatsubaProg` is a verified parametric 3-call `FwdPosCl` Karatsuba
     construction; equivalence to Qualtran's archive JSON circuits with specialized counts
     `50,384`/`652,048` remains at the archive extraction boundary.
-/

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Siblings

/-! ## 0. General Classical Support Transport & Zero-`Low` Catalyst Preservation -/

theorem posCl_sfCl {o : NOp} (h : PosCl o) : sf_Cl o := by
  cases o with
  | x _ => trivial
  | cx _ _ => exact h
  | and _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | andAdj _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | _ => exact False.elim h

theorem posCl_pure {o : NOp} (h : PosCl o) : o.Pure := by
  cases o with
  | x _ | cx _ _ => trivial
  | and _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | trivial
  | andAdj _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | trivial
  | _ => exact False.elim h

theorem posCl_adjOp {o : NOp} (h : PosCl o) : PosCl o.adjOp := by
  cases o with
  | x _ => trivial
  | cx _ _ => exact h
  | and _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | andAdj _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | _ => exact False.elim h

theorem fwdPosCl_posCl {o : NOp} (h : FwdPosCl o) : PosCl o := by
  cases o with
  | x _ => trivial
  | cx _ _ => exact h
  | and _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | _ => exact False.elim h

theorem fwdPosCl_fwdCl {o : NOp} (h : FwdPosCl o) : FwdCl o := by
  cases o with
  | x _ => trivial
  | cx _ _ => exact h
  | and _ _ _ v w =>
    cases v <;> cases w <;> first | exact False.elim h | exact h
  | _ => exact False.elim h

theorem fwdCl_sfCl {o : NOp} (h : FwdCl o) : sf_Cl o := by
  cases o with
  | x _ => trivial
  | cx _ _ => exact h
  | and _ _ _ _ _ => exact h
  | _ => exact False.elim h

theorem fwdCl_pure {o : NOp} (h : FwdCl o) : o.Pure := by
  cases o with
  | x _ | cx _ _ | and _ _ _ _ _ => trivial
  | _ => exact False.elim h

theorem sfCl_adj {p : NProg} (hcl : ∀ o ∈ p, sf_Cl o) : ∀ o ∈ NProg.adj p, sf_Cl o := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨u, hu, rfl⟩ := ho
  have hc := hcl u hu
  cases u with
  | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact hc
  | _ => exact absurd hc id

theorem sf_runF_of_not_writes {W : ℕ → Prop} {p : NProg} (hw : WritesWithin W p)
    (s : ℕ → Bool) {q : ℕ} (hq : ¬ W q) : sf_runF p s q = s q := by
  induction p generalizing s with
  | nil => rfl
  | cons o p ih =>
    rw [sf_runF_cons, ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))]
    exact sf_stepF_of_ne o s q (fun e => hq (e.symm ▸ hw o List.mem_cons_self))

/-- Write-footprint frame lemma: any classical `sf_Cl` program whose targets lie in `W`
    preserves every wire outside `W` (including read-only control wires outside `W`). -/
theorem writesWithin_frame {W : ℕ → Prop} {p : NProg} {b b' : Model.qs.Basis}
    (hcl : ∀ o ∈ p, sf_Cl o) (hw : WritesWithin W p)
    (hrun : EncodeY.Runs Model.qs p b b') :
    FramePreserves (fun q => ¬ W q) b b' := by
  have hEq : sf_runB p b = b' :=
    Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) p hcl b).symm.trans hrun.ket)
  intro q hq
  rw [← hEq, sf_bit_runB, sf_runF_of_not_writes hw (sf_bits b) hq, sf_bits_apply]

theorem ket_support_cc {P : Model.qs.Basis → Prop} {x : Model.qs.Basis}
    (h : CleanClosure (qs := Model.qs) P (Model.qs.ket x)) : P x := by
  by_contra hn
  have vanish : ∀ ψ : Model.qs.State, CleanClosure (qs := Model.qs) P ψ →
      inner ℂ (Model.qs.ket x) ψ = 0 := by
    intro ψ hp
    induction hp with
    | zero => simp
    | ket b hb =>
      have hne : x ≠ b := fun he => hn (he.symm ▸ hb)
      exact Shor.ket_inner_ne Model.qs hne
    | add _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
    | smul _ _ ih => rw [inner_smul_right, ih, mul_zero]
  exact one_ne_zero ((Shor.ket_inner_self Model.qs x).symm.trans (vanish _ h))

/-- Lift any `PosCl` program with `EncodeY.Runs` directly into `BasisTrace.Trace` (for `MapTrace`). -/
theorem trace_of_runs {p : NProg} {x y : Model.qs.Basis}
    (hpos : ∀ o ∈ p, PosCl o) (hrun : EncodeY.Runs Model.qs p x y) :
    BasisTrace.Trace p x y 1 := by
  induction p generalizing x with
  | nil =>
    have hk := hrun.ket
    rw [NProg.coh, LowerGateClass.evalL_id] at hk
    have hxy : x = y := Model.qs.ket_inj hk
    subst hxy
    exact BasisTrace.Trace.nil x
  | cons o p ih =>
    have ho : PosCl o := hpos o List.mem_cons_self
    have hcl : sf_Cl o := posCl_sfCl ho
    have hsingle : LowerGateClass.evalL (qs := Model.qs) (NProg.coh [o]) (Model.qs.ket x) =
        Model.qs.ket (sf_stepB o x) := by
      rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
        sf_coh_ket_op o hcl]
    have ha := (sf_andOK_append (qs := Model.qs) [o] p (Model.qs.ket x)).mp hrun.adjoints
    have hc := (Forward.coh_append (qs := Model.qs) [o] p (Model.qs.ket x)).mp hrun.computes
    rw [hsingle] at ha hc
    have hha : AndOK [o] (Model.qs.ket x) := ha.1
    have hhc : Forward.CohOK [o] (Model.qs.ket x) := hc.1
    have hready : BasisTrace.Ready x o := by
      cases o with
      | x _ => trivial
      | cx _ _ => exact ho
      | and a b t v w =>
        cases v <;> cases w
        · exact False.elim ho
        · exact False.elim ho
        · exact False.elim ho
        · exact ⟨ho, ket_support_cc hhc.1.2.2.2⟩
      | andAdj a b t v w =>
        cases v <;> cases w
        · exact False.elim ho
        · exact False.elim ho
        · exact False.elim ho
        · have hsep : Forward.Separate a b t := ho
          have held : AndHolds (qs := Model.qs) a b t true true x :=
            ket_support_cc hha.1.2.2.2
          have active (u : Bool) : decide (u = true) = u := by cases u <;> rfl
          simpa only [BasisTrace.Ready, AndHolds, active] using And.intro hsep held
      | _ => exact False.elim ho
    have hket := hrun.ket
    rw [NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op o hcl] at hket
    have htail : EncodeY.Runs Model.qs p (sf_stepB o x) y := ⟨hket, ha.2, hc.2⟩
    have ht := ih (fun u hu => hpos u (List.mem_cons_of_mem _ hu)) htail
    simpa only [List.singleton_append, one_mul] using
      BasisTrace.Trace.append (BasisTrace.Trace.bit hready) ht

/-- Exact equivalence between `AndOK` on a basis ket and the Bool-level precondition `sf_AndF`. -/
theorem andOK_iff_sf_AndF (p : NProg) (hp : ∀ o ∈ p, sf_Cl o) (b : Model.qs.Basis) :
    AndOK p (Model.qs.ket b) ↔ sf_AndF p (sf_bits b) := by
  induction p generalizing b with
  | nil => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | cons o p ih =>
    have ho : sf_Cl o := hp o List.mem_cons_self
    have hp' : ∀ u ∈ p, sf_Cl u := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    simp only [AndOK, sf_AndF, sf_coh_ket_op o ho, ← sf_bits_stepB]
    rw [ih hp' (sf_stepB o b)]
    cases o with
    | andAdj c₁ c₂ t v₁ v₂ =>
      obtain ⟨h12, h1t, h2t⟩ := ho
      constructor
      · rintro ⟨⟨_, _, _, hcc⟩, htail⟩
        exact ⟨ket_support_cc hcc, htail⟩
      · rintro ⟨hbit, htail⟩
        exact ⟨⟨h12, h1t, h2t, CleanClosure.ket b hbit⟩, htail⟩
    | _ => exact Iff.rfl

private theorem runs_of_noAnd_noAdj (p : NProg) (hcl : ∀ o ∈ p, sf_Cl o)
    (hnoAnd : ∀ o ∈ p, ∀ a b t v w, o ≠ .and a b t v w)
    (hnoAdj : ∀ o ∈ p, ∀ a b t v w, o ≠ .andAdj a b t v w) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs p b (sf_runB p b) := by
  obtain ⟨hk, hadj⟩ := sf_ket_and (qs := Model.qs) p hcl b (sf_AndF_of_noAdj p _ hnoAdj)
  have hcoh : Forward.CohOK p (Model.qs.ket b) := by
    have aux : ∀ (q : NProg) (φ : Model.qs.State),
        (∀ o ∈ q, ∀ a b t v w, o ≠ .and a b t v w) → Forward.CohOK q φ := by
      intro q; induction q with
      | nil => intro _ _; trivial
      | cons u us ihq =>
        intro φ hu
        refine ⟨?_, ihq _ (fun v hv => hu v (List.mem_cons_of_mem _ hv))⟩
        cases u with
        | and a b t v w => exact absurd rfl (hu _ List.mem_cons_self a b t v w)
        | _ => trivial
    exact aux p _ hnoAnd
  exact ⟨hk, hadj, hcoh⟩

private theorem runs_single_x (q : ℕ) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs [NOp.x q] b (sf_stepB (.x q) b) := by
  have htr : BasisTrace.Trace [NOp.x q] b (sf_stepB (.x q) b) 1 :=
    BasisTrace.Trace.bit (by trivial)
  obtain ⟨_, hk, ha, hc⟩ := BasisTrace.Trace.sound (qs := Model.qs) htr
  rw [one_smul] at hk
  exact ⟨hk, ha, hc⟩

private theorem runs_single_cx {c t : ℕ} (hct : c ≠ t) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs [NOp.cx c t] b (sf_stepB (.cx c t) b) := by
  have htr : BasisTrace.Trace [NOp.cx c t] b (sf_stepB (.cx c t) b) 1 :=
    BasisTrace.Trace.bit hct
  obtain ⟨_, hk, ha, hc⟩ := BasisTrace.Trace.sound (qs := Model.qs) htr
  rw [one_smul] at hk
  exact ⟨hk, ha, hc⟩

private theorem runs_single_and {a b_w t : ℕ} (hsep : Forward.Separate a b_w t)
    (s : Model.qs.Basis) (ht : RegEncoding.bit t s = false) :
    EncodeY.Runs Model.qs [NOp.and a b_w t true true] s (sf_stepB (.and a b_w t true true) s) := by
  have htr : BasisTrace.Trace [NOp.and a b_w t true true] s (sf_stepB (.and a b_w t true true) s) 1 :=
    BasisTrace.Trace.bit ⟨hsep, ht⟩
  obtain ⟨_, hk, ha, hc⟩ := BasisTrace.Trace.sound (qs := Model.qs) htr
  rw [one_smul] at hk
  exact ⟨hk, ha, hc⟩

/-- Package a pure `EncodeY.Runs` directly as `GeneralLeaf.MeasuredAction`. -/
theorem measuredAction_of_runs {p : NProg} {x y : Model.qs.Basis}
    (hp : p.Pure) (hrun : EncodeY.Runs Model.qs p x y) :
    GeneralLeaf.MeasuredAction p (Model.qs.ket x) (Model.qs.ket y) :=
  ⟨hp, hrun.adjoints, hrun.computes, hrun.ket,
    Fused60.catalyst_records p hp _ _ hrun.adjoints hrun.computes hrun.ket⟩

private theorem step_legal_within {o : NOp} {s s' : Model.qs.Basis} (ho : sf_Cl o)
    (ha : AndOK [o] (Model.qs.ket s)) (hc : Forward.CohOK [o] (Model.qs.ket s))
    (agree : ∀ q ∈ o.qubits, RegEncoding.bit q s' = RegEncoding.bit q s) :
    AndOK [o] (Model.qs.ket s') ∧ Forward.CohOK [o] (Model.qs.ket s') := by
  cases o with
  | x _ | cx _ _ => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | and a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    have hz : RegEncoding.bit t s = false := ket_support_cc hc.1.2.2.2
    have hz' : RegEncoding.bit t s' = false := (agree t (by simp [NOp.qubits])).trans hz
    exact ⟨⟨trivial, trivial⟩, ⟨⟨hab, hat, hbt, CleanClosure.ket s' hz'⟩, trivial⟩⟩
  | andAdj a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    have held : AndHolds (qs := Model.qs) a b t v w s := ket_support_cc ha.1.2.2.2
    have held' : AndHolds (qs := Model.qs) a b t v w s' := by
      unfold AndHolds
      rw [agree t (by simp [NOp.qubits]), agree a (by simp [NOp.qubits]),
        agree b (by simp [NOp.qubits])]
      exact held
    exact ⟨⟨⟨hab, hat, hbt, CleanClosure.ket s' held'⟩, trivial⟩, ⟨trivial, trivial⟩⟩
  | _ => exact absurd ho id

private theorem transport_legal_within {S : ℕ → Prop} {p : NProg} {s s' : Model.qs.Basis}
    (hp : ∀ o ∈ p, sf_Cl o) (hw : Within S p)
    (ha : AndOK p (Model.qs.ket s)) (hc : Forward.CohOK p (Model.qs.ket s))
    (agree : ∀ q, S q → RegEncoding.bit q s' = RegEncoding.bit q s) :
    AndOK p (Model.qs.ket s') ∧ Forward.CohOK p (Model.qs.ket s') := by
  induction p generalizing s s' with
  | nil => exact ⟨trivial, trivial⟩
  | cons o p ih =>
    have ho := hp o List.mem_cons_self
    have eqo : ∀ q ∈ o.qubits, RegEncoding.bit q s' = RegEncoding.bit q s :=
      fun q hq => agree q (hw o List.mem_cons_self q hq)
    have single (x : Model.qs.Basis) :
        LowerGateClass.evalL (qs := Model.qs) (NProg.coh [o]) (Model.qs.ket x) =
          Model.qs.ket (sf_stepB o x) := by
      rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
        sf_coh_ket_op o ho]
    have adj := (sf_andOK_append (qs := Model.qs) [o] p (Model.qs.ket s)).mp ha
    have coh := (Forward.coh_append (qs := Model.qs) [o] p (Model.qs.ket s)).mp hc
    rw [single s] at adj coh
    have head := step_legal_within ho adj.1 coh.1 eqo
    have agreeStep : ∀ q, S q →
        RegEncoding.bit q (sf_stepB o s') = RegEncoding.bit q (sf_stepB o s) := by
      intro q hq
      rw [sf_bit_stepB, sf_bit_stepB]
      exact sf_stepF_congr o (sf_bits s') (sf_bits s) eqo q (agree q hq)
    have tail := ih (s := sf_stepB o s) (s' := sf_stepB o s')
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))
      (fun u hu => hw u (List.mem_cons_of_mem _ hu)) adj.2 coh.2 agreeStep
    constructor
    · apply (sf_andOK_append (qs := Model.qs) [o] p (Model.qs.ket s')).mpr
      rw [single s']
      exact ⟨head.1, tail.1⟩
    · apply (Forward.coh_append (qs := Model.qs) [o] p (Model.qs.ket s')).mpr
      rw [single s']
      exact ⟨head.2, tail.2⟩

/-- Predicate-generalized footprint transport: unlike `Footprint.transport` (`q < n`),
    handles arbitrary wire regions `S : ℕ → Prop` (including catalyst-disjoint regions
    straddling wires both below and above the 33 root catalyst wires). -/
theorem transport_within {S : ℕ → Prop} {p : NProg} {s t s' : Model.qs.Basis}
    (h : EncodeY.Runs Model.qs p s t)
    (hp : ∀ o ∈ p, sf_Cl o) (hw : Within S p)
    (agree : ∀ q, S q → RegEncoding.bit q s' = RegEncoding.bit q s) :
    EncodeY.Runs Model.qs p s' (sf_runB p s') ∧
      (∀ q, S q → RegEncoding.bit q (sf_runB p s') = RegEncoding.bit q t) ∧
      (∀ q, ¬ S q → RegEncoding.bit q (sf_runB p s') = RegEncoding.bit q s') := by
  have legal := transport_legal_within hp hw h.adjoints h.computes agree
  have output : sf_runB p s = t :=
    Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) p hp s).symm.trans h.ket)
  have bound : ∀ q ∈ p.flatMap NOp.qubits, S q := by
    intro q hq
    obtain ⟨o, ho, hmem⟩ := List.mem_flatMap.mp hq
    exact hw o ho q hmem
  refine ⟨⟨sf_coh_ket (qs := Model.qs) p hp s', legal.1, legal.2⟩, ?_, ?_⟩
  · intro q hq
    rw [← output, sf_bit_runB, sf_bit_runB]
    by_cases hm : q ∈ p.flatMap NOp.qubits
    · exact sf_runF_congr p (sf_bits s') (sf_bits s) (fun r hr => agree r (bound r hr)) q hm
    · rw [sf_runF_of_not_mem p _ q hm, sf_runF_of_not_mem p _ q hm]
      exact agree q hq
  · intro q hq
    have hm : q ∉ p.flatMap NOp.qubits := fun hmem => hq (bound q hmem)
    rw [sf_bit_runB, sf_runF_of_not_mem p _ q hm, sf_bits_apply]

/-- Predicate-generalized adjoint transport: uncomputes `p` after arbitrary changes outside `S`. -/
theorem transport_adjoint_within {S : ℕ → Prop} {p : NProg} {s t t' : Model.qs.Basis}
    (h : EncodeY.Runs Model.qs p s t)
    (hp : ∀ o ∈ p, sf_Cl o) (hw : Within S p)
    (agree : ∀ q, S q → RegEncoding.bit q t' = RegEncoding.bit q t) :
    EncodeY.Runs Model.qs (NProg.adj p) t' (sf_runB (NProg.adj p) t') ∧
      (∀ q, S q → RegEncoding.bit q (sf_runB (NProg.adj p) t') = RegEncoding.bit q s) ∧
      (∀ q, ¬ S q → RegEncoding.bit q (sf_runB (NProg.adj p) t') = RegEncoding.bit q t') := by
  have rev := EncodeY.inverse_runs Model.qs hp h
  have classicalAdj : ∀ o ∈ NProg.adj p, sf_Cl o := by
    intro u hu
    simp only [NProg.adj, List.mem_map, List.mem_reverse] at hu
    obtain ⟨o, ho, rfl⟩ := hu
    have cl := hp o ho
    cases o with
    | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact cl
    | _ => exact absurd cl id
  exact transport_within rev classicalAdj (within_adj hw) agree

/-- **Zero-`Low` Catalyst Preservation Theorem:** ANY pure classical sibling program `p` that is
    catalyst-disjoint (`CatDisjoint cat p`) automatically transports the full 33-qubit gradient
    catalyst superposition `Grad.gradState cat b ↦ Grad.gradState cat b'` as a `MeasuredAction`,
    with **0 `Low` proofs** required on siblings. -/
theorem catalyst_disjoint_gradState {p : NProg} {cat : Reg} {b b' : Model.qs.Basis}
    (hp : p.Pure) (hcl : ∀ o ∈ p, sf_Cl o) (hdisj : CatDisjoint cat p)
    (hrun : EncodeY.Runs Model.qs p b b') :
    GeneralLeaf.MeasuredAction p
      (Grad.gradState (qs := Model.qs) cat b)
      (Grad.gradState (qs := Model.qs) cat b') := by
  let c : ℕ → ℂ := fun k =>
    ((1 / Real.sqrt (2 ^ cat.width) : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ cat.width : ℝ) * Complex.I)
  change GeneralLeaf.MeasuredAction p
    (∑ k ∈ Finset.range (2 ^ cat.width), c k • Model.qs.ket (RegEncoding.writeNat cat k b))
    (∑ k ∈ Finset.range (2 ^ cat.width), c k • Model.qs.ket (RegEncoding.writeNat cat k b'))
  refine GeneralLeaf.measuredAction_linear (p := p) (n := 2 ^ cat.width)
    (Nat.two_pow_pos cat.width) c
    (fun k => Model.qs.ket (RegEncoding.writeNat cat k b))
    (fun k => Model.qs.ket (RegEncoding.writeNat cat k b')) ?_
  intro k _
  let sk := RegEncoding.writeNat cat k b
  have hagree : ∀ q, q ∉ cat.qubits → RegEncoding.bit q sk = RegEncoding.bit q b :=
    fun q hq => RegEncoding.bit_writeNat_out cat k b q hq
  obtain ⟨rk, hout, hcat⟩ := transport_within hrun hcl hdisj hagree
  have heq : sf_runB p sk = RegEncoding.writeNat cat k b' := by
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ cat.qubits
    · have hnn : ¬ (q ∉ cat.qubits) := not_not.mpr hq
      rw [hcat q hnn]
      exact RegEncoding.bit_writeNat_in cat k b b' q hq
    · rw [hout q hq, RegEncoding.bit_writeNat_out cat k b' q hq]
  rw [heq] at rk
  exact measuredAction_of_runs hp rk

/-! ## 1. Family 1: `MultiTargetCNOT(d)` Exact Log-Depth Tree (`2d - 1` CNOTs) -/

/-- One parallel stride layer pairing `lo[i]` onto `hi[i]`. -/
def cnotLayer : List ℕ → List ℕ → NProg
  | a :: lo, b :: hi => NOp.cx a b :: cnotLayer lo hi
  | _, _ => []

/-- Fuel-bounded helper computing the largest power of `2` strictly less than `n` (for `n ≥ 2`). -/
def largestPow2LtAux : ℕ → ℕ → ℕ → ℕ
  | 0, acc, _ => acc
  | fuel + 1, acc, n =>
      if 2 * acc < n then largestPow2LtAux fuel (2 * acc) n else acc

/-- Largest power of `2` strictly less than `n` (returns `1` for `n ≤ 2`). -/
def largestPow2Lt (n : ℕ) : ℕ := largestPow2LtAux n 1 n

/-- Fuel-bounded Qualtran log-depth `MultiTargetCNOT` binary tree (`2d - 1` CNOTs). -/
def multiTargetTreeAux (c : ℕ) : ℕ → List ℕ → NProg
  | 0, _ => []
  | _, [] => []
  | _, [t] => [NOp.cx c t]
  | fuel + 1, ts =>
      let h := largestPow2Lt ts.length
      let lo := ts.take h
      let hi := ts.drop h
      cnotLayer lo hi ++ multiTargetTreeAux c fuel lo ++ cnotLayer lo hi

/-- Exact Qualtran log-depth `MultiTargetCNOT(d)` circuit matching `AUDITED_DAG` verbatim
    across all 7 widths `d ∈ {1, 2, 3, 5, 7, 23, 26}`. -/
def multiTargetTree (c : ℕ) (ts : List ℕ) : NProg :=
  multiTargetTreeAux c ts.length ts

/-- Linear CNOT fanout `ts.map (NOp.cx c)` (semantically identical to `multiTargetTree`). -/
def multiTargetFanout (c : ℕ) (ts : List ℕ) : NProg :=
  ts.map fun t => NOp.cx c t

/-- Bit-function XOR broadcast of control `c` onto every target in `S`. -/
def flipSet (c : ℕ) (S : List ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  fun q => if q ∈ S then s q ^^ s c else s q

/-- Basis-level XOR broadcast of control `c` onto every target in `ts`. -/
def fanoutBasis (c : ℕ) (ts : List ℕ) (b : Model.qs.Basis) : Model.qs.Basis :=
  fun q => if q ∈ ts then RegEncoding.bit q b ^^ RegEncoding.bit c b else RegEncoding.bit q b

private theorem largestPow2LtAux_bounds (fuel acc n : ℕ)
    (hpos : 1 ≤ acc) (hlt : acc < n) (hfuel : n ≤ acc + fuel) :
    1 ≤ largestPow2LtAux fuel acc n ∧
    largestPow2LtAux fuel acc n < n ∧
    n ≤ 2 * largestPow2LtAux fuel acc n := by
  induction fuel generalizing acc with
  | zero => omega
  | succ fuel ih =>
    unfold largestPow2LtAux
    by_cases h : 2 * acc < n
    · simp only [h, ite_true]
      exact ih (2 * acc) (by omega) h (by omega)
    · simp only [h, ite_false]
      omega

theorem largestPow2Lt_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ largestPow2Lt n ∧ largestPow2Lt n < n ∧ n ≤ 2 * largestPow2Lt n :=
  largestPow2LtAux_bounds n 1 n (by omega) (by omega) (by omega)

private theorem not_mem_flatMap_of_within {S : ℕ → Prop} {p : NProg}
    (hw : Within S p) {q : ℕ} (hq : ¬ S q) : q ∉ p.flatMap NOp.qubits := by
  intro hm
  obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp hm
  exact hq (hw o ho q hqo)

private theorem cnotLayer_static (lo hi : List ℕ) (hle : hi.length ≤ lo.length)
    (hnd : (lo ++ hi).Nodup) :
    (cnotLayer lo hi).Pure ∧
    (∀ o ∈ cnotLayer lo hi, PosCl o) ∧
    Within (fun q => q ∈ lo ++ hi) (cnotLayer lo hi) ∧
    (cnotLayer lo hi).tcost = 0 ∧
    (cnotLayer lo hi).numMeas = 0 ∧
    (cnotLayer lo hi).length = hi.length := by
  induction hi generalizing lo with
  | nil =>
    cases lo <;> exact ⟨pure_nil, by simp [cnotLayer], within_nil _, rfl, rfl, rfl⟩
  | cons b hi' ih =>
    cases lo with
    | nil => simp at hle
    | cons a lo' =>
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨hndLo, hndHi, hdisj⟩ := hnd'
      rw [List.nodup_cons] at hndLo hndHi
      have hab : a ≠ b := hdisj a List.mem_cons_self b List.mem_cons_self
      have hndRest : (lo' ++ hi').Nodup :=
        List.nodup_append.mpr ⟨hndLo.2, hndHi.2, fun u hu v hv =>
          hdisj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem b hv)⟩
      obtain ⟨hp, hcl, hw, ht, hm, hl⟩ := ih lo' (by simpa using hle) hndRest
      refine ⟨pure_cons trivial hp, ?_, ?_, ?_, ?_, ?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact hab
        · exact hcl o hmem
      · refine within_cons ?_ (within_mono (fun q hq => ?_) hw)
        · intro q hq
          simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> simp
        · simp only [List.mem_append, List.mem_cons] at hq ⊢
          tauto
      · simp only [cnotLayer, NProg.tcost, List.map_cons, List.sum_cons, NOp.tcost, zero_add]
        exact ht
      · simp only [cnotLayer, NProg.numMeas, List.map_cons, List.sum_cons, NOp.numMeas, zero_add]
        exact hm
      · simp only [cnotLayer, List.length_cons, hl]

private theorem mem_cnotLayer_qubits_of_mem_hi (lo hi : List ℕ) (hle : hi.length ≤ lo.length)
    {q : ℕ} (hq : q ∈ hi) : q ∈ (cnotLayer lo hi).flatMap NOp.qubits := by
  induction hi generalizing lo with
  | nil => simp at hq
  | cons b hi' ih =>
    cases lo with
    | nil => simp at hle
    | cons a lo' =>
      simp only [cnotLayer, List.flatMap_cons, List.mem_append]
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact Or.inl (by simp [NOp.qubits])
      · exact Or.inr (ih lo' (by simpa using hle) hmem)

/-- Core log-depth conjugation lemma: sandwiching `flipSet c lo` between two copies of
    `cnotLayer lo hi` broadcasts `c` across the full concatenated list `lo ++ hi`. -/
private theorem cnotLayer_conjugate_runF (c : ℕ) (lo hi : List ℕ)
    (hle : hi.length ≤ lo.length) (hnd : (lo ++ hi).Nodup) (hc : c ∉ lo ++ hi) (s : ℕ → Bool) :
    sf_runF (cnotLayer lo hi) (flipSet c lo (sf_runF (cnotLayer lo hi) s)) =
      flipSet c (lo ++ hi) s := by
  induction hi generalizing lo s with
  | nil =>
    cases lo <;> simp [cnotLayer]
  | cons b hi' ih =>
    cases lo with
    | nil => simp at hle
    | cons a lo' =>
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨hndLo, hndHi, hdisj⟩ := hnd'
      rw [List.nodup_cons] at hndLo hndHi
      obtain ⟨haLo, hndLo'⟩ := hndLo
      obtain ⟨hbHi, hndHi'⟩ := hndHi
      have hab : a ≠ b := hdisj a List.mem_cons_self b List.mem_cons_self
      have haHi : a ∉ hi' := fun hm => hdisj a List.mem_cons_self a (List.mem_cons_of_mem b hm) rfl
      have hbLo : b ∉ lo' := fun hm => hdisj b (List.mem_cons_of_mem a hm) b List.mem_cons_self rfl
      have hndRest : (lo' ++ hi').Nodup :=
        List.nodup_append.mpr ⟨hndLo', hndHi', fun u hu v hv =>
          hdisj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem b hv)⟩
      have hle' : hi'.length ≤ lo'.length := by simpa using hle
      have hca : c ≠ a := fun e => hc (by simp [e])
      have hcb : c ≠ b := fun e => hc (by simp [e])
      have hcRest : c ∉ lo' ++ hi' := fun hm =>
        hc (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
      let p' := cnotLayer lo' hi'
      have hw' : Within (fun q => q ∈ lo' ++ hi') p' := (cnotLayer_static lo' hi' hle' hndRest).2.2.1
      have haOut : a ∉ p'.flatMap NOp.qubits :=
        not_mem_flatMap_of_within hw' (by simp [haLo, haHi])
      have hbOut : b ∉ p'.flatMap NOp.qubits :=
        not_mem_flatMap_of_within hw' (by simp [hbLo, hbHi])
      have hcOut : c ∉ p'.flatMap NOp.qubits :=
        not_mem_flatMap_of_within hw' hcRest
      let s₁ := sf_stepF (.cx a b) s
      let s₂ := sf_runF p' s₁
      let s₃ := flipSet c (a :: lo') s₂
      let s₄ := sf_stepF (.cx a b) s₃
      change sf_runF p' s₄ = flipSet c ((a :: lo') ++ (b :: hi')) s
      have hs₂a : s₂ a = s a := by
        rw [show s₂ a = s₁ a from sf_runF_of_not_mem p' s₁ a haOut]
        simp [s₁, Function.update_of_ne hab]
      have hs₂b : s₂ b = (s b ^^ s a) := by
        rw [show s₂ b = s₁ b from sf_runF_of_not_mem p' s₁ b hbOut]
        simp [s₁, Function.update_self]
      have hs₂c : s₂ c = s c := by
        rw [show s₂ c = s₁ c from sf_runF_of_not_mem p' s₁ c hcOut]
        simp [s₁, Function.update_of_ne hcb]
      have hsc' : sf_runF p' s c = s c := sf_runF_of_not_mem p' s c hcOut
      have hs₂_rest : ∀ q ∈ p'.flatMap NOp.qubits, s₂ q = sf_runF p' s q := by
        intro q hq
        refine sf_runF_congr p' s₁ s (fun r hr => ?_) q hq
        have hrb : r ≠ b := fun e => hbOut (e ▸ hr)
        simp [s₁, Function.update_of_ne hrb]
      have hs₄_eq : ∀ q ∈ p'.flatMap NOp.qubits, s₄ q = flipSet c lo' (sf_runF p' s) q := by
        intro q hq
        have hqb : q ≠ b := fun e => hbOut (e ▸ hq)
        have hqa : q ≠ a := fun e => haOut (e ▸ hq)
        change sf_stepF (.cx a b) s₃ q = _
        simp only [sf_stepF_cx, Function.update_of_ne hqb, s₃, flipSet, List.mem_cons, hqa,
          false_or, hs₂_rest q hq, hs₂c, hsc']
      funext q
      by_cases hqm : q ∈ p'.flatMap NOp.qubits
      · have hqRest : q ∈ lo' ++ hi' := by
          obtain ⟨o, ho, hqo⟩ := List.mem_flatMap.mp hqm
          exact hw' o ho q hqo
        have hqFull : q ∈ (a :: lo') ++ (b :: hi') := by
          simp only [List.mem_append, List.mem_cons] at hqRest ⊢; tauto
        rw [sf_runF_congr p' s₄ (flipSet c lo' (sf_runF p' s)) hs₄_eq q hqm]
        change sf_runF (cnotLayer lo' hi') (flipSet c lo' (sf_runF (cnotLayer lo' hi') s)) q = _
        rw [ih lo' hle' hndRest hcRest s]
        simp only [flipSet, hqRest, hqFull, ite_true]
      · rw [sf_runF_of_not_mem p' s₄ q hqm]
        by_cases hqb : q = b
        · subst q
          have hbNotLo : b ∉ a :: lo' := by simp [hab.symm, hbLo]
          have hs₃b : s₃ b = (s b ^^ s a) := by simp [s₃, flipSet, hbNotLo, hs₂b]
          have hs₃a : s₃ a = (s a ^^ s c) := by simp [s₃, flipSet, hs₂a, hs₂c]
          have hmemB : b ∈ (a :: lo') ++ (b :: hi') := by simp
          simp only [s₄, sf_stepF_cx, Function.update_self, hs₃b, hs₃a, flipSet, hmemB, ite_true]
          cases s b <;> cases s a <;> cases s c <;> rfl
        · by_cases hqa : q = a
          · subst q
            have hmemA : a ∈ (a :: lo') ++ (b :: hi') := by simp
            simp only [s₄, sf_stepF_cx, Function.update_of_ne hab, s₃, flipSet, List.mem_cons,
              true_or, ite_true, hs₂a, hs₂c, hmemA]
          · have hqNotHi : q ∉ hi' := fun hm =>
              hqm (mem_cnotLayer_qubits_of_mem_hi lo' hi' hle' hm)
            have hs₂q : s₂ q = s q := by
              rw [show s₂ q = s₁ q from sf_runF_of_not_mem p' s₁ q hqm]
              simp [s₁, Function.update_of_ne hqb]
            have hiff : (q ∈ (a :: lo') ++ (b :: hi')) ↔ q ∈ lo' := by
              simp [hqa, hqb, hqNotHi]
            simp only [s₄, sf_stepF_cx, Function.update_of_ne hqb, s₃, flipSet, List.mem_cons,
              hqa, false_or, hs₂q, hs₂c, hiff]

private theorem multiTargetTreeAux_spec (c : ℕ) (fuel : ℕ) (ts : List ℕ)
    (hfuel : ts.length ≤ fuel) (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) :
    let p := multiTargetTreeAux c fuel ts
    p.Pure ∧
    (∀ o ∈ p, PosCl o) ∧
    Within (fun q => q ∈ c :: ts) p ∧
    p.tcost = 0 ∧
    p.numMeas = 0 ∧
    p.length = 2 * ts.length - 1 ∧
    ∀ b : Model.qs.Basis, EncodeY.Runs Model.qs p b (fanoutBasis c ts b) := by
  induction fuel generalizing ts with
  | zero =>
    have h0 : ts.length = 0 := Nat.le_zero.mp hfuel
    exact absurd (List.eq_nil_of_length_eq_zero h0) hne
  | succ fuel ih =>
    cases ts with
    | nil => exact absurd rfl hne
    | cons t0 rest =>
      cases rest with
      | nil =>
        have hct : c ≠ t0 := fun e => hc (by simp [e])
        refine ⟨pure_cons trivial pure_nil, ?_, ?_, rfl, rfl, rfl, ?_⟩
        · intro o ho
          rw [List.mem_singleton.mp ho]
          exact hct
        · exact within_cons (by intro q hq; simp [NOp.qubits] at hq; rcases hq with rfl | rfl <;> simp)
            (within_nil _)
        · intro b
          have hcl : ∀ o ∈ [NOp.cx c t0], sf_Cl o := by
            intro o ho; rw [List.mem_singleton.mp ho]; exact hct
          obtain ⟨hk, hadj⟩ := sf_ket_and (qs := Model.qs) [NOp.cx c t0] hcl b (by simp)
          have hout : sf_runB [NOp.cx c t0] b = fanoutBasis c [t0] b := by
            apply RegEncoding.basis_ext
            intro q
            rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_apply]
            by_cases hq : q = t0
            · subst q; simp [fanoutBasis]
            · simp [fanoutBasis, hq]
          rw [hout] at hk
          exact ⟨hk, hadj, ⟨trivial, trivial⟩⟩
      | cons t1 rest' =>
        let ts := t0 :: t1 :: rest'
        have hlen2 : 2 ≤ ts.length := by simp [ts]
        obtain ⟨hpos, hlt, hhalf⟩ := largestPow2Lt_bounds ts.length hlen2
        let h := largestPow2Lt ts.length
        let lo := ts.take h
        let hi := ts.drop h
        have hsplit : lo ++ hi = ts := List.take_append_drop h ts
        have hloLen : lo.length = h := by simp [lo]; exact hlt.le
        have hhiLen : hi.length = ts.length - h := by simp [hi]
        have hloPos : 1 ≤ lo.length := by rw [hloLen]; exact hpos
        have hloLt : lo.length < ts.length := by rw [hloLen]; exact hlt
        have hsumLen : lo.length + hi.length = ts.length := by
          rw [← List.length_append, hsplit]
        have hle : hi.length ≤ lo.length := by omega
        have hndSplit : (lo ++ hi).Nodup := hsplit.symm ▸ hnd
        have hndLo : lo.Nodup := (List.nodup_append.mp hndSplit).1
        have hloNe : lo ≠ [] := by intro he; rw [he] at hloPos; simp at hloPos
        have hcSplit : c ∉ lo ++ hi := hsplit.symm ▸ hc
        have hcLo : c ∉ lo := fun hm => hcSplit (List.mem_append_left _ hm)
        have hloFuel : lo.length ≤ fuel := by
          have htsf : ts.length ≤ fuel + 1 := hfuel
          omega
        obtain ⟨hlP, hlCl, hlW, hlT, hlM, hlLen⟩ := cnotLayer_static lo hi hle hndSplit
        obtain ⟨hiP, hiCl, hiW, hiT, hiM, hiLen, hiRuns⟩ := ih lo hloFuel hloNe hndLo hcLo
        have hdef : multiTargetTreeAux c (fuel + 1) ts =
            cnotLayer lo hi ++ multiTargetTreeAux c fuel lo ++ cnotLayer lo hi := rfl
        dsimp only
        rw [hdef]
        refine ⟨pure_append (pure_append hlP hiP) hlP, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro o ho
          rcases List.mem_append.mp ho with ho1 | ho2
          · rcases List.mem_append.mp ho1 with h1 | h2
            · exact hlCl o h1
            · exact hiCl o h2
          · exact hlCl o ho2
        · have hlW' : Within (fun q => q ∈ c :: ts) (cnotLayer lo hi) :=
            within_mono (fun q hq => List.mem_cons_of_mem c (hsplit ▸ hq)) hlW
          have hiW' : Within (fun q => q ∈ c :: ts) (multiTargetTreeAux c fuel lo) :=
            within_mono (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem c (hsplit ▸ List.mem_append_left _ hmem)) hiW
          exact within_append (within_append hlW' hiW') hlW'
        · simp [NProg.tcost_append, hlT, hiT]
        · simp [NProg.numMeas_append, hlM, hiM]
        · simp only [List.length_append, hlLen, hiLen]
          change hi.length + (2 * lo.length - 1) + hi.length = 2 * ts.length - 1
          omega
        · intro b
          have clL : ∀ o ∈ cnotLayer lo hi, sf_Cl o := fun o ho => posCl_sfCl (hlCl o ho)
          have hcxLayer : ∀ o ∈ cnotLayer lo hi, ∃ u v, o = NOp.cx u v := by
            have aux : ∀ (l₁ l₂ : List ℕ) (o : NOp), o ∈ cnotLayer l₁ l₂ → ∃ u v, o = NOp.cx u v := by
              intro l₁
              induction l₁ with
              | nil => intro l₂ o ho; simp [cnotLayer] at ho
              | cons x xs ih₁ =>
                intro l₂ o ho
                cases l₂ with
                | nil => simp [cnotLayer] at ho
                | cons y ys =>
                  rcases List.mem_cons.mp ho with rfl | hmem
                  · exact ⟨x, y, rfl⟩
                  · exact ih₁ ys o hmem
            exact aux lo hi
          have runLayer (x : Model.qs.Basis) :
              EncodeY.Runs Model.qs (cnotLayer lo hi) x (sf_runB (cnotLayer lo hi) x) := by
            have hnoAdj : ∀ o ∈ cnotLayer lo hi, ∀ c₁ c₂ t v₁ v₂, o ≠ .andAdj c₁ c₂ t v₁ v₂ := by
              intro o ho _ _ _ _ _ e
              obtain ⟨_, _, hcx⟩ := hcxLayer o ho
              rw [hcx] at e; cases e
            have hnoAnd : ∀ o ∈ cnotLayer lo hi, ∀ a b t v w, o ≠ .and a b t v w := by
              intro o ho _ _ _ _ _ e
              obtain ⟨_, _, hcx⟩ := hcxLayer o ho
              rw [hcx] at e; cases e
            obtain ⟨hk, hadj⟩ := sf_ket_and (qs := Model.qs) (cnotLayer lo hi) clL x
              (sf_AndF_of_noAdj _ _ hnoAdj)
            have hcoh : Forward.CohOK (cnotLayer lo hi) (Model.qs.ket x) := by
              have aux : ∀ (p : NProg) (φ : Model.qs.State),
                  (∀ o ∈ p, ∀ a b t v w, o ≠ .and a b t v w) → Forward.CohOK p φ := by
                intro p; induction p with
                | nil => intro _ _; trivial
                | cons u us ihp =>
                  intro φ hu
                  refine ⟨?_, ihp _ (fun v hv => hu v (List.mem_cons_of_mem _ hv))⟩
                  cases u with
                  | and a b t v w => exact absurd rfl (hu _ List.mem_cons_self a b t v w)
                  | _ => trivial
              exact aux _ _ hnoAnd
            exact ⟨hk, hadj, hcoh⟩
          let b₁ := sf_runB (cnotLayer lo hi) b
          let b₂ := fanoutBasis c lo b₁
          have r1 := runLayer b
          have r2 := hiRuns b₁
          have r3 := runLayer b₂
          have hcomp := (r1.append r2).append r3
          have hb₃ : sf_runB (cnotLayer lo hi) b₂ = fanoutBasis c ts b := by
            apply RegEncoding.basis_ext
            intro q
            have hbits2 : sf_bits b₂ = flipSet c lo (sf_runF (cnotLayer lo hi) (sf_bits b)) := by
              funext r
              change RegEncoding.bit r b₂ = _
              simp [b₂, b₁, fanoutBasis, flipSet, sf_bit_runB]
            have hconj := congrFun (cnotLayer_conjugate_runF c lo hi hle hndSplit hcSplit (sf_bits b)) q
            rw [hsplit] at hconj
            change RegEncoding.bit q (sf_runB (cnotLayer lo hi) b₂) = _
            rw [sf_bit_runB, hbits2, hconj]
            rfl
          rw [hb₃] at hcomp
          exact hcomp

/-- **Family 1 Main Theorem (`MultiTargetCNOT(d)`):** Exact log-depth tree (`2d - 1` CNOTs,
    0 T, 0 M) computes exact XOR broadcast onto `ts` and preserves all wires outside `ts`. -/
theorem multiTargetTree_spec (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) :
    let p := multiTargetTree c ts
    p.Pure ∧
    (∀ o ∈ p, PosCl o) ∧
    Within (fun q => q ∈ c :: ts) p ∧
    p.tcost = 0 ∧
    p.numMeas = 0 ∧
    p.length = 2 * ts.length - 1 ∧
    ∀ b : Model.qs.Basis, EncodeY.Runs Model.qs p b (fanoutBasis c ts b) :=
  multiTargetTreeAux_spec c ts.length ts le_rfl hne hnd hc

theorem fanoutBasis_involutive (c : ℕ) (ts : List ℕ) (hc : c ∉ ts) (b : Model.qs.Basis) :
    fanoutBasis c ts (fanoutBasis c ts b) = b := by
  apply RegEncoding.basis_ext
  intro q
  change (if q ∈ ts then RegEncoding.bit q (fanoutBasis c ts b) ^^ RegEncoding.bit c (fanoutBasis c ts b)
    else RegEncoding.bit q (fanoutBasis c ts b)) = RegEncoding.bit q b
  have hcb : RegEncoding.bit c (fanoutBasis c ts b) = RegEncoding.bit c b := by
    change (if c ∈ ts then _ else _) = _; simp only [hc, ite_false]
  by_cases hq : q ∈ ts
  · simp only [hq, ite_true, hcb]
    change ((if q ∈ ts then RegEncoding.bit q b ^^ RegEncoding.bit c b else RegEncoding.bit q b) ^^
      RegEncoding.bit c b) = RegEncoding.bit q b
    simp only [hq, ite_true]
    cases RegEncoding.bit q b <;> cases RegEncoding.bit c b <;> rfl
  · simp only [hq, ite_false]
    change (if q ∈ ts then _ else RegEncoding.bit q b) = RegEncoding.bit q b
    simp only [hq, ite_false]

/-- **Family 1 Clean-Return / Self-Inverse (`SignExtend ++ SignTruncate`):**
    Two invocations of `multiTargetTree c ts` cancel identically on every basis state,
    restoring clean targets (`CleanOn ts b`) and preserving every wire outside `ts`. -/
theorem multiTargetTree_self_inverse (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (multiTargetTree c ts ++ multiTargetTree c ts) b b := by
  have hruns := (multiTargetTree_spec c ts hne hnd hc).2.2.2.2.2.2
  have h1 := hruns b
  have h2 := hruns (fanoutBasis c ts b)
  rw [fanoutBasis_involutive c ts hc b] at h2
  exact h1.append h2

theorem multiTargetTree_self_inverse_runB (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) (b : Model.qs.Basis) :
    sf_runB (multiTargetTree c ts ++ multiTargetTree c ts) b = b := by
  have hspec := multiTargetTree_spec c ts hne hnd hc
  have hcl : ∀ o ∈ multiTargetTree c ts ++ multiTargetTree c ts, sf_Cl o := by
    intro o ho
    rcases List.mem_append.mp ho with h | h <;> exact posCl_sfCl (hspec.2.1 o h)
  have hrun := multiTargetTree_self_inverse c ts hne hnd hc b
  exact Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) _ hcl b).symm.trans hrun.ket)

/-- Exact equivalence between linear `multiTargetFanout` (`d` CNOTs) and log-depth
    `multiTargetTree` (`2d - 1` CNOTs) on every basis state. -/
theorem multiTargetFanout_runs (c : ℕ) (ts : List ℕ) (hnd : ts.Nodup) (hc : c ∉ ts)
    (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (multiTargetFanout c ts) b (fanoutBasis c ts b) := by
  induction ts generalizing b with
  | nil =>
    have hb : fanoutBasis c [] b = b := by
      apply RegEncoding.basis_ext; intro q; simp [fanoutBasis]
    rw [hb]
    exact ⟨LowerGateClass.evalL_id _, trivial, trivial⟩
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    have hct : c ≠ t := fun e => hc (by simp [e])
    have hc' : c ∉ ts := fun hm => hc (List.mem_cons_of_mem t hm)
    have hcl1 : ∀ o ∈ [NOp.cx c t], sf_Cl o := by
      intro o ho; rw [List.mem_singleton.mp ho]; exact hct
    obtain ⟨hk1, ha1⟩ := sf_ket_and (qs := Model.qs) [NOp.cx c t] hcl1 b (by simp)
    have r1 : EncodeY.Runs Model.qs [NOp.cx c t] b (sf_runB [NOp.cx c t] b) :=
      ⟨hk1, ha1, ⟨trivial, trivial⟩⟩
    have r2 := ih hnd.2 hc' (sf_runB [NOp.cx c t] b)
    have hjoin := r1.append r2
    have heq : fanoutBasis c ts (sf_runB [NOp.cx c t] b) = fanoutBasis c (t :: ts) b := by
      apply RegEncoding.basis_ext
      intro q
      have hcstep : RegEncoding.bit c (sf_runB [NOp.cx c t] b) = RegEncoding.bit c b := by
        rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_of_ne hct]; rfl
      change (if q ∈ ts then RegEncoding.bit q (sf_runB [NOp.cx c t] b) ^^
          RegEncoding.bit c (sf_runB [NOp.cx c t] b)
        else RegEncoding.bit q (sf_runB [NOp.cx c t] b)) =
        if q ∈ t :: ts then RegEncoding.bit q b ^^ RegEncoding.bit c b else RegEncoding.bit q b
      rw [hcstep, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_apply]
      by_cases hqt : q = t
      · subst q; simp [hnd.1]
      · simp [hqt]
    rw [heq] at hjoin
    exact hjoin

theorem multiTargetTree_eq_fanout (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) (b : Model.qs.Basis) :
    LowerGateClass.evalL (qs := Model.qs) (multiTargetTree c ts).coh (Model.qs.ket b) =
      LowerGateClass.evalL (qs := Model.qs) (multiTargetFanout c ts).coh (Model.qs.ket b) :=
  ((multiTargetTree_spec c ts hne hnd hc).2.2.2.2.2.2 b).ket.trans
    (multiTargetFanout_runs c ts hnd hc b).ket.symm

/-! ## 2. Family 2: `BitwiseNot(w)` & Two's-Complement Subtraction Arithmetic -/

/-- `BitwiseNot(w)`: applies `NOp.x` to every wire in `qs`. -/
def bitwiseNotProg (qs : List ℕ) : NProg :=
  qs.map NOp.x

/-- Basis-level bitwise complement on `qs`. -/
def bitwiseNotBasis (qs : List ℕ) (b : Model.qs.Basis) : Model.qs.Basis :=
  fun q => if q ∈ qs then !RegEncoding.bit q b else RegEncoding.bit q b

/-- `ComplementSub(w) = BitwiseNot(b) ; Add(a, b, c) ; BitwiseNot(b)`. -/
def complementSubProg (a b c : List ℕ) : NProg :=
  bitwiseNotProg b ++ addN a b c ++ bitwiseNotProg b

theorem bitwiseNot_spec (qs : List ℕ) (hnd : qs.Nodup) :
    let p := bitwiseNotProg qs
    p.Pure ∧
    (∀ o ∈ p, PosCl o) ∧
    Within (fun q => q ∈ qs) p ∧
    p.tcost = 0 ∧
    p.numMeas = 0 ∧
    ∀ b : Model.qs.Basis, EncodeY.Runs Model.qs p b (bitwiseNotBasis qs b) := by
  induction qs with
  | nil =>
    refine ⟨pure_nil, by simp [bitwiseNotProg], within_nil _, rfl, rfl, fun b => ?_⟩
    have hb : bitwiseNotBasis [] b = b := by
      apply RegEncoding.basis_ext; intro q; simp [bitwiseNotBasis]
    rw [hb]
    exact ⟨LowerGateClass.evalL_id _, trivial, trivial⟩
  | cons q0 qs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hp, hcl, hw, ht, hm, hruns⟩ := ih hnd.2
    refine ⟨pure_cons trivial hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hmem
      · trivial
      · exact hcl o hmem
    · refine within_cons ?_ (within_mono (fun q hq => List.mem_cons_of_mem q0 hq) hw)
      intro q hq; simp [NOp.qubits] at hq; subst q; exact List.mem_cons_self
    · simp only [bitwiseNotProg, List.map_cons, NProg.tcost, List.sum_cons, NOp.tcost, zero_add]
      exact ht
    · simp only [bitwiseNotProg, List.map_cons, NProg.numMeas, List.sum_cons, NOp.numMeas, zero_add]
      exact hm
    · intro b
      have hcl1 : ∀ o ∈ [NOp.x q0], sf_Cl o := by simp [sf_Cl]
      obtain ⟨hk1, ha1⟩ := sf_ket_and (qs := Model.qs) [NOp.x q0] hcl1 b (by simp)
      have r1 : EncodeY.Runs Model.qs [NOp.x q0] b (sf_runB [NOp.x q0] b) :=
        ⟨hk1, ha1, ⟨trivial, trivial⟩⟩
      have r2 := hruns (sf_runB [NOp.x q0] b)
      have hjoin := r1.append r2
      have heq : bitwiseNotBasis qs (sf_runB [NOp.x q0] b) = bitwiseNotBasis (q0 :: qs) b := by
        apply RegEncoding.basis_ext
        intro q
        change (if q ∈ qs then !RegEncoding.bit q (sf_runB [NOp.x q0] b)
          else RegEncoding.bit q (sf_runB [NOp.x q0] b)) =
          if q ∈ q0 :: qs then !RegEncoding.bit q b else RegEncoding.bit q b
        rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_x, Function.update_apply]
        by_cases hq : q = q0
        · subst q; simp [hnd.1]
        · simp [hq]
      rw [heq] at hjoin
      exact hjoin

theorem bitwiseNot_involutive (qs : List ℕ) (hnd : qs.Nodup) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (bitwiseNotProg qs ++ bitwiseNotProg qs) b b := by
  have hruns := (bitwiseNot_spec qs hnd).2.2.2.2.2
  have h1 := hruns b
  have h2 := hruns (bitwiseNotBasis qs b)
  have hback : bitwiseNotBasis qs (bitwiseNotBasis qs b) = b := by
    apply RegEncoding.basis_ext
    intro q
    change (if q ∈ qs then !(if q ∈ qs then !RegEncoding.bit q b else RegEncoding.bit q b)
      else (if q ∈ qs then !RegEncoding.bit q b else RegEncoding.bit q b)) = RegEncoding.bit q b
    by_cases hq : q ∈ qs <;> simp [hq]
  rw [hback] at h2
  exact h1.append h2

theorem testBit_complement (w x i : ℕ) (hx : x < 2 ^ w) (hi : i < w) :
    (2 ^ w - 1 - x).testBit i = !(x.testBit i) := by
  induction w generalizing x i with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ w ih =>
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hmod : (2 ^ (w + 1) - 1 - x) % 2 = 1 - x % 2 := by omega
      rw [hmod]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (w + 1) - 1 - x) / 2 = 2 ^ w - 1 - x / 2 := by omega
      rw [hdiv]
      exact ih (x / 2) i (by omega) (Nat.lt_of_succ_lt_succ hi)

/-- Register-level action of `BitwiseNot(w)`: writes `(2^w - 1) - toNat r b` into `r`. -/
theorem bitwiseNot_reg_runs (r : Reg) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (bitwiseNotProg r.qubits) b
      (RegEncoding.writeNat r (2 ^ r.width - 1 - RegEncoding.toNat r b) b) := by
  have hrun := (bitwiseNot_spec r.qubits r.nodup).2.2.2.2.2 b
  have hlt : RegEncoding.toNat r b < 2 ^ r.width := sf_toNat_lt r b
  have hclt : 2 ^ r.width - 1 - RegEncoding.toNat r b < 2 ^ r.width := by
    have := Nat.two_pow_pos r.width; omega
  have heq : bitwiseNotBasis r.qubits b =
      RegEncoding.writeNat r (2 ^ r.width - 1 - RegEncoding.toNat r b) b := by
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ r.qubits
    · have hi : r.qubits.idxOf q < r.width := List.idxOf_lt_length_of_mem hq
      have hgq : gq r.qubits (r.qubits.idxOf q) = q := sf_gq_idxOf r.qubits q hq
      change (if q ∈ r.qubits then !RegEncoding.bit q b else RegEncoding.bit q b) = _
      simp only [hq, ite_true]
      rw [← hgq, sf_bit_gq_toNat r b _ hi,
        sf_bit_gq_writeNat r _ b _ hi hclt, testBit_complement r.width _ _ hlt hi]
    · change (if q ∈ r.qubits then !RegEncoding.bit q b else RegEncoding.bit q b) = _
      simp only [hq, ite_false]
      rw [RegEncoding.bit_writeNat_out r _ b q hq]
  rw [heq] at hrun
  exact hrun

/-- Exact two's-complement modular subtraction identity in `ℕ` (no underflow for `x, y < 2^w`). -/
theorem complementSub_arith (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    2 ^ w - 1 - ((x + (2 ^ w - 1 - y)) % 2 ^ w) = (2 ^ w + y - x) % 2 ^ w := by
  by_cases hxy : x ≤ y
  · have hlt1 : x + (2 ^ w - 1 - y) < 2 ^ w := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hsplit : 2 ^ w + y - x = 2 ^ w + (y - x) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hsplit : x + (2 ^ w - 1 - y) = 2 ^ w + (x - y - 1) := by omega
    rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## 3. Family 3: Deferred `Add(w)`, `ComplementSub(w)`, & `ScaledAdd(w, k)` Wrapper -/

private theorem sf_add_P_posCl (A B C : ℕ → ℕ) (m : ℕ)
    (hcl : ∀ o ∈ sf_add_P A B C m, sf_Cl o) :
    ∀ o ∈ sf_add_P A B C m, PosCl o := by
  intro o ho
  have hc := hcl o ho
  simp only [sf_add_P, sf_add_fwd, sf_add_bwd, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, or_assoc] at ho
  rcases ho with rfl | ⟨_, _, rfl | rfl | rfl | rfl⟩ | rfl | rfl |
      ⟨_, _, rfl | rfl | rfl | rfl⟩ | rfl | rfl <;> exact hc

theorem addN_posCl (a b c : Reg) (h : EncodeY.Layout a b c) :
    ∀ o ∈ addN a.qubits b.qubits c.qubits, PosCl o := by
  have hnd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨hna, hnb, hdab⟩, hnc, hdabc⟩ := hnd
  have hwa : a.qubits.length = b.qubits.length := h.equalWidth
  have hwb : 1 ≤ b.qubits.length := h.positive
  have hwc : c.qubits.length + 1 = b.qubits.length := h.carries
  rcases Nat.lt_or_ge b.qubits.length 2 with hw | hw
  · have hw1 : b.qubits.length = 1 := by omega
    have he : addN a.qubits b.qubits c.qubits = [NOp.cx (gq a.qubits 0) (gq b.qubits 0)] := by
      simp [addN, hw1]
    rw [he]
    intro o ho
    rw [List.mem_singleton.mp ho]
    exact hdab _ (sf_gq_mem a.qubits 0 (by omega)) _ (sf_gq_mem b.qubits 0 (by omega))
  · obtain ⟨m, hm⟩ : ∃ m, b.qubits.length = m + 2 := ⟨b.qubits.length - 2, by omega⟩
    let F := (a.qubits ++ b.qubits ++ c.qubits).sum + 1
    have hFa : ∀ q ∈ a.qubits, q < F := fun q hq =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
    have hFb : ∀ q ∈ b.qubits, q < F := fun q hq =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
    have hFc : ∀ q ∈ c.qubits, q < F := fun q hq =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (by simp [hq]))
    have hdac : ∀ u ∈ a.qubits, ∀ v ∈ c.qubits, u ≠ v :=
      fun u hu v hv => hdabc u (List.mem_append_left _ hu) v hv
    have hdbc : ∀ u ∈ b.qubits, ∀ v ∈ c.qubits, u ≠ v :=
      fun u hu v hv => hdabc u (List.mem_append_right _ hu) v hv
    rw [sf_add_addN_eq a.qubits b.qubits c.qubits m F (by omega) hm (by omega)]
    exact sf_add_P_posCl _ _ _ m
      (sf_add_Cl (sf_add_ext_inj a.qubits hna F 0 hFa)
        (sf_add_ext_inj b.qubits hnb F 1 hFb)
        (sf_add_ext_inj c.qubits hnc F 2 hFc)
        (sf_add_ext_ne a.qubits b.qubits F 0 1 (by decide) (by decide) (by decide) hFa hFb hdab)
        (sf_add_ext_ne a.qubits c.qubits F 0 2 (by decide) (by decide) (by decide) hFa hFc hdac)
        (sf_add_ext_ne b.qubits c.qubits F 1 2 (by decide) (by decide) (by decide) hFb hFc hdbc) m)

theorem addN_counts (a b c : Reg) :
    (addN a.qubits b.qubits c.qubits).tcost = 4 * (b.width - 1) ∧
    (addN a.qubits b.qubits c.qubits).numMeas = b.width - 1 := by
  refine ⟨tcost_addN a.qubits b.qubits c.qubits, ?_⟩
  change cnt NOp.numMeas (addN a.qubits b.qubits c.qubits) = b.qubits.length - 1
  rw [cnt_addN NOp.numMeas 0 1 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)]
  simp

theorem addN_within (a b c : Reg) (h : EncodeY.Layout a b c) :
    Within (fun q => q ∈ a.qubits ++ b.qubits ++ c.qubits) (addN a.qubits b.qubits c.qubits) := by
  have hwa : a.qubits.length = b.qubits.length := h.equalWidth
  have hwc : c.qubits.length + 1 = b.qubits.length := h.carries
  exact within_addN a.qubits b.qubits c.qubits
    (by omega)
    (by omega)
    (fun q hq => by simp [hq]) (fun q hq => by simp [hq]) (fun q hq => by simp [hq])

/-- **Family 3 Main Theorem (`Add(w)`):** Measured ripple-carry adder computes `(a + b) mod 2^w`,
    cleanly resets all `w - 1` carry ancillas to `|0⟩`, and preserves every wire outside `b`. -/
theorem addN_runs_clean (a b c : Reg) (h : EncodeY.Layout a b c)
    (x : Model.qs.Basis) (hc : CleanOn c.qubits x) :
    let out := RegEncoding.writeNat b ((RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ b.width) x
    EncodeY.Runs Model.qs (addN a.qubits b.qubits c.qubits) x out ∧
    CleanOn c.qubits out ∧
    FramePreserves (fun q => q ∉ b.qubits) x out := by
  intro out
  have hc0 : RegEncoding.toNat c x = 0 := (sf_toNat_eq_zero_iff c x).mpr hc
  obtain ⟨hket, hadj⟩ := sf_AddKet Model.qs a b c h.equalWidth h.positive h.carries h.distinct x hc0
  have hcoh := Forward.coh_addN (qs := Model.qs) a b c h.equalWidth h.positive h.carries h.distinct x hc0
  have hnd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨_, _, hdabc⟩ := hnd
  have hframe : FramePreserves (fun q => q ∉ b.qubits) x out :=
    fun q hq => RegEncoding.bit_writeNat_out b _ x q hq
  refine ⟨⟨hket, hadj, hcoh⟩, ?_, hframe⟩
  intro q hq
  have hqb : q ∉ b.qubits := fun hmb => hdabc q (List.mem_append_right _ hmb) q hq rfl
  exact (hframe q hqb).trans (hc q hq)

/-- **Families 2 & 3 Combined (`ComplementSub(w)`):** `BitwiseNot(b) ; Add(a, b, c) ; BitwiseNot(b)`
    computes exact modular subtraction `(2^w + b - a) mod 2^w`, cleanly resets all `w - 1` carries,
    has exact cost `(4*(w-1), w-1)`, and preserves every wire outside `b`. -/
theorem complementSub_spec (a b c : Reg) (h : EncodeY.Layout a b c) :
    let p := complementSubProg a.qubits b.qubits c.qubits
    p.Pure ∧
    (∀ o ∈ p, PosCl o) ∧
    Within (fun q => q ∈ a.qubits ++ b.qubits ++ c.qubits) p ∧
    p.tcost = 4 * (b.width - 1) ∧
    p.numMeas = b.width - 1 ∧
    ∀ x : Model.qs.Basis, CleanOn c.qubits x →
      let out := RegEncoding.writeNat b
        ((2 ^ b.width + RegEncoding.toNat b x - RegEncoding.toNat a x) % 2 ^ b.width) x
      EncodeY.Runs Model.qs p x out ∧
      CleanOn c.qubits out ∧
      FramePreserves (fun q => q ∉ b.qubits) x out := by
  obtain ⟨bnP, bnCl, bnW, bnT, bnM, _⟩ := bitwiseNot_spec b.qubits b.nodup
  obtain ⟨addT, addM⟩ := addN_counts a b c
  have addCl := addN_posCl a b c h
  have addW := addN_within a b c h
  have bnW' : Within (fun q => q ∈ a.qubits ++ b.qubits ++ c.qubits) (bitwiseNotProg b.qubits) :=
    within_mono (fun q hq => by simp [hq]) bnW
  refine ⟨pure_append (pure_append bnP (pure_addN _ _ _)) bnP, ?_,
    within_append (within_append bnW' addW) bnW', ?_, ?_, ?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with h1 | h2
    · rcases List.mem_append.mp h1 with h11 | h12
      · exact bnCl o h11
      · exact addCl o h12
    · exact bnCl o h2
  · simp [complementSubProg, NProg.tcost_append, bnT, addT]
  · simp [complementSubProg, NProg.numMeas_append, bnM, addM]
  · intro x hc
    have hnd := h.distinct
    rw [List.nodup_append, List.nodup_append] at hnd
    obtain ⟨⟨_, _, hdab⟩, _, hdabc⟩ := hnd
    let v1 := 2 ^ b.width - 1 - RegEncoding.toNat b x
    let x1 := RegEncoding.writeNat b v1 x
    have hv1lt : v1 < 2 ^ b.width := by have := Nat.two_pow_pos b.width; omega
    have r1 : EncodeY.Runs Model.qs (bitwiseNotProg b.qubits) x x1 := bitwiseNot_reg_runs b x
    have hc1 : CleanOn c.qubits x1 := by
      intro q hq
      have hqb : q ∉ b.qubits := fun hmb => hdabc q (List.mem_append_right _ hmb) q hq rfl
      exact (RegEncoding.bit_writeNat_out b v1 x q hqb).trans (hc q hq)
    have ha1 : RegEncoding.toNat a x1 = RegEncoding.toNat a x :=
      sf_toNat_writeNat_disj a b v1 x (fun q hqa hqb => hdab q hqa q hqb rfl)
    have hb1 : RegEncoding.toNat b x1 = v1 := sf_toNat_writeNat b v1 x hv1lt
    obtain ⟨r2, hc2, _⟩ := addN_runs_clean a b c h x1 hc1
    let v2 := (RegEncoding.toNat a x + v1) % 2 ^ b.width
    have hv2eq : (RegEncoding.toNat a x1 + RegEncoding.toNat b x1) % 2 ^ b.width = v2 := by
      rw [ha1, hb1]
    rw [hv2eq] at r2 hc2
    let x2 := RegEncoding.writeNat b v2 x1
    have hv2lt : v2 < 2 ^ b.width := Nat.mod_lt _ (Nat.two_pow_pos b.width)
    have hb2 : RegEncoding.toNat b x2 = v2 := sf_toNat_writeNat b v2 x1 hv2lt
    have r3 := bitwiseNot_reg_runs b x2
    rw [hb2] at r3
    have hcomp := (r1.append r2).append r3
    have harith : 2 ^ b.width - 1 - v2 =
        (2 ^ b.width + RegEncoding.toNat b x - RegEncoding.toNat a x) % 2 ^ b.width := by
      have haLt : RegEncoding.toNat a x < 2 ^ b.width := by
        rw [← h.equalWidth]; exact sf_toNat_lt a x
      exact complementSub_arith b.width (RegEncoding.toNat a x) (RegEncoding.toNat b x)
        haLt (sf_toNat_lt b x)
    have houtEq : RegEncoding.writeNat b (2 ^ b.width - 1 - v2) x2 =
        RegEncoding.writeNat b
          ((2 ^ b.width + RegEncoding.toNat b x - RegEncoding.toNat a x) % 2 ^ b.width) x := by
      rw [harith]
      apply RegEncoding.basis_ext
      intro q
      by_cases hq : q ∈ b.qubits
      · exact RegEncoding.bit_writeNat_in b _ x2 x q hq
      · rw [RegEncoding.bit_writeNat_out b _ x2 q hq,
          RegEncoding.bit_writeNat_out b _ x1 q hq,
          RegEncoding.bit_writeNat_out b _ x q hq,
          RegEncoding.bit_writeNat_out b _ x q hq]
    rw [houtEq] at hcomp
    let out := RegEncoding.writeNat b
      ((2 ^ b.width + RegEncoding.toNat b x - RegEncoding.toNat a x) % 2 ^ b.width) x
    have hframe : FramePreserves (fun q => q ∉ b.qubits) x out :=
      fun q hq => RegEncoding.bit_writeNat_out b _ x q hq
    refine ⟨hcomp, ?_, hframe⟩
    intro q hq
    have hqb : q ∉ b.qubits := fun hmb => hdabc q (List.mem_append_right _ hmb) q hq rfl
    exact (hframe q hqb).trans (hc q hq)

/-- **`ScaledAdd(w, k)` Shift-Zero Clean Return:** Both `Add(w)` and `ComplementSub(w)` leave
    every bit of the source operand `a` untouched, so any `k` freshly allocated clean LSB
    shift-padding wires (`a.qubits.take k`) AND all `w - 1` carry wires return cleanly to `|0⟩`. -/
theorem scaledAdd_shiftZero_clean_return (a b c : Reg) (k : ℕ) (isSub : Bool)
    (h : EncodeY.Layout a b c) (x : Model.qs.Basis)
    (hc : CleanOn c.qubits x) (hpad : CleanOn (a.qubits.take k) x) :
    let prog := if isSub then complementSubProg a.qubits b.qubits c.qubits
                else addN a.qubits b.qubits c.qubits
    ∃ out : Model.qs.Basis,
      EncodeY.Runs Model.qs prog x out ∧
      CleanOn c.qubits out ∧
      CleanOn (a.qubits.take k) out ∧
      FramePreserves (fun q => q ∉ b.qubits) x out := by
  have hnd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨_, _, hdab⟩, _, _⟩ := hnd
  have preservePad : ∀ out : Model.qs.Basis, FramePreserves (fun q => q ∉ b.qubits) x out →
      CleanOn (a.qubits.take k) out := by
    intro out hf q hq
    have hqa : q ∈ a.qubits := List.mem_of_mem_take hq
    have hqb : q ∉ b.qubits := fun hmb => hdab q hqa q hmb rfl
    exact (hf q hqb).trans (hpad q hq)
  cases isSub with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨r, hc', hf⟩ := addN_runs_clean a b c h x hc
    exact ⟨_, r, hc', preservePad _ hf, hf⟩
  | true =>
    simp only [ite_true]
    obtain ⟨r, hc', hf⟩ := (complementSub_spec a b c h).2.2.2.2.2 x hc
    exact ⟨_, r, hc', preservePad _ hf, hf⟩

/-- Algebraic clean-return cancellation of `Add(w) ; ComplementSub(w)`. -/
theorem addN_complementSub_cancel (a b c : Reg) (h : EncodeY.Layout a b c)
    (x : Model.qs.Basis) (hc : CleanOn c.qubits x) :
    EncodeY.Runs Model.qs (addN a.qubits b.qubits c.qubits ++ complementSubProg a.qubits b.qubits c.qubits) x x := by
  have hnd := h.distinct
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨_, _, hdab⟩, _, _⟩ := hnd
  obtain ⟨r1, hc1, _⟩ := addN_runs_clean a b c h x hc
  let v1 := (RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ b.width
  let x1 := RegEncoding.writeNat b v1 x
  have hv1lt : v1 < 2 ^ b.width := Nat.mod_lt _ (Nat.two_pow_pos b.width)
  obtain ⟨r2, _, _⟩ := (complementSub_spec a b c h).2.2.2.2.2 x1 hc1
  have ha1 : RegEncoding.toNat a x1 = RegEncoding.toNat a x :=
    sf_toNat_writeNat_disj a b v1 x (fun q hqa hqb => hdab q hqa q hqb rfl)
  have hb1 : RegEncoding.toNat b x1 = v1 := sf_toNat_writeNat b v1 x hv1lt
  have haLt : RegEncoding.toNat a x < 2 ^ b.width := by
    rw [← h.equalWidth]; exact sf_toNat_lt a x
  have hbLt : RegEncoding.toNat b x < 2 ^ b.width := sf_toNat_lt b x
  have harith : (2 ^ b.width + RegEncoding.toNat b x1 - RegEncoding.toNat a x1) % 2 ^ b.width =
      RegEncoding.toNat b x := by
    rw [ha1, hb1]
    by_cases hsum : RegEncoding.toNat a x + RegEncoding.toNat b x < 2 ^ b.width
    · have hv : v1 = RegEncoding.toNat a x + RegEncoding.toNat b x := Nat.mod_eq_of_lt hsum
      rw [hv, show 2 ^ b.width + (RegEncoding.toNat a x + RegEncoding.toNat b x) - RegEncoding.toNat a x =
        2 ^ b.width + RegEncoding.toNat b x by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hbLt]
    · have hsp : RegEncoding.toNat a x + RegEncoding.toNat b x =
        2 ^ b.width + (RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width) := by omega
      have hv : v1 = RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width := by
        calc v1
            = (2 ^ b.width + (RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width)) % 2 ^ b.width :=
                congrArg (· % 2 ^ b.width) hsp
          _ = (RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width) % 2 ^ b.width :=
                Nat.add_mod_left _ _
          _ = RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width :=
                Nat.mod_eq_of_lt (by omega)
      rw [hv, show 2 ^ b.width + (RegEncoding.toNat a x + RegEncoding.toNat b x - 2 ^ b.width) -
        RegEncoding.toNat a x = RegEncoding.toNat b x by omega, Nat.mod_eq_of_lt hbLt]
  have hout : RegEncoding.writeNat b
      ((2 ^ b.width + RegEncoding.toNat b x1 - RegEncoding.toNat a x1) % 2 ^ b.width) x1 = x := by
    rw [harith]
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ b.qubits
    · rw [RegEncoding.bit_writeNat_in b (RegEncoding.toNat b x) x1 x q hq,
        RegEncoding.writeNat_toNat]
    · rw [RegEncoding.bit_writeNat_out b _ x1 q hq, RegEncoding.bit_writeNat_out b _ x q hq]
  rw [hout] at r2
  exact r1.append r2

/-- Exact `(T, M)` instantiation at all 4 archive `Add`/`ScaledAdd` widths `w ∈ {77, 89, 287, 327}`. -/
theorem addN_archive_widths :
    (4 * (77 - 1) = 304 ∧ 77 - 1 = 76) ∧
    (4 * (89 - 1) = 352 ∧ 89 - 1 = 88) ∧
    (4 * (287 - 1) = 1144 ∧ 287 - 1 = 286) ∧
    (4 * (327 - 1) = 1304 ∧ 327 - 1 = 326) := by
  decide

/-! ## 4. Family 4: `(KaratsubaProduct(w), Adj(KaratsubaProduct(w)))` Forward/Adjoint Pair -/

/-- Generalized forward-only cost duality: any `FwdCl` circuit (`x`, `cx`, forward `and` of
    arbitrary control polarity) has `0` forward measurements, `0` adjoint T-gates, and
    `T_fwd = 4 * M_adj` (matching `w = 89`: `50384 = 4 * 12596` and `w = 327`: `652048 = 4 * 163012`). -/
theorem forward_only_adj_counts_cl (p : NProg) (hfwd : ∀ o ∈ p, FwdCl o) :
    p.numMeas = 0 ∧
    (NProg.adj p).tcost = 0 ∧
    p.tcost = 4 * (NProg.adj p).numMeas := by
  have hrot : cnt NOp.rotT p = 0 := by
    induction p with
    | nil => rfl
    | cons o p ih =>
      have ho := hfwd o List.mem_cons_self
      have h0 : o.rotT = 0 := by
        cases o with
        | x _ | cx _ _ | and _ _ _ _ _ => rfl
        | _ => exact False.elim ho
      rw [cnt_cons, h0, zero_add]
      exact ih (fun u hu => hfwd u (List.mem_cons_of_mem _ hu))
  have hnAdj : cnt NOp.nAdj p = 0 := by
    clear hrot
    induction p with
    | nil => rfl
    | cons o p ih =>
      have ho := hfwd o List.mem_cons_self
      have h0 : o.nAdj = 0 := by
        cases o with
        | x _ | cx _ _ | and _ _ _ _ _ => rfl
        | _ => exact False.elim ho
      rw [cnt_cons, h0, zero_add]
      exact ih (fun u hu => hfwd u (List.mem_cons_of_mem _ hu))
  have hmeas0 : p.numMeas = 0 := by
    clear hrot hnAdj
    change cnt NOp.numMeas p = 0
    induction p with
    | nil => rfl
    | cons o p ih =>
      have ho := hfwd o List.mem_cons_self
      have h0 : o.numMeas = 0 := by
        cases o with
        | x _ | cx _ _ | and _ _ _ _ _ => rfl
        | _ => exact False.elim ho
      rw [cnt_cons, h0, zero_add]
      exact ih (fun u hu => hfwd u (List.mem_cons_of_mem _ hu))
  have hadjMeas : (NProg.adj p).numMeas = cnt NOp.nAnd p := by
    clear hrot hnAdj hmeas0
    change cnt NOp.numMeas (NProg.adj p) = cnt NOp.nAnd p
    rw [cnt_adj]
    induction p with
    | nil => rfl
    | cons o p ih =>
      have ho := hfwd o List.mem_cons_self
      have heq : o.adjOp.numMeas = o.nAnd := by
        cases o with
        | x _ | cx _ _ | and _ _ _ _ _ => rfl
        | _ => exact False.elim ho
      rw [cnt_cons, cnt_cons, heq, ih (fun u hu => hfwd u (List.mem_cons_of_mem _ hu))]
  refine ⟨hmeas0, ?_, ?_⟩
  · rw [tcost_adj, hnAdj, hrot]
  · rw [tcost_split, hrot, add_zero, hadjMeas]

/-- Positive-control specialization of `forward_only_adj_counts_cl`. -/
theorem forward_only_adj_counts (p : NProg) (hfwd : ∀ o ∈ p, FwdPosCl o) :
    p.numMeas = 0 ∧
    (NProg.adj p).tcost = 0 ∧
    p.tcost = 4 * (NProg.adj p).numMeas :=
  forward_only_adj_counts_cl p (fun o ho => fwdPosCl_fwdCl (hfwd o ho))

/-- **Family 4 Basis Sandwich Theorem (`KaratsubaProduct ; Leaf ; Adj(KaratsubaProduct)`):**
    If forward `p` runs on `b` (clean on retained output+garbage wires `helpers ⊆ active`),
    and an intervening program `m` maps `ket u ↦ α • ket v` while preserving EVERY wire in
    `active` (e.g. modifying only the disjoint catalyst), then `NProg.adj p` cleanly uncomputes
    BOTH product output AND all retained garbage wires (`CleanOn helpers w`), preserves every
    wire outside `active` (shifted catalyst + spectators), and composes into one `MeasuredAction`. -/
theorem product_pair_sandwich_runs {p m : NProg} {active : ℕ → Prop} {helpers : List ℕ}
    {b u v : Model.qs.Basis} {α : ℂ}
    (hp : p.Pure) (hcl : ∀ o ∈ p, sf_Cl o) (hw : Within active p)
    (hsub : ∀ q ∈ helpers, active q) (hclean : CleanOn helpers b)
    (hrun : EncodeY.Runs Model.qs p b u)
    (hm : GeneralLeaf.MeasuredAction m (Model.qs.ket u) (α • Model.qs.ket v))
    (hpres : ∀ q, active q → RegEncoding.bit q v = RegEncoding.bit q u) :
    let w := sf_runB (NProg.adj p) v
    EncodeY.Runs Model.qs (NProg.adj p) v w ∧
    CleanOn helpers w ∧
    (∀ q, active q → RegEncoding.bit q w = RegEncoding.bit q b) ∧
    (∀ q, ¬ active q → RegEncoding.bit q w = RegEncoding.bit q v) ∧
    GeneralLeaf.MeasuredAction (p ++ m ++ NProg.adj p) (Model.qs.ket b) (α • Model.qs.ket w) ∧
    (p ++ m ++ NProg.adj p).tcost = p.tcost + m.tcost + (NProg.adj p).tcost ∧
    (p ++ m ++ NProg.adj p).numMeas = p.numMeas + m.numMeas + (NProg.adj p).numMeas := by
  intro w
  obtain ⟨radj, hact, hout⟩ := transport_adjoint_within hrun hcl hw hpres
  have hcleanW : CleanOn helpers w :=
    fun q hq => (hact q (hsub q hq)).trans (hclean q hq)
  have mFwd : GeneralLeaf.MeasuredAction p (Model.qs.ket b) (Model.qs.ket u) :=
    measuredAction_of_runs hp hrun
  have mAdj : GeneralLeaf.MeasuredAction (NProg.adj p) (Model.qs.ket v) (Model.qs.ket w) :=
    measuredAction_of_runs (pure_adj hp) radj
  have mAdjScaled : GeneralLeaf.MeasuredAction (NProg.adj p)
      (α • Model.qs.ket v) (α • Model.qs.ket w) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      GeneralLeaf.measuredAction_linear (p := NProg.adj p) (n := 1) Nat.zero_lt_one
        (fun _ => α) (fun _ => Model.qs.ket v) (fun _ => Model.qs.ket w) (fun _ _ => mAdj)
  have hfull :=
    (GeneralLeaf.measuredAction_append (GeneralLeaf.measuredAction_append mFwd hm).1 mAdjScaled).1
  refine ⟨radj, hcleanW, hact, hout, hfull, ?_, ?_⟩
  · rw [NProg.tcost_append, NProg.tcost_append]
  · rw [NProg.numMeas_append, NProg.numMeas_append]

/-- **Family 4 Gradient-Catalyst Sandwich (`KaratsubaProduct ; MeasuredOn-Leaf ; Adj(KaratsubaProduct)`):**
    Directly composes a catalyst-disjoint forward product `p`, an intervening phase leaf `m`
    acting as `α • Grad.gradState cat u` (the exact `GeneralLeaf.MeasuredOn` contract!), and
    the measured adjoint `NProg.adj p`, cleanly returning to `α • Grad.gradState cat b`. -/
theorem product_pair_gradState_sandwich {p m : NProg} {cat : Reg}
    {b u : Model.qs.Basis} {α : ℂ}
    (hp : p.Pure) (hcl : ∀ o ∈ p, sf_Cl o) (hdisj : CatDisjoint cat p)
    (hrun : EncodeY.Runs Model.qs p b u)
    (hm : GeneralLeaf.MeasuredAction m
      (Grad.gradState (qs := Model.qs) cat u)
      (α • Grad.gradState (qs := Model.qs) cat u)) :
    GeneralLeaf.MeasuredAction (p ++ m ++ NProg.adj p)
      (Grad.gradState (qs := Model.qs) cat b)
      (α • Grad.gradState (qs := Model.qs) cat b) := by
  have mFwd := catalyst_disjoint_gradState hp hcl hdisj hrun
  have hclAdj : ∀ o ∈ NProg.adj p, sf_Cl o := by
    intro o ho
    simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
    obtain ⟨u', hu', rfl⟩ := ho
    have c := hcl u' hu'
    cases u' with
    | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact c
    | _ => exact absurd c id
  have mAdj := catalyst_disjoint_gradState (pure_adj hp) hclAdj (catDisjoint_adj hdisj)
    (EncodeY.inverse_runs Model.qs hcl hrun)
  have mAdjScaled : GeneralLeaf.MeasuredAction (NProg.adj p)
      (α • Grad.gradState (qs := Model.qs) cat u)
      (α • Grad.gradState (qs := Model.qs) cat b) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      GeneralLeaf.measuredAction_linear (p := NProg.adj p) (n := 1) Nat.zero_lt_one
        (fun _ => α)
        (fun _ => Grad.gradState (qs := Model.qs) cat u)
        (fun _ => Grad.gradState (qs := Model.qs) cat b)
        (fun _ _ => mAdj)
  exact (GeneralLeaf.measuredAction_append (GeneralLeaf.measuredAction_append mFwd hm).1 mAdjScaled).1

/-- **Family 4 Eager-Uncomputation `Grad.gradState` Sandwich (`v ≠ u` allowed):**
    Generalizes `product_pair_gradState_sandwich` to intervening blocks `m` that update
    external accumulators (`v ≠ u`, e.g., `KaratsubaProduct ; ScaledAdd ; Adj(KaratsubaProduct)`)
    while preserving `active`: `NProg.adj p` cleanly restores all `helpers ⊆ active` to `|0⟩`,
    preserves `v` outside `active`, and transports `Grad.gradState cat`. -/
theorem product_pair_gradState_sandwich_frame {p m : NProg} {cat : Reg}
    {active : ℕ → Prop} {helpers : List ℕ} {b u v : Model.qs.Basis} {α : ℂ}
    (hp : p.Pure) (hcl : ∀ o ∈ p, sf_Cl o) (hw : Within active p)
    (hactCat : ∀ q, active q → q ∉ cat.qubits)
    (hsub : ∀ q ∈ helpers, active q) (hclean : CleanOn helpers b)
    (hrun : EncodeY.Runs Model.qs p b u)
    (hm : GeneralLeaf.MeasuredAction m
      (Grad.gradState (qs := Model.qs) cat u)
      (α • Grad.gradState (qs := Model.qs) cat v))
    (hpres : ∀ q, active q → RegEncoding.bit q v = RegEncoding.bit q u) :
    let w := sf_runB (NProg.adj p) v
    EncodeY.Runs Model.qs (NProg.adj p) v w ∧
    CleanOn helpers w ∧
    (∀ q, active q → RegEncoding.bit q w = RegEncoding.bit q b) ∧
    (∀ q, ¬ active q → RegEncoding.bit q w = RegEncoding.bit q v) ∧
    GeneralLeaf.MeasuredAction (p ++ m ++ NProg.adj p)
      (Grad.gradState (qs := Model.qs) cat b)
      (α • Grad.gradState (qs := Model.qs) cat w) := by
  intro w
  have hdisj : CatDisjoint cat p := catDisjoint_of_within hw hactCat
  have mFwd := catalyst_disjoint_gradState hp hcl hdisj hrun
  obtain ⟨radj, hact, hout⟩ := transport_adjoint_within hrun hcl hw hpres
  have hcleanW : CleanOn helpers w :=
    fun q hq => (hact q (hsub q hq)).trans (hclean q hq)
  have mAdj := catalyst_disjoint_gradState (pure_adj hp) (sfCl_adj hcl) (catDisjoint_adj hdisj) radj
  have mAdjScaled : GeneralLeaf.MeasuredAction (NProg.adj p)
      (α • Grad.gradState (qs := Model.qs) cat v)
      (α • Grad.gradState (qs := Model.qs) cat w) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      GeneralLeaf.measuredAction_linear (p := NProg.adj p) (n := 1) Nat.zero_lt_one
        (fun _ => α)
        (fun _ => Grad.gradState (qs := Model.qs) cat v)
        (fun _ => Grad.gradState (qs := Model.qs) cat w)
        (fun _ _ => mAdj)
  exact ⟨radj, hcleanW, hact, hout,
    (GeneralLeaf.measuredAction_append (GeneralLeaf.measuredAction_append mFwd hm).1 mAdjScaled).1⟩

/-- Constructive schoolbook signed-product clean-return instance (`PTPMultiply.Signed.signed_runs`):
    NOTE: this is a schoolbook `O(w^2)` multiplier (not `FwdPosCl`, not Karatsuba); the concrete
    parametric recursive 3-call `FwdPosCl` Karatsuba construction is formalized in Section 6 below. -/
theorem signedProduct_clean_return (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ)
    (x : Model.qs.Basis) (v : D4.Interpolation.Args)
    (hw : 0 < w) (hx : D4.Interpolation.Fits w v.x) (hy : D4.Interpolation.Fits w v.y)
    (h : PTPMultiply.Signed.Ready Model.qs s y c f w a b x v) :
    let p := PTPMultiply.Signed.program s y c f w a b
    p.Pure ∧
    (∀ o ∈ p, PosCl o) ∧
    EncodeY.Runs Model.qs (p ++ NProg.adj p) x x := by
  intro p
  have hprod := PTPMultiply.Signed.signed_runs Model.qs s y c f w a b x v hw hx hy h
  have hp : p.Pure := by
    unfold p PTPMultiply.Signed.program PTPMultiply.accumulate
    refine pure_flatMap fun _ _ => pure_flatMap fun _ _ => ?_
    unfold PTPMultiply.pair EncodeY.step loadK
    exact pure_append (pure_append (pure_cons trivial pure_nil)
      (pure_append (pure_append (pure_map fun _ _ => trivial) (pure_addN _ _ _))
        (pure_map fun _ _ => trivial))) (pure_cons trivial pure_nil)
  have hpos : ∀ o ∈ p, PosCl o := by
    intro o ho
    unfold p PTPMultiply.Signed.program PTPMultiply.accumulate at ho
    obtain ⟨j, _, hj'⟩ := List.mem_flatMap.mp ho
    obtain ⟨k, _, hk'⟩ := List.mem_flatMap.mp hj'
    have hclamp (idx : ℕ) : min idx (w - 1) < w := by omega
    obtain ⟨ab, af, bf, _⟩ := h.apart _ (hclamp j) _ (hclamp k)
    simp only [PTPMultiply.pair, EncodeY.step, List.mem_append, List.mem_singleton] at hk'
    rcases hk' with ((rfl | ((hl | hadd) | hl)) | rfl)
    · exact ⟨ab, af, bf⟩
    · have hc := sf_u3_loadK_cl f s.qubits _ h.work.free.1 o hl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
      exact hc
    · exact addN_posCl s y c h.work.layout o hadd
    · have hc := sf_u3_loadK_cl f s.qubits _ h.work.free.1 o hl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
      exact hc
    · exact ⟨ab, af, bf⟩
  have hcl : ∀ o ∈ p, sf_Cl o := fun o ho => posCl_sfCl (hpos o ho)
  exact ⟨hp, hpos, hprod.1.append (EncodeY.inverse_runs Model.qs hcl hprod.1)⟩

/-! ## 5. Family 1b: Balanced CNOT-Swap Shift Wrappers (`shiftRProg` / `shiftLProg`) -/

private theorem cnotLayer_fwdPosCl_and_writes (lo hi : List ℕ) (hle : hi.length ≤ lo.length)
    (hnd : (lo ++ hi).Nodup) :
    (∀ o ∈ cnotLayer lo hi, FwdPosCl o) ∧
    WritesWithin (fun q => q ∈ hi) (cnotLayer lo hi) := by
  induction hi generalizing lo with
  | nil =>
    cases lo <;> exact ⟨by simp [cnotLayer], writesWithin_nil _⟩
  | cons b hi' ih =>
    cases lo with
    | nil => simp at hle
    | cons a lo' =>
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨hndLo, hndHi, hdisj⟩ := hnd'
      rw [List.nodup_cons] at hndLo hndHi
      have hab : a ≠ b := hdisj a List.mem_cons_self b List.mem_cons_self
      have hndRest : (lo' ++ hi').Nodup :=
        List.nodup_append.mpr ⟨hndLo.2, hndHi.2, fun u hu v hv =>
          hdisj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem b hv)⟩
      obtain ⟨hf, hw⟩ := ih lo' (by simpa using hle) hndRest
      refine ⟨?_, writesWithin_cons List.mem_cons_self
        (writesWithin_mono (fun _ hq => List.mem_cons_of_mem b hq) hw)⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | hm
      · exact hab
      · exact hf o hm

private theorem multiTargetTreeAux_fwdPosCl_and_writes (c : ℕ) (fuel : ℕ) (ts : List ℕ)
    (hfuel : ts.length ≤ fuel) (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) :
    (∀ o ∈ multiTargetTreeAux c fuel ts, FwdPosCl o) ∧
    WritesWithin (fun q => q ∈ ts) (multiTargetTreeAux c fuel ts) := by
  induction fuel generalizing ts with
  | zero =>
    have h0 : ts.length = 0 := Nat.le_zero.mp hfuel
    exact absurd (List.eq_nil_of_length_eq_zero h0) hne
  | succ fuel ih =>
    cases ts with
    | nil => exact absurd rfl hne
    | cons t0 rest =>
      cases rest with
      | nil =>
        have hct : c ≠ t0 := fun e => hc (by simp [e])
        refine ⟨?_, writesWithin_cons List.mem_cons_self (writesWithin_nil _)⟩
        intro o ho
        rw [List.mem_singleton.mp ho]
        exact hct
      | cons t1 rest' =>
        let ts := t0 :: t1 :: rest'
        have hlen2 : 2 ≤ ts.length := by simp [ts]
        obtain ⟨hpos, hlt, hhalf⟩ := largestPow2Lt_bounds ts.length hlen2
        let h := largestPow2Lt ts.length
        let lo := ts.take h
        let hi := ts.drop h
        have hsplit : lo ++ hi = ts := List.take_append_drop h ts
        have hloLen : lo.length = h := by simp [lo]; exact hlt.le
        have hhiLen : hi.length = ts.length - h := by simp [hi]
        have hloPos : 1 ≤ lo.length := by rw [hloLen]; exact hpos
        have hle : hi.length ≤ lo.length := by omega
        have hndSplit : (lo ++ hi).Nodup := hsplit.symm ▸ hnd
        have hndLo : lo.Nodup := (List.nodup_append.mp hndSplit).1
        have hloNe : lo ≠ [] := by intro he; rw [he] at hloPos; simp at hloPos
        have hcSplit : c ∉ lo ++ hi := by rw [hsplit]; exact hc
        have hcLo : c ∉ lo := fun hm => hcSplit (List.mem_append_left _ hm)
        have hloFuel : lo.length ≤ fuel := by
          have htsf : ts.length ≤ fuel + 1 := hfuel
          omega
        obtain ⟨hlF, hlW⟩ := cnotLayer_fwdPosCl_and_writes lo hi hle hndSplit
        obtain ⟨hiF, hiW⟩ := ih lo hloFuel hloNe hndLo hcLo
        have hdef : multiTargetTreeAux c (fuel + 1) ts =
            cnotLayer lo hi ++ multiTargetTreeAux c fuel lo ++ cnotLayer lo hi := rfl
        rw [hdef]
        refine ⟨?_, ?_⟩
        · intro o ho
          rcases List.mem_append.mp ho with h1 | h2
          · rcases List.mem_append.mp h1 with h11 | h12
            · exact hlF o h11
            · exact hiF o h12
          · exact hlF o h2
        · have hlW' : WritesWithin (fun q => q ∈ ts) (cnotLayer lo hi) :=
            writesWithin_mono (fun q hq => hsplit ▸ List.mem_append_right _ hq) hlW
          have hiW' : WritesWithin (fun q => q ∈ ts) (multiTargetTreeAux c fuel lo) :=
            writesWithin_mono (fun q hq => hsplit ▸ List.mem_append_left _ hq) hiW
          exact writesWithin_append (writesWithin_append hlW' hiW') hlW'

theorem multiTargetTree_fwdPosCl (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) :
    ∀ o ∈ multiTargetTree c ts, FwdPosCl o :=
  (multiTargetTreeAux_fwdPosCl_and_writes c ts.length ts le_rfl hne hnd hc).1

/-- `multiTargetTree c ts` writes ONLY to `ts` — its control `c` is strictly read-only. -/
theorem multiTargetTree_writesWithin (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts) :
    WritesWithin (fun q => q ∈ ts) (multiTargetTree c ts) :=
  (multiTargetTreeAux_fwdPosCl_and_writes c ts.length ts le_rfl hne hnd hc).2

/-- Balanced 3-CNOT swap on wires `u` and `v`. -/
def cnotSwap (u v : ℕ) : NProg :=
  [NOp.cx u v, NOp.cx v u, NOp.cx u v]

/-- Cyclic right rotation by 1 slot along `qs` (`new(qs[i]) = old(qs[(i + 1) % L])`). -/
def rotRightOne : List ℕ → NProg
  | u :: v :: rest => cnotSwap u v ++ rotRightOne (v :: rest)
  | _ => []

/-- Cyclic right rotation by `k` slots along `qs`. -/
def rotRightK (qs : List ℕ) : ℕ → NProg
  | 0 => []
  | k + 1 => rotRightOne qs ++ rotRightK qs k

/-- Bit-function cyclic right rotation by `k` slots along `qs`. -/
def rotRightKFn (qs : List ℕ) (k : ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  fun q => if q ∈ qs then s (gq qs ((qs.idxOf q + k) % qs.length)) else s q

/-- Basis-level cyclic right rotation by `k` slots along `qs`. -/
def rotRightKBasis (qs : List ℕ) (k : ℕ) (b : Model.qs.Basis) : Model.qs.Basis :=
  rotRightKFn qs k (sf_bits b)

/-- Concrete `ShiftR(w, k)` circuit (`w = qs.length`): cyclic right rotation by `k` followed by
    `multiTargetTree` broadcasting the shifted sign wire onto the top `k` wires. -/
def shiftRProg (qs : List ℕ) (k : ℕ) : NProg :=
  rotRightK qs k ++ multiTargetTree (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k))

/-- Concrete `ShiftL(w, k)` circuit (exact clean-return inverse of `shiftRProg`):
    uncomputes the top `k` sign copies via `multiTargetTree`, then runs `NProg.adj (rotRightK qs k)`. -/
def shiftLProg (qs : List ℕ) (k : ℕ) : NProg :=
  multiTargetTree (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k)) ++ NProg.adj (rotRightK qs k)

private theorem cnotSwap_static (u v : ℕ) (huv : u ≠ v) :
    (cnotSwap u v).Pure ∧
    (∀ o ∈ cnotSwap u v, FwdPosCl o) ∧
    Within (fun q => q ∈ [u, v]) (cnotSwap u v) ∧
    (cnotSwap u v).tcost = 0 ∧
    (cnotSwap u v).numMeas = 0 ∧
    (∀ o ∈ cnotSwap u v, ∃ a b, o = NOp.cx a b) := by
  refine ⟨pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)),
    ?_, ?_, rfl, rfl, ?_⟩
  · intro o ho
    simp only [cnotSwap, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact huv
    · exact huv.symm
    · exact huv
  · intro o ho q hq
    simp only [cnotSwap, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
      (simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
  · intro o ho
    simp only [cnotSwap, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact ⟨u, v, rfl⟩
    · exact ⟨v, u, rfl⟩
    · exact ⟨u, v, rfl⟩

private theorem cnotSwap_runF (u v : ℕ) (huv : u ≠ v) (s : ℕ → Bool) (q : ℕ) :
    sf_runF (cnotSwap u v) s q = if q = u then s v else if q = v then s u else s q := by
  simp only [cnotSwap, sf_runF_cons, sf_runF_nil, sf_stepF_cx, Function.update_apply]
  by_cases hqu : q = u
  · subst hqu
    simp only [huv, huv.symm, ite_true, ite_false]
    cases s q <;> cases s v <;> rfl
  · by_cases hqv : q = v
    · subst hqv
      simp only [huv, huv.symm, ite_true, ite_false]
      cases s q <;> cases s u <;> rfl
    · simp only [hqu, hqv, huv, huv.symm, ite_true, ite_false]

private theorem rotRightOne_static (qs : List ℕ) (hnd : qs.Nodup) :
    (rotRightOne qs).Pure ∧
    (∀ o ∈ rotRightOne qs, FwdPosCl o) ∧
    Within (fun q => q ∈ qs) (rotRightOne qs) ∧
    (rotRightOne qs).tcost = 0 ∧
    (rotRightOne qs).numMeas = 0 ∧
    (∀ o ∈ rotRightOne qs, ∃ a b, o = NOp.cx a b) := by
  induction qs with
  | nil => exact ⟨pure_nil, by simp [rotRightOne], within_nil _, rfl, rfl, by simp [rotRightOne]⟩
  | cons u rest ih =>
    cases rest with
    | nil =>
      exact ⟨pure_nil, by simp [rotRightOne], within_nil _, rfl, rfl, by simp [rotRightOne]⟩
    | cons v rest' =>
      rw [List.nodup_cons] at hnd
      have huv : u ≠ v := fun e => hnd.1 (e.symm ▸ List.mem_cons_self)
      obtain ⟨sp, sf, sw, st, sm, scx⟩ := cnotSwap_static u v huv
      obtain ⟨rp, rf, rw_, rt, rm, rcx⟩ := ih hnd.2
      refine ⟨pure_append sp rp, ?_, ?_, ?_, ?_, ?_⟩
      · intro o ho
        rcases List.mem_append.mp ho with h1 | h2
        · exact sf o h1
        · exact rf o h2
      · refine within_append (within_mono (fun q hq => ?_) sw)
          (within_mono (fun q hq => List.mem_cons_of_mem u hq) rw_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        tauto
      · simp [rotRightOne, NProg.tcost_append, st, rt]
      · simp [rotRightOne, NProg.numMeas_append, sm, rm]
      · intro o ho
        rcases List.mem_append.mp ho with h1 | h2
        · exact scx o h1
        · exact rcx o h2

private theorem rotRightOne_runF (qs : List ℕ) (hnd : qs.Nodup) (s : ℕ → Bool) :
    sf_runF (rotRightOne qs) s = rotRightKFn qs 1 s := by
  induction qs generalizing s with
  | nil =>
    funext q; simp [rotRightOne, rotRightKFn]
  | cons u rest ih =>
    cases rest with
    | nil =>
      funext q
      simp only [rotRightOne, sf_runF_nil, rotRightKFn, List.mem_singleton, List.length_singleton]
      by_cases hq : q = u
      · subst hq
        have hi0 : ([q].idxOf q + 1) % 1 = 0 := Nat.mod_one _
        simp only [ite_true, hi0]
        rfl
      · simp only [hq, ite_false]
    | cons v rest' =>
      have hnd1 := hnd
      rw [List.nodup_cons] at hnd1
      obtain ⟨huNot, hndTail⟩ := hnd1
      have huv : u ≠ v := fun e => huNot (e.symm ▸ List.mem_cons_self)
      rw [rotRightOne, sf_runF_append, ih hndTail]
      let s1 := sf_runF (cnotSwap u v) s
      let L := (v :: rest').length
      funext q
      change rotRightKFn (v :: rest') 1 s1 q = rotRightKFn (u :: v :: rest') 1 s q
      by_cases hqu : q = u
      · subst hqu
        have hidx0 : (q :: v :: rest').idxOf q = 0 := hnd.idxOf_getElem 0 (by simp)
        have hmod1 : (0 + 1) % (L + 1) = 1 := Nat.mod_eq_of_lt (by dsimp [L]; simp)
        have hqMem : q ∈ q :: v :: rest' := List.mem_cons_self
        have hs1q : s1 q = s v := by
          dsimp only [s1]; rw [cnotSwap_runF q v huv s q]; simp only [ite_true]
        simp only [rotRightKFn, huNot, hqMem, ite_false, ite_true, hidx0]
        change s1 q = s (gq (q :: v :: rest') ((0 + 1) % (L + 1)))
        rw [hs1q, hmod1]
        rfl
      · by_cases hqm : q ∈ v :: rest'
        · let idx := (v :: rest').idxOf q
          have hidx : idx < L := List.idxOf_lt_length_of_mem hqm
          have hqEq : (u :: v :: rest')[idx + 1]'(Nat.succ_lt_succ hidx) = q := by
            rw [List.getElem_cons_succ]; exact List.getElem_idxOf hidx
          have hidxFull : (u :: v :: rest').idxOf q = idx + 1 := by
            rw [← hqEq]; exact hnd.idxOf_getElem (idx + 1) (Nat.succ_lt_succ hidx)
          have hqmFull : q ∈ u :: v :: rest' := List.mem_cons_of_mem u hqm
          simp only [rotRightKFn, hqm, hqmFull, ite_true]
          change s1 (gq (v :: rest') ((idx + 1) % L)) =
            s (gq (u :: v :: rest') (((u :: v :: rest').idxOf q + 1) % (L + 1)))
          rw [hidxFull]
          by_cases hlast : idx + 1 < L
          · have hm1 : (idx + 1) % L = idx + 1 := Nat.mod_eq_of_lt hlast
            have hm2 : (idx + 1 + 1) % (L + 1) = idx + 2 := Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2]
            let r := gq (v :: rest') (idx + 1)
            have hrMem : r ∈ v :: rest' := sf_gq_mem (v :: rest') (idx + 1) hlast
            have hru : r ≠ u := fun e => huNot (e ▸ hrMem)
            have hrv : r ≠ v := by
              intro e
              have h0 : gq (v :: rest') 0 = v := rfl
              have heq := (sf_gq_inj (v :: rest') hndTail (idx + 1) 0 hlast (by simp)).mp
                (e.trans h0.symm)
              omega
            have hs1r : s1 r = s r := by
              dsimp only [s1]; rw [cnotSwap_runF u v huv s r]; simp only [hru, hrv, ite_false]
            have hreq : gq (u :: v :: rest') (idx + 2) = r := by
              rw [sf_gq_eq (u :: v :: rest') (idx + 2) (by simp only [List.length_cons]; exact Nat.succ_lt_succ hlast),
                List.getElem_cons_succ, ← sf_gq_eq (v :: rest') (idx + 1) hlast]
            rw [hs1r, hreq]
          · have heqL : idx + 1 = L := by omega
            have hm1 : (idx + 1) % L = 0 := by rw [heqL, Nat.mod_self]
            have hm2 : (idx + 1 + 1) % (L + 1) = 0 := by rw [heqL, Nat.mod_self]
            rw [hm1, hm2]
            change s1 v = s u
            dsimp only [s1]
            rw [cnotSwap_runF u v huv s v]
            simp only [huv.symm, ite_true, ite_false]
        · have hqv : q ≠ v := fun e => hqm (e.symm ▸ List.mem_cons_self)
          have hqNotFull : q ∉ u :: v :: rest' := by simp [hqu, hqm]
          simp only [rotRightKFn, hqm, hqNotFull, ite_false]
          dsimp only [s1]
          rw [cnotSwap_runF u v huv s q]
          simp only [hqu, hqv, ite_false]

private theorem rotRightK_static (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) :
    (rotRightK qs k).Pure ∧
    (∀ o ∈ rotRightK qs k, FwdPosCl o) ∧
    Within (fun q => q ∈ qs) (rotRightK qs k) ∧
    (rotRightK qs k).tcost = 0 ∧
    (rotRightK qs k).numMeas = 0 ∧
    (∀ o ∈ rotRightK qs k, ∃ a b, o = NOp.cx a b) := by
  induction k with
  | zero => exact ⟨pure_nil, by simp [rotRightK], within_nil _, rfl, rfl, by simp [rotRightK]⟩
  | succ k ih =>
    obtain ⟨op, of, ow, ot, om, ocx⟩ := rotRightOne_static qs hnd
    obtain ⟨kp, kf, kw, kt, km, kcx⟩ := ih
    refine ⟨pure_append op kp, ?_, within_append ow kw, ?_, ?_, ?_⟩
    · intro o ho; rcases List.mem_append.mp ho with h1 | h2; exact of o h1; exact kf o h2
    · simp [rotRightK, NProg.tcost_append, ot, kt]
    · simp [rotRightK, NProg.numMeas_append, om, km]
    · intro o ho; rcases List.mem_append.mp ho with h1 | h2; exact ocx o h1; exact kcx o h2

private theorem rotRightK_runF (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) (s : ℕ → Bool) :
    sf_runF (rotRightK qs k) s = rotRightKFn qs k s := by
  induction k generalizing s with
  | zero =>
    funext q
    simp only [rotRightK, sf_runF_nil, rotRightKFn]
    by_cases hq : q ∈ qs
    · simp only [hq, ite_true, Nat.add_zero, Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem hq),
        sf_gq_idxOf qs q hq]
    · simp only [hq, ite_false]
  | succ k ih =>
    rw [rotRightK, sf_runF_append, rotRightOne_runF qs hnd, ih]
    funext q
    simp only [rotRightKFn]
    by_cases hq : q ∈ qs
    · have hL : 0 < qs.length := List.length_pos_of_mem hq
      let j := (qs.idxOf q + k) % qs.length
      have hj : j < qs.length := Nat.mod_lt _ hL
      have hrMem : gq qs j ∈ qs := sf_gq_mem qs j hj
      have hrIdx : qs.idxOf (gq qs j) = j := by
        rw [sf_gq_eq qs j hj]; exact hnd.idxOf_getElem j hj
      have hmod : (j + 1) % qs.length = (qs.idxOf q + (k + 1)) % qs.length := by
        dsimp only [j]
        rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      dsimp only [j] at hrMem hrIdx hmod
      simp only [hq, hrMem, ite_true, hrIdx, hmod]
    · simp only [hq, ite_false]

private theorem rotRightK_runs (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (rotRightK qs k) b (rotRightKBasis qs k b) := by
  obtain ⟨_, hf, _, _, _, hcx⟩ := rotRightK_static qs k hnd
  have hcl : ∀ o ∈ rotRightK qs k, sf_Cl o := fun o ho => posCl_sfCl (fwdPosCl_posCl (hf o ho))
  have hnoAnd : ∀ o ∈ rotRightK qs k, ∀ a b t v w, o ≠ .and a b t v w := by
    intro o ho _ _ _ _ _ e; obtain ⟨_, _, hc⟩ := hcx o ho; rw [hc] at e; cases e
  have hnoAdj : ∀ o ∈ rotRightK qs k, ∀ a b t v w, o ≠ .andAdj a b t v w := by
    intro o ho _ _ _ _ _ e; obtain ⟨_, _, hc⟩ := hcx o ho; rw [hc] at e; cases e
  have hr := runs_of_noAnd_noAdj (rotRightK qs k) hcl hnoAnd hnoAdj b
  have heq : sf_runB (rotRightK qs k) b = rotRightKBasis qs k b := by
    apply RegEncoding.basis_ext
    intro q
    rw [sf_bit_runB, rotRightK_runF qs k hnd]
    rfl
  rwa [heq] at hr

private theorem rotRightKBasis_cancel (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) (hk : k ≤ qs.length)
    (b : Model.qs.Basis) :
    rotRightKBasis qs k (rotRightKBasis qs (qs.length - k) b) = b := by
  apply RegEncoding.basis_ext
  intro q
  change rotRightKFn qs k (rotRightKFn qs (qs.length - k) (sf_bits b)) q = RegEncoding.bit q b
  simp only [rotRightKFn]
  by_cases hq : q ∈ qs
  · have hL : 0 < qs.length := List.length_pos_of_mem hq
    have hi : qs.idxOf q < qs.length := List.idxOf_lt_length_of_mem hq
    let j := (qs.idxOf q + k) % qs.length
    have hj : j < qs.length := Nat.mod_lt _ hL
    have hrMem : gq qs j ∈ qs := sf_gq_mem qs j hj
    have hrIdx : qs.idxOf (gq qs j) = j := by
      rw [sf_gq_eq qs j hj]; exact hnd.idxOf_getElem j hj
    have hmod : (j + (qs.length - k)) % qs.length = qs.idxOf q := by
      dsimp only [j]
      rw [Nat.add_mod _ (qs.length - k), Nat.mod_mod, ← Nat.add_mod,
        show qs.idxOf q + k + (qs.length - k) = qs.idxOf q + qs.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    dsimp only [j] at hrMem hrIdx hmod
    simp only [hq, hrMem, ite_true, hrIdx, hmod, sf_gq_idxOf qs q hq, sf_bits_apply]
  · simp only [hq, ite_false, sf_bits_apply]

private theorem shift_hi_props (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup)
    (hk0 : 0 < k) (hkl : k < qs.length) :
    let hi := qs.drop (qs.length - k)
    let ctrl := gq qs (qs.length - 1 - k)
    hi ≠ [] ∧ hi.Nodup ∧ ctrl ∉ hi ∧
      (∀ q ∈ ctrl :: hi, q ∈ qs) ∧
      (∀ i < qs.length, gq qs i ∈ hi ↔ qs.length - k ≤ i) := by
  intro hi ctrl
  have hsplit : qs.take (qs.length - k) ++ hi = qs := List.take_append_drop (qs.length - k) qs
  have hndS := List.nodup_append.mp (hsplit.symm ▸ hnd)
  have hhiNe : hi ≠ [] := by
    intro he
    have : hi.length = 0 := by rw [he]; rfl
    simp [hi] at this
    omega
  have hmemTake (i : ℕ) (hiLt : i < qs.length - k) : gq qs i ∈ qs.take (qs.length - k) := by
    have hlen : i < (qs.take (qs.length - k)).length := by simp; omega
    have hm := List.getElem_mem hlen
    rw [List.getElem_take] at hm
    rwa [sf_gq_eq qs i (by omega)]
  have hctrlNotHi : ctrl ∉ hi :=
    fun hm => hndS.2.2 ctrl (hmemTake (qs.length - 1 - k) (by omega)) ctrl hm rfl
  refine ⟨hhiNe, hndS.2.1, hctrlNotHi, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact sf_gq_mem qs (qs.length - 1 - k) (by omega)
    · exact List.mem_of_mem_drop hm
  · intro i hiLt
    constructor
    · intro hm
      by_contra hlt
      exact hndS.2.2 (gq qs i) (hmemTake i (by omega)) (gq qs i) hm rfl
    · intro hge
      have hlen : i - (qs.length - k) < hi.length := by simp [hi]; omega
      have hm := List.getElem_mem hlen
      rw [List.getElem_drop] at hm
      simp only [Nat.add_sub_of_le hge] at hm
      rwa [sf_gq_eq qs i hiLt]

/-- **Concrete `ShiftR(w, k)` Specification:**
    `shiftRProg qs k` is pure, `FwdPosCl`, `Within (· ∈ qs)`, `(T, M) = (0, 0)`, and executes
    the exact reversible arithmetic right shift (XORing the sign bit into the rotated top `k` slots). -/
theorem shiftR_spec (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) (hk0 : 0 < k) (hkl : k < qs.length) :
    let p := shiftRProg qs k
    let ctrl := gq qs (qs.length - 1 - k)
    let hi := qs.drop (qs.length - k)
    p.Pure ∧
    (∀ o ∈ p, FwdPosCl o) ∧
    Within (fun q => q ∈ qs) p ∧
    p.tcost = 0 ∧
    p.numMeas = 0 ∧
    ∀ b : Model.qs.Basis,
      let out := fanoutBasis ctrl hi (rotRightKBasis qs k b)
      EncodeY.Runs Model.qs p b out ∧
      (∀ i < qs.length - k, RegEncoding.bit (gq qs i) out = RegEncoding.bit (gq qs (i + k)) b) ∧
      (∀ i, qs.length - k ≤ i → i < qs.length →
        RegEncoding.bit (gq qs i) out =
          (RegEncoding.bit (gq qs (i + k - qs.length)) b ^^ RegEncoding.bit (gq qs (qs.length - 1)) b)) ∧
      (∀ q ∉ qs, RegEncoding.bit q out = RegEncoding.bit q b) := by
  intro p ctrl hi
  obtain ⟨hhiNe, hhiNd, hctrlNotHi, hsub, hmemHi⟩ := shift_hi_props qs k hnd hk0 hkl
  obtain ⟨rp, rf, rw_, rt, rm, _⟩ := rotRightK_static qs k hnd
  obtain ⟨mp, _, mw, mt, mm, _, mruns⟩ := multiTargetTree_spec ctrl hi hhiNe hhiNd hctrlNotHi
  have mf := multiTargetTree_fwdPosCl ctrl hi hhiNe hhiNd hctrlNotHi
  refine ⟨pure_append rp mp, ?_, within_append rw_ (within_mono hsub mw), ?_, ?_, ?_⟩
  · intro o ho; rcases List.mem_append.mp ho with h1 | h2; exact rf o h1; exact mf o h2
  · change (rotRightK qs k ++ multiTargetTree ctrl hi).tcost = 0
    rw [NProg.tcost_append, rt, mt]
  · change (rotRightK qs k ++ multiTargetTree ctrl hi).numMeas = 0
    rw [NProg.numMeas_append, rm, mm]
  · intro b out
    have hrun := (rotRightK_runs qs k hnd b).append (mruns (rotRightKBasis qs k b))
    have hbitRot (i : ℕ) (hiLt : i < qs.length) :
        RegEncoding.bit (gq qs i) (rotRightKBasis qs k b) =
          RegEncoding.bit (gq qs ((i + k) % qs.length)) b := by
      have hm := sf_gq_mem qs i hiLt
      have hidx : qs.idxOf (gq qs i) = i := by rw [sf_gq_eq qs i hiLt]; exact hnd.idxOf_getElem i hiLt
      change rotRightKFn qs k (sf_bits b) (gq qs i) = _
      simp only [rotRightKFn, hm, ite_true, hidx, sf_bits_apply]
    have hctrlBit : RegEncoding.bit ctrl (rotRightKBasis qs k b) =
        RegEncoding.bit (gq qs (qs.length - 1)) b := by
      rw [hbitRot (qs.length - 1 - k) (by omega),
        show qs.length - 1 - k + k = qs.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨hrun, ?_, ?_, ?_⟩
    · intro i hiLt
      have hnot : gq qs i ∉ hi := fun hm => by have := (hmemHi i (by omega)).mp hm; omega
      change (if gq qs i ∈ hi then _ else _) = _
      simp only [hnot, ite_false]
      rw [hbitRot i (by omega), Nat.mod_eq_of_lt (by omega)]
    · intro i hge hiLt
      have hmem : gq qs i ∈ hi := (hmemHi i hiLt).mpr hge
      change (if gq qs i ∈ hi then _ else _) = _
      simp only [hmem, ite_true]
      have hmod : (i + k) % qs.length = i + k - qs.length := by
        calc (i + k) % qs.length
            = ((i + k - qs.length) + qs.length) % qs.length :=
                congrArg (· % qs.length) (by omega)
          _ = (i + k - qs.length) % qs.length := Nat.add_mod_right _ _
          _ = i + k - qs.length := Nat.mod_eq_of_lt (by omega)
      rw [hctrlBit, hbitRot i hiLt, hmod]
    · intro q hq
      have hnot : q ∉ hi := fun hm => hq (List.mem_of_mem_drop hm)
      change (if q ∈ hi then _ else _) = _
      simp only [hnot, ite_false]
      change rotRightKFn qs k (sf_bits b) q = _
      simp only [rotRightKFn, hq, ite_false, sf_bits_apply]

/-- When the bottom `k` bits are clean (`CleanOn (qs.take k) b`), `shiftRProg qs k` performs
    exact sign-extended arithmetic right shift on all top `k` bits. -/
theorem shiftR_arith_of_clean (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup)
    (hk0 : 0 < k) (hkl : k < qs.length) (b : Model.qs.Basis) (hclean : CleanOn (qs.take k) b) :
    let out := fanoutBasis (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k)) (rotRightKBasis qs k b)
    ∀ i, qs.length - k ≤ i → i < qs.length →
      RegEncoding.bit (gq qs i) out = RegEncoding.bit (gq qs (qs.length - 1)) b := by
  intro out i hge hiLt
  have htop := ((shiftR_spec qs k hnd hk0 hkl).2.2.2.2.2 b).2.2.1 i hge hiLt
  have hlen : i + k - qs.length < (qs.take k).length := by simp; omega
  have hmem : gq qs (i + k - qs.length) ∈ qs.take k := by
    have hm := List.getElem_mem hlen
    rw [List.getElem_take] at hm
    rwa [sf_gq_eq qs (i + k - qs.length) (by omega)]
  rw [htop, hclean _ hmem, Bool.false_xor]

/-- **Concrete `ShiftL(w, k)` Specification:**
    `shiftLProg qs k` is pure, `FwdPosCl`, `Within (· ∈ qs)`, `(T, M) = (0, 0)`, and runs cleanly
    as the exact inverse of `shiftRProg qs k`. -/
theorem shiftL_spec (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup) (hk0 : 0 < k) (hkl : k < qs.length) :
    let p := shiftLProg qs k
    let ctrl := gq qs (qs.length - 1 - k)
    let hi := qs.drop (qs.length - k)
    p.Pure ∧
    (∀ o ∈ p, FwdPosCl o) ∧
    Within (fun q => q ∈ qs) p ∧
    p.tcost = 0 ∧
    p.numMeas = 0 ∧
    ∀ b : Model.qs.Basis,
      EncodeY.Runs Model.qs p b (rotRightKBasis qs (qs.length - k) (fanoutBasis ctrl hi b)) := by
  intro p ctrl hi
  obtain ⟨hhiNe, hhiNd, hctrlNotHi, hsub, _⟩ := shift_hi_props qs k hnd hk0 hkl
  obtain ⟨rp, rf, rw_, _, _, rcx⟩ := rotRightK_static qs k hnd
  obtain ⟨mp, _, mw, mt, mm, _, mruns⟩ := multiTargetTree_spec ctrl hi hhiNe hhiNd hctrlNotHi
  have mf := multiTargetTree_fwdPosCl ctrl hi hhiNe hhiNd hctrlNotHi
  have hadjFwd : ∀ o ∈ NProg.adj (rotRightK qs k), FwdPosCl o := by
    intro o ho
    simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
    obtain ⟨u, hu, rfl⟩ := ho
    obtain ⟨a, b, rfl⟩ := rcx u hu
    exact rf _ hu
  have hadjT : (NProg.adj (rotRightK qs k)).tcost = 0 :=
    (forward_only_adj_counts (rotRightK qs k) rf).2.1
  have hadjM : (NProg.adj (rotRightK qs k)).numMeas = 0 :=
    (forward_only_adj_counts (NProg.adj (rotRightK qs k)) hadjFwd).1
  refine ⟨pure_append mp (pure_adj rp), ?_,
    within_append (within_mono hsub mw) (within_adj rw_), ?_, ?_, ?_⟩
  · intro o ho; rcases List.mem_append.mp ho with h1 | h2; exact mf o h1; exact hadjFwd o h2
  · change (multiTargetTree ctrl hi ++ NProg.adj (rotRightK qs k)).tcost = 0
    rw [NProg.tcost_append, mt, hadjT]
  · change (multiTargetTree ctrl hi ++ NProg.adj (rotRightK qs k)).numMeas = 0
    rw [NProg.numMeas_append, mm, hadjM]
  · intro b
    let b1 := fanoutBasis ctrl hi b
    let b2 := rotRightKBasis qs (qs.length - k) b1
    have r1 := mruns b
    have rFwd := rotRightK_runs qs k hnd b2
    rw [rotRightKBasis_cancel qs k hnd (by omega) b1] at rFwd
    have hclR : ∀ o ∈ rotRightK qs k, sf_Cl o := fun o ho => posCl_sfCl (fwdPosCl_posCl (rf o ho))
    have r2 := EncodeY.inverse_runs Model.qs hclR rFwd
    exact r1.append r2

/-- **Exact Clean-Return (`ShiftR ; ShiftL`):** restores `b'' = b` identically on every basis state. -/
theorem shiftR_shiftL_clean_return (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup)
    (hk0 : 0 < k) (hkl : k < qs.length) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (shiftRProg qs k ++ shiftLProg qs k) b b := by
  obtain ⟨hhiNe, hhiNd, hctrlNotHi, _, _⟩ := shift_hi_props qs k hnd hk0 hkl
  obtain ⟨_, rf, _, _, _, _⟩ := rotRightK_static qs k hnd
  have hclR : ∀ o ∈ rotRightK qs k, sf_Cl o := fun o ho => posCl_sfCl (fwdPosCl_posCl (rf o ho))
  let ctrl := gq qs (qs.length - 1 - k)
  let hi := qs.drop (qs.length - k)
  have r1 := rotRightK_runs qs k hnd b
  have r2 := multiTargetTree_self_inverse ctrl hi hhiNe hhiNd hctrlNotHi (rotRightKBasis qs k b)
  have r3 := EncodeY.inverse_runs Model.qs hclR r1
  have hassoc : shiftRProg qs k ++ shiftLProg qs k =
      rotRightK qs k ++ (multiTargetTree ctrl hi ++ multiTargetTree ctrl hi) ++
        NProg.adj (rotRightK qs k) := by
    simp [shiftRProg, shiftLProg, ctrl, hi, List.append_assoc]
  rw [hassoc]
  exact (r1.append r2).append r3

/-- **Exact Clean-Return (`ShiftL ; ShiftR`):** restores `b'' = b` identically on every basis state. -/
theorem shiftL_shiftR_clean_return (qs : List ℕ) (k : ℕ) (hnd : qs.Nodup)
    (hk0 : 0 < k) (hkl : k < qs.length) (b : Model.qs.Basis) :
    EncodeY.Runs Model.qs (shiftLProg qs k ++ shiftRProg qs k) b b := by
  obtain ⟨hhiNe, hhiNd, hctrlNotHi, _, _⟩ := shift_hi_props qs k hnd hk0 hkl
  obtain ⟨_, rf, _, _, _, _⟩ := rotRightK_static qs k hnd
  have hclR : ∀ o ∈ rotRightK qs k, sf_Cl o := fun o ho => posCl_sfCl (fwdPosCl_posCl (rf o ho))
  let ctrl := gq qs (qs.length - 1 - k)
  let hi := qs.drop (qs.length - k)
  have mruns := (multiTargetTree_spec ctrl hi hhiNe hhiNd hctrlNotHi).2.2.2.2.2.2
  let b1 := fanoutBasis ctrl hi b
  let b2 := rotRightKBasis qs (qs.length - k) b1
  have r1 := mruns b
  have rFwd := rotRightK_runs qs k hnd b2
  rw [rotRightKBasis_cancel qs k hnd (by omega) b1] at rFwd
  have rAdj := EncodeY.inverse_runs Model.qs hclR rFwd
  have r4 := mruns b1
  rw [fanoutBasis_involutive ctrl hi hctrlNotHi b] at r4
  have hassoc : shiftLProg qs k ++ shiftRProg qs k =
      ((multiTargetTree ctrl hi ++ NProg.adj (rotRightK qs k)) ++ rotRightK qs k) ++
        multiTargetTree ctrl hi := by
    simp [shiftRProg, shiftLProg, ctrl, hi, List.append_assoc]
  rw [hassoc]
  exact ((r1.append rAdj).append rFwd).append r4

/-! ## 6. Concrete Parametric Recursive 3-Call Karatsuba Multiplier (`karatsubaBaseProg` / `karatsubaProg` / `karatsubaSandwich`) -/

/-- Little-endian natural number value of a wire list `xs` in basis state `b`. -/
def bitsVal : List ℕ → Model.qs.Basis → ℕ
  | [], _ => 0
  | q :: qs, b => (if RegEncoding.bit q b then 1 else 0) + 2 * bitsVal qs b

theorem bitsVal_lt (xs : List ℕ) (b : Model.qs.Basis) :
    bitsVal xs b < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsVal]
  | cons q qs ih =>
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    split_ifs <;> omega

theorem bitsVal_append (xs ys : List ℕ) (b : Model.qs.Basis) :
    bitsVal (xs ++ ys) b = bitsVal xs b + 2 ^ xs.length * bitsVal ys b := by
  induction xs with
  | nil => simp [bitsVal]
  | cons q qs ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, Nat.pow_succ, ih]
    ring

theorem bitsVal_congr {xs : List ℕ} {b₁ b₂ : Model.qs.Basis}
    (h : ∀ q ∈ xs, RegEncoding.bit q b₁ = RegEncoding.bit q b₂) :
    bitsVal xs b₁ = bitsVal xs b₂ := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [bitsVal, h q List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

theorem bitsVal_eq_zero_of_clean {xs : List ℕ} {b : Model.qs.Basis} (h : CleanOn xs b) :
    bitsVal xs b = 0 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [bitsVal, h q List.mem_cons_self, Bool.false_eq_true, ite_false,
      ih (fun r hr => h r (List.mem_cons_of_mem q hr)), Nat.mul_zero, Nat.add_zero]

private theorem bitsVal_const_true {xs : List ℕ} {b : Model.qs.Basis}
    (h : ∀ q ∈ xs, RegEncoding.bit q b = true) :
    bitsVal xs b = 2 ^ xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have hpos : 1 ≤ 2 ^ qs.length := Nat.two_pow_pos qs.length
    simp only [bitsVal, h q List.mem_cons_self, ite_true,
      ih (fun r hr => h r (List.mem_cons_of_mem q hr)), List.length_cons, Nat.pow_succ]
    omega

theorem bitsVal_take_eq_mod (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) (b : Model.qs.Basis) :
    bitsVal (xs.take k) b = bitsVal xs b % 2 ^ k := by
  have hsp := bitsVal_append (xs.take k) (xs.drop k) b
  rw [List.take_append_drop, List.length_take_of_le hk] at hsp
  have hlt : bitsVal (xs.take k) b < 2 ^ k := by
    have := bitsVal_lt (xs.take k) b
    rwa [List.length_take_of_le hk] at this
  rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem bitsVal_take_of_lt (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) (b : Model.qs.Basis)
    (hlt : bitsVal xs b < 2 ^ k) :
    bitsVal (xs.take k) b = bitsVal xs b := by
  rw [bitsVal_take_eq_mod xs k hk b, Nat.mod_eq_of_lt hlt]

theorem bitsVal_testBit (xs : List ℕ) (b : Model.qs.Basis) (i : ℕ) (hi : i < xs.length) :
    (bitsVal xs b).testBit i = RegEncoding.bit (gq xs i) b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero =>
      rw [bitsVal, Nat.testBit_zero]
      change decide (((if RegEncoding.bit q b then 1 else 0) + 2 * bitsVal qs b) % 2 = 1) =
        RegEncoding.bit q b
      cases RegEncoding.bit q b
      · change decide ((0 + 2 * bitsVal qs b) % 2 = 1) = false
        rw [show (0 + 2 * bitsVal qs b) % 2 = 0 by omega]; rfl
      · change decide ((1 + 2 * bitsVal qs b) % 2 = 1) = true
        rw [show (1 + 2 * bitsVal qs b) % 2 = 1 by omega]; rfl
    | succ i =>
      rw [bitsVal, Nat.testBit_succ]
      have hdiv : ((if RegEncoding.bit q b then 1 else 0) + 2 * bitsVal qs b) / 2 = bitsVal qs b := by
        split_ifs <;> omega
      rw [hdiv, ih i (Nat.lt_of_succ_lt_succ hi)]
      rfl

theorem bitsVal_reg_eq_toNat (r : Reg) (b : Model.qs.Basis) :
    bitsVal r.qubits b = RegEncoding.toNat r b :=
  (sf_toNat_eq_of_bits r b (bitsVal r.qubits b) (bitsVal_lt r.qubits b)
    (fun i hi => (bitsVal_testBit r.qubits b i hi).symm)).symm

/-- Contiguous fresh wire block `[start, start + len)`. -/
def freshWires (start len : ℕ) : List ℕ :=
  (List.range len).map (start + ·)

theorem freshWires_length (start len : ℕ) : (freshWires start len).length = len := by
  simp [freshWires]

theorem mem_freshWires {start len q : ℕ} :
    q ∈ freshWires start len ↔ start ≤ q ∧ q < start + len := by
  simp only [freshWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨q - start, by omega, by omega⟩

theorem freshWires_nodup (start len : ℕ) : (freshWires start len).Nodup :=
  List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

private theorem cleanOn_freshWires {start len lo hi : ℕ} {b : Model.qs.Basis}
    (hlo : lo ≤ start) (hhi : start + len ≤ hi) (hc : CleanRange lo hi b) :
    CleanOn (freshWires start len) b := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_freshWires.mp hq
  exact hc q (by omega) (by omega)

/-- Zero-gate wire-level shift/pad wrapper allocating clean LSB/MSB zero wires in `[nxt, nxt')`. -/
def shiftPadWires (xs : List ℕ) (shift targetLen nxt : ℕ) : List ℕ × ℕ :=
  let hiPad := targetLen - (shift + xs.length)
  (freshWires nxt shift ++ xs ++ freshWires (nxt + shift) hiPad, nxt + shift + hiPad)

private theorem shiftPadWires_spec (xs : List ℕ) (shift targetLen nxt : ℕ)
    (hle : shift + xs.length ≤ targetLen) :
    let sp := shiftPadWires xs shift targetLen nxt
    nxt ≤ sp.2 ∧
    sp.1.length = targetLen ∧
    (∀ q ∈ sp.1, q ∈ xs ∨ (nxt ≤ q ∧ q < sp.2)) ∧
    ∀ b : Model.qs.Basis, CleanRange nxt sp.2 b →
      bitsVal sp.1 b = 2 ^ shift * bitsVal xs b := by
  intro sp
  refine ⟨by dsimp [sp, shiftPadWires]; omega, ?_, ?_, ?_⟩
  · simp only [sp, shiftPadWires, List.length_append, freshWires_length]
    omega
  · intro q hq
    simp only [sp, shiftPadWires, List.mem_append, mem_freshWires] at hq
    rcases hq with (⟨h1, h2⟩ | hx) | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by dsimp [sp, shiftPadWires]; omega⟩
    · exact Or.inl hx
    · exact Or.inr ⟨by omega, by dsimp [sp, shiftPadWires]; omega⟩
  · intro b hc
    dsimp only [sp, shiftPadWires] at hc ⊢
    have hlo : CleanOn (freshWires nxt shift) b :=
      cleanOn_freshWires le_rfl (by omega) hc
    have hhi : CleanOn (freshWires (nxt + shift) (targetLen - (shift + xs.length))) b :=
      cleanOn_freshWires (by omega) (by omega) hc
    rw [bitsVal_append, bitsVal_append, bitsVal_eq_zero_of_clean hlo,
      bitsVal_eq_zero_of_clean hhi, freshWires_length]
    ring

/-- Compiled forward-only Karatsuba sub-block result (`prog`, output wires `out`, next fresh wire `next`). -/
structure KaratRes where
  prog : NProg
  out : List ℕ
  next : ℕ

private structure FwdStep (inputs : ℕ → Prop) (base : ℕ) (res : KaratRes) : Prop where
  le : base ≤ res.next
  outNodup : res.out.Nodup
  outRange : ∀ q ∈ res.out, base ≤ q ∧ q < res.next
  pure : res.prog.Pure
  fwd : ∀ o ∈ res.prog, FwdPosCl o
  within : Within (fun q => inputs q ∨ (base ≤ q ∧ q < res.next)) res.prog
  writes : WritesWithin (fun q => base ≤ q ∧ q < res.next) res.prog

private theorem FwdStep.cl {inputs : ℕ → Prop} {base : ℕ} {res : KaratRes}
    (h : FwdStep inputs base res) : ∀ o ∈ res.prog, sf_Cl o :=
  fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (h.fwd o ho))

private theorem cleanRange_after_writes {lo mid hi : ℕ} {p : NProg} {s u : Model.qs.Basis}
    (hlo : lo ≤ mid) (_hmid : mid ≤ hi)
    (hcl : ∀ o ∈ p, sf_Cl o) (hw : WritesWithin (fun q => lo ≤ q ∧ q < mid) p)
    (hrun : EncodeY.Runs Model.qs p s u) (hc : CleanRange lo hi s) :
    CleanRange mid hi u := by
  have hfr := writesWithin_frame hcl hw hrun
  intro q hq1 hq2
  exact (hfr q (by omega)).trans (hc q (by omega) hq2)

private theorem nodup_take {α : Type*} {l : List α} (h : l.Nodup) (k : ℕ) : (l.take k).Nodup := by
  have h' : (l.take k ++ l.drop k).Nodup := by rw [List.take_append_drop]; exact h
  exact (List.nodup_append.mp h').1

private theorem list_take_append_gq {l : List ℕ} {k : ℕ} (hk : l.length = k + 1) :
    l.take k ++ [gq l k] = l := by
  have hdrop : l.drop k = [gq l k] := by
    have hlen : (l.drop k).length = 1 := by simp [hk]
    match h : l.drop k with
    | [] => simp [h] at hlen
    | [x] =>
      have h0 : (l.drop k)[0]'(by omega) = x := by simp [h]
      simp only [List.getElem_drop, Nat.add_zero] at h0
      rw [← h0, sf_gq_eq l k (by omega)]
    | _ :: _ :: _ => simp [h] at hlen
  rw [← hdrop, List.take_append_drop]

/-- 7-gate forward-only full adder (`2` temporary `NOp.and`, `5` `NOp.cx`). -/
def fwdFullAdder (a b cin s cout t1 t2 : ℕ) : NProg :=
  [NOp.and a b t1 true true,
   NOp.cx a s,
   NOp.cx b s,
   NOp.and s cin t2 true true,
   NOp.cx cin s,
   NOp.cx t1 cout,
   NOp.cx t2 cout]

private theorem fullAdder_bool_arith (a b c : Bool) :
    (if (a ^^ b ^^ c) then 1 else 0) +
      2 * (if ((a && b) ^^ ((a ^^ b) && c)) then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem fwdFullAdder_spec (a b cin nxt : ℕ)
    (hab : a ≠ b) (ha : a < nxt) (hb : b < nxt) (hcin : cin < nxt) :
    let p := fwdFullAdder a b cin nxt (nxt + 1) (nxt + 2) (nxt + 3)
    p.Pure ∧
    (∀ o ∈ p, FwdPosCl o) ∧
    Within (fun q => q ∈ [a, b, cin] ∨ (nxt ≤ q ∧ q < nxt + 4)) p ∧
    WritesWithin (fun q => nxt ≤ q ∧ q < nxt + 4) p ∧
    ∀ st : Model.qs.Basis, CleanRange nxt (nxt + 4) st →
      let u := sf_runB p st
      EncodeY.Runs Model.qs p st u ∧
      RegEncoding.bit nxt u = (RegEncoding.bit a st ^^ RegEncoding.bit b st ^^ RegEncoding.bit cin st) ∧
      RegEncoding.bit (nxt + 1) u =
        ((RegEncoding.bit a st && RegEncoding.bit b st) ^^
          ((RegEncoding.bit a st ^^ RegEncoding.bit b st) && RegEncoding.bit cin st)) ∧
      FramePreserves (fun q => ¬ (nxt ≤ q ∧ q < nxt + 4)) st u := by
  intro p
  have hp : p.Pure := by
    intro o ho
    simp only [p, fwdFullAdder, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hfwd : ∀ o ∈ p, FwdPosCl o := by
    intro o ho
    simp only [p, fwdFullAdder, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hab, by omega, by omega⟩
    · show a ≠ nxt; omega
    · show b ≠ nxt; omega
    · exact ⟨by omega, by omega, by omega⟩
    · show cin ≠ nxt; omega
    · show nxt + 2 ≠ nxt + 1; omega
    · show nxt + 3 ≠ nxt + 1; omega
  have hwithin : Within (fun q => q ∈ [a, b, cin] ∨ (nxt ≤ q ∧ q < nxt + 4)) p := by
    intro o ho q hq
    simp only [p, fwdFullAdder, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inl (by simp)
      · exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact Or.inr (by omega)
    · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact Or.inr (by omega)
  have hwrites : WritesWithin (fun q => nxt ≤ q ∧ q < nxt + 4) p := by
    intro o ho
    simp only [p, fwdFullAdder, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [sf_tgt]; omega)
  have hcl : ∀ o ∈ p, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwd o ho))
  refine ⟨hp, hfwd, hwithin, hwrites, fun st hc => ?_⟩
  have h0 : RegEncoding.bit nxt st = false := hc nxt (by omega) (by omega)
  have h1 : RegEncoding.bit (nxt + 1) st = false := hc (nxt + 1) (by omega) (by omega)
  have h2 : RegEncoding.bit (nxt + 2) st = false := hc (nxt + 2) (by omega) (by omega)
  have h3 : RegEncoding.bit (nxt + 3) st = false := hc (nxt + 3) (by omega) (by omega)
  let g1 := NOp.and a b (nxt + 2) true true
  let g2 := NOp.cx a nxt
  let g3 := NOp.cx b nxt
  let g4 := NOp.and nxt cin (nxt + 3) true true
  let g5 := NOp.cx cin nxt
  let g6 := NOp.cx (nxt + 2) (nxt + 1)
  let g7 := NOp.cx (nxt + 3) (nxt + 1)
  let s1 := sf_stepB g1 st
  let s2 := sf_stepB g2 s1
  let s3 := sf_stepB g3 s2
  let s4 := sf_stepB g4 s3
  let s5 := sf_stepB g5 s4
  let s6 := sf_stepB g6 s5
  let s7 := sf_stepB g7 s6
  have ha1 : RegEncoding.bit a s1 = RegEncoding.bit a st := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; rfl
  have hb1 : RegEncoding.bit b s1 = RegEncoding.bit b st := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; rfl
  have hcin1 : RegEncoding.bit cin s1 = RegEncoding.bit cin st := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; rfl
  have h01 : RegEncoding.bit nxt s1 = false := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h0
  have h11 : RegEncoding.bit (nxt + 1) s1 = false := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h1
  have h21 : RegEncoding.bit (nxt + 2) s1 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply, sf_bits_apply,
      sf_bits_apply, h2, Bool.false_xor]
    cases RegEncoding.bit a st <;> cases RegEncoding.bit b st <;> rfl
  have h31 : RegEncoding.bit (nxt + 3) s1 = false := by
    dsimp only [s1, g1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h3
  have hb2 : RegEncoding.bit b s2 = RegEncoding.bit b st := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact hb1
  have hcin2 : RegEncoding.bit cin s2 = RegEncoding.bit cin st := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact hcin1
  have h02 : RegEncoding.bit nxt s2 = RegEncoding.bit a st := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply,
      h01, ha1, Bool.false_xor]
  have h12 : RegEncoding.bit (nxt + 1) s2 = false := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h11
  have h22 : RegEncoding.bit (nxt + 2) s2 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h21
  have h32 : RegEncoding.bit (nxt + 3) s2 = false := by
    dsimp only [s2, g2]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h31
  have hcin3 : RegEncoding.bit cin s3 = RegEncoding.bit cin st := by
    dsimp only [s3, g3]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact hcin2
  have h03 : RegEncoding.bit nxt s3 = (RegEncoding.bit a st ^^ RegEncoding.bit b st) := by
    dsimp only [s3, g3]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply,
      h02, hb2]
  have h13 : RegEncoding.bit (nxt + 1) s3 = false := by
    dsimp only [s3, g3]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h12
  have h23 : RegEncoding.bit (nxt + 2) s3 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s3, g3]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h22
  have h33 : RegEncoding.bit (nxt + 3) s3 = false := by
    dsimp only [s3, g3]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h32
  have hcin4 : RegEncoding.bit cin s4 = RegEncoding.bit cin st := by
    dsimp only [s4, g4]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact hcin3
  have h04 : RegEncoding.bit nxt s4 = (RegEncoding.bit a st ^^ RegEncoding.bit b st) := by
    dsimp only [s4, g4]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h03
  have h14 : RegEncoding.bit (nxt + 1) s4 = false := by
    dsimp only [s4, g4]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h13
  have h24 : RegEncoding.bit (nxt + 2) s4 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s4, g4]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega)]; exact h23
  have h34 : RegEncoding.bit (nxt + 3) s4 =
      ((RegEncoding.bit a st ^^ RegEncoding.bit b st) && RegEncoding.bit cin st) := by
    dsimp only [s4, g4]; rw [sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply, sf_bits_apply,
      sf_bits_apply, h33, h03, hcin3, Bool.false_xor]
    cases (RegEncoding.bit a st ^^ RegEncoding.bit b st) <;> cases RegEncoding.bit cin st <;> rfl
  have h05 : RegEncoding.bit nxt s5 =
      (RegEncoding.bit a st ^^ RegEncoding.bit b st ^^ RegEncoding.bit cin st) := by
    dsimp only [s5, g5]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply,
      h04, hcin4]
  have h15 : RegEncoding.bit (nxt + 1) s5 = false := by
    dsimp only [s5, g5]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h14
  have h25 : RegEncoding.bit (nxt + 2) s5 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s5, g5]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h24
  have h35 : RegEncoding.bit (nxt + 3) s5 =
      ((RegEncoding.bit a st ^^ RegEncoding.bit b st) && RegEncoding.bit cin st) := by
    dsimp only [s5, g5]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h34
  have h06 : RegEncoding.bit nxt s6 =
      (RegEncoding.bit a st ^^ RegEncoding.bit b st ^^ RegEncoding.bit cin st) := by
    dsimp only [s6, g6]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h05
  have h16 : RegEncoding.bit (nxt + 1) s6 = (RegEncoding.bit a st && RegEncoding.bit b st) := by
    dsimp only [s6, g6]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply,
      h15, h25, Bool.false_xor]
  have h36 : RegEncoding.bit (nxt + 3) s6 =
      ((RegEncoding.bit a st ^^ RegEncoding.bit b st) && RegEncoding.bit cin st) := by
    dsimp only [s6, g6]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h35
  have h07 : RegEncoding.bit nxt s7 =
      (RegEncoding.bit a st ^^ RegEncoding.bit b st ^^ RegEncoding.bit cin st) := by
    dsimp only [s7, g7]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (by omega)]; exact h06
  have h17 : RegEncoding.bit (nxt + 1) s7 =
      ((RegEncoding.bit a st && RegEncoding.bit b st) ^^
        ((RegEncoding.bit a st ^^ RegEncoding.bit b st) && RegEncoding.bit cin st)) := by
    dsimp only [s7, g7]; rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply,
      h16, h36]
  have r1 := runs_single_and (a := a) (b_w := b) (t := nxt + 2) ⟨hab, by omega, by omega⟩ st h2
  have r2 := runs_single_cx (c := a) (t := nxt) (by omega) s1
  have r3 := runs_single_cx (c := b) (t := nxt) (by omega) s2
  have r4 := runs_single_and (a := nxt) (b_w := cin) (t := nxt + 3) ⟨by omega, by omega, by omega⟩ s3 h33
  have r5 := runs_single_cx (c := cin) (t := nxt) (by omega) s4
  have r6 := runs_single_cx (c := nxt + 2) (t := nxt + 1) (by omega) s5
  have r7 := runs_single_cx (c := nxt + 3) (t := nxt + 1) (by omega) s6
  have hrun : EncodeY.Runs Model.qs p st s7 :=
    (((((r1.append r2).append r3).append r4).append r5).append r6).append r7
  exact ⟨hrun, h07, h17, writesWithin_frame hcl hwrites hrun⟩

/-- Forward-only ripple adder with explicit carry-in wire `cin` producing `(n + 1)`-bit sum. -/
def fwdAddLoop : List ℕ → List ℕ → ℕ → ℕ → KaratRes
  | [], _, cin, nxt => ⟨[], [cin], nxt⟩
  | _, [], cin, nxt => ⟨[], [cin], nxt⟩
  | a :: xs, b :: ys, cin, nxt =>
      let step := fwdFullAdder a b cin nxt (nxt + 1) (nxt + 2) (nxt + 3)
      let rest := fwdAddLoop xs ys (nxt + 1) (nxt + 4)
      ⟨step ++ rest.prog, nxt :: rest.out, rest.next⟩

/-- Forward-only out-of-place adder allocating fresh wires `[base, base + 1 + 4 * n)`. -/
def fwdAdd (xs ys : List ℕ) (base : ℕ) : KaratRes :=
  fwdAddLoop xs ys base (base + 1)

private theorem fwdAddLoop_spec (xs ys : List ℕ) (cin nxt : ℕ)
    (hlen : xs.length = ys.length)
    (hdisj : ∀ q ∈ xs, ∀ r ∈ ys, q ≠ r)
    (hxb : ∀ q ∈ xs, q < nxt) (hyb : ∀ q ∈ ys, q < nxt) (hcin : cin < nxt) :
    let res := fwdAddLoop xs ys cin nxt
    res.next = nxt + 4 * xs.length ∧
    res.out.length = xs.length + 1 ∧
    res.out.Nodup ∧
    (∀ q ∈ res.out, q = cin ∨ (nxt ≤ q ∧ q < res.next)) ∧
    res.prog.Pure ∧
    (∀ o ∈ res.prog, FwdPosCl o) ∧
    Within (fun q => q ∈ xs ++ ys ∨ q = cin ∨ (nxt ≤ q ∧ q < res.next)) res.prog ∧
    WritesWithin (fun q => nxt ≤ q ∧ q < res.next) res.prog ∧
    ∀ st : Model.qs.Basis, CleanRange nxt res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u =
        bitsVal xs st + bitsVal ys st + (if RegEncoding.bit cin st then 1 else 0) ∧
      FramePreserves (fun q => ¬ (nxt ≤ q ∧ q < res.next)) st u := by
  induction xs generalizing ys cin nxt with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨by simp [fwdAddLoop], rfl, List.nodup_singleton cin, ?_, pure_nil,
        by simp [fwdAddLoop], within_nil _, writesWithin_nil _, fun st _ => ?_⟩
      · intro q hq; exact Or.inl (List.mem_singleton.mp hq)
      · exact ⟨⟨LowerGateClass.evalL_id _, trivial, trivial⟩, by simp [fwdAddLoop, bitsVal],
          framePreserves_refl _ _⟩
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hab : a ≠ b := hdisj a List.mem_cons_self b List.mem_cons_self
      have ha : a < nxt := hxb a List.mem_cons_self
      have hb : b < nxt := hyb b List.mem_cons_self
      have hdisj' : ∀ q ∈ xs, ∀ r ∈ ys, q ≠ r := fun q hq r hr =>
        hdisj q (List.mem_cons_of_mem a hq) r (List.mem_cons_of_mem b hr)
      have hxb' : ∀ q ∈ xs, q < nxt + 4 := fun q hq => by
        have := hxb q (List.mem_cons_of_mem a hq); omega
      have hyb' : ∀ q ∈ ys, q < nxt + 4 := fun q hq => by
        have := hyb q (List.mem_cons_of_mem b hq); omega
      obtain ⟨sp, sf, sw, swr, srun⟩ := fwdFullAdder_spec a b cin nxt hab ha hb hcin
      obtain ⟨rnext, rlen, rnd, rrng, rp, rf, rw_, rwr, rrun⟩ :=
        ih ys (nxt + 1) (nxt + 4) hlen' hdisj' hxb' hyb' (by omega)
      let res := fwdAddLoop (a :: xs) (b :: ys) cin nxt
      have hlenCons : (a :: xs).length = xs.length + 1 := rfl
      have hresNextEq : res.next = (fwdAddLoop xs ys (nxt + 1) (nxt + 4)).next := rfl
      have hresNextRaw : (fwdAddLoop (a :: xs) (b :: ys) cin nxt).next = res.next := rfl
      have hnextEq : res.next = nxt + 4 * (a :: xs).length := by
        rw [hresNextEq, rnext, hlenCons]; omega
      have hrngGt : ∀ q ∈ (fwdAddLoop xs ys (nxt + 1) (nxt + 4)).out,
          nxt < q ∧ q < res.next := by
        intro q hq
        rcases rrng q hq with rfl | ⟨h1, h2⟩
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      have houtNd : res.out.Nodup :=
        List.nodup_cons.mpr ⟨fun hm => by have := (hrngGt nxt hm).1; omega, rnd⟩
      have houtRng : ∀ q ∈ res.out, q = cin ∨ (nxt ≤ q ∧ q < res.next) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact Or.inr ⟨le_rfl, by omega⟩
        · have := hrngGt q hm; exact Or.inr ⟨by omega, this.2⟩
      have hwithinFull : Within (fun q => q ∈ (a :: xs) ++ (b :: ys) ∨ q = cin ∨
          (nxt ≤ q ∧ q < res.next)) res.prog := by
        refine within_append (within_mono ?_ sw) (within_mono ?_ rw_)
        · intro q hq
          rcases hq with hm | ⟨h1, h2⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h1, by omega⟩)
        · intro q hq
          rcases hq with hm | rfl | ⟨h1, h2⟩
          · simp only [List.mem_append] at hm
            rcases hm with hx | hy
            · exact Or.inl (List.mem_append_left _ (List.mem_cons_of_mem a hx))
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem b hy))
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      have hwritesFull : WritesWithin (fun q => nxt ≤ q ∧ q < res.next) res.prog :=
        writesWithin_append
          (writesWithin_mono (fun q hq => ⟨hq.1, by omega⟩) swr)
          (writesWithin_mono (fun q hq => ⟨by omega, hq.2⟩) rwr)
      have hfwdFull : ∀ o ∈ res.prog, FwdPosCl o := by
        intro o ho; rcases List.mem_append.mp ho with h1 | h2; exact sf o h1; exact rf o h2
      have hclFull : ∀ o ∈ res.prog, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwdFull o ho))
      have houtLen : res.out.length = (a :: xs).length + 1 := by
        show (nxt :: (fwdAddLoop xs ys (nxt + 1) (nxt + 4)).out).length = (a :: xs).length + 1
        rw [List.length_cons, rlen, List.length_cons]
      refine ⟨hnextEq, houtLen, houtNd, houtRng,
        pure_append sp rp, hfwdFull, hwithinFull, hwritesFull, fun st hc => ?_⟩
      obtain ⟨r1, hbitS, hbitC, hfr1⟩ := srun st (cleanRange_mono le_rfl (by omega) hc)
      let st1 := sf_runB (fwdFullAdder a b cin nxt (nxt + 1) (nxt + 2) (nxt + 3)) st
      have hc1 : CleanRange (nxt + 4) res.next st1 := by
        intro q hq1 hq2
        exact (hfr1 q (by omega)).trans (hc q (by omega) hq2)
      obtain ⟨r2, hval2, hfr2⟩ := rrun st1 hc1
      have hrun := r1.append r2
      have huEq : sf_runB res.prog st = sf_runB (fwdAddLoop xs ys (nxt + 1) (nxt + 4)).prog st1 :=
        sf_runB_append _ _ st
      rw [← huEq] at hrun hval2 hfr2
      let u := sf_runB res.prog st
      have hxs1 : bitsVal xs st1 = bitsVal xs st :=
        bitsVal_congr (fun q hq => hfr1 q (by have := hxb q (List.mem_cons_of_mem a hq); omega))
      have hys1 : bitsVal ys st1 = bitsVal ys st :=
        bitsVal_congr (fun q hq => hfr1 q (by have := hyb q (List.mem_cons_of_mem b hq); omega))
      have hsEq : RegEncoding.bit nxt u = RegEncoding.bit nxt st1 := hfr2 nxt (by omega)
      have hval : bitsVal res.out u =
          bitsVal (a :: xs) st + bitsVal (b :: ys) st + (if RegEncoding.bit cin st then 1 else 0) := by
        change (if RegEncoding.bit nxt u then 1 else 0) +
            2 * bitsVal (fwdAddLoop xs ys (nxt + 1) (nxt + 4)).out u = _
        rw [hsEq, hbitS, hval2, hxs1, hys1, hbitC]
        have hba := fullAdder_bool_arith (RegEncoding.bit a st) (RegEncoding.bit b st)
          (RegEncoding.bit cin st)
        simp only [bitsVal]
        omega
      exact ⟨hrun, hval, writesWithin_frame hclFull hwritesFull hrun⟩

private theorem fwdAdd_spec (xs ys : List ℕ) (base : ℕ)
    (hlen : xs.length = ys.length)
    (hdisj : ∀ q ∈ xs, ∀ r ∈ ys, q ≠ r)
    (hbnd : ∀ q ∈ xs ++ ys, q < base) :
    let res := fwdAdd xs ys base
    res.next = base + 1 + 4 * xs.length ∧
    res.out.length = xs.length + 1 ∧
    FwdStep (fun q => q ∈ xs ++ ys) base res ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = bitsVal xs st + bitsVal ys st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  intro res
  have hxb : ∀ q ∈ xs, q < base + 1 := fun q hq => by
    have := hbnd q (List.mem_append_left _ hq); omega
  have hyb : ∀ q ∈ ys, q < base + 1 := fun q hq => by
    have := hbnd q (List.mem_append_right _ hq); omega
  obtain ⟨rnext, rlen, rnd, rrng, rp, rf, rw_, rwr, rrun⟩ :=
    fwdAddLoop_spec xs ys base (base + 1) hlen hdisj hxb hyb (by omega)
  have hresEq : res.next = (fwdAddLoop xs ys base (base + 1)).next := rfl
  have hstep : FwdStep (fun q => q ∈ xs ++ ys) base res :=
    ⟨by omega, rnd,
      fun q hq => by rcases rrng q hq with rfl | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩,
      rp, rf,
      within_mono (fun q hq => by
        rcases hq with hm | rfl | ⟨h1, h2⟩
        · exact Or.inl hm
        · exact Or.inr ⟨le_rfl, by omega⟩
        · exact Or.inr ⟨by omega, h2⟩) rw_,
      writesWithin_mono (fun q hq => ⟨by omega, hq.2⟩) rwr⟩
  refine ⟨rnext, rlen, hstep, fun st hc => ?_⟩
  obtain ⟨hrun, hval, _⟩ := rrun st (cleanRange_mono (by omega) le_rfl hc)
  have hcin0 : RegEncoding.bit base st = false := hc base le_rfl (by omega)
  rw [hcin0] at hval
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hval
  exact ⟨hrun, hval, writesWithin_frame hstep.cl hstep.writes hrun⟩

/-- Forward-only out-of-place bitwise-NOT copy (`out[i] = !ys[i]`, writing `[base, base + n)`). -/
def fwdNotCopy : List ℕ → ℕ → KaratRes
  | [], base => ⟨[], [], base⟩
  | q :: rest, base =>
      let r := fwdNotCopy rest (base + 1)
      ⟨[NOp.x base, NOp.cx q base] ++ r.prog, base :: r.out, r.next⟩

private theorem fwdNotCopy_spec (ys : List ℕ) (base : ℕ) (hbnd : ∀ q ∈ ys, q < base) :
    let res := fwdNotCopy ys base
    res.next = base + ys.length ∧
    res.out.length = ys.length ∧
    FwdStep (fun q => q ∈ ys) base res ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = 2 ^ ys.length - 1 - bitsVal ys st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  induction ys generalizing base with
  | nil =>
    refine ⟨by simp [fwdNotCopy], rfl,
      ⟨le_rfl, List.nodup_nil, by simp [fwdNotCopy], pure_nil, by simp [fwdNotCopy],
        within_nil _, writesWithin_nil _⟩,
      fun st _ => ⟨⟨LowerGateClass.evalL_id _, trivial, trivial⟩, rfl, framePreserves_refl _ _⟩⟩
  | cons q rest ih =>
    have hq : q < base := hbnd q List.mem_cons_self
    have hrest : ∀ r ∈ rest, r < base + 1 := fun r hr => by
      have := hbnd r (List.mem_cons_of_mem q hr); omega
    obtain ⟨rnext, rlen, rstep, rrun⟩ := ih (base + 1) hrest
    let res := fwdNotCopy (q :: rest) base
    have hlenCons : (q :: rest).length = rest.length + 1 := rfl
    have hresNextEq : res.next = (fwdNotCopy rest (base + 1)).next := rfl
    have hresNextRaw : (fwdNotCopy (q :: rest) base).next = res.next := rfl
    have hnextEq : res.next = base + (q :: rest).length := by
      rw [hresNextEq, rnext, hlenCons]; omega
    have hstep : FwdStep (fun w => w ∈ q :: rest) base res := by
      refine ⟨by omega, ?_, ?_, pure_append (pure_cons trivial (pure_cons trivial pure_nil)) rstep.pure,
        ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun hm => by have := (rstep.outRange base hm).1; omega, rstep.outNodup⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact ⟨le_rfl, by omega⟩
        · have := rstep.outRange w hm; exact ⟨by omega, this.2⟩
      · intro o ho
        rcases List.mem_append.mp ho with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · trivial
          · show q ≠ base; omega
        · exact rstep.fwd o h2
      · refine within_append ?_ (within_mono (fun w hw => by
          rcases hw with hm | ⟨h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem q hm)
          · exact Or.inr ⟨by omega, h2⟩) rstep.within)
        intro o ho w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · simp only [NOp.qubits, List.mem_singleton] at hw; subst hw; exact Or.inr ⟨le_rfl, by omega⟩
        · simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact Or.inl List.mem_cons_self
          · exact Or.inr ⟨le_rfl, by omega⟩
      · refine writesWithin_append ?_ (writesWithin_mono (fun w hw => ⟨by omega, hw.2⟩) rstep.writes)
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> (dsimp only [sf_tgt]; exact ⟨le_rfl, by omega⟩)
    have houtLen : res.out.length = (q :: rest).length := by
      show (base :: (fwdNotCopy rest (base + 1)).out).length = (q :: rest).length
      rw [List.length_cons, rlen, List.length_cons]
    refine ⟨hnextEq, houtLen, hstep, fun st hc => ?_⟩
    let st1 := sf_stepB (.x base) st
    let st2 := sf_stepB (.cx q base) st1
    have r1 := runs_single_x base st
    have r2 := runs_single_cx (c := q) (t := base) (by omega) st1
    have r12 : EncodeY.Runs Model.qs [NOp.x base, NOp.cx q base] st st2 := r1.append r2
    have hbitBase : RegEncoding.bit base st2 = !RegEncoding.bit q st := by
      have hb0 : RegEncoding.bit base st = false := hc base le_rfl (by omega)
      have hq1 : RegEncoding.bit q st1 = RegEncoding.bit q st := by
        dsimp only [st1]; rw [sf_bit_stepB, sf_stepF_x, Function.update_of_ne (by omega)]; rfl
      have hb1 : RegEncoding.bit base st1 = true := by
        dsimp only [st1]; rw [sf_bit_stepB, sf_stepF_x, Function.update_self, sf_bits_apply, hb0]; rfl
      dsimp only [st2]
      rw [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply, sf_bits_apply, hb1, hq1]
      cases RegEncoding.bit q st <;> rfl
    have hfr12 : FramePreserves (fun w => w ≠ base) st st2 := by
      intro w hw
      dsimp only [st2, st1]
      rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne hw, sf_bits_apply,
        sf_bit_stepB, sf_stepF_x, Function.update_of_ne hw, sf_bits_apply]
    have hc2 : CleanRange (base + 1) res.next st2 := fun w hw1 hw2 =>
      (hfr12 w (by omega)).trans (hc w (by omega) hw2)
    obtain ⟨rRest, hvalRest, hfrRest⟩ := rrun st2 hc2
    have hrun := r12.append rRest
    have huEq : sf_runB res.prog st = sf_runB (fwdNotCopy rest (base + 1)).prog st2 :=
      sf_runB_append _ _ st
    rw [← huEq] at hrun hvalRest hfrRest
    let u := sf_runB res.prog st
    have hrestEq : bitsVal rest st2 = bitsVal rest st :=
      bitsVal_congr (fun w hw => hfr12 w (by have := hbnd w (List.mem_cons_of_mem q hw); omega))
    have hbaseU : RegEncoding.bit base u = !RegEncoding.bit q st :=
      (hfrRest base (by omega)).trans hbitBase
    have hval : bitsVal res.out u = 2 ^ (q :: rest).length - 1 - bitsVal (q :: rest) st := by
      change (if RegEncoding.bit base u then 1 else 0) +
          2 * bitsVal (fwdNotCopy rest (base + 1)).out u = _
      rw [hbaseU, hvalRest, hrestEq]
      have hlt := bitsVal_lt rest st
      have hpos := Nat.two_pow_pos rest.length
      simp only [bitsVal, List.length_cons, Nat.pow_succ]
      cases RegEncoding.bit q st <;> simp <;> omega
    exact ⟨hrun, hval, writesWithin_frame hstep.cl hstep.writes hrun⟩

/-- Forward-only out-of-place two's-complement subtractor (`out = xs - ys` when `ys ≤ xs`). -/
def fwdSub (xs ys : List ℕ) (base : ℕ) : KaratRes :=
  let rNot := fwdNotCopy ys base
  let cin := rNot.next
  let rAdd := fwdAddLoop xs rNot.out cin (cin + 1)
  ⟨rNot.prog ++ [NOp.x cin] ++ rAdd.prog, rAdd.out.take xs.length, rAdd.next⟩

private theorem fwdSub_spec (xs ys : List ℕ) (base : ℕ)
    (hlen : xs.length = ys.length) (hbnd : ∀ q ∈ xs ++ ys, q < base) :
    let res := fwdSub xs ys base
    res.out.length = xs.length ∧
    FwdStep (fun q => q ∈ xs ++ ys) base res ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st → bitsVal ys st ≤ bitsVal xs st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = bitsVal xs st - bitsVal ys st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  intro res
  let rNot := fwdNotCopy ys base
  let cin := rNot.next
  let rAdd := fwdAddLoop xs rNot.out cin (cin + 1)
  have hyb : ∀ q ∈ ys, q < base := fun q hq => hbnd q (List.mem_append_right _ hq)
  obtain ⟨rnNext, rnLen, rnStep, rnRun⟩ := fwdNotCopy_spec ys base hyb
  have hrNotNextDef : rNot.next = (fwdNotCopy ys base).next := rfl
  have hrNotNext : rNot.next = base + ys.length := rnNext
  have hcinEq : cin = rNot.next := rfl
  have hdisj : ∀ q ∈ xs, ∀ r ∈ rNot.out, q ≠ r := fun q hq r hr => by
    have := hbnd q (List.mem_append_left _ hq)
    have := (rnStep.outRange r hr).1
    omega
  have hxb : ∀ q ∈ xs, q < cin + 1 := fun q hq => by
    have := hbnd q (List.mem_append_left _ hq); have := rnStep.le; omega
  have hnyb : ∀ q ∈ rNot.out, q < cin + 1 := fun q hq => by
    have := (rnStep.outRange q hq).2; omega
  obtain ⟨raNext, raLen, raNd, raRng, raP, raF, raW, raWr, raRun⟩ :=
    fwdAddLoop_spec xs rNot.out cin (cin + 1) (by rw [hlen, rnLen]) hdisj hxb hnyb (by omega)
  have hrAddNextDef : rAdd.next = (fwdAddLoop xs rNot.out cin (cin + 1)).next := rfl
  have hrAddNext : rAdd.next = cin + 1 + 4 * xs.length := raNext
  have hrAddOutLen : rAdd.out.length = xs.length + 1 := raLen
  have hcinLe : base ≤ cin := rnStep.le
  have hresNext : res.next = rAdd.next := rfl
  have hstep : FwdStep (fun q => q ∈ xs ++ ys) base res := by
    refine ⟨by omega, ?_, ?_, pure_append (pure_append rnStep.pure (pure_cons trivial pure_nil)) raP,
      ?_, ?_, ?_⟩
    · exact nodup_take raNd xs.length
    · intro q hq
      rcases raRng q (List.mem_of_mem_take hq) with rfl | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    · intro o ho
      rcases List.mem_append.mp ho with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact rnStep.fwd o h11
        · rw [List.mem_singleton.mp h12]; trivial
      · exact raF o h2
    · refine within_append (within_append (within_mono (fun q hq => by
          rcases hq with hm | ⟨h1, h2⟩
          · exact Or.inl (List.mem_append_right _ hm)
          · exact Or.inr ⟨h1, by omega⟩) rnStep.within)
        (within_cons (fun q hq => by
          simp only [NOp.qubits, List.mem_singleton] at hq; subst hq; exact Or.inr ⟨hcinLe, by omega⟩)
          (within_nil _)))
        (within_mono (fun q hq => by
          rcases hq with hm | rfl | ⟨h1, h2⟩
          · rcases List.mem_append.mp hm with hx | hny
            · exact Or.inl (List.mem_append_left _ hx)
            · have := rnStep.outRange q hny; exact Or.inr ⟨this.1, by omega⟩
          · exact Or.inr ⟨hcinLe, by omega⟩
          · exact Or.inr ⟨by omega, h2⟩) raW)
    · refine writesWithin_append (writesWithin_append
        (writesWithin_mono (fun q hq => ⟨hq.1, by omega⟩) rnStep.writes)
        (writesWithin_cons (by dsimp only [sf_tgt]; exact ⟨hcinLe, by omega⟩) (writesWithin_nil _)))
        (writesWithin_mono (fun q hq => ⟨by omega, hq.2⟩) raWr)
  have htakeLen : res.out.length = xs.length := by
    change (rAdd.out.take xs.length).length = xs.length
    exact List.length_take_of_le (by omega)
  refine ⟨htakeLen, hstep, fun st hc hle => ?_⟩
  obtain ⟨r1, hvalNot, hfr1⟩ := rnRun st (cleanRange_mono le_rfl (by omega) hc)
  let st1 := sf_runB rNot.prog st
  have hcin1 : RegEncoding.bit cin st1 = false :=
    (hfr1 cin (by omega)).trans (hc cin hcinLe (by omega))
  let st2 := sf_stepB (.x cin) st1
  have r2 := runs_single_x cin st1
  have hcin2 : RegEncoding.bit cin st2 = true := by
    dsimp only [st2]; rw [sf_bit_stepB, sf_stepF_x, Function.update_self, sf_bits_apply, hcin1]; rfl
  have hc2 : CleanRange (cin + 1) res.next st2 := fun q hq1 hq2 => by
    have hqne : q ≠ cin := by omega
    have hs2 : RegEncoding.bit q st2 = RegEncoding.bit q st1 := by
      dsimp only [st2]; rw [sf_bit_stepB, sf_stepF_x, Function.update_of_ne hqne]; rfl
    exact hs2.trans ((hfr1 q (by omega)).trans (hc q (by omega) hq2))
  obtain ⟨r3, hvalAdd, _⟩ := raRun st2 hc2
  have hrun := (r1.append r2).append r3
  have huEq : sf_runB res.prog st = sf_runB rAdd.prog st2 := by
    change sf_runB ((rNot.prog ++ [NOp.x cin]) ++ rAdd.prog) st = _
    rw [sf_runB_append, sf_runB_append]; rfl
  rw [← huEq] at hrun hvalAdd
  let u := sf_runB res.prog st
  have hxs2 : bitsVal xs st2 = bitsVal xs st := by
    refine bitsVal_congr (fun q hq => ?_)
    have hql : q < base := hbnd q (List.mem_append_left _ hq)
    dsimp only [st2]
    rw [sf_bit_stepB, sf_stepF_x, Function.update_of_ne (by omega), sf_bits_apply]
    exact hfr1 q (by omega)
  have hny2 : bitsVal rNot.out st2 = 2 ^ ys.length - 1 - bitsVal ys st := by
    have hsame : bitsVal rNot.out st2 = bitsVal rNot.out st1 := by
      refine bitsVal_congr (fun q hq => ?_)
      have hql := (rnStep.outRange q hq).2
      dsimp only [st2]
      rw [sf_bit_stepB, sf_stepF_x, Function.update_of_ne (by omega), sf_bits_apply]
    rw [hsame, hvalNot]
  rw [hxs2, hny2, hcin2, ← hlen] at hvalAdd
  simp only [ite_true] at hvalAdd
  have hvalAdd' : bitsVal rAdd.out u =
      bitsVal xs st + (2 ^ xs.length - 1 - bitsVal ys st) + 1 := hvalAdd
  have hxsLt := bitsVal_lt xs st
  have hysLt : bitsVal ys st < 2 ^ xs.length := hlen.symm ▸ bitsVal_lt ys st
  have hsumEq : bitsVal rAdd.out u = 2 ^ xs.length + (bitsVal xs st - bitsVal ys st) := by omega
  have hsplit := bitsVal_append (rAdd.out.take xs.length) (rAdd.out.drop xs.length) u
  rw [List.take_append_drop, List.length_take_of_le (by omega), hsumEq] at hsplit
  have htakeLt : bitsVal (rAdd.out.take xs.length) u < 2 ^ xs.length := by
    have := bitsVal_lt (rAdd.out.take xs.length) u
    rwa [List.length_take_of_le (by omega)] at this
  have hdrop1 : bitsVal (rAdd.out.drop xs.length) u = 1 := by
    by_cases h0 : bitsVal (rAdd.out.drop xs.length) u = 0
    · rw [h0, Nat.mul_zero, Nat.add_zero] at hsplit; omega
    · by_cases h1 : bitsVal (rAdd.out.drop xs.length) u = 1
      · exact h1
      · have h2 : 2 ≤ bitsVal (rAdd.out.drop xs.length) u := by omega
        have hbig : 2 * 2 ^ xs.length ≤ 2 ^ xs.length * bitsVal (rAdd.out.drop xs.length) u := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h2
        omega
  rw [hdrop1, Nat.mul_one] at hsplit
  exact ⟨hrun, by change bitsVal (rAdd.out.take xs.length) u = _; omega,
    writesWithin_frame hstep.cl hstep.writes hrun⟩

/-- Forward-only bit-controlled copy (`out[i] = c && xs[i]`, writing `[base, base + n)`). -/
def fwdScaleBit (c : ℕ) : List ℕ → ℕ → KaratRes
  | [], base => ⟨[], [], base⟩
  | q :: rest, base =>
      let r := fwdScaleBit c rest (base + 1)
      ⟨NOp.and c q base true true :: r.prog, base :: r.out, r.next⟩

private theorem fwdScaleBit_spec (c : ℕ) (xs : List ℕ) (base : ℕ)
    (hcLt : c < base) (hxb : ∀ q ∈ xs, q < base) (hnot : c ∉ xs) :
    let res := fwdScaleBit c xs base
    res.next = base + xs.length ∧
    res.out.length = xs.length ∧
    FwdStep (fun q => q = c ∨ q ∈ xs) base res ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = (if RegEncoding.bit c st then 1 else 0) * bitsVal xs st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  induction xs generalizing base with
  | nil =>
    refine ⟨by simp [fwdScaleBit], rfl,
      ⟨le_rfl, List.nodup_nil, by simp [fwdScaleBit], pure_nil, by simp [fwdScaleBit],
        within_nil _, writesWithin_nil _⟩,
      fun st _ => ⟨⟨LowerGateClass.evalL_id _, trivial, trivial⟩, by simp [fwdScaleBit, bitsVal],
        framePreserves_refl _ _⟩⟩
  | cons q rest ih =>
    have hq : q < base := hxb q List.mem_cons_self
    have hcq : c ≠ q := fun e => hnot (e.symm ▸ List.mem_cons_self)
    have hnot' : c ∉ rest := fun hm => hnot (List.mem_cons_of_mem q hm)
    have hxb' : ∀ r ∈ rest, r < base + 1 := fun r hr => by
      have := hxb r (List.mem_cons_of_mem q hr); omega
    obtain ⟨rnext, rlen, rstep, rrun⟩ := ih (base + 1) (by omega) hxb' hnot'
    let res := fwdScaleBit c (q :: rest) base
    have hlenCons : (q :: rest).length = rest.length + 1 := rfl
    have hresNextEq : res.next = (fwdScaleBit c rest (base + 1)).next := rfl
    have hresNextRaw : (fwdScaleBit c (q :: rest) base).next = res.next := rfl
    have hnextEq : res.next = base + (q :: rest).length := by
      rw [hresNextEq, rnext, hlenCons]; omega
    have hstep : FwdStep (fun w => w = c ∨ w ∈ q :: rest) base res := by
      refine ⟨by omega, ?_, ?_, pure_cons trivial rstep.pure, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun hm => by have := (rstep.outRange base hm).1; omega, rstep.outNodup⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact ⟨le_rfl, by omega⟩
        · have := rstep.outRange w hm; exact ⟨by omega, this.2⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | hm
        · exact ⟨hcq, by omega, by omega⟩
        · exact rstep.fwd o hm
      · refine within_cons ?_ (within_mono (fun w hw => by
          rcases hw with (rfl | hm) | ⟨h1, h2⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (List.mem_cons_of_mem q hm))
          · exact Or.inr ⟨by omega, h2⟩) rstep.within)
        intro w hw
        simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr List.mem_cons_self)
        · exact Or.inr ⟨le_rfl, by omega⟩
      · exact writesWithin_cons (by dsimp only [sf_tgt]; exact ⟨le_rfl, by omega⟩)
          (writesWithin_mono (fun w hw => ⟨by omega, hw.2⟩) rstep.writes)
    have houtLen : res.out.length = (q :: rest).length := by
      show (base :: (fwdScaleBit c rest (base + 1)).out).length = (q :: rest).length
      rw [List.length_cons, rlen, List.length_cons]
    refine ⟨hnextEq, houtLen, hstep, fun st hc => ?_⟩
    have hb0 : RegEncoding.bit base st = false := hc base le_rfl (by omega)
    let st1 := sf_stepB (.and c q base true true) st
    have r1 := runs_single_and (a := c) (b_w := q) (t := base) ⟨hcq, by omega, by omega⟩ st hb0
    have hbitBase : RegEncoding.bit base st1 = (RegEncoding.bit c st && RegEncoding.bit q st) := by
      dsimp only [st1]
      rw [sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply, sf_bits_apply,
        sf_bits_apply, hb0, Bool.false_xor]
      cases RegEncoding.bit c st <;> cases RegEncoding.bit q st <;> rfl
    have hfr1 : FramePreserves (fun w => w ≠ base) st st1 := fun w hw => by
      dsimp only [st1]; rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne hw]; rfl
    have hc1 : CleanRange (base + 1) res.next st1 := fun w hw1 hw2 =>
      (hfr1 w (by omega)).trans (hc w (by omega) hw2)
    obtain ⟨rRest, hvalRest, hfrRest⟩ := rrun st1 hc1
    have hrun : EncodeY.Runs Model.qs res.prog st (sf_runB (fwdScaleBit c rest (base + 1)).prog st1) :=
      r1.append rRest
    let u := sf_runB res.prog st
    have huEq : u = sf_runB (fwdScaleBit c rest (base + 1)).prog st1 := rfl
    rw [← huEq] at hrun hvalRest hfrRest
    have hcEq : RegEncoding.bit c st1 = RegEncoding.bit c st := hfr1 c (by omega)
    have hrestEq : bitsVal rest st1 = bitsVal rest st :=
      bitsVal_congr (fun w hw => hfr1 w (by have := hxb w (List.mem_cons_of_mem q hw); omega))
    have hbaseU : RegEncoding.bit base u = (RegEncoding.bit c st && RegEncoding.bit q st) :=
      (hfrRest base (by omega)).trans hbitBase
    have hval : bitsVal res.out u = (if RegEncoding.bit c st then 1 else 0) * bitsVal (q :: rest) st := by
      change (if RegEncoding.bit base u then 1 else 0) +
          2 * bitsVal (fwdScaleBit c rest (base + 1)).out u = _
      rw [hbaseU, hvalRest, hcEq, hrestEq]
      simp only [bitsVal]
      cases RegEncoding.bit c st <;> cases RegEncoding.bit q st <;> simp
    exact ⟨hrun, hval, writesWithin_frame hstep.cl hstep.writes hrun⟩

/-- Base 1×1 forward-only Karatsuba multiplier (`T = 4`, `M = 0`). -/
def karatsubaBaseProg (a0 b0 out0 : ℕ) : NProg :=
  [NOp.and a0 b0 out0 true true]

private def kBind {α β : Type} (x : α) (f : α → β) : β := f x

private theorem kBind_elim {α β : Type} (P : β → Prop) {x : α} {f : α → β}
    (h : ∀ y, y = x → P (f y)) : P (kBind x f) :=
  h x rfl

/-- Fuel-bounded recursive 3-call forward-only `FwdPosCl` Karatsuba multiplier. -/
def karatsubaAux : ℕ → List ℕ → List ℕ → ℕ → KaratRes
  | 0, _, _, base => ⟨[], [], base⟩
  | _ + 1, [], _, base => ⟨[], [], base⟩
  | _ + 1, [a0], [b0], base => ⟨karatsubaBaseProg a0 b0 base, [base, base + 1], base + 2⟩
  | _ + 1, [_], _, base => ⟨[], [], base⟩
  | fuel + 1, a0 :: a1 :: as, b, base =>
      let a := a0 :: a1 :: as
      let n := a.length
      let m := n / 2
      let hi := n - m
      let a_lo := a.take m
      let a_hi := a.drop m
      let b_lo := b.take m
      let b_hi := b.drop m
      kBind (karatsubaAux fuel a_lo b_lo base) fun r0 =>
      kBind (karatsubaAux fuel a_hi b_hi r0.next) fun r2 =>
      kBind (shiftPadWires a_lo 0 hi r2.next) fun sp1 =>
      kBind (fwdAdd sp1.1 a_hi sp1.2) fun r_sa =>
      kBind (shiftPadWires b_lo 0 hi r_sa.next) fun sp2 =>
      kBind (fwdAdd sp2.1 b_hi sp2.2) fun r_sb =>
      kBind (karatsubaAux fuel (r_sa.out.take hi) (r_sb.out.take hi) r_sb.next) fun r_p0 =>
      kBind (fwdScaleBit (gq r_sa.out hi) (r_sb.out.take hi) r_p0.next) fun r_t1 =>
      kBind (fwdScaleBit (gq r_sb.out hi) (r_sa.out.take hi) r_t1.next) fun r_t2 =>
      kBind (fwdAdd r_t1.out r_t2.out r_t2.next) fun r_t12 =>
      kBind (fwdScaleBit (gq r_sa.out hi) [gq r_sb.out hi] r_t12.next) fun r_cc =>
      kBind (shiftPadWires r_p0.out 0 (2 * hi + 1) r_cc.next) fun sp3 =>
      kBind (shiftPadWires r_t12.out hi (2 * hi + 1) sp3.2) fun sp4 =>
      kBind (fwdAdd sp3.1 sp4.1 sp4.2) fun r_m1 =>
      kBind (shiftPadWires r_cc.out (2 * hi) (2 * hi + 2) r_m1.next) fun sp5 =>
      kBind (fwdAdd r_m1.out sp5.1 sp5.2) fun r_pmid =>
      kBind (shiftPadWires r0.out 0 (2 * hi + 2) r_pmid.next) fun sp6 =>
      kBind (shiftPadWires r2.out 0 (2 * hi + 2) sp6.2) fun sp7 =>
      kBind (fwdAdd sp6.1 sp7.1 sp7.2) fun r_z02 =>
      kBind (fwdSub r_pmid.out r_z02.out r_z02.next) fun r_z1 =>
      kBind (shiftPadWires r0.out 0 (2 * n + 3) r_z1.next) fun sp8 =>
      kBind (shiftPadWires r_z1.out m (2 * n + 3) sp8.2) fun sp9 =>
      kBind (fwdAdd sp8.1 sp9.1 sp9.2) fun r_f01 =>
      kBind (shiftPadWires r2.out (2 * m) (2 * n + 4) r_f01.next) fun sp10 =>
      kBind (fwdAdd r_f01.out sp10.1 sp10.2) fun r_tot =>
      KaratRes.mk
        (r0.prog ++ r2.prog ++ r_sa.prog ++ r_sb.prog ++ r_p0.prog ++
         r_t1.prog ++ r_t2.prog ++ r_t12.prog ++ r_cc.prog ++
         r_m1.prog ++ r_pmid.prog ++ r_z02.prog ++ r_z1.prog ++ r_f01.prog ++ r_tot.prog)
        (r_tot.out.take (2 * n)) r_tot.next

/-- Parametric recursive 3-call forward-only Karatsuba multiplier builder. -/
def karatsubaBuild (a b : List ℕ) (base : ℕ) : KaratRes :=
  karatsubaAux a.length a b base

/-- Lowered `NProg` of the parametric recursive 3-call Karatsuba multiplier. -/
def karatsubaProg (a b : List ℕ) (base : ℕ) : NProg :=
  (karatsubaBuild a b base).prog

/-- Clean-return sandwich `karatsubaProg ++ m ++ NProg.adj (karatsubaProg)`. -/
def karatsubaSandwich (a b : List ℕ) (base : ℕ) (m : NProg) : NProg :=
  karatsubaProg a b base ++ m ++ NProg.adj (karatsubaProg a b base)

theorem karatsubaSandwich_single (a0 b0 base : ℕ) (m : NProg) :
    karatsubaSandwich [a0] [b0] base m =
      [NOp.and a0 b0 base true true] ++ m ++ [NOp.andAdj a0 b0 base true true] := rfl

private theorem nat_le_trans {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by omega
private theorem nat_lt_of_lt_le {a b c : ℕ} (h1 : a < b) (h2 : b ≤ c) : a < c := by omega
private theorem nat_ne_of_lt {a b : ℕ} (h : a < b) : a ≠ b := by omega
private theorem nat_ne_of_gt {a b : ℕ} (h : b < a) : a ≠ b := by omega
private theorem nat_not_lt_of_le {a b : ℕ} (h : b ≤ a) : ¬ a < b := by omega
private theorem not_in_range_of_lt {q lo hi : ℕ} (h : q < lo) : ¬ (lo ≤ q ∧ q < hi) := by omega
private theorem nat_le_add_right (a b : ℕ) : a ≤ a + b := by omega
private theorem nat_add_sub_cancel_left (a b : ℕ) : a + b - a = b := by omega
private theorem nat_two_mul (k : ℕ) : 2 * k = k + k := by omega

private theorem nat_mul_lt_sq {a b p : ℕ} (ha : a < p) (hb : b < p) : a * b < p * p := by
  cases p with
  | zero => omega
  | succ k =>
    have h1 : a * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
    have h2 : k * b ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
    have h3 : k * (k + 1) + (k + 1) = (k + 1) * (k + 1) := by ring
    omega

private def KaratSpec (a b : List ℕ) (base : ℕ) (res : KaratRes) : Prop :=
  base + 2 ≤ res.next ∧
  res.out.length = 2 * a.length ∧
  4 ≤ res.prog.tcost ∧
  FwdStep (fun q => q ∈ a ++ b) base res ∧
  ∀ st : Model.qs.Basis, CleanRange base res.next st →
    let u := sf_runB res.prog st
    EncodeY.Runs Model.qs res.prog st u ∧
    bitsVal res.out u = bitsVal a st * bitsVal b st ∧
    FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u

private theorem karatsubaAux_step_of_all
    (P : KaratRes → Prop)
    (fuel a0 a1 : ℕ) (as b : List ℕ) (base : ℕ)
    (h :
      let a := a0 :: a1 :: as
      let n := a.length
      let m := n / 2
      let hi := n - m
      let a_lo := a.take m
      let a_hi := a.drop m
      let b_lo := b.take m
      let b_hi := b.drop m
      ∀ (r0 : KaratRes), r0 = karatsubaAux fuel a_lo b_lo base →
      ∀ (r2 : KaratRes), r2 = karatsubaAux fuel a_hi b_hi r0.next →
      ∀ (sp1 : List ℕ × ℕ), sp1 = shiftPadWires a_lo 0 hi r2.next →
      ∀ (r_sa : KaratRes), r_sa = fwdAdd sp1.1 a_hi sp1.2 →
      ∀ (sp2 : List ℕ × ℕ), sp2 = shiftPadWires b_lo 0 hi r_sa.next →
      ∀ (r_sb : KaratRes), r_sb = fwdAdd sp2.1 b_hi sp2.2 →
      ∀ (r_p0 : KaratRes), r_p0 = karatsubaAux fuel (r_sa.out.take hi) (r_sb.out.take hi) r_sb.next →
      ∀ (r_t1 : KaratRes), r_t1 = fwdScaleBit (gq r_sa.out hi) (r_sb.out.take hi) r_p0.next →
      ∀ (r_t2 : KaratRes), r_t2 = fwdScaleBit (gq r_sb.out hi) (r_sa.out.take hi) r_t1.next →
      ∀ (r_t12 : KaratRes), r_t12 = fwdAdd r_t1.out r_t2.out r_t2.next →
      ∀ (r_cc : KaratRes), r_cc = fwdScaleBit (gq r_sa.out hi) [gq r_sb.out hi] r_t12.next →
      ∀ (sp3 : List ℕ × ℕ), sp3 = shiftPadWires r_p0.out 0 (2 * hi + 1) r_cc.next →
      ∀ (sp4 : List ℕ × ℕ), sp4 = shiftPadWires r_t12.out hi (2 * hi + 1) sp3.2 →
      ∀ (r_m1 : KaratRes), r_m1 = fwdAdd sp3.1 sp4.1 sp4.2 →
      ∀ (sp5 : List ℕ × ℕ), sp5 = shiftPadWires r_cc.out (2 * hi) (2 * hi + 2) r_m1.next →
      ∀ (r_pmid : KaratRes), r_pmid = fwdAdd r_m1.out sp5.1 sp5.2 →
      ∀ (sp6 : List ℕ × ℕ), sp6 = shiftPadWires r0.out 0 (2 * hi + 2) r_pmid.next →
      ∀ (sp7 : List ℕ × ℕ), sp7 = shiftPadWires r2.out 0 (2 * hi + 2) sp6.2 →
      ∀ (r_z02 : KaratRes), r_z02 = fwdAdd sp6.1 sp7.1 sp7.2 →
      ∀ (r_z1 : KaratRes), r_z1 = fwdSub r_pmid.out r_z02.out r_z02.next →
      ∀ (sp8 : List ℕ × ℕ), sp8 = shiftPadWires r0.out 0 (2 * n + 3) r_z1.next →
      ∀ (sp9 : List ℕ × ℕ), sp9 = shiftPadWires r_z1.out m (2 * n + 3) sp8.2 →
      ∀ (r_f01 : KaratRes), r_f01 = fwdAdd sp8.1 sp9.1 sp9.2 →
      ∀ (sp10 : List ℕ × ℕ), sp10 = shiftPadWires r2.out (2 * m) (2 * n + 4) r_f01.next →
      ∀ (r_tot : KaratRes), r_tot = fwdAdd r_f01.out sp10.1 sp10.2 →
      P ⟨r0.prog ++ r2.prog ++ r_sa.prog ++ r_sb.prog ++ r_p0.prog ++
         r_t1.prog ++ r_t2.prog ++ r_t12.prog ++ r_cc.prog ++
         r_m1.prog ++ r_pmid.prog ++ r_z02.prog ++ r_z1.prog ++ r_f01.prog ++ r_tot.prog,
         r_tot.out.take (2 * n), r_tot.next⟩) :
    P (karatsubaAux (fuel + 1) (a0 :: a1 :: as) b base) := by
  unfold karatsubaAux
  apply kBind_elim P; intro r0 hr0
  apply kBind_elim P; intro r2 hr2
  apply kBind_elim P; intro sp1 hsp1
  apply kBind_elim P; intro r_sa hrsa
  apply kBind_elim P; intro sp2 hsp2
  apply kBind_elim P; intro r_sb hrsb
  apply kBind_elim P; intro r_p0 hrp0
  apply kBind_elim P; intro r_t1 hrt1
  apply kBind_elim P; intro r_t2 hrt2
  apply kBind_elim P; intro r_t12 hrt12
  apply kBind_elim P; intro r_cc hrcc
  apply kBind_elim P; intro sp3 hsp3
  apply kBind_elim P; intro sp4 hsp4
  apply kBind_elim P; intro r_m1 hrm1
  apply kBind_elim P; intro sp5 hsp5
  apply kBind_elim P; intro r_pmid hrpmid
  apply kBind_elim P; intro sp6 hsp6
  apply kBind_elim P; intro sp7 hsp7
  apply kBind_elim P; intro r_z02 hrz02
  apply kBind_elim P; intro r_z1 hrz1
  apply kBind_elim P; intro sp8 hsp8
  apply kBind_elim P; intro sp9 hsp9
  apply kBind_elim P; intro r_f01 hrf01
  apply kBind_elim P; intro sp10 hsp10
  apply kBind_elim P; intro r_tot hrtot
  exact h r0 hr0 r2 hr2 sp1 hsp1 r_sa hrsa sp2 hsp2 r_sb hrsb
    r_p0 hrp0 r_t1 hrt1 r_t2 hrt2 r_t12 hrt12 r_cc hrcc
    sp3 hsp3 sp4 hsp4 r_m1 hrm1 sp5 hsp5 r_pmid hrpmid
    sp6 hsp6 sp7 hsp7 r_z02 hrz02 r_z1 hrz1
    sp8 hsp8 sp9 hsp9 r_f01 hrf01 sp10 hsp10 r_tot hrtot

set_option maxHeartbeats 800000 in
private theorem karatsubaAux_spec (fuel : ℕ) (a b : List ℕ) (base : ℕ)
    (hfuel : a.length ≤ fuel) (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base) :
    let res := karatsubaAux fuel a b base
    base + 2 ≤ res.next ∧
    res.out.length = 2 * a.length ∧
    4 ≤ res.prog.tcost ∧
    FwdStep (fun q => q ∈ a ++ b) base res ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = bitsVal a st * bitsVal b st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  induction fuel generalizing a b base with
  | zero => omega
  | succ fuel ih =>
    cases a with
    | nil => simp only [List.length_nil] at hpos; omega
    | cons a0 rest =>
      cases rest with
      | nil =>
        cases b with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons b0 brest =>
          cases brest with
          | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
          | nil =>
            have hab : a0 ≠ b0 := by
              rw [List.nodup_append] at hnd
              exact hnd.2.2 a0 List.mem_cons_self b0 List.mem_cons_self
            have ha0 : a0 < base := hbnd a0 (by simp)
            have hb0 : b0 < base := hbnd b0 (by simp)
            have hstep : FwdStep (fun q => q ∈ [a0] ++ [b0]) base
                ⟨karatsubaBaseProg a0 b0 base, [base, base + 1], base + 2⟩ := by
              refine ⟨by change base ≤ base + 2; omega, ?_, ?_, pure_cons trivial pure_nil, ?_, ?_, ?_⟩
              · rw [List.nodup_cons]; exact ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩
              · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                change base ≤ q ∧ q < base + 2
                rcases hq with rfl | rfl <;> omega
              · intro o ho; rw [List.mem_singleton.mp ho]; exact ⟨hab, by omega, by omega⟩
              · refine within_cons ?_ (within_nil _)
                intro q hq
                simp only [NOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
                change q ∈ [a0] ++ [b0] ∨ (base ≤ q ∧ q < base + 2)
                rcases hq with rfl | rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inl (by simp)
                · exact Or.inr ⟨le_rfl, by omega⟩
              · exact writesWithin_cons (by dsimp only [sf_tgt]; exact ⟨le_rfl, by omega⟩) (writesWithin_nil _)
            refine ⟨le_rfl, rfl, le_rfl, hstep, fun st hc => ?_⟩
            change CleanRange base (base + 2) st at hc
            have h0 : RegEncoding.bit base st = false := hc base le_rfl (by omega)
            have h1 : RegEncoding.bit (base + 1) st = false := hc (base + 1) (by omega) (by omega)
            have hrun := runs_single_and (a := a0) (b_w := b0) (t := base)
              ⟨hab, by omega, by omega⟩ st h0
            let u := sf_stepB (.and a0 b0 base true true) st
            have hu0 : RegEncoding.bit base u = (RegEncoding.bit a0 st && RegEncoding.bit b0 st) := by
              dsimp only [u]
              rw [sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply, sf_bits_apply,
                sf_bits_apply, h0, Bool.false_xor]
              cases RegEncoding.bit a0 st <;> cases RegEncoding.bit b0 st <;> rfl
            have hu1 : RegEncoding.bit (base + 1) u = false := by
              dsimp only [u]
              rw [sf_bit_stepB, sf_stepF_and, Function.update_of_ne (by omega), sf_bits_apply]
              exact h1
            have hval : bitsVal [base, base + 1] u = bitsVal [a0] st * bitsVal [b0] st := by
              simp only [bitsVal, hu0, hu1, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
              cases RegEncoding.bit a0 st <;> cases RegEncoding.bit b0 st <;> rfl
            exact ⟨hrun, hval, writesWithin_frame hstep.cl hstep.writes hrun⟩
      | cons a1 as =>
        change KaratSpec (a0 :: a1 :: as) b base (karatsubaAux (fuel + 1) (a0 :: a1 :: as) b base)
        refine karatsubaAux_step_of_all (KaratSpec (a0 :: a1 :: as) b base) fuel a0 a1 as b base ?_
        intro a n m hi a_lo a_hi b_lo b_hi
          r0 hr0 r2 hr2 sp1 hsp1 r_sa hrsa sp2 hsp2 r_sb hrsb
          r_p0 hrp0 r_t1 hrt1 r_t2 hrt2 r_t12 hrt12 r_cc hrcc
          sp3 hsp3 sp4 hsp4 r_m1 hrm1 sp5 hsp5 r_pmid hrpmid
          sp6 hsp6 sp7 hsp7 r_z02 hrz02 r_z1 hrz1
          sp8 hsp8 sp9 hsp9 r_f01 hrf01 sp10 hsp10 r_tot hrtot
        have hnDef : n = a.length := rfl
        have hmDef : m = n / 2 := rfl
        have hhiDef : hi = n - m := rfl
        have hnf : n ≤ fuel + 1 := hfuel
        have hbn : b.length = n := hlen.symm
        have hn2 : 2 ≤ n := by change 2 ≤ (a0 :: a1 :: as).length; simp only [List.length_cons]; omega
        have hmPos : 1 ≤ m := by omega
        have hhiPos : 1 ≤ hi := by omega
        have hmLt : m < n := by omega
        have hhiLt : hi < n := by omega
        have hmLeHi : m ≤ hi := by omega
        have haLoLen : a_lo.length = m := List.length_take_of_le (by omega)
        have haHiLen : a_hi.length = hi := by rw [hhiDef, hnDef]; exact List.length_drop
        have hbLoLen : b_lo.length = m := List.length_take_of_le (by omega)
        have hbHiLen : b_hi.length = hi := by rw [hhiDef, ← hbn]; exact List.length_drop
        have hndAB := List.nodup_append.mp hnd
        have hndA : a_lo.Nodup ∧ a_hi.Nodup ∧ ∀ u ∈ a_lo, ∀ v ∈ a_hi, u ≠ v :=
          List.nodup_append.mp (by rw [show a_lo ++ a_hi = a from List.take_append_drop m a]; exact hndAB.1)
        have hndB : b_lo.Nodup ∧ b_hi.Nodup ∧ ∀ u ∈ b_lo, ∀ v ∈ b_hi, u ≠ v :=
          List.nodup_append.mp (by rw [show b_lo ++ b_hi = b from List.take_append_drop m b]; exact hndAB.2.1)
        have hndLo : (a_lo ++ b_lo).Nodup :=
          List.nodup_append.mpr ⟨hndA.1, hndB.1, fun u hu v hv =>
            hndAB.2.2 u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv)⟩
        have hndHi : (a_hi ++ b_hi).Nodup :=
          List.nodup_append.mpr ⟨hndA.2.1, hndB.2.1, fun u hu v hv =>
            hndAB.2.2 u (List.mem_of_mem_drop hu) v (List.mem_of_mem_drop hv)⟩
        have hbndLo : ∀ q ∈ a_lo ++ b_lo, q < base := fun q hq => by
          rcases List.mem_append.mp hq with h1 | h2
          · exact hbnd q (List.mem_append_left _ (List.mem_of_mem_take h1))
          · exact hbnd q (List.mem_append_right _ (List.mem_of_mem_take h2))
        -- Step 1: r0 = karatsubaAux fuel a_lo b_lo base
        have h0' := ih a_lo b_lo base (by rw [haLoLen]; omega) (by rw [haLoLen]; exact hmPos)
          (by rw [haLoLen, hbLoLen]) hndLo hbndLo
        rw [← hr0] at h0'
        obtain ⟨h0Next, h0Len, h0T, h0Step, h0Run⟩ := h0'
        clear hr0
        have hb_r0 : base ≤ r0.next := h0Step.le
        -- Step 2: r2 = karatsubaAux fuel a_hi b_hi r0.next
        have hbndHi : ∀ q ∈ a_hi ++ b_hi, q < r0.next := fun q hq => by
          have hqb : q < base := by
            rcases List.mem_append.mp hq with h1 | h2
            · exact hbnd q (List.mem_append_left _ (List.mem_of_mem_drop h1))
            · exact hbnd q (List.mem_append_right _ (List.mem_of_mem_drop h2))
          exact nat_lt_of_lt_le hqb hb_r0
        have h2' := ih a_hi b_hi r0.next (by rw [haHiLen]; omega) (by rw [haHiLen]; exact hhiPos)
          (by rw [haHiLen, hbHiLen]) hndHi hbndHi
        rw [← hr2] at h2'
        obtain ⟨_, h2Len, _, h2Step, h2Run⟩ := h2'
        clear hr2
        have hb_r2 : base ≤ r2.next := nat_le_trans hb_r0 h2Step.le
        -- Step 3: sp1 + r_sa
        have hsp1' := shiftPadWires_spec a_lo 0 hi r2.next (by rw [haLoLen]; omega)
        rw [← hsp1] at hsp1'
        obtain ⟨hsp1Le, hsp1Len, hsp1Sub, hsp1Val⟩ := hsp1'
        clear hsp1
        have hb_sp1 : base ≤ sp1.2 := nat_le_trans hb_r2 hsp1Le
        have hsaDisj : ∀ q ∈ sp1.1, ∀ r ∈ a_hi, q ≠ r := fun q hq r hr => by
          have hrb : r < base := hbnd r (List.mem_append_left _ (List.mem_of_mem_drop hr))
          rcases hsp1Sub q hq with h1 | ⟨h1, _⟩
          · exact hndA.2.2 q h1 r hr
          · exact nat_ne_of_gt (nat_lt_of_lt_le hrb (nat_le_trans hb_r2 h1))
        have hsaBnd : ∀ q ∈ sp1.1 ++ a_hi, q < sp1.2 := fun q hq => by
          rcases List.mem_append.mp hq with h1 | h2
          · rcases hsp1Sub q h1 with h11 | ⟨_, h12⟩
            · exact nat_lt_of_lt_le (hbnd q (List.mem_append_left _ (List.mem_of_mem_take h11))) hb_sp1
            · exact h12
          · exact nat_lt_of_lt_le (hbnd q (List.mem_append_left _ (List.mem_of_mem_drop h2))) hb_sp1
        have hsa' := fwdAdd_spec sp1.1 a_hi sp1.2 (by rw [hsp1Len, haHiLen]) hsaDisj hsaBnd
        rw [← hrsa] at hsa'
        obtain ⟨_, hsaLen, hsaStep, hsaRun⟩ := hsa'
        clear hrsa
        have hb_sa : base ≤ r_sa.next := nat_le_trans hb_sp1 hsaStep.le
        -- Step 4: sp2 + r_sb
        have hsp2' := shiftPadWires_spec b_lo 0 hi r_sa.next (by rw [hbLoLen]; omega)
        rw [← hsp2] at hsp2'
        obtain ⟨hsp2Le, hsp2Len, hsp2Sub, hsp2Val⟩ := hsp2'
        clear hsp2
        have hb_sp2 : base ≤ sp2.2 := nat_le_trans hb_sa hsp2Le
        have hsbDisj : ∀ q ∈ sp2.1, ∀ r ∈ b_hi, q ≠ r := fun q hq r hr => by
          have hrb : r < base := hbnd r (List.mem_append_right _ (List.mem_of_mem_drop hr))
          rcases hsp2Sub q hq with h1 | ⟨h1, _⟩
          · exact hndB.2.2 q h1 r hr
          · exact nat_ne_of_gt (nat_lt_of_lt_le hrb (nat_le_trans hb_sa h1))
        have hsbBnd : ∀ q ∈ sp2.1 ++ b_hi, q < sp2.2 := fun q hq => by
          rcases List.mem_append.mp hq with h1 | h2
          · rcases hsp2Sub q h1 with h11 | ⟨_, h12⟩
            · exact nat_lt_of_lt_le (hbnd q (List.mem_append_right _ (List.mem_of_mem_take h11))) hb_sp2
            · exact h12
          · exact nat_lt_of_lt_le (hbnd q (List.mem_append_right _ (List.mem_of_mem_drop h2))) hb_sp2
        have hsb' := fwdAdd_spec sp2.1 b_hi sp2.2 (by rw [hsp2Len, hbHiLen]) hsbDisj hsbBnd
        rw [← hrsb] at hsb'
        obtain ⟨_, hsbLen, hsbStep, hsbRun⟩ := hsb'
        clear hrsb
        have hsa_sb : r_sa.next ≤ r_sb.next := nat_le_trans hsp2Le hsbStep.le
        -- Step 5: r_p0 = karatsubaAux fuel sa_lo sb_lo r_sb.next
        let sa_lo := r_sa.out.take hi
        let ca := gq r_sa.out hi
        let sb_lo := r_sb.out.take hi
        let cb := gq r_sb.out hi
        have hsaLoLen : sa_lo.length = hi := List.length_take_of_le (by rw [hsaLen, hsp1Len]; omega)
        have hsbLoLen : sb_lo.length = hi := List.length_take_of_le (by rw [hsbLen, hsp2Len]; omega)
        have hcaMem : ca ∈ r_sa.out := sf_gq_mem r_sa.out hi (by rw [hsaLen, hsp1Len]; omega)
        have hcbMem : cb ∈ r_sb.out := sf_gq_mem r_sb.out hi (by rw [hsbLen, hsp2Len]; omega)
        have hcaRng := hsaStep.outRange ca hcaMem
        have hcbRng := hsbStep.outRange cb hcbMem
        have hsaLoNd : sa_lo.Nodup := nodup_take hsaStep.outNodup hi
        have hsbLoNd : sb_lo.Nodup := nodup_take hsbStep.outNodup hi
        have hndSaSb : (sa_lo ++ sb_lo).Nodup :=
          List.nodup_append.mpr ⟨hsaLoNd, hsbLoNd, fun u hu v hv => by
            have huR := hsaStep.outRange u (List.mem_of_mem_take hu)
            have hvR := hsbStep.outRange v (List.mem_of_mem_take hv)
            exact nat_ne_of_lt (nat_lt_of_lt_le huR.2 (nat_le_trans hsp2Le hvR.1))⟩
        have hbndSaSb : ∀ q ∈ sa_lo ++ sb_lo, q < r_sb.next := fun q hq => by
          rcases List.mem_append.mp hq with h1 | h2
          · exact nat_lt_of_lt_le (hsaStep.outRange q (List.mem_of_mem_take h1)).2 hsa_sb
          · exact (hsbStep.outRange q (List.mem_of_mem_take h2)).2
        have hrp0' : r_p0 = karatsubaAux fuel sa_lo sb_lo r_sb.next := hrp0
        have hp0' := ih sa_lo sb_lo r_sb.next (by rw [hsaLoLen]; omega) (by rw [hsaLoLen]; exact hhiPos)
          (by rw [hsaLoLen, hsbLoLen]) hndSaSb hbndSaSb
        rw [← hrp0'] at hp0'
        obtain ⟨_, hp0Len, _, hp0Step, hp0Run⟩ := hp0'
        clear hrp0 hrp0'
        -- Step 6: r_t1 = fwdScaleBit ca sb_lo r_p0.next
        have hsa_p0 : r_sa.next ≤ r_p0.next := nat_le_trans hsa_sb hp0Step.le
        have hrt1' : r_t1 = fwdScaleBit ca sb_lo r_p0.next := hrt1
        have ht1' := fwdScaleBit_spec ca sb_lo r_p0.next
          (nat_lt_of_lt_le hcaRng.2 hsa_p0)
          (fun q hq => nat_lt_of_lt_le (hsbStep.outRange q (List.mem_of_mem_take hq)).2 hp0Step.le)
          (fun hm => nat_not_lt_of_le (nat_le_trans hsp2Le (hsbStep.outRange ca (List.mem_of_mem_take hm)).1) hcaRng.2)
        rw [← hrt1'] at ht1'
        obtain ⟨_, ht1Len, ht1Step, ht1Run⟩ := ht1'
        clear hrt1 hrt1'
        -- Step 7: r_t2 = fwdScaleBit cb sa_lo r_t1.next
        have hsb_t1 : r_sb.next ≤ r_t1.next := nat_le_trans hp0Step.le ht1Step.le
        have hsa_t1 : r_sa.next ≤ r_t1.next := nat_le_trans hsa_p0 ht1Step.le
        have hrt2' : r_t2 = fwdScaleBit cb sa_lo r_t1.next := hrt2
        have ht2' := fwdScaleBit_spec cb sa_lo r_t1.next
          (nat_lt_of_lt_le hcbRng.2 hsb_t1)
          (fun q hq => nat_lt_of_lt_le (hsaStep.outRange q (List.mem_of_mem_take hq)).2 hsa_t1)
          (fun hm => nat_not_lt_of_le (nat_le_trans hsp2Le hcbRng.1) (hsaStep.outRange cb (List.mem_of_mem_take hm)).2)
        rw [← hrt2'] at ht2'
        obtain ⟨_, ht2Len, ht2Step, ht2Run⟩ := ht2'
        clear hrt2 hrt2'
        -- Step 8: r_t12 = fwdAdd r_t1.out r_t2.out r_t2.next
        have ht12' := fwdAdd_spec r_t1.out r_t2.out r_t2.next
          (by rw [ht1Len, ht2Len, hsbLoLen, hsaLoLen])
          (fun q hq r hr => nat_ne_of_lt (nat_lt_of_lt_le (ht1Step.outRange q hq).2 (ht2Step.outRange r hr).1))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact nat_lt_of_lt_le (ht1Step.outRange q h1).2 ht2Step.le
            · exact (ht2Step.outRange q h2).2)
        rw [← hrt12] at ht12'
        obtain ⟨_, ht12Len, ht12Step, ht12Run⟩ := ht12'
        clear hrt12
        -- Step 9: r_cc = fwdScaleBit ca [cb] r_t12.next
        have hsb_t12 : r_sb.next ≤ r_t12.next := nat_le_trans hsb_t1 (nat_le_trans ht2Step.le ht12Step.le)
        have hsa_t12 : r_sa.next ≤ r_t12.next := nat_le_trans hsa_sb hsb_t12
        have hrcc' : r_cc = fwdScaleBit ca [cb] r_t12.next := hrcc
        have hcc' := fwdScaleBit_spec ca [cb] r_t12.next
          (nat_lt_of_lt_le hcaRng.2 hsa_t12)
          (fun q hq => by rw [List.mem_singleton.mp hq]; exact nat_lt_of_lt_le hcbRng.2 hsb_t12)
          (fun hm => by rw [List.mem_singleton.mp hm] at hcaRng; exact nat_not_lt_of_le (nat_le_trans hsp2Le hcbRng.1) hcaRng.2)
        rw [← hrcc'] at hcc'
        obtain ⟨_, hccLen, hccStep, hccRun⟩ := hcc'
        clear hrcc hrcc'
        -- Step 10: sp3, sp4, r_m1
        have hp0_cc : r_p0.next ≤ r_cc.next :=
          nat_le_trans ht1Step.le (nat_le_trans ht2Step.le (nat_le_trans ht12Step.le hccStep.le))
        have hsp3' := shiftPadWires_spec r_p0.out 0 (2 * hi + 1) r_cc.next (by rw [hp0Len, hsaLoLen]; omega)
        rw [← hsp3] at hsp3'
        obtain ⟨hsp3Le, hsp3Len, hsp3Sub, hsp3Val⟩ := hsp3'
        clear hsp3
        have hsp4' := shiftPadWires_spec r_t12.out hi (2 * hi + 1) sp3.2 (by rw [ht12Len, ht1Len, hsbLoLen]; omega)
        rw [← hsp4] at hsp4'
        obtain ⟨hsp4Le, hsp4Len, hsp4Sub, hsp4Val⟩ := hsp4'
        clear hsp4
        have hp0_sp3 : r_p0.next ≤ sp3.2 := nat_le_trans hp0_cc hsp3Le
        have hp0_sp4 : r_p0.next ≤ sp4.2 := nat_le_trans hp0_sp3 hsp4Le
        have ht12_sp3 : r_t12.next ≤ sp3.2 := nat_le_trans hccStep.le hsp3Le
        have ht12_sp4 : r_t12.next ≤ sp4.2 := nat_le_trans ht12_sp3 hsp4Le
        have hm1' := fwdAdd_spec sp3.1 sp4.1 sp4.2
          (by rw [hsp3Len, hsp4Len])
          (fun q hq r hr => by
            rcases hsp3Sub q hq with h1 | ⟨h1, h2⟩ <;> rcases hsp4Sub r hr with h3 | ⟨h3, _⟩
            · exact nat_ne_of_lt (nat_lt_of_lt_le (hp0Step.outRange q h1).2
                (nat_le_trans ht1Step.le (nat_le_trans ht2Step.le (ht12Step.outRange r h3).1)))
            · exact nat_ne_of_lt (nat_lt_of_lt_le (hp0Step.outRange q h1).2 (nat_le_trans hp0_sp3 h3))
            · exact nat_ne_of_gt (nat_lt_of_lt_le (ht12Step.outRange r h3).2 (nat_le_trans hccStep.le h1))
            · exact nat_ne_of_lt (nat_lt_of_lt_le h2 h3))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · rcases hsp3Sub q h1 with h11 | ⟨_, h12⟩
              · exact nat_lt_of_lt_le (hp0Step.outRange q h11).2 hp0_sp4
              · exact nat_lt_of_lt_le h12 hsp4Le
            · rcases hsp4Sub q h2 with h21 | ⟨_, h22⟩
              · exact nat_lt_of_lt_le (ht12Step.outRange q h21).2 ht12_sp4
              · exact h22)
        rw [← hrm1] at hm1'
        obtain ⟨_, hm1Len, hm1Step, hm1Run⟩ := hm1'
        clear hrm1
        -- Step 11: sp5, r_pmid
        have hcc_m1 : r_cc.next ≤ r_m1.next := nat_le_trans hsp3Le (nat_le_trans hsp4Le hm1Step.le)
        have hsp5' := shiftPadWires_spec r_cc.out (2 * hi) (2 * hi + 2) r_m1.next
          (by rw [hccLen, List.length_singleton]; omega)
        rw [← hsp5] at hsp5'
        obtain ⟨hsp5Le, hsp5Len, hsp5Sub, hsp5Val⟩ := hsp5'
        clear hsp5
        have hcc_sp5 : r_cc.next ≤ sp5.2 := nat_le_trans hcc_m1 hsp5Le
        have hpmid' := fwdAdd_spec r_m1.out sp5.1 sp5.2
          (by rw [hm1Len, hsp3Len, hsp5Len])
          (fun q hq r hr => by
            have hqR := hm1Step.outRange q hq
            rcases hsp5Sub r hr with h1 | ⟨h1, _⟩
            · exact nat_ne_of_gt (nat_lt_of_lt_le (hccStep.outRange r h1).2
                (nat_le_trans hsp3Le (nat_le_trans hsp4Le hqR.1)))
            · exact nat_ne_of_lt (nat_lt_of_lt_le hqR.2 h1))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact nat_lt_of_lt_le (hm1Step.outRange q h1).2 hsp5Le
            · rcases hsp5Sub q h2 with h21 | ⟨_, h22⟩
              · exact nat_lt_of_lt_le (hccStep.outRange q h21).2 hcc_sp5
              · exact h22)
        rw [← hrpmid] at hpmid'
        obtain ⟨_, hpmidLen, hpmidStep, hpmidRun⟩ := hpmid'
        clear hrpmid
        -- Step 12: sp6, sp7, r_z02
        have hr2_pmid : r2.next ≤ r_pmid.next :=
          nat_le_trans hsp1Le (nat_le_trans hsaStep.le (nat_le_trans hsa_sb (nat_le_trans hp0Step.le
            (nat_le_trans hp0_cc (nat_le_trans hcc_m1 (nat_le_trans hsp5Le hpmidStep.le))))))
        have hr0_pmid : r0.next ≤ r_pmid.next := nat_le_trans h2Step.le hr2_pmid
        have hsp6' := shiftPadWires_spec r0.out 0 (2 * hi + 2) r_pmid.next (by rw [h0Len, haLoLen]; omega)
        rw [← hsp6] at hsp6'
        obtain ⟨hsp6Le, hsp6Len, hsp6Sub, hsp6Val⟩ := hsp6'
        clear hsp6
        have hsp7' := shiftPadWires_spec r2.out 0 (2 * hi + 2) sp6.2 (by rw [h2Len, haHiLen]; omega)
        rw [← hsp7] at hsp7'
        obtain ⟨hsp7Le, hsp7Len, hsp7Sub, hsp7Val⟩ := hsp7'
        clear hsp7
        have hr2_sp6 : r2.next ≤ sp6.2 := nat_le_trans hr2_pmid hsp6Le
        have hr2_sp7 : r2.next ≤ sp7.2 := nat_le_trans hr2_sp6 hsp7Le
        have hr0_sp6 : r0.next ≤ sp6.2 := nat_le_trans hr0_pmid hsp6Le
        have hr0_sp7 : r0.next ≤ sp7.2 := nat_le_trans hr0_sp6 hsp7Le
        have hz02' := fwdAdd_spec sp6.1 sp7.1 sp7.2
          (by rw [hsp6Len, hsp7Len])
          (fun q hq r hr => by
            rcases hsp6Sub q hq with h1 | ⟨h1, h2⟩ <;> rcases hsp7Sub r hr with h3 | ⟨h3, _⟩
            · exact nat_ne_of_lt (nat_lt_of_lt_le (h0Step.outRange q h1).2 (h2Step.outRange r h3).1)
            · exact nat_ne_of_lt (nat_lt_of_lt_le (h0Step.outRange q h1).2 (nat_le_trans hr0_sp6 h3))
            · exact nat_ne_of_gt (nat_lt_of_lt_le (h2Step.outRange r h3).2 (nat_le_trans hr2_pmid h1))
            · exact nat_ne_of_lt (nat_lt_of_lt_le h2 h3))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · rcases hsp6Sub q h1 with h11 | ⟨_, h12⟩
              · exact nat_lt_of_lt_le (h0Step.outRange q h11).2 hr0_sp7
              · exact nat_lt_of_lt_le h12 hsp7Le
            · rcases hsp7Sub q h2 with h21 | ⟨_, h22⟩
              · exact nat_lt_of_lt_le (h2Step.outRange q h21).2 hr2_sp7
              · exact h22)
        rw [← hrz02] at hz02'
        obtain ⟨_, hz02Len, hz02Step, hz02Run⟩ := hz02'
        clear hrz02
        -- Step 13: r_z1 = fwdSub r_pmid.out r_z02.out r_z02.next
        have hpmid_z02 : r_pmid.next ≤ r_z02.next := nat_le_trans hsp6Le (nat_le_trans hsp7Le hz02Step.le)
        have hz1' := fwdSub_spec r_pmid.out r_z02.out r_z02.next
          (by rw [hpmidLen, hm1Len, hsp3Len, hz02Len, hsp6Len])
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact nat_lt_of_lt_le (hpmidStep.outRange q h1).2 hpmid_z02
            · exact (hz02Step.outRange q h2).2)
        rw [← hrz1] at hz1'
        obtain ⟨hz1Len, hz1Step, hz1Run⟩ := hz1'
        clear hrz1
        -- Step 14: sp8, sp9, r_f01
        have hpmid_z1 : r_pmid.next ≤ r_z1.next := nat_le_trans hpmid_z02 hz1Step.le
        have hr2_z1 : r2.next ≤ r_z1.next := nat_le_trans hr2_pmid hpmid_z1
        have hr0_z1 : r0.next ≤ r_z1.next := nat_le_trans h2Step.le hr2_z1
        have hsp8' := shiftPadWires_spec r0.out 0 (2 * n + 3) r_z1.next (by rw [h0Len, haLoLen]; omega)
        rw [← hsp8] at hsp8'
        obtain ⟨hsp8Le, hsp8Len, hsp8Sub, hsp8Val⟩ := hsp8'
        clear hsp8
        have hsp9' := shiftPadWires_spec r_z1.out m (2 * n + 3) sp8.2
          (by rw [hz1Len, hpmidLen, hm1Len, hsp3Len]; omega)
        rw [← hsp9] at hsp9'
        obtain ⟨hsp9Le, hsp9Len, hsp9Sub, hsp9Val⟩ := hsp9'
        clear hsp9
        have hr0_sp8 : r0.next ≤ sp8.2 := nat_le_trans hr0_z1 hsp8Le
        have hr0_sp9 : r0.next ≤ sp9.2 := nat_le_trans hr0_sp8 hsp9Le
        have hz1_sp9 : r_z1.next ≤ sp9.2 := nat_le_trans hsp8Le hsp9Le
        have hf01' := fwdAdd_spec sp8.1 sp9.1 sp9.2
          (by rw [hsp8Len, hsp9Len])
          (fun q hq r hr => by
            rcases hsp8Sub q hq with h1 | ⟨h1, h2⟩ <;> rcases hsp9Sub r hr with h3 | ⟨h3, _⟩
            · exact nat_ne_of_lt (nat_lt_of_lt_le (h0Step.outRange q h1).2
                (nat_le_trans hr0_pmid (nat_le_trans hpmid_z02 (hz1Step.outRange r h3).1)))
            · exact nat_ne_of_lt (nat_lt_of_lt_le (h0Step.outRange q h1).2 (nat_le_trans hr0_sp8 h3))
            · exact nat_ne_of_gt (nat_lt_of_lt_le (hz1Step.outRange r h3).2 h1)
            · exact nat_ne_of_lt (nat_lt_of_lt_le h2 h3))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · rcases hsp8Sub q h1 with h11 | ⟨_, h12⟩
              · exact nat_lt_of_lt_le (h0Step.outRange q h11).2 hr0_sp9
              · exact nat_lt_of_lt_le h12 hsp9Le
            · rcases hsp9Sub q h2 with h21 | ⟨_, h22⟩
              · exact nat_lt_of_lt_le (hz1Step.outRange q h21).2 hz1_sp9
              · exact h22)
        rw [← hrf01] at hf01'
        obtain ⟨_, hf01Len, hf01Step, hf01Run⟩ := hf01'
        clear hrf01
        -- Step 15: sp10, r_tot
        have hz1_f01 : r_z1.next ≤ r_f01.next := nat_le_trans hz1_sp9 hf01Step.le
        have hr2_f01 : r2.next ≤ r_f01.next := nat_le_trans hr2_z1 hz1_f01
        have hsp10' := shiftPadWires_spec r2.out (2 * m) (2 * n + 4) r_f01.next (by rw [h2Len, haHiLen]; omega)
        rw [← hsp10] at hsp10'
        obtain ⟨hsp10Le, hsp10Len, hsp10Sub, hsp10Val⟩ := hsp10'
        clear hsp10
        have hr2_sp10 : r2.next ≤ sp10.2 := nat_le_trans hr2_f01 hsp10Le
        have htot' := fwdAdd_spec r_f01.out sp10.1 sp10.2
          (by rw [hf01Len, hsp8Len, hsp10Len])
          (fun q hq r hr => by
            have hqR := hf01Step.outRange q hq
            rcases hsp10Sub r hr with h1 | ⟨h1, _⟩
            · exact nat_ne_of_gt (nat_lt_of_lt_le (h2Step.outRange r h1).2
                (nat_le_trans hr2_z1 (nat_le_trans hz1_sp9 hqR.1)))
            · exact nat_ne_of_lt (nat_lt_of_lt_le hqR.2 h1))
          (fun q hq => by
            rcases List.mem_append.mp hq with h1 | h2
            · exact nat_lt_of_lt_le (hf01Step.outRange q h1).2 hsp10Le
            · rcases hsp10Sub q h2 with h21 | ⟨_, h22⟩
              · exact nat_lt_of_lt_le (h2Step.outRange q h21).2 hr2_sp10
              · exact h22)
        rw [← hrtot] at htot'
        obtain ⟨_, htotLen, htotStep, htotRun⟩ := htot'
        clear hrtot
        -- Precompute monotone suffix/prefix bounds directly (zero omega chains)
        have hsp10_tot : sp10.2 ≤ r_tot.next := htotStep.le
        have hf01_tot : r_f01.next ≤ r_tot.next := nat_le_trans hsp10Le hsp10_tot
        have hsp9_tot : sp9.2 ≤ r_tot.next := nat_le_trans hf01Step.le hf01_tot
        have hsp8_tot : sp8.2 ≤ r_tot.next := nat_le_trans hsp9Le hsp9_tot
        have hz1_tot : r_z1.next ≤ r_tot.next := nat_le_trans hsp8Le hsp8_tot
        have hz02_tot : r_z02.next ≤ r_tot.next := nat_le_trans hz1Step.le hz1_tot
        have hsp7_tot : sp7.2 ≤ r_tot.next := nat_le_trans hz02Step.le hz02_tot
        have hsp6_tot : sp6.2 ≤ r_tot.next := nat_le_trans hsp7Le hsp7_tot
        have hpmid_tot : r_pmid.next ≤ r_tot.next := nat_le_trans hsp6Le hsp6_tot
        have hsp5_tot : sp5.2 ≤ r_tot.next := nat_le_trans hpmidStep.le hpmid_tot
        have hm1_tot : r_m1.next ≤ r_tot.next := nat_le_trans hsp5Le hsp5_tot
        have hsp4_tot : sp4.2 ≤ r_tot.next := nat_le_trans hm1Step.le hm1_tot
        have hsp3_tot : sp3.2 ≤ r_tot.next := nat_le_trans hsp4Le hsp4_tot
        have hcc_tot : r_cc.next ≤ r_tot.next := nat_le_trans hsp3Le hsp3_tot
        have ht12_tot : r_t12.next ≤ r_tot.next := nat_le_trans hccStep.le hcc_tot
        have ht2_tot : r_t2.next ≤ r_tot.next := nat_le_trans ht12Step.le ht12_tot
        have ht1_tot : r_t1.next ≤ r_tot.next := nat_le_trans ht2Step.le ht2_tot
        have hp0_tot : r_p0.next ≤ r_tot.next := nat_le_trans ht1Step.le ht1_tot
        have hsb_tot : r_sb.next ≤ r_tot.next := nat_le_trans hp0Step.le hp0_tot
        have hsp2_tot : sp2.2 ≤ r_tot.next := nat_le_trans hsbStep.le hsb_tot
        have hsa_tot : r_sa.next ≤ r_tot.next := nat_le_trans hsp2Le hsp2_tot
        have hsp1_tot : sp1.2 ≤ r_tot.next := nat_le_trans hsaStep.le hsa_tot
        have hr2_tot : r2.next ≤ r_tot.next := nat_le_trans hsp1Le hsp1_tot
        have hr0_tot : r0.next ≤ r_tot.next := nat_le_trans h2Step.le hr2_tot
        have htotBase : base + 2 ≤ r_tot.next := nat_le_trans h0Next hr0_tot
        have hb_sb : base ≤ r_sb.next := nat_le_trans hb_sp2 hsbStep.le
        have hb_p0 : base ≤ r_p0.next := nat_le_trans hb_sb hp0Step.le
        have hb_t1 : base ≤ r_t1.next := nat_le_trans hb_p0 ht1Step.le
        have hb_t2 : base ≤ r_t2.next := nat_le_trans hb_t1 ht2Step.le
        have hb_t12 : base ≤ r_t12.next := nat_le_trans hb_t2 ht12Step.le
        have hb_cc : base ≤ r_cc.next := nat_le_trans hb_t12 hccStep.le
        have hb_sp3 : base ≤ sp3.2 := nat_le_trans hb_cc hsp3Le
        have hb_sp4 : base ≤ sp4.2 := nat_le_trans hb_sp3 hsp4Le
        have hb_m1 : base ≤ r_m1.next := nat_le_trans hb_sp4 hm1Step.le
        have hb_sp5 : base ≤ sp5.2 := nat_le_trans hb_m1 hsp5Le
        have hb_pmid : base ≤ r_pmid.next := nat_le_trans hb_sp5 hpmidStep.le
        have hb_sp6 : base ≤ sp6.2 := nat_le_trans hb_pmid hsp6Le
        have hb_sp7 : base ≤ sp7.2 := nat_le_trans hb_sp6 hsp7Le
        have hb_z02 : base ≤ r_z02.next := nat_le_trans hb_sp7 hz02Step.le
        have hb_z1 : base ≤ r_z1.next := nat_le_trans hb_z02 hz1Step.le
        have hb_sp8 : base ≤ sp8.2 := nat_le_trans hb_z1 hsp8Le
        have hb_sp9 : base ≤ sp9.2 := nat_le_trans hb_sp8 hsp9Le
        have hb_f01 : base ≤ r_f01.next := nat_le_trans hb_sp9 hf01Step.le
        have hb_sp10 : base ≤ sp10.2 := nat_le_trans hb_f01 hsp10Le
        -- Assemble static FwdStep
        let fullProg :=
          r0.prog ++ r2.prog ++ r_sa.prog ++ r_sb.prog ++ r_p0.prog ++
          r_t1.prog ++ r_t2.prog ++ r_t12.prog ++ r_cc.prog ++
          r_m1.prog ++ r_pmid.prog ++ r_z02.prog ++ r_z1.prog ++ r_f01.prog ++ r_tot.prog
        let res : KaratRes := ⟨fullProg, r_tot.out.take (2 * n), r_tot.next⟩
        change KaratSpec a b base res
        dsimp only [KaratSpec]
        have hfullT : 4 ≤ fullProg.tcost := by
          simp only [fullProg, NProg.tcost_append, Nat.add_assoc]
          exact nat_le_trans h0T (nat_le_add_right _ _)
        have hfullPure : fullProg.Pure :=
          pure_append (pure_append (pure_append (pure_append (pure_append (pure_append
            (pure_append (pure_append (pure_append (pure_append (pure_append (pure_append
              (pure_append (pure_append h0Step.pure h2Step.pure) hsaStep.pure) hsbStep.pure)
              hp0Step.pure) ht1Step.pure) ht2Step.pure) ht12Step.pure) hccStep.pure)
            hm1Step.pure) hpmidStep.pure) hz02Step.pure) hz1Step.pure) hf01Step.pure) htotStep.pure
        have hfullFwd : ∀ o ∈ fullProg, FwdPosCl o := by
          intro o ho
          simp only [fullProg, List.mem_append] at ho
          rcases ho with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
          · exact h0Step.fwd o h
          · exact h2Step.fwd o h
          · exact hsaStep.fwd o h
          · exact hsbStep.fwd o h
          · exact hp0Step.fwd o h
          · exact ht1Step.fwd o h
          · exact ht2Step.fwd o h
          · exact ht12Step.fwd o h
          · exact hccStep.fwd o h
          · exact hm1Step.fwd o h
          · exact hpmidStep.fwd o h
          · exact hz02Step.fwd o h
          · exact hz1Step.fwd o h
          · exact hf01Step.fwd o h
          · exact htotStep.fwd o h
        have hfullWithin : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) fullProg := by
          have w0 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r0.prog :=
            within_mono (fun q hq => by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · exact Or.inl (List.mem_append_left _ (List.mem_of_mem_take h1))
                · exact Or.inl (List.mem_append_right _ (List.mem_of_mem_take h2))
              · exact Or.inr ⟨h1, nat_lt_of_lt_le h2 hr0_tot⟩) h0Step.within
          have w2 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r2.prog :=
            within_mono (fun q hq => by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · exact Or.inl (List.mem_append_left _ (List.mem_of_mem_drop h1))
                · exact Or.inl (List.mem_append_right _ (List.mem_of_mem_drop h2))
              · exact Or.inr ⟨nat_le_trans hb_r0 h1, nat_lt_of_lt_le h2 hr2_tot⟩) h2Step.within
          have wsa : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_sa.prog :=
            within_mono (fun q hq => by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · rcases hsp1Sub q h1 with h11 | ⟨h11, h12⟩
                  · exact Or.inl (List.mem_append_left _ (List.mem_of_mem_take h11))
                  · exact Or.inr ⟨nat_le_trans hb_r2 h11, nat_lt_of_lt_le h12 hsp1_tot⟩
                · exact Or.inl (List.mem_append_left _ (List.mem_of_mem_drop h2))
              · exact Or.inr ⟨nat_le_trans hb_sp1 h1, nat_lt_of_lt_le h2 hsa_tot⟩) hsaStep.within
          have wsb : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_sb.prog :=
            within_mono (fun q hq => by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · rcases hsp2Sub q h1 with h11 | ⟨h11, h12⟩
                  · exact Or.inl (List.mem_append_right _ (List.mem_of_mem_take h11))
                  · exact Or.inr ⟨nat_le_trans hb_sa h11, nat_lt_of_lt_le h12 hsp2_tot⟩
                · exact Or.inl (List.mem_append_right _ (List.mem_of_mem_drop h2))
              · exact Or.inr ⟨nat_le_trans hb_sp2 h1, nat_lt_of_lt_le h2 hsb_tot⟩) hsbStep.within
          have wp0 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_p0.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · have h := hsaStep.outRange q (List.mem_of_mem_take h1)
                  exact ⟨nat_le_trans hb_sp1 h.1, nat_lt_of_lt_le h.2 hsa_tot⟩
                · have h := hsbStep.outRange q (List.mem_of_mem_take h2)
                  exact ⟨nat_le_trans hb_sp2 h.1, nat_lt_of_lt_le h.2 hsb_tot⟩
              · exact ⟨nat_le_trans hb_sb h1, nat_lt_of_lt_le h2 hp0_tot⟩)) hp0Step.within
          have wt1 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_t1.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with (rfl | hm) | ⟨h1, h2⟩
              · exact ⟨nat_le_trans hb_sp1 hcaRng.1, nat_lt_of_lt_le hcaRng.2 hsa_tot⟩
              · have h := hsbStep.outRange q (List.mem_of_mem_take hm)
                exact ⟨nat_le_trans hb_sp2 h.1, nat_lt_of_lt_le h.2 hsb_tot⟩
              · exact ⟨nat_le_trans hb_p0 h1, nat_lt_of_lt_le h2 ht1_tot⟩)) ht1Step.within
          have wt2 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_t2.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with (rfl | hm) | ⟨h1, h2⟩
              · exact ⟨nat_le_trans hb_sp2 hcbRng.1, nat_lt_of_lt_le hcbRng.2 hsb_tot⟩
              · have h := hsaStep.outRange q (List.mem_of_mem_take hm)
                exact ⟨nat_le_trans hb_sp1 h.1, nat_lt_of_lt_le h.2 hsa_tot⟩
              · exact ⟨nat_le_trans hb_t1 h1, nat_lt_of_lt_le h2 ht2_tot⟩)) ht2Step.within
          have wt12 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_t12.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · have h := ht1Step.outRange q h1
                  exact ⟨nat_le_trans hb_p0 h.1, nat_lt_of_lt_le h.2 ht1_tot⟩
                · have h := ht2Step.outRange q h2
                  exact ⟨nat_le_trans hb_t1 h.1, nat_lt_of_lt_le h.2 ht2_tot⟩
              · exact ⟨nat_le_trans hb_t2 h1, nat_lt_of_lt_le h2 ht12_tot⟩)) ht12Step.within
          have wcc : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_cc.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with (rfl | hm) | ⟨h1, h2⟩
              · exact ⟨nat_le_trans hb_sp1 hcaRng.1, nat_lt_of_lt_le hcaRng.2 hsa_tot⟩
              · rw [List.mem_singleton.mp hm]
                exact ⟨nat_le_trans hb_sp2 hcbRng.1, nat_lt_of_lt_le hcbRng.2 hsb_tot⟩
              · exact ⟨nat_le_trans hb_t12 h1, nat_lt_of_lt_le h2 hcc_tot⟩)) hccStep.within
          have wm1 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_m1.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · rcases hsp3Sub q h1 with h11 | ⟨h11, h12⟩
                  · have h := hp0Step.outRange q h11
                    exact ⟨nat_le_trans hb_sb h.1, nat_lt_of_lt_le h.2 hp0_tot⟩
                  · exact ⟨nat_le_trans hb_cc h11, nat_lt_of_lt_le h12 hsp3_tot⟩
                · rcases hsp4Sub q h2 with h21 | ⟨h21, h22⟩
                  · have h := ht12Step.outRange q h21
                    exact ⟨nat_le_trans hb_t2 h.1, nat_lt_of_lt_le h.2 ht12_tot⟩
                  · exact ⟨nat_le_trans hb_sp3 h21, nat_lt_of_lt_le h22 hsp4_tot⟩
              · exact ⟨nat_le_trans hb_sp4 h1, nat_lt_of_lt_le h2 hm1_tot⟩)) hm1Step.within
          have wpmid : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_pmid.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · have h := hm1Step.outRange q h1
                  exact ⟨nat_le_trans hb_sp4 h.1, nat_lt_of_lt_le h.2 hm1_tot⟩
                · rcases hsp5Sub q h2 with h21 | ⟨h21, h22⟩
                  · have h := hccStep.outRange q h21
                    exact ⟨nat_le_trans hb_t12 h.1, nat_lt_of_lt_le h.2 hcc_tot⟩
                  · exact ⟨nat_le_trans hb_m1 h21, nat_lt_of_lt_le h22 hsp5_tot⟩
              · exact ⟨nat_le_trans hb_sp5 h1, nat_lt_of_lt_le h2 hpmid_tot⟩)) hpmidStep.within
          have wz02 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_z02.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · rcases hsp6Sub q h1 with h11 | ⟨h11, h12⟩
                  · have h := h0Step.outRange q h11
                    exact ⟨h.1, nat_lt_of_lt_le h.2 hr0_tot⟩
                  · exact ⟨nat_le_trans hb_pmid h11, nat_lt_of_lt_le h12 hsp6_tot⟩
                · rcases hsp7Sub q h2 with h21 | ⟨h21, h22⟩
                  · have h := h2Step.outRange q h21
                    exact ⟨nat_le_trans hb_r0 h.1, nat_lt_of_lt_le h.2 hr2_tot⟩
                  · exact ⟨nat_le_trans hb_sp6 h21, nat_lt_of_lt_le h22 hsp7_tot⟩
              · exact ⟨nat_le_trans hb_sp7 h1, nat_lt_of_lt_le h2 hz02_tot⟩)) hz02Step.within
          have wz1 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_z1.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · have h := hpmidStep.outRange q h1
                  exact ⟨nat_le_trans hb_sp5 h.1, nat_lt_of_lt_le h.2 hpmid_tot⟩
                · have h := hz02Step.outRange q h2
                  exact ⟨nat_le_trans hb_sp7 h.1, nat_lt_of_lt_le h.2 hz02_tot⟩
              · exact ⟨nat_le_trans hb_z02 h1, nat_lt_of_lt_le h2 hz1_tot⟩)) hz1Step.within
          have wf01 : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_f01.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · rcases hsp8Sub q h1 with h11 | ⟨h11, h12⟩
                  · have h := h0Step.outRange q h11
                    exact ⟨h.1, nat_lt_of_lt_le h.2 hr0_tot⟩
                  · exact ⟨nat_le_trans hb_z1 h11, nat_lt_of_lt_le h12 hsp8_tot⟩
                · rcases hsp9Sub q h2 with h21 | ⟨h21, h22⟩
                  · have h := hz1Step.outRange q h21
                    exact ⟨nat_le_trans hb_z02 h.1, nat_lt_of_lt_le h.2 hz1_tot⟩
                  · exact ⟨nat_le_trans hb_sp8 h21, nat_lt_of_lt_le h22 hsp9_tot⟩
              · exact ⟨nat_le_trans hb_sp9 h1, nat_lt_of_lt_le h2 hf01_tot⟩)) hf01Step.within
          have wtot : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < r_tot.next)) r_tot.prog :=
            within_mono (fun q hq => Or.inr (by
              rcases hq with hm | ⟨h1, h2⟩
              · rcases List.mem_append.mp hm with h1 | h2
                · have h := hf01Step.outRange q h1
                  exact ⟨nat_le_trans hb_sp9 h.1, nat_lt_of_lt_le h.2 hf01_tot⟩
                · rcases hsp10Sub q h2 with h21 | ⟨h21, h22⟩
                  · have h := h2Step.outRange q h21
                    exact ⟨nat_le_trans hb_r0 h.1, nat_lt_of_lt_le h.2 hr2_tot⟩
                  · exact ⟨nat_le_trans hb_f01 h21, nat_lt_of_lt_le h22 hsp10_tot⟩
              · exact ⟨nat_le_trans hb_sp10 h1, h2⟩)) htotStep.within
          exact within_append (within_append (within_append (within_append (within_append
            (within_append (within_append (within_append (within_append (within_append
              (within_append (within_append (within_append (within_append w0 w2) wsa) wsb)
              wp0) wt1) wt2) wt12) wcc) wm1) wpmid) wz02) wz1) wf01) wtot
        have hfullWrites : WritesWithin (fun q => base ≤ q ∧ q < r_tot.next) fullProg := by
          exact writesWithin_append (writesWithin_append (writesWithin_append (writesWithin_append
            (writesWithin_append (writesWithin_append (writesWithin_append (writesWithin_append
              (writesWithin_append (writesWithin_append (writesWithin_append (writesWithin_append
                (writesWithin_append (writesWithin_append
                  (writesWithin_mono (fun _ h => ⟨h.1, nat_lt_of_lt_le h.2 hr0_tot⟩) h0Step.writes)
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_r0 h.1, nat_lt_of_lt_le h.2 hr2_tot⟩) h2Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp1 h.1, nat_lt_of_lt_le h.2 hsa_tot⟩) hsaStep.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp2 h.1, nat_lt_of_lt_le h.2 hsb_tot⟩) hsbStep.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sb h.1, nat_lt_of_lt_le h.2 hp0_tot⟩) hp0Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_p0 h.1, nat_lt_of_lt_le h.2 ht1_tot⟩) ht1Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_t1 h.1, nat_lt_of_lt_le h.2 ht2_tot⟩) ht2Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_t2 h.1, nat_lt_of_lt_le h.2 ht12_tot⟩) ht12Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_t12 h.1, nat_lt_of_lt_le h.2 hcc_tot⟩) hccStep.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp4 h.1, nat_lt_of_lt_le h.2 hm1_tot⟩) hm1Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp5 h.1, nat_lt_of_lt_le h.2 hpmid_tot⟩) hpmidStep.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp7 h.1, nat_lt_of_lt_le h.2 hz02_tot⟩) hz02Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_z02 h.1, nat_lt_of_lt_le h.2 hz1_tot⟩) hz1Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp9 h.1, nat_lt_of_lt_le h.2 hf01_tot⟩) hf01Step.writes))
                  (writesWithin_mono (fun _ h => ⟨nat_le_trans hb_sp10 h.1, h.2⟩) htotStep.writes)
        have hstep : FwdStep (fun q => q ∈ a ++ b) base res :=
          ⟨nat_le_trans hb_r0 hr0_tot,
            nodup_take htotStep.outNodup (2 * n),
            fun q hq =>
              let h := htotStep.outRange q (List.mem_of_mem_take hq);
              ⟨nat_le_trans hb_sp10 h.1, h.2⟩,
            hfullPure, hfullFwd, hfullWithin, hfullWrites⟩
        have h2nLeTot : 2 * n ≤ r_tot.out.length := by
          rw [htotLen, hf01Len, hsp8Len]
          exact nat_le_trans (nat_le_add_right _ _) (nat_le_trans (nat_le_add_right _ _) (nat_le_add_right _ _))
        have hresOutLen : res.out.length = 2 * n := by
          change (r_tot.out.take (2 * n)).length = 2 * n
          exact List.length_take_of_le h2nLeTot
        refine ⟨htotBase, hresOutLen, hfullT, hstep, fun st hc => ?_⟩
        change CleanRange base r_tot.next st at hc
        -- Dynamic 15-step execution & exact Karatsuba arithmetic
        let A0 := bitsVal a_lo st
        let A1 := bitsVal a_hi st
        let B0 := bitsVal b_lo st
        let B1 := bitsVal b_hi st
        have hAsplit : bitsVal a st = A0 + 2 ^ m * A1 := by
          have := bitsVal_append a_lo a_hi st
          rw [show a_lo ++ a_hi = a from List.take_append_drop m a, haLoLen] at this
          exact this
        have hBsplit : bitsVal b st = B0 + 2 ^ m * B1 := by
          have := bitsVal_append b_lo b_hi st
          rw [show b_lo ++ b_hi = b from List.take_append_drop m b, hbLoLen] at this
          exact this
        -- Run step 1: r0
        obtain ⟨run1, val1, fr1⟩ := h0Run st (cleanRange_mono le_rfl hr0_tot hc)
        set s1 := sf_runB r0.prog st
        have hc1 : CleanRange r0.next r_tot.next s1 :=
          cleanRange_after_writes hb_r0 hr0_tot h0Step.cl h0Step.writes run1 hc
        -- Run step 2: r2
        obtain ⟨run2, val2, fr2⟩ := h2Run s1 (cleanRange_mono le_rfl hr2_tot hc1)
        set s2 := sf_runB r2.prog s1
        have hc2 : CleanRange r2.next r_tot.next s2 :=
          cleanRange_after_writes h2Step.le hr2_tot h2Step.cl h2Step.writes run2 hc1
        have hv2 : bitsVal r2.out s2 = A1 * B1 := by
          rw [val2,
            bitsVal_congr (xs := a_hi) (fun q hq =>
              fr1 q (not_in_range_of_lt (hbnd q (List.mem_append_left _ (List.mem_of_mem_drop hq))))),
            bitsVal_congr (xs := b_hi) (fun q hq =>
              fr1 q (not_in_range_of_lt (hbnd q (List.mem_append_right _ (List.mem_of_mem_drop hq)))))]
        -- Run step 3: r_sa
        obtain ⟨run3, val3, fr3⟩ := hsaRun s2 (cleanRange_mono hsp1Le hsa_tot hc2)
        set s3 := sf_runB r_sa.prog s2
        have hc3 : CleanRange r_sa.next r_tot.next s3 :=
          cleanRange_after_writes hsaStep.le hsa_tot hsaStep.cl hsaStep.writes run3
            (cleanRange_mono hsp1Le le_rfl hc2)
        have hv3 : bitsVal r_sa.out s3 = A0 + A1 := by
          rw [val3, hsp1Val s2 (cleanRange_mono le_rfl hsp1_tot hc2), Nat.pow_zero, Nat.one_mul,
            bitsVal_congr (xs := a_lo) (fun q hq =>
              have hqb := hbnd q (List.mem_append_left _ (List.mem_of_mem_take hq));
              (fr2 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_r0))).trans (fr1 q (not_in_range_of_lt hqb))),
            bitsVal_congr (xs := a_hi) (fun q hq =>
              have hqb := hbnd q (List.mem_append_left _ (List.mem_of_mem_drop hq));
              (fr2 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_r0))).trans (fr1 q (not_in_range_of_lt hqb)))]
        -- Run step 4: r_sb
        obtain ⟨run4, val4, fr4⟩ := hsbRun s3 (cleanRange_mono hsp2Le hsb_tot hc3)
        set s4 := sf_runB r_sb.prog s3
        have hc4 : CleanRange r_sb.next r_tot.next s4 :=
          cleanRange_after_writes hsbStep.le hsb_tot hsbStep.cl hsbStep.writes run4
            (cleanRange_mono hsp2Le le_rfl hc3)
        have hv4 : bitsVal r_sb.out s4 = B0 + B1 := by
          rw [val4, hsp2Val s3 (cleanRange_mono le_rfl hsp2_tot hc3), Nat.pow_zero, Nat.one_mul,
            bitsVal_congr (xs := b_lo) (fun q hq =>
              have hqb := hbnd q (List.mem_append_right _ (List.mem_of_mem_take hq));
              (fr3 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_sp1))).trans
                ((fr2 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_r0))).trans (fr1 q (not_in_range_of_lt hqb)))),
            bitsVal_congr (xs := b_hi) (fun q hq =>
              have hqb := hbnd q (List.mem_append_right _ (List.mem_of_mem_drop hq));
              (fr3 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_sp1))).trans
                ((fr2 q (not_in_range_of_lt (nat_lt_of_lt_le hqb hb_r0))).trans (fr1 q (not_in_range_of_lt hqb))))]
        -- Decompose SA, CA, SB, CB at state s4
        let SA := bitsVal sa_lo s4
        let CA := if RegEncoding.bit ca s4 then 1 else 0
        let SB := bitsVal sb_lo s4
        let CB := if RegEncoding.bit cb s4 then 1 else 0
        have hSA : SA + 2 ^ hi * CA = A0 + A1 := by
          have hsp := bitsVal_append sa_lo [ca] s4
          rw [show sa_lo ++ [ca] = r_sa.out from list_take_append_gq (l := r_sa.out) (k := hi) (by rw [hsaLen, hsp1Len]),
            hsaLoLen] at hsp
          have hsame : bitsVal r_sa.out s4 = bitsVal r_sa.out s3 :=
            bitsVal_congr (xs := r_sa.out) (fun q hq =>
              fr4 q (not_in_range_of_lt (nat_lt_of_lt_le (hsaStep.outRange q hq).2 hsp2Le)))
          rw [hsame, hv3] at hsp
          simpa only [SA, CA, bitsVal, Nat.mul_zero, Nat.add_zero] using hsp.symm
        have hSB : SB + 2 ^ hi * CB = B0 + B1 := by
          have hsp := bitsVal_append sb_lo [cb] s4
          rw [show sb_lo ++ [cb] = r_sb.out from list_take_append_gq (l := r_sb.out) (k := hi) (by rw [hsbLen, hsp2Len]),
            hsbLoLen, hv4] at hsp
          simpa only [SB, CB, bitsVal, Nat.mul_zero, Nat.add_zero] using hsp.symm
        -- Run step 5: r_p0
        obtain ⟨run5, val5, fr5⟩ := hp0Run s4 (cleanRange_mono le_rfl hp0_tot hc4)
        set s5 := sf_runB r_p0.prog s4
        have hc5 : CleanRange r_p0.next r_tot.next s5 :=
          cleanRange_after_writes hp0Step.le hp0_tot hp0Step.cl hp0Step.writes run5 hc4
        -- Run step 6: r_t1
        obtain ⟨run6, val6, fr6⟩ := ht1Run s5 (cleanRange_mono le_rfl ht1_tot hc5)
        set s6 := sf_runB r_t1.prog s5
        have hc6 : CleanRange r_t1.next r_tot.next s6 :=
          cleanRange_after_writes ht1Step.le ht1_tot ht1Step.cl ht1Step.writes run6 hc5
        have hv6 : bitsVal r_t1.out s6 = CA * SB := by
          rw [val6, fr5 ca (not_in_range_of_lt (nat_lt_of_lt_le hcaRng.2 hsa_sb)),
            bitsVal_congr (xs := sb_lo) (fun q hq =>
              fr5 q (not_in_range_of_lt (hsbStep.outRange q (List.mem_of_mem_take hq)).2))]
        -- Run step 7: r_t2
        obtain ⟨run7, val7, fr7⟩ := ht2Run s6 (cleanRange_mono le_rfl ht2_tot hc6)
        set s7 := sf_runB r_t2.prog s6
        have hc7 : CleanRange r_t2.next r_tot.next s7 :=
          cleanRange_after_writes ht2Step.le ht2_tot ht2Step.cl ht2Step.writes run7 hc6
        have hv7 : bitsVal r_t2.out s7 = CB * SA := by
          rw [val7,
            (fr6 cb (not_in_range_of_lt (nat_lt_of_lt_le hcbRng.2 hp0Step.le))).trans
              (fr5 cb (not_in_range_of_lt hcbRng.2)),
            bitsVal_congr (xs := sa_lo) (fun q hq =>
              have hqSa := (hsaStep.outRange q (List.mem_of_mem_take hq)).2;
              (fr6 q (not_in_range_of_lt (nat_lt_of_lt_le hqSa hsa_p0))).trans
                (fr5 q (not_in_range_of_lt (nat_lt_of_lt_le hqSa hsa_sb))))]
        -- Run step 8: r_t12
        obtain ⟨run8, val8, fr8⟩ := ht12Run s7 (cleanRange_mono le_rfl ht12_tot hc7)
        set s8 := sf_runB r_t12.prog s7
        have hc8 : CleanRange r_t12.next r_tot.next s8 :=
          cleanRange_after_writes ht12Step.le ht12_tot ht12Step.cl ht12Step.writes run8 hc7
        have hv8 : bitsVal r_t12.out s8 = CA * SB + CB * SA := by
          rw [val8,
            bitsVal_congr (xs := r_t1.out) (fun q hq => fr7 q (not_in_range_of_lt (ht1Step.outRange q hq).2)),
            hv6, hv7]
        -- Run step 9: r_cc
        obtain ⟨run9, val9, fr9⟩ := hccRun s8 (cleanRange_mono le_rfl hcc_tot hc8)
        set s9 := sf_runB r_cc.prog s8
        have hc9 : CleanRange r_cc.next r_tot.next s9 :=
          cleanRange_after_writes hccStep.le hcc_tot hccStep.cl hccStep.writes run9 hc8
        have fr_s4_s8 : ∀ q < r_sb.next, RegEncoding.bit q s8 = RegEncoding.bit q s4 := fun q hq =>
          (fr8 q (not_in_range_of_lt (nat_lt_of_lt_le hq (nat_le_trans hsb_t1 ht2Step.le)))).trans
            ((fr7 q (not_in_range_of_lt (nat_lt_of_lt_le hq hsb_t1))).trans
              ((fr6 q (not_in_range_of_lt (nat_lt_of_lt_le hq hp0Step.le))).trans
                (fr5 q (not_in_range_of_lt hq))))
        have hv9 : bitsVal r_cc.out s9 = CA * CB := by
          have hca8 : RegEncoding.bit ca s8 = RegEncoding.bit ca s4 :=
            fr_s4_s8 ca (nat_lt_of_lt_le hcaRng.2 hsa_sb)
          have hcb8 : RegEncoding.bit cb s8 = RegEncoding.bit cb s4 :=
            fr_s4_s8 cb hcbRng.2
          rw [val9, hca8]
          simp only [CA, CB, bitsVal, hcb8, Nat.mul_zero, Nat.add_zero]
        -- Run step 10: r_m1
        obtain ⟨run10, val10, fr10⟩ := hm1Run s9 (cleanRange_mono (nat_le_trans hsp3Le hsp4Le) hm1_tot hc9)
        set s10 := sf_runB r_m1.prog s9
        have hc10 : CleanRange r_m1.next r_tot.next s10 :=
          cleanRange_after_writes hm1Step.le hm1_tot hm1Step.cl hm1Step.writes run10
            (cleanRange_mono (nat_le_trans hsp3Le hsp4Le) le_rfl hc9)
        have hv10 : bitsVal r_m1.out s10 = SA * SB + 2 ^ hi * (CA * SB + CB * SA) := by
          rw [val10,
            hsp3Val s9 (cleanRange_mono le_rfl hsp3_tot hc9), Nat.pow_zero, Nat.one_mul,
            hsp4Val s9 (cleanRange_mono hsp3Le hsp4_tot hc9),
            bitsVal_congr (xs := r_p0.out) (fun q hq =>
              have hqp := (hp0Step.outRange q hq).2;
              (fr9 q (not_in_range_of_lt (nat_lt_of_lt_le hqp (nat_le_trans ht1Step.le (nat_le_trans ht2Step.le ht12Step.le))))).trans
                ((fr8 q (not_in_range_of_lt (nat_lt_of_lt_le hqp (nat_le_trans ht1Step.le ht2Step.le)))).trans
                  ((fr7 q (not_in_range_of_lt (nat_lt_of_lt_le hqp ht1Step.le))).trans
                    (fr6 q (not_in_range_of_lt hqp))))),
            val5,
            bitsVal_congr (xs := r_t12.out) (fun q hq => fr9 q (not_in_range_of_lt (ht12Step.outRange q hq).2)), hv8]
        -- Run step 11: r_pmid
        obtain ⟨run11, val11, fr11⟩ := hpmidRun s10 (cleanRange_mono hsp5Le hpmid_tot hc10)
        set s11 := sf_runB r_pmid.prog s10
        have hc11 : CleanRange r_pmid.next r_tot.next s11 :=
          cleanRange_after_writes hpmidStep.le hpmid_tot hpmidStep.cl hpmidStep.writes run11
            (cleanRange_mono hsp5Le le_rfl hc10)
        have hv11 : bitsVal r_pmid.out s11 = (A0 + A1) * (B0 + B1) := by
          rw [val11, hv10, hsp5Val s10 (cleanRange_mono le_rfl hsp5_tot hc10),
            bitsVal_congr (xs := r_cc.out) (fun q hq =>
              fr10 q (not_in_range_of_lt (nat_lt_of_lt_le (hccStep.outRange q hq).2 (nat_le_trans hsp3Le hsp4Le)))),
            hv9, nat_two_mul hi, Nat.pow_add, ← hSA, ← hSB]
          ring
        -- Helper: wires `< r2.next` are untouched from s2 to s11
        have fr_s2_s11 : ∀ q < r2.next, RegEncoding.bit q s11 = RegEncoding.bit q s2 := by
          intro q hq
          have hq_sp1 : q < sp1.2 := nat_lt_of_lt_le hq hsp1Le
          have hq_sa : q < r_sa.next := nat_lt_of_lt_le hq_sp1 hsaStep.le
          have hq_sp2 : q < sp2.2 := nat_lt_of_lt_le hq_sa hsp2Le
          have hq_sb : q < r_sb.next := nat_lt_of_lt_le hq_sa hsa_sb
          have hq_p0 : q < r_p0.next := nat_lt_of_lt_le hq_sa hsa_p0
          have hq_t1 : q < r_t1.next := nat_lt_of_lt_le hq_sa hsa_t1
          have hq_t2 : q < r_t2.next := nat_lt_of_lt_le hq_t1 ht2Step.le
          have hq_t12 : q < r_t12.next := nat_lt_of_lt_le hq_sa hsa_t12
          have hq_sp4 : q < sp4.2 := nat_lt_of_lt_le hq_t12 (nat_le_trans hccStep.le (nat_le_trans hsp3Le hsp4Le))
          have hq_sp5 : q < sp5.2 := nat_lt_of_lt_le hq_t12 (nat_le_trans hccStep.le (nat_le_trans hcc_m1 hsp5Le))
          exact (fr11 q (not_in_range_of_lt hq_sp5)).trans
            ((fr10 q (not_in_range_of_lt hq_sp4)).trans
              ((fr9 q (not_in_range_of_lt hq_t12)).trans
                ((fr8 q (not_in_range_of_lt hq_t2)).trans
                  ((fr7 q (not_in_range_of_lt hq_t1)).trans
                    ((fr6 q (not_in_range_of_lt hq_p0)).trans
                      ((fr5 q (not_in_range_of_lt hq_sb)).trans
                        ((fr4 q (not_in_range_of_lt hq_sp2)).trans
                          (fr3 q (not_in_range_of_lt hq_sp1)))))))))
        -- Run step 12: r_z02
        obtain ⟨run12, val12, fr12⟩ := hz02Run s11 (cleanRange_mono (nat_le_trans hsp6Le hsp7Le) hz02_tot hc11)
        set s12 := sf_runB r_z02.prog s11
        have hc12 : CleanRange r_z02.next r_tot.next s12 :=
          cleanRange_after_writes hz02Step.le hz02_tot hz02Step.cl hz02Step.writes run12
            (cleanRange_mono (nat_le_trans hsp6Le hsp7Le) le_rfl hc11)
        have hv12 : bitsVal r_z02.out s12 = A0 * B0 + A1 * B1 := by
          rw [val12,
            hsp6Val s11 (cleanRange_mono le_rfl hsp6_tot hc11), Nat.pow_zero, Nat.one_mul,
            hsp7Val s11 (cleanRange_mono hsp6Le hsp7_tot hc11), Nat.pow_zero, Nat.one_mul,
            bitsVal_congr (xs := r0.out) (fun q hq =>
              have hq0 := (h0Step.outRange q hq).2;
              (fr_s2_s11 q (nat_lt_of_lt_le hq0 h2Step.le)).trans (fr2 q (not_in_range_of_lt hq0))),
            val1,
            bitsVal_congr (xs := r2.out) (fun q hq => fr_s2_s11 q (h2Step.outRange q hq).2), hv2]
        -- Run step 13: r_z1
        have hpmid12 : bitsVal r_pmid.out s12 = (A0 + A1) * (B0 + B1) := by
          rw [bitsVal_congr (xs := r_pmid.out) (fun q hq =>
            fr12 q (not_in_range_of_lt (nat_lt_of_lt_le (hpmidStep.outRange q hq).2 (nat_le_trans hsp6Le hsp7Le)))), hv11]
        have hExp : (A0 + A1) * (B0 + B1) = (A0 * B0 + A1 * B1) + (A0 * B1 + A1 * B0) := by ring
        have hleSub : bitsVal r_z02.out s12 ≤ bitsVal r_pmid.out s12 := by
          rw [hv12, hpmid12, hExp]; exact nat_le_add_right _ _
        obtain ⟨run13, val13, fr13⟩ := hz1Run s12 (cleanRange_mono le_rfl hz1_tot hc12) hleSub
        set s13 := sf_runB r_z1.prog s12
        have hc13 : CleanRange r_z1.next r_tot.next s13 :=
          cleanRange_after_writes hz1Step.le hz1_tot hz1Step.cl hz1Step.writes run13 hc12
        have hv13 : bitsVal r_z1.out s13 = A0 * B1 + A1 * B0 := by
          rw [val13, hpmid12, hv12, hExp, nat_add_sub_cancel_left]
        -- Run step 14: r_f01
        obtain ⟨run14, val14, fr14⟩ := hf01Run s13 (cleanRange_mono (nat_le_trans hsp8Le hsp9Le) hf01_tot hc13)
        set s14 := sf_runB r_f01.prog s13
        have hc14 : CleanRange r_f01.next r_tot.next s14 :=
          cleanRange_after_writes hf01Step.le hf01_tot hf01Step.cl hf01Step.writes run14
            (cleanRange_mono (nat_le_trans hsp8Le hsp9Le) le_rfl hc13)
        have hv14 : bitsVal r_f01.out s14 = A0 * B0 + 2 ^ m * (A0 * B1 + A1 * B0) := by
          rw [val14,
            hsp8Val s13 (cleanRange_mono le_rfl hsp8_tot hc13), Nat.pow_zero, Nat.one_mul,
            hsp9Val s13 (cleanRange_mono hsp8Le hsp9_tot hc13),
            bitsVal_congr (xs := r0.out) (fun q hq =>
              have hq0 := (h0Step.outRange q hq).2;
              (fr13 q (not_in_range_of_lt (nat_lt_of_lt_le hq0 (nat_le_trans hr0_pmid hpmid_z02)))).trans
                ((fr12 q (not_in_range_of_lt (nat_lt_of_lt_le hq0 hr0_sp7))).trans
                  ((fr_s2_s11 q (nat_lt_of_lt_le hq0 h2Step.le)).trans
                    (fr2 q (not_in_range_of_lt hq0))))),
            val1, hv13]
        -- Run step 15: r_tot
        obtain ⟨run15, val15, _⟩ := htotRun s14 (cleanRange_mono hsp10Le le_rfl hc14)
        set s15 := sf_runB r_tot.prog s14
        have hv15 : bitsVal r_tot.out s15 = bitsVal a st * bitsVal b st := by
          rw [val15, hv14, hsp10Val s14 (cleanRange_mono le_rfl hsp10_tot hc14),
            bitsVal_congr (xs := r2.out) (fun q hq =>
              have hq2 := (h2Step.outRange q hq).2;
              (fr14 q (not_in_range_of_lt (nat_lt_of_lt_le hq2 (nat_le_trans hr2_z1 hz1_sp9)))).trans
                ((fr13 q (not_in_range_of_lt (nat_lt_of_lt_le hq2 (nat_le_trans hr2_pmid hpmid_z02)))).trans
                  ((fr12 q (not_in_range_of_lt (nat_lt_of_lt_le hq2 hr2_sp7))).trans
                    (fr_s2_s11 q hq2)))),
            hv2, hAsplit, hBsplit, nat_two_mul m, Nat.pow_add]
          ring
        have hrunAll : EncodeY.Runs Model.qs fullProg st s15 :=
          (((((((((((((run1.append run2).append run3).append run4).append run5).append run6).append
            run7).append run8).append run9).append run10).append run11).append run12).append
            run13).append run14).append run15
        have hs15Eq : sf_runB fullProg st = s15 := by
          simp only [fullProg, sf_runB_append]; rfl
        rw [← hs15Eq] at hrunAll hv15
        have hltProd : bitsVal a st * bitsVal b st < 2 ^ (2 * n) := by
          have haLt : bitsVal a st < 2 ^ n := by rw [hnDef]; exact bitsVal_lt a st
          have hbLt : bitsVal b st < 2 ^ n := by rw [← hbn]; exact bitsVal_lt b st
          rw [nat_two_mul n, Nat.pow_add]
          exact nat_mul_lt_sq haLt hbLt
        have hvalFinal : bitsVal res.out (sf_runB fullProg st) = bitsVal a st * bitsVal b st := by
          change bitsVal (r_tot.out.take (2 * n)) (sf_runB fullProg st) = _
          rw [bitsVal_take_of_lt r_tot.out (2 * n) h2nLeTot _ (by rw [hv15]; exact hltProd), hv15]
        exact ⟨hrunAll, hvalFinal, writesWithin_frame hstep.cl hstep.writes hrunAll⟩

/-- **Family 4 Concrete Main Theorem (`KaratsubaProduct(w)`):**
    For every width `w ≥ 1` (including archive widths `89` and `327`), `karatsubaBuild a b base`
    is a concrete recursive 3-call `FwdPosCl` circuit satisfying exact forward/adjoint cost
    duality (`M_fwd = 0`, `T_adj = 0`, `T_fwd = 4 * M_adj`, `4 ≤ T_fwd`), exact write footprint
    `WritesWithin [base, nxt)`, exact `EncodeY.Runs`, and exact product `bitsVal out u = a * b`. -/
theorem karatsuba_spec (a b : List ℕ) (base : ℕ)
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base) :
    let res := karatsubaBuild a b base
    base + 2 ≤ res.next ∧
    res.out.length = 2 * a.length ∧
    res.out.Nodup ∧
    (∀ q ∈ res.out, base ≤ q ∧ q < res.next) ∧
    res.prog.Pure ∧
    (∀ o ∈ res.prog, FwdPosCl o) ∧
    Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)) res.prog ∧
    WritesWithin (fun q => base ≤ q ∧ q < res.next) res.prog ∧
    res.prog.numMeas = 0 ∧
    (NProg.adj res.prog).tcost = 0 ∧
    res.prog.tcost = 4 * (NProg.adj res.prog).numMeas ∧
    4 ≤ res.prog.tcost ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = bitsVal a st * bitsVal b st ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  intro res
  obtain ⟨hnext, hlenO, hT4, hstep, hrun⟩ :=
    karatsubaAux_spec a.length a b base le_rfl hpos hlen hnd hbnd
  obtain ⟨hM0, hAdjT, hDuality⟩ := forward_only_adj_counts res.prog hstep.fwd
  exact ⟨hnext, hlenO, hstep.outNodup, hstep.outRange, hstep.pure, hstep.fwd,
    hstep.within, hstep.writes, hM0, hAdjT, hDuality, hT4, hrun⟩

/-- **Family 4 Concrete Clean-Return & Phase-Leaf Sandwich (`karatsubaSandwich`):**
    Proves `CatDisjoint`, exact clean return `b'' = st` on product + ALL retained garbage wires
    (`CleanRange base res.next st`), and `Grad.gradState` phase transfer when sandwiching an
    intervening catalyst-shifting phase leaf `m`. -/
theorem karatsuba_sandwich_clean_return (a b : List ℕ) (base : ℕ) (cat : Reg) (m : NProg)
    (st : Model.qs.Basis) (α : ℂ)
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base)
    (hcatIn : ∀ q ∈ a ++ b, q ∉ cat.qubits)
    (hcatWork : ∀ q, base ≤ q → q < (karatsubaBuild a b base).next → q ∉ cat.qubits)
    (hc : CleanRange base (karatsubaBuild a b base).next st)
    (hm : GeneralLeaf.MeasuredAction m
      (Grad.gradState (qs := Model.qs) cat (sf_runB (karatsubaProg a b base) st))
      (α • Grad.gradState (qs := Model.qs) cat (sf_runB (karatsubaProg a b base) st))) :
    let res := karatsubaBuild a b base
    let u := sf_runB res.prog st
    CatDisjoint cat res.prog ∧
    bitsVal res.out u = bitsVal a st * bitsVal b st ∧
    EncodeY.Runs Model.qs (res.prog ++ NProg.adj res.prog) st st ∧
    CleanRange base res.next st ∧
    GeneralLeaf.MeasuredAction (karatsubaSandwich a b base m)
      (Grad.gradState (qs := Model.qs) cat st)
      (α • Grad.gradState (qs := Model.qs) cat st) := by
  intro res u
  obtain ⟨_, _, _, _, hp, hfwd, hw, _, _, _, _, _, hruns⟩ :=
    karatsuba_spec a b base hpos hlen hnd hbnd
  obtain ⟨hrun, hval, _⟩ := hruns st hc
  have hcl : ∀ o ∈ res.prog, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwd o ho))
  have hdisj : CatDisjoint cat res.prog :=
    catDisjoint_of_within hw (fun q hq => by
      rcases hq with h1 | ⟨h1, h2⟩
      · exact hcatIn q h1
      · exact hcatWork q h1 h2)
  exact ⟨hdisj, hval, hrun.append (EncodeY.inverse_runs Model.qs hcl hrun), hc,
    product_pair_gradState_sandwich hp hcl hdisj hrun hm⟩

/-- **Family 4 Concrete Eager-Uncomputation (`KaratsubaProduct ; Add(out, acc, c) ; Adj(KaratsubaProduct)`):**
    Composes `karatsubaProg` with ForShor's `addN` and `NProg.adj`, proving exact accumulation
    `(a * b + acc) mod 2^(2w)` into `acc`, exact clean return of ALL Karatsuba product + garbage
    wires (`CleanRange base res.next w`) AND all `addN` carries (`CleanOn c.qubits w`),
    frame preservation outside `acc`, and `Grad.gradState` transport. -/
theorem karatsuba_eager_add_clean_return (a b : List ℕ) (base : ℕ) (acc c cat : Reg)
    (st : Model.qs.Basis)
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base)
    (haccW : acc.width = 2 * a.length) (hcW : c.width + 1 = acc.width)
    (haccDisj : ∀ q ∈ acc.qubits ++ c.qubits, q ∉ a ++ b ∧ ¬ (base ≤ q ∧ q < (karatsubaBuild a b base).next))
    (haccC : (acc.qubits ++ c.qubits).Nodup)
    (hcatIn : ∀ q ∈ a ++ b, q ∉ cat.qubits)
    (hcatWork : ∀ q, base ≤ q → q < (karatsubaBuild a b base).next → q ∉ cat.qubits)
    (hcatAcc : ∀ q ∈ acc.qubits ++ c.qubits, q ∉ cat.qubits)
    (hcWork : CleanRange base (karatsubaBuild a b base).next st)
    (hcCarry : CleanOn c.qubits st) :
    let res := karatsubaBuild a b base
    let prog := res.prog ++ addN res.out acc.qubits c.qubits ++ NProg.adj res.prog
    ∃ w : Model.qs.Basis,
      RegEncoding.toNat acc w = (bitsVal a st * bitsVal b st + RegEncoding.toNat acc st) % 2 ^ acc.width ∧
      CleanRange base res.next w ∧
      CleanOn c.qubits w ∧
      FramePreserves (fun q => q ∉ acc.qubits) st w ∧
      GeneralLeaf.MeasuredAction prog
        (Grad.gradState (qs := Model.qs) cat st)
        (Grad.gradState (qs := Model.qs) cat w) := by
  intro res prog
  obtain ⟨hnextK, hlenO, hndO, hrngO, hp, hfwd, hw, _, _, _, _, _, hruns⟩ :=
    karatsuba_spec a b base hpos hlen hnd hbnd
  have hresNextEq : res.next = (karatsubaBuild a b base).next := rfl
  have hresOutLenEq : res.out.length = (karatsubaBuild a b base).out.length := rfl
  obtain ⟨hrunK, hvalK, hfrK⟩ := hruns st hcWork
  let u := sf_runB res.prog st
  let outReg : Reg := ⟨res.out, hndO⟩
  have hlay : EncodeY.Layout outReg acc c := by
    refine ⟨by change res.out.length = acc.width; omega,
      by omega, hcW, ?_⟩
    rw [List.nodup_append, List.nodup_append]
    have hAC := List.nodup_append.mp haccC
    refine ⟨⟨hndO, hAC.1, fun q hq r hr e => ?_⟩, hAC.2.1, fun q hq r hr e => ?_⟩
    · subst e
      exact (haccDisj q (List.mem_append_left _ hr)).2 (hrngO q hq)
    · subst e
      rcases List.mem_append.mp hq with h1 | h2
      · exact (haccDisj q (List.mem_append_right _ hr)).2 (hrngO q h1)
      · exact hAC.2.2 q h2 q hr rfl
  have hcCarryU : CleanOn c.qubits u := fun q hq =>
    (hfrK q (haccDisj q (List.mem_append_right _ hq)).2).trans (hcCarry q hq)
  obtain ⟨hrunAdd, hcCarryV, hfrAdd⟩ := addN_runs_clean outReg acc c hlay u hcCarryU
  let v := RegEncoding.writeNat acc ((RegEncoding.toNat outReg u + RegEncoding.toNat acc u) % 2 ^ acc.width) u
  have hdisjAdd : CatDisjoint cat (addN res.out acc.qubits c.qubits) :=
    catDisjoint_of_within (addN_within outReg acc c hlay) (fun q hq => by
      simp only [outReg, List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · have := hrngO q h1; exact hcatWork q this.1 this.2
      · exact hcatAcc q (List.mem_append_left _ h2)
      · exact hcatAcc q (List.mem_append_right _ h3))
  have hclAdd : ∀ o ∈ addN res.out acc.qubits c.qubits, sf_Cl o :=
    fun o ho => posCl_sfCl (addN_posCl outReg acc c hlay o ho)
  have hmAdd : GeneralLeaf.MeasuredAction (addN res.out acc.qubits c.qubits)
      (Grad.gradState (qs := Model.qs) cat u)
      ((1 : ℂ) • Grad.gradState (qs := Model.qs) cat v) := by
    rw [one_smul]
    exact catalyst_disjoint_gradState (pure_addN _ _ _) hclAdd hdisjAdd hrunAdd
  have hpresAct : ∀ q, (q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)) →
      RegEncoding.bit q v = RegEncoding.bit q u := fun q hq => by
    apply hfrAdd q
    intro haccM
    have hd := haccDisj q (List.mem_append_left _ haccM)
    rcases hq with h1 | h2
    · exact hd.1 h1
    · exact hd.2 h2
  have hclK : ∀ o ∈ res.prog, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwd o ho))
  let helpers := freshWires base (res.next - base)
  have hsubH : ∀ q ∈ helpers, q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next) := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_freshWires.mp hq
    exact Or.inr ⟨h1, by omega⟩
  have hcleanH : CleanOn helpers st :=
    cleanOn_freshWires le_rfl (by omega) hcWork
  obtain ⟨_, hcleanHW, hactW, houtW, hmFull⟩ :=
    product_pair_gradState_sandwich_frame hp hclK hw
      (fun q hq => by rcases hq with h1 | ⟨h1, h2⟩; exact hcatIn q h1; exact hcatWork q h1 h2)
      hsubH hcleanH hrunK hmAdd hpresAct
  rw [one_smul] at hmFull
  let w := sf_runB (NProg.adj res.prog) v
  have haccU : RegEncoding.toNat acc u = RegEncoding.toNat acc st :=
    sf_toNat_congr acc u st (fun q hq => hfrK q (haccDisj q (List.mem_append_left _ hq)).2)
  have houtU : RegEncoding.toNat outReg u = bitsVal a st * bitsVal b st :=
    (bitsVal_reg_eq_toNat outReg u).symm.trans hvalK
  have haccWval : RegEncoding.toNat acc w =
      (bitsVal a st * bitsVal b st + RegEncoding.toNat acc st) % 2 ^ acc.width := by
    have hsame : RegEncoding.toNat acc w = RegEncoding.toNat acc v :=
      sf_toNat_congr acc w v (fun q hq => houtW q (by
        have hd := haccDisj q (List.mem_append_left _ hq)
        intro hm; rcases hm with h1 | h2; exact hd.1 h1; exact hd.2 h2))
    rw [hsame, sf_toNat_writeNat acc _ u (Nat.mod_lt _ (Nat.two_pow_pos _)), houtU, haccU]
  have hcleanRngW : CleanRange base res.next w := fun q hq1 hq2 =>
    hcleanHW q (mem_freshWires.mpr ⟨hq1, by omega⟩)
  have hcCarryW : CleanOn c.qubits w := fun q hq => by
    have hnotAct : ¬ (q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)) := by
      have hd := haccDisj q (List.mem_append_right _ hq)
      intro hm; rcases hm with h1 | h2; exact hd.1 h1; exact hd.2 h2
    exact (houtW q hnotAct).trans (hcCarryV q hq)
  have hframeW : FramePreserves (fun q => q ∉ acc.qubits) st w := fun q hq => by
    by_cases hact : q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)
    · exact hactW q hact
    · exact (houtW q hact).trans ((hfrAdd q hq).trans (hfrK q (fun hr => hact (Or.inr hr))))
  exact ⟨w, haccWval, hcleanRngW, hcCarryW, hframeW, hmFull⟩

/-- Two's-complement signed Karatsuba builder using `multiTargetTree` sign extension +
    recursive 3-call `karatsubaBuild` (taking the low `2 * w` bits). -/
def signedKaratsubaBuild (a b : List ℕ) (base : ℕ) : KaratRes :=
  let w := a.length
  let aExt := freshWires base w
  let bExt := freshWires (base + w) w
  let pExtA := multiTargetTree (gq a (w - 1)) aExt
  let pExtB := multiTargetTree (gq b (w - 1)) bExt
  let rMul := karatsubaBuild (a ++ aExt) (b ++ bExt) (base + 2 * w)
  ⟨pExtA ++ pExtB ++ rMul.prog, rMul.out.take (2 * w), rMul.next⟩

/-- Lowered `NProg` of the signed Karatsuba multiplier (`multiTargetTree` + `karatsubaBuild`). -/
def signedKaratsubaProg (a b : List ℕ) (base : ℕ) : NProg :=
  (signedKaratsubaBuild a b base).prog

/-- Clean-return sandwich `signedKaratsubaProg ++ m ++ NProg.adj (signedKaratsubaProg)`. -/
def signedKaratsubaSandwich (a b : List ℕ) (base : ℕ) (m : NProg) : NProg :=
  signedKaratsubaProg a b base ++ m ++ NProg.adj (signedKaratsubaProg a b base)

/-- **Signed `KaratsubaProduct(w)` Specification (`multiTargetTree` + `karatsubaBuild`):**
    Sign-extends both `w`-bit operands via `multiTargetTree`, multiplies via recursive `karatsubaBuild`,
    and retains the low `2w` bits — proving `FwdPosCl`, `T_fwd = 4 * M_adj`, `4 ≤ T_fwd`, exact
    two's-complement modular product, and `WritesWithin [base, nxt)`. -/
theorem signedKaratsuba_spec (a b : List ℕ) (base : ℕ)
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base) :
    let w := a.length
    let res := signedKaratsubaBuild a b base
    base + 2 * w + 2 ≤ res.next ∧
    res.out.length = 2 * w ∧
    res.out.Nodup ∧
    (∀ q ∈ res.out, base ≤ q ∧ q < res.next) ∧
    res.prog.Pure ∧
    (∀ o ∈ res.prog, FwdPosCl o) ∧
    Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)) res.prog ∧
    WritesWithin (fun q => base ≤ q ∧ q < res.next) res.prog ∧
    res.prog.numMeas = 0 ∧
    (NProg.adj res.prog).tcost = 0 ∧
    res.prog.tcost = 4 * (NProg.adj res.prog).numMeas ∧
    4 ≤ res.prog.tcost ∧
    ∀ st : Model.qs.Basis, CleanRange base res.next st →
      let u := sf_runB res.prog st
      let sa := bitsVal a st + if RegEncoding.bit (gq a (w - 1)) st then 2 ^ w * (2 ^ w - 1) else 0
      let sb := bitsVal b st + if RegEncoding.bit (gq b (w - 1)) st then 2 ^ w * (2 ^ w - 1) else 0
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u = (sa * sb) % 2 ^ (2 * w) ∧
      FramePreserves (fun q => ¬ (base ≤ q ∧ q < res.next)) st u := by
  intro w res
  have hwDef : w = a.length := rfl
  let aExt := freshWires base w
  let bExt := freshWires (base + w) w
  let ca := gq a (w - 1)
  let cb := gq b (w - 1)
  have hcaMem : ca ∈ a := sf_gq_mem a (w - 1) (by omega)
  have hcbMem : cb ∈ b := sf_gq_mem b (w - 1) (by omega)
  have haExtNe : aExt ≠ [] := by
    intro he; have hlen' : aExt.length = w := freshWires_length base w
    rw [he, List.length_nil] at hlen'; omega
  have hbExtNe : bExt ≠ [] := by
    intro he; have hlen' : bExt.length = w := freshWires_length (base + w) w
    rw [he, List.length_nil] at hlen'; omega
  have hcaNot : ca ∉ aExt := fun hm => by
    have := hbnd ca (List.mem_append_left _ hcaMem); have := (mem_freshWires.mp hm).1; omega
  have hcbNot : cb ∉ bExt := fun hm => by
    have := hbnd cb (List.mem_append_right _ hcbMem); have := (mem_freshWires.mp hm).1; omega
  obtain ⟨paP, _, paW, _, _, _, paRun⟩ :=
    multiTargetTree_spec ca aExt haExtNe (freshWires_nodup base w) hcaNot
  have paF := multiTargetTree_fwdPosCl ca aExt haExtNe (freshWires_nodup base w) hcaNot
  have paWr := multiTargetTree_writesWithin ca aExt haExtNe (freshWires_nodup base w) hcaNot
  obtain ⟨pbP, _, pbW, _, _, _, pbRun⟩ :=
    multiTargetTree_spec cb bExt hbExtNe (freshWires_nodup (base + w) w) hcbNot
  have pbF := multiTargetTree_fwdPosCl cb bExt hbExtNe (freshWires_nodup (base + w) w) hcbNot
  have pbWr := multiTargetTree_writesWithin cb bExt hbExtNe (freshWires_nodup (base + w) w) hcbNot
  have hndAB := List.nodup_append.mp hnd
  have hndExt : ((a ++ aExt) ++ (b ++ bExt)).Nodup := by
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hndAB.1, freshWires_nodup base w, fun u hu v hv e => ?_⟩,
      ⟨hndAB.2.1, freshWires_nodup (base + w) w, fun u hu v hv e => ?_⟩, fun u hu v hv e => ?_⟩
    · subst e; have := hbnd u (List.mem_append_left _ hu); have := (mem_freshWires.mp hv).1; omega
    · subst e; have := hbnd u (List.mem_append_right _ hu); have := (mem_freshWires.mp hv).1; omega
    · subst e
      rcases List.mem_append.mp hu with h1 | h2 <;> rcases List.mem_append.mp hv with h3 | h4
      · exact hndAB.2.2 u h1 u h3 rfl
      · have := hbnd u (List.mem_append_left _ h1); have := (mem_freshWires.mp h4).1; omega
      · have := hbnd u (List.mem_append_right _ h3); have := (mem_freshWires.mp h2).1; omega
      · have := (mem_freshWires.mp h2).2; have := (mem_freshWires.mp h4).1; omega
  have hbndExt : ∀ q ∈ (a ++ aExt) ++ (b ++ bExt), q < base + 2 * w := fun q hq => by
    simp only [List.mem_append, aExt, bExt, mem_freshWires] at hq
    rcases hq with (h1 | ⟨_, h2⟩) | (h3 | ⟨_, h4⟩)
    · have := hbnd q (List.mem_append_left _ h1); omega
    · omega
    · have := hbnd q (List.mem_append_right _ h3); omega
    · omega
  have hlenAExt : (a ++ aExt).length = 2 * w := by
    simp only [List.length_append, aExt, freshWires_length, hwDef]; omega
  have hlenBExt : (b ++ bExt).length = 2 * w := by
    simp only [List.length_append, bExt, freshWires_length, ← hlen, hwDef]; omega
  obtain ⟨rmNext, rmLenO, rmNdO, rmRngO, rmP, rmF, rmW, rmWr, _, _, _, rmT4, rmRun⟩ :=
    karatsuba_spec (a ++ aExt) (b ++ bExt) (base + 2 * w) (by omega) (by omega) hndExt hbndExt
  set rMul := karatsubaBuild (a ++ aExt) (b ++ bExt) (base + 2 * w)
  have hresNextEq : res.next = rMul.next := rfl
  have hresPure : res.prog.Pure := pure_append (pure_append paP pbP) rmP
  have hresFwd : ∀ o ∈ res.prog, FwdPosCl o := fun o ho => by
    rcases List.mem_append.mp ho with h1 | h2
    · rcases List.mem_append.mp h1 with h11 | h12; exact paF o h11; exact pbF o h12
    · exact rmF o h2
  have hresWithin : Within (fun q => q ∈ a ++ b ∨ (base ≤ q ∧ q < res.next)) res.prog := by
    refine within_append (within_append ?_ ?_) ?_
    · exact within_mono (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact Or.inl (List.mem_append_left _ hcaMem)
        · have := mem_freshWires.mp hm; exact Or.inr ⟨this.1, by omega⟩) paW
    · exact within_mono (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hm
        · exact Or.inl (List.mem_append_right _ hcbMem)
        · have := mem_freshWires.mp hm; exact Or.inr ⟨by omega, by omega⟩) pbW
    · exact within_mono (fun q hq => by
        rcases hq with hm | ⟨h1, h2⟩
        · simp only [List.mem_append, aExt, bExt, mem_freshWires] at hm
          rcases hm with (h1 | ⟨h1, h2⟩) | (h3 | ⟨h3, h4⟩)
          · exact Or.inl (List.mem_append_left _ h1)
          · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inl (List.mem_append_right _ h3)
          · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, h2⟩) rmW
  have hresWrites : WritesWithin (fun q => base ≤ q ∧ q < res.next) res.prog :=
    writesWithin_append (writesWithin_append
      (writesWithin_mono (fun q hq => by have := mem_freshWires.mp hq; exact ⟨this.1, by omega⟩) paWr)
      (writesWithin_mono (fun q hq => by have := mem_freshWires.mp hq; exact ⟨by omega, by omega⟩) pbWr))
      (writesWithin_mono (fun q hq => ⟨by omega, hq.2⟩) rmWr)
  obtain ⟨hM0, hAdjT, hDual⟩ := forward_only_adj_counts res.prog hresFwd
  have hT4 : 4 ≤ res.prog.tcost := by
    change 4 ≤ (multiTargetTree ca aExt ++ multiTargetTree cb bExt ++ rMul.prog).tcost
    simp only [NProg.tcost_append]; omega
  have hresOutLen : res.out.length = 2 * w := by
    change (rMul.out.take (2 * w)).length = 2 * w
    exact List.length_take_of_le (by omega)
  refine ⟨rmNext, hresOutLen,
    nodup_take rmNdO (2 * w),
    fun q hq => by have := rmRngO q (List.mem_of_mem_take hq); exact ⟨by omega, this.2⟩,
    hresPure, hresFwd, hresWithin, hresWrites, hM0, hAdjT, hDual, hT4, fun st hc => ?_⟩
  let st1 := fanoutBasis ca aExt st
  let st2 := fanoutBasis cb bExt st1
  have r1 := paRun st
  have r2 := pbRun st1
  have hc2 : CleanRange (base + 2 * w) rMul.next st2 := fun q hq1 hq2 => by
    have hnotB : q ∉ bExt := fun hm => by have := (mem_freshWires.mp hm).2; omega
    have hnotA : q ∉ aExt := fun hm => by have := (mem_freshWires.mp hm).2; omega
    change (if q ∈ bExt then _ else _) = false
    simp only [hnotB, ite_false]
    change (if q ∈ aExt then _ else _) = false
    simp only [hnotA, ite_false]
    exact hc q (by omega) hq2
  obtain ⟨r3, hval3, _⟩ := rmRun st2 hc2
  have hrun := (r1.append r2).append r3
  have hclRes : ∀ o ∈ res.prog, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hresFwd o ho))
  have huEq : sf_runB res.prog st = sf_runB rMul.prog st2 :=
    Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) res.prog hclRes st).symm.trans hrun.ket)
  rw [← huEq] at hrun hval3
  have haVal : bitsVal (a ++ aExt) st2 =
      bitsVal a st + if RegEncoding.bit ca st then 2 ^ w * (2 ^ w - 1) else 0 := by
    rw [bitsVal_append]
    have haSame : bitsVal a st2 = bitsVal a st := bitsVal_congr (fun q hq => by
      have hqb := hbnd q (List.mem_append_left _ hq)
      have hnotB : q ∉ bExt := fun hm => by have := (mem_freshWires.mp hm).1; omega
      have hnotA : q ∉ aExt := fun hm => by have := (mem_freshWires.mp hm).1; omega
      change (if q ∈ bExt then _ else _) = _
      simp only [hnotB, ite_false]
      change (if q ∈ aExt then _ else _) = _
      simp only [hnotA, ite_false])
    have haExtVal : bitsVal aExt st2 = if RegEncoding.bit ca st then 2 ^ w - 1 else 0 := by
      have hbit : ∀ q ∈ aExt, RegEncoding.bit q st2 = RegEncoding.bit ca st := fun q hq => by
        have hqr := mem_freshWires.mp hq
        have hnotB : q ∉ bExt := fun hm => by have := (mem_freshWires.mp hm).1; omega
        change (if q ∈ bExt then _ else _) = _
        simp only [hnotB, ite_false]
        change (if q ∈ aExt then _ else _) = _
        simp only [hq, ite_true, hc q hqr.1 (by omega), Bool.false_xor]
      cases hca : RegEncoding.bit ca st
      · simp only [Bool.false_eq_true, ite_false]
        exact bitsVal_eq_zero_of_clean (fun q hq => (hbit q hq).trans hca)
      · simp only [ite_true]
        have haExtLen : aExt.length = w := freshWires_length base w
        rw [← haExtLen]
        exact bitsVal_const_true (fun q hq => (hbit q hq).trans hca)
    rw [haSame, haExtVal]
    cases RegEncoding.bit ca st
    · simp
    · simp only [ite_true, hwDef]
  have hbVal : bitsVal (b ++ bExt) st2 =
      bitsVal b st + if RegEncoding.bit cb st then 2 ^ w * (2 ^ w - 1) else 0 := by
    rw [bitsVal_append]
    have hbSame : bitsVal b st2 = bitsVal b st := bitsVal_congr (fun q hq => by
      have hqb := hbnd q (List.mem_append_right _ hq)
      have hnotB : q ∉ bExt := fun hm => by have := (mem_freshWires.mp hm).1; omega
      have hnotA : q ∉ aExt := fun hm => by have := (mem_freshWires.mp hm).1; omega
      change (if q ∈ bExt then _ else _) = _
      simp only [hnotB, ite_false]
      change (if q ∈ aExt then _ else _) = _
      simp only [hnotA, ite_false])
    have hcb1 : RegEncoding.bit cb st1 = RegEncoding.bit cb st := by
      have hnotA : cb ∉ aExt := fun hm => by
        have := hbnd cb (List.mem_append_right _ hcbMem); have := (mem_freshWires.mp hm).1; omega
      change (if cb ∈ aExt then _ else _) = _; simp only [hnotA, ite_false]
    have hbExtVal : bitsVal bExt st2 = if RegEncoding.bit cb st then 2 ^ w - 1 else 0 := by
      have hbit : ∀ q ∈ bExt, RegEncoding.bit q st2 = RegEncoding.bit cb st := fun q hq => by
        have hqr := mem_freshWires.mp hq
        have hnotA : q ∉ aExt := fun hm => by have := (mem_freshWires.mp hm).2; omega
        have hq1 : RegEncoding.bit q st1 = false := by
          change (if q ∈ aExt then _ else _) = _; simp only [hnotA, ite_false]
          exact hc q (by omega) (by omega)
        change (if q ∈ bExt then _ else _) = _
        simp only [hq, ite_true, hq1, hcb1, Bool.false_xor]
      cases hcbv : RegEncoding.bit cb st
      · simp only [Bool.false_eq_true, ite_false]
        exact bitsVal_eq_zero_of_clean (fun q hq => (hbit q hq).trans hcbv)
      · simp only [ite_true]
        have hbExtLen : bExt.length = w := freshWires_length (base + w) w
        rw [← hbExtLen]
        exact bitsVal_const_true (fun q hq => (hbit q hq).trans hcbv)
    rw [hbSame, hbExtVal, ← hlen]
    cases RegEncoding.bit cb st
    · simp
    · simp only [ite_true, hwDef]
  have hvalFinal : bitsVal res.out (sf_runB res.prog st) =
      ((bitsVal a st + if RegEncoding.bit ca st then 2 ^ w * (2 ^ w - 1) else 0) *
        (bitsVal b st + if RegEncoding.bit cb st then 2 ^ w * (2 ^ w - 1) else 0)) % 2 ^ (2 * w) := by
    change bitsVal (rMul.out.take (2 * w)) (sf_runB res.prog st) = _
    rw [bitsVal_take_eq_mod rMul.out (2 * w) (by omega), hval3, haVal, hbVal]
  exact ⟨hrun, hvalFinal, writesWithin_frame hclRes hresWrites hrun⟩

/-- **Signed Karatsuba Clean-Return & `Grad.gradState` Phase Sandwich:** -/
theorem signedKaratsuba_sandwich_clean_return (a b : List ℕ) (base : ℕ) (cat : Reg) (m : NProg)
    (st : Model.qs.Basis) (α : ℂ)
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base)
    (hcatIn : ∀ q ∈ a ++ b, q ∉ cat.qubits)
    (hcatWork : ∀ q, base ≤ q → q < (signedKaratsubaBuild a b base).next → q ∉ cat.qubits)
    (hc : CleanRange base (signedKaratsubaBuild a b base).next st)
    (hm : GeneralLeaf.MeasuredAction m
      (Grad.gradState (qs := Model.qs) cat (sf_runB (signedKaratsubaProg a b base) st))
      (α • Grad.gradState (qs := Model.qs) cat (sf_runB (signedKaratsubaProg a b base) st))) :
    let res := signedKaratsubaBuild a b base
    CatDisjoint cat res.prog ∧
    EncodeY.Runs Model.qs (res.prog ++ NProg.adj res.prog) st st ∧
    CleanRange base res.next st ∧
    GeneralLeaf.MeasuredAction (signedKaratsubaSandwich a b base m)
      (Grad.gradState (qs := Model.qs) cat st)
      (α • Grad.gradState (qs := Model.qs) cat st) := by
  intro res
  obtain ⟨_, _, _, _, hp, hfwd, hw, _, _, _, _, _, hruns⟩ :=
    signedKaratsuba_spec a b base hpos hlen hnd hbnd
  obtain ⟨hrun, _, _⟩ := hruns st hc
  have hcl : ∀ o ∈ res.prog, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwd o ho))
  have hdisj : CatDisjoint cat res.prog :=
    catDisjoint_of_within hw (fun q hq => by
      rcases hq with h1 | ⟨h1, h2⟩
      · exact hcatIn q h1
      · exact hcatWork q h1 h2)
  exact ⟨hdisj, hrun.append (EncodeY.inverse_runs Model.qs hcl hrun), hc,
    product_pair_gradState_sandwich hp hcl hdisj hrun hm⟩

#print axioms posCl_sfCl
#print axioms posCl_pure
#print axioms posCl_adjOp
#print axioms fwdPosCl_posCl
#print axioms fwdPosCl_fwdCl
#print axioms fwdCl_sfCl
#print axioms fwdCl_pure
#print axioms sfCl_adj
#print axioms sf_runF_of_not_writes
#print axioms writesWithin_frame
#print axioms ket_support_cc
#print axioms trace_of_runs
#print axioms andOK_iff_sf_AndF
#print axioms measuredAction_of_runs
#print axioms transport_within
#print axioms transport_adjoint_within
#print axioms catalyst_disjoint_gradState
#print axioms largestPow2Lt_bounds
#print axioms multiTargetTree_spec
#print axioms fanoutBasis_involutive
#print axioms multiTargetTree_self_inverse
#print axioms multiTargetTree_self_inverse_runB
#print axioms multiTargetFanout_runs
#print axioms multiTargetTree_eq_fanout
#print axioms bitwiseNot_spec
#print axioms bitwiseNot_involutive
#print axioms testBit_complement
#print axioms bitwiseNot_reg_runs
#print axioms complementSub_arith
#print axioms addN_posCl
#print axioms addN_counts
#print axioms addN_within
#print axioms addN_runs_clean
#print axioms complementSub_spec
#print axioms scaledAdd_shiftZero_clean_return
#print axioms addN_complementSub_cancel
#print axioms addN_archive_widths
#print axioms forward_only_adj_counts_cl
#print axioms forward_only_adj_counts
#print axioms product_pair_sandwich_runs
#print axioms product_pair_gradState_sandwich
#print axioms product_pair_gradState_sandwich_frame
#print axioms signedProduct_clean_return
#print axioms multiTargetTree_fwdPosCl
#print axioms multiTargetTree_writesWithin
#print axioms shiftR_spec
#print axioms shiftR_arith_of_clean
#print axioms shiftL_spec
#print axioms shiftR_shiftL_clean_return
#print axioms shiftL_shiftR_clean_return
#print axioms bitsVal_lt
#print axioms bitsVal_append
#print axioms bitsVal_congr
#print axioms bitsVal_eq_zero_of_clean
#print axioms bitsVal_take_eq_mod
#print axioms bitsVal_take_of_lt
#print axioms bitsVal_testBit
#print axioms bitsVal_reg_eq_toNat
#print axioms freshWires_length
#print axioms mem_freshWires
#print axioms freshWires_nodup
#print axioms karatsubaSandwich_single
#print axioms karatsuba_spec
#print axioms karatsuba_sandwich_clean_return
#print axioms karatsuba_eager_add_clean_return
#print axioms signedKaratsuba_spec
#print axioms signedKaratsuba_sandwich_clean_return

end Shor.VE2.Native.Siblings
