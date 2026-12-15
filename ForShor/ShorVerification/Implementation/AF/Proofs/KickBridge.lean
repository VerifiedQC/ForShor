import ForShor.ShorVerification.Implementation.AF.Proofs.Kick
import ForShor.ShorVerification.Implementation.AF.Proofs.KickReg
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.Proofs.Lowerer
import ForShor.ShorVerification.Implementation.AF.KickCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickLemmas

/-!
# The kick-form bridge (package P-AF15, promoted; `sf_runs/P-AF15/run1`, 4/4)

The run's declarations are in `Shor.AF.AF15` (renamed from `Shor.AF`, which the run used, so that they stay apart
from `Shor.AF11.*`). The P-AF15a lemmas the run took as hypotheses are discharged here, so the chain is closed:
* `AF.prodOps_run` (`thm:stream`): `KickLower.ProdOpsRunStmt`;
* `AF.prodOps_exactKet` (`thm:exact`): `KickLower.ProdExactKetStmt qs`;
* `AF.gadget_transport` (`thm:transport`): `KickLower.GadgetTransportStmt qs`;
* `AF.gadget_transportLow` (`thm:transportLow`): `KickLower.GadgetTransportLowStmt qs`.
No `sorry`.
-/

namespace Shor
namespace AF
namespace AF15

open KickForm KickLower



/-- The transient bit never blocks a child: `ChildSafe cfg ops s` says that, along the run of `ops` from `s`,
`cfg.t` is `false` whenever a child op fires (essential new definition; N6b, N7). -/
def sf_ChildSafe (cfg : Cfg) : List KOp → (ℕ → Bool) → Prop
  | [], _ => True
  | o :: os, s => (o.isChild = true → s cfg.t = false) ∧ sf_ChildSafe cfg os (KickForm.run [o] s).1

theorem sf_ublock_nochild (cfg : Cfg) (b : ℕ) (regs acc : List Part) :
    ∀ o ∈ (ublock cfg b regs acc).1, o.isChild = false := by
  unfold ublock
  have key : ∀ (rs : List Part) (st : List KOp × ℚ × List Part),
      (∀ o ∈ st.1, o.isChild = false) →
      ∀ o ∈ (rs.foldl (fun (st : List KOp × ℚ × List Part) R =>
        let (Q, s, coef) := R
        let fan := Q.map fun q => KOp.cnot b q
        (st.1 ++ fan ++ kreg' cfg Q s (-coef / 2) ++ fan, st.2.1 + coef / 2 * sumw Q.length s,
          addAcc st.2.2 Q s (coef / 2))) st).1, o.isChild = false := by
    intro rs
    induction rs with
    | nil => intro st h; simpa using h
    | cons R rs ih =>
        intro st h
        apply ih
        obtain ⟨Q, s, coef⟩ := R
        intro o ho
        simp only [List.mem_append, List.mem_map] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · exact h o ho
        · obtain ⟨q, -, rfl⟩ := ho; rfl
        · unfold kreg' at ho
          split_ifs at ho
          · simp at ho; subst ho; rfl
          · simp only [List.mem_map] at ho
            obtain ⟨qw, -, rfl⟩ := ho; rfl
        · obtain ⟨q, -, rfl⟩ := ho; rfl
  intro o ho
  simp only [List.mem_append, List.mem_singleton] at ho
  rcases ho with ho | rfl
  · exact key regs ([], 0, acc) (by simp) o ho
  · rfl

theorem sf_block_nochild (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc) :
    ∀ o ∈ (block cfg ctrl b regs A).1, o.isChild = false := by
  unfold block
  dsimp only
  split
  · simp
  · split
    · intro o ho; exact sf_ublock_nochild _ _ _ _ o ho
    · split
      · intro o ho
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with (rfl | ho) | rfl
        · rfl
        · exact sf_ublock_nochild _ _ _ _ o ho
        · rfl
      · intro o ho
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with ((ho | rfl) | ho) | rfl
        · exact sf_ublock_nochild _ _ _ _ o ho
        · rfl
        · exact sf_ublock_nochild _ _ _ _ o ho
        · rfl

theorem sf_flush_nochild (cfg : Cfg) (ctrl : Option ℕ) (A : Acc) :
    ∀ o ∈ flush cfg ctrl A, o.isChild = false := by
  unfold flush
  intro o ho
  simp only [List.mem_append, List.mem_flatMap] at ho
  rcases ho with ho | ⟨R, -, ho⟩
  · split at ho
    · exact sf_ublock_nochild _ _ _ _ o ho
    · simp at ho
  · unfold kreg' at ho
    split_ifs at ho
    · simp at ho; subst ho; rfl
    · simp only [List.mem_map] at ho
      obtain ⟨qw, -, rfl⟩ := ho; rfl

/-- N5a: a child op of a realised stream comes from a child event. -/
theorem sf_realise_child_src (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) (o : KOp)
    (ho : o ∈ realise cfg ctrl evs) :
    (∀ θ X Z, o = KOp.child θ X Z → ∃ l, Ev.op (Op.child l θ X Z) ∈ evs) ∧
    (∀ c θ X Z, o = KOp.cchild c θ X Z → ∃ l, Ev.op (Op.cchild l c θ X Z) ∈ evs) := by
  unfold realise at ho
  have key : ∀ (evs : List Ev) (st : List KOp × Acc), 
      o ∈ (evs.foldl (fun (st : List KOp × Acc) e =>
    match e with
    | .op o =>
        (st.1 ++ (match o with
          | .cnot c t => [KOp.cnot c t]
          | .tof a b t => [.tof a b t]
          | .tap θ a b => [.cnot a b, .kick b (-θ / 2), .cnot a b, .kick a (θ / 2), .kick b (θ / 2)]
          | .ctap θ c a b => [.tof c a cfg.t, .cnot cfg.t b, .kick b (-θ / 2), .cnot cfg.t b, .kick cfg.t (θ / 2),
              .kick b (θ / 2), .tof c a cfg.t]
          | .child _ θ X Z => [.child θ X Z]
          | .cchild _ c θ X Z => [.cchild c θ X Z]), st.2)
    | .blk b regs => let r := block cfg ctrl b regs st.2; (st.1 ++ r.1, r.2)
    | .fl => (st.1 ++ flush cfg ctrl st.2, {})) st).1 →
      o ∈ st.1 ∨ ((∀ θ X Z, o = KOp.child θ X Z → ∃ l, Ev.op (Op.child l θ X Z) ∈ evs) ∧
    (∀ c θ X Z, o = KOp.cchild c θ X Z → ∃ l, Ev.op (Op.cchild l c θ X Z) ∈ evs)) := by
    intro evs
    induction evs with
    | nil => intro st h; exact Or.inl h
    | cons e es ih =>
        intro st h
        rcases ih _ h with h | ⟨h1, h2⟩
        · by_cases hst : o ∈ st.1
          · exact Or.inl hst
          · right
            cases e with
            | op p =>
                simp only [List.mem_append] at h
                rcases h with h | h
                · exact absurd h hst
                · cases p <;> simp at h <;> (try subst h) <;> 
                  exact ⟨by intro θ X Z h'; simp_all, by intro c θ X Z h'; simp_all⟩
            | blk b regs =>
                simp only [List.mem_append] at h
                rcases h with h | h
                · exact absurd h hst
                · have := sf_block_nochild cfg ctrl b regs st.2 o h
                  refine ⟨?_, ?_⟩ <;> intros <;> subst_vars <;> simp [KOp.isChild] at this
            | fl =>
                simp only [List.mem_append] at h
                rcases h with h | h
                · exact absurd h hst
                · have := sf_flush_nochild cfg ctrl st.2 o h
                  refine ⟨?_, ?_⟩ <;> intros <;> subst_vars <;> simp [KOp.isChild] at this
        · right
          exact ⟨fun θ X Z h => by obtain ⟨l, hl⟩ := h1 θ X Z h; exact ⟨l, List.mem_cons_of_mem _ hl⟩,
                 fun c θ X Z h => by obtain ⟨l, hl⟩ := h2 c θ X Z h; exact ⟨l, List.mem_cons_of_mem _ hl⟩⟩
  rcases key evs ([], {}) ho with h | h
  · simp at h
  · exact h

theorem sf_departWith_mem (sp : SidePlan) (f : ℕ → ℤ → List Ev) (g : ℕ → ℤ → List Op)
    (hf : ∀ e γ, ∀ x ∈ f e γ, ∀ o, x ≠ Ev.op o) (o : Op)
    (h : Ev.op o ∈ departWith Ev.op sp f) : o ∈ departWith id sp g := by
  unfold departWith at h ⊢
  simp only [List.mem_append, List.mem_flatMap] at h ⊢
  rcases h with ⟨e, -, he⟩ | ⟨ad, had, h⟩
  · exact absurd rfl (hf _ _ _ he o)
  · right
    refine ⟨ad, had, ?_⟩
    split_ifs at h ⊢ <;>
    · simp only [List.mem_append, List.mem_map, List.mem_reverse] at h ⊢
      rcases h with (⟨a, ha, h⟩ | h) | ⟨a, ha, h⟩
      · cases h; left; left; exact ⟨_, ha, rfl⟩
      · exact absurd rfl (hf _ _ _ h o)
      · cases h; right; exact ⟨_, ha, rfl⟩

theorem sf_callChildK_mem (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) (o : Op)
    (h : Ev.op o ∈ callChildK l ctrl a X Z sx sz) : o ∈ callChild l ctrl a X Z sx sz := by
  unfold callChildK at h
  unfold callChild
  by_cases hw : X.width = 0 ∨ Z.width = 0
  · simp [hw] at h
  · simp only [hw, ↓reduceIte] at h ⊢
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · split_ifs at h <;> simp at h
    · simp at h
    · simp only [Ev.op.injEq] at h
      subst h
      exact List.mem_append_right _ (by cases ctrl <;> simp)

theorem sf_evalPPzK_mem (l : ℕ) (ctrl : Option ℕ) (α : Angle) (xs zs : Spec) (o : Op)
    (h : Ev.op o ∈ evalPPzK l ctrl α xs zs) : o ∈ evalPPz l ctrl α xs zs := by
  unfold evalPPzK at h
  unfold evalPPz
  split at h
  · split at h
    · simp at h
    · simp only [List.mem_append, List.mem_map] at h
      rename_i X sx r L f rp hrp
      simp only [hrp]
      simp only [List.mem_append]
      rcases h with ((h | h) | h) | ⟨o', ho', h⟩
      · left; left
        refine sf_departWith_mem _ _ _ ?_ o h
        intro e γ x hx o hxo
        simp [blocksAgainst] at hx; subst hx; cases hxo
      · simp at h
      · left; right; exact sf_callChildK_mem _ _ _ _ _ _ _ _ h
      · cases h; right; exact ho'
  · exact sf_callChildK_mem _ _ _ _ _ _ _ _ h
  · simp at h

theorem sf_evalPPK_mem (l : ℕ) (ctrl : Option ℕ) (α : Angle) (xs zs : Spec) (o : Op)
    (h : Ev.op o ∈ evalPPK l ctrl α xs zs) : o ∈ evalPP l ctrl α xs zs := by
  unfold evalPPK at h
  unfold evalPP
  dsimp only at h ⊢
  generalize (norm xs α).1 = nx at h ⊢
  generalize (norm zs (norm xs α).2).1 = nz1 at h ⊢
  generalize (norm zs (norm xs α).2).2 = nz2 at h ⊢
  cases nx with
  | row r L f =>
    dsimp only at h ⊢
    cases hrp : planRow r f with
    | none => simp [hrp] at h
    | some rp =>
      simp only [hrp] at h ⊢
      simp only [List.mem_append, List.mem_map] at h ⊢
      rcases h with ((h | h) | h) | ⟨o', ho', h⟩
      · left; left
        refine sf_departWith_mem _ _ _ ?_ o h
        intro e γ x hx o hxo
        simp [blocksAgainst] at hx; subst hx; cases hxo
      · simp at h
      · left; right; exact sf_evalPPzK_mem _ _ _ _ _ _ h
      · cases h; right; exact ho'
  | reg X sx => exact sf_evalPPzK_mem _ _ _ _ _ _ h

/-- N5b: the child events of `evalPPK` are the child ops of `evalPP`. -/
theorem sf_evalPPK_child (l : ℕ) (ctrl : Option ℕ) (α : Angle) (xs zs : Spec) :
    (∀ l' θ X Z, Ev.op (Op.child l' θ X Z) ∈ evalPPK l ctrl α xs zs →
      Op.child l' θ X Z ∈ evalPP l ctrl α xs zs) ∧
    (∀ l' c θ X Z, Ev.op (Op.cchild l' c θ X Z) ∈ evalPPK l ctrl α xs zs →
      Op.cchild l' c θ X Z ∈ evalPP l ctrl α xs zs) :=
  ⟨fun _ _ _ _ h => sf_evalPPK_mem _ _ _ _ _ _ h, fun _ _ _ _ _ h => sf_evalPPK_mem _ _ _ _ _ _ h⟩

/-- N5c: the child ops of the kick-form node program satisfy `OpOK`. -/
theorem sf_nodeOpsK_child_ok (k W : ℕ) (pts : List Operations.Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (xs zs : Reg) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ ev ∈ nodeOpsK k pts c ctrl phi xs zs W, ∀ l θ X Z,
      (ev = Ev.op (Op.child l θ X Z) →
        (∀ q ∈ X.qubits, q ∈ xs.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ zs.qubits)) ∧
      (∀ c', ev = Ev.op (Op.cchild l c' θ X Z) →
        ctrl = some c' ∧ (∀ q ∈ X.qubits, q ∈ xs.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ zs.qubits)) := by
  intro ev hev l θ X Z
  have hmem : ∀ o : Op, ev = Ev.op o → o ∈ nodeOps k pts c ctrl phi xs zs W := by
    intro o ho
    subst ho
    unfold nodeOpsK at hev
    unfold nodeOps
    simp only [List.mem_flatMap] at hev ⊢
    obtain ⟨l', hl', h⟩ := hev
    exact ⟨l', hl', sf_evalPPK_mem _ _ _ _ _ _ h⟩
  refine ⟨fun h => ?_, fun c' h => ?_⟩
  · have := AFP3.nodeOps_ok0 k W pts c ctrl phi xs zs hk hW hx hz _ (hmem _ h)
    exact ⟨this.1, this.2.1⟩
  · have := AFP3.nodeOps_ok0 k W pts c ctrl phi xs zs hk hW hx hz _ (hmem _ h)
    exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem sf_ofReg_owned (R : Reg) : (ExtReg.ofReg R).ownedQubits = R.qubits := by
  simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty]

theorem sf_sub_prodHyps (cfg : Cfg) (c' : Option ℕ) (x z : ExtReg) (hp : ProdHyps cfg c' x z)
    (X Z : Reg) (hX : ∀ q ∈ X.qubits, q ∈ x.ownedQubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.ownedQubits) :
    ProdHyps cfg c' (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  obtain ⟨hd, hc, hx, hz⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ExtReg.OwnedDisjoint, sf_ofReg_owned, sf_ofReg_owned]
    intro q hq hq'
    exact hd (hX q hq) (hZ q hq')
  · intro c hc'
    obtain ⟨h1, h2, h3⟩ := hc c hc'
    rw [sf_ofReg_owned, sf_ofReg_owned]
    exact ⟨fun h => h1 (hX c h), fun h => h2 (hZ c h), h3⟩
  · rw [sf_ofReg_owned]; exact fun h => hx (hX _ h)
  · rw [sf_ofReg_owned]; exact fun h => hz (hZ _ h)

/-- N5: static child facts: every child op of the realised node stream has operands inside the active limbs,
hence the product hypotheses of the child. -/
theorem sf_child_static (cfg : Cfg) (T : ToomCookTable) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : Shaveable T x.width z.width) (hp : ProdHyps cfg ctrl x z) :
    ∀ o ∈ realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active
        (phaseLimbWidth x z T.k)),
      (∀ θ X Z, o = KOp.child θ X Z → ProdHyps cfg none (ExtReg.ofReg X) (ExtReg.ofReg Z)) ∧
      (∀ c θ X Z, o = KOp.cchild c θ X Z → ProdHyps cfg (some c) (ExtReg.ofReg X) (ExtReg.ofReg Z)) := by
  intro o ho
  obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
  have hsrc := sf_realise_child_src _ _ _ o ho
  have hown : ∀ (e : ExtReg) (R : Reg), (∀ q ∈ R.qubits, q ∈ e.active.qubits) →
      ∀ q ∈ R.qubits, q ∈ e.ownedQubits := fun e R h q hq =>
    List.mem_append_left _ (h q hq)
  refine ⟨fun θ X Z h => ?_, fun c θ X Z h => ?_⟩
  · obtain ⟨l, hl⟩ := hsrc.1 θ X Z h
    have := sf_nodeOpsK_child_ok T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) ctrl phi x.active z.active
      hk hW hx hz _ hl l θ X Z
    obtain ⟨hXZ, -⟩ := this
    obtain ⟨h1, h2⟩ := hXZ rfl
    exact sf_sub_prodHyps cfg none x z (by
      obtain ⟨a, b, c, d⟩ := hp
      exact ⟨a, by simp, c, d⟩) X Z (hown x X h1) (hown z Z h2)
  · obtain ⟨l, hl⟩ := hsrc.2 c θ X Z h
    have := sf_nodeOpsK_child_ok T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) ctrl phi x.active z.active
      hk hW hx hz _ hl l θ X Z
    obtain ⟨-, hc⟩ := this
    obtain ⟨hct, h1, h2⟩ := hc c rfl
    subst hct
    exact sf_sub_prodHyps cfg (some c) x z hp X Z (hown x X h1) (hown z Z h2)



theorem sf_g3_run_cons_bits (o : KOp) (os : List KOp) (s : ℕ → Bool) :
    (KickForm.run (o :: os) s).1 = (KickForm.run os (KickForm.run [o] s).1).1 := by
  rw [← List.singleton_append, AF11.SFB.sf_run_append]

theorem sf_g3_run_append_bits (l₁ l₂ : List KOp) (s : ℕ → Bool) :
    (KickForm.run (l₁ ++ l₂) s).1 = (KickForm.run l₂ (KickForm.run l₁ s).1).1 := by
  rw [AF11.SFB.sf_run_append]

theorem sf_ChildSafe_append (cfg : Cfg) (l₁ l₂ : List KOp) (s : ℕ → Bool) :
    sf_ChildSafe cfg (l₁ ++ l₂) s ↔
      sf_ChildSafe cfg l₁ s ∧ sf_ChildSafe cfg l₂ (KickForm.run l₁ s).1 := by
  induction l₁ generalizing s with
  | nil => simp [sf_ChildSafe, AF11.SFB.sf_run_nil]
  | cons o l ih =>
    simp only [List.cons_append, sf_ChildSafe]
    rw [ih, sf_g3_run_cons_bits o l s]
    exact and_assoc.symm

theorem sf_ChildSafe_childfree (cfg : Cfg) (l : List KOp) (h : ∀ o ∈ l, o.isChild = false)
    (s : ℕ → Bool) : sf_ChildSafe cfg l s := by
  induction l generalizing s with
  | nil => trivial
  | cons o l ih =>
    refine ⟨fun h' => ?_, ih (fun o' ho' => h o' (by simp [ho'])) _⟩
    rw [h o (by simp)] at h'; exact absurd h' (by simp)

/-- A chunk that restores every bit and has no child op. -/
def sf_Fix (l : List KOp) : Prop := (∀ s, (KickForm.run l s).1 = s) ∧ ∀ o ∈ l, o.isChild = false

theorem sf_Fix_nil : sf_Fix [] := ⟨fun _ => rfl, by simp⟩

theorem sf_Fix_append {l₁ l₂ : List KOp} (h₁ : sf_Fix l₁) (h₂ : sf_Fix l₂) : sf_Fix (l₁ ++ l₂) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [sf_g3_run_append_bits, h₁.1, h₂.1]
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · exact h₁.2 o ho
    · exact h₂.2 o ho

theorem sf_Fix_flatMap {α : Type} (f : α → List KOp) : ∀ (l : List α), (∀ a ∈ l, sf_Fix (f a)) →
    sf_Fix (l.flatMap f) := by
  intro l
  induction l with
  | nil => intro _; exact sf_Fix_nil
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons]
    exact sf_Fix_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sf_Fix_kick (b : ℕ) (θ : ℚ) : sf_Fix [KOp.kick b θ] := by
  refine ⟨fun s => ?_, by simp [KOp.isChild]⟩
  rw [AF11.SFB.sf_run_single]
  simp [AF11.SFB.sf_stp, stepOn]

theorem sf_Fix_kreg' (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) : sf_Fix (kreg' cfg Q sg coef) := by
  refine ⟨fun s => by rw [AF11.SFB.sf_kreg'_run], ?_⟩
  intro o ho
  unfold kreg' at ho
  split_ifs at ho
  · simp at ho; subst ho; rfl
  · simp only [List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho; rfl

/-- Pointwise CNOT. -/
def sf_cx (c q : ℕ) (s : ℕ → Bool) : ℕ → Bool := fun x => if c ≠ q ∧ s c = true ∧ x = q then !s x else s x

theorem sf_run_cnot_bits (c q : ℕ) (s : ℕ → Bool) : (KickForm.run [KOp.cnot c q] s).1 = sf_cx c q s := by
  funext x
  rw [AF11.SFB.sf_run_single]
  by_cases h : c = q <;> by_cases hs : s c <;> by_cases hx : x = q <;>
    simp [AF11.SFB.sf_stp, stepOn, sf_cx, h, hs, hx, AF.flip]

theorem sf_cx_ctrl (c q : ℕ) (s : ℕ → Bool) : sf_cx c q s c = s c := by
  unfold sf_cx; split_ifs with h
  · exact (h.1 h.2.2).elim
  · rfl

theorem sf_cx_invol (c q : ℕ) (s : ℕ → Bool) : sf_cx c q (sf_cx c q s) = s := by
  funext x
  have hc := sf_cx_ctrl c q s
  unfold sf_cx at hc ⊢
  by_cases h : c = q <;> by_cases hs : s c <;> by_cases hx : x = q <;> simp_all

theorem sf_cx_comm (c p q : ℕ) (s : ℕ → Bool) : sf_cx c q (sf_cx c p s) = sf_cx c p (sf_cx c q s) := by
  funext x
  have hp := sf_cx_ctrl c p s
  have hq := sf_cx_ctrl c q s
  unfold sf_cx at hp hq ⊢
  by_cases h1 : c = q <;> by_cases h2 : c = p <;> by_cases hs : s c <;> by_cases hx : x = q <;>
    by_cases hy : x = p <;> simp_all

theorem sf_fan_bits (c : ℕ) : ∀ (Q : List ℕ) (s : ℕ → Bool),
    (KickForm.run (Q.map (KOp.cnot c)) s).1 = Q.foldl (fun s q => sf_cx c q s) s := by
  intro Q
  induction Q with
  | nil => intro s; rfl
  | cons q Q ih =>
    intro s
    rw [List.map_cons, sf_g3_run_cons_bits, sf_run_cnot_bits, ih]
    rfl

theorem sf_fold_cx_comm (c p : ℕ) : ∀ (Q : List ℕ) (s : ℕ → Bool),
    Q.foldl (fun s q => sf_cx c q s) (sf_cx c p s) = sf_cx c p (Q.foldl (fun s q => sf_cx c q s) s) := by
  intro Q
  induction Q with
  | nil => intro s; rfl
  | cons q Q ih =>
    intro s
    simp only [List.foldl_cons]
    rw [sf_cx_comm c p q, ih]

theorem sf_fold_cx_twice (c : ℕ) : ∀ (Q : List ℕ) (s : ℕ → Bool),
    Q.foldl (fun s q => sf_cx c q s) (Q.foldl (fun s q => sf_cx c q s) s) = s := by
  intro Q
  induction Q with
  | nil => intro s; rfl
  | cons q Q ih =>
    intro s
    simp only [List.foldl_cons]
    rw [← sf_fold_cx_comm, sf_cx_invol, ih]

theorem sf_Fix_fan (c : ℕ) (Q : List ℕ) (K : List KOp) (hK : sf_Fix K) :
    sf_Fix (Q.map (KOp.cnot c) ++ K ++ Q.map (KOp.cnot c)) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [sf_g3_run_append_bits, sf_g3_run_append_bits, hK.1, sf_fan_bits, sf_fan_bits, sf_fold_cx_twice]
  · intro o ho
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with (⟨_, _, rfl⟩ | ho) | ⟨_, _, rfl⟩
    · rfl
    · exact hK.2 o ho
    · rfl

theorem sf_Fix_ublock (cfg : Cfg) (b : ℕ) (regs acc : List Part) : sf_Fix (ublock cfg b regs acc).1 := by
  rw [AF11.SFB.sf_ublock_ops]
  exact sf_Fix_append (sf_Fix_flatMap _ _ fun R _ => sf_Fix_fan _ _ _ (sf_Fix_kreg' _ _ _ _)) (sf_Fix_kick _ _)

/-- Pointwise Toffoli. -/
def sf_tx (a c t : ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  fun x => if a ≠ c ∧ a ≠ t ∧ c ≠ t ∧ s a = true ∧ s c = true ∧ x = t then !s x else s x

theorem sf_run_tof_bits (a c t : ℕ) (s : ℕ → Bool) : (KickForm.run [KOp.tof a c t] s).1 = sf_tx a c t s := by
  funext x
  rw [AF11.SFB.sf_run_single]
  by_cases h1 : a = c <;> by_cases h2 : a = t <;> by_cases h3 : c = t <;> by_cases ha : s a <;>
    by_cases hc : s c <;> by_cases hx : x = t <;>
    simp [AF11.SFB.sf_stp, stepOn, sf_tx, h1, h2, h3, ha, hc, hx, AF.flip]

theorem sf_tx_invol (a c t : ℕ) (s : ℕ → Bool) : sf_tx a c t (sf_tx a c t s) = s := by
  funext x
  unfold sf_tx
  by_cases h1 : a = c <;> by_cases h2 : a = t <;> by_cases h3 : c = t <;> by_cases ha : s a <;>
    by_cases hc : s c <;> by_cases hx : x = t <;> simp_all

theorem sf_Fix_tof (a c t : ℕ) (K : List KOp) (hK : sf_Fix K) :
    sf_Fix ([KOp.tof a c t] ++ K ++ [KOp.tof a c t]) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [sf_g3_run_append_bits, sf_g3_run_append_bits, hK.1, sf_run_tof_bits, sf_run_tof_bits, sf_tx_invol]
  · intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with (rfl | ho) | rfl
    · rfl
    · exact hK.2 o ho
    · rfl

theorem sf_Fix_cnotPair (c b : ℕ) (K₁ K₂ : List KOp) (h₁ : sf_Fix K₁) (h₂ : sf_Fix K₂) :
    sf_Fix (K₁ ++ [KOp.cnot c b] ++ K₂ ++ [KOp.cnot c b]) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [sf_g3_run_append_bits, sf_g3_run_append_bits, sf_g3_run_append_bits, h₁.1, h₂.1,
      sf_run_cnot_bits, sf_run_cnot_bits, sf_cx_invol]
  · intro o ho
    simp only [List.mem_append, List.mem_singleton] at ho
    rcases ho with ((ho | rfl) | ho) | rfl
    · exact h₁.2 o ho
    · rfl
    · exact h₂.2 o ho
    · rfl

theorem sf_Fix_block (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc) :
    sf_Fix (block cfg ctrl b regs A).1 := by
  by_cases h : (regs.filter (·.1 ≠ [])).isEmpty = true
  · rw [AF11.SFB.sf_block_empty cfg ctrl b regs A h]; exact sf_Fix_nil
  · rcases ctrl with _ | c
    · rw [AF11.SFB.sf_block_none cfg b regs A h]; exact sf_Fix_ublock _ _ _ _
    · by_cases hand : cfg.ctlAnd = true
      · rw [AF11.SFB.sf_block_and cfg c b regs A h hand]
        exact sf_Fix_tof _ _ _ _ (sf_Fix_ublock _ _ _ _)
      · rw [AF11.SFB.sf_block_cnot cfg c b regs A h hand]
        exact sf_Fix_cnotPair _ _ _ _ (sf_Fix_ublock _ _ _ _) (sf_Fix_ublock _ _ _ _)

theorem sf_Fix_flush (cfg : Cfg) (ctrl : Option ℕ) (A : Acc) : sf_Fix (flush cfg ctrl A) := by
  have hk : ∀ acc : List Part, sf_Fix (acc.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2) :=
    fun acc => sf_Fix_flatMap _ _ fun R _ => sf_Fix_kreg' _ _ _ _
  unfold flush
  rcases ctrl with _ | c <;> rcases hA : A.cacc with _ | ⟨d, ds⟩ <;> simp only []
  · exact sf_Fix_append sf_Fix_nil (hk _)
  · exact sf_Fix_append sf_Fix_nil (hk _)
  · exact sf_Fix_append sf_Fix_nil (hk _)
  · exact sf_Fix_append (sf_Fix_ublock _ _ _ _) (hk _)

/-- From any `s` with the transient clear: the transient is clear at each child op, and after the chunk. -/
def sf_Good (cfg : Cfg) (l : List KOp) : Prop :=
  ∀ s : ℕ → Bool, s cfg.t = false → sf_ChildSafe cfg l s ∧ (KickForm.run l s).1 cfg.t = false

theorem sf_Good_nil (cfg : Cfg) : sf_Good cfg [] := fun _s hs => ⟨trivial, hs⟩

theorem sf_Good_append (cfg : Cfg) {l₁ l₂ : List KOp} (h₁ : sf_Good cfg l₁) (h₂ : sf_Good cfg l₂) :
    sf_Good cfg (l₁ ++ l₂) := by
  intro s hs
  obtain ⟨c1, t1⟩ := h₁ s hs
  obtain ⟨c2, t2⟩ := h₂ _ t1
  exact ⟨(sf_ChildSafe_append cfg l₁ l₂ s).2 ⟨c1, c2⟩, by rw [sf_g3_run_append_bits]; exact t2⟩

theorem sf_Good_of_Fix (cfg : Cfg) {l : List KOp} (h : sf_Fix l) : sf_Good cfg l :=
  fun s hs => ⟨sf_ChildSafe_childfree cfg l h.2 s, by rw [h.1]; exact hs⟩

/-- The op events allowed: CNOT/Toffoli not writing the transient, children. -/
def sf_opT (t : ℕ) : Op → Prop
  | .cnot _ q => q ≠ t
  | .tof _ _ q => q ≠ t
  | .tap _ _ _ => False
  | .ctap _ _ _ _ => False
  | .child _ _ _ _ => True
  | .cchild _ _ _ _ _ => True

theorem sf_Good_chunk (cfg : Cfg) (ctrl : Option ℕ) (A : Acc) (e : Ev)
    (he : ∀ o, e = Ev.op o → sf_opT cfg.t o) :
    sf_Good cfg (AF11.SFB.sf_realiseStep cfg ctrl ([], A) e).1 := by
  cases e with
  | blk b regs =>
    simp only [AF11.SFB.sf_realiseStep, List.nil_append]
    exact sf_Good_of_Fix cfg (sf_Fix_block _ _ _ _ _)
  | fl =>
    simp only [AF11.SFB.sf_realiseStep, List.nil_append]
    exact sf_Good_of_Fix cfg (sf_Fix_flush _ _ _)
  | op o =>
    have ho := he o rfl
    cases o with
    | cnot c q =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro s hs
      refine ⟨⟨fun h => absurd h (by simp [KOp.isChild]), trivial⟩, ?_⟩
      rw [sf_run_cnot_bits]; unfold sf_cx
      rw [ite_eq_right (fun h => ho h.2.2.symm)]; exact hs
    | tof a c q =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro s hs
      refine ⟨⟨fun h => absurd h (by simp [KOp.isChild]), trivial⟩, ?_⟩
      rw [sf_run_tof_bits]; unfold sf_tx
      rw [ite_eq_right (fun h => ho h.2.2.2.2.2.symm)]; exact hs
    | tap => exact ho.elim
    | ctap => exact ho.elim
    | child l θ X Z =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro s hs
      refine ⟨⟨fun _ => hs, trivial⟩, ?_⟩
      rw [AF11.SFB.sf_run_single]; simpa [AF11.SFB.sf_stp, stepOn] using hs
    | cchild l c θ X Z =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro s hs
      refine ⟨⟨fun _ => hs, trivial⟩, ?_⟩
      rw [AF11.SFB.sf_run_single]; simpa [AF11.SFB.sf_stp, stepOn] using hs

theorem sf_Good_realiseFrom (cfg : Cfg) (ctrl : Option ℕ) : ∀ (evs : List Ev),
    (∀ o, Ev.op o ∈ evs → sf_opT cfg.t o) → ∀ st : List KOp × Acc, sf_Good cfg st.1 →
      sf_Good cfg (AF11.SFB.sf_realiseFrom cfg ctrl evs st).1 := by
  intro evs
  induction evs with
  | nil => intro _ st h; exact h
  | cons e es ih =>
    intro hev st hst
    have h1 : AF11.SFB.sf_realiseFrom cfg ctrl (e :: es) st =
        AF11.SFB.sf_realiseFrom cfg ctrl es (AF11.SFB.sf_realiseStep cfg ctrl st e) := rfl
    rw [h1]
    apply ih (fun o ho => hev o (List.mem_cons_of_mem _ ho))
    obtain ⟨ops0, A⟩ := st
    rw [AF11.SFB.sf_realiseStep_ops]
    exact sf_Good_append cfg hst
      (sf_Good_chunk cfg ctrl A e (fun o heo => hev o (by rw [← heo]; exact List.mem_cons_self)))

theorem sf_realise_childSafe (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev)
    (hev : ∀ o, Ev.op o ∈ evs → sf_opT cfg.t o) (s : ℕ → Bool) (hs : s cfg.t = false) :
    sf_ChildSafe cfg (realise cfg ctrl evs) s := by
  rw [AF11.SFB.sf_realise_eq]
  exact (sf_Good_realiseFrom cfg ctrl evs hev ([], {}) (sf_Good_nil cfg) s hs).1

theorem sf_opT_of_ok (t : ℕ) (xs zs : Reg) (ctrl : Option ℕ) (o : Op) (ht : t ∉ xs.qubits ++ zs.qubits)
    (hok : AFP3.OpOK xs zs ctrl o) (h0 : (∃ c q, o = Op.cnot c q) ∨ (∃ a b q, o = Op.tof a b q)) :
    sf_opT t o := by
  rcases h0 with ⟨c, q, rfl⟩ | ⟨a, b, q, rfl⟩
  · exact fun h => ht (h ▸ hok.2)
  · exact fun h => ht (h ▸ hok.2.2)

theorem sf_depart_opT (t : ℕ) (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : AFP3.SideOK (xs.qubits ++ zs.qubits) sp) (ht : t ∉ xs.qubits ++ zs.qubits)
    (P : List (List ℕ × Bool × ℤ)) (a : Angle) (o : Op)
    (ho : Ev.op o ∈ departWith Ev.op sp (blocksAgainst P a)) : sf_opT t o := by
  rcases AF11.SFB.sf_depart_mem sp P a _ ho with ⟨ad, had, o', he, hm⟩ | ⟨b, γ, he, _⟩
  · cases he
    obtain ⟨hl, _, hA, hB⟩ := hsp.adders ad had
    rcases hm with hm | hm
    · exact sf_opT_of_ok t xs zs ctrl o ht (AFP3.majHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o hm)
        (alg_majHalf_ops0 _ _ _ o hm)
    · exact sf_opT_of_ok t xs zs ctrl o ht (AFP3.umaHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o hm)
        (alg_umaHalf_ops0 _ _ _ o hm)
  · cases he

theorem sf_ret_opT (t : ℕ) (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : AFP3.SideOK (xs.qubits ++ zs.qubits) sp) (ht : t ∉ xs.qubits ++ zs.qubits) (o : Op)
    (ho : Ev.op o ∈ (retOps sp).map Ev.op) : sf_opT t o := by
  obtain ⟨o', ho', he⟩ := List.mem_map.1 ho
  cases he
  exact sf_opT_of_ok t xs zs ctrl o ht (AFP3.retOps_ok xs zs ctrl sp hsp o ho')
    (AF11.SFB.sf_retOps_ops0 sp o ho')

theorem sf_callChildK_opT (t l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) (o : Op)
    (ho : Ev.op o ∈ callChildK l ctrl a X Z sx sz) : sf_opT t o := by
  cases ctrl <;> unfold callChildK at ho <;> split_ifs at ho <;> simp at ho <;> subst ho <;> trivial

theorem sf_evalPPzK_opT (t : ℕ) (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (ht : t ∉ xs.qubits ++ zs.qubits) (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ o, Ev.op o ∈ evalPPzK l ctrl a X Z → sf_opT t o := by
  intro o ho
  cases X with
  | row r L f => simp [evalPPzK] at ho
  | reg X sx =>
    cases Z with
    | reg Z sz => exact sf_callChildK_opT t l ctrl a X Z sx sz o ho
    | row r L f =>
      obtain ⟨hl, hnd, hw, hfl⟩ := hZ
      rcases hp : planRow r f with _ | rp
      · simp [evalPPzK, hp] at ho
      · simp only [evalPPzK, hp] at ho
        have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
          (fun q hq => List.mem_append_right _ (hfl q hq))
        rcases List.mem_append.1 ho with ho | ho
        · rcases List.mem_append.1 ho with ho | ho
          · rcases List.mem_append.1 ho with ho | ho
            · exact sf_depart_opT t xs zs ctrl _ hsp ht _ _ o ho
            · simp at ho
          · exact sf_callChildK_opT t l ctrl _ _ _ _ _ o ho
        · exact sf_ret_opT t xs zs ctrl _ hsp ht o ho

theorem sf_evalPPK_opT (t : ℕ) (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (ht : t ∉ xs.qubits ++ zs.qubits) (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ o, Ev.op o ∈ evalPPK l ctrl a X Z → sf_opT t o := by
  intro o ho
  have hnx := AFP3.norm_ok xs X a hX
  have hnz := AFP3.norm_ok zs Z (norm X a).2 hZ
  simp only [evalPPK] at ho
  generalize (norm Z (norm X a).2) = nz at ho hnz
  generalize (norm X a).1 = nx1 at ho hnx
  cases nx1 with
  | reg X' sx => exact sf_evalPPzK_opT t xs zs ctrl l _ _ _ ht hnx hnz o ho
  | row r L f =>
    obtain ⟨hl, hnd, hw, hfl⟩ := hnx
    rcases hp : planRow r f with _ | rp
    · simp [hp] at ho
    · simp only [hp] at ho
      have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
        (fun q hq => List.mem_append_left _ (hfl q hq))
      have hsp' := AFP3.sidePlan_ok xs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
      rcases List.mem_append.1 ho with ho | ho
      · rcases List.mem_append.1 ho with ho | ho
        · rcases List.mem_append.1 ho with ho | ho
          · exact sf_depart_opT t xs zs ctrl _ hsp ht _ _ o ho
          · simp at ho
        · exact sf_evalPPzK_opT t xs zs ctrl l _ (.reg (sidePlan L f rp).R false) _ ht
            ⟨hsp'.R, AFP3.sidePlan_R_width xs L f r rp hp hl (fun R hR => (hw R hR).2)⟩ hnz o ho
      · exact sf_ret_opT t xs zs ctrl _ hsp ht o ho

theorem sf_nodeOpsK_opT (t k W : ℕ) (pts : List Operations.Point) (c : ℕ → ℚ) (ctrl : Option ℕ)
    (phi : Angle) (xs zs : Reg) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width)
    (ht : t ∉ xs.qubits ++ zs.qubits) :
    ∀ o, Ev.op o ∈ nodeOpsK k pts c ctrl phi xs zs W → sf_opT t o := by
  intro o ho
  unfold nodeOpsK at ho
  simp only [List.mem_flatMap, List.mem_range] at ho
  obtain ⟨l, hl, ho⟩ := ho
  have hxs := limbs_struct xs k W (by omega) (by omega) hx
  have hzs := limbs_struct zs k W (by omega) (by omega) hz
  have hrow : (row k (pts.getD l (.int 0))).length = k := by simp [row]
  refine sf_evalPPK_opT t xs zs ctrl l _ _ _ ht ?_ ?_ o ho
  · refine ⟨by rw [hrow, hxs.1], hxs.2.2.1, fun R hR => AFP3.limbs_ok xs k W hk hW hx R hR,
      fun q hq => ?_⟩
    rw [hxs.2.1] at hq; exact hq
  · refine ⟨by rw [hrow, hzs.1], hzs.2.2.1, fun R hR => AFP3.limbs_ok zs k W hk hW hz R hR,
      fun q hq => ?_⟩
    rw [hzs.2.1] at hq; exact hq

/-- N7: the transient is clear at every child op of the node stream (unconditional in the control). -/
theorem sf_node_childSafe (cfg : Cfg) (T : ToomCookTable) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (_hT : T.Admissible) (hsh : Shaveable T x.width z.width) (hp : ProdHyps cfg ctrl x z)
    (s : ℕ → Bool) (ht : s cfg.t = false) :
    sf_ChildSafe cfg
      (realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active
        (phaseLimbWidth x z T.k))) s := by
  obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
  obtain ⟨-, -, htx, htz⟩ := hp
  have hU : cfg.t ∉ x.active.qubits ++ z.active.qubits := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact htx (List.mem_append_left _ h)
    · exact htz (List.mem_append_left _ h)
  exact sf_realise_childSafe cfg ctrl _ (sf_nodeOpsK_opT cfg.t _ _ _ _ ctrl phi _ _ hk hW hx hz hU) s ht



/-- N1: run frame lemma, and the cons form of `run`. -/
theorem sf_run_frame (ops : List KOp) (s : ℕ → Bool) (p : ℕ) (h : ∀ o ∈ ops, p ∉ o.qubits) :
    (KickForm.run ops s).1 p = s p := by
  induction ops generalizing s with
  | nil => rfl
  | cons o os ih =>
    rw [show o :: os = [o] ++ os from rfl, AF11.SFB.sf_run_append]
    have ho : p ∉ o.qubits := h o (List.mem_cons_self ..)
    have h1 : (KickForm.run [o] s).1 p = s p := by
      rw [AF11.SFB.sf_run_single]
      cases o with
      | cnot c t =>
        simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
        simp only [AF11.SFB.sf_stp, stepOn, id]
        split_ifs <;> simp [AF.flip, Function.update, ho.2]
      | tof a b t =>
        simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
        simp only [AF11.SFB.sf_stp, stepOn, id]
        split_ifs <;> simp [AF.flip, Function.update, ho.2.2]
      | kick q θ => simp [AF11.SFB.sf_stp, stepOn]
      | kreg Q sg coef => rfl
      | child θ X Z => rfl
      | cchild c θ X Z => simp [AF11.SFB.sf_stp, stepOn]
    simp only
    rw [ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')), h1]

theorem sf_run_cons (o : KOp) (os : List KOp) (s : ℕ → Bool) :
    KickForm.run (o :: os) s =
      ((KickForm.run os (KickForm.run [o] s).1).1,
        (KickForm.run [o] s).2 + (KickForm.run os (KickForm.run [o] s).1).2) :=
  AF11.SFB.sf_run_append [o] os s

/-- N2: operand values. -/
theorem sf_operand_values :
    (∀ (R : Reg) (s : ℕ → Bool), valOn R true s = ((sval (ExtReg.ofReg R) s : ℤ) : ℚ)) ∧
    (∀ (x : ExtReg) (s : ℕ → Bool), sval x s = sval (ExtReg.ofReg x.active) s) ∧
    (∀ R : Reg, (ExtReg.ofReg R).ownedQubits = R.qubits) ∧
    (∀ (x : ExtReg) (q : ℕ), q ∈ x.active.qubits → q ∈ x.ownedQubits) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R s
    have h1 : valOn R true s = ((AF11.SFB.sf_valZ R.qubits true s : ℤ) : ℚ) := by
      have hw : R.width = R.qubits.length := rfl
      simp only [valOn, AF11.SFB.sf_valZ, hw, Int.cast_list_sum, List.map_map, Function.comp_def]
      congr 2
      funext i
      split_ifs <;> simp
    rw [h1, AF11.SFB.sf_valZ_eq_Lam]
    have := lin_facts_wt R.qubits true s
    simp only [ite_true] at this
    rw [this]
    rfl
  · intro x s; rfl
  · intro R; simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty]
  · intro x q hq; exact List.mem_append_left _ hq

/-- N3: the leaf case. -/
theorem sf_leaf_run (hleaf : LeafRunStmt) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (hp : ProdHyps cfg ctrl x z) (s : ℕ → Bool) (ht : s cfg.t = false) :
    KickForm.run (leafOps cfg ctrl phi x z) s =
      (s, if ctrl.all s then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0) := by
  obtain ⟨hod, hc, htx, htz⟩ := hp
  have hxo := sf_operand_values.2.2.2
  have h := hleaf cfg ctrl phi x.active z.active true true
    (fun q hq hq' => hod (hxo x q hq) (hxo z q hq'))
    (fun c hc' => ⟨fun h => (hc c hc').1 (hxo x c h), fun h => (hc c hc').2.1 (hxo z c h), (hc c hc').2.2⟩)
    (fun h => htx (hxo x _ h)) (fun h => htz (hxo z _ h)) s ht
  unfold leafOps
  rw [h, sf_operand_values.1, sf_operand_values.1]
  rfl

/-- N4: node hypotheses from `pick`. -/
theorem sf_pick_hyps (P : ShorLoweringPolicy) (t : ShorLoweringTree) (x z : ExtReg)
    (T : ToomCookTable) (ch : ℕ → ShorLoweringTree) (hP : P.Admissible)
    (hpick : pick P t x z = some (T, ch)) :
    T.Admissible ∧ Shaveable T x.width z.width := by
  cases t with
  | leaf => simp [pick] at hpick
  | bands =>
    simp only [pick] at hpick
    rcases hc : P.choose (phaseInputSize x z) with _ | T'
    · rw [hc] at hpick; simp at hpick
    · rw [hc] at hpick
      simp only at hpick
      split_ifs at hpick with hsh
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpick)
        exact ⟨ShorLoweringPolicy.Admissible.of_choose hP hc, hsh⟩
  | node band arity children =>
    simp only [pick] at hpick
    rcases hc : P.tableAt band with _ | T'
    · rw [hc] at hpick; simp at hpick
    · rw [hc] at hpick
      simp only at hpick
      split_ifs at hpick with hsh
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hpick)
        exact ⟨ShorLoweringPolicy.Admissible.of_offers hP (ShorLoweringPolicy.offers_of_tableAt hc), hsh.2⟩

/-- N6a: `expandAux` of child-free replacements is child-free. -/
theorem sf_expandAux_childfree
    (lc : ℕ → Option ℕ → Angle → Reg → Reg → List KOp)
    (hlc : ∀ i c θ X Z, ∀ o ∈ lc i c θ X Z, o.isChild = false) (i : ℕ) (ops : List KOp) :
    ∀ o ∈ expandAux lc i ops, o.isChild = false := by
  induction ops generalizing i with
  | nil => simp [expandAux]
  | cons o os ih =>
    intro o' ho'
    cases o with
    | child θ X Z =>
      simp only [expandAux, List.mem_append] at ho'
      rcases ho' with h | h
      · exact hlc _ _ _ _ _ _ h
      · exact ih _ _ h
    | cchild c θ X Z =>
      simp only [expandAux, List.mem_append] at ho'
      rcases ho' with h | h
      · exact hlc _ _ _ _ _ _ h
      · exact ih _ _ h
    | cnot c t =>
      simp only [expandAux, List.mem_cons] at ho'
      rcases ho' with rfl | h
      · rfl
      · exact ih _ _ h
    | tof a b t =>
      simp only [expandAux, List.mem_cons] at ho'
      rcases ho' with rfl | h
      · rfl
      · exact ih _ _ h
    | kick q θ =>
      simp only [expandAux, List.mem_cons] at ho'
      rcases ho' with rfl | h
      · rfl
      · exact ih _ _ h
    | kreg Q sg coef =>
      simp only [expandAux, List.mem_cons] at ho'
      rcases ho' with rfl | h
      · rfl
      · exact ih _ _ h

/-- N6b: replacing each child by a stream with the child's effect does not change the run. -/
theorem sf_run_expandAux (cfg : Cfg)
    (lc : ℕ → Option ℕ → Angle → Reg → Reg → List KOp)
    (hgood : ∀ i c θ X Z, ProdHyps cfg c (ExtReg.ofReg X) (ExtReg.ofReg Z) → ∀ s : ℕ → Bool,
      s cfg.t = false →
      KickForm.run (lc i c θ X Z) s =
        (s, if c.all s then θ * (sval (ExtReg.ofReg X) s : ℚ) * (sval (ExtReg.ofReg Z) s : ℚ) else 0))
    (ops : List KOp)
    (hstat : ∀ o ∈ ops,
      (∀ θ X Z, o = KOp.child θ X Z → ProdHyps cfg none (ExtReg.ofReg X) (ExtReg.ofReg Z)) ∧
      (∀ c θ X Z, o = KOp.cchild c θ X Z → ProdHyps cfg (some c) (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (i : ℕ) (s : ℕ → Bool) (hsafe : sf_ChildSafe cfg ops s) :
    KickForm.run (expandAux lc i ops) s = KickForm.run ops s := by
  induction ops generalizing i s with
  | nil => rfl
  | cons o os ih =>
    have hst' : ∀ o' ∈ os,
        (∀ θ X Z, o' = KOp.child θ X Z → ProdHyps cfg none (ExtReg.ofReg X) (ExtReg.ofReg Z)) ∧
        (∀ c θ X Z, o' = KOp.cchild c θ X Z → ProdHyps cfg (some c) (ExtReg.ofReg X) (ExtReg.ofReg Z)) :=
      fun o' ho' => hstat o' (List.mem_cons_of_mem _ ho')
    obtain ⟨hs1, hs2⟩ := hsafe
    have ho := hstat o (List.mem_cons_self ..)
    have key : ∀ (o : KOp), o.isChild = false → expandAux lc i (o :: os) = o :: expandAux lc i os := by
      intro o ho
      cases o <;> simp_all [expandAux, KOp.isChild]
    cases o with
    | child θ X Z =>
      have hp := ho.1 θ X Z rfl
      have ht : s cfg.t = false := hs1 rfl
      have hr : KickForm.run [KOp.child θ X Z] s =
          (s, θ * (sval (ExtReg.ofReg X) s : ℚ) * (sval (ExtReg.ofReg Z) s : ℚ)) := by
        simp only [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, id]; simp
      rw [hr] at hs2
      simp only [expandAux]
      rw [AF11.SFB.sf_run_append, hgood i none θ X Z hp s ht, sf_run_cons, hr]
      simp only [Option.all_none, ite_true]
      rw [ih hst' (i + 1) s hs2]
    | cchild c θ X Z =>
      have hp := ho.2 c θ X Z rfl
      have ht : s cfg.t = false := hs1 rfl
      have hr : KickForm.run [KOp.cchild c θ X Z] s =
          (s, if s c then θ * (sval (ExtReg.ofReg X) s : ℚ) * (sval (ExtReg.ofReg Z) s : ℚ) else 0) := by
        simp only [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, id]
        split_ifs <;> simp
      rw [hr] at hs2
      simp only [expandAux]
      rw [AF11.SFB.sf_run_append, hgood i (some c) θ X Z hp s ht, sf_run_cons, hr]
      simp only [Option.all_some]
      rw [ih hst' (i + 1) s hs2]
    | cnot c t =>
      rw [key _ rfl, sf_run_cons _ (expandAux lc i os), sf_run_cons _ os, ih hst' i _ hs2]
    | tof a b t =>
      rw [key _ rfl, sf_run_cons _ (expandAux lc i os), sf_run_cons _ os, ih hst' i _ hs2]
    | kick q θ =>
      rw [key _ rfl, sf_run_cons _ (expandAux lc i os), sf_run_cons _ os, ih hst' i _ hs2]
    | kreg Q sg coef =>
      rw [key _ rfl, sf_run_cons _ (expandAux lc i os), sf_run_cons _ os, ih hst' i _ hs2]

/-- N8: the stream, by induction on the fuel. -/
theorem sf_lowKOps_run (hleaf : LeafRunStmt) (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : Cfg)
    (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg), ProdHyps cfg ctrl x z →
      ∀ s : ℕ → Bool, s cfg.t = false →
        KickForm.run (lowKOps P cfg fuel t ctrl phi x z) s =
          (s, if ctrl.all s then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0) := by
  induction fuel with
  | zero =>
    intro t ctrl phi x z hp s hs
    exact sf_leaf_run hleaf cfg ctrl phi x z hp s hs
  | succ fuel ih =>
    intro t ctrl phi x z hp s hs
    rw [lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · dsimp only
      exact sf_leaf_run hleaf cfg ctrl phi x z hp s hs
    · dsimp only
      obtain ⟨hT, hsh⟩ := sf_pick_hyps P t x z T ch hP hpk
      refine (sf_run_expandAux cfg _ ?_ _ (sf_child_static cfg T ctrl phi x z hsh hp) 0 s
        (sf_node_childSafe cfg T ctrl phi x z hT hsh hp s hs)).trans ?_
      · intro i c θ X Z hpc s' hs'
        by_cases hn : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z
        · rw [ite_eq_left hn]; exact ih _ c θ _ _ hpc s' hs'
        · rw [ite_eq_right hn]; exact sf_leaf_run hleaf cfg c θ _ _ hpc s' hs'
      · obtain ⟨hod, hc, htx, htz⟩ := hp
        exact AF.nodeKick_exact cfg T ctrl phi x z hT hod hsh hc htx htz s hs

/-- N9: `thm:stream`. -/
theorem sf_stream : KickForm.LeafRunStmt → KickLower.ProdOpsRunStmt := by
  intro hleaf P t cfg ctrl phi x z hP hp s hs
  exact sf_lowKOps_run hleaf P hP cfg _ t ctrl phi x z hp s hs



theorem sf_kreg'_cf (cfg : Cfg) (Q : List ℕ) (s : Bool) (coef : ℚ) :
    ∀ o ∈ kreg' cfg Q s coef, o.isChild = false := by
  intro o ho
  unfold kreg' at ho
  split_ifs at ho
  · simp at ho; subst ho; rfl
  · simp only [List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho; rfl

theorem sf_ublock_cf (cfg : Cfg) (b : ℕ) (regs : List Part) (acc : List Part) :
    ∀ o ∈ (ublock cfg b regs acc).1, o.isChild = false := by
  intro o ho
  unfold ublock at ho
  simp only [List.mem_append, List.mem_singleton] at ho
  have key : ∀ (regs : List Part) (st : List KOp × ℚ × List Part), (∀ o ∈ st.1, o.isChild = false) →
      ∀ o ∈ (regs.foldl (fun (st : List KOp × ℚ × List Part) R =>
        let (Q, s, coef) := R
        let fan := Q.map fun q => KOp.cnot b q
        (st.1 ++ fan ++ kreg' cfg Q s (-coef / 2) ++ fan, st.2.1 + coef / 2 * sumw Q.length s,
          addAcc st.2.2 Q s (coef / 2))) st).1, o.isChild = false := by
    intro regs
    induction regs with
    | nil => intro st h; simpa using h
    | cons R regs ih =>
      intro st h
      apply ih
      obtain ⟨Q, s, coef⟩ := R
      intro o ho
      simp only [List.mem_append, List.mem_map] at ho
      rcases ho with ((ho | ⟨q, _, rfl⟩) | ho) | ⟨q, _, rfl⟩
      · exact h o ho
      · rfl
      · exact sf_kreg'_cf cfg _ _ _ o ho
      · rfl
  rcases ho with ho | ho
  · exact key regs ([], 0, acc) (by simp) o ho
  · subst ho; rfl

theorem sf_block_cf (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc) :
    ∀ o ∈ (block cfg ctrl b regs A).1, o.isChild = false := by
  intro o ho
  unfold block at ho
  dsimp only at ho
  split at ho
  · simp at ho
  · split at ho
    · exact sf_ublock_cf _ _ _ _ o ho
    · split at ho
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at ho
        rcases ho with ho | ho | ho <;> first | (subst ho; rfl) | exact sf_ublock_cf _ _ _ _ o ho
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at ho
        rcases ho with ho | ho | ho | ho <;> first | (subst ho; rfl) | exact sf_ublock_cf _ _ _ _ o ho

theorem sf_flush_cf (cfg : Cfg) (ctrl : Option ℕ) (A : Acc) :
    ∀ o ∈ flush cfg ctrl A, o.isChild = false := by
  intro o ho
  unfold flush at ho
  simp only [List.mem_append, List.mem_flatMap] at ho
  rcases ho with ho | ⟨R, _, ho⟩
  · revert ho
    split
    · intro ho; exact sf_ublock_cf _ _ _ _ o ho
    · simp
  · exact sf_kreg'_cf _ _ _ _ o ho

theorem sf_realise_noop_cf (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev)
    (h : ∀ e ∈ evs, match e with | .op _ => False | _ => True) :
    ∀ o ∈ realise cfg ctrl evs, o.isChild = false := by
  unfold realise
  have key : ∀ (evs : List Ev) (st : List KOp × Acc), (∀ e ∈ evs, match e with | .op _ => False | _ => True) →
      (∀ o ∈ st.1, o.isChild = false) →
      ∀ o ∈ (evs.foldl (fun (st : List KOp × Acc) e =>
    match e with
    | .op o =>
        (st.1 ++ (match o with
          | .cnot c t => [KOp.cnot c t]
          | .tof a b t => [.tof a b t]
          | .tap θ a b => [.cnot a b, .kick b (-θ / 2), .cnot a b, .kick a (θ / 2), .kick b (θ / 2)]
          | .ctap θ c a b => [.tof c a cfg.t, .cnot cfg.t b, .kick b (-θ / 2), .cnot cfg.t b, .kick cfg.t (θ / 2),
              .kick b (θ / 2), .tof c a cfg.t]
          | .child _ θ X Z => [.child θ X Z]
          | .cchild _ c θ X Z => [.cchild c θ X Z]), st.2)
    | .blk b regs => let r := block cfg ctrl b regs st.2; (st.1 ++ r.1, r.2)
    | .fl => (st.1 ++ flush cfg ctrl st.2, {})) st).1, o.isChild = false := by
    intro evs
    induction evs with
    | nil => intro st _ h; simpa using h
    | cons e evs ih =>
      intro st he h
      apply ih _ (fun e' he' => he e' (List.mem_cons_of_mem _ he'))
      have he0 := he e List.mem_cons_self
      intro o ho
      cases e with
      | op o' => exact absurd he0 (by simp)
      | blk b regs =>
        simp only [List.mem_append] at ho
        rcases ho with ho | ho
        · exact h o ho
        · exact sf_block_cf _ _ _ _ _ o ho
      | fl =>
        simp only [List.mem_append] at ho
        rcases ho with ho | ho
        · exact h o ho
        · exact sf_flush_cf _ _ _ o ho
  exact key evs ([], {}) h (by simp)

theorem sf_leafOps_cf (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ o ∈ leafOps cfg ctrl phi x z, o.isChild = false := by
  unfold leafOps
  apply sf_realise_noop_cf
  intro e he
  unfold leafK at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨_, _, rfl⟩ | rfl <;> trivial

theorem sf_lowKOps_childfree (P : ShorLoweringPolicy) (cfg : Cfg) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ lowKOps P cfg fuel t ctrl phi x z, o.isChild = false := by
  induction fuel with
  | zero => intro t ctrl phi x z; exact sf_leafOps_cf cfg ctrl phi x z
  | succ fuel ih =>
    intro t ctrl phi x z
    unfold lowKOps
    split
    · exact sf_leafOps_cf cfg ctrl phi x z
    · apply sf_expandAux_childfree
      intro i c θ X Z
      dsimp only
      split_ifs
      · exact ih _ _ _ _ _
      · exact sf_leafOps_cf _ _ _ _ _

theorem sf_phase_sum_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (L : List (ℕ × ℤ)) (coef : ℚ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs)
        (LowGate.sequence (L.map fun qw => LowGate.Phase qw.1 (coef * (qw.2 : ℚ)))) (qs.ket b) =
      Complex.exp (Real.pi * Complex.I *
        (((coef * (((L.map fun qw => if RegEncoding.bit qw.1 b then qw.2 else 0).sum : ℤ) : ℚ)) : ℚ) : ℂ)) •
        qs.ket b := by
  induction L with
  | nil =>
    simp [LowGate.sequence, LowerGateClass.evalL_id]
  | cons qw L ih =>
    simp only [List.map_cons, LowGate.sequence]
    rw [LowerGateClass.evalL_seq, AF11.SFS.sf_phase_ket, LowerGateClass.evalL_smul, ih, smul_smul,
      ← Complex.exp_add]
    congr 2
    cases hb : RegEncoding.bit qw.1 b <;> simp; ring

theorem sf_zip_valZ (b : ℕ → Bool) (Q : List ℕ) (ws : List ℤ) :
    ((Q.zip ws).map fun qw => if b qw.1 then qw.2 else 0).sum =
      ((List.range Q.length).map fun i => if b (qAt Q i) then ws.getD i 0 else 0).sum := by
  induction Q generalizing ws with
  | nil => simp
  | cons q Q ih =>
    cases ws with
    | nil =>
      simp only [List.zip_nil_right, List.map_nil, List.sum_nil]
      symm
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp
    | cons w ws =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.map_map]
      rw [ih ws]
      simp only [qAt, List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]
      rfl

theorem sf_prim_exact_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (o : KOp) (ho : o.isChild = false) (b : qs.Basis) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run [o] (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (lowPrim .exact o) (qs.ket b) =
        Complex.exp (Real.pi * Complex.I * (((KickForm.run [o] (RegEncoding.bit · b)).2 : ℚ) : ℂ)) •
          qs.ket b' := by
  cases o with
  | cnot c t =>
    refine ⟨cnotBasis c t b, ?_, ?_⟩
    · intro p
      by_cases hct : c = t
      · simp [KickForm.run, runOn, stepOn, hct, cnotBasis]
      · by_cases hp : p = t
        · subst hp
          rw [LowerGateClass.bit_cnotBasis_target_of_ne c p b hct]
          by_cases hc : RegEncoding.bit c b = true <;>
            simp [KickForm.run, runOn, stepOn, hct, hc, flip]
        · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t p b hp]
          by_cases hc : RegEncoding.bit c b = true <;>
            simp [KickForm.run, runOn, stepOn, hct, hc, flip, Function.update_of_ne hp]
    · simp only [lowPrim]
      rw [LowerGateClass.evalL_CNOT_ket]
      simp [KickForm.run, runOn, stepOn]
  | tof a c t =>
    refine ⟨toffoliBasis a c t b, ?_, ?_⟩
    · intro p
      by_cases hbad : a = c ∨ a = t ∨ c = t
      · have : toffoliBasis a c t b = b := by simp [toffoliBasis, hbad]
        rw [this]
        rcases hbad with h | h | h <;> simp [KickForm.run, runOn, stepOn, h]
      · push Not at hbad
        by_cases hp : p = t
        · subst hp
          rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p b hbad.1 hbad.2.1 hbad.2.2]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [KickForm.run, runOn, stepOn, hbad, ha, hc, flip]
        · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p b hp]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [KickForm.run, runOn, stepOn, hbad, ha, hc, flip, Function.update_of_ne hp]
    · simp only [lowPrim]
      rw [LowerGateClass.evalL_Toffoli_ket]
      simp [KickForm.run, runOn, stepOn]
  | kick q θ =>
    refine ⟨b, fun p => rfl, ?_⟩
    simp only [lowPrim, lowKick]
    rw [AF11.SFS.sf_phase_ket]
    cases hb : RegEncoding.bit q b <;> simp [KickForm.run, runOn, stepOn, hb]
  | kreg Q sg coef =>
    refine ⟨b, fun p => rfl, ?_⟩
    simp only [lowPrim, lowKreg]
    have := sf_phase_sum_ket qs ((Q.zip (wts Q.length sg))) coef b
    rw [this]
    have hz := sf_zip_valZ (fun q => RegEncoding.bit q b) Q (wts Q.length sg)
    rw [hz]
    simp [KickForm.run, runOn, stepOn]
  | child θ X Z => simp [KOp.isChild] at ho
  | cchild c θ X Z => simp [KOp.isChild] at ho

theorem sf_run_cons_g4 (o : KOp) (os : List KOp) (s : ℕ → Bool) :
    KickForm.run (o :: os) s =
      ((KickForm.run os (KickForm.run [o] s).1).1,
        (KickForm.run [o] s).2 + (KickForm.run os (KickForm.run [o] s).1).2) :=
  AF11.SFB.sf_run_append [o] os s

theorem sf_ops_exact_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (ops : List KOp) (hops : ∀ o ∈ ops, o.isChild = false) (b : qs.Basis) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run ops (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (opsLow .exact ops) (qs.ket b) =
        Complex.exp (Real.pi * Complex.I * (((KickForm.run ops (RegEncoding.bit · b)).2 : ℚ) : ℂ)) •
          qs.ket b' := by
  induction ops generalizing b with
  | nil =>
    refine ⟨b, fun q => rfl, ?_⟩
    simp [opsLow, LowGate.sequence, LowerGateClass.evalL_id, KickForm.run, runOn]
  | cons o os ih =>
    obtain ⟨b1, hb1, he1⟩ := sf_prim_exact_ket qs o (hops o List.mem_cons_self) b
    obtain ⟨b2, hb2, he2⟩ := ih (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho')) b1
    have e : (fun q => RegEncoding.bit q b1) = (KickForm.run [o] (RegEncoding.bit · b)).1 := funext hb1
    refine ⟨b2, ?_, ?_⟩
    · intro q
      rw [sf_run_cons_g4, ← e]
      exact hb2 q
    · simp only [opsLow, List.map_cons, LowGate.sequence]
      rw [LowerGateClass.evalL_seq, he1, LowerGateClass.evalL_smul]
      have he2' : LowerGateClass.evalL (qs := qs) (LowGate.sequence (List.map (lowPrim .exact) os)) (qs.ket b1) =
          Complex.exp (Real.pi * Complex.I *
            (((KickForm.run os (RegEncoding.bit · b1)).2 : ℚ) : ℂ)) • qs.ket b2 := he2
      rw [he2', smul_smul, ← Complex.exp_add, sf_run_cons_g4 o os (fun q => RegEncoding.bit q b), ← e]
      congr 2
      push_cast
      ring

theorem sf_exact (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    KickForm.LeafRunStmt → KickLower.ProdExactKetStmt qs := by
  intro hleaf P t cfg ctrl phi x z b hP hp ht
  have hrun := sf_stream hleaf P t cfg ctrl phi x z hP hp (fun q => RegEncoding.bit q b) ht
  obtain ⟨b', hb', he⟩ := sf_ops_exact_ket qs (prodOps P t cfg ctrl phi x z)
    (sf_lowKOps_childfree P cfg _ t ctrl phi x z) b
  rw [hrun] at hb' he
  have hbb : b' = b := RegEncoding.basis_ext b' b (fun q => by rw [hb' q])
  subst hbb
  rw [he]
  have := AF11.SFS.sf_exp_aux
    (if ctrl.all (RegEncoding.bit · b') then phi * (sval x (RegEncoding.bit · b') : ℚ) * (sval z (RegEncoding.bit · b') : ℚ) else 0) 1
  rw [mul_one, mul_one] at this
  rw [this]



theorem sf_cnotBasis_writeNat {Basis : Type*} [RegEncoding Basis] (g : Reg) (k : ℕ) (b : Basis)
    (c t : ℕ) (hc : c ∉ g.qubits) (ht : t ∉ g.qubits) :
    cnotBasis c t (RegEncoding.writeNat g k b) = RegEncoding.writeNat g k (cnotBasis c t b) := by
  by_cases hct : c = t
  · simp [cnotBasis, hct]
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ g.qubits
  · have hqt : q ≠ t := fun h => ht (h ▸ hq)
    rw [LowerGateClass.bit_cnotBasis_of_ne_target c t q _ hqt]
    exact RegEncoding.bit_writeNat_in g k _ _ q hq
  · rw [RegEncoding.bit_writeNat_out g k _ q hq]
    by_cases hqt : q = t
    · subst hqt
      rw [LowerGateClass.bit_cnotBasis_target_of_ne c q _ hct,
        LowerGateClass.bit_cnotBasis_target_of_ne c q _ hct,
        RegEncoding.bit_writeNat_out g k _ c hc, RegEncoding.bit_writeNat_out g k _ q hq]
    · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t q _ hqt,
        LowerGateClass.bit_cnotBasis_of_ne_target c t q _ hqt,
        RegEncoding.bit_writeNat_out g k _ q hq]

theorem sf_toffoliBasis_writeNat {Basis : Type*} [RegEncoding Basis] (g : Reg) (k : ℕ) (b : Basis)
    (c₁ c₂ t : ℕ) (h1 : c₁ ∉ g.qubits) (h2 : c₂ ∉ g.qubits) (ht : t ∉ g.qubits) :
    toffoliBasis c₁ c₂ t (RegEncoding.writeNat g k b) =
      RegEncoding.writeNat g k (toffoliBasis c₁ c₂ t b) := by
  by_cases hbad : c₁ = c₂ ∨ c₁ = t ∨ c₂ = t
  · simp [toffoliBasis, hbad]
  push Not at hbad
  obtain ⟨h12, h1t, h2t⟩ := hbad
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ g.qubits
  · have hqt : q ≠ t := fun h => ht (h ▸ hq)
    rw [LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t q _ hqt]
    exact RegEncoding.bit_writeNat_in g k _ _ q hq
  · rw [RegEncoding.bit_writeNat_out g k _ q hq]
    by_cases hqt : q = t
    · subst hqt
      rw [LowerGateClass.bit_toffoliBasis_target_of_distinct c₁ c₂ q _ h12 h1t h2t,
        LowerGateClass.bit_toffoliBasis_target_of_distinct c₁ c₂ q _ h12 h1t h2t,
        RegEncoding.bit_writeNat_out g k _ c₁ h1, RegEncoding.bit_writeNat_out g k _ c₂ h2,
        RegEncoding.bit_writeNat_out g k _ q hq]
    · rw [LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t q _ hqt,
        LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t q _ hqt,
        RegEncoding.bit_writeNat_out g k _ q hq]

theorem sf_classical_gate_sum (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (g : Reg) (S : Finset ℕ) (f : ℕ → ℂ) (b : qs.Basis) :
    (∀ c t, c ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.CNOT c t)
          (∑ k ∈ S, f k • qs.ket (RegEncoding.writeNat g k b)) =
        ∑ k ∈ S, f k • qs.ket (RegEncoding.writeNat g k (cnotBasis c t b))) ∧
    (∀ c₁ c₂ t, c₁ ∉ g.qubits → c₂ ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.Toffoli c₁ c₂ t)
          (∑ k ∈ S, f k • qs.ket (RegEncoding.writeNat g k b)) =
        ∑ k ∈ S, f k • qs.ket (RegEncoding.writeNat g k (toffoliBasis c₁ c₂ t b))) := by
  constructor
  · intro c t hc ht
    rw [AF11.SFS.sf_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_CNOT_ket, sf_cnotBasis_writeNat g k b c t hc ht]
  · intro c₁ c₂ t h1 h2 ht
    rw [AF11.SFS.sf_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_Toffoli_ket,
      sf_toffoliBasis_writeNat g k b c₁ c₂ t h1 h2 ht]

theorem sf_gradient_gates (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (W : ℕ) (g : Reg) (b : qs.Basis) :
    (∀ c t, c ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.CNOT c t) (Kick.gradient qs W g b) =
        Kick.gradient qs W g (cnotBasis c t b)) ∧
    (∀ c₁ c₂ t, c₁ ∉ g.qubits → c₂ ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.Toffoli c₁ c₂ t) (Kick.gradient qs W g b) =
        Kick.gradient qs W g (toffoliBasis c₁ c₂ t b)) ∧
    (∀ c t, c ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.CNOT c t) (Kick.gradientLow qs W g b) =
        Kick.gradientLow qs W g (cnotBasis c t b)) ∧
    (∀ c₁ c₂ t, c₁ ∉ g.qubits → c₂ ∉ g.qubits → t ∉ g.qubits →
      LowerGateClass.evalL (qs := qs) (LowGate.Toffoli c₁ c₂ t) (Kick.gradientLow qs W g b) =
        Kick.gradientLow qs W g (toffoliBasis c₁ c₂ t b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c t hc ht
    exact (sf_classical_gate_sum qs g (Finset.range (2 ^ W))
      (fun k => ((Real.sqrt (2 ^ W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)) b).1
      c t hc ht
  · intro c₁ c₂ t h1 h2 ht
    exact (sf_classical_gate_sum qs g (Finset.range (2 ^ W))
      (fun k => ((Real.sqrt (2 ^ W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)) b).2
      c₁ c₂ t h1 h2 ht
  · intro c t hc ht
    exact (sf_classical_gate_sum qs g (Finset.range (2 ^ g.width))
      (fun k => ((Real.sqrt (2 ^ g.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)) b).1
      c t hc ht
  · intro c₁ c₂ t h1 h2 ht
    exact (sf_classical_gate_sum qs g (Finset.range (2 ^ g.width))
      (fun k => ((Real.sqrt (2 ^ g.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)) b).2
      c₁ c₂ t h1 h2 ht

theorem sf_window_seq (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    (∀ (r : Reg) (g : LowGate) (ψ : qs.State),
      LowerGateClass.evalL (qs := qs) (inWindow r g) ψ = LowerGateClass.evalL (qs := qs) g ψ) ∧
    (∀ (g : LowGate) (gs : List LowGate) (ψ : qs.State),
      LowerGateClass.evalL (qs := qs) (LowGate.sequence (g :: gs)) ψ =
        LowerGateClass.evalL (qs := qs) (LowGate.sequence gs) (LowerGateClass.evalL (qs := qs) g ψ)) := by
  constructor
  · intro r g ψ
    unfold inWindow
    split_ifs
    · rfl
    · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_zeroExtend_id, LowerGateClass.evalL_seq,
        LowerGateClass.evalL_zeroDealloc_id]
  · intro g gs ψ
    exact LowerGateClass.evalL_seq g (LowGate.sequence gs) ψ

theorem sf_rounding_phase :
    (∀ (θ : ℚ) (W : ℕ) (bit : Bool), 3 ≤ W →
      Complex.exp (2 * Real.pi * Complex.I *
          ((Kick.kConst (θ / 2) W 0 * (if bit then 1 else 0) : ℕ) : ℂ) / 2 ^ W) =
        Complex.exp (Real.pi * Complex.I *
          (((2 * roundTurn W (θ / 2) * (if bit then 1 else 0) : ℚ)) : ℂ))) ∧
    (∀ r : ℚ, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((2 * r : ℚ) : ℂ))) := by
  constructor
  · intro θ W bit _
    cases bit
    · simp
    · simp only [ite_true, mul_one]
      set R : ℤ := ⌊((θ / 2 : ℚ) - (⌊(θ / 2 : ℚ)⌋ : ℚ)) * 2 ^ W + 1 / 2⌋ with hR
      have hR0 : 0 ≤ R := by
        rw [hR]; apply Int.floor_nonneg.mpr
        have : (0 : ℚ) ≤ (θ / 2 : ℚ) - (⌊(θ / 2 : ℚ)⌋ : ℚ) := by linarith [Int.floor_le (θ / 2 : ℚ)]
        positivity
      have hK : ((Kick.kConst (θ / 2) W 0 : ℕ) : ℤ) = R - 2 ^ W * (R / 2 ^ W) := by
        have e : Kick.kConst (θ / 2) W 0 = R.toNat % 2 ^ (W + 0) := rfl
        rw [e]
        have h1 := Int.toNat_of_nonneg hR0
        simp only [add_zero]
        push_cast
        rw [h1]
        exact Int.emod_def R _
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(R / 2 ^ W), ?_⟩
      have hK' : ((Kick.kConst (θ / 2) W 0 : ℕ) : ℂ) = (R : ℂ) - 2 ^ W * ((R / 2 ^ W : ℤ) : ℂ) := by
        have := congrArg (fun z : ℤ => (z : ℂ)) hK
        simpa using this
      rw [hK']
      have hrt' : ((roundTurn W (θ / 2) : ℚ) : ℂ) = (R : ℂ) / 2 ^ W := by
        simp only [roundTurn]
        push_cast
        rw [hR]
      have hpos : (2 : ℂ) ^ W ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
      push_cast
      rw [hrt']
      field_simp
      ring
  · intro r
    congr 1
    push_cast
    ring

theorem sf_kreg_value (qs : QSemantics) [RegEncoding qs.Basis] (Q : List ℕ) (hQ : Q.Nodup) (sg : Bool)
    (b : qs.Basis) :
    (if sg then extToInt (ExtReg.ofReg (⟨Q, hQ⟩ : Reg)) b
      else (RegEncoding.toNat (⟨Q, hQ⟩ : Reg) b : ℤ)) =
      AF11.SFB.sf_valZ Q sg (RegEncoding.bit · b) := by
  have h1 : AF11.SFB.sf_valZ Q sg (RegEncoding.bit · b) =
      Lam (lin (.reg (⟨Q, hQ⟩ : Reg) sg)) (RegEncoding.bit · b) := by
    rw [AF11.SFB.sf_valZ_eq_Lam]; rfl
  rw [h1]
  cases sg
  · simp only [Bool.false_eq_true, ite_false]
    rw [lin_facts.1, uval_bits_eq_toNat]
  · simp only [ite_true]
    rw [lin_facts.2.1, sval_bits_eq_extToInt]



theorem sf_g5_stp_frame (o : KOp) (s : ℕ → Bool) (ph : ℚ) (p : ℕ) (h : p ∉ o.qubits) :
    (AF11.SFB.sf_stp (s, ph) o).1 p = s p := by
  cases o with
  | cnot c t =>
    have hp : p ≠ t := by simp [KOp.qubits] at h; exact h.2
    simp only [AF11.SFB.sf_stp, stepOn]
    split_ifs <;> simp [AF.flip, Function.update_of_ne hp]
  | tof a c t =>
    have hp : p ≠ t := by simp [KOp.qubits] at h; exact h.2.2
    simp only [AF11.SFB.sf_stp, stepOn]
    split_ifs <;> simp [AF.flip, Function.update_of_ne hp]
  | kick q θ => simp only [AF11.SFB.sf_stp, stepOn]
  | kreg Q sg coef => rfl
  | child θ X Z => rfl
  | cchild c θ X Z => simp only [AF11.SFB.sf_stp, stepOn]

theorem sf_g5_foldl_frame (ops : List KOp) (p : ℕ) (h : ∀ o ∈ ops, p ∉ o.qubits) :
    ∀ st : (ℕ → Bool) × ℚ, (ops.foldl AF11.SFB.sf_stp st).1 p = st.1 p := by
  induction ops with
  | nil => intro st; rfl
  | cons o ops ih =>
    intro st
    simp only [List.foldl_cons]
    rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    exact sf_g5_stp_frame o st.1 st.2 p (h o (List.mem_cons_self ..))

theorem sf_carries_clean (car : Reg) (ops : List KOp) (s : ℕ → Bool)
    (h : ∀ o ∈ ops, ∀ q ∈ o.qubits, q ∉ car.qubits) (hs : ∀ p ∈ car.qubits, s p = false) :
    ∀ p ∈ car.qubits, (KickForm.run ops s).1 p = false := by
  intro p hp
  rw [AF11.SFB.sf_run_eq, sf_g5_foldl_frame ops p (fun o ho hm => h o ho p hm hp)]
  exact hs p hp

/-- the shift lemma for a general step -/
theorem sf_g5_foldl_shift (kp : ℚ → ℚ) (kg : List ℕ → Bool → ℚ → ℤ → ℚ) (l : List KOp) :
    ∀ st : (ℕ → Bool) × ℚ,
    l.foldl (stepOn id AF.flip kp kg) st =
      ((l.foldl (stepOn id AF.flip kp kg) (st.1, 0)).1, st.2 + (l.foldl (stepOn id AF.flip kp kg) (st.1, 0)).2) := by
  induction l with
  | nil => intro st; simp
  | cons o l ih =>
    intro st
    simp only [List.foldl_cons]
    rw [ih (stepOn id AF.flip kp kg st o), ih (stepOn id AF.flip kp kg (st.1, 0) o),
      AF11.SF.sf_stepOn_shift id AF.flip kp kg st.1 st.2 o]
    simp only [add_assoc]

theorem sf_g5_foldl_bits (kp kp' : ℚ → ℚ) (kg kg' : List ℕ → Bool → ℚ → ℤ → ℚ) (l : List KOp) :
    ∀ (s : ℕ → Bool) (p p' : ℚ),
    (l.foldl (stepOn id AF.flip kp kg) (s, p)).1 = (l.foldl (stepOn id AF.flip kp' kg') (s, p')).1 := by
  induction l with
  | nil => intro s p p'; rfl
  | cons o l ih =>
    intro s p p'
    simp only [List.foldl_cons]
    have h1 : (stepOn id AF.flip kp kg (s, p) o).1 = (stepOn id AF.flip kp' kg' (s, p') o).1 :=
      AF11.SF.sf_stepOn_bits id AF.flip kp kp' kg kg' s p p' o
    have := ih (stepOn id AF.flip kp kg (s, p) o).1 (stepOn id AF.flip kp kg (s, p) o).2
      (stepOn id AF.flip kp' kg' (s, p') o).2
    exact this.trans (by rw [h1])

theorem sf_g5_rr_cons (W : ℕ) (Gf : ℕ → Bool → ℕ) (o : KOp) (os : List KOp) (s : ℕ → Bool) :
    runRoundedG W Gf (o :: os) s =
      runRoundedG W Gf [o] s + runRoundedG W Gf os (KickForm.run [o] s).1 := by
  unfold runRoundedG runRoundedGOn
  simp only [List.foldl_cons, List.foldl_nil]
  rw [sf_g5_foldl_shift _ _ os (stepOn id AF.flip (fun θ => 2 * roundTurn W (θ / 2))
    (fun Q sg coef v => 2 * Kick.realisedTurns v (Kick.rowsOfK (Kick.kConst (coef / 2) W (Gf Q.length sg)) W
      (Gf Q.length sg)) W (Gf Q.length sg)) (s, 0) o)]
  have h1 : (stepOn id AF.flip (fun θ => 2 * roundTurn W (θ / 2))
    (fun Q sg coef v => 2 * Kick.realisedTurns v (Kick.rowsOfK (Kick.kConst (coef / 2) W (Gf Q.length sg)) W
      (Gf Q.length sg)) W (Gf Q.length sg)) (s, 0) o).1 = (KickForm.run [o] s).1 :=
    AF11.SF.sf_stepOn_bits id AF.flip _ id _ (fun _ _ coef v => coef * (v : ℚ)) s 0 0 o
  rw [h1]

/-- bits of one `cnot` -/
theorem sf_g5_bits_cnot (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (c t : ℕ) (b : qs.Basis) (q : ℕ) :
    RegEncoding.bit q (cnotBasis c t b) = (KickForm.run [KOp.cnot c t] (RegEncoding.bit · b)).1 q := by
  by_cases hct : c = t
  · simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, hct, cnotBasis]
  · by_cases hp : q = t
    · subst hp
      rw [LowerGateClass.bit_cnotBasis_target_of_ne c q b hct]
      by_cases hc : RegEncoding.bit c b = true <;> simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, hct, hc, AF.flip]
    · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t q b hp]
      by_cases hc : RegEncoding.bit c b = true <;>
        simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, hct, hc, AF.flip, Function.update_of_ne hp]

theorem sf_g5_bits_tof (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (a c t : ℕ) (b : qs.Basis) (p : ℕ) :
    RegEncoding.bit p (toffoliBasis a c t b) = (KickForm.run [KOp.tof a c t] (RegEncoding.bit · b)).1 p := by
  by_cases hbad : a = c ∨ a = t ∨ c = t
  · have : toffoliBasis a c t b = b := by simp [toffoliBasis, hbad]
    rw [this]
    rcases hbad with h | h | h <;> simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, h]
  · push Not at hbad
    by_cases hp : p = t
    · subst hp
      rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p b hbad.1 hbad.2.1 hbad.2.2]
      cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
        simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, hbad, ha, hc, AF.flip]
    · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p b hp]
      cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
        simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn, hbad, ha, hc, AF.flip, Function.update_of_ne hp]

/-- N19: one op through the gadgets on the gradient. -/
theorem sf_gadget_op (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (hreg : Kick.RegKickW2Stmt qs) (p : KParams) (lay : KLayout) (o : KOp) (b : qs.Basis)
    (hW : 4 ≤ p.W) (hcat : lay.cat.width = p.W) (hcar : p.W - 2 ≤ lay.car.width)
    (hdis : Disjoint lay.cat lay.car) (ho : o.isChild = false)
    (hq : ∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hnd : ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = KOp.kreg Q sg c → Q.Nodup ∧ (sg = true → 0 < Q.length))
    (hclean : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run [o] (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (lowPrim (.gadget p lay) o) (Kick.gradient qs p.W lay.cat b) =
        Complex.exp (Real.pi * Complex.I *
            ((runRoundedG p.W p.G [o] (RegEncoding.bit · b) : ℚ) : ℂ)) •
          Kick.gradient qs p.W lay.cat b' := by
  cases o with
  | cnot c t =>
    have hc := hq c (by simp [KOp.qubits])
    have ht := hq t (by simp [KOp.qubits])
    refine ⟨cnotBasis c t b, sf_g5_bits_cnot qs c t b, ?_⟩
    have hr : runRoundedG p.W p.G [KOp.cnot c t] (RegEncoding.bit · b) = 0 := by
      simp [runRoundedG, runRoundedGOn, stepOn]
    show LowerGateClass.evalL (qs := qs) (LowGate.CNOT c t) _ = _
    rw [(sf_gradient_gates qs p.W lay.cat b).1 c t hc.1 ht.1, hr]
    simp
  | tof a c t =>
    have ha := hq a (by simp [KOp.qubits])
    have hc := hq c (by simp [KOp.qubits])
    have ht := hq t (by simp [KOp.qubits])
    refine ⟨toffoliBasis a c t b, sf_g5_bits_tof qs a c t b, ?_⟩
    have hr : runRoundedG p.W p.G [KOp.tof a c t] (RegEncoding.bit · b) = 0 := by
      simp [runRoundedG, runRoundedGOn, stepOn]
    show LowerGateClass.evalL (qs := qs) (LowGate.Toffoli a c t) _ = _
    rw [(sf_gradient_gates qs p.W lay.cat b).2.1 a c t ha.1 hc.1 ht.1, hr]
    simp
  | kick q θ =>
    have hq' := hq q (by simp [KOp.qubits])
    refine ⟨b, ?_, ?_⟩
    · intro q'
      simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn]
    · have hr : runRoundedG p.W p.G [KOp.kick q θ] (RegEncoding.bit · b) =
          2 * roundTurn p.W (θ / 2) * (if RegEncoding.bit q b then 1 else 0) := by
        simp only [runRoundedG, runRoundedGOn, List.foldl_cons, List.foldl_nil, stepOn, id]
        split_ifs <;> simp
      show LowerGateClass.evalL (qs := qs) (inWindow lay.car _) _ = _
      rw [(sf_window_seq qs).1, siteKick_gradient qs p.W (Kick.kConst (θ / 2) p.W 0) q lay.cat lay.car b
        hW hcat hq'.1 hq'.2 hdis (by omega) hclean, hr,
        (sf_rounding_phase).1 θ p.W (RegEncoding.bit q b) (by omega)]
  | kreg Q sg coef =>
    obtain ⟨hQ, hsg⟩ := hnd Q sg coef rfl
    have hQq : ∀ x ∈ Q, x ∉ lay.cat.qubits ∧ x ∉ lay.car.qubits := hq
    refine ⟨b, ?_, ?_⟩
    · intro q'
      simp [AF11.SFB.sf_run_single, AF11.SFB.sf_stp, stepOn]
    · have hr : runRoundedG p.W p.G [KOp.kreg Q sg coef] (RegEncoding.bit · b) =
          2 * Kick.realisedTurns (AF11.SFB.sf_valZ Q sg (RegEncoding.bit · b))
            (Kick.rowsOfK (Kick.kConst (coef / 2) p.W (p.G Q.length sg)) p.W (p.G Q.length sg)) p.W
            (p.G Q.length sg) := by
        simp only [runRoundedG, runRoundedGOn, List.foldl_cons, List.foldl_nil]
        rw [AF11.SF.sf_stepOn_kreg]
        simp; rfl
      show LowerGateClass.evalL (qs := qs) (inWindow lay.car _) _ = _
      rw [(sf_window_seq qs).1]
      have := hreg p.W (p.G Q.length sg) (⟨Q, hQ⟩ : Reg) sg (Kick.kConst (coef / 2) p.W (p.G Q.length sg))
        lay.cat lay.car b (by omega) hcat hsg (fun x hx hx' => (hQq x hx).1 hx')
        (fun x hx hx' => (hQq x hx).2 hx') hdis hcar hclean
      rw [this, sf_kreg_value qs Q hQ sg b, hr]
      congr 1
      have := (sf_rounding_phase).2 (Kick.realisedTurns (AF11.SFB.sf_valZ Q sg (RegEncoding.bit · b))
            (Kick.rowsOfK (Kick.kConst (coef / 2) p.W (p.G Q.length sg)) p.W (p.G Q.length sg)) p.W
            (p.G Q.length sg))
      exact this
  | child θ X Z => simp [KOp.isChild] at ho
  | cchild c θ X Z => simp [KOp.isChild] at ho

/-- N21: transport fold on the gradient. -/
theorem sf_gadget_fold (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (hreg : Kick.RegKickW2Stmt qs) (p : KParams) (lay : KLayout)
    (hW : 4 ≤ p.W) (hcat : lay.cat.width = p.W) (hcar : p.W - 2 ≤ lay.car.width)
    (hdis : Disjoint lay.cat lay.car) (ops : List KOp)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ ∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hnd : ∀ o ∈ ops, ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = KOp.kreg Q sg c →
      Q.Nodup ∧ (sg = true → 0 < Q.length))
    (b : qs.Basis) (hclean : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run ops (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (opsLow (.gadget p lay) ops) (Kick.gradient qs p.W lay.cat b) =
        Complex.exp (Real.pi * Complex.I *
            ((runRoundedG p.W p.G ops (RegEncoding.bit · b) : ℚ) : ℂ)) •
          Kick.gradient qs p.W lay.cat b' := by
  induction ops generalizing b with
  | nil =>
    refine ⟨b, fun q => rfl, ?_⟩
    have hr : runRoundedG p.W p.G [] (RegEncoding.bit · b) = 0 := by
      simp [runRoundedG, runRoundedGOn]
    rw [hr]
    simp [opsLow, LowGate.sequence, LowerGateClass.evalL_id]
  | cons o ops ih =>
    have ho := hops o (List.mem_cons_self ..)
    obtain ⟨b1, hb1, he1⟩ := sf_gadget_op qs hreg p lay o b hW hcat hcar hdis ho.1 ho.2
      (hnd o (List.mem_cons_self ..)) hclean
    have e : (RegEncoding.bit · b1) = (KickForm.run [o] (RegEncoding.bit · b)).1 := funext hb1
    have hclean1 : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b1 = false := by
      intro q hq
      rw [hb1 q]
      exact sf_carries_clean lay.car [o] _ (by
        intro o' ho' q' hq' hq''
        rw [List.mem_singleton] at ho'
        subst ho'
        exact (ho.2 q' hq').2 hq'') hclean q hq
    obtain ⟨b2, hb2, he2⟩ := ih (fun o' h => hops o' (List.mem_cons_of_mem _ h))
      (fun o' h => hnd o' (List.mem_cons_of_mem _ h)) b1 hclean1
    refine ⟨b2, ?_, ?_⟩
    · intro q
      rw [hb2 q, e]
      exact (congrArg (fun r => r.1 q) (AF11.SFB.sf_run_append [o] ops (RegEncoding.bit · b))).symm
    · show LowerGateClass.evalL (qs := qs) (LowGate.sequence (lowPrim (.gadget p lay) o ::
        ops.map (lowPrim (.gadget p lay)))) _ = _
      rw [(sf_window_seq qs).2, he1, LowerGateClass.evalL_smul]
      have he2' : LowerGateClass.evalL (qs := qs) (LowGate.sequence (ops.map (lowPrim (.gadget p lay))))
          (Kick.gradient qs p.W lay.cat b1) = _ := he2
      rw [he2', smul_smul, ← Complex.exp_add, sf_g5_rr_cons p.W p.G o ops (RegEncoding.bit · b), e]
      congr 2
      push_cast
      ring

/-- N22: `thm:transport`. -/
theorem sf_transport (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.RegKickW2Stmt qs → KickLower.GadgetTransportStmt qs := by
  intro hreg p lay ops b hW hcat hcar hhyp
  obtain ⟨hdis, hops, hnd, hclean, hres⟩ := hhyp
  obtain ⟨b', hb', he⟩ := sf_gadget_fold qs hreg p lay hW hcat hcar hdis ops hops hnd b hclean
  have hbb : b' = b := by
    apply RegEncoding.basis_ext
    intro q
    rw [hb' q, hres]
  subst hbb
  rw [he]
  congr 1
  have := AF11.SFS.sf_exp_aux (runRoundedG p.W p.G ops (RegEncoding.bit · b')) 1
  simp only [mul_one] at this
  exact this.symm



theorem sfL_foldl_shift {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ)
    (kp : ℚ → ℚ) (kg : List ℕ → Bool → ℚ → ℤ → ℚ) (ops : List KOp) :
    ∀ (s : σ) (p : ℚ), ops.foldl (stepOn get fl kp kg) (s, p) =
      ((ops.foldl (stepOn get fl kp kg) (s, 0)).1, p + (ops.foldl (stepOn get fl kp kg) (s, 0)).2) := by
  induction ops with
  | nil => intro s p; simp
  | cons o os ih =>
    intro s p
    rw [List.foldl_cons, List.foldl_cons, AF11.SF.sf_stepOn_shift get fl kp kg s p o]
    rw [ih (stepOn get fl kp kg (s, 0) o).1 (p + (stepOn get fl kp kg (s, 0) o).2)]
    have h2 := ih (stepOn get fl kp kg (s, 0) o).1 (stepOn get fl kp kg (s, 0) o).2
    simp only [Prod.mk.eta] at h2
    rw [h2]
    simp only [Prod.mk.injEq, true_and]
    ring

theorem sfL_run_single (kp : ℚ → ℚ) (kg : List ℕ → Bool → ℚ → ℤ → ℚ) (o : KOp) (s : ℕ → Bool) :
    (KickForm.run [o] s).1 = (stepOn id flip kp kg (s, 0) o).1 :=
  by cases o <;> rfl

theorem sfL_rr_cons (W : ℕ) (Gf : ℕ → Bool → ℕ) (o : KOp) (os : List KOp) (s : ℕ → Bool) :
    runRoundedG W Gf (o :: os) s =
      runRoundedG W Gf [o] s + runRoundedG W Gf os (KickForm.run [o] s).1 := by
  unfold runRoundedG runRoundedGOn
  rw [sfL_run_single (fun θ => 2 * roundTurn W (θ / 2))
    (fun Q sg coef v => 2 * Kick.realisedTurns v (Kick.rowsOfK (Kick.kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W
        (Gf Q.length sg))]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [sfL_foldl_shift]

theorem sf_gadgetLow_op (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (hlow : Kick.SiteKickLowStmt qs) (p : KParams) (lay : KLayout) (o : KOp) (b : qs.Basis)
    (hW : 4 ≤ p.W) (hcat : lay.cat.width = p.W - 3) (hcar : p.W - 3 ≤ lay.car.width)
    (hdis : Disjoint lay.cat lay.car) (ho : o.isChild = false)
    (hq : ∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hk : ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o ≠ KOp.kreg Q sg c)
    (hclean : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run [o] (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (lowPrim (.gadget p lay) o) (Kick.gradientLow qs p.W lay.cat b) =
        Complex.exp (Real.pi * Complex.I *
            ((runRoundedG p.W p.G [o] (RegEncoding.bit · b) : ℚ) : ℂ)) •
          Kick.gradientLow qs p.W lay.cat b' := by
  obtain ⟨hcn, htof, hcn', htof'⟩ := sf_gradient_gates qs p.W lay.cat b
  cases o with
  | cnot c t =>
    have hc := hq c (by simp [KOp.qubits])
    have ht := hq t (by simp [KOp.qubits])
    refine ⟨cnotBasis c t b, ?_, ?_⟩
    · intro p'
      by_cases hct : c = t
      · simp [KickForm.run, runOn, stepOn, hct, cnotBasis]
      · by_cases hp : p' = t
        · subst hp
          rw [LowerGateClass.bit_cnotBasis_target_of_ne c p' b hct]
          by_cases hc : RegEncoding.bit c b = true <;>
            simp [KickForm.run, runOn, stepOn, hct, hc, flip]
        · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t p' b hp]
          by_cases hc : RegEncoding.bit c b = true <;>
            simp [KickForm.run, runOn, stepOn, hct, hc, flip, Function.update_of_ne hp]
    · simp only [lowPrim]
      rw [hcn' c t hc.1 ht.1]
      simp [runRoundedG, runRoundedGOn, stepOn]
  | tof a c t =>
    have ha := hq a (by simp [KOp.qubits])
    have hc := hq c (by simp [KOp.qubits])
    have ht := hq t (by simp [KOp.qubits])
    refine ⟨toffoliBasis a c t b, ?_, ?_⟩
    · intro p'
      by_cases hbad : a = c ∨ a = t ∨ c = t
      · have : toffoliBasis a c t b = b := by simp [toffoliBasis, hbad]
        rw [this]
        rcases hbad with h | h | h <;> simp [KickForm.run, runOn, stepOn, h]
      · push Not at hbad
        by_cases hp : p' = t
        · subst hp
          rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p' b hbad.1 hbad.2.1 hbad.2.2]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [KickForm.run, runOn, stepOn, hbad, ha, hc, flip]
        · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p' b hp]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [KickForm.run, runOn, stepOn, hbad, ha, hc, flip, Function.update_of_ne hp]
    · simp only [lowPrim]
      rw [htof' a c t ha.1 hc.1 ht.1]
      simp [runRoundedG, runRoundedGOn, stepOn]
  | kick q θ =>
    have hq' := hq q (by simp [KOp.qubits])
    refine ⟨b, fun p' => rfl, ?_⟩
    simp only [lowPrim, lowKick]
    rw [(sf_window_seq qs).1]
    have hW3 : 3 ≤ p.W := by omega
    have := hlow p.W (Kick.kConst (θ / 2) p.W 0) q lay.cat lay.car b hW hcat hq'.1 hq'.2 hdis hcar hclean
    rw [this, (sf_rounding_phase.1 θ p.W (RegEncoding.bit q b) hW3)]
    cases hb : RegEncoding.bit q b <;> simp [runRoundedG, runRoundedGOn, stepOn, hb]
  | kreg Q sg coef => exact absurd rfl (hk Q sg coef)
  | child θ X Z => simp [KOp.isChild] at ho
  | cchild c θ X Z => simp [KOp.isChild] at ho

theorem sf_gadgetLow_fold (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (hlow : Kick.SiteKickLowStmt qs) (p : KParams) (lay : KLayout)
    (hW : 4 ≤ p.W) (hcat : lay.cat.width = p.W - 3) (hcar : p.W - 3 ≤ lay.car.width)
    (hdis : Disjoint lay.cat lay.car) (ops : List KOp)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ ∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hk : ∀ o ∈ ops, match o with | .kreg .. => False | _ => True)
    (b : qs.Basis) (hclean : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (KickForm.run ops (RegEncoding.bit · b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (opsLow (.gadget p lay) ops) (Kick.gradientLow qs p.W lay.cat b) =
        Complex.exp (Real.pi * Complex.I *
            ((runRoundedG p.W p.G ops (RegEncoding.bit · b) : ℚ) : ℂ)) •
          Kick.gradientLow qs p.W lay.cat b' := by
  induction ops generalizing b with
  | nil =>
    refine ⟨b, fun q => rfl, ?_⟩
    simp [opsLow, LowGate.sequence, LowerGateClass.evalL_id, runRoundedG, runRoundedGOn]
  | cons o os ih =>
    have hno : ∀ Q sg c, o ≠ KOp.kreg Q sg c := by
      intro Q sg c h
      have := hk o List.mem_cons_self
      subst h; exact this
    obtain ⟨b1, hb1, he1⟩ := sf_gadgetLow_op qs hlow p lay o b hW hcat hcar hdis
      (hops o List.mem_cons_self).1 (hops o List.mem_cons_self).2 hno hclean
    have e : (fun q => RegEncoding.bit q b1) = (KickForm.run [o] (RegEncoding.bit · b)).1 := funext hb1
    have hcl1 : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b1 = false := by
      intro q hq
      rw [hb1]
      exact sf_carries_clean lay.car [o] _
        (fun o' ho' q' hq' => by
          rw [List.mem_singleton] at ho'; subst ho'; exact (hops _ List.mem_cons_self).2 q' hq' |>.2)
        hclean q hq
    obtain ⟨b2, hb2, he2⟩ := ih (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho'))
      (fun o' ho' => hk o' (List.mem_cons_of_mem _ ho')) b1 hcl1
    refine ⟨b2, ?_, ?_⟩
    · intro q
      have hra := AF11.SFB.sf_run_append [o] os (fun q => RegEncoding.bit q b)
      rw [show o :: os = [o] ++ os from rfl, hra, ← e]
      exact hb2 q
    · simp only [opsLow, List.map_cons]
      rw [(sf_window_seq qs).2, he1, LowerGateClass.evalL_smul]
      have he2' : LowerGateClass.evalL (qs := qs) (LowGate.sequence (List.map (lowPrim (.gadget p lay)) os))
          (Kick.gradientLow qs p.W lay.cat b1) =
          Complex.exp (Real.pi * Complex.I *
            ((runRoundedG p.W p.G os (RegEncoding.bit · b1) : ℚ) : ℂ)) • Kick.gradientLow qs p.W lay.cat b2 := he2
      rw [he2', smul_smul, ← Complex.exp_add, sfL_rr_cons p.W p.G o os (fun q => RegEncoding.bit q b), ← e]
      congr 2
      push_cast
      ring

theorem sf_transportLow (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.SiteKickLowStmt qs → KickLower.GadgetTransportLowStmt qs := by
  intro hlow p lay ops b hW hcat hcar hhyps hk
  obtain ⟨hdis, hops, -, hclean, hrun⟩ := hhyps
  obtain ⟨b', hb', he⟩ := sf_gadgetLow_fold qs hlow p lay hW hcat hcar hdis ops hops hk b hclean
  have hbb : b' = b := by
    apply RegEncoding.basis_ext
    intro q
    rw [hb', hrun]
  subst hbb
  rw [he]
  have := AF11.SFS.sf_exp_aux (runRoundedG p.W p.G ops (RegEncoding.bit · b')) 1
  rw [mul_one, mul_one] at this
  rw [this]



end AF15

/-- `thm:stream`, with `LeafRunStmt` discharged by P-AF15a. -/
theorem prodOps_run : KickLower.ProdOpsRunStmt := AF15.sf_stream leafKick_run

/-- `thm:exact`. -/
theorem prodOps_exactKet (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    KickLower.ProdExactKetStmt qs := AF15.sf_exact qs leafKick_run

/-- `thm:transport`, with `RegKickW2Stmt` discharged by P-AF15a. -/
theorem gadget_transport (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    KickLower.GadgetTransportStmt qs := AF15.sf_transport qs (regKick_gradientW2 qs)

/-- `thm:transportLow`, with `SiteKickLowStmt` discharged by P-AF15a. -/
theorem gadget_transportLow (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    KickLower.GadgetTransportLowStmt qs := AF15.sf_transportLow qs (siteKick_gradientLow qs)

end AF
end Shor
