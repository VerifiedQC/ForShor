/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand).
-/
import ForShor.Extensions.VE2.LoweredGuard
import ForShor.Extensions.VE2.LoweredU4

/-!
# Purity of the native components, and `AndOK` on spans

* `pure_lookupN`, `pure_qftN` (and its adjoint), `pure_u3N`, `pure_u4Body` (the measured reset's conditional block):
  no measurement except AND-adjoints, no record control.
* `andOK_add`, `andOK_zero_of`, `andOK_of_cc`: the AND-adjoint precondition is linear, so a ket-level `AndOK`
  (the packages' conclusions) extends to the clean span.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

theorem pure_nil : NProg.Pure [] := fun _ h => by simp at h

theorem pure_append {p q : NProg} (hp : NProg.Pure p) (hq : NProg.Pure q) : NProg.Pure (p ++ q) := by
  intro o ho; rcases List.mem_append.1 ho with h | h
  · exact hp o h
  · exact hq o h

theorem pure_cons {o : NOp} {p : NProg} (ho : o.Pure) (hp : NProg.Pure p) : NProg.Pure (o :: p) := by
  intro o' h; rcases List.mem_cons.1 h with rfl | h
  · exact ho
  · exact hp o' h

theorem pure_flatMap {α : Type*} {l : List α} {f : α → NProg} (h : ∀ a ∈ l, NProg.Pure (f a)) :
    NProg.Pure (l.flatMap f) := by
  intro o ho; obtain ⟨a, ha, ho⟩ := List.mem_flatMap.1 ho; exact h a ha o ho

theorem pure_map {α : Type*} {l : List α} {f : α → NOp} (h : ∀ a ∈ l, (f a).Pure) : NProg.Pure (l.map f) := by
  intro o ho; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho; exact h a ha

theorem pure_reverse {p : NProg} (h : NProg.Pure p) : NProg.Pure p.reverse := fun o ho => h o (List.mem_reverse.1 ho)

theorem NOp.pure_adjOp {o : NOp} (h : o.Pure) : o.adjOp.Pure := by
  cases o <;> exact h

theorem pure_adj {p : NProg} (h : NProg.Pure p) : NProg.Pure (NProg.adj p) := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  exact NOp.pure_adjOp (h o' ho')

/-- A list of `x`/`cx`/`cz`/`h`/`rot`/`and`/`andAdj` primitives. -/
theorem pure_list {p : NProg} (h : ∀ o ∈ p, o.Pure) : NProg.Pure p := h

theorem pure_segtree (act : ℕ → ℕ → NProg) (hact : ∀ l c, NProg.Pure (act l c)) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), NProg.Pure (segtree act ctl sel anc l) := by
  intro sel
  induction sel with
  | nil => intro anc ctl l; exact hact l ctl
  | cons sq sel ih =>
    intro anc ctl l
    cases anc with
    | nil => exact pure_nil
    | cons a anc =>
      simp only [segtree]
      exact pure_append (pure_append (pure_append (pure_append (pure_cons trivial pure_nil) (ih _ _ _))
        (pure_cons trivial pure_nil)) (ih _ _ _)) (pure_cons trivial pure_nil)

theorem pure_unaryIter (act : ℕ → ℕ → NProg) (hact : ∀ l c, NProg.Pure (act l c)) (sel anc : List ℕ) :
    NProg.Pure (unaryIter act sel anc) := by
  cases sel with
  | nil => exact hact 0 0
  | cons s₀ sel =>
    simp only [unaryIter]
    exact pure_append (pure_append (pure_append (pure_cons trivial pure_nil) (pure_segtree act hact _ _ _ _))
      (pure_cons trivial pure_nil)) (pure_segtree act hact _ _ _ _)

theorem pure_lookupN (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) : NProg.Pure (lookupN Ahi Alo bank anc W T) := by
  unfold lookupN selectN swapNetN swapLevelN cswapRegN cswapN
  refine pure_append (pure_unaryIter (fanout bank (QROAM.bankTable (2 ^ Alo.width) W T))
    (fun l c => by unfold fanout; exact pure_map fun _ _ => trivial) _ _) ?_
  exact pure_flatMap fun _ _ => pure_flatMap fun _ _ => pure_flatMap fun _ _ =>
    pure_cons trivial (pure_cons trivial (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil))))

theorem pure_gradAddN (a b cs : List ℕ) : NProg.Pure (gradAddN a b cs) := by
  unfold gradAddN gradAddTop
  dsimp only
  refine pure_append (pure_append (pure_append (pure_append (pure_cons trivial pure_nil) ?_) ?_) ?_)
    (pure_cons trivial (pure_cons trivial pure_nil))
  · exact pure_flatMap fun _ _ => pure_append (by split_ifs <;> first | exact pure_nil |
      exact pure_cons trivial pure_nil) (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))
  · refine pure_append (pure_append (by split_ifs <;> first | exact pure_nil | exact pure_cons trivial pure_nil)
      (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))) ?_
    split_ifs
    · exact pure_cons trivial (pure_cons trivial pure_nil)
    · exact pure_nil
  · exact pure_flatMap fun _ _ => pure_append (pure_cons trivial pure_nil) (by
      split_ifs
      · exact pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil))
      · exact pure_cons trivial pure_nil)

theorem pure_negGradN (xs : List ℕ) (p : ℕ) (cat hel : List ℕ) : NProg.Pure (negGradN xs p cat hel) := by
  unfold negGradN
  dsimp only
  split_ifs
  · exact pure_nil
  · exact pure_map fun _ _ => trivial
  · exact pure_adj (pure_gradAddN _ _ _)

theorem pure_rowsN (b : ℕ) (cat hel : List ℕ) : ∀ qs : List ℕ, NProg.Pure (rowsN b cat hel qs) := by
  intro qs
  induction qs with
  | nil => exact pure_nil
  | cons q rest ih =>
    simp only [rowsN]
    exact pure_append (pure_append (pure_append (pure_append (pure_cons trivial pure_nil)
      (pure_map fun _ _ => trivial)) (pure_negGradN _ _ _ _)) (pure_map fun _ _ => trivial)) ih

theorem pure_qftN (qs : List ℕ) (b : ℕ) (cat hel : List ℕ) :
    NProg.Pure (qftN qs b cat hel) ∧ NProg.Pure (NProg.adj (qftN qs b cat hel)) := by
  have h : NProg.Pure (qftN qs b cat hel) := by
    unfold qftN sLayerN
    exact pure_append (pure_append (pure_append (pure_append (pure_map fun _ _ => trivial) (pure_negGradN _ _ _ _))
      (pure_rowsN _ _ _ _)) (pure_map fun _ _ => trivial)) (pure_negGradN _ _ _ _)
  exact ⟨h, pure_adj h⟩

theorem pure_addN (a b c : List ℕ) : NProg.Pure (addN a b c) := by
  unfold addN
  dsimp only
  split_ifs
  · exact pure_nil
  · exact pure_cons trivial pure_nil
  · refine pure_append (pure_append (pure_append (pure_append (pure_cons trivial pure_nil) ?_)
      (pure_cons trivial (pure_cons trivial pure_nil))) ?_) (pure_cons trivial (pure_cons trivial pure_nil))
    · exact pure_flatMap fun _ _ => pure_cons trivial (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))
    · exact pure_flatMap fun _ _ => pure_cons trivial (pure_cons trivial (pure_cons trivial (pure_cons trivial pure_nil)))

theorem pure_ltConstN (xs : List ℕ) (N tgt eq : ℕ) (an : List ℕ) : NProg.Pure (ltConstN xs N tgt eq an) := by
  unfold ltConstN
  dsimp only
  split_ifs
  · exact pure_cons trivial pure_nil
  · refine pure_append (pure_append (pure_append (pure_cons trivial pure_nil) ?_) (pure_reverse ?_))
      (pure_cons trivial pure_nil)
    · exact pure_flatMap fun _ _ => by unfold ltFwd; split_ifs <;> exact pure_list (by simp [NOp.Pure])
    · exact pure_flatMap fun _ _ => by unfold ltAdj; split_ifs <;> exact pure_list (by simp [NOp.Pure])

theorem pure_u3N (n N : ℕ) (dc : List ℕ) (flag : ℕ) (H : List ℕ) : NProg.Pure (u3N n N dc flag H) := by
  unfold u3N loadK
  dsimp only
  exact pure_append (pure_append (pure_append (pure_append (pure_ltConstN _ _ _ _ _) (pure_cons trivial pure_nil))
    (pure_map fun _ _ => trivial)) (pure_addN _ _ _)) (pure_map fun _ _ => trivial)

theorem pure_treeN (gh : List ℕ) : ∀ (f : ℕ) (X Y : List ℕ) (off : ℕ), NProg.Pure (treeN gh f X Y off) := by
  have hm : ∀ a b c d e g h, NProg.Pure (mixerN a b c d e g h) := fun _ _ _ _ _ _ _ =>
    pure_list (by simp [mixerN, NOp.Pure])
  intro f
  induction f with
  | zero => intro _ _ _; exact pure_nil
  | succ f ih =>
    intro X Y off
    unfold treeN
    split_ifs
    · exact pure_nil
    · exact hm _ _ _ _ _ _ _
    · exact pure_append (pure_append (ih _ _ _) (ih _ _ _)) (hm _ _ _ _ _ _ _)

theorem pure_greaterN (a b : List ℕ) (tgt : ℕ) (gh : List ℕ) : NProg.Pure (greaterN a b tgt gh) := by
  unfold greaterN
  dsimp only
  have hf : NProg.Pure (treeN gh a.length a.reverse b.reverse 0 ++ sqcN (gq a.reverse (a.length - 1))
      (gq b.reverse (a.length - 1)) (gq gh (3 * (a.length - 1))) (gq gh (3 * (a.length - 1) + 1))) :=
    pure_append (pure_treeN _ _ _ _ _) (pure_list (by simp [sqcN, NOp.Pure]))
  exact pure_append (pure_append (pure_append hf (pure_cons trivial (pure_cons trivial pure_nil))) (pure_adj hf))
    (pure_cons trivial pure_nil)

theorem pure_extendN (acc : List ℕ) (a b : ℕ) : NProg.Pure (extendN acc a b) := by
  unfold extendN; split_ifs
  · exact pure_nil
  · exact pure_map fun _ _ => trivial

theorem pure_applyRowN (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool) :
    NProg.Pure (applyRowN m g work acc pd car r rev) := by
  unfold applyRowN; dsimp only; split_ifs
  · exact pure_adj (pure_addN _ _ _)
  · exact pure_addN _ _ _

theorem pure_u4BodyN (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) :
    NProg.Pure (u4BodyN n m N g dc work flag acc rp gh) := by
  unfold u4BodyN shrinkN
  dsimp only
  refine pure_append (pure_append (pure_append (pure_append (pure_append (pure_append ?_ (pure_extendN _ _ _))
    (pure_cons trivial (pure_cons trivial pure_nil))) (pure_greaterN _ _ _ _))
    (pure_cons trivial (pure_cons trivial pure_nil))) (pure_extendN _ _ _)) ?_
  · exact pure_flatMap fun _ _ => pure_append (pure_extendN _ _ _) (pure_applyRowN _ _ _ _ _ _ _ _)
  · exact pure_flatMap fun _ _ => pure_append (pure_applyRowN _ _ _ _ _ _ _ _) (pure_extendN _ _ _)

/-- The measured reset's conditional block: `X; H`, the body, `H; X`. -/
def u4Block (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) : NProg :=
  [NOp.x flag, NOp.h flag] ++ u4BodyN n m N g dc work flag acc rp gh ++ [NOp.h flag, NOp.x flag]

theorem pure_u4Block (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) :
    NProg.Pure (u4Block n m N g dc work flag acc rp gh) :=
  pure_append (pure_append (pure_cons trivial (pure_cons trivial pure_nil)) (pure_u4BodyN _ _ _ _ _ _ _ _ _ _))
    (pure_cons trivial (pure_cons trivial pure_nil))

theorem u4MeasN_eq (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) (o : ℕ) :
    u4MeasN n m N g dc work flag acc rp gh o =
      [NOp.h flag, NOp.meas flag] ++ NProg.when (fun r => r.getD o false) (u4Block n m N g dc work flag acc rp gh) :=
  rfl

/-! ## `AndOK` is linear -/

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem andOK_add [MeasureClass qs] : ∀ (p : NProg) {φ χ : qs.State}, AndOK p φ → AndOK p χ → AndOK p (φ + χ)
  | [], _, _, _, _ => trivial
  | o :: p, φ, χ, ⟨h1, h2⟩, ⟨g1, g2⟩ => by
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      case andAdj c₁ c₂ t v₁ v₂ => exact ⟨h1.1, h1.2.1, h1.2.2.1, CleanClosure.add h1.2.2.2 g1.2.2.2⟩
    · rw [LowerGateClass.evalL_add]; exact andOK_add p h2 g2

theorem andOK_zero_of [MeasureClass qs] : ∀ (p : NProg) {φ : qs.State}, AndOK p φ → AndOK p (0 : qs.State)
  | [], _, _ => trivial
  | o :: p, φ, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      case andAdj c₁ c₂ t v₁ v₂ => exact ⟨h1.1, h1.2.1, h1.2.2.1, CleanClosure.zero⟩
    · rw [MGate.lowGate_evalL_zero_state]; exact andOK_zero_of p h2

variable [MeasureClass qs]

theorem andOK_of_cc (p : NProg) {P : qs.Basis → Prop} (hk : ∀ b, P b → AndOK p (qs.ket b)) (h0 : AndOK p (0 : qs.State))
    {φ : qs.State} (h : CleanClosure P φ) : AndOK p φ := by
  induction h with
  | zero => exact h0
  | ket b hb => exact hk b hb
  | add _ _ ih₁ ih₂ => exact andOK_add p ih₁ ih₂
  | smul a _ ih => exact andOK_smul p a ih

end

end Shor.VE2.Native
