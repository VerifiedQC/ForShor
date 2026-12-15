import ForShor.ShorVerification.Implementation.AF.Proofs.KickPeakNodes
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# Kick-form qubit peaks: the macro site's and the unsigned product's name nodes, by hand (lane K)

`usingOps` is one `callChildK` (compensation blocks on the operands, a flush, the child) realised, its child
expanded through `prodOps`; the run's `prodOps` machinery (`sf_realise_ok`, `sf_expandAux_ok`, `sf_prodOps_ok`)
gives every op's names, and AF-B2u's threshold excludes register kicks. `siteOps` is the same over the strip
events (`AF16ra.sf_stripEv_sup`: blocks and children on one side each). Discharges all four `PeakNodes` fields
(`peakNodes`).
-/

namespace Shor
namespace SF17

open AF AF.KickForm AF.KickLower AF.KickCert AF.KickBoards

theorem lk_callChildK_op (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (o : Op)
    (h : Ev.op o ∈ callChildK 0 ctrl phi x z false false) :
    (ctrl = none ∧ o = .child 0 phi x z) ∨ (∃ c, ctrl = some c ∧ o = .cchild 0 c phi x z) := by
  unfold callChildK at h
  by_cases hw : x.width = 0 ∨ z.width = 0
  · rw [ite_eq_left hw] at h; simp at h
  · rw [ite_eq_right hw] at h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · simp at h
    · simp at h
    · cases ctrl with
      | none => left; simp only [Ev.op.injEq] at h; exact ⟨rfl, h⟩
      | some c => right; simp only [Ev.op.injEq] at h; exact ⟨c, rfl, h⟩

theorem lk_usingOps_ok (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) :
    ∀ o ∈ usingOps P t cfg ctrl phi x z, o.isChild = false ∧
      sf_OKo (sf_S cfg ctrl x z) x.qubits z.qubits cfg.mstar o := by
  intro o ho
  have hev : ∀ e ∈ callChildK 0 ctrl phi x z false false,
      sf_EvOK (sf_S cfg ctrl x z) x.qubits z.qubits ctrl e := by
    intro e he
    have hb := sf_callChildK_blk x.qubits z.qubits ctrl 0 phi x z false false (Or.inl fun q h => h)
      (Or.inr fun q h => h) e he
    cases e with
    | blk b regs =>
      obtain ⟨h1, h2⟩ := hb b regs rfl
      exact ⟨sf_S_hKS cfg ctrl x z b h1, h2⟩
    | fl => trivial
    | op o' =>
      rcases lk_callChildK_op ctrl phi x z o' he with ⟨_, rfl⟩ | ⟨c, _, rfl⟩ <;> trivial
  have hops := sf_realise_ok _ _ _ (sf_S_hKS cfg ctrl x z) cfg ctrl (sf_S_hct cfg ctrl _ _) _ hev
  unfold usingOps at ho
  refine ⟨?_, sf_expandAux_ok _ _ _ _ _ _ hops ?_ 0 o ho⟩
  · rcases AF16ra.sf_expandAux_mem _ _ _ _ ho with ⟨_, h⟩ | ⟨j, c, θ, X, Z, _, h⟩
    · exact h
    · unfold prodOps at h
      exact AF15.sf_lowKOps_childfree P cfg _ t c θ _ _ o h
  · intro i c θ X Z hmem o' ho'
    rcases hmem with ⟨rfl, h⟩ | ⟨c', rfl, h⟩
    · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl (callChildK 0 ctrl phi x z false false) _ h).1 θ X Z rfl
      rcases lk_callChildK_op ctrl phi x z _ hl with ⟨hc, he⟩ | ⟨c, _, he⟩
      · cases he; subst hc
        exact (sf_prodOps_ok P hP t cfg _ _ (ExtReg.ofReg x) (ExtReg.ofReg z) o' ho').2
      · cases he
    · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl (callChildK 0 ctrl phi x z false false) _ h).2 c' θ X Z rfl
      rcases lk_callChildK_op ctrl phi x z _ hl with ⟨_, he⟩ | ⟨c, hc, he⟩
      · cases he
      · cases he; subst hc
        exact (sf_prodOps_ok P hP t cfg _ _ (ExtReg.ofReg x) (ExtReg.ofReg z) o' ho').2

theorem sf_N5c_usingOps_names_proof : sf_N5c_usingOps_names_Stmt := by
  intro P hP t cfg ctrl phi x z o ho
  obtain ⟨hc, h⟩ := lk_usingOps_ok P hP t cfg ctrl phi x z o ho
  obtain ⟨h1, h2⟩ := h hc
  cases o with
  | cnot c t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 c (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | tof a b t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 a (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 b (by simp [KOp.qubits])),
      (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | kick q θ => exact (sf_S_iff _ _ _ _ _).1 (h1 q (by simp [KOp.qubits]))
  | kreg Q s c => exact (h2 Q s c rfl).1
  | child θ X Z => simp [KOp.isChild] at hc
  | cchild c θ X Z => simp [KOp.isChild] at hc

theorem sf_N6_usingOps_proof : sf_N6_usingOps_Stmt := by
  intro P hP t p tc ctrl phi x z hw o ho Q s c e
  subst e
  obtain ⟨hc, h⟩ := lk_usingOps_ok P hP t (Form.b2u.config p tc) ctrl phi x z _ ho
  obtain ⟨⟨hnd, hside⟩, hm⟩ := (h hc).2 Q s c rfl
  obtain ⟨hx, hz⟩ := hw rfl
  have hm' : bigMstar ≤ Q.length := hm
  rcases hside with hs | hs
  · have := AF16ra.sf_len_le Q x.qubits hnd hs; simp only [Reg.width] at hx; omega
  · have := AF16ra.sf_len_le Q z.qubits hnd hs; simp only [Reg.width] at hz; omega

theorem lk_OKo_swap (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (o : KOp) (h : sf_OKo S U V m o) :
    sf_OKo S V U m o := by
  intro hc
  obtain ⟨h1, h2⟩ := h hc
  refine ⟨h1, fun Q s c e => ?_⟩
  obtain ⟨⟨nd, hs⟩, hm⟩ := h2 Q s c e
  exact ⟨⟨nd, hs.symm⟩, hm⟩

theorem lk_siteOps_ok (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) :
    ∀ o ∈ siteOps P t cfg rho ctrl phi x z, o.isChild = false ∧
      sf_OKo (sf_S cfg ctrl x z) x.qubits z.qubits cfg.mstar o := by
  intro o ho
  have hsup := AF16ra.sf_stripEv_sup rho ctrl x.qubits z.qubits (x.width + z.width + 1) phi x z false false
    (Or.inl ⟨fun q h => h, fun q h => h⟩)
  have hS : ∀ q, (q ∈ x.qubits ∨ q ∈ z.qubits) → sf_S cfg ctrl x z q := fun q h =>
    sf_S_hKS cfg ctrl x z q (List.mem_append.2 h)
  have hev : ∀ e ∈ stripEv rho ctrl phi x z false false,
      sf_EvOK (sf_S cfg ctrl x z) x.qubits z.qubits ctrl e := by
    intro e he
    have h := hsup e he
    cases e with
    | blk b regs => exact ⟨hS b h.1, fun R hR => h.2 R hR⟩
    | fl => trivial
    | op o' =>
      cases o' with
      | cnot c q => exact ⟨hS c h.1, hS q h.2⟩
      | tof a b q => exact ⟨hS a h.1, hS b h.2.1, hS q h.2.2⟩
      | tap _ a b => exact ⟨hS a h.1, hS b h.2⟩
      | ctap _ c a b => exact ⟨h.1, hS a h.2.1, hS b h.2.2⟩
      | child _ _ _ _ => trivial
      | cchild _ _ _ _ _ => trivial
  have hops := sf_realise_ok _ _ _ (sf_S_hKS cfg ctrl x z) cfg ctrl (sf_S_hct cfg ctrl _ _) _ hev
  unfold siteOps at ho
  refine ⟨?_, sf_expandAux_ok _ _ _ _ _ _ hops ?_ 0 o ho⟩
  · rcases AF16ra.sf_expandAux_mem _ _ _ _ ho with ⟨_, h⟩ | ⟨j, c, θ, X, Z, _, h⟩
    · exact h
    · unfold prodOps at h
      exact AF15.sf_lowKOps_childfree P cfg _ t c θ _ _ o h
  · intro i c θ X Z hmem o' ho'
    have hmono : ∀ (c : Option ℕ), (c = none ∨ c = ctrl) → AF16ra.ChSup x.qubits z.qubits X Z →
        sf_OKo (sf_S cfg c X Z) X.qubits Z.qubits cfg.mstar o' →
          sf_OKo (sf_S cfg ctrl x z) x.qubits z.qubits cfg.mstar o' := by
      intro c hc hch h
      have hS' : ∀ q, sf_S cfg c X Z q → sf_S cfg ctrl x z q := by
        intro q hq
        rcases hq with hq | hq | ⟨h1, h2⟩
        · rcases List.mem_append.1 hq with hq | hq <;> rcases hch with ⟨hX, hZ⟩ | ⟨hX, hZ⟩
          · exact hS q (Or.inl (hX q hq))
          · exact hS q (Or.inr (hX q hq))
          · exact hS q (Or.inr (hZ q hq))
          · exact hS q (Or.inl (hZ q hq))
        · rcases hc with rfl | rfl
          · simp at hq
          · exact Or.inr (Or.inl hq)
        · rcases hc with rfl | rfl
          · simp at h1
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
      rcases hch with ⟨hX, hZ⟩ | ⟨hX, hZ⟩
      · exact sf_OKo_mono _ _ _ _ _ _ _ hS' hX hZ o' h
      · exact sf_OKo_mono _ _ _ _ _ _ _ hS' hZ hX o' (lk_OKo_swap _ _ _ _ _ h)
    rcases hmem with ⟨rfl, h⟩ | ⟨c', rfl, h⟩
    · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl (stripEv rho ctrl phi x z false false) _ h).1 θ X Z rfl
      exact hmono none (Or.inl rfl) (hsup _ hl)
        (sf_prodOps_ok P hP t cfg none θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o' ho').2
    · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl (stripEv rho ctrl phi x z false false) _ h).2 c' θ X Z rfl
      have h2 := hsup _ hl
      exact hmono (some c') (Or.inr h2.1.symm) h2.2
        (sf_prodOps_ok P hP t cfg (some c') θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o' ho').2

theorem sf_N5c_siteOps_names_proof : sf_N5c_siteOps_names_Stmt := by
  intro P hP t cfg rho ctrl phi x z o ho
  obtain ⟨hc, h⟩ := lk_siteOps_ok P hP t cfg rho ctrl phi x z o ho
  obtain ⟨h1, h2⟩ := h hc
  cases o with
  | cnot c t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 c (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | tof a b t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 a (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 b (by simp [KOp.qubits])),
      (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | kick q θ => exact (sf_S_iff _ _ _ _ _).1 (h1 q (by simp [KOp.qubits]))
  | kreg Q s c => exact (h2 Q s c rfl).1
  | child θ X Z => simp [KOp.isChild] at hc
  | cchild c θ X Z => simp [KOp.isChild] at hc

theorem sf_N6_siteOps_proof : sf_N6_siteOps_Stmt := by
  intro P hP t p tc rho ctrl phi x z hw o ho Q s c e
  subst e
  obtain ⟨hc, h⟩ := lk_siteOps_ok P hP t (Form.b2u.config p tc) rho ctrl phi x z _ ho
  obtain ⟨⟨hnd, hside⟩, hm⟩ := (h hc).2 Q s c rfl
  obtain ⟨hx, hz⟩ := hw rfl
  have hm' : bigMstar ≤ Q.length := hm
  rcases hside with hs | hs
  · have := AF16ra.sf_len_le Q x.qubits hnd hs; simp only [Reg.width] at hx; omega
  · have := AF16ra.sf_len_le Q z.qubits hnd hs; simp only [Reg.width] at hz; omega

/-- All four `PeakNodes` fields. -/
theorem peakNodes : PeakNodes :=
  ⟨sf_N5c_usingOps_names_proof, sf_N5c_siteOps_names_proof, sf_N6_usingOps_proof, sf_N6_siteOps_proof⟩

end SF17
end Shor
