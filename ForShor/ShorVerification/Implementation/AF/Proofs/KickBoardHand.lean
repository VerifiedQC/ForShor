import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSkel

/-!
# The J5 kick board peaks: the walk nodes proved by hand (lane K, P-AF17p)

* `opsLow_LW`: a gadget fold whose ops name the live set (kicks: the live set and the carries) is a well-formed
  walk returning `L` and peaking at most `carries` above it (lane Q's `sf5_opsLow`, for both forms).
* `opsSupp_of_OKo`: the support condition from the stream facts (`sf_OKo`) of `siteOps` / `prodOps`.
* `site_proof : site_Stmt`.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_LW_mono sf_LWEq.toLW)

theorem lower_primOnly (W : ℕ) (ops : List Kick.KG) : (Kick.lower W ops).primOnly = true := by
  unfold Kick.lower
  apply AFP3.primOnly_sequence
  intro g hg
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
  cases o <;> simp [Kick.KG.low, LowGate.primOnly, AFP3.primOnly_CPhase]

/-- One gadget op on its support. -/
theorem lowPrim_LW (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (hd : _root_.Disjoint L (regQubitSet lay.car)) (o : KOp) (ho : sf_GadgetSupp p lay L o) :
    sf_LW m (lowPrim (.gadget p lay) o) L lay.car.width := by
  have hcw : regSize lay.car = lay.car.width := rfl
  cases o with
  | cnot c t =>
    refine sf_LW_mono (sf_C2_N4c m _ rfl L ?_).toLW (Nat.zero_le _)
    simp [lowPrim, LowGate.usedQubits, Finset.insert_subset_iff, ho.1, ho.2]
  | tof a b t =>
    refine sf_LW_mono (sf_C2_N4c m _ rfl L ?_).toLW (Nat.zero_le _)
    simp [lowPrim, LowGate.usedQubits, Finset.insert_subset_iff, ho.1, ho.2.1, ho.2.2]
  | kick q θ =>
    have h := sf_C2_N4b lay.car (sf_kickBody p lay q θ) L 0 hd
      (sf_C2_N4c m _ (lower_primOnly _ _) _ ho).toLW
    rw [hcw, Nat.add_zero] at h
    exact h
  | kreg Q s c =>
    have h := sf_C2_N4b lay.car (sf_kregBody p lay Q s c) L 0 hd
      (sf_C2_N4c m _ (lower_primOnly _ _) _ ho).toLW
    rw [hcw, Nat.add_zero] at h
    exact h
  | child θ X Z =>
    exact sf_LW_mono (sf_C2_N4c m LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
  | cchild c θ X Z =>
    exact sf_LW_mono (sf_C2_N4c m LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)

/-- **The gadget fold** on its support. -/
theorem opsLow_LW (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (hd : _root_.Disjoint L (regQubitSet lay.car)) :
    ∀ ops : List KOp, sf_OpsSupp p lay L ops → sf_LW m (opsLow (.gadget p lay) ops) L lay.car.width
  | [], _ => sf_LW_mono (sf_C2_N4c m LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
  | o :: os, h => by
    have h1 := lowPrim_LW m p lay L hd o (h o (by simp))
    have h2 := opsLow_LW m p lay L hd os (fun o' ho' => h o' (by simp [ho']))
    have := sf_C2_N4a h1 h2
    rw [max_self] at this
    exact this

theorem config_mstar (f : Form) (p : KParams) (t : ℕ) : (f.config p t).mstar = f.mstar p := by
  cases f <;> rfl

/-- The support condition from the stream facts. -/
theorem opsSupp_of_OKo (f : Form) (p : KParams) (lay : KLayout) (L : Finset ℕ) (ops : List KOp) (S : ℕ → Prop)
    (U V : List ℕ) (hf : f ≠ .b3) (hfit : LayoutFits f p lay) (hcat : regQubitSet lay.cat ⊆ L)
    (hSL : ∀ q, S q → q ∈ L) (hUV : ∀ q, q ∈ U ++ V → q ∈ L)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ sf_OKo S U V (f.mstar p) o)
    (hnoreg : f = .b2u → ∀ o ∈ ops, ∀ Q s c, o ≠ .kreg Q s c) :
    sf_OpsSupp p lay L ops := by
  intro o ho
  obtain ⟨hc, h⟩ := hops o ho
  obtain ⟨h1, h2⟩ := h hc
  obtain ⟨hW, -, hs⟩ := hfit
  have hsite : p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := by
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => have hs' : lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width := hs; exact ⟨by omega, hs'.2⟩
    | b2r k => have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs; exact ⟨by omega, by omega⟩
  have hcatL : ∀ y, y ∈ regQubitSet lay.cat → y ∈ L := fun y hy => hcat hy
  cases o with
  | cnot c t' => exact ⟨hSL _ (h1 c (by simp [KOp.qubits])), hSL _ (h1 t' (by simp [KOp.qubits]))⟩
  | tof a b t' =>
    exact ⟨hSL _ (h1 a (by simp [KOp.qubits])), hSL _ (h1 b (by simp [KOp.qubits])),
      hSL _ (h1 t' (by simp [KOp.qubits]))⟩
  | kick q θ =>
    have hq := hSL q (h1 q (by simp [KOp.qubits]))
    have := sf_N2b_site p lay q θ hW hsite.1 hsite.2
    rw [sf_lowKick_gadget] at this
    show (sf_kickBody p lay q θ).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, Finset.mem_singleton] at hy' ⊢
    rcases hy' with ((h | h) | h)
    · subst h; exact Or.inl hq
    · exact Or.inl (hcatL y h)
    · exact Or.inr h
  | kreg Q s c =>
    obtain ⟨⟨hnd, hside⟩, hm⟩ := h2 Q s c rfl
    have hcat' : p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width := by
      cases f with
      | b3 => exact absurd rfl hf
      | b2u => exact absurd rfl (hnoreg rfl _ ho Q s c)
      | b2r k => have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs; exact ⟨hs'.1.ge, hs'.2⟩
    have hpos := sf_mstar_pos p f
    have := sf_N2b_reg p lay Q s c hW hcat'.1 hcat'.2 (by omega)
    rw [sf_lowKreg_gadget] at this
    show (sf_kregBody p lay Q s c).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, List.mem_toFinset] at hy' ⊢
    rcases hy' with (h | h) | h
    · rcases hside with hU | hV
      · exact Or.inl (hUV y (List.mem_append_left _ (hU y h)))
      · exact Or.inl (hUV y (List.mem_append_right _ (hV y h)))
    · exact Or.inl (hcatL y h)
    · exact Or.inr h
  | child θ X Z => trivial
  | cchild c θ X Z => trivial

theorem real_gadget (k : KRun) (f : Form) (hf : f ≠ .b3) (hmode : k.mode = .gadget) :
    k.real f = .gadget k.p k.lay := by
  cases f with
  | b3 => exact absurd rfl hf
  | b2u => simp [KRun.real, hmode]
  | b2r j => simp [KRun.real, hmode]

/-- **site.** -/
theorem site_proof : site_Stmt := by
  intro P hP t Lw k s f hσ hmode hf hfit hhost ctrl phi x z L hx hz hc hcat hcar hB
  set tc := if ctrl.isSome then k.lay.t else k.lay.tIdle with htc
  have hg : siteS P t Lw k 1 s ctrl phi x z = opsLow (.gadget k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    unfold siteS
    rw [hσ]
    simp only [siteK, real_gadget k f hf hmode, KRun.tWindow, hhost, Bool.false_and, Bool.false_eq_true, ite_false, ite_self]
    rfl
  rw [hg]
  apply opsLow_LW _ _ _ _ hcar
  refine opsSupp_of_OKo f k.p k.lay L _ (sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
  · intro q hq
    rcases hq with hq | hq | ⟨h1, h2⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact hx (List.mem_toFinset.2 hq)
      · exact hz (List.mem_toFinset.2 hq)
    · exact (hc q hq).1
    · obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 h1
      rw [h2, sf_cfg_t, htc, ite_eq_left h1]
      exact (hc c hcs).2
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hx (List.mem_toFinset.2 hq)
    · exact hz (List.mem_toFinset.2 hq)
  · intro o ho
    obtain ⟨h1, h2⟩ := lk_siteOps_ok P hP t (f.config k.p tc) 1 ctrl phi x z o ho
    rw [config_mstar] at h2
    exact ⟨h1, h2⟩
  · intro hb o ho Q sg c
    subst hb
    exact peakNodes.siteNoKreg P hP t k.p tc 1 ctrl phi x z hB o ho Q sg c

end Shor.AF.SF17p
