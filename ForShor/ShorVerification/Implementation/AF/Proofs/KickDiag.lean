import ForShor.ShorVerification.Submission.ShaveKickCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBridge
import ForShor.ShorVerification.Implementation.AF.Proofs.Sites
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.CmpLtNW

/-!
# The restated kick interface (package P-AF16ra, promoted; `sf_runs/P-AF16ra/run1`, 5/5)

Run on `wb-frozen-DL13`; sf-judge and both reference judges rated it faithful. The run's declarations are kept, in
namespace `Shor.AF16ra` (the run used `Shor`). The reference names are at the end:
* `AF.prod_diag` (`thm:diag`): `KickLower.ProdDiagStmt qs`, the lowered product diagonal on `catState`;
* `AF.prod_approx` (`thm:prod`): `KickLower.ProdApproxStmt qs`, the norm form (AF-B2u below its threshold);
* `AF.site_run` (`thm:siteRun`): `KickLower.SiteRunStmt`, macro sites and unsigned products at bit level;
* `AF.site_diag` (`thm:siteDiag`): `KickLower.SiteDiagStmt qs`;
* `AF.scratch_host` (`thm:host`): `KickCert.ScratchHostStmt`, the J5 transient's host (scratch[0]) is clean.
No `sorry`.
-/

namespace Shor
namespace AF16ra

open AF AF.KickForm AF.KickLower







theorem sf_norm_sum (qs : QSemantics) [RegEncoding qs.Basis] (g : Reg) (b : qs.Basis) (n : ℕ)
    (hn : n ≤ g.width) (c : ℕ → ℂ) (hc : ∑ k ∈ Finset.range (2 ^ n), ‖c k‖ ^ 2 = 1) :
    ‖∑ k ∈ Finset.range (2 ^ n), c k • qs.ket (RegEncoding.writeNat g k b)‖ = 1 := by
  have hlt : ∀ k, k < 2 ^ n → k < ASize g := by
    intro k hk
    refine lt_of_lt_of_le hk ?_
    unfold ASize regSize
    exact Nat.pow_le_pow_right (by norm_num) hn
  let v : Fin (2 ^ n) → qs.State := fun k => qs.ket (RegEncoding.writeNat g k.1 b)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i => ket_norm_one qs _, fun i j hij => ?_⟩
    apply ket_inner_ne
    intro h
    apply hij
    have := congrArg (RegEncoding.toNat g) h
    rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (hlt i.1 i.2),
      RegEncoding.toNat_writeNat_of_lt _ _ _ (hlt j.1 j.2)] at this
    exact Fin.ext this
  have hs : ∑ k ∈ Finset.range (2 ^ n), c k • qs.ket (RegEncoding.writeNat g k b)
      = ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), c i.1 • v i := by
    rw [Finset.sum_range (fun k => c k • qs.ket (RegEncoding.writeNat g k b))]
  rw [hs]
  have hin := hv.inner_sum (fun i : Fin (2 ^ n) => c i.1) (fun i => c i.1) Finset.univ
  have hsq : ‖∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), c i.1 • v i‖ ^ 2 = 1 := by
    have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), c i.1 • v i)
    rw [h1, hin]
    have : ∀ i : Fin (2 ^ n), (starRingEnd ℂ) (c i.1) * c i.1 = ((‖c i.1‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [Complex.conj_mul']
      push_cast; ring
    simp_rw [this]
    rw [← Complex.ofReal_sum]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [← Finset.sum_range (fun k => ‖c k‖ ^ 2)]
    exact hc
  have h0 : 0 ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin (2 ^ n))), c i.1 • v i‖ := norm_nonneg _
  nlinarith

theorem sf_normOne (qs : QSemantics) [RegEncoding qs.Basis] (f : Form) (p : KParams) (lay : KLayout)
    (b : qs.Basis) (hfit : LayoutFits f p lay) : ‖catState qs f p lay b‖ = 1 := by
  obtain ⟨h4, hd, hf⟩ := hfit
  have key : ∀ (n W : ℕ), ∑ k ∈ Finset.range (2 ^ n),
      ‖(((Real.sqrt (2 ^ n))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ))‖ ^ 2 = 1 := by
    intro n W
    have : ∀ k : ℕ, ‖(((Real.sqrt (2 ^ n))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ))‖ ^ 2
        = ((2 : ℝ) ^ n)⁻¹ := by
      intro k
      have he : (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W : ℂ)
          = ((-2 * Real.pi * k / 2 ^ W : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (by positivity)]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  cases f with
  | b2r r =>
    obtain ⟨hw, -⟩ := hf
    exact sf_norm_sum qs lay.cat b p.W (le_of_eq hw.symm) _ (key p.W p.W)
  | b2u =>
    obtain ⟨hw, -⟩ := hf
    exact sf_norm_sum qs lay.cat b lay.cat.width le_rfl _ (key lay.cat.width p.W)
  | b3 => exact ket_norm_one qs b





theorem sf_expDist (a b : Angle) :
    ‖Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) - Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I)‖
      ≤ Real.pi * ((circDist a b : ℚ) : ℝ) := by
  set k : ℤ := ⌊(a - b) / 2 + 1 / 2⌋ with hk
  have hd : ((circDist a b : ℚ) : ℝ) = |(((a : ℝ) - b) - 2 * k)| := by
    unfold circDist
    push_cast
    rfl
  have key : Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (((((a : ℝ) - b) - 2 * k) * Real.pi : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    have : ((Angle.toReal a : ℝ) : ℂ) * Complex.I =
        ((Angle.toReal b : ℝ) : ℂ) * Complex.I + Complex.I * (((((a : ℝ) - b) - 2 * k) * Real.pi : ℝ) : ℂ)
        + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [Angle.toReal]; push_cast; ring
    rw [this, Complex.exp_add]
    have h2 : Complex.exp ((k : ℤ) * (2 * Real.pi * Complex.I)) = 1 := Complex.exp_int_mul_two_pi_mul_I _
    rw [h2]; ring_nf
  rw [key]
  have h1 : ‖Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
  calc _ = ‖Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I)‖ *
        ‖Complex.exp (Complex.I * (((((a : ℝ) - b) - 2 * k) * Real.pi : ℝ) : ℂ)) - 1‖ := by
        rw [← norm_mul]; congr 1; ring
    _ = ‖Complex.exp (Complex.I * (((((a : ℝ) - b) - 2 * k) * Real.pi : ℝ) : ℂ)) - 1‖ := by rw [h1, one_mul]
    _ ≤ ‖((((a : ℝ) - b) - 2 * k) * Real.pi : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
        rw [hd, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]; ring



def ChSup (A B : List ℕ) (X Z : Reg) : Prop :=
  ((∀ q ∈ X.qubits, q ∈ A) ∧ (∀ q ∈ Z.qubits, q ∈ B)) ∨ ((∀ q ∈ X.qubits, q ∈ B) ∧ (∀ q ∈ Z.qubits, q ∈ A))

def OpSup (A B : List ℕ) (ctrl : Option ℕ) : Op → Prop
  | .cnot c q => (c ∈ A ∨ c ∈ B) ∧ (q ∈ A ∨ q ∈ B)
  | .tof a b q => (a ∈ A ∨ a ∈ B) ∧ (b ∈ A ∨ b ∈ B) ∧ (q ∈ A ∨ q ∈ B)
  | .tap _ a b => (a ∈ A ∨ a ∈ B) ∧ (b ∈ A ∨ b ∈ B)
  | .ctap _ c a b => ctrl = some c ∧ (a ∈ A ∨ a ∈ B) ∧ (b ∈ A ∨ b ∈ B)
  | .child _ _ X Z => ChSup A B X Z
  | .cchild _ c _ X Z => ctrl = some c ∧ ChSup A B X Z

def EvSup (A B : List ℕ) (ctrl : Option ℕ) : Ev → Prop
  | .op o => OpSup A B ctrl o
  | .blk b regs => (b ∈ A ∨ b ∈ B) ∧
      ∀ R ∈ regs, R.1.Nodup ∧ ((∀ q ∈ R.1, q ∈ A) ∨ (∀ q ∈ R.1, q ∈ B))
  | .fl => True

theorem sf_evSup_callChild (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ e ∈ callChildK l ctrl a X Z sx sz, EvSup X.qubits Z.qubits ctrl e := by
  have lq : ∀ R : Reg, 1 ≤ R.width → lastQ R ∈ R.qubits := fun R h => by
    unfold lastQ; exact AFP3.qAt_mem _ _ (by have := Nat.sub_lt h Nat.one_pos; simpa [Reg.width] using this)
  have tk : ∀ (R : Reg) (n : ℕ), (R.qubits.take n).Nodup ∧ ∀ q ∈ R.qubits.take n, q ∈ R.qubits :=
    fun R n => ⟨R.nodup.sublist (List.take_sublist _ _), fun q hq => List.mem_of_mem_take hq⟩
  intro e he
  unfold callChildK at he
  by_cases hw : X.width = 0 ∨ Z.width = 0
  · simp [hw] at he
  · have hX : 1 ≤ X.width := by omega
    have hZ : 1 ≤ Z.width := by omega
    simp only [hw, ↓reduceIte, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · split_ifs at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨Or.inl (lq X hX), by
            intro R hR; simp only [List.mem_singleton] at hR; subst hR
            exact ⟨(tk Z _).1, Or.inr (tk Z _).2⟩⟩
        · exact ⟨Or.inr (lq Z hZ), by
            intro R hR; simp only [List.mem_singleton] at hR; subst hR
            exact ⟨(tk X _).1, Or.inl (tk X _).2⟩⟩
      · simp only [List.mem_singleton] at he; subst he
        exact ⟨Or.inl (lq X hX), by
          intro R hR; simp only [List.mem_singleton] at hR; subst hR
          exact ⟨Z.nodup, Or.inr fun _ h => h⟩⟩
      · simp only [List.mem_singleton] at he; subst he
        exact ⟨Or.inr (lq Z hZ), by
          intro R hR; simp only [List.mem_singleton] at hR; subst hR
          exact ⟨X.nodup, Or.inl fun _ h => h⟩⟩
      · simp at he
    · subst he; trivial
    · subst he
      cases ctrl
      · exact Or.inl ⟨fun _ h => h, fun _ h => h⟩
      · exact ⟨rfl, Or.inl ⟨fun _ h => h, fun _ h => h⟩⟩

theorem sf_evSup_leaf (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ e ∈ leafK a X Z sx sz, EvSup X.qubits Z.qubits ctrl e := by
  intro e he
  simp only [leafK, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
  rcases he with ⟨i, hi, rfl⟩ | rfl
  · refine ⟨Or.inl (AFP3.qAt_mem _ _ (by simpa [Reg.width] using hi)), ?_⟩
    intro R hR; simp only [List.mem_singleton] at hR; subst hR
    exact ⟨Z.nodup, Or.inr fun _ h => h⟩
  · trivial

def KeyOK (A B : List ℕ) (Q : List ℕ) : Prop :=
  Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ A) ∨ (∀ q ∈ Q, q ∈ B))

def OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (o : KOp) : Prop :=
  (∀ q ∈ o.qubits, q ∈ A ∨ q ∈ B ∨ ctrl = some q ∨ q = cfg.t) ∧
  (∀ Q sg c, o = KOp.kreg Q sg c → cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ A) ∨ (∀ q ∈ Q, q ∈ B)))

theorem sf_kreg'_OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (Q : List ℕ) (s : Bool) (coef : ℚ)
    (hQ : KeyOK A B Q) : ∀ o ∈ kreg' cfg Q s coef, OQ A B ctrl cfg o := by
  intro o ho
  unfold kreg' at ho
  split_ifs at ho with hm
  · simp only [List.mem_singleton] at ho; subst ho
    refine ⟨fun q hq => ?_, fun Q' sg c h => ?_⟩
    · simp only [KOp.qubits] at hq
      rcases hQ.2.2 with h | h
      · exact Or.inl (h q hq)
      · exact Or.inr (Or.inl (h q hq))
    · simp only [KOp.kreg.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨hm, hQ⟩
  · simp only [List.mem_map] at ho
    obtain ⟨qw, hqw, rfl⟩ := ho
    refine ⟨fun q hq => ?_, fun Q' sg c h => by cases h⟩
    simp only [KOp.qubits, List.mem_singleton] at hq; subst hq
    have : qw.1 ∈ Q := (List.of_mem_zip hqw).1
    rcases hQ.2.2 with h | h
    · exact Or.inl (h _ this)
    · exact Or.inr (Or.inl (h _ this))

theorem sf_fan_OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (b : ℕ)
    (hb : b ∈ A ∨ b ∈ B ∨ ctrl = some b ∨ b = cfg.t) (Q : List ℕ) (hQ : KeyOK A B Q) :
    ∀ o ∈ Q.map (KOp.cnot b), OQ A B ctrl cfg o := by
  intro o ho
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ho
  refine ⟨fun q' hq' => ?_, fun _ _ _ h => by cases h⟩
  simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact hb
  · rcases hQ.2.2 with h | h
    · exact Or.inl (h _ hq)
    · exact Or.inr (Or.inl (h _ hq))

theorem sf_addAcc_key (A B : List ℕ) (d : List Part) (Q : List ℕ) (sg : Bool) (c : ℚ)
    (hd : ∀ e ∈ d, KeyOK A B e.1) (hQ : KeyOK A B Q) : ∀ e ∈ addAcc d Q sg c, KeyOK A B e.1 := by
  intro e he
  rcases AF11.SFB.sf_addAcc_mem d Q sg c e he with ⟨e0, he0, h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; exact hd e0 he0
  · rw [h1]; exact hQ

theorem sf_foldAcc_key' (A B : List ℕ) (g : Part → ℚ) : ∀ (regs acc : List Part),
    (∀ R ∈ regs, KeyOK A B R.1) → (∀ d ∈ acc, KeyOK A B d.1) →
    ∀ e ∈ regs.foldl (fun d R => addAcc d R.1 R.2.1 (g R)) acc, KeyOK A B e.1 := by
  intro regs
  induction regs with
  | nil => intro acc _ h; simpa using h
  | cons R regs ih =>
    intro acc hr ha
    simp only [List.foldl_cons]
    exact ih _ (fun R' h => hr R' (List.mem_cons_of_mem _ h))
      (sf_addAcc_key A B acc R.1 R.2.1 (g R) ha (hr R List.mem_cons_self))

theorem sf_ublock_OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (b : ℕ)
    (hb : b ∈ A ∨ b ∈ B ∨ ctrl = some b ∨ b = cfg.t) (regs acc : List Part)
    (hr : ∀ R ∈ regs, KeyOK A B R.1) (ha : ∀ d ∈ acc, KeyOK A B d.1) :
    (∀ o ∈ (ublock cfg b regs acc).1, OQ A B ctrl cfg o) ∧ (∀ d ∈ (ublock cfg b regs acc).2, KeyOK A B d.1) := by
  constructor
  · rw [AF11.SFB.sf_ublock_ops]
    intro o ho
    simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at ho
    rcases ho with ⟨R, hR, ho⟩ | rfl
    · rcases ho with (ho | ho) | ho
      · exact sf_fan_OQ A B ctrl cfg b hb _ (hr R hR) o ho
      · exact sf_kreg'_OQ A B ctrl cfg _ _ _ (hr R hR) o ho
      · exact sf_fan_OQ A B ctrl cfg b hb _ (hr R hR) o ho
    · exact ⟨fun q hq => by simp only [KOp.qubits, List.mem_singleton] at hq; subst hq; exact hb,
        fun _ _ _ h => by cases h⟩
  · rw [AF11.SFB.sf_ublock_acc]
    exact sf_foldAcc_key' A B _ regs acc hr ha

theorem sf_block_OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (b : ℕ)
    (hb : b ∈ A ∨ b ∈ B) (regs : List Part) (Ac : Acc)
    (hr : ∀ R ∈ regs, R.1.Nodup ∧ ((∀ q ∈ R.1, q ∈ A) ∨ (∀ q ∈ R.1, q ∈ B)))
    (ha : ∀ d ∈ Ac.acc, KeyOK A B d.1) (hc : ∀ d ∈ Ac.cacc, KeyOK A B d.1) :
    (∀ o ∈ (block cfg ctrl b regs Ac).1, OQ A B ctrl cfg o) ∧
    (∀ d ∈ (block cfg ctrl b regs Ac).2.acc, KeyOK A B d.1) ∧
    (∀ d ∈ (block cfg ctrl b regs Ac).2.cacc, KeyOK A B d.1) := by
  have hf : ∀ R ∈ regs.filter (·.1 ≠ []), KeyOK A B R.1 := by
    intro R hR
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hR
    exact ⟨(hr R h1).1, by simpa using h2, (hr R h1).2⟩
  by_cases hem : (regs.filter (·.1 ≠ [])).isEmpty = true
  · rw [AF11.SFB.sf_block_empty cfg ctrl b regs Ac hem]
    exact ⟨fun o ho => (List.not_mem_nil ho).elim, ha, hc⟩
  · rcases ctrl with _ | c
    · rw [AF11.SFB.sf_block_none cfg b regs Ac hem]
      have := sf_ublock_OQ A B none cfg b (hb.imp id Or.inl) _ Ac.acc hf ha
      exact ⟨this.1, this.2, hc⟩
    · by_cases hand : cfg.ctlAnd = true
      · rw [AF11.SFB.sf_block_and cfg c b regs Ac hem hand]
        have := sf_ublock_OQ A B (some c) cfg cfg.t (Or.inr (Or.inr (Or.inr rfl))) _ Ac.acc hf ha
        refine ⟨?_, this.2, hc⟩
        intro o ho
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with (rfl | ho) | rfl
        · exact ⟨fun q hq => by
            simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact hb.imp id Or.inl
            · exact Or.inr (Or.inr (Or.inr rfl)), fun _ _ _ h => by cases h⟩
        · exact this.1 o ho
        · exact ⟨fun q hq => by
            simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact hb.imp id Or.inl
            · exact Or.inr (Or.inr (Or.inr rfl)), fun _ _ _ h => by cases h⟩
      · rw [AF11.SFB.sf_block_cnot cfg c b regs Ac hem hand]
        have hf1 : ∀ R ∈ (regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, R.2.2 / 2), KeyOK A B R.1 := by
          intro R hR; obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR; exact hf R' hR'
        have hf2 : ∀ R ∈ (regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, -R.2.2 / 2), KeyOK A B R.1 := by
          intro R hR; obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR; exact hf R' hR'
        have hb' : b ∈ A ∨ b ∈ B ∨ some c = some b ∨ b = cfg.t := hb.imp id Or.inl
        have u1 := sf_ublock_OQ A B (some c) cfg b hb' _ Ac.acc hf1 ha
        have u2 := sf_ublock_OQ A B (some c) cfg b hb' _ _ hf2 u1.2
        have hcn : OQ A B (some c) cfg (KOp.cnot c b) := ⟨fun q hq => by
            simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact hb.imp id Or.inl, fun _ _ _ h => by cases h⟩
        refine ⟨?_, u2.2, ?_⟩
        · intro o ho
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ((ho | rfl) | ho) | rfl
          · exact u1.1 o ho
          · exact hcn
          · exact u2.1 o ho
          · exact hcn
        · exact sf_foldAcc_key' A B _ _ _ hf hc

theorem sf_flush_OQ (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (Ac : Acc)
    (ha : ∀ d ∈ Ac.acc, KeyOK A B d.1) (hc : ∀ d ∈ Ac.cacc, KeyOK A B d.1) :
    ∀ o ∈ flush cfg ctrl Ac, OQ A B ctrl cfg o := by
  have hk : ∀ acc : List Part, (∀ d ∈ acc, KeyOK A B d.1) →
      ∀ o ∈ acc.flatMap (fun R => kreg' cfg R.1 R.2.1 R.2.2), OQ A B ctrl cfg o := by
    intro acc h o ho
    obtain ⟨R, hR, ho⟩ := List.mem_flatMap.1 ho
    exact sf_kreg'_OQ A B ctrl cfg _ _ _ (h R hR) o ho
  obtain ⟨acc, cacc⟩ := Ac
  simp only at ha hc
  unfold flush
  intro o ho
  rcases ctrl with _ | c <;> rcases cacc with _ | ⟨d, ds⟩ <;> simp only [] at ho
  · exact hk _ ha o ho
  · exact hk _ ha o ho
  · exact hk _ ha o ho
  · rcases List.mem_append.1 ho with ho | ho
    · exact (sf_ublock_OQ A B (some c) cfg c (Or.inr (Or.inr (Or.inl rfl))) _ _ hc ha).1 o ho
    · have := (sf_ublock_OQ A B (some c) cfg c (Or.inr (Or.inr (Or.inl rfl))) _ _ hc ha).2
      exact hk _ this o ho

theorem sf_step_OQ (cfg : Cfg) (ctrl : Option ℕ) (A B : List ℕ) (Ac : Acc) (e : Ev) (he : EvSup A B ctrl e)
    (ha : ∀ d ∈ Ac.acc, KeyOK A B d.1) (hc : ∀ d ∈ Ac.cacc, KeyOK A B d.1) :
    (∀ o ∈ (AF11.SFB.sf_realiseStep cfg ctrl ([], Ac) e).1, OQ A B ctrl cfg o) ∧
    (∀ d ∈ (AF11.SFB.sf_realiseStep cfg ctrl ([], Ac) e).2.acc, KeyOK A B d.1) ∧
    (∀ d ∈ (AF11.SFB.sf_realiseStep cfg ctrl ([], Ac) e).2.cacc, KeyOK A B d.1) := by
  have inAB : ∀ q, (q ∈ A ∨ q ∈ B) → (q ∈ A ∨ q ∈ B ∨ ctrl = some q ∨ q = cfg.t) :=
    fun q h => h.imp id Or.inl
  have noK : ∀ (o : KOp), (∀ q ∈ o.qubits, q ∈ A ∨ q ∈ B ∨ ctrl = some q ∨ q = cfg.t) →
      (∀ Q sg c, o ≠ KOp.kreg Q sg c) → OQ A B ctrl cfg o := fun o h1 h2 => ⟨h1, fun Q sg c h => absurd h (h2 Q sg c)⟩
  cases e with
  | fl =>
    simp only [AF11.SFB.sf_realiseStep, List.nil_append]
    exact ⟨sf_flush_OQ A B ctrl cfg Ac ha hc, by simp, by simp⟩
  | blk b regs =>
    simp only [AF11.SFB.sf_realiseStep, List.nil_append]
    exact sf_block_OQ A B ctrl cfg b he.1 regs Ac he.2 ha hc
  | op o =>
    refine ⟨?_, ha, hc⟩
    cases o with
    | cnot c q =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine noK _ ?_ (fun _ _ _ h => by cases h)
      intro x hx
      simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact inAB _ he.1
      · exact inAB _ he.2
    | tof a b q =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine noK _ ?_ (fun _ _ _ h => by cases h)
      intro x hx
      simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact inAB _ he.1
      · exact inAB _ he.2.1
      · exact inAB _ he.2.2
    | tap θ a b =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      refine noK _ ?_ (by rcases ho with rfl | rfl | rfl | rfl | rfl <;> intro _ _ _ h <;> cases h)
      intro x hx
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        (try rcases hx with rfl | rfl) <;> first | exact inAB _ he.1 | exact inAB _ he.2
    | ctap θ c a b =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      obtain ⟨hcc, ha', hb'⟩ := he
      refine noK _ ?_ (by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro _ _ _ h <;> cases h)
      intro x hx
      have key : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = cfg.t) → (x ∈ A ∨ x ∈ B ∨ ctrl = some x ∨ x = cfg.t) := by
        intro x hx
        rcases hx with h | h | h | h
        · rw [h]; exact inAB _ ha'
        · rw [h]; exact inAB _ hb'
        · exact Or.inr (Or.inr (Or.inl (by rw [h]; exact hcc)))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        exact key x (by tauto)
    | child l θ X Z =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine noK _ ?_ (fun _ _ _ h => by cases h)
      intro x hx
      simp only [KOp.qubits, List.mem_append] at hx
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hx with hx | hx
        · exact inAB _ (Or.inl (h1 x hx))
        · exact inAB _ (Or.inr (h2 x hx))
      · rcases hx with hx | hx
        · exact inAB _ (Or.inr (h1 x hx))
        · exact inAB _ (Or.inl (h2 x hx))
    | cchild l c θ X Z =>
      simp only [AF11.SFB.sf_realiseStep, List.nil_append]
      intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine noK _ ?_ (fun _ _ _ h => by cases h)
      intro x hx
      simp only [KOp.qubits, List.mem_cons, List.mem_append] at hx
      obtain ⟨hcc, hch⟩ := he
      rcases hx with rfl | hx | hx
      · exact Or.inr (Or.inr (Or.inl hcc))
      · rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact inAB _ (Or.inl (h1 x hx))
        · exact inAB _ (Or.inr (h1 x hx))
      · rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact inAB _ (Or.inr (h2 x hx))
        · exact inAB _ (Or.inl (h2 x hx))

theorem sf_realiseSup (cfg : Cfg) (ctrl : Option ℕ) (A B : List ℕ) (evs : List Ev)
    (hev : ∀ e ∈ evs, EvSup A B ctrl e) :
    ∀ o ∈ realise cfg ctrl evs,
      (∀ q ∈ o.qubits, q ∈ A ∨ q ∈ B ∨ ctrl = some q ∨ q = cfg.t) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ A) ∨ (∀ q ∈ Q, q ∈ B))) := by
  have key : ∀ (evs : List Ev), (∀ e ∈ evs, EvSup A B ctrl e) → ∀ st : List KOp × Acc,
      (∀ o ∈ st.1, OQ A B ctrl cfg o) → (∀ d ∈ st.2.acc, KeyOK A B d.1) → (∀ d ∈ st.2.cacc, KeyOK A B d.1) →
      (∀ o ∈ (AF11.SFB.sf_realiseFrom cfg ctrl evs st).1, OQ A B ctrl cfg o) := by
    intro evs
    induction evs with
    | nil => intro _ st h _ _; exact h
    | cons e es ih =>
      intro hev st h1 h2 h3
      have hstep : AF11.SFB.sf_realiseFrom cfg ctrl (e :: es) st =
          AF11.SFB.sf_realiseFrom cfg ctrl es (AF11.SFB.sf_realiseStep cfg ctrl st e) := rfl
      rw [hstep]
      have he := hev e List.mem_cons_self
      obtain ⟨ops0, Ac⟩ := st
      rw [AF11.SFB.sf_realiseStep_ops]
      simp only at h1 h2 h3 ⊢
      apply ih (fun e' h => hev e' (List.mem_cons_of_mem _ h))
      · intro o ho
        rcases List.mem_append.1 ho with ho | ho
        · exact h1 o ho
        · exact (sf_step_OQ cfg ctrl A B Ac e he h2 h3).1 o ho
      · exact (sf_step_OQ cfg ctrl A B Ac e he h2 h3).2.1
      · exact (sf_step_OQ cfg ctrl A B Ac e he h2 h3).2.2
  intro o ho
  have := key evs hev ([], {}) (by simp) (by simp) (by simp)
  rw [AF11.SFB.sf_realise_eq] at ho
  exact this o ho

theorem sf_opok_sup (xs zs : Reg) (ctrl : Option ℕ) (o : Op) (h : AFP3.OpOK xs zs ctrl o) :
    OpSup xs.qubits zs.qubits ctrl o := by
  cases o with
  | cnot c q => exact ⟨List.mem_append.1 h.1, List.mem_append.1 h.2⟩
  | tof a b q => exact ⟨List.mem_append.1 h.1, List.mem_append.1 h.2.1, List.mem_append.1 h.2.2⟩
  | tap θ a b => exact ⟨List.mem_append.1 h.1, List.mem_append.1 h.2⟩
  | ctap θ c a b => exact ⟨h.1, List.mem_append.1 h.2.1, List.mem_append.1 h.2.2⟩
  | child l θ X Z => exact Or.inl ⟨h.1, h.2.1⟩
  | cchild l c θ X Z => exact ⟨h.1, Or.inl ⟨h.2.1, h.2.2.1⟩⟩

theorem sf_regsOf_sup (S : Reg) (spec : Spec) (h : AFP3.SpecOK S spec) :
    ∀ R ∈ regsOf spec, R.1.Nodup ∧ ∀ q ∈ R.1, q ∈ S.qubits := by
  intro R hR
  cases spec with
  | reg X s =>
    simp only [regsOf, List.mem_singleton] at hR; subst hR
    exact ⟨X.nodup, h.1⟩
  | row r L f =>
    simp only [regsOf, List.mem_filterMap, List.mem_range] at hR
    obtain ⟨j, hj, hj2⟩ := hR
    split_ifs at hj2
    simp only [Option.some.injEq] at hj2
    subst hj2
    refine ⟨(L.getD j Reg.empty).nodup, fun q hq => h.2.2.2 q ?_⟩
    have hjL : j < L.length := by rw [h.1]; exact hj
    rw [List.getD_eq_getElem _ _ hjL] at hq
    exact List.mem_flatMap.2 ⟨L[j], List.getElem_mem hjL, hq⟩

theorem sf_depart_sup (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : AFP3.SideOK (xs.qubits ++ zs.qubits) sp)
    (P : List (List ℕ × Bool × ℤ))
    (hP : ∀ R ∈ P, R.1.Nodup ∧ ((∀ q ∈ R.1, q ∈ xs.qubits) ∨ (∀ q ∈ R.1, q ∈ zs.qubits))) (a : Angle) :
    ∀ e ∈ departWith Ev.op sp (blocksAgainst P a), EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  rcases AF11.SFB.sf_depart_mem sp P a e he with ⟨ad, had, o, rfl, hm⟩ | ⟨b, γ, rfl, hb⟩
  · obtain ⟨hl, _, hA, hB⟩ := hsp.adders ad had
    rcases hm with hm | hm
    · exact sf_opok_sup xs zs ctrl o (AFP3.majHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o hm)
    · exact sf_opok_sup xs zs ctrl o (AFP3.umaHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o hm)
  · refine ⟨?_, ?_⟩
    · rcases hb with ⟨x, hx, rfl⟩ | ⟨ad, had, rfl⟩
      · exact List.mem_append.1 (hsp.static x hx)
      · obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
        exact List.mem_append.1 (hA _ (AFP3.qAt_mem _ _ (by omega)))
    · intro R hR
      obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
      exact hP R0 hR0

theorem sf_ret_sup (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : AFP3.SideOK (xs.qubits ++ zs.qubits) sp) :
    ∀ e ∈ (retOps sp).map Ev.op, EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
  exact sf_opok_sup xs zs ctrl o (AFP3.retOps_ok xs zs ctrl sp hsp o ho)

theorem ChSup.mono {A B A' B' : List ℕ} {X Z : Reg} (h : ChSup A B X Z)
    (hAB : ((∀ q ∈ A, q ∈ A') ∧ (∀ q ∈ B, q ∈ B')) ∨ ((∀ q ∈ A, q ∈ B') ∧ (∀ q ∈ B, q ∈ A'))) :
    ChSup A' B' X Z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hAB with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨fun q hq => a q (h1 q hq), fun q hq => b q (h2 q hq)⟩
  · exact Or.inr ⟨fun q hq => a q (h1 q hq), fun q hq => b q (h2 q hq)⟩
  · exact Or.inr ⟨fun q hq => b q (h1 q hq), fun q hq => a q (h2 q hq)⟩
  · exact Or.inl ⟨fun q hq => b q (h1 q hq), fun q hq => a q (h2 q hq)⟩

theorem ChSup.swap {A B : List ℕ} {X Z : Reg} (h : ChSup A B X Z) : ChSup A B Z X := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem ChSup.sub {A B : List ℕ} {X Z X' : Reg} (h : ChSup A B X Z) (hs : ∀ q ∈ X'.qubits, q ∈ X.qubits) :
    ChSup A B X' Z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun q hq => h1 q (hs q hq), h2⟩
  · exact Or.inr ⟨fun q hq => h1 q (hs q hq), h2⟩

theorem EvSup.mono {A B A' B' : List ℕ} {ctrl : Option ℕ} {e : Ev} (h : EvSup A B ctrl e)
    (hAB : ((∀ q ∈ A, q ∈ A') ∧ (∀ q ∈ B, q ∈ B')) ∨ ((∀ q ∈ A, q ∈ B') ∧ (∀ q ∈ B, q ∈ A'))) :
    EvSup A' B' ctrl e := by
  have hm : ∀ q, (q ∈ A ∨ q ∈ B) → (q ∈ A' ∨ q ∈ B') := by
    intro q hq
    rcases hAB with ⟨a, b⟩ | ⟨a, b⟩
    · rcases hq with h | h
      · exact Or.inl (a q h)
      · exact Or.inr (b q h)
    · rcases hq with h | h
      · exact Or.inr (a q h)
      · exact Or.inl (b q h)
  cases e with
  | fl => trivial
  | blk b regs =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨hm b h1, fun R hR => ⟨(h2 R hR).1, ?_⟩⟩
    rcases (h2 R hR).2 with h | h <;> rcases hAB with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl fun q hq => a q (h q hq)
    · exact Or.inr fun q hq => a q (h q hq)
    · exact Or.inr fun q hq => b q (h q hq)
    · exact Or.inl fun q hq => b q (h q hq)
  | op o =>
    cases o with
    | cnot c q => exact ⟨hm _ h.1, hm _ h.2⟩
    | tof a b q => exact ⟨hm _ h.1, hm _ h.2.1, hm _ h.2.2⟩
    | tap θ a b => exact ⟨hm _ h.1, hm _ h.2⟩
    | ctap θ c a b => exact ⟨h.1, hm _ h.2.1, hm _ h.2.2⟩
    | child l θ X Z => exact ChSup.mono h hAB
    | cchild l c θ X Z => exact ⟨h.1, ChSup.mono h.2 hAB⟩


theorem sf_callChild_sup (xs zs X Z : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (sx sz : Bool)
    (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits) :
    ∀ e ∈ callChildK l ctrl a X Z sx sz, EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  refine (sf_evSup_callChild l ctrl a X Z sx sz e he).mono (Or.inl ⟨hX, hZ⟩)


theorem sf_evalPPzK_sup (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ e ∈ evalPPzK l ctrl a X Z, EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  cases X with
  | row r L f => simp [evalPPzK] at he
  | reg X sx =>
    cases Z with
    | reg Z sz => exact sf_callChild_sup xs zs X Z ctrl l a sx sz hX.1 hZ.1 e he
    | row r L f =>
      obtain ⟨hl, hnd, hw, hfl⟩ := hZ
      rcases hp : planRow r f with _ | rp
      · simp [evalPPzK, hp] at he
      · simp only [evalPPzK, hp] at he
        have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
          (fun q hq => List.mem_append_right _ (hfl q hq))
        have hsp' := AFP3.sidePlan_ok zs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
        rcases List.mem_append.1 he with he | he
        · rcases List.mem_append.1 he with he | he
          · rcases List.mem_append.1 he with he | he
            · refine sf_depart_sup xs zs ctrl _ hsp _ ?_ _ e he
              intro R hR
              exact ⟨(sf_regsOf_sup xs (.reg X sx) hX R hR).1, Or.inl (sf_regsOf_sup xs (.reg X sx) hX R hR).2⟩
            · simp at he; subst he; trivial
          · exact sf_callChild_sup xs zs X _ ctrl l _ sx false hX.1 hsp'.R e he
        · exact sf_ret_sup xs zs ctrl _ hsp e he

theorem sf_evalPPK_sup (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ e ∈ evalPPK l ctrl a X Z, EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  have hnx := AFP3.norm_ok xs X a hX
  have hnz := AFP3.norm_ok zs Z (norm X a).2 hZ
  simp only [evalPPK] at he
  generalize (norm Z (norm X a).2) = nz at he hnz
  generalize (norm X a).1 = nx1 at he hnx
  cases nx1 with
  | reg X' sx => exact sf_evalPPzK_sup xs zs ctrl l _ _ _ hnx hnz e he
  | row r L f =>
    obtain ⟨hl, hnd, hw, hfl⟩ := hnx
    rcases hp : planRow r f with _ | rp
    · simp [hp] at he
    · simp only [hp] at he
      have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
        (fun q hq => List.mem_append_left _ (hfl q hq))
      have hsp' := AFP3.sidePlan_ok xs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · rcases List.mem_append.1 he with he | he
          · refine sf_depart_sup xs zs ctrl _ hsp _ ?_ _ e he
            intro R hR
            exact ⟨(sf_regsOf_sup zs nz.1 hnz R hR).1, Or.inr (sf_regsOf_sup zs nz.1 hnz R hR).2⟩
          · simp at he; subst he; trivial
        · exact sf_evalPPzK_sup xs zs ctrl l _ (.reg (sidePlan L f rp).R false) _
            ⟨hsp'.R, AFP3.sidePlan_R_width xs L f r rp hp hl (fun R hR => (hw R hR).2)⟩ hnz e he
      · exact sf_ret_sup xs zs ctrl _ hsp e he

theorem sf_evSup_node (k W : ℕ) (pts : List Operations.Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (xs zs : Reg) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ e ∈ nodeOpsK k pts c ctrl phi xs zs W, EvSup xs.qubits zs.qubits ctrl e := by
  intro e he
  unfold nodeOpsK at he
  simp only [List.mem_flatMap, List.mem_range] at he
  obtain ⟨l, hl, he⟩ := he
  have hxs := limbs_struct xs k W (by omega) (by omega) hx
  have hzs := limbs_struct zs k W (by omega) (by omega) hz
  have hrow : (row k (pts.getD l (.int 0))).length = k := by simp [row]
  refine sf_evalPPK_sup xs zs ctrl l _ _ _ ?_ ?_ e he
  · refine ⟨by rw [hrow, hxs.1], hxs.2.2.1, fun R hR => AFP3.limbs_ok xs k W hk hW hx R hR,
      fun q hq => ?_⟩
    rw [hxs.2.1] at hq; exact hq
  · refine ⟨by rw [hrow, hzs.1], hzs.2.2.1, fun R hR => AFP3.limbs_ok zs k W hk hW hz R hR,
      fun q hq => ?_⟩
    rw [hzs.2.1] at hq; exact hq

def KSup (A B : List ℕ) (ctrl : Option ℕ) (cfg : Cfg) (o : KOp) : Prop :=
  o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ A ∨ q ∈ B ∨ ctrl = some q ∨ q = cfg.t) ∧
  ∀ Q sg c, o = KOp.kreg Q sg c →
    cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ A) ∨ (∀ q ∈ Q, q ∈ B))


theorem sf_expandAux_mem
    (lc : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) (i : ℕ) (ops : List KOp) (o : KOp)
    (h : o ∈ expandAux lc i ops) :
    (o ∈ ops ∧ o.isChild = false) ∨ ∃ j c θ X Z,
      ((c = none ∧ KOp.child θ X Z ∈ ops) ∨ (∃ c', c = some c' ∧ KOp.cchild c' θ X Z ∈ ops)) ∧ o ∈ lc j c θ X Z := by
  induction ops generalizing i with
  | nil => simp [expandAux] at h
  | cons p os ih =>
    cases p with
    | child θ X Z =>
      simp only [expandAux, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr ⟨i, none, θ, X, Z, Or.inl ⟨rfl, List.mem_cons_self⟩, h⟩
      · rcases ih _ h with ⟨h1, h2⟩ | ⟨j, c, θ', X', Z', h1, h2⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · refine Or.inr ⟨j, c, θ', X', Z', ?_, h2⟩
          rcases h1 with ⟨h1, h3⟩ | ⟨c', h1, h3⟩
          · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h3⟩
          · exact Or.inr ⟨c', h1, List.mem_cons_of_mem _ h3⟩
    | cchild c θ X Z =>
      simp only [expandAux, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr ⟨i, some c, θ, X, Z, Or.inr ⟨c, rfl, List.mem_cons_self⟩, h⟩
      · rcases ih _ h with ⟨h1, h2⟩ | ⟨j, c', θ', X', Z', h1, h2⟩
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · refine Or.inr ⟨j, c', θ', X', Z', ?_, h2⟩
          rcases h1 with ⟨h1, h3⟩ | ⟨c'', h1, h3⟩
          · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h3⟩
          · exact Or.inr ⟨c'', h1, List.mem_cons_of_mem _ h3⟩
    | cnot c t | tof a b t | kick q θ | kreg Q sg coef =>
      all_goals
        simp only [expandAux, List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inl ⟨List.mem_cons_self, rfl⟩
        · rcases ih _ h with ⟨h1, h2⟩ | ⟨j, c', θ', X', Z', h1, h2⟩
          · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
          · refine Or.inr ⟨j, c', θ', X', Z', ?_, h2⟩
            rcases h1 with ⟨h1, h3⟩ | ⟨c'', h1, h3⟩
            · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h3⟩
            · exact Or.inr ⟨c'', h1, List.mem_cons_of_mem _ h3⟩

theorem sf_len_le (Q A : List ℕ) (hQ : Q.Nodup) (h : ∀ q ∈ Q, q ∈ A) : Q.length ≤ A.length :=
  (hQ.subperm h).length_le

theorem sf_expandRealiseSup (cfg : Cfg) (ctrl : Option ℕ) (A B : List ℕ) (evs : List Ev)
    (hev : ∀ e ∈ evs, EvSup A B ctrl e)
    (lc : ℕ → Option ℕ → Angle → Reg → Reg → List KOp)
    (hlc : ∀ j c θ X Z, (c = none ∨ c = ctrl) → ChSup A B X Z → ∀ o ∈ lc j c θ X Z, KSup A B ctrl cfg o) (i : ℕ) :
    ∀ o ∈ expandAux lc i (realise cfg ctrl evs), KSup A B ctrl cfg o := by
  intro o ho
  rcases sf_expandAux_mem lc i _ o ho with ⟨h1, h2⟩ | ⟨j, c, θ, X, Z, ⟨⟨hc, hm⟩ | ⟨c', hc, hm⟩, h⟩⟩
  · exact ⟨h2, (sf_realiseSup cfg ctrl A B evs hev o h1).1, (sf_realiseSup cfg ctrl A B evs hev o h1).2⟩
  · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl evs _ hm).1 θ X Z rfl
    have := hev _ hl
    exact hlc j c θ X Z (Or.inl hc) (by simpa [EvSup, OpSup] using this) o h
  · obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl evs _ hm).2 c' θ X Z rfl
    have this : OpSup A B ctrl (Op.cchild l c' θ X Z) := hev _ hl
    obtain ⟨h1, h2⟩ := this
    exact hlc j c θ X Z (Or.inr (by rw [hc]; exact h1.symm)) h2 o h

theorem KSup.mono {A B A' B' : List ℕ} {c' ctrl : Option ℕ} {cfg : Cfg} {o : KOp}
    (h : KSup A B c' cfg o) (hc : c' = none ∨ c' = ctrl)
    (hAB : ((∀ q ∈ A, q ∈ A') ∧ (∀ q ∈ B, q ∈ B')) ∨ ((∀ q ∈ A, q ∈ B') ∧ (∀ q ∈ B, q ∈ A'))) :
    KSup A' B' ctrl cfg o := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun q hq => ?_, fun Q sg c ho => ?_⟩
  · rcases h2 q hq with h | h | h | h
    · rcases hAB with ⟨a, -⟩ | ⟨a, -⟩
      · exact Or.inl (a q h)
      · exact Or.inr (Or.inl (a q h))
    · rcases hAB with ⟨-, a⟩ | ⟨-, a⟩
      · exact Or.inr (Or.inl (a q h))
      · exact Or.inl (a q h)
    · rcases hc with rfl | rfl
      · simp at h
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨m, nd, ne, hs⟩ := h3 Q sg c ho
    refine ⟨m, nd, ne, ?_⟩
    rcases hs with hs | hs <;> rcases hAB with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl fun q hq => a q (hs q hq)
    · exact Or.inr fun q hq => a q (hs q hq)
    · exact Or.inr fun q hq => b q (hs q hq)
    · exact Or.inl fun q hq => b q (hs q hq)

theorem sf_lowKOps_sup (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : Cfg) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ lowKOps P cfg fuel t ctrl phi x z, KSup x.active.qubits z.active.qubits ctrl cfg o := by
  have leaf : ∀ (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ leafOps cfg ctrl phi x z, KSup x.active.qubits z.active.qubits ctrl cfg o := by
    intro ctrl phi x z o ho
    have hev := sf_evSup_leaf ctrl phi x.active z.active true true
    have hr := sf_realiseSup cfg ctrl _ _ _ hev o ho
    refine ⟨?_, hr.1, hr.2⟩
    by_contra hch
    have hch' : o.isChild = true := by simpa using hch
    have := AF15.sf_realise_child_src cfg ctrl _ o ho
    cases o <;> simp [KOp.isChild] at hch'
    · obtain ⟨l, hl⟩ := this.1 _ _ _ rfl
      simp [leafK] at hl
    · obtain ⟨l, hl⟩ := this.2 _ _ _ _ rfl
      simp [leafK] at hl
  induction fuel with
  | zero => intro t ctrl phi x z; exact leaf ctrl phi x z
  | succ fuel ih =>
    intro t ctrl phi x z
    rw [lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · exact leaf ctrl phi x z
    · dsimp only
      obtain ⟨hT, hsh⟩ := AF15.sf_pick_hyps P t x z T ch hP hpk
      obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
      refine sf_expandRealiseSup cfg ctrl _ _ _ (sf_evSup_node _ _ _ _ _ _ _ _ hk hW hx hz) _ ?_ 0
      intro j c θ X Z hc hch o ho
      by_cases hn : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z
      · rw [ite_eq_left hn] at ho
        exact (ih _ c θ _ _ o ho).mono hc hch
      · rw [ite_eq_right hn] at ho
        exact (leaf c θ _ _ o ho).mono hc hch

theorem sf_prodOps_sup (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ o ∈ prodOps P t cfg ctrl phi x z, KSup x.active.qubits z.active.qubits ctrl cfg o :=
  sf_lowKOps_sup P hP cfg _ t ctrl phi x z

theorem sf_stripEv_sup (rho : ℚ) (ctrl : Option ℕ) (A B : List ℕ) :
    ∀ (fuel : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool), ChSup A B X Z →
      ∀ e ∈ stripEvFuel rho ctrl fuel a X Z sx sz, EvSup A B ctrl e := by
  have cc : ∀ (a : Angle) (X Z : Reg) (sx sz : Bool), ChSup A B X Z →
      ∀ e ∈ callChildK 0 ctrl a X Z sx sz, EvSup A B ctrl e := by
    intro a X Z sx sz h e he
    refine (sf_evSup_callChild 0 ctrl a X Z sx sz e he).mono ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  intro fuel
  induction fuel with
  | zero => intro a X Z sx sz h; exact cc a X Z sx sz h
  | succ fuel ih =>
    intro a X₀ Z₀ sx₀ sz₀ h e he
    simp only [stripEvFuel] at he
    generalize decide (X₀.width < Z₀.width) = sw at he
    have hsw : ChSup A B (if sw = true then Z₀ else X₀) (if sw = true then X₀ else Z₀) := by
      cases sw
      · exact h
      · exact h.swap
    generalize (if sw = true then Z₀ else X₀) = X at he hsw
    generalize (if sw = true then X₀ else Z₀) = Z at he hsw
    generalize (if sw = true then sz₀ else sx₀) = sx at he
    generalize (if sw = true then sx₀ else sz₀) = sz at he
    split_ifs at he with h1 h2
    · simp at he
    · exact cc _ _ _ _ _ hsw e he
    · simp only [List.mem_flatMap, List.mem_range] at he
      obtain ⟨b, hb, he⟩ := he
      refine ih _ _ _ _ _ ?_ e he
      refine ChSup.sub hsw ?_
      intro q hq
      split_ifs at hq
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
      · exact List.mem_of_mem_drop hq

theorem sf_expandProdSup (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (x z : Reg) (evs : List Ev) (hev : ∀ e ∈ evs, EvSup x.qubits z.qubits ctrl e) :
    ∀ o ∈ expandAux (fun _ c θ X Z => prodOps P t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0
        (realise cfg ctrl evs), KSup x.qubits z.qubits ctrl cfg o := by
  refine sf_expandRealiseSup cfg ctrl _ _ evs hev _ ?_ 0
  intro j c θ X Z hc hch o ho
  exact (sf_prodOps_sup P hP t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o ho).mono hc hch

theorem sf_siteSup (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (hP : P.Admissible) :
    (∀ o ∈ siteOps P t cfg rho ctrl phi x z, KSup x.qubits z.qubits ctrl cfg o) ∧
    (∀ o ∈ usingOps P t cfg ctrl phi x z, KSup x.qubits z.qubits ctrl cfg o) := by
  have hxz : ChSup x.qubits z.qubits x z := Or.inl ⟨fun _ h => h, fun _ h => h⟩
  refine ⟨sf_expandProdSup P hP t cfg ctrl x z _ (sf_stripEv_sup rho ctrl _ _ _ _ _ _ _ _ hxz),
    sf_expandProdSup P hP t cfg ctrl x z _ ?_⟩
  intro e he
  refine (sf_evSup_callChild 0 ctrl phi x z false false e he).mono ?_
  exact Or.inl ⟨fun _ h => h, fun _ h => h⟩

/-! N5 consumption check -/
theorem sf_KSup_gadget (lay : KLayout) (tc : ℕ) (ctrl : Option ℕ) (cfg : Cfg) (hcfg : cfg.t = tc)
    (A B : List ℕ) (OA OB : List ℕ) (hA : ∀ q ∈ A, q ∈ OA) (hB : ∀ q ∈ B, q ∈ OB)
    (hap : ∀ q, (q ∈ OA ∨ q ∈ OB ∨ ctrl = some q ∨ q = tc) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (o : KOp) (h : KSup A B ctrl cfg o) :
    o.isChild = false ∧ (∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits) ∧
    (∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = .kreg Q sg c → Q.Nodup ∧ (sg = true → 0 < Q.length)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun q hq => hap q ?_, fun Q sg c ho => ?_⟩
  · rcases h2 q hq with h | h | h | h
    · exact Or.inl (hA q h)
    · exact Or.inr (Or.inl (hB q h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (hcfg ▸ h)))
  · obtain ⟨-, nd, ne, -⟩ := h3 Q sg c ho
    exact ⟨nd, fun _ => List.length_pos_of_ne_nil ne⟩

theorem sf_KSup_noKreg_b2u (p : KParams) (tc : ℕ) (ctrl : Option ℕ) (A B : List ℕ) (wa wb : ℕ)
    (hA : A.length ≤ wa) (hB : B.length ≤ wb) (hw : wa < bigMstar ∧ wb < bigMstar)
    (o : KOp) (h : KSup A B ctrl (Form.b2u.config p tc) o) : match o with | .kreg .. => False | _ => True := by
  cases o with
  | kreg Q sg c =>
    obtain ⟨-, -, h3⟩ := h
    obtain ⟨hm, nd, -, hs⟩ := h3 Q sg c rfl
    have hm' : bigMstar ≤ Q.length := hm
    rcases hs with hs | hs
    · have := sf_len_le Q A nd hs; omega
    · have := sf_len_le Q B nd hs; omega
  | _ => trivial





/-- Invariant of the strip recursion. -/
def sf_SInv (x z X Z : Reg) : Prop :=
  ((∀ q ∈ X.qubits, q ∈ x.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ z.qubits)) ∨
    ((∀ q ∈ X.qubits, q ∈ z.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ x.qubits))

theorem sf_SInv_swap {x z X Z : Reg} (h : sf_SInv x z X Z) : sf_SInv x z Z X := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem sf_SInv_sub {x z X Z X' : Reg} (h : sf_SInv x z X Z) (hs : ∀ q ∈ X'.qubits, q ∈ X.qubits) :
    sf_SInv x z X' Z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨fun q hq => h1 q (hs q hq), h2⟩
  · exact Or.inr ⟨fun q hq => h1 q (hs q hq), h2⟩

theorem sf_prodHyps_symm (cfg : Cfg) (c : Option ℕ) (x z : ExtReg) (h : ProdHyps cfg c x z) :
    ProdHyps cfg c z x := by
  obtain ⟨hd, hc, hx, hz⟩ := h
  exact ⟨fun q h1 h2 => hd h2 h1, fun c' h => let ⟨a, b, d⟩ := hc c' h; ⟨b, a, d⟩, hz, hx⟩

theorem sf_SInv_hyps (cfg : Cfg) (ctrl : Option ℕ) (x z X Z : Reg)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (h : sf_SInv x z X Z) :
    ProdHyps cfg ctrl (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact AF15.sf_sub_prodHyps cfg ctrl _ _ hp X Z (by rw [AF15.sf_ofReg_owned]; exact h1)
      (by rw [AF15.sf_ofReg_owned]; exact h2)
  · exact AF15.sf_sub_prodHyps cfg ctrl _ _ (sf_prodHyps_symm _ _ _ _ hp) X Z
      (by rw [AF15.sf_ofReg_owned]; exact h1) (by rw [AF15.sf_ofReg_owned]; exact h2)

/-- Child events of `callChildK`. -/
theorem sf_callChildK_src (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) (ev : Ev)
    (hev : ev ∈ callChildK l ctrl a X Z sx sz) :
    (∀ l' θ X' Z', ev = Ev.op (Op.child l' θ X' Z') → ctrl = none ∧ X' = X ∧ Z' = Z) ∧
    (∀ l' c θ X' Z', ev = Ev.op (Op.cchild l' c θ X' Z') → ctrl = some c ∧ X' = X ∧ Z' = Z) := by
  unfold callChildK at hev
  split_ifs at hev with h0
  · simp at hev
  all_goals
    refine ⟨fun l' θ X' Z' h => ?_, fun l' c θ X' Z' h => ?_⟩ <;> subst h <;> cases ctrl <;> simp_all


/-- Body of one fuel step (after the swap). -/
def sf_bodyEv (rho : ℚ) (ctrl : Option ℕ) (f : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Ev :=
  if Z.width = 0 then []
  else if (X.width : ℚ) ≤ rho * (Z.width : ℚ) then callChildK 0 ctrl a X Z sx sz
  else
    (List.range ((X.width + Z.width - 1) / Z.width)).flatMap fun b =>
      let w := Z.width
      let B := (X.width + w - 1) / w
      let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
      stripEvFuel rho ctrl f (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz

def sf_bodyOps (rho : ℚ) (ctrl : Option ℕ) (f : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Op :=
  if Z.width = 0 then []
  else if (X.width : ℚ) ≤ rho * (Z.width : ℚ) then callChild 0 ctrl a X Z sx sz
  else
    (List.range ((X.width + Z.width - 1) / Z.width)).flatMap fun b =>
      let w := Z.width
      let B := (X.width + w - 1) / w
      let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
      stripOpsFuel rho ctrl f (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz

theorem sf_stripEv_succ (rho : ℚ) (ctrl : Option ℕ) (f : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    stripEvFuel rho ctrl (f + 1) a X Z sx sz =
      if X.width < Z.width then sf_bodyEv rho ctrl f a Z X sz sx else sf_bodyEv rho ctrl f a X Z sx sz := by
  by_cases h : X.width < Z.width
  · simp [stripEvFuel, sf_bodyEv, h]
  · simp [stripEvFuel, sf_bodyEv, h]

theorem sf_stripOps_succ (rho : ℚ) (ctrl : Option ℕ) (f : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    stripOpsFuel rho ctrl (f + 1) a X Z sx sz =
      if X.width < Z.width then sf_bodyOps rho ctrl f a Z X sz sx else sf_bodyOps rho ctrl f a X Z sx sz := by
  by_cases h : X.width < Z.width
  · simp [stripOpsFuel, sf_bodyOps, h]
  · simp [stripOpsFuel, sf_bodyOps, h]


def sf_EvSrc (ctrl : Option ℕ) (x z : Reg) (ev : Ev) : Prop :=
  (∀ l θ X' Z', ev = Ev.op (Op.child l θ X' Z') → ctrl = none ∧ sf_SInv x z X' Z') ∧
  (∀ l c θ X' Z', ev = Ev.op (Op.cchild l c θ X' Z') → ctrl = some c ∧ sf_SInv x z X' Z')

theorem sf_blk_sub (X : Reg) (b w B : ℕ) :
    ∀ q ∈ (if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)).qubits, q ∈ X.qubits := by
  intro q hq
  split_ifs at hq
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  · exact List.mem_of_mem_drop hq

theorem sf_bodyEv_src (rho : ℚ) (ctrl : Option ℕ) (x z : Reg) (f : ℕ)
    (ih : ∀ a X Z sx sz, sf_SInv x z X Z → ∀ ev ∈ stripEvFuel rho ctrl f a X Z sx sz, sf_EvSrc ctrl x z ev)
    (a : Angle) (X Z : Reg) (sx sz : Bool) (hI : sf_SInv x z X Z) :
    ∀ ev ∈ sf_bodyEv rho ctrl f a X Z sx sz, sf_EvSrc ctrl x z ev := by
  intro ev hev
  unfold sf_bodyEv at hev
  by_cases h0 : Z.width = 0
  · simp only [h0, ite_true] at hev; simp at hev
  simp only [h0, ite_false] at hev
  by_cases h1 : (X.width : ℚ) ≤ rho * (Z.width : ℚ)
  · simp only [h1, ite_true] at hev
    have := sf_callChildK_src _ _ _ _ _ _ _ _ hev
    refine ⟨fun l θ X' Z' h => ?_, fun l c θ X' Z' h => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := this.1 l θ X' Z' h; subst e2 e3; exact ⟨e1, hI⟩
    · obtain ⟨e1, e2, e3⟩ := this.2 l c θ X' Z' h; subst e2 e3; exact ⟨e1, hI⟩
  · simp only [h1, ite_false] at hev
    simp only [List.mem_flatMap, List.mem_range] at hev
    obtain ⟨b, -, hb⟩ := hev
    exact ih _ _ _ _ _ (sf_SInv_sub hI (sf_blk_sub X b Z.width _)) ev hb

theorem sf_stripEv_src (rho : ℚ) (ctrl : Option ℕ) (x z : Reg) : ∀ (fuel : ℕ) (a : Angle) (X Z : Reg)
    (sx sz : Bool), sf_SInv x z X Z → ∀ ev ∈ stripEvFuel rho ctrl fuel a X Z sx sz, sf_EvSrc ctrl x z ev := by
  intro fuel
  induction fuel with
  | zero =>
    intro a X Z sx sz hI ev hev
    simp only [stripEvFuel] at hev
    have := sf_callChildK_src _ _ _ _ _ _ _ _ hev
    refine ⟨fun l θ X' Z' h => ?_, fun l c θ X' Z' h => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := this.1 l θ X' Z' h; subst e2 e3; exact ⟨e1, hI⟩
    · obtain ⟨e1, e2, e3⟩ := this.2 l c θ X' Z' h; subst e2 e3; exact ⟨e1, hI⟩
  | succ f ih =>
    intro a X Z sx sz hI ev hev
    rw [sf_stripEv_succ] at hev
    split_ifs at hev
    · exact sf_bodyEv_src rho ctrl x z f ih a Z X sz sx (sf_SInv_swap hI) ev hev
    · exact sf_bodyEv_src rho ctrl x z f ih a X Z sx sz hI ev hev


/-- Bridge for a `flatMap` of clean, bridged blocks. -/
theorem sf_flat_bridge (cfg : Cfg) (ctrl : Option ℕ) (f : ℕ → List Ev) (g : ℕ → List Op) :
    ∀ (l : List ℕ),
    (∀ b ∈ l, AF11.SFB.sf_Clean cfg ctrl (f b)) →
    (∀ b ∈ l, AlgFix (g b)) →
    (∀ b ∈ l, ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (realise cfg ctrl (f b)) s = AF.run (opsGate (g b)) s) →
    AF11.SFB.sf_Clean cfg ctrl (l.flatMap f) ∧ ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (realise cfg ctrl (l.flatMap f)) s = AF.run (opsGate (l.flatMap g)) s := by
  intro l
  induction l with
  | nil =>
    intro _ _ _
    refine ⟨AF11.SFB.sf_Clean_nil cfg ctrl, fun s _ => ?_⟩
    simp only [List.flatMap_nil]
    rw [alg_run_nil]; rfl
  | cons b l ih =>
    intro hc hf hr
    obtain ⟨ihc, ihr⟩ := ih (fun b' hb' => hc b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' => hf b' (List.mem_cons_of_mem _ hb')) (fun b' hb' => hr b' (List.mem_cons_of_mem _ hb'))
    have hb := hc b (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    refine ⟨AF11.SFB.sf_Clean_append _ _ _ _ hb ihc, fun s hs => ?_⟩
    rw [AF11.SFB.sf_realise_append cfg ctrl _ _ (hb _ rfl), AF11.SFB.sf_run_append, alg_run_append,
      hr b (List.mem_cons_self ..) s hs, hf b (List.mem_cons_self ..) s]
    rw [ihr s hs]

theorem sf_leafBridge (cfg : Cfg) (ctrl : Option ℕ) (x z : Reg)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hI : sf_SInv x z X Z) :
    AF11.SFB.sf_Clean cfg ctrl (callChildK 0 ctrl a X Z sx sz) ∧ ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (realise cfg ctrl (callChildK 0 ctrl a X Z sx sz)) s =
        AF.run (opsGate (callChild 0 ctrl a X Z sx sz)) s := by
  refine ⟨AF11.SFB.sf_Clean_callChildK _ _ _ _ _ _ _ _, fun s hs => ?_⟩
  obtain ⟨hd, hc, htx, htz⟩ := sf_SInv_hyps cfg ctrl x z X Z hp hI
  unfold ExtReg.OwnedDisjoint at hd
  simp only [AF15.sf_ofReg_owned] at hd hc htx htz
  exact AF11.SFB.sf_callChild_run cfg 0 ctrl a X Z sx sz hd
    (fun c hc' => ⟨(hc c hc').1, (hc c hc').2.1⟩) s (fun _ _ => hs)
    (fun _ _ => ⟨htx, htz, fun c hc' => (hc c hc').2.2⟩)

theorem sf_bodyBridge (cfg : Cfg) (ctrl : Option ℕ) (rho : ℚ) (hrho : 1 ≤ rho) (x z : Reg)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (f : ℕ)
    (ih : ∀ a X Z sx sz, sf_SInv x z X Z →
      AF11.SFB.sf_Clean cfg ctrl (stripEvFuel rho ctrl f a X Z sx sz) ∧ ∀ s : ℕ → Bool, s cfg.t = false →
        KickForm.run (realise cfg ctrl (stripEvFuel rho ctrl f a X Z sx sz)) s =
          AF.run (opsGate (stripOpsFuel rho ctrl f a X Z sx sz)) s)
    (a : Angle) (X Z : Reg) (sx sz : Bool) (hI : sf_SInv x z X Z) :
    AF11.SFB.sf_Clean cfg ctrl (sf_bodyEv rho ctrl f a X Z sx sz) ∧ ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (realise cfg ctrl (sf_bodyEv rho ctrl f a X Z sx sz)) s =
        AF.run (opsGate (sf_bodyOps rho ctrl f a X Z sx sz)) s := by
  unfold sf_bodyEv sf_bodyOps
  by_cases h0 : Z.width = 0
  · simp only [h0, ite_true]
    refine ⟨AF11.SFB.sf_Clean_nil cfg ctrl, fun s _ => ?_⟩
    rw [alg_run_nil]; rfl
  simp only [h0, ite_false]
  by_cases h1 : (X.width : ℚ) ≤ rho * (Z.width : ℚ)
  · simp only [h1, ite_true]
    exact sf_leafBridge cfg ctrl x z hp a X Z sx sz hI
  · simp only [h1, ite_false]
    refine sf_flat_bridge cfg ctrl _ _ _ (fun b _ => (ih _ _ _ _ _ (sf_SInv_sub hI (sf_blk_sub X b Z.width _))).1)
      (fun b _ => (AF7aH.strip_post rho hrho ctrl f _ _ _ _ _).1)
      (fun b _ s hs => (ih _ _ _ _ _ (sf_SInv_sub hI (sf_blk_sub X b Z.width _))).2 s hs)


theorem sf_stripBridge (cfg : Cfg) (ctrl : Option ℕ) (rho : ℚ) (hrho : 1 ≤ rho) (x z : Reg)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) : ∀ (fuel : ℕ) (a : Angle) (X Z : Reg)
    (sx sz : Bool), sf_SInv x z X Z →
      AF11.SFB.sf_Clean cfg ctrl (stripEvFuel rho ctrl fuel a X Z sx sz) ∧ ∀ s : ℕ → Bool, s cfg.t = false →
        KickForm.run (realise cfg ctrl (stripEvFuel rho ctrl fuel a X Z sx sz)) s =
          AF.run (opsGate (stripOpsFuel rho ctrl fuel a X Z sx sz)) s := by
  intro fuel
  induction fuel with
  | zero =>
    intro a X Z sx sz hI
    simp only [stripEvFuel, stripOpsFuel]
    exact sf_leafBridge cfg ctrl x z hp a X Z sx sz hI
  | succ f ih =>
    intro a X Z sx sz hI
    rw [sf_stripEv_succ, sf_stripOps_succ]
    split_ifs
    · exact sf_bodyBridge cfg ctrl rho hrho x z hp f ih a Z X sz sx (sf_SInv_swap hI)
    · exact sf_bodyBridge cfg ctrl rho hrho x z hp f ih a X Z sx sz hI

theorem sf_stripRun (cfg : Cfg) (ctrl : Option ℕ) (rho : ℚ) (hrho : 1 ≤ rho) (x z : Reg)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (fuel : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hinv : ((∀ q ∈ X.qubits, q ∈ x.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ z.qubits)) ∨
      ((∀ q ∈ X.qubits, q ∈ z.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ x.qubits)))
    (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (realise cfg ctrl (stripEvFuel rho ctrl fuel a X Z sx sz)) s =
        (s, sdCtrl ctrl s * a * (AF7aH.V X sx s : ℚ) * (AF7aH.V Z sz s : ℚ)) ∧
      AF11.SFB.sf_Clean cfg ctrl (stripEvFuel rho ctrl fuel a X Z sx sz) ∧
      (∀ o ∈ realise cfg ctrl (stripEvFuel rho ctrl fuel a X Z sx sz),
        (∀ θ X' Z', o = KOp.child θ X' Z' → ProdHyps cfg none (ExtReg.ofReg X') (ExtReg.ofReg Z')) ∧
        (∀ c θ X' Z', o = KOp.cchild c θ X' Z' → ProdHyps cfg (some c) (ExtReg.ofReg X') (ExtReg.ofReg Z'))) := by
  have hI : sf_SInv x z X Z := hinv
  obtain ⟨hcl, hbr⟩ := sf_stripBridge cfg ctrl rho hrho x z hp fuel a X Z sx sz hI
  refine ⟨?_, hcl, ?_⟩
  · rw [hbr s hs]
    obtain ⟨hf, hph⟩ := AF7aH.strip_post rho hrho ctrl fuel a X Z sx sz
    exact Prod.ext (hf s) (hph s)
  · intro o ho
    have hsrc := AF15.sf_realise_child_src cfg ctrl _ o ho
    refine ⟨fun θ X' Z' h => ?_, fun c θ X' Z' h => ?_⟩
    · obtain ⟨l, hl⟩ := hsrc.1 θ X' Z' h
      obtain ⟨e1, e2⟩ := (sf_stripEv_src rho ctrl x z fuel a X Z sx sz hI _ hl).1 l θ X' Z' rfl
      subst e1
      exact sf_SInv_hyps cfg none x z X' Z' hp e2
    · obtain ⟨l, hl⟩ := hsrc.2 c θ X' Z' h
      obtain ⟨e1, e2⟩ := (sf_stripEv_src rho ctrl x z fuel a X Z sx sz hI _ hl).2 l c θ X' Z' rfl
      subst e1
      exact sf_SInv_hyps cfg (some c) x z X' Z' hp e2


/-! ## N7 -/

theorem sf_callChildK_shape (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) (o : Op)
    (hev : Ev.op o ∈ callChildK l ctrl a X Z sx sz) :
    (∃ θ X' Z', o = Op.child l θ X' Z') ∨ (∃ c θ X' Z', o = Op.cchild l c θ X' Z') := by
  unfold callChildK at hev
  split_ifs at hev with h0
  · simp at hev
  all_goals
    cases ctrl <;> simp_all

theorem sf_stripEv_shape (rho : ℚ) (ctrl : Option ℕ) : ∀ (fuel : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (o : Op), Ev.op o ∈ stripEvFuel rho ctrl fuel a X Z sx sz →
    (∃ l θ X' Z', o = Op.child l θ X' Z') ∨ (∃ l c θ X' Z', o = Op.cchild l c θ X' Z') := by
  intro fuel
  induction fuel with
  | zero =>
    intro a X Z sx sz o hev
    simp only [stripEvFuel] at hev
    rcases sf_callChildK_shape _ _ _ _ _ _ _ _ hev with ⟨θ, X', Z', h⟩ | ⟨c, θ, X', Z', h⟩
    · exact Or.inl ⟨_, θ, X', Z', h⟩
    · exact Or.inr ⟨_, c, θ, X', Z', h⟩
  | succ f ih =>
    intro a X Z sx sz o hev
    have key : ∀ a X Z sx sz, Ev.op o ∈ sf_bodyEv rho ctrl f a X Z sx sz →
        (∃ l θ X' Z', o = Op.child l θ X' Z') ∨ (∃ l c θ X' Z', o = Op.cchild l c θ X' Z') := by
      intro a X Z sx sz hev
      unfold sf_bodyEv at hev
      by_cases h0 : Z.width = 0
      · simp only [h0, ite_true] at hev; simp at hev
      simp only [h0, ite_false] at hev
      by_cases h1 : (X.width : ℚ) ≤ rho * (Z.width : ℚ)
      · simp only [h1, ite_true] at hev
        rcases sf_callChildK_shape _ _ _ _ _ _ _ _ hev with ⟨θ, X', Z', h⟩ | ⟨c, θ, X', Z', h⟩
        · exact Or.inl ⟨_, θ, X', Z', h⟩
        · exact Or.inr ⟨_, c, θ, X', Z', h⟩
      · simp only [h1, ite_false] at hev
        simp only [List.mem_flatMap, List.mem_range] at hev
        obtain ⟨b, -, hb⟩ := hev
        exact ih _ _ _ _ _ _ hb
    rw [sf_stripEv_succ] at hev
    split_ifs at hev
    · exact key _ _ _ _ _ hev
    · exact key _ _ _ _ _ hev

theorem sf_valOn_false (R : Reg) (s : ℕ → Bool) : valOn R false s = ((AF7aH.V R false s : ℤ) : ℚ) := by
  have h1 : valOn R false s = ((AF11.SFB.sf_valZ R.qubits false s : ℤ) : ℚ) := by
    have hw : R.width = R.qubits.length := rfl
    simp only [valOn, AF11.SFB.sf_valZ, hw, Int.cast_list_sum, List.map_map, Function.comp_def]
    congr 2
    funext i
    split_ifs <;> simp
  rw [h1, AF11.SFB.sf_valZ_eq_Lam, AF7aH.V_eq, lin_facts_wt R.qubits false s]
  simp

theorem sf_siteGen (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (hrho : 1 ≤ rho)
    (ctrl : Option ℕ) (x z : Reg) (hP : P.Admissible)
    (hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (fuel : ℕ) (a : Angle)
    (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (expandAux (fun _ c θ X Z => prodOps P t cfg c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) 0
      (realise cfg ctrl (stripEvFuel rho ctrl fuel a x z false false))) s =
      (s, sdCtrl ctrl s * a * (AF7aH.V x false s : ℚ) * (AF7aH.V z false s : ℚ)) := by
  obtain ⟨hrun, -, hstat⟩ := sf_stripRun cfg ctrl rho hrho x z hp fuel a x z false false
    (Or.inl ⟨fun q h => h, fun q h => h⟩) s hs
  rw [AF15.sf_run_expandAux cfg _ (fun i c θ X Z hq s' hs' => prodOps_run P t cfg c θ _ _ hP hq s' hs') _ hstat 0 s
    (AF15.sf_realise_childSafe cfg ctrl _ (fun o ho => ?_) s hs)]
  · exact hrun
  · rcases sf_stripEv_shape rho ctrl fuel a x z false false o ho with ⟨l, θ, X', Z', h⟩ | ⟨l, c, θ, X', Z', h⟩ <;>
      (subst h; trivial)

theorem sf_thm_siteRun : AF.KickLower.SiteRunStmt := by
  intro P t cfg rho ctrl phi x z hP hrho hp s hs
  have hv : ∀ (a : Angle), sdCtrl ctrl s * a * (AF7aH.V x false s : ℚ) * (AF7aH.V z false s : ℚ) =
      if ctrl.all s then a * KickForm.valOn x false s * KickForm.valOn z false s else 0 := by
    intro a
    rw [sf_valOn_false, sf_valOn_false]
    cases ctrl <;> simp [sdCtrl]
  refine ⟨?_, ?_⟩
  · show KickForm.run (expandAux _ 0 (realise cfg ctrl (stripEvFuel rho ctrl (x.width + z.width + 1) phi x z false false))) s = _
    rw [sf_siteGen P t cfg rho hrho ctrl x z hP hp _ phi s hs, hv]
  · show KickForm.run (expandAux _ 0 (realise cfg ctrl (stripEvFuel rho ctrl 0 phi x z false false))) s = _
    rw [sf_siteGen P t cfg rho hrho ctrl x z hP hp 0 phi s hs, hv]


theorem sf_prodSup (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle)
    (x z : ExtReg) (hP : P.Admissible) (_hp : ProdHyps cfg ctrl x z) :
    ∀ o ∈ prodOps P t cfg ctrl phi x z,
      o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits ∨ ctrl = some q ∨ q = cfg.t) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ x.active.qubits) ∨ (∀ q ∈ Q, q ∈ z.active.qubits))) := by
  intro o ho
  obtain ⟨h1, h2, h3⟩ := sf_prodOps_sup P hP t cfg ctrl phi x z o ho
  refine ⟨h1, fun q hq => ?_, h3⟩
  rcases h2 q hq with h | h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem sf_siteSupG (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (hP : P.Admissible) (_hrho : 1 ≤ rho)
    (_hp : ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) :
    (∀ o ∈ siteOps P t cfg rho ctrl phi x z,
      o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q ∨ q = cfg.t) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ x.qubits) ∨ (∀ q ∈ Q, q ∈ z.qubits)))) ∧
    (∀ o ∈ usingOps P t cfg ctrl phi x z,
      o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q ∨ q = cfg.t) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ x.qubits) ∨ (∀ q ∈ Q, q ∈ z.qubits)))) :=
  sf_siteSup P t cfg rho ctrl phi x z hP

theorem circDist_self' (a : Angle) : circDist a a = 0 := by
  simp only [circDist, sub_self, zero_div]
  have : ⌊(0:ℚ) + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; norm_num
  rw [this]; simp

theorem sf_diagGeneric (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (f : Form) (p : KParams)
    (lay : KLayout) (ops : List KOp) (b : qs.Basis) (hfit : LayoutFits f p lay)
    (hg : GadgetHyps qs lay ops b)
    (hnk : f = .b2u → ∀ o ∈ ops, match o with | .kreg .. => False | _ => True) :
    ∃ α : Angle,
      LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
      circDist α (KickForm.run ops (RegEncoding.bit · b)).2 ≤ allowance f p ops := by
  obtain ⟨hW, hdis, hshape⟩ := hfit
  cases f with
  | b2r m =>
    obtain ⟨hcw, hcarw⟩ := hshape
    refine ⟨runRoundedG p.W p.G ops (RegEncoding.bit · b), ?_, ?_⟩
    · exact gadget_transport qs p lay ops b hW hcw hcarw hg
    · exact kick_roundingG p.W p.G ops (RegEncoding.bit · b)
  | b2u =>
    obtain ⟨hcw, hcarw⟩ := hshape
    refine ⟨runRoundedG p.W p.G ops (RegEncoding.bit · b), ?_, ?_⟩
    · exact gadget_transportLow qs p lay ops b hW hcw hcarw hg (hnk rfl)
    · exact kick_roundingG p.W p.G ops (RegEncoding.bit · b)
  | b3 =>
    obtain ⟨b', hb', he⟩ := AF15.sf_ops_exact_ket qs ops (fun o ho => (hg.2.1 o ho).1) b
    have hbb : b' = b := RegEncoding.basis_ext b' b (fun q => by
      rw [hb' q, hg.2.2.2.2])
    subst hbb
    refine ⟨(KickForm.run ops (RegEncoding.bit · b')).2, ?_, ?_⟩
    · show LowerGateClass.evalL (qs := qs) (opsLow .exact ops) (qs.ket b') = _
      rw [he]
      have := AF11.SFS.sf_exp_aux (KickForm.run ops (RegEncoding.bit · b')).2 1
      rw [mul_one, mul_one] at this
      show _ = Complex.exp _ • qs.ket b'
      rw [this]
    · show circDist _ _ ≤ 0
      rw [circDist_self']

/-- generic: from per-op support facts to GadgetHyps and no-kreg -/
theorem sf_hyps_core (qs : QSemantics) [RegEncoding qs.Basis] (f : Form) (lay : KLayout) (p : KParams)
    (tc : ℕ) (ops : List KOp) (b : qs.Basis) (S : List ℕ) (ctrl : Option ℕ) (X Z : List ℕ)
    (hfit : LayoutFits f p lay) (hlen : f = .b2u → X.length < bigMstar ∧ Z.length < bigMstar)
    (hS : ∀ q, (q ∈ S ∨ ctrl = some q ∨ q = tc) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hcar : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false)
    (hrun : (KickForm.run ops (RegEncoding.bit · b)).1 = (RegEncoding.bit · b))
    (hsup : ∀ o ∈ ops, o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ S ∨ ctrl = some q ∨ q = tc) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        (f = .b2u → bigMstar ≤ Q.length) ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ X) ∨ (∀ q ∈ Q, q ∈ Z)))) :
    GadgetHyps qs lay ops b ∧ (f = .b2u → ∀ o ∈ ops, match o with | .kreg .. => False | _ => True) := by
  refine ⟨⟨hfit.2.1, fun o ho => ⟨(hsup o ho).1, fun q hq => hS q ((hsup o ho).2.1 q hq)⟩, ?_, hcar, hrun⟩, ?_⟩
  · intro o ho Q sg c h
    obtain ⟨-, hnd, hne, -⟩ := (hsup o ho).2.2 Q sg c h
    exact ⟨hnd, fun _ => List.length_pos_of_ne_nil hne⟩
  · intro hf o ho
    cases o with
    | kreg Q sg c =>
      obtain ⟨hm, hnd, hne, hsub⟩ := (hsup _ ho).2.2 Q sg c rfl
      obtain ⟨hx, hz⟩ := hlen hf
      have := hm hf
      rcases hsub with h | h
      · have := (hnd.subperm h).length_le; omega
      · have := (hnd.subperm h).length_le; omega
    | _ => trivial

theorem sf_hypsProd (qs : QSemantics) [RegEncoding qs.Basis] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (b : qs.Basis) (hP : P.Admissible) (hfit : LayoutFits f p lay) (hw : B2uWidthsOK f x.width z.width)
    (hp : ProdHyps (f.config p tc) ctrl x z) (ha : ApartT lay tc ctrl x z) (ht : RegEncoding.bit tc b = false)
    (hcar : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    GadgetHyps qs lay (prodOps P t (f.config p tc) ctrl phi x z) b ∧
      (f = .b2u → ∀ o ∈ prodOps P t (f.config p tc) ctrl phi x z, match o with | .kreg .. => False | _ => True) := by
  have hsup := sf_prodSup P t (f.config p tc) ctrl phi x z hP hp
  have hrun := prodOps_run P t (f.config p tc) ctrl phi x z hP hp (fun q => RegEncoding.bit q b) ht
  refine sf_hyps_core qs f lay p tc _ b (x.ownedQubits ++ z.ownedQubits) ctrl x.active.qubits z.active.qubits hfit
    hw ?_ hcar (by rw [hrun]) ?_
  · intro q hq
    apply ha
    simpa [or_assoc] using hq
  · intro o ho
    obtain ⟨h1, h2, h3⟩ := hsup o ho
    refine ⟨h1, fun q hq => ?_, fun Q sg c hc => ?_⟩
    · simpa [or_assoc, show (f.config p tc).t = tc from rfl] using h2 q hq
    · obtain ⟨hm, hr⟩ := h3 Q sg c hc
      exact ⟨fun hf => by subst hf; exact hm, hr⟩

theorem sf_hypsSite (qs : QSemantics) [RegEncoding qs.Basis] (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ) (rho : ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (b : qs.Basis) (hP : P.Admissible) (hrho : 1 ≤ rho) (hfit : LayoutFits f p lay)
    (hw : B2uWidthsOK f x.width z.width)
    (hp : ProdHyps (f.config p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (ha : ApartT lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z)) (ht : RegEncoding.bit tc b = false)
    (hcar : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    (GadgetHyps qs lay (siteOps P t (f.config p tc) rho ctrl phi x z) b ∧
      (f = .b2u → ∀ o ∈ siteOps P t (f.config p tc) rho ctrl phi x z,
        match o with | .kreg .. => False | _ => True)) ∧
    (GadgetHyps qs lay (usingOps P t (f.config p tc) ctrl phi x z) b ∧
      (f = .b2u → ∀ o ∈ usingOps P t (f.config p tc) ctrl phi x z,
        match o with | .kreg .. => False | _ => True)) := by
  have hsup := sf_siteSupG P t (f.config p tc) rho ctrl phi x z hP hrho hp
  have hrun := sf_thm_siteRun P t (f.config p tc) rho ctrl phi x z hP hrho hp (fun q => RegEncoding.bit q b) ht
  have hS : ∀ q, (q ∈ x.qubits ++ z.qubits ∨ ctrl = some q ∨ q = tc) →
      q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits := by
    intro q hq
    apply ha
    rw [AF15.sf_ofReg_owned, AF15.sf_ofReg_owned]
    simpa [or_assoc] using hq
  have hsupC : ∀ ops : List KOp, (∀ o ∈ ops, o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q ∨ q = (f.config p tc).t) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        (f.config p tc).mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ x.qubits) ∨ (∀ q ∈ Q, q ∈ z.qubits)))) →
      ∀ o ∈ ops, o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.qubits ++ z.qubits ∨ ctrl = some q ∨ q = tc) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        (f = .b2u → bigMstar ≤ Q.length) ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ x.qubits) ∨ (∀ q ∈ Q, q ∈ z.qubits))) := by
    intro ops h o ho
    obtain ⟨h1, h2, h3⟩ := h o ho
    refine ⟨h1, fun q hq => ?_, fun Q sg c hc => ?_⟩
    · simpa [or_assoc, show (f.config p tc).t = tc from rfl] using h2 q hq
    · obtain ⟨hm, hr⟩ := h3 Q sg c hc
      exact ⟨fun hf => by subst hf; exact hm, hr⟩
  exact ⟨sf_hyps_core qs f lay p tc _ b (x.qubits ++ z.qubits) ctrl x.qubits z.qubits hfit hw hS hcar
      (by rw [hrun.1]) (hsupC _ hsup.1),
    sf_hyps_core qs f lay p tc _ b (x.qubits ++ z.qubits) ctrl x.qubits z.qubits hfit hw hS hcar
      (by rw [hrun.2]) (hsupC _ hsup.2)⟩

theorem sf_thm_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.KickLower.ProdDiagStmt qs := by
  intro P t f p lay tc ctrl phi x z b hP hfit hw hp ha ht hcar ops
  obtain ⟨hg, hnk⟩ := sf_hypsProd qs P t f p lay tc ctrl phi x z b hP hfit hw hp ha ht hcar
  obtain ⟨α, hα, hd⟩ := sf_diagGeneric qs f p lay ops b hfit hg hnk
  refine ⟨α, hα, ?_⟩
  have hrun := prodOps_run P t (f.config p tc) ctrl phi x z hP hp (fun q => RegEncoding.bit q b) ht
  rw [hrun] at hd
  exact hd

theorem sf_thm_prod (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.KickLower.ProdApproxStmt qs := by
  intro P t f p lay ctrl phi x z b hP hfit hw hp ha ht hcar ops
  have hw' : B2uWidthsOK f x.width z.width := hw
  have ha' : ApartT lay lay.t ctrl x z := ha
  obtain ⟨α, hα, hd⟩ := sf_thm_diag qs P t f p lay lay.t ctrl phi x z b hP hfit hw' hp ha' ht hcar
  have hn := sf_normOne qs f p lay b hfit
  have key : ‖Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Angle.toReal (prodPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.pi * ((allowance f p ops : ℚ) : ℝ) :=
    (sf_expDist _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) Real.pi_pos.le)
  rw [hα, ← sub_smul, norm_smul, hn, mul_one]
  cases f with
  | b3 =>
    simp only [allowance, Rat.cast_zero, mul_zero] at key
    exact key
  | b2r m => exact key
  | b2u => exact key

theorem sf_thm_siteDiag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.KickLower.SiteDiagStmt qs := by
  intro P t f p lay tc rho ctrl phi x z b hP hrho hfit hw hp ha ht hcar
  obtain ⟨⟨hg1, hn1⟩, ⟨hg2, hn2⟩⟩ := sf_hypsSite qs P t f p lay tc rho ctrl phi x z b hP hrho hfit hw hp ha ht hcar
  have hrun := sf_thm_siteRun P t (f.config p tc) rho ctrl phi x z hP hrho hp (fun q => RegEncoding.bit q b) ht
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα, hd⟩ := sf_diagGeneric qs f p lay _ b hfit hg1 hn1
    refine ⟨α, hα, ?_⟩
    rw [hrun.1] at hd
    exact hd
  · obtain ⟨α, hα, hd⟩ := sf_diagGeneric qs f p lay _ b hfit hg2 hn2
    refine ⟨α, hα, ?_⟩
    rw [hrun.2] at hd
    exact hd





section Host
open AF.KickCert KickBoards PhaseProductLowerer

theorem sf_host1 (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hcf : ctrl ∉ scratch.ownedQubits)
    (q : ℕ) (hq0 : q ∈ scratch.ownedQubits) :
    q ∉ (step1 c N ctrl data work hw).qubitSupport := by
  have hcq : ctrl ≠ q := fun h => hcf (h ▸ hq0)
  have nD : q ∉ data.ownedQubits := by
    intro h
    have h' : q ∈ (data.grow 1).ownedQubits := by
      rw [Gate.ExtReg.ownedQubits_grow]; exact h
    exact List.disjoint_left.mp hs4.data_scratch_disjoint h' hq0
  have nW : q ∉ work.ownedQubits := fun h =>
    List.disjoint_left.mp hs4.work_scratch_disjoint h hq0
  have nDa : q ∉ data.active.qubits := fun h => nD (List.mem_append_left _ h)
  have nDr : q ∉ (data.reserve.drop 1).qubits := fun h =>
    nD (List.mem_append_right _ (List.mem_of_mem_drop h))
  have nWa : q ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : q ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nH : q ∉ (H_reg work.active).qubitSupport := fun h =>
    nWa (Readout.H_reg_qubitSupport _ h)
  intro hq
  simp only [step1, IQFT, Gate.CPhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step1Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nH, nDa, nDr, nWa, nWr, hcq.symm] at hq

theorem sf_host2 (N : ℕ) (_ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (q : ℕ) (hq0 : q ∈ scratch.ownedQubits) :
    q ∉ (step2 N data work hw).qubitSupport := by
  have nW : q ∉ work.ownedQubits := fun h =>
    List.disjoint_left.mp hs4.work_scratch_disjoint h hq0
  have nG : q ∉ (data.grow 1).ownedQubits := fun h =>
    List.disjoint_left.mp hs4.data_scratch_disjoint h hq0
  have nWa : q ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : q ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nGa : q ∉ (data.grow 1).active.qubits := fun h => nG (List.mem_append_left _ h)
  have nGr : q ∉ (data.grow 1).reserve.qubits := fun h => nG (List.mem_append_right _ h)
  intro hq
  simp only [step2, IQFT, Gate.PhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step2Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nWa, nWr, nGa, nGr] at hq

theorem sf_host5 (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hcf : ctrl ∉ scratch.ownedQubits)
    (q : ℕ) (hq0 : q ∈ scratch.ownedQubits) :
    q ∉ (step5 (step5Constant c N) N ctrl data work hw).qubitSupport := by
  have hcq : ctrl ≠ q := fun h => hcf (h ▸ hq0)
  have nW : q ∉ work.ownedQubits := fun h =>
    List.disjoint_left.mp hs4.work_scratch_disjoint h hq0
  have nG : q ∉ (data.grow 1).ownedQubits := fun h =>
    List.disjoint_left.mp hs4.data_scratch_disjoint h hq0
  have nWa : q ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : q ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nH : q ∉ (H_reg work.active).qubitSupport := fun h =>
    nWa (Readout.H_reg_qubitSupport _ h)
  have nGa : q ∉ (data.grow 1).active.qubits := fun h => nG (List.mem_append_left _ h)
  have nGr : q ∉ (data.grow 1).reserve.qubits := fun h => nG (List.mem_append_right _ h)
  intro hq
  simp only [step5, IQFT, Gate.CPhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step5Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nH, nWa, nWr, nGa, nGr, hcq.symm] at hq

theorem sf_hostSupport :
    ∀ (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
      (_hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag), ModMulCoreLayout data work flag ctrl →
      ctrl ∉ scratch.ownedQubits →
        ∀ q ∈ scratch.ownedQubits,
          q ∉ (step1 c N ctrl data work hw).qubitSupport ∧ q ∉ (step2 N data work hw).qubitSupport ∧
            q ∉ (step5 (step5Constant c N) N ctrl data work hw).qubitSupport :=
  fun c N ctrl data work scratch flag hw hs4 _ hcf q hq =>
    ⟨sf_host1 c N ctrl data work scratch flag hw hs4 hcf q hq,
     sf_host2 N ctrl data work scratch flag hw hs4 q hq,
     sf_host5 c N ctrl data work scratch flag hw hs4 hcf q hq⟩

end Host




section Host
open AF.KickCert KickBoards PhaseProductLowerer

theorem sf_toNat_w3 {B : Type} [RegEncoding B] (r F A : Reg) (hF : Disjoint r F) (hA : Disjoint r A)
    (b : B) (v1 v2 v3 : ℕ) :
    RegEncoding.toNat r (RegEncoding.writeNat F v3 (RegEncoding.writeNat A v2 (RegEncoding.writeNat F v1 b)))
      = RegEncoding.toNat r b := by
  rw [RegEncoding.toNat_left_write_right r F hF, RegEncoding.toNat_left_write_right r A hA,
    RegEncoding.toNat_left_write_right r F hF]

theorem sf_disj_of_sub (r S : Reg) (E1 E2 : List ℕ) (h : E1.Disjoint E2)
    (hr : ∀ q ∈ r.qubits, q ∈ E1) (hS : ∀ q ∈ S.qubits, q ∈ E2) : Disjoint r S := by
  rw [Disjoint, List.disjoint_left]
  intro q h1 h2
  exact h (hr q h1) (hS q h2)

theorem sf_hostKet :
    ∀ (_c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (_hw : ModMulCircuitWorkspaceOK data work)
      (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag), ModMulCoreLayout data work flag ctrl →
      ctrl ∉ scratch.ownedQubits →
      ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (b : qs.Basis),
        (data.grow 1).FreshFor 1 b → work.FreshFor 1 b → RegEncoding.toNat scratch.active b = 0 →
        scratch.FreshFor 1 b →
          ∃ b' : qs.Basis,
            qs.eval (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4) (qs.ket b) =
              qs.ket b' ∧
            RegEncoding.toNat scratch.active b' = 0 ∧ scratch.FreshFor 1 b' ∧ (data.grow 1).FreshFor 1 b' ∧
            work.FreshFor 1 b' := by
  intro c N ctrl data work scratch flag hw hs4 _ _ qs _ _ b hD hW hz hS
  have hDa : ∀ q ∈ (data.grow 1).active.qubits, q ∈ (data.grow 1).ownedQubits := fun q hq => by
    simp [ExtReg.ownedQubits, hq]
  have hDr : ∀ q ∈ (data.grow 1).newBits 1 |>.qubits, q ∈ (data.grow 1).ownedQubits := fun q hq => by
    simp only [ExtReg.ownedQubits, List.mem_append]
    exact Or.inr (List.mem_of_mem_take hq)
  have hSa : ∀ q ∈ scratch.active.qubits, q ∈ scratch.ownedQubits := fun q hq => by
    simp [ExtReg.ownedQubits, hq]
  have hSr : ∀ q ∈ (scratch.newBits 1).qubits, q ∈ scratch.ownedQubits := fun q hq => by
    simp only [ExtReg.ownedQubits, List.mem_append]
    exact Or.inr (List.mem_of_mem_take hq)
  have hWr : ∀ q ∈ (work.newBits 1).qubits, q ∈ work.ownedQubits := fun q hq => by
    simp only [ExtReg.ownedQubits, List.mem_append]
    exact Or.inr (List.mem_of_mem_take hq)
  have hflagD : flag ∉ (data.grow 1).active.qubits := fun h => hs4.flag_not_data (hDa _ h)
  have hflagR : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ (data.grow 1).ownedQubits) → Disjoint r (qubitReg flag) := by
    intro r hr
    rw [Disjoint, List.disjoint_left]
    intro q h1 h2
    have : q = flag := by simpa [qubitReg, Reg.singleton] using h2
    subst this
    exact hs4.flag_not_data (hr _ h1)
  have hflagS : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ scratch.ownedQubits) → Disjoint r (qubitReg flag) := by
    intro r hr
    rw [Disjoint, List.disjoint_left]
    intro q h1 h2
    have : q = flag := by simpa [qubitReg, Reg.singleton] using h2
    subst this
    exact hs4.flag_not_scratch (hr _ h1)
  have hflagW : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ work.ownedQubits) → Disjoint r (qubitReg flag) := by
    intro r hr
    rw [Disjoint, List.disjoint_left]
    intro q h1 h2
    have : q = flag := by simpa [qubitReg, Reg.singleton] using h2
    subst this
    exact hs4.flag_not_work (hr _ h1)
  -- disjointness from (data.grow 1).active
  have dS : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ scratch.ownedQubits) → Disjoint r (data.grow 1).active := fun r hr =>
    sf_disj_of_sub r (data.grow 1).active _ _ (List.disjoint_symm hs4.data_scratch_disjoint) hr hDa
  have dW : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ work.ownedQubits) → Disjoint r (data.grow 1).active := fun r hr =>
    sf_disj_of_sub r (data.grow 1).active _ _ (List.disjoint_symm hs4.data_work_disjoint) hr hDa
  have dD : Disjoint ((data.grow 1).newBits 1) (data.grow 1).active := by
    rw [Disjoint, List.disjoint_left]
    intro q h1 h2
    have hd := (data.grow 1).active_reserve_disjoint
    rw [Disjoint, List.disjoint_left] at hd
    exact hd h2 (List.mem_of_mem_take h1)
  -- stage 3
  obtain ⟨v1, v2, h3⟩ : ∃ v1 v2 : ℕ, qs.eval (step3 N (data.grow 1) scratch flag) (qs.ket b) =
      qs.ket (RegEncoding.writeNat (data.grow 1).active v2 (RegEncoding.writeNat (qubitReg flag) v1 b)) := by
    rw [step3, qs.eval_seq, eval_cmpGeConst_ket_of_outside (qs := qs) N (data.grow 1) scratch flag b hflagD,
      eval_csubConst_ket_of_outside (qs := qs) N (data.grow 1) scratch flag _ hflagD]
    exact ⟨_, _, rfl⟩
  set b2 := RegEncoding.writeNat (data.grow 1).active v2 (RegEncoding.writeNat (qubitReg flag) v1 b) with hb2
  have key : ∀ (r : Reg), Disjoint r (qubitReg flag) → Disjoint r (data.grow 1).active → ∀ v3 : ℕ,
      RegEncoding.toNat r (RegEncoding.writeNat (qubitReg flag) v3 b2) = RegEncoding.toNat r b := by
    intro r h1 h2 v3
    exact sf_toNat_w3 r (qubitReg flag) (data.grow 1).active h1 h2 b v1 v2 v3
  have key2 : ∀ (r : Reg), Disjoint r (qubitReg flag) → Disjoint r (data.grow 1).active →
      RegEncoding.toNat r b2 = RegEncoding.toNat r b := by
    intro r h1 h2
    rw [hb2, RegEncoding.toNat_left_write_right r (data.grow 1).active h2, RegEncoding.toNat_left_write_right r _ h1]
  have hD2 : (data.grow 1).FreshFor 1 b2 := by
    unfold ExtReg.FreshFor FreshZero at hD ⊢
    rw [key2 _ (hflagR _ hDr) dD]; exact hD
  have hW2 : work.FreshFor 1 b2 := by
    unfold ExtReg.FreshFor FreshZero at hW ⊢
    rw [key2 _ (hflagW _ hWr) (dW _ hWr)]; exact hW
  have hz2 : RegEncoding.toNat scratch.active b2 = 0 := by
    rw [key2 _ (hflagS _ hSa) (dS _ hSa)]; exact hz
  have hS2 : scratch.FreshFor 1 b2 := by
    unfold ExtReg.FreshFor FreshZero at hS ⊢
    rw [key2 _ (hflagS _ hSr) (dS _ hSr)]; exact hS
  obtain ⟨v3, h4⟩ : ∃ v3 : ℕ, qs.eval (step4 N (data.grow 1) work scratch flag hs4) (qs.ket b2) =
      qs.ket (RegEncoding.writeNat (qubitReg flag) v3 b2) := by
    unfold step4
    rw [eval_cmp_lt_nw_ket (qs := qs) N (data.grow 1) work scratch flag hs4 b2 hD2 hW2 hz2 hS2]
    exact ⟨_, rfl⟩
  refine ⟨RegEncoding.writeNat (qubitReg flag) v3 b2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qs.eval_seq, h3, h4]
  · rw [key _ (hflagS _ hSa) (dS _ hSa) v3]; exact hz
  · unfold ExtReg.FreshFor FreshZero at hS ⊢
    rw [key _ (hflagS _ hSr) (dS _ hSr) v3]; exact hS
  · unfold ExtReg.FreshFor FreshZero at hD ⊢
    rw [key _ (hflagR _ hDr) dD v3]; exact hD
  · unfold ExtReg.FreshFor FreshZero at hW ⊢
    rw [key _ (hflagW _ hWr) (dW _ hWr) v3]; exact hW

end Host


section Host
open AF.KickCert KickBoards PhaseProductLowerer

theorem sf_thm_host : AF.KickCert.ScratchHostStmt := by
  intro c N ctrl data work scratch flag hw hs4 hl hc
  exact ⟨sf_hostSupport c N ctrl data work scratch flag hw hs4 hl hc,
    fun qs _ _ b => sf_hostKet c N ctrl data work scratch flag hw hs4 hl hc qs b⟩

end Host

end AF16ra

namespace AF

/-- `thm:diag`. -/
theorem prod_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : KickLower.ProdDiagStmt qs :=
  AF16ra.sf_thm_diag qs

/-- `thm:prod`. -/
theorem prod_approx (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : KickLower.ProdApproxStmt qs :=
  AF16ra.sf_thm_prod qs

/-- `thm:siteRun`. -/
theorem site_run : KickLower.SiteRunStmt := AF16ra.sf_thm_siteRun

/-- `thm:siteDiag`. -/
theorem site_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : KickLower.SiteDiagStmt qs :=
  AF16ra.sf_thm_siteDiag qs

/-- `thm:host`. -/
theorem scratch_host : KickCert.ScratchHostStmt := AF16ra.sf_thm_host

end AF
end Shor
