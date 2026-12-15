import ForShor.ShorVerification.Submission.ShaveKickCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBridge
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5

/-!
# The J5 kick certificate's proved parts (package P-AF16r run 1, promoted in part; `sf_runs/P-AF16r/run1`)

The run (0/2 claims: cap, lock wait) proved these nodes, kept verbatim in `Shor.AF.SF16` (deprecated `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`
renamed, one binder `_`-prefixed); its `sorry`'d nodes are dropped (they are P-AF16r2's claims or lane K's hand
proofs, `KickJ5Hand.lean`). No `sorry`.
* N1 `sf_N1_inner'`, `sf_N1_norm`, `sf_N1_inner`: every `LowGate` is an isometry;
* N2/N3 `sf_N2_coherent_prob`, `sf_N3_measured_prob`: the success probability is 2-Lipschitz (coherent, measured);
* N4 `sf_N4_chord`: `‖e^{iπa} − e^{iπb}‖ ≤ π · circDist a b`;
* N5 `sf_N5_diag`, `sf_N5_catState_orthonormal`: diagonal error on an orthonormal family; `catState` orthonormality;
* `sf_hybrid_seq`, `sf_hybrid_adj`: the abstract hybrid steps;
* N7 `sf_N7_printed_footprint`, `sf_N7_layout_semiclassical`, `sf_N7_layout_AF`: the printed footprint, layout tops;
* N8 `sf_N8_widths`, `sf_N8_layoutFits`, `sf_N8_relabel_same`: `KickSizeOK` gives the widths, the layout fits;
* N9 `sf_N9_unkicked`, `sf_N9_qft_unkicked`, `sf_N9_site_ops_mode`: the unkicked skeleton equalities;
* N10 `sf_N10_printed_diag`, `sf_N10_site_error`: the per-site error from `SiteDiagStmt`;
* N15 `sf_N15_ledger_*`: the ledger identity.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Helper definitions (predicates only) -/

section Defs

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- The catalyst form of a run, exactly the case split of `runState`: gradient (some AF-B2r scope), low gradient
(AF-B2u only), bare ket (AF-B3 only / no kick). -/
def sf_catForm (σ : KScopes) : Form :=
  if σ.anyB2r then .b2r bigMstar
  else if KScope.all.any (fun s => σ s == some .b2u) then .b2u
  else .b3

/-- Mixed-run relabel (N8): an AF-B2u kick in a run that also has an AF-B2r scope is the `.b2r bigMstar` kick
(same configuration, same realisation, same allowance). -/
def sf_relabel (σ : KScopes) : Form → Form
  | .b2u => if σ.anyB2r then .b2r bigMstar else .b2u
  | f => f

/-- The span of the catalyst states `catState b` over the basis states `b` that are zero on `S` and on the catalyst
register (the invariant the printed trajectory stays in; `S` is chosen per site / per step). -/
def sf_CatSpan (f : Form) (p : KParams) (lay : KLayout) (S : Set ℕ) : qs.State → Prop :=
  fun ψ => ψ ∈ Submodule.span ℂ
    {φ : qs.State | ∃ b : qs.Basis, (∀ q ∈ S, RegEncoding.bit q b = false) ∧
        (∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false) ∧ φ = catState qs f p lay b}

/-- The qubits the printed run keeps clean (N13): the macro extension bits `sf_S`, the carries, the idle transient
and the exponent register's QFT reserve. -/
def sf_S0 (RL : Reference.ReferenceShorLayout) (lay : KLayout) : Set ℕ :=
  AFP12.sf_S RL.data RL.work RL.scratch ∪ {q | q ∈ lay.car.qubits} ∪ {lay.tIdle} ∪ {q | q ∈ RL.x.reserve.qubits}

/-- The scratch's active qubits (the host of the controlled sites' transient): clean at steps 1, 5. -/
def sf_Shost (RL : Reference.ReferenceShorLayout) : Set ℕ := {q | q ∈ RL.scratch.active.qubits}

/-- All active registers of a layout are narrower than AF-B2u's threshold (N8). -/
def sf_widthsOK (RL : Reference.ReferenceShorLayout) : Prop :=
  regSize RL.x.active < bigMstar ∧ regSize RL.data.active < bigMstar ∧ regSize (RL.data.grow 1).active < bigMstar ∧
    regSize RL.work.active < bigMstar ∧ regSize RL.scratch.active < bigMstar

variable [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The printed (reference) circuit of a gate: the lowering of its `fullBoardAF 1` rewrite. -/
noncomputable def sf_printed (P : ShorLoweringPolicy) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) :
    LowGate :=
  (ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 G) (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws)

/-- **KTr** (N12): on every state of the invariant `Inv` with clean lowering workspace, the kicked circuit of `G`
is within `budget · ‖ψ‖` of the printed circuit of `G`. -/
def sf_KTr (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (Inv : qs.State → Prop) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) (budget : ℝ) : Prop :=
  ∀ ψ : qs.State, Inv ψ → (ofPolicyShaved P).GateWorkspaceCleanState qs G hws ψ →
    ‖LowerGateClass.evalL (qs := qs) (lowerGateK P t (ofPolicyShaved P) k rho cls G hws) ψ -
        LowerGateClass.evalL (qs := qs) (sf_printed P G hws) ψ‖ ≤ budget * ‖ψ‖

/-- The ledger budget of a gate: `epsOf` of the ledger-mode kicked circuit. -/
noncomputable def sf_budget (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) : ℝ :=
  epsOf k.p (ledgerUnits (lowerGateK P t (ofPolicyShaved P) (k.withMode .ledger) rho cls G hws))

end Defs
/-! ## N1 ISO. Every `LowGate` is a global isometry.  [firm statement; the `adj` case may need the reverse law
(`evalL_apply_adj`, `LowLocality.lean`), which the workbench has] -/

section Nodes
variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- helper: inner-product preservation of every `LowGate`. -/
theorem sf_N1_inner' [GateSemanticsFacts qs] [LowerGateClass qs] (g : LowGate) :
    ∀ (ψ φ : qs.State),
    inner ℂ (LowerGateClass.evalL g ψ) (LowerGateClass.evalL g φ) = inner ℂ ψ φ := by
  induction g with
  | id => intro ψ φ; simp [LowerGateClass.evalL_id]
  | seq U V ihU ihV => intro ψ φ; simp only [LowerGateClass.evalL_seq]; rw [ihV, ihU]
  | adj U ih =>
    intro ψ φ
    have h := ih (LowerGateClass.evalL (LowGate.adj U) ψ) (LowerGateClass.evalL (LowGate.adj U) φ)
    rw [Readout.evalL_apply_adj, Readout.evalL_apply_adj] at h
    exact h.symm
  | H p =>
    intro ψ φ; simp only [LowerGateClass.evalL_H]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | X p =>
    intro ψ φ; simp only [LowerGateClass.evalL_X]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | Phase p θ => intro ψ φ; exact inner_evalL_Phase p θ ψ φ
  | CNOT a t =>
    intro ψ φ; simp only [LowerGateClass.evalL_CNOT]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | Toffoli a b t =>
    intro ψ φ; simp only [LowerGateClass.evalL_Toffoli]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | ShiftL r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_shiftL]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | ShiftR r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_shiftR]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | Negate r =>
    intro ψ φ; simp only [LowerGateClass.evalL_negate]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | AddScaled d s n k =>
    intro ψ φ; simp only [LowerGateClass.evalL_addScaled]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | zeroExtend r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_zeroExtend_id]
  | signExtend r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_signExtend]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | zeroDealloc r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_zeroDealloc_id]
  | signDealloc r n =>
    intro ψ φ; simp only [LowerGateClass.evalL_signDealloc]; exact GateSemanticsCore.inner_preserved _ ψ φ
  | RadixReverse r m =>
    intro ψ φ; simp only [LowerGateClass.evalL_radixReverse]; exact GateSemanticsCore.inner_preserved _ ψ φ

theorem sf_N1_norm [GateSemanticsFacts qs] [LowerGateClass qs] (g : LowGate) (ψ : qs.State) :
    ‖LowerGateClass.evalL g ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (LowerGateClass.evalL g ψ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, sf_N1_inner' g ψ ψ]

theorem sf_N1_inner [GateSemanticsFacts qs] [LowerGateClass qs] (g : LowGate) (ψ φ : qs.State) :
    inner ℂ (LowerGateClass.evalL g ψ) (LowerGateClass.evalL g φ) = inner ℂ ψ φ :=
  sf_N1_inner' g ψ φ

theorem sf_N2_coherent_prob [MeasureClass qs] {Circuit : Type} (evalC : Circuit → qs.State → qs.State)
    (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Reg) (r Q : ℕ) (C₁ C₂ : Circuit) (ψ₁ ψ₂ : qs.State)
    (h₁ : ‖evalC C₁ ψ₁‖ = 1) (h₂ : ‖evalC C₂ ψ₂‖ = 1) :
    probability_of_success (qs := qs) evalC T verify x r Q C₁ ψ₁ - 2 * ‖evalC C₂ ψ₂ - evalC C₁ ψ₁‖ ≤
      probability_of_success (qs := qs) evalC T verify x r Q C₂ ψ₂ := by
  have hw : ∀ o : Fin Q, 0 ≤ r_found (T := T) verify o.1 Q r ∧ r_found (T := T) verify o.1 Q r ≤ 1 := by
    intro o
    dsimp [r_found]
    by_cases h : OF_post (T := T) verify o.1 Q = r
    · simp [h]
    · simp [h]
  have := probMeas_weighted_dist (qs := qs) x Q (fun o => r_found (T := T) verify o.1 Q r)
    (evalC C₁ ψ₁) (evalC C₂ ψ₂) hw h₁ h₂
  have h3 := (abs_le.mp this).2
  unfold probability_of_success
  rw [norm_sub_rev] at h3
  linarith

theorem sf_N3_measured_prob [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (T : ℕ → ℕ)
    (verify : ℕ → Bool) (m r Q : ℕ) (hQ : Q = 2 ^ m) (u v : MState qs) (hu : Readout.l2 m u = 1) (hv : Readout.l2 m v = 1)
    (ε : ℝ) (h : Readout.l2 m (u - v) ≤ ε) :
    probability_of_success_M T verify m r Q v - 2 * ε ≤ probability_of_success_M T verify m r Q u := by
  have h1 := Readout.probability_of_success_M_ge_sub T verify m r Q hQ u v
  have h2 := Readout.sum_abs_recordProb_sub_le m u v
  rw [hu, hv] at h2
  nlinarith [Readout.l2_nonneg m (u - v)]

end Nodes

/-! ## N4 CIRC. Chord at most arc. [firm; numerically checked] -/

theorem sf_N4_aux (a b : ℚ) : ∃ d : ℚ, |d| = circDist a b ∧
    Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((Real.pi * (d : ℝ) : ℝ) : ℂ)) := by
  set m : ℤ := ⌊(a - b) / 2 + 1 / 2⌋ with hm
  refine ⟨(a - b) - 2 * (m : ℚ), rfl, ?_⟩
  rw [← Complex.exp_add]
  have h : ((Angle.toReal a : ℝ) : ℂ) * Complex.I =
      ((Angle.toReal b : ℝ) : ℂ) * Complex.I + Complex.I * ((Real.pi * (((a - b) - 2 * (m : ℚ) : ℚ) : ℝ) : ℝ) : ℂ)
        + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Angle.toReal]
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sf_N4_chord (a b : ℚ) :
    ‖Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) - Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.pi * ((circDist a b : ℚ) : ℝ) := by
  obtain ⟨d, hd, h⟩ := sf_N4_aux a b
  rw [h]
  have : Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((Real.pi * (d : ℝ) : ℝ) : ℂ)) -
      Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((Real.pi * (d : ℝ) : ℝ) : ℂ)) - 1) := by ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [← hd, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  push_cast
  exact le_rfl

theorem sf_N4_eq_of_circDist_zero (a b : ℚ) (h : circDist a b = 0) :
    Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I) = Complex.exp (((Angle.toReal b : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨d, hd, h'⟩ := sf_N4_aux a b
  rw [h] at hd
  have : d = 0 := abs_eq_zero.mp hd
  rw [h', this]
  simp

theorem sf_norm_sq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} (e : ι → E)
    (he : Orthonormal ℂ e) (a : ι → ℂ) (s : Finset ι) :
    ‖∑ i ∈ s, a i • e i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h := he.inner_sum a a s
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖∑ i ∈ s, a i • e i‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ s, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Complex.conj_mul']
  exact_mod_cast h2

theorem sf_N5_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} (e : ι → E)
    (he : Orthonormal ℂ e) (K P : E →ₗ[ℂ] E) (z w : ι → ℂ) (hK : ∀ i, K (e i) = z i • e i)
    (hP : ∀ i, P (e i) = w i • e i) (δ : ℝ) (hδ : ∀ i, ‖z i - w i‖ ≤ δ) (ψ : E)
    (hψ : ψ ∈ Submodule.span ℂ (Set.range e)) : ‖K ψ - P ψ‖ ≤ δ * ‖ψ‖ := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hψ
  obtain ⟨c, rfl⟩ := hψ
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : c = 0 := Finsupp.ext fun i => isEmptyElim i
    subst this
    simp
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ (Classical.arbitrary ι))
  unfold Finsupp.sum
  have h1 : K (∑ i ∈ c.support, c i • e i) - P (∑ i ∈ c.support, c i • e i) =
      ∑ i ∈ c.support, (c i * (z i - w i)) • e i := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hK, hP, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [h1]
  have hA := sf_norm_sq_sum e he (fun i => c i * (z i - w i)) c.support
  have hB := sf_norm_sq_sum e he (fun i => c i) c.support
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ0 (norm_nonneg _)) two_ne_zero, hA, mul_pow, hB,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hδ i) 2) (by positivity)

open scoped Classical in
theorem sf_ket_writeNat_inner {qs : QSemantics} [RegEncoding qs.Basis] (g : Reg) (k l : ℕ) (b b' : qs.Basis)
    (hk : k < 2 ^ g.width) (hl : l < 2 ^ g.width)
    (hb : ∀ q ∈ g.qubits, RegEncoding.bit q b = false) (hb' : ∀ q ∈ g.qubits, RegEncoding.bit q b' = false) :
    inner ℂ (qs.ket (RegEncoding.writeNat g k b)) (qs.ket (RegEncoding.writeNat g l b')) =
      if k = l ∧ b = b' then (1 : ℂ) else 0 := by
  by_cases h : k = l ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left (And.intro rfl rfl)]
    exact ket_inner_self qs _
  · rw [ite_eq_right h]
    apply qs.ket_inner_eq_zero_of_ne
    intro heq
    apply h
    have hk' : k < ASize g := by simpa [ASize, regSize] using hk
    have hl' : l < ASize g := by simpa [ASize, regSize] using hl
    have hkl : k = l := by
      have := congrArg (RegEncoding.toNat g) heq
      rwa [RegEncoding.toNat_writeNat_of_lt _ _ _ hk', RegEncoding.toNat_writeNat_of_lt _ _ _ hl'] at this
    refine ⟨hkl, ?_⟩
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ g.qubits
    · rw [hb q hq, hb' q hq]
    · have := congrArg (RegEncoding.bit q) heq
      rwa [RegEncoding.bit_writeNat_out _ _ _ _ hq, RegEncoding.bit_writeNat_out _ _ _ _ hq] at this

open scoped Classical in
theorem sf_grad_inner {qs : QSemantics} [RegEncoding qs.Basis] (g : Reg) (c : ℕ → ℂ) (b b' : qs.Basis)
    (hb : ∀ q ∈ g.qubits, RegEncoding.bit q b = false) (hb' : ∀ q ∈ g.qubits, RegEncoding.bit q b' = false) :
    inner ℂ (∑ k ∈ Finset.range (2 ^ g.width), c k • qs.ket (RegEncoding.writeNat g k b))
      (∑ l ∈ Finset.range (2 ^ g.width), c l • qs.ket (RegEncoding.writeNat g l b')) =
      if b = b' then ∑ k ∈ Finset.range (2 ^ g.width), (starRingEnd ℂ) (c k) * c k else 0 := by
  rw [sum_inner]
  have : ∀ k ∈ Finset.range (2 ^ g.width),
      inner ℂ (c k • qs.ket (RegEncoding.writeNat g k b))
        (∑ l ∈ Finset.range (2 ^ g.width), c l • qs.ket (RegEncoding.writeNat g l b')) =
      if b = b' then (starRingEnd ℂ) (c k) * c k else 0 := by
    intro k hk
    rw [inner_smul_left, inner_sum]
    have h2 : ∀ l ∈ Finset.range (2 ^ g.width),
        inner ℂ (qs.ket (RegEncoding.writeNat g k b)) (c l • qs.ket (RegEncoding.writeNat g l b')) =
          if l = k then (if b = b' then c k else 0) else 0 := by
      intro l hl
      rw [inner_smul_right, sf_ket_writeNat_inner g k l b b' (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) hb hb']
      by_cases hlk : l = k
      · subst hlk; by_cases hbb : b = b' <;> simp [hbb]
      · simp [hlk, Ne.symm hlk]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (Finset.range (2 ^ g.width)) k]
    rw [ite_eq_left hk]
    by_cases hbb : b = b' <;> simp [hbb]
  rw [Finset.sum_congr rfl this]
  by_cases hbb : b = b' <;> simp [hbb]

open scoped Classical in
theorem sf_grad_orthonormal {qs : QSemantics} [RegEncoding qs.Basis] (g : Reg) (c : ℕ → ℂ)
    (hc : ∑ k ∈ Finset.range (2 ^ g.width), (starRingEnd ℂ) (c k) * c k = 1) :
    Orthonormal ℂ (fun b : {b : qs.Basis // ∀ q ∈ g.qubits, RegEncoding.bit q b = false} =>
      ∑ k ∈ Finset.range (2 ^ g.width), c k • qs.ket (RegEncoding.writeNat g k b.1)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [sf_grad_inner g c i.1 j.1 i.2 j.2, hc]
  by_cases h : i = j
  · subst h; simp
  · have : i.1 ≠ j.1 := fun h' => h (Subtype.ext h')
    simp [h, this]

theorem sf_coef_sum (n : ℕ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ = (Real.sqrt (2 ^ n))⁻¹) :
    ∑ k ∈ Finset.range (2 ^ n), (starRingEnd ℂ) (c k) * c k = 1 := by
  have h1 : ∀ k, (starRingEnd ℂ) (c k) * c k = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
    intro k
    have h3 : ((Real.sqrt (2 ^ n))⁻¹) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have h2 : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) ^ 2 = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, h3]
    rw [Complex.conj_mul', hc k]
    exact h2
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem sf_grad_coef_norm (W n : ℕ) (k : ℕ) :
    ‖((Real.sqrt (2 ^ n))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)‖ =
      (Real.sqrt (2 ^ n))⁻¹ := by
  have h : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W)‖ = 1 := by
    have e : (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W : ℂ) =
        ((-2 * Real.pi * (k : ℝ) / 2 ^ W : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h, mul_one]
  simp

theorem sf_N5_catState_orthonormal {qs : QSemantics} [RegEncoding qs.Basis] (f : Form) (p : KParams) (lay : KLayout)
    (hfit : LayoutFits f p lay) :
    Orthonormal ℂ (fun b : {b : qs.Basis // ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false} =>
      catState qs f p lay b.1) := by
  classical
  cases f with
  | b2r m =>
    obtain ⟨_, _, hw, _⟩ := hfit
    have hc : ∑ k ∈ Finset.range (2 ^ lay.cat.width),
        (starRingEnd ℂ) (((Real.sqrt (2 ^ p.W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ))
          * ((Real.sqrt (2 ^ p.W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ) = 1 := by
      rw [hw]
      exact sf_coef_sum p.W (fun k => ((Real.sqrt (2 ^ p.W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ))
        (fun k => sf_grad_coef_norm p.W p.W k)
    have key := sf_grad_orthonormal (qs := qs) lay.cat
      (fun k => ((Real.sqrt (2 ^ p.W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ)) hc
    rw [hw] at key
    exact key
  | b2u =>
    have hc := sf_coef_sum lay.cat.width
      (fun k => ((Real.sqrt (2 ^ lay.cat.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ))
      (fun k => sf_grad_coef_norm p.W lay.cat.width k)
    exact sf_grad_orthonormal (qs := qs) lay.cat
      (fun k => ((Real.sqrt (2 ^ lay.cat.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ)) hc
  | b3 =>
    rw [orthonormal_iff_ite]
    intro i j
    show inner ℂ (qs.ket i.1) (qs.ket j.1) = _
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl]; exact ket_inner_self qs _
    · have : i.1 ≠ j.1 := fun h' => h (Subtype.ext h')
      rw [ite_eq_right h]; exact qs.ket_inner_eq_zero_of_ne this
/-! ## N6 ATT. The catalyst is a tensor factor. -/

section N6

variable {qs : QSemantics} [RegEncoding qs.Basis]

end N6

/-! ## N7 FOOT. Footprints and never-written qubits. -/

open Gate Operations Readout in
theorem sf_ppu_foot (L : PhaseProductLowerer) (hF : Footprint L) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hws : L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1)) :
    ∀ p ∈ (lowerGateRec (L.phaseProdUsingPlan phi ws)).lowFootprint,
      p ∈ (Gate.PhaseProdUsing phi x z ws).qubitSupport := by
  intro p hp
  have hmid := hF.low phi _ _ hws
  simp only [phaseProdUsingPlan, lowerGateRec, LowGate.lowFootprint, Finset.mem_union] at hp
  simp only [Gate.PhaseProdUsing, Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq]
  rcases hp with h | h | h | h | h
  · exact Or.inl (mem_owned_of_grow' h)
  · exact Or.inr (Or.inl (mem_owned_of_grow' h))
  · have h2 := hmid p h
    simp only [Gate.qubitSupport, Set.mem_ofPred_eq] at h2
    exact Or.inr (Or.inr (Or.inl h2))
  · simp at h
  · simp at h

open Gate Operations Readout in
theorem sf_qftPlan_foot (L : PhaseProductLowerer) (hF : Footprint L) :
    ∀ (n : ℕ) (r xW zW : Reg) (h : L.QFTWorkspaceOK r xW zW), regSize r ≤ n →
      ∀ p ∈ (lowerQFTPlan (L.qftPlan r xW zW h)).lowFootprint,
        p ∈ r.qubits ∨ p ∈ xW.qubits ∨ p ∈ zW.qubits := by
  intro n
  induction n with
  | zero =>
    intro r xW zW h hn p hp
    have hzero : regSize r = 0 := by omega
    have hpl : lowerQFTPlan (L.qftPlan r xW zW h) = LowGate.id := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, ↓reduceDIte]; rfl
    rw [hpl] at hp
    simp [LowGate.lowFootprint] at hp
  | succ n ih =>
    intro r xW zW h hn p hp
    by_cases hzero : regSize r = 0
    · have hpl : lowerQFTPlan (L.qftPlan r xW zW h) = LowGate.id := by
        rw [PhaseProductLowerer.qftPlan]; simp only [hzero, ↓reduceDIte]; rfl
      rw [hpl] at hp
      simp [LowGate.lowFootprint] at hp
    by_cases hone : regSize r = 1
    · have hpl : lowerQFTPlan (L.qftPlan r xW zW h)
          = LowGate.H (r.lowQubit (by omega)) := by
        rw [PhaseProductLowerer.qftPlan]; simp only [hone, ↓reduceDIte]; rfl
      rw [hpl] at hp
      simp only [LowGate.lowFootprint, Finset.mem_singleton] at hp
      subst hp
      exact Or.inl (List.get_mem _ _)
    have hlarge : 2 ≤ regSize r := by omega
    set ws : Gate.PhaseProdWorkspace (leftReg r) (rightReg r) := h.phaseWorkspace hlarge with hws
    have hphase : L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := by
      simpa [ws] using QFTWorkspaceOKOf.signedWorkspaceOKOf h hlarge
    have hpl : lowerQFTPlan (L.qftPlan r xW zW h)
        = (lowerQFTPlan (L.qftPlan (rightReg r) xW zW (h.right hlarge)) ;;
            lowerGateRec (L.phaseProdUsingPlan (qftPhi (regSize r)) ws) ;;
            lowerQFTPlan (L.qftPlan (leftReg r) xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r (regSize r / 2)) := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hR : ∀ p, p ∈ (rightReg r).qubits → p ∈ r.qubits := fun p h => List.mem_of_mem_drop h
    have hL : ∀ p, p ∈ (leftReg r).qubits → p ∈ r.qubits := fun p h => List.mem_of_mem_take h
    rw [hpl] at hp
    simp only [LowGate.lowFootprint, Finset.mem_union] at hp
    rcases hp with hp | hp | hp | hp
    · rcases ih (rightReg r) xW zW (h.right hlarge) (by rw [regSize_rightReg]; omega) p hp with
        h1 | h1 | h1
      · exact Or.inl (hR p h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · rcases support_PhaseProdUsing _ ws p (sf_ppu_foot L hF _ ws hphase p hp) with
        h1 | h1 | h1 | h1
      · exact Or.inl (hL p h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (hR p h1)
      · exact Or.inr (Or.inr h1)
    · rcases ih (leftReg r) xW zW (h.left hlarge) (by rw [regSize_leftReg]; omega) p hp with
        h1 | h1 | h1
      · exact Or.inl (hL p h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    · simp only [List.mem_toFinset] at hp
      exact Or.inl hp

open Gate Operations Readout in
theorem sf_lowerQFT_foot (L : PhaseProductLowerer) (hF : Footprint L) (r : ExtReg) (h : L.QFTReserveOK r) :
    ∀ p ∈ (L.lowerQFT r h).lowFootprint, p ∈ r.ownedQubits := by
  intro p hp
  rcases sf_qftPlan_foot L hF _ r.active _ _ h.explicitWorkspace le_rfl p hp with h1 | h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (List.mem_of_mem_take h1)
  · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h1))

open Gate Operations Readout in
theorem sf_lowerGate_foot (L : PhaseProductLowerer) (hF : Footprint L) :
    ∀ (G : Gate) (h : L.GateWorkspaceOK G),
      (↑(L.lowerGate G h).lowFootprint : Set ℕ) ⊆ G.qubitSupport := by
  have hown : ∀ (e : ExtReg) (q : ℕ), q ∈ e.active.qubits → q ∈ e.ownedQubits :=
    fun e q h => List.mem_append_left _ h
  intro G
  induction G with
  | id => intro _; simp [PhaseProductLowerer.lowerGate, LowGate.lowFootprint]
  | seq U V ihU ihV =>
      intro h q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, Finset.coe_union, Set.mem_union] at hq
      rcases hq with hq | hq
      · exact Or.inl (ihU h.1 hq)
      · exact Or.inr (ihV h.2 hq)
  | adj U ih => intro h; exact ih h
  | H _ | X _ =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, Finset.coe_singleton] at hq
      exact hq
  | CNOT a b =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, Finset.coe_insert,
        Finset.coe_singleton] at hq
      exact hq
  | Toffoli a b t =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, Finset.coe_insert,
        Finset.coe_singleton] at hq
      exact hq
  | QFT r => intro h q hq; exact sf_lowerQFT_foot L hF r h q hq
  | SignedPhaseProd phi x z => intro h q hq; exact hF.low phi x z h q hq
  | CSignedPhaseProd ctrl phi x z => intro h q hq; exact hF.clow ctrl phi x z h q hq
  | CmpGeConst N d s f => intro h q hq; exact cmpGe_lowFootprint_subset N d s f h hq
  | CSubConst N d s f => intro h q hq; exact cSub_lowFootprint_subset N d s f h hq
  | RadixReverse r m =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, Finset.mem_coe, List.mem_toFinset] at hq
      exact hq
  | ShiftL r n | ShiftR r n | Negate r =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, extRegActiveQubits,
        Finset.mem_coe, List.mem_toFinset] at hq
      exact hown r q hq
  | AddScaled d s b n =>
      intro _ q hq
      simp only [PhaseProductLowerer.lowerGate, LowGate.lowFootprint, extRegActiveQubits,
        Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset] at hq
      rcases hq with hq | hq
      · exact Or.inl (hown d q hq)
      · exact Or.inr (hown s q hq)
  | zeroExtend r n | signExtend r n | signDealloc r n =>
      intro _ q hq
      exact mem_owned_of_grow' hq
  | zeroDealloc r n =>
      intro _ q hq
      simp [PhaseProductLowerer.lowerGate, LowGate.lowFootprint] at hq
  | idealCtrlModMul _ _ _ _ => intro h; exact h.elim

theorem sf_N7_printed_footprint (P : ShorLoweringPolicy) (G : Gate) (h : (ofPolicyShaved P).GateWorkspaceOK G) :
    (↑((ofPolicyShaved P).lowerGate G h).lowFootprint : Set ℕ) ⊆ G.qubitSupport :=
  sf_lowerGate_foot _ (ofPolicyShavedFacts P).footprint G h
theorem sf_interval_ge {lo n q : ℕ} (h : q ∈ (Reg.interval lo n).qubits) : lo ≤ q := by
  simp only [Reg.interval, List.mem_map, List.mem_range] at h
  obtain ⟨i, _, rfl⟩ := h
  omega

theorem sf_runLayout_ge (σ : KScopes) (p : KParams) (base : ℕ) (tHost : Option ℕ) :
    (∀ q ∈ (runLayout σ p base tHost).cat.qubits ++ (runLayout σ p base tHost).car.qubits, base ≤ q) ∧
      base ≤ (runLayout σ p base tHost).tIdle := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [runLayout, KLayout.above, List.mem_append] at hq
    rcases hq with hq | hq
    · exact sf_interval_ge hq
    · have := sf_interval_ge hq
      omega
  · simp only [runLayout, KLayout.above]
    omega

theorem sf_N7_layout_semiclassical (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (g : Gate)
    (_hg : ∀ q ∈ g.qubitSupport, q ≤ layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout
      (ofPolicyShaved P) inst m)) :
    ∀ q ∈ (j5SemiclassicalRun P σ p inst m).lay.cat.qubits ++ (j5SemiclassicalRun P σ p inst m).lay.car.qubits,
      layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q := by
  intro q hq
  exact (sf_runLayout_ge σ p _ _).1 q hq

open Gate Operations Readout in
theorem sf_steps_support (a N : ℕ) (data work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) :
    ∀ (ctrls : List ℕ) (e : ℕ) (S : Set ℕ), (∀ c ∈ ctrls, c ∈ S) →
      (modExpApproxStepsValid a N data work scratch flag hw hs4 e ctrls).qubitSupport ⊆
        S ∪ {q | q ∈ data.ownedQubits ∨ q ∈ work.ownedQubits ∨ q ∈ scratch.ownedQubits ∨ q = flag} := by
  intro ctrls
  induction ctrls with
  | nil => intro e S _; simp [modExpApproxStepsValid, Gate.qubitSupport]
  | cons c cs ih =>
    intro e S hS
    simp only [modExpApproxStepsValid, Gate.qubitSupport, Set.union_subset_iff]
    refine ⟨?_, ih (e + 1) S (fun c' hc' => hS c' (List.mem_cons_of_mem _ hc'))⟩
    intro q hq
    rcases cmodMul_qubitSupport (c := c) ((a ^ 2 ^ e) % N) N hw hs4 hq with h | h | h | h | h
    · exact Or.inl (h ▸ hS c (List.mem_cons_self ..))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

open Gate Operations Readout in
theorem sf_oFA_support (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (orderFindingApprox a N x y work scratch flag hw hs4).qubitSupport ⊆
      {q | q ∈ x.ownedQubits ∨ q ∈ y.ownedQubits ∨ q ∈ work.ownedQubits ∨ q ∈ scratch.ownedQubits ∨
        q = flag} := by
  intro q hq
  simp only [orderFindingApprox, Gate.qubitSupport, IQFT, Set.mem_union] at hq
  rcases hq with hq | hq | hq | hq
  · exact Or.inl (List.mem_append_left _ (H_reg_qubitSupport _ hq))
  · exact Or.inr (Or.inl (List.mem_append_left _ (initY1_qubitSupport _ hq)))
  · have := sf_steps_support a N y work scratch flag hw hs4 x.active.qubits 0 {q | q ∈ x.ownedQubits}
      (fun c hc => List.mem_append_left _ hc) hq
    rcases this with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inl hq

theorem sf_foldl_max_ge (q : ℕ) : ∀ (l : List ℕ) (acc : ℕ), q ∈ l → q ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc h; simp at h
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : q ≤ max acc q := le_max_right _ _
      have h2 : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b := by
        intro l
        induction l with
        | nil => intro b; simp
        | cons c l ih2 => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih2 _)
      exact le_trans this (h2 l _)
    · exact ih _ h

theorem sf_layoutTop_gt (RL : _root_.Shor.Reference.ReferenceShorLayout) (q : ℕ)
    (h1 : q ∈ RL.x.ownedQubits ∨ q ∈ RL.data.ownedQubits ∨ q ∈ RL.work.ownedQubits ∨
      q ∈ RL.scratch.ownedQubits ∨ q = RL.flag) : q < layoutTop RL := by
  have key : ∀ l : List ℕ, q ∈ l → q < 1 + l.foldl max 0 := fun l hl => by
    have := sf_foldl_max_ge q l 0 hl
    omega
  refine key _ ?_
  simp only [ExtReg.ownedQubits, List.mem_append] at h1
  simp only [List.mem_append, List.mem_singleton]
  rcases h1 with h1 | h1 | h1 | h1 | h1
  all_goals tauto

theorem sf_N7_layout_AF (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) :
    (∀ q ∈ h.gate.qubitSupport, q < layoutTop (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m)) ∧
    (∀ q ∈ (j5CoherentRun P σ p inst m).lay.cat.qubits ++ (j5CoherentRun P σ p inst m).lay.car.qubits,
        layoutTop (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) ≤ q) ∧
    layoutTop (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) ≤ (j5CoherentRun P σ p inst m).lay.tIdle := by
  refine ⟨?_, (sf_runLayout_ge σ p _ _).1, (sf_runLayout_ge σ p _ _).2⟩
  intro q hq
  exact sf_layoutTop_gt (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) q
    (sf_oFA_support _ _ _ _ _ _ _ _ _ hq)

/-! ## N8 WIDTH. Size, scopes, relabel. -/

theorem sf_regSize_grow_le (e : ExtReg) : regSize (e.grow 1).active ≤ regSize e.active + 1 := by
  simp only [regSize, ExtReg.grow, Reg.append, Reg.width, ExtReg.newBits, Reg.take, List.length_append]
  have := List.length_take_le 1 e.reserve.qubits
  omega

theorem sf_log2_lt (n k : ℕ) (hk : 0 < k) (hn : n < 2 ^ k) : Nat.log2 n < k := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using hk
  · exact (Nat.log2_lt (by omega)).2 hn

theorem sf_ref_widths (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) :
    Reference.referenceXWidth inst < 2 ^ 22 ∧ Reference.referenceDataWidth inst < 2 ^ 21 ∧
    Reference.referenceWorkWidth inst m < 2 ^ 23 ∧ Reference.referenceScratchWidth inst m < 2 ^ 24 := by
  obtain ⟨hN, hm⟩ := hK
  have h20 : 2 ^ 20 = 1048576 := by norm_num
  have hpow : (2 : ℕ) ^ (2 ^ 21 + 1) = 2 * (2 ^ (2 ^ 20)) ^ 2 := by
    rw [← pow_mul, pow_succ, Nat.mul_comm (2 ^ (2 ^ 21)) 2, show (2 : ℕ) ^ 20 * 2 = 2 ^ 21 by norm_num]
  have hN2 : inst.N ^ 2 < (2 ^ (2 ^ 20)) ^ 2 := Nat.pow_lt_pow_left hN (by norm_num)
  have hx : Reference.referenceXWidth inst < 2 ^ 21 + 1 := by
    unfold Reference.referenceXWidth
    apply sf_log2_lt _ _ (by positivity)
    rw [hpow]; omega
  have hd : Reference.referenceDataWidth inst < 2 ^ 20 + 1 := by
    unfold Reference.referenceDataWidth
    apply sf_log2_lt _ _ (by positivity)
    rw [pow_succ]; omega
  have hb : Nat.log2 (inst.N + 1) < 2 ^ 20 + 1 := by
    apply sf_log2_lt _ _ (by positivity)
    rw [pow_succ]; omega
  have hc : Reference.algorithm1ExtraBitsNat m ≤ 2 ^ 21 + 2 := by
    unfold Reference.algorithm1ExtraBitsNat
    have : Nat.clog 2 ((m + 7) ^ 2) ≤ 2 ^ 21 + 2 := by
      apply Nat.clog_le_of_le_pow
      have h6 : 6 ≤ 2 ^ (2 ^ 20) := by
        calc 6 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (2 ^ 20) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have h7 : m + 7 ≤ 2 ^ (2 ^ 20 + 1) := by rw [pow_succ]; omega
      calc (m + 7) ^ 2 ≤ (2 ^ (2 ^ 20 + 1)) ^ 2 := Nat.pow_le_pow_left h7 2
        _ = 2 ^ (2 ^ 21 + 2) := by rw [← pow_mul]; congr 1
    omega
  have hw : Reference.referenceWorkWidth inst m < 2 ^ 23 := by
    unfold Reference.referenceWorkWidth
    omega
  refine ⟨by omega, by omega, hw, ?_⟩
  unfold Reference.referenceScratchWidth
  have hw' := hw
  unfold Reference.referenceWorkWidth at hw'
  rw [max_def]; split_ifs <;> omega

theorem sf_interval_width (lo n : ℕ) : (Reg.interval lo n).width = n := by
  simp [Reg.width, Reg.interval]

theorem sf_interval_disjoint (lo n m : ℕ) : Shor.Disjoint (Reg.interval lo n) (Reg.interval (lo + n) m) := by
  unfold Shor.Disjoint
  rw [List.disjoint_left]
  intro a ha hb
  simp [Reg.interval] at ha hb
  omega

/-- N8a: `KickSizeOK` gives every register width below `bigMstar`. [firm statement; the arithmetic is
`log2 N < 2^20`, so widths are at most about `2^21 + 64`] -/
theorem sf_N8_widths (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) (hK : KickSizeOK inst m) :
    sf_widthsOK (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ∧
    sf_widthsOK (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) := by
  obtain ⟨hx, hd, hw, hs⟩ := sf_ref_widths inst m hK
  have hb : (2 : ℕ) ^ 24 + 1 < bigMstar := by unfold bigMstar; norm_num
  have hI : ∀ lo n : ℕ, regSize (Reg.interval lo n) = n := fun lo n => sf_interval_width lo n
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · have := sf_regSize_grow_le (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data
      have h2 : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data.active
          < 2 ^ 21 := by
        show regSize (Reg.interval _ _) < _
        rw [hI]; omega
      omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · have := sf_regSize_grow_le (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m).data
      have h2 : regSize (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m).data.active
          < 2 ^ 21 := by
        show regSize (Reg.interval _ _) < _
        rw [hI]; omega
      omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega
    · show regSize (Reg.interval _ _) < _
      rw [hI]; omega

/-- N8b: every kicked scope of the run fits the run layout, after the mixed-run relabel. [firm statement] -/
theorem sf_N8_layoutFits (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (base : ℕ) (tHost : Option ℕ)
    (s : KScope) (f : Form) (hs : σ s = some f) :
    LayoutFits (sf_relabel σ f) p (runLayout σ p base tHost) := by
  obtain ⟨h4, h64⟩ := hσ
  have hmem : s ∈ KScope.all := by cases s <;> simp [KScope.all]
  have hdisj : Shor.Disjoint (runLayout σ p base tHost).cat (runLayout σ p base tHost).car := by
    simp only [runLayout, KLayout.above]
    exact sf_interval_disjoint _ _ _
  have hb2 : f ≠ .b3 → σ s = some .b2u ∨ ∃ k, σ s = some (.b2r k) := by
    intro hf
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => exact Or.inl hs
    | b2r k => exact Or.inr ⟨k, hs⟩
  have hr : ∀ k, f = .b2r k → σ.anyB2r = true := by
    intro k hk
    simp only [KScopes.anyB2r, List.any_eq_true]
    exact ⟨s, hmem, by simp [hs, hk]⟩
  unfold LayoutFits
  refine ⟨h4, hdisj, ?_⟩
  have hex : ∀ g : Form, σ s = some g → g ≠ .b3 →
      (KScope.all.any fun s => match σ s with | some (.b2u) | some (.b2r _) => true | _ => false) = true := by
    intro g hg hne
    simp only [List.any_eq_true]
    refine ⟨s, hmem, ?_⟩
    cases g with
    | b3 => exact absurd rfl hne
    | b2u => simp [hg]
    | b2r k => simp [hg]
  have hr' : σ.anyB2r = true → f ≠ .b3 →
      runLayout σ p base tHost = KLayout.above base p.W (p.W - 2) tHost := by
    intro h1 h2; have h3 := hex f hs h2; unfold runLayout; dsimp only
    split_ifs
    all_goals first | rfl | (exfalso; rename_i hc; exact absurd hc (by rw [Bool.not_eq_true, Bool.not_eq_eq_eq_not]; exact h3))
  have hu : ¬ σ.anyB2r = true → f ≠ .b3 →
      runLayout σ p base tHost = KLayout.above base (p.W - 3) (p.W - 3) tHost := by
    intro h1 h2; have h3 := hex f hs h2; unfold runLayout; dsimp only
    split_ifs
    all_goals first | rfl | (exfalso; rename_i hc; exact absurd hc (by rw [Bool.not_eq_true, Bool.not_eq_eq_eq_not]; exact h3))
  cases f with
  | b3 => simp [sf_relabel]
  | b2r k =>
    have h1 := hr k rfl
    have h2 : Form.b2r k ≠ .b3 := by simp
    simp only [sf_relabel, hr' h1 h2, KLayout.above, sf_interval_width]
    exact ⟨trivial, le_refl _⟩
  | b2u =>
    have h2 : Form.b2u ≠ .b3 := by simp
    by_cases h1 : σ.anyB2r = true
    · simp only [sf_relabel, h1, hr' h1 h2, KLayout.above, sf_interval_width]
      exact ⟨trivial, le_refl _⟩
    · simp only [sf_relabel, h1, hu h1 h2, KLayout.above, sf_interval_width]
      simp

/-- N8c: the relabel changes neither configuration nor realisation nor allowance. [firm statement] -/
theorem sf_N8_relabel_same (σ : KScopes) (p : KParams) (lay : KLayout) (tc : ℕ) (f : Form) (ops : List KOp) :
    (sf_relabel σ f).config p tc = f.config p tc ∧ (sf_relabel σ f).realisation p lay = f.realisation p lay ∧
      allowance (sf_relabel σ f) p ops = allowance f p ops := by
  cases f <;> simp [sf_relabel]
  split <;> simp [Form.config, Form.mstar, Form.realisation, allowance, bigMstar]

/-! ## N9 SKEL. Skeleton equalities. -/

theorem sf_lowerGate_opsGate (L : PhaseProductLowerer) (ops : List AF.Op) (h : L.GateWorkspaceOK (AF.opsGate ops)) :
    L.lowerGate (AF.opsGate ops) h = AF.lowerOps L ops := by
  induction ops with
  | nil => simp [AF.opsGate, AF.lowerOps, PhaseProductLowerer.lowerGate, LowGate.sequence]
  | cons o os ih =>
    have e : AF.lowerOps L (o :: os) = AF.opLow L o ;; AF.lowerOps L os := by
      simp [AF.lowerOps, LowGate.sequence]
    rw [e, ← ih h.2]
    simp only [AF.opsGate, PhaseProductLowerer.lowerGate]
    congr 1
    cases o <;> rfl

theorem sf_macroSite_eq (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) (G : Gate) :
    AF.macroSite? f cf G = (macroArgs? G).map (fun a =>
      match a.1 with | none => f a.2.1 a.2.2.1 a.2.2.2 | some c => cf c a.2.1 a.2.2.1 a.2.2.2) := by
  cases G <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i U V
  cases U <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i xe n₁
  cases V <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i V1 V2
  cases V1 <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i ze n₂
  cases V2 <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i core R
  cases R <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i D E
  cases D <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i ze' n₃
  cases E <;> try (simp [macroArgs?, AF.macroSite?]; done)
  rename_i xe' n₄
  by_cases hc : n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 ∧ n₄ = 1 ∧ ze' = ze ∧ xe' = xe
  · cases core <;> try simp [macroArgs?, AF.macroSite?, hc]
  · simp [macroArgs?, AF.macroSite?, hc]

/-- the strip site of a macro occurrence -/
def sf_stripSite (ctrl : Option ℕ) (phi : Angle) (x z : Reg) : Gate :=
  match ctrl with | none => AF.stripUsingGate 1 phi x z | some c => AF.cStripUsingGate 1 c phi x z

theorem sf_N9_unkicked_aux (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (hσ : ∀ s, k.σ s = none)
    (cls : Classifier) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (h' : (ofPolicyShaved P).GateWorkspaceOK (AF.fullBoardAF 1 G)) :
    lowerGateK P t (ofPolicyShaved P) k 1 cls G hws = (ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 G) h' := by
  induction G with
  | seq U V ihU ihV =>
    cases hm : macroArgs? (Gate.seq U V) with
    | none =>
      have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V) = none := by
        rw [sf_macroSite_eq, hm]; rfl
      have e : AF.fullBoardAF 1 (Gate.seq U V) = Gate.seq (AF.fullBoardAF 1 U) (AF.fullBoardAF 1 V) := by
        simp [AF.fullBoardAF, AF.unextendBy, hn]
      rw [PhaseProductLowerer.lowerGate_congr _ e h' (by rw [← e]; exact h')]
      have hh : (ofPolicyShaved P).GateWorkspaceOK (Gate.seq (AF.fullBoardAF 1 U) (AF.fullBoardAF 1 V)) := by
        rw [← e]; exact h'
      simp only [lowerGateK, hm, PhaseProductLowerer.lowerGate]
      rw [ihU hws.1 hh.1, ihV hws.2 hh.2]
    | some a =>
      obtain ⟨ctrl, phi, x, z⟩ := a
      have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V) =
          some (sf_stripSite ctrl phi x z) := by
        have := sf_macroSite_eq (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V)
        rw [hm] at this
        simpa [sf_stripSite] using this
      have e : AF.fullBoardAF 1 (Gate.seq U V) = sf_stripSite ctrl phi x z := by
        simp [AF.fullBoardAF, AF.unextendBy, hn]
      rw [PhaseProductLowerer.lowerGate_congr _ e h' (by rw [← e]; exact h')]
      have e2 : ∀ h'', (ofPolicyShaved P).lowerGate (sf_stripSite ctrl phi x z) h'' =
          AF.lowerOps (ofPolicyShaved P) (AF.stripOps 1 ctrl phi x z false false) := by
        intro h''
        cases ctrl with
        | none => exact sf_lowerGate_opsGate _ _ h''
        | some c => exact sf_lowerGate_opsGate _ _ h''
      rw [e2]
      simp only [lowerGateK, hm]
      cases hc : cls.site ctrl x z with
      | none => rfl
      | some s => simp [siteS, hσ s]
  | adj U ih =>
    have e : AF.fullBoardAF 1 (Gate.adj U) = Gate.adj (AF.fullBoardAF 1 U) := rfl
    rw [PhaseProductLowerer.lowerGate_congr _ e h' (by rw [← e]; exact h')]
    simp only [lowerGateK, PhaseProductLowerer.lowerGate]
    rw [ih hws (by rw [e] at h'; exact h')]
  | QFT r =>
    simp only [lowerGateK]
    cases hc : cls.qft r with
    | none => rfl
    | some s => simp [lowerQFTK, hσ s]; rfl
  | SignedPhaseProd phi x z =>
    simp only [lowerGateK]
    cases hc : cls.prod none x z with
    | none => rfl
    | some s => simp [prodS, hσ s]; rfl
  | CSignedPhaseProd c phi x z =>
    simp only [lowerGateK]
    cases hc : cls.prod (some c) x z with
    | none => rfl
    | some s => simp [prodC, hσ s]; rfl
  | _ => rfl

/-- N9a: with no kicked scope the kicked circuit is the printed circuit, gate by gate. [GUESS on exact form: relies
on `lowerOps L (stripOps ..)` = lowered `stripUsingGate` (N9d) and the `macroArgs?`/`macroSite?` pattern
coincidence; may need `Classifier` hypothesis only through `cls.site` returning scopes with `σ s = none`] -/
theorem sf_N9_unkicked (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (hσ : ∀ s, k.σ s = none)
    (cls : Classifier) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) :
    lowerGateK P t (ofPolicyShaved P) k 1 cls G hws = (ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 G)
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_N9_unkicked_aux P t k hσ cls G hws _

/-- N9b: the QFT with no kicked scope. [firm statement] -/
theorem sf_N9_qft_unkicked (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (s : KScope)
    (hσ : k.σ s = none) (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) :
    lowerQFTK P t (ofPolicyShaved P) k s r h = (ofPolicyShaved P).lowerQFT r h := by
  simp [lowerQFTK, hσ]

/-- N9c: the macro site stream is mode-independent: the ledger and gadget circuits of a site have the same ops
(only the realisation differs). [firm statement, by definitional unfolding of `siteS`] -/
theorem sf_N9_site_ops_mode (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (md : KMode) :
    siteS P t (ofPolicyShaved P) (k.withMode md) rho s ctrl phi x z =
      (let g := siteK P t ((k.withMode md).real f) (f.config k.p (if ctrl.isSome then k.lay.t else k.lay.tIdle))
          rho ctrl phi x z
       if ctrl.isSome then (k.withMode md).tWindow g else g) := by
  simp [siteS, KRun.withMode, hf]

/-! ## N10 SITE. Site-level error. -/

section N10

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- `evalL g` as a linear map. -/
noncomputable def sf_evalLin (g : LowGate) : qs.State →ₗ[ℂ] qs.State where
  toFun := LowerGateClass.evalL (qs := qs) g
  map_add' := LowerGateClass.evalL_add g
  map_smul' := LowerGateClass.evalL_smul g


theorem sf_valOn_false (R : Reg) (s : ℕ → Bool) : KickForm.valOn R false s = ((AF.uval R s : ℤ) : ℚ) := by
  have h1 : KickForm.valOn R false s = ((AF11.SFB.sf_valZ R.qubits false s : ℤ) : ℚ) := by
    have hw : R.width = R.qubits.length := rfl
    simp only [KickForm.valOn, AF11.SFB.sf_valZ, hw, Int.cast_list_sum, List.map_map, Function.comp_def]
    congr 2
    funext i
    split_ifs <;> simp
  rw [h1, AF11.SFB.sf_valZ_eq_Lam]
  have := AF.lin_facts_wt R.qubits false s
  simp only [Bool.false_eq_true, ite_false] at this
  rw [this]
  rfl

theorem sf_toNat_congr {B : Type*} [RegEncoding B] (r : Reg) (b b' : B)
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = RegEncoding.bit q b') :
    RegEncoding.toNat r b = RegEncoding.toNat r b' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < regSize r
  · have h1 := RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩
    have h2 := RegEncoding.bit_eq_testBit_toNat r b' ⟨i, hi⟩
    rw [← h1, ← h2]
    exact h _ (List.get_mem _ _)
  · replace hi := not_lt.mp hi
    have hl : ∀ c : B, (RegEncoding.toNat r c).testBit i = false := by
      intro c
      apply Nat.testBit_lt_two_pow
      calc RegEncoding.toNat r c < ASize r := RegEncoding.toNat_lt_ASize r c
        _ = 2 ^ regSize r := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [hl, hl]

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem sf_catState_diag (f : Form) (p : KParams) (lay : KLayout) (b : qs.Basis)
    (T : qs.State →ₗ[ℂ] qs.State) (θ : ℂ)
    (hk : ∀ b' : qs.Basis, (∀ q, q ∉ lay.cat.qubits → RegEncoding.bit q b' = RegEncoding.bit q b) →
      T (qs.ket b') = θ • qs.ket b') :
    T (catState qs f p lay b) = θ • catState qs f p lay b := by
  cases f with
  | b3 => exact hk b (fun _ _ => rfl)
  | b2r m =>
    simp only [catState, Kick.gradient, map_sum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hk _ (fun q hq => RegEncoding.bit_writeNat_out _ _ _ _ hq), smul_comm]
  | b2u =>
    simp only [catState, Kick.gradientLow, map_sum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hk _ (fun q hq => RegEncoding.bit_writeNat_out _ _ _ _ hq), smul_comm]

theorem sf_evalL_lowerOps (P : ShorLoweringPolicy) (hP : P.Admissible) (ctrl : Option ℕ) (X Z : Reg)
    (hd : Disjoint X Z) (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    ∀ ops : List AF.Op, (∀ o ∈ ops, AF.OpOKD X Z ctrl o) → ∀ ψ : qs.State,
      LowerGateClass.evalL (qs := qs) (AF.lowerOps (ofPolicyShaved P) ops) ψ =
        qs.eval (AF.opsGate ops) ψ := by
  have hN : (ofPolicyShaved P).need = AF.zeroNeed := PhaseProductLowerer.ofPolicyShaved_need P
  intro ops
  induction ops with
  | nil =>
    intro _ ψ
    simp [AF.lowerOps, LowGate.sequence, AF.opsGate, LowerGateClass.evalL_id, qs.eval_id]
  | cons o os ih =>
    intro hg ψ
    have ho := hg o (by simp)
    have hos : ∀ o' ∈ os, AF.OpOKD X Z ctrl o' := fun o' h => hg o' (by simp [h])
    have e1 : AF.lowerOps (ofPolicyShaved P) (o :: os) = AF.opLow (ofPolicyShaved P) o ;; AF.lowerOps (ofPolicyShaved P) os := by
      simp [AF.lowerOps, LowGate.sequence]
    rw [e1, LowerGateClass.evalL_seq]
    have e2 : AF.opsGate (o :: os) = o.gate ;; AF.opsGate os := rfl
    rw [e2, qs.eval_seq]
    have hws := AF.op_wsOK (ofPolicyShaved P) hN ctrl X Z hd hc o ho
    have h1 : LowerGateClass.evalL (qs := qs) (AF.opLow (ofPolicyShaved P) o) ψ
        = qs.eval o.gate ψ := by
      cases o with
      | cnot c t => exact ho.elim
      | tof a b t => exact ho.elim
      | tap θ a b =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs (ofPolicyShaved P) hP θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | ctap θ c a b =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct qs (ofPolicyShaved P) hP c θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | child l θ Pr Qr =>
        exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs (ofPolicyShaved P) hP θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
      | cchild l c θ Pr Qr =>
        exact PhaseProductLowerer.lowerCSignedPhaseProd_correct qs (ofPolicyShaved P) hP c θ _ _ ψ hws
          (AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl))
    rw [h1, ih hos]

theorem sf_N10_printed_diag (P : ShorLoweringPolicy) (hP : P.Admissible) (f : Form) (p : KParams) (lay : KLayout)
    (ctrl : Option ℕ)
    (phi : Angle) (x z : Reg) (b : qs.Basis) (hxz : Disjoint x z)
    (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (hap : ∀ q, q ∈ x.qubits ∨ q ∈ z.qubits ∨ ctrl = some q → q ∉ lay.cat.qubits) :
    LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false))
        (catState qs f p lay b) =
      Complex.exp (((Angle.toReal (usingPhase ctrl phi x z b) : ℝ) : ℂ) * Complex.I) • catState qs f p lay b := by
  have hev := sf_evalL_lowerOps (qs := qs) P hP ctrl x z hxz hc _ (AF.stripOps_okd 1 ctrl phi x z false false)
  refine sf_catState_diag f p lay b (sf_evalLin (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false)))
    _ ?_
  intro b' hb'
  show LowerGateClass.evalL (qs := qs) _ (qs.ket b') = _
  rw [hev]
  have hx : RegEncoding.toNat x b' = RegEncoding.toNat x b :=
    sf_toNat_congr x b' b (fun q hq => hb' q (hap q (Or.inl hq)))
  have hz : RegEncoding.toNat z b' = RegEncoding.toNat z b :=
    sf_toNat_congr z b' b (fun q hq => hb' q (hap q (Or.inr (Or.inl hq))))
  have hu : ∀ R : Reg, KickForm.valOn R false (fun q => RegEncoding.bit q b) = ((RegEncoding.toNat R b : ℕ) : ℚ) := by
    intro R
    rw [sf_valOn_false, AF.uval_bits_eq_toNat]
    simp
  cases ctrl with
  | none =>
    have e1 : qs.eval (AF.opsGate (stripOps 1 none phi x z false false)) (qs.ket b') =
        qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b') :=
      AF7aH.A12_using qs 1 le_rfl phi x z hxz (qs.ket b')
    rw [e1, AF7aH.A11 qs phi x z hxz b', hx, hz]
    congr 2
    simp only [usingPhase, Option.all_none, ite_true, hu, Angle.toReal]
    push_cast
    ring
  | some c =>
    have hcb : RegEncoding.bit c b' = RegEncoding.bit c b := hb' c (hap c (Or.inr (Or.inr rfl)))
    have e1 : qs.eval (AF.opsGate (stripOps 1 (some c) phi x z false false)) (qs.ket b') =
        qs.eval (Gate.CPhaseProdUsingAF c phi x z) (qs.ket b') :=
      AF7aH.A12_cusing qs 1 le_rfl c phi x z hxz (hc c rfl).1 (hc c rfl).2 (qs.ket b')
    rw [e1, AF7aH.A11c qs c phi x z hxz (hc c rfl).1 (hc c rfl).2 b', hcb, hx, hz]
    cases hb : RegEncoding.bit c b
    · simp [usingPhase, hb, Angle.toReal]
    · simp only [usingPhase, Option.all_some, hb, ite_true, hu, Angle.toReal]
      congr 2
      push_cast
      ring

theorem sf_N10_site_error (hSiteD : SiteDiagStmt qs) (P : ShorLoweringPolicy) (hP : P.Admissible)
    (t : ShorLoweringTree) (k : KRun) (hmode : k.mode = .gadget) (htF : k.lay.tFresh = false) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (hfit : LayoutFits f k.p k.lay) (hw : B2uWidthsOK f x.width z.width)
    (tc : ℕ) (htc : tc = if ctrl.isSome then k.lay.t else k.lay.tIdle)
    (hph : ProdHyps (f.config k.p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (hap : ApartT k.lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z))
    (S : Set ℕ) (hS : tc ∈ S ∧ ∀ q ∈ k.lay.car.qubits, q ∈ S)
    (ψ : qs.State) (hψ : sf_CatSpan qs f k.p k.lay S ψ) :
    ‖LowerGateClass.evalL (qs := qs) (siteS P t (ofPolicyShaved P) k 1 s ctrl phi x z) ψ -
        LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false)) ψ‖ ≤
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) * ‖ψ‖ := by
  have hsite : siteS P t (ofPolicyShaved P) k 1 s ctrl phi x z =
      opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z) := by
    have hreal : k.real f = f.realisation k.p k.lay := by
      cases f <;> simp [KRun.real, Form.realisation, hmode]
    subst htc
    unfold siteS
    rw [hf]
    simp [siteK, KRun.tWindow, htF, hreal]
  rw [hsite]
  have hO := AF15.sf_ofReg_owned
  let ι := {b : qs.Basis // (∀ q ∈ S, RegEncoding.bit q b = false) ∧ ∀ q ∈ k.lay.cat.qubits, RegEncoding.bit q b = false}
  let e : ι → qs.State := fun i => catState qs f k.p k.lay i.1
  have he : Orthonormal ℂ e := by
    have := sf_N5_catState_orthonormal (qs := qs) f k.p k.lay hfit
    exact this.comp (fun i : ι => (⟨i.1, i.2.2⟩ : {b : qs.Basis // ∀ q ∈ k.lay.cat.qubits, RegEncoding.bit q b = false}))
      (fun i j h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hdiag : ∀ i : ι, ∃ zc wc : ℂ,
      LowerGateClass.evalL (qs := qs) (opsLow (f.realisation k.p k.lay) (siteOps P t (f.config k.p tc) 1 ctrl phi x z))
        (e i) = zc • e i ∧
      LowerGateClass.evalL (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false)) (e i) =
        wc • e i ∧
      ‖zc - wc‖ ≤ Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) 1 ctrl phi x z) : ℚ) : ℝ) := by
    intro i
    obtain ⟨hiS, hic⟩ := i.2
    have htcb : RegEncoding.bit tc i.1 = false := hiS tc hS.1
    have hcar : ∀ q ∈ k.lay.car.qubits, RegEncoding.bit q i.1 = false := fun q hq => hiS q (hS.2 q hq)
    obtain ⟨hK, -⟩ := hSiteD P t f k.p k.lay tc 1 ctrl phi x z i.1 hP le_rfl hfit hw hph hap htcb hcar
    obtain ⟨α, hα, hcd⟩ := hK
    obtain ⟨hod, hcc, -, -⟩ := hph
    refine ⟨_, Complex.exp (((Angle.toReal (usingPhase ctrl phi x z i.1) : ℝ) : ℂ) * Complex.I), hα, ?_, ?_⟩
    · refine sf_N10_printed_diag P hP f k.p k.lay ctrl phi x z i.1 ?_ ?_ ?_
      · unfold ExtReg.OwnedDisjoint at hod
        rw [hO, hO] at hod
        exact hod
      · intro c hc'
        have := hcc c hc'
        rw [hO, hO] at this
        exact ⟨this.1, this.2.1⟩
      · intro q hq
        refine (hap q ?_).1
        rcases hq with hq | hq | hq
        · exact Or.inl (by rw [hO]; exact hq)
        · exact Or.inr (Or.inl (by rw [hO]; exact hq))
        · exact Or.inr (Or.inr (Or.inl hq))
    · refine (sf_N4_chord α _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      exact_mod_cast hcd
  choose zc wc hK hPr hδ using hdiag
  have := sf_N5_diag e he (sf_evalLin (qs := qs) (opsLow (f.realisation k.p k.lay)
      (siteOps P t (f.config k.p tc) 1 ctrl phi x z)))
    (sf_evalLin (qs := qs) (lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false))) zc wc hK hPr _ hδ ψ
    (by
      refine Submodule.span_mono ?_ hψ
      rintro φ ⟨b, hbS, hbc, rfl⟩
      exact ⟨⟨b, hbS, hbc⟩, rfl⟩)
  exact this

end N10

/-! ## N11 QFT. Kicked QFT-plan hybrid. [GUESS in the side conditions] -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N11

theorem sf_hybrid_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K₂ : E →ₗ[ℂ] E) (P₂ : E → E)
    (hK₂ : ∀ a, ‖K₂ a‖ = ‖a‖) (K₁ P₁ : E → E) (ψ : E) :
    ‖K₂ (K₁ ψ) - P₂ (P₁ ψ)‖ ≤ ‖K₁ ψ - P₁ ψ‖ + ‖K₂ (P₁ ψ) - P₂ (P₁ ψ)‖ := by
  have h1 : K₂ (K₁ ψ) - P₂ (P₁ ψ) = K₂ (K₁ ψ - P₁ ψ) + (K₂ (P₁ ψ) - P₂ (P₁ ψ)) := by
    rw [map_sub]; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [hK₂]

theorem sf_hybrid_adj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K P Kd Pd : E →ₗ[ℂ] E)
    (hK : ∀ φ, Kd (K φ) = φ) (hP : ∀ φ, Pd (P φ) = φ) (hKd : ∀ a, ‖Kd a‖ = ‖a‖) (φ : E) :
    ‖Kd (P φ) - Pd (P φ)‖ = ‖P φ - K φ‖ := by
  have h1 : Kd (P φ) - Pd (P φ) = Kd (P φ - K φ) := by
    rw [map_sub, hK, hP]
  rw [h1, hKd]

/-! ## N12 KTR. The generic hybrid, by induction on the gate. -/

section N12

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)

end N12

/-! ## N13 J5. The J5-specific invariants. [GUESS in exact form: the steps of the layout gate are quoted with the
binders of `ScratchHostStmt` / `sf_Tr_step*`] -/

section N13

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

end N13

/-! ## N14 MEAS. Measured version of N12. [GUESS in the hypotheses; firm in the conclusion] -/

section N14

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N14

/-! ## N15 LEDGER. The ledger identity. -/

theorem sf_ledgerUnits_sequence (l : List LowGate) :
    ledgerUnits (LowGate.sequence l) = (l.map ledgerUnits).sum := by
  induction l with
  | nil => simp [LowGate.sequence, ledgerUnits]
  | cons g gs ih => simp [LowGate.sequence, ledgerUnits, ih]

theorem sf_ledger_opsLow_silent (ops : List KOp) : ledgerUnits (opsLow .silent ops) = 0 := by
  unfold opsLow
  rw [sf_ledgerUnits_sequence]
  apply List.sum_eq_zero
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨g, ⟨o, _, rfl⟩, rfl⟩ := ha
  cases o <;> simp [lowPrim, lowKick, lowKreg, ledgerUnits]

theorem sf_ledger_opsLow_ledger (p : KParams) (ops : List KOp) :
    ledgerUnits (opsLow (.ledger p) ops) =
      (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length / 2 +
        (ops.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg (p.G Q.length sg)) | _ => none).sum := by
  induction ops with
  | nil => simp [opsLow, LowGate.sequence, ledgerUnits]
  | cons o os ih =>
    have ih' : ledgerUnits (LowGate.sequence (os.map (lowPrim (.ledger p)))) = _ := ih
    simp only [opsLow, List.map_cons, LowGate.sequence, ledgerUnits, ih']
    cases o <;> simp [lowPrim, lowKick, lowKreg, ledgerUnits, sentinel] <;> ring

/-- N15a: the ledger of one op stream is `π · boundG`. [firm statement] -/
theorem sf_N15_ledger_ops (p : KParams) (ops : List KOp) :
    epsOf p (ledgerUnits (opsLow (.ledger p) ops)) = Real.pi * ((boundG p.W p.G ops : ℚ) : ℝ) := by
  rw [sf_ledger_opsLow_ledger]
  unfold epsOf boundG
  simp only
  generalize (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length = a
  generalize (ops.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg (p.G Q.length sg)) | _ => none).sum = u
  push_cast
  ring

/-- N15b: the ledger of one kicked site is `π · allowance` (AF-B3: `silent`, allowance `0`). [firm statement] -/
theorem sf_N15_ledger_site (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (s : KScope)
    (f : Form) (hf : k.σ s = some f) (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (tc : ℕ)
    (htc : tc = if ctrl.isSome then k.lay.t else k.lay.tIdle) :
    epsOf k.p (ledgerUnits (siteS P t (ofPolicyShaved P) (k.withMode .ledger) rho s ctrl phi x z)) =
      Real.pi * ((allowance f k.p (siteOps P t (f.config k.p tc) rho ctrl phi x z) : ℚ) : ℝ) := by
  have hw : ∀ g : LowGate, (k.withMode .ledger).tWindow g = g := by
    intro g; simp [KRun.tWindow, KRun.withMode]
    intro _ h; exact absurd h (by decide)
  subst htc
  simp only [siteS, KRun.withMode, hf] at *
  simp only [hw, ite_self]
  unfold siteK
  cases f <;> simp [KRun.real, allowance, sf_ledger_opsLow_silent, epsOf] <;>
    exact sf_N15_ledger_ops _ _

/-- N15c: ledger additivity (`seq` is additive, `adj` is identity on units). [firm] -/
theorem sf_N15_ledger_seq (a b : LowGate) : ledgerUnits (a ;; b) = ledgerUnits a + ledgerUnits b := rfl

theorem sf_N15_ledger_adj (a : LowGate) : ledgerUnits (LowGate.adj a) = ledgerUnits a := rfl

/-! ## N16 FINAL. Assembly pieces (the catalyst invariance of success; the claims themselves are above). -/

section N16

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end N16

end SF16
end AF
end Shor

