import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Hand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# The J5 kick certificate's skeleton (package P-AF16r2 run 1, promoted in part; `sf_runs/P-AF16r2/run1`)

The run (0/2: 23 nodes left `sorry`) assembled both J5 claims from its nodes. Here are its definitions (`sf16r2_xStr`,
`sf16r2_Att`, `sf16r2_AttK`, `sf16r2_catSet`, `sf16r2_tc`, `sf16r2_KTrA`, `sf16r2_MKTrA`, `sf16r2_SiteFacts`) and every
proved helper, verbatim in `Shor.AF.SF16`. The open nodes are explicit `Prop`s in `KickJ5Nodes.lean`, where both claims
are proved from them (`sf16r2_j5sc_of_nodes`, `sf16r2_j5co_of_nodes`). No `sorry`.

`KTrA qs P t k rho cls T G hws b`: for a bare state `w` with `Cl(T ∪ cat) w` and a clean workspace, the kicked circuit
of `G` on `Att w` is within `b · ‖w‖` of the printed circuit on `Att w` (the catalyst enters only through `Att`).
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-! ## Definitions -/

section Defs

/-- `X` on every qubit of `g` at which bit `k` is set (`writeNat g k` on a `g`-clear basis state). -/
noncomputable def sf16r2_xStr (g : Reg) (k : ℕ) : LowGate :=
  ((List.range g.width).filter (fun i => k.testBit i)).foldr
    (fun i acc => LowGate.seq (LowGate.X (g.qubits.getD i 0)) acc) LowGate.id

/-- **The catalyst attach map** `Att`: on a catalyst-clear ket it produces `catState` (N1).  Amplitude
`(sqrt 2^n)⁻¹`, phase `exp(-2 pi i k / 2^W)` with `n = W` (AF-B2r) or `n = lay.cat.width` (AF-B2u, REFUTE 4);
the identity for AF-B3. -/
noncomputable def sf16r2_Att (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (f : Form) (p : KParams) (lay : KLayout) : qs.State →ₗ[ℂ] qs.State :=
  match f with
  | .b2r _ =>
      ∑ k ∈ Finset.range (2 ^ p.W),
        (((Real.sqrt (2 ^ p.W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ)) •
          sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k)
  | .b2u =>
      ∑ k ∈ Finset.range (2 ^ lay.cat.width),
        (((Real.sqrt (2 ^ lay.cat.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ p.W) : ℂ)) •
          sf_evalLin (qs := qs) (sf16r2_xStr lay.cat k)
  | .b3 => LinearMap.id

/-- `Att` of a run: its catalyst form (`sf_catForm`), parameters and layout. -/
noncomputable def sf16r2_AttK (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (k : KRun) : qs.State →ₗ[ℂ] qs.State :=
  sf16r2_Att qs (sf_catForm k.σ) k.p k.lay

/-- The catalyst register's qubits. -/
def sf16r2_catSet (lay : KLayout) : Set ℕ := {q | q ∈ lay.cat.qubits}

/-- The configuration index of a product: the hosted transient `t` when controlled, else the idle index. -/
def sf16r2_tc (k : KRun) (ctrl : Option ℕ) : ℕ := if ctrl.isSome then k.lay.t else k.lay.tIdle

/-- **KTrA** (bare-state hybrid error, N7): for every bare `w` that is `T ∪ cat`-clean with clean lowering
workspace, the kicked and the printed circuit, run on the catalyst-attached state `Att w`, differ by at
most `b * ‖w‖`. -/
noncomputable def sf16r2_KTrA (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) (T : Set ℕ)
    (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) (b : ℝ) : Prop :=
  ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
    (ofPolicyShaved P).GateWorkspaceCleanState qs G hws w →
      ‖LowerGateClass.evalL (qs := qs) (lowerGateK P t (ofPolicyShaved P) k rho cls G hws)
            (sf16r2_AttK qs k w) -
          LowerGateClass.evalL (qs := qs) (sf_printed P G hws) (sf16r2_AttK qs k w)‖ ≤ b * ‖w‖

/-- **MKTrA**: the measured analogue, branchwise in `l2` (`hws'` is the workspace of the printed circuit
`lowerM (mapUnitary (fullBoardAF 1) g)`). -/
noncomputable def sf16r2_MKTrA (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier) (T : Set ℕ)
    (g : MGate) (hws : MWorkspaceOK (ofPolicyShaved P) g)
    (hws' : MWorkspaceOK (ofPolicyShaved P) (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g)) (b : ℝ) : Prop :=
  ∀ ψ : MState qs, (∀ r, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) (ψ r)) →
    MWorkspaceCleanState qs (ofPolicyShaved P) g hws ψ → ∀ n : ℕ,
      Readout.l2 n
          ((lowerMK P t (ofPolicyShaved P) k rho cls g hws).eval (fun r => sf16r2_AttK qs k (ψ r)) -
            ((ofPolicyShaved P).lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1) g) hws').eval
              (fun r => sf16r2_AttK qs k (ψ r))) ≤ b * Readout.l2 n ψ

/-- **SiteFacts**: the static side conditions of `sf_N10_site_error` at every J5 site of classifier scope with
control `ctrl` and operands `x`, `z`, for a run `k` and an invariant set `T` (N12). -/
def sf16r2_SiteFacts (RL : Reference.ReferenceShorLayout) (k : KRun) (T : Set ℕ) (ctrl : Option ℕ) (x z : Reg) :
    Prop :=
  ∀ (s : KScope) (f : Form), (j5Classifier RL).site ctrl x z = some s → k.σ s = some f →
    LayoutFits (sf_relabel k.σ f) k.p k.lay ∧ B2uWidthsOK f x.width z.width ∧
    ProdHyps (f.config k.p (sf16r2_tc k ctrl)) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    ApartT k.lay (sf16r2_tc k ctrl) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) ∧
    sf16r2_tc k ctrl ∈ T ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tFresh = false

end Defs

section Nodes

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-! ## N1-N4: the catalyst layer -/

theorem sf16r2_flipBits_flipBit {B : Type*} [RegEncoding B] (l : List ℕ) (q : ℕ) (b : B) :
    Readout.flipBits l (Readout.flipBit q b) = Readout.flipBit q (Readout.flipBits l b) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [Readout.flipBits_cons, ih, Readout.flipBits_cons, Readout.flipBit_comm]

omit [GateSemanticsFacts qs] in
theorem sf16r2_xStr_aux (qf : ℕ → ℕ) (l : List ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id) (qs.ket b) =
      qs.ket (Readout.flipBits (l.map qf) b) := by
  induction l generalizing b with
  | nil => simp [LowerGateClass.evalL_id]
  | cons i l ih =>
    rw [List.foldr_cons, LowerGateClass.evalL_seq, Readout.evalL_X_ket_flipBit, ih, List.map_cons,
      Readout.flipBits_cons, sf16r2_flipBits_flipBit]

omit [GateSemanticsFacts qs] in
theorem sf16r2_xStr_ket (g : Reg) (k : ℕ) (hk : k < 2 ^ g.width) (b : qs.Basis)
    (hb : ∀ q ∈ g.qubits, RegEncoding.bit q b = false) :
    LowerGateClass.evalL (qs := qs) (sf16r2_xStr g k) (qs.ket b) = qs.ket (RegEncoding.writeNat g k b) := by
  unfold sf16r2_xStr
  rw [sf16r2_xStr_aux]
  congr 1
  have hnd : (((List.range g.width).filter (fun i => k.testBit i)).map (fun i => g.qubits.getD i 0)).Nodup := by
    apply List.Nodup.map_on
    · intro x hx y hy hxy
      simp only [List.mem_filter, List.mem_range] at hx hy
      rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hx.1),
        List.getD_eq_getElem _ _ (by simpa [Reg.width] using hy.1)] at hxy
      exact (List.Nodup.getElem_inj_iff g.nodup).1 hxy
    · exact (List.nodup_range).filter _
  apply RegEncoding.basis_ext
  intro p
  rw [Readout.bit_flipBits hnd]
  by_cases hp : p ∈ g.qubits
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hiw : i < g.width := hi
    have h1 : RegEncoding.bit g.qubits[i] (RegEncoding.writeNat g k b) =
        Nat.testBit (RegEncoding.toNat g (RegEncoding.writeNat g k b)) i :=
      RegEncoding.bit_eq_testBit_toNat g _ ⟨i, hiw⟩
    rw [RegEncoding.toNat_writeNat_of_lt g k b (by simpa [ASize, regSize] using hk)] at h1
    refine Eq.trans ?_ h1.symm
    simp only [hb _ hp]
    have hmem : g.qubits[i] ∈ ((List.range g.width).filter (fun i => k.testBit i)).map
        (fun i => g.qubits.getD i 0) ↔ k.testBit i = true := by
      simp only [List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨j, ⟨hj, hkj⟩, hjq⟩
        rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hj)] at hjq
        have := (List.Nodup.getElem_inj_iff g.nodup).1 hjq
        subst this; exact hkj
      · intro h
        exact ⟨i, ⟨hiw, h⟩, List.getD_eq_getElem _ _ hi⟩
    split_ifs with hc
    · rw [hmem.1 hc]; rfl
    · cases h : k.testBit i
      · rfl
      · exact absurd (hmem.2 h) hc
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ hp]
    have : p ∉ ((List.range g.width).filter (fun i => k.testBit i)).map (fun i => g.qubits.getD i 0) := by
      intro h
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, ⟨hj, _⟩, rfl⟩ := h
      rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hj)] at hp
      exact hp (List.getElem_mem _)
    rw [ite_eq_right_iff.2 (fun h => absurd h this)]

/-- **N1.** `Att` produces `catState` on a catalyst-clear ket. -/
theorem sf16r2_Att_ket (f : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits f p lay) (b : qs.Basis)
    (hb : ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false) :
    sf16r2_Att qs f p lay (qs.ket b) = catState qs f p lay b := by
  have hk : ∀ k, k < 2 ^ lay.cat.width →
      LowerGateClass.evalL (qs := qs) (sf16r2_xStr lay.cat k) (qs.ket b) =
        qs.ket (RegEncoding.writeNat lay.cat k b) := fun k hk => sf16r2_xStr_ket _ k hk b hb
  cases f with
  | b2r m =>
    obtain ⟨_, _, hw, _⟩ := hfit
    simp only [sf16r2_Att, catState, Kick.gradient, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k hkm => ?_
    have : k < 2 ^ lay.cat.width := by rw [hw]; exact Finset.mem_range.1 hkm
    show _ • LowerGateClass.evalL (qs := qs) _ _ = _
    rw [hk k this]
  | b2u =>
    simp only [sf16r2_Att, catState, Kick.gradientLow, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k hkm => ?_
    have : k < 2 ^ lay.cat.width := Finset.mem_range.1 hkm
    show _ • LowerGateClass.evalL (qs := qs) _ _ = _
    rw [hk k this]
  | b3 => rfl

omit [GateSemanticsFacts qs] in
theorem sf16r2_xStr_comm_aux (qf : ℕ → ℕ) (L : LowGate) (l : List ℕ)
    (hl : ∀ i ∈ l, qf i ∉ L.lowFootprint) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) L (LowerGateClass.evalL (qs := qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id) ψ) =
      LowerGateClass.evalL (qs := qs)
        (l.foldr (fun i acc => LowGate.seq (LowGate.X (qf i)) acc) LowGate.id)
        (LowerGateClass.evalL (qs := qs) L ψ) := by
  induction l generalizing ψ with
  | nil => simp [LowerGateClass.evalL_id]
  | cons i l ih =>
    rw [List.foldr_cons, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)),
      Readout.lowGate_commX L (hl i (List.mem_cons_self ..)) ψ]

omit [GateSemanticsFacts qs] in
theorem sf16r2_xStr_comm (g : Reg) (k : ℕ) (L : LowGate) (hg : ∀ q ∈ g.qubits, q ∉ L.lowFootprint)
    (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) L (LowerGateClass.evalL (qs := qs) (sf16r2_xStr g k) ψ) =
      LowerGateClass.evalL (qs := qs) (sf16r2_xStr g k) (LowerGateClass.evalL (qs := qs) L ψ) := by
  unfold sf16r2_xStr
  apply sf16r2_xStr_comm_aux
  intro i hi
  simp only [List.mem_filter, List.mem_range] at hi
  apply hg
  rw [List.getD_eq_getElem _ _ (by simpa [Reg.width] using hi.1)]
  exact List.getElem_mem _

omit [GateSemanticsFacts qs] in
theorem sf16r2_evalL_sum (g : LowGate) (s : Finset ℕ) (F : ℕ → qs.State) :
    LowerGateClass.evalL (qs := qs) g (∑ k ∈ s, F k) = ∑ k ∈ s, LowerGateClass.evalL (qs := qs) g (F k) :=
  map_sum (sf_evalLin (qs := qs) g) F s

/-- **N2a.** `Att` commutes with every low gate whose footprint avoids the catalyst. -/
theorem sf16r2_Att_comm (f : Form) (p : KParams) (lay : KLayout) (g : LowGate)
    (hg : ∀ q ∈ lay.cat.qubits, q ∉ g.lowFootprint) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) g (sf16r2_Att qs f p lay ψ) =
      sf16r2_Att qs f p lay (LowerGateClass.evalL (qs := qs) g ψ) := by
  cases f with
  | b3 => rfl
  | b2r m =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sf16r2_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LowerGateClass.evalL_smul]
    congr 1
    exact sf16r2_xStr_comm lay.cat k g hg ψ
  | b2u =>
    simp only [sf16r2_Att, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sf16r2_evalL_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LowerGateClass.evalL_smul]
    congr 1
    exact sf16r2_xStr_comm lay.cat k g hg ψ

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- **N3a.** `runState` is `catState` of the run's catalyst form (seed N6a). -/
theorem sf16r2_runState_eq (k : KRun) (b : qs.Basis) :
    runState qs k b = catState qs (sf_catForm k.σ) k.p k.lay b := by
  unfold runState sf_catForm
  split_ifs <;> rfl

theorem sf16r2_Att_inner (f : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits f p lay)
    (ψ φ : qs.State) (hψ : AFP12.sf_Cl qs (sf16r2_catSet lay) ψ) (hφ : AFP12.sf_Cl qs (sf16r2_catSet lay) φ) :
    inner ℂ (sf16r2_Att qs f p lay ψ) (sf16r2_Att qs f p lay φ) = inner ℂ ψ φ := by
  classical
  have horth := orthonormal_iff_ite.1 (sf_N5_catState_orthonormal (qs := qs) f p lay hfit)
  have key : ∀ ψ, CleanClosure (AFP12.sf_P0 qs (sf16r2_catSet lay)) ψ →
      ∀ φ, CleanClosure (AFP12.sf_P0 qs (sf16r2_catSet lay)) φ →
        inner ℂ (sf16r2_Att qs f p lay ψ) (sf16r2_Att qs f p lay φ) = inner ℂ ψ φ := by
    intro ψ hψ
    induction hψ with
    | zero => intro φ _; simp
    | ket b hb =>
      intro φ hφ
      induction hφ with
      | zero => simp
      | ket b' hb' =>
        rw [sf16r2_Att_ket f p lay hfit b (fun q hq => hb q hq),
          sf16r2_Att_ket f p lay hfit b' (fun q hq => hb' q hq)]
        have := horth ⟨b, fun q hq => hb q hq⟩ ⟨b', fun q hq => hb' q hq⟩
        simp only at this
        rw [this]
        by_cases h : b = b'
        · subst h; rw [ite_eq_left rfl, ket_inner_self qs b]
        · have h' : ¬ (⟨b, fun q hq => hb q hq⟩ : {b : qs.Basis // ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false}) = ⟨b', fun q hq => hb' q hq⟩ := by
            intro e; exact h (congrArg Subtype.val e)
          rw [ite_eq_right_iff.2 (fun e => absurd e h'), ket_inner_ne qs h]
      | add _ _ ih1 ih2 => rw [map_add, inner_add_right, ih1, ih2, inner_add_right]
      | smul a _ ih => rw [map_smul, inner_smul_right, ih, inner_smul_right]
    | add _ _ ih1 ih2 =>
      intro φ hφ
      rw [map_add, inner_add_left, ih1 φ hφ, ih2 φ hφ, inner_add_left]
    | smul a _ ih =>
      intro φ hφ
      rw [map_smul, inner_smul_left, ih φ hφ, inner_smul_left]
  exact key ψ hψ φ hφ

/-- **N3b.** `Att` is an isometry on catalyst-clear states. -/
theorem sf16r2_Att_norm (f : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits f p lay) (ψ : qs.State)
    (hψ : AFP12.sf_Cl qs (sf16r2_catSet lay) ψ) : ‖sf16r2_Att qs f p lay ψ‖ = ‖ψ‖ := by
  have h := sf16r2_Att_inner f p lay hfit ψ ψ hψ hψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖sf16r2_Att qs f p lay ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **N4.** On `S ∪ cat`-clean states, `Att w` lies in the catalyst span of `S`. -/
theorem sf16r2_CatSpan_of_Att (f : Form) (p : KParams) (lay : KLayout) (hfit : LayoutFits f p lay) (S : Set ℕ)
    (w : qs.State) (hw : AFP12.sf_Cl qs (S ∪ sf16r2_catSet lay) w) :
    sf_CatSpan qs f p lay S (sf16r2_Att qs f p lay w) := by
  have key : ∀ w, CleanClosure (AFP12.sf_P0 qs (S ∪ sf16r2_catSet lay)) w →
      sf16r2_Att qs f p lay w ∈ Submodule.span ℂ
        {φ : qs.State | ∃ b : qs.Basis, (∀ q ∈ S, RegEncoding.bit q b = false) ∧
          (∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false) ∧ φ = catState qs f p lay b} := by
    intro w hw
    induction hw with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | ket b hb =>
      have hb1 : ∀ q ∈ S, RegEncoding.bit q b = false := fun q hq => hb q (Or.inl hq)
      have hb2 : ∀ q ∈ lay.cat.qubits, RegEncoding.bit q b = false := fun q hq => hb q (Or.inr hq)
      rw [sf16r2_Att_ket f p lay hfit b hb2]
      exact Submodule.subset_span ⟨b, hb1, hb2, rfl⟩
    | add _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul a _ ih => rw [map_smul]; exact Submodule.smul_mem _ a ih
  exact key w hw

/-! ## N5: leaf site error, all forms (mixed runs and AF-B3 included) -/

/-! ## N6, N11, N12: static facts -/

/-- **N6.** The write support of an ideal-free gate is inside its qubit support. -/
theorem sf16r2_writeSupport_subset (U : Gate) (hU : U.NoIdeal) : U.sf_writeSupport ⊆ U.qubitSupport := by
  induction U with
  | seq U V ihU ihV =>
    intro q hq
    simp only [Gate.sf_writeSupport, Gate.qubitSupport, Set.mem_union] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl (ihU hU.1 hq)
    · exact Or.inr (ihV hU.2 hq)
  | adj U ih => exact ih hU
  | idealCtrlModMul _ _ _ _ => exact absurd hU (by simp [Gate.NoIdeal])
  | signExtend r n =>
    intro q hq
    simp only [Gate.sf_writeSupport, AFP12.sf_regSet, ExtReg.newBits, Reg.take,
      Set.mem_ofPred_eq] at hq
    simp only [Gate.qubitSupport, ExtReg.ownedQubits, List.mem_append, Set.mem_ofPred_eq]
    exact Or.inr (List.mem_of_mem_take hq)
  | signDealloc r n =>
    intro q hq
    simp only [Gate.sf_writeSupport, AFP12.sf_regSet, ExtReg.newBits, Reg.take,
      Set.mem_ofPred_eq] at hq
    simp only [Gate.qubitSupport, ExtReg.ownedQubits, List.mem_append, Set.mem_ofPred_eq]
    exact Or.inr (List.mem_of_mem_take hq)
  | _ =>
    intro q hq
    simp_all [Gate.sf_writeSupport, Gate.qubitSupport, AFP12.sf_regSet, ExtReg.ownedQubits]

/-- **N11a.** A low gate whose footprint misses the sentinel qubit has zero ledger units. -/
theorem sf16r2_ledger_eq_zero (g : LowGate) (h : sentinel ∉ g.lowFootprint) : ledgerUnits g = 0 := by
  induction g with
  | seq a b iha ihb =>
    simp only [LowGate.lowFootprint, Finset.mem_union, not_or] at h
    simp only [ledgerUnits, iha h.1, ihb h.2, add_zero]
  | adj a ih =>
    simp only [LowGate.lowFootprint] at h
    simp only [ledgerUnits, ih h]
  | Phase q θ =>
    simp only [LowGate.lowFootprint, Finset.mem_singleton] at h
    simp only [ledgerUnits]
    rw [ite_eq_right (fun e => h e.symm)]
  | _ => simp [ledgerUnits]

section
open _root_.Shor.Reference

theorem sf16r2_qftNeed_le : ∀ n : ℕ,
    (qftWorkspaceNeedOf AF.zeroNeed n).1 ≤ 1 ∧ (qftWorkspaceNeedOf AF.zeroNeed n).2 ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [qftWorkspaceNeedOf]
    | 1 => simp [qftWorkspaceNeedOf]
    | n + 2 =>
      rw [qftWorkspaceNeedOf]
      have h1 := ih ((n + 2) / 2) (by omega)
      have h2 := ih ((n + 2) - (n + 2) / 2) (by omega)
      simp only [AF.zeroNeed]
      omega

theorem sf16r2_defaultPlan_le (Lw s : ℕ) (p : Shor.Balanced.Plan)
    (h : Shor.Balanced.defaultPlan Lw s = some p) : p.top ≤ Lw ∧ ∀ b ∈ p.lower, b.t ≤ Lw := by
  unfold Shor.Balanced.defaultPlan at h
  by_cases h1 : s < 2 ∨ Lw ≤ s
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    simp only [not_or, not_le] at h1
    by_cases h2 : 2 * Lw ≤ 3 * s
    · rw [ite_eq_left h2] at h
      have hp : p = ⟨[], Lw⟩ := (Option.some.inj h).symm
      subst hp
      simp
    · rw [ite_eq_right h2] at h
      have hp := (Option.some.inj h).symm
      subst hp
      refine ⟨?_, ?_⟩
      · dsimp only
        exact max_le (by omega) (Nat.sub_le _ _)
      · intro b hb
        simp only [List.mem_replicate] at hb
        obtain ⟨_, rfl⟩ := hb
        dsimp only
        exact max_le (by omega) (Nat.sub_le _ _)

theorem sf16r2_planNeed_le (M : ℕ) : ∀ (bs : List Shor.Balanced.Block) (t xw zw : ℕ),
    t ≤ M → (∀ b ∈ bs, b.t ≤ M) →
    (Shor.Balanced.planNeedOf AF.zeroNeed bs t xw zw).1 ≤ M ∧
    (Shor.Balanced.planNeedOf AF.zeroNeed bs t xw zw).2 ≤ M := by
  intro bs
  induction bs with
  | nil => intro t xw zw ht _; simp [Shor.Balanced.planNeedOf, AF.zeroNeed]; omega
  | cons b bs ih =>
    intro t xw zw ht hb
    have := ih t (xw - b.w) zw ht (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
    have hbt := hb b (List.mem_cons_self ..)
    simp only [Shor.Balanced.planNeedOf, AF.zeroNeed]
    omega

theorem sf16r2_siteNeed_le (wx wz : ℕ) :
    (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule wx wz).1 ≤ max wx wz ∧
    (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule wx wz).2 ≤ max wx wz := by
  unfold Shor.Balanced.siteNeedOf
  split_ifs with h1 h2
  · cases hp : Shor.Balanced.defaultRule.plan wx wz with
    | none => simp
    | some p =>
      have hp' : Shor.Balanced.defaultPlan wx wz = some p := hp
      obtain ⟨a, b⟩ := sf16r2_defaultPlan_le _ _ p hp'
      have := sf16r2_planNeed_le (max wx wz) p.lower p.top wx wz (le_trans a (le_max_left _ _))
        (fun x hx => le_trans (b x hx) (le_max_left _ _))
      simpa using this
  · cases hp : Shor.Balanced.defaultRule.plan wz wx with
    | none => simp
    | some p =>
      have hp' : Shor.Balanced.defaultPlan wz wx = some p := hp
      obtain ⟨a, b⟩ := sf16r2_defaultPlan_le _ _ p hp'
      have := sf16r2_planNeed_le (max wx wz) p.lower p.top wz wx (le_trans a (le_max_right _ _))
        (fun x hx => le_trans (b x hx) (le_max_right _ _))
      simp only
      exact ⟨this.2, this.1⟩
  · simp

theorem sf16r2_log2_le (n k : ℕ) (h : n < 2 ^ k) : Nat.log2 n ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := (Nat.log2_lt (by omega)).2 h
    omega

theorem sf16r2_widths_gen (inst : ShorOrderFindingInstance) (m a : ℕ) (hN : inst.N < 2 ^ a)
    (hm : m < 2 ^ a) (ha : 2 ≤ a) :
    referenceXWidth inst ≤ 2 * a + 1 ∧ referenceDataWidth inst ≤ a + 1 ∧
    referenceWorkWidth inst m ≤ 3 * a + 5 ∧ referenceScratchWidth inst m ≤ 4 * a + 9 := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : (2 ^ a) ^ 2 = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
  have hx : referenceXWidth inst ≤ 2 * a + 1 := by
    unfold referenceXWidth
    apply sf16r2_log2_le
    have : inst.N ^ 2 < (2 ^ a) ^ 2 := Nat.pow_lt_pow_left hN (by norm_num)
    rw [hsq] at this
    have e : (2:ℕ) ^ (2 * a + 1) = 2 ^ (2 * a) * 2 := pow_succ 2 _
    rw [e]
    omega
  have hd : referenceDataWidth inst ≤ a + 1 := by
    unfold referenceDataWidth
    apply sf16r2_log2_le
    rw [pow_succ]
    omega
  have hl : Nat.log2 (inst.N + 1) ≤ a + 1 := by
    apply sf16r2_log2_le
    rw [pow_succ]
    omega
  have he : algorithm1ExtraBitsNat m ≤ 2 * a + 4 := by
    unfold algorithm1ExtraBitsNat
    have : Nat.clog 2 ((m + 7) ^ 2) ≤ (a + 2) * 2 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      rw [pow_add]
      omega
    omega
  have hw : referenceWorkWidth inst m ≤ 3 * a + 5 := by
    unfold referenceWorkWidth
    omega
  refine ⟨hx, hd, hw, ?_⟩
  unfold referenceScratchWidth
  omega

theorem sf16r2_shorNeed_le (res : ℕ → ℕ → ℕ × ℕ) (B xw dw ww sw : ℕ)
    (hres : ∀ a b, a ≤ B → b ≤ B → (res a b).1 ≤ B ∧ (res a b).2 ≤ B)
    (hx : xw ≤ B) (hd : dw + 2 ≤ B) (hw : ww + 2 ≤ B) (hs : sw + 2 ≤ B) :
    (shorWorkspaceNeedOf (qftWorkspaceNeedOf AF.zeroNeed) res (widthShell xw) (widthShell dw)
        (widthShell ww) (widthShell sw)).exponent ≤ B + 2 ∧
    (shorWorkspaceNeedOf (qftWorkspaceNeedOf AF.zeroNeed) res (widthShell xw) (widthShell dw)
        (widthShell ww) (widthShell sw)).data ≤ B + 2 ∧
    (shorWorkspaceNeedOf (qftWorkspaceNeedOf AF.zeroNeed) res (widthShell xw) (widthShell dw)
        (widthShell ww) (widthShell sw)).auxiliary ≤ B + 2 ∧
    (shorWorkspaceNeedOf (qftWorkspaceNeedOf AF.zeroNeed) res (widthShell xw) (widthShell dw)
        (widthShell ww) (widthShell sw)).scratch ≤ B + 2 := by
  have hW : ∀ n, (widthShell n).width = n := by
    intro n
    simp [widthShell, ExtReg.width, ExtReg.ofReg, regSize, Reg.interval, Reg.width]
  have r1 := hres (dw + 1) (ww + 1) (by omega) (by omega)
  have r2 := hres (ww + 1) (dw + 2) (by omega) (by omega)
  have r3 := hres (dw + 2) (ww + 1) (by omega) (by omega)
  have r4 := hres (ww + 1) (sw + 1) (by omega) (by omega)
  have q0 := sf16r2_qftNeed_le xw
  have q1 := sf16r2_qftNeed_le (dw + 1)
  have q2 := sf16r2_qftNeed_le ww
  have q3 := sf16r2_qftNeed_le sw
  unfold shorWorkspaceNeedOf
  simp only [hW, qftReserveNeedOf]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem sf16r2_foldl_max_le (l : List ℕ) (B acc : ℕ) (hacc : acc ≤ B) (h : ∀ x ∈ l, x ≤ B) :
    l.foldl max acc ≤ B := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hacc (h x (by simp))) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sf16r2_top_of_shape (RL : _root_.Shor.Reference.ReferenceShorLayout) (xw xr dw dr ww wr sw sr : ℕ)
    (h1 : RL.x.active = Reg.interval 0 xw) (h2 : RL.x.reserve = Reg.interval xw xr)
    (h3 : RL.data.active = Reg.interval (xw + xr) dw)
    (h4 : RL.data.reserve = Reg.interval (xw + xr + dw) dr)
    (h5 : RL.work.active = Reg.interval (xw + xr + dw + dr) ww)
    (h6 : RL.work.reserve = Reg.interval (xw + xr + dw + dr + ww) wr)
    (h7 : RL.scratch.active = Reg.interval (xw + xr + dw + dr + ww + wr) sw)
    (h8 : RL.scratch.reserve = Reg.interval (xw + xr + dw + dr + ww + wr + sw) sr)
    (h9 : RL.flag = xw + xr + dw + dr + ww + wr + sw + sr) :
    layoutTop RL ≤ xw + xr + dw + dr + ww + wr + sw + sr + 1 := by
  unfold layoutTop
  have := sf16r2_foldl_max_le ([RL.flag] ++ RL.x.active.qubits ++ RL.x.reserve.qubits ++
    RL.data.active.qubits ++ RL.data.reserve.qubits ++ RL.work.active.qubits ++
    RL.work.reserve.qubits ++ RL.scratch.active.qubits ++ RL.scratch.reserve.qubits)
    (xw + xr + dw + dr + ww + wr + sw + sr) 0 (Nat.zero_le _) ?_
  · omega
  · intro q hq
    simp only [List.mem_append, List.mem_singleton, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      Reg.interval, List.mem_map, List.mem_range] at hq
    rcases hq with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    all_goals omega

/-- **N11b.** Both layouts of a run lie strictly below the sentinel `2^62`, for every admissible `P` under
`KickSizeOK` (`ofPolicyShaved` reserves nothing: its need is `zeroNeed`). Every unkicked piece then has ledger `0`. -/
theorem sf16r2_layoutTop_lt_sentinel (P : ShorLoweringPolicy) (_hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (m : ℕ) (hK : KickSizeOK inst m) :
    layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) < sentinel ∧
      layoutTop (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) < sentinel := by
  obtain ⟨hN, hm⟩ := hK
  obtain ⟨wx, wd, ww, ws⟩ := sf16r2_widths_gen inst m (2 ^ 20) hN hm (by norm_num)
  have e : (2:ℕ) ^ 20 = 1048576 := by norm_num
  rw [e] at wx wd ww ws
  have e25 : (2:ℕ) ^ 25 = 33554432 := by norm_num
  have hres1 : ∀ a b, a ≤ 2 ^ 25 → b ≤ 2 ^ 25 →
      (PhaseProductLowerer.Reference.referenceSiteReserve (ofPolicyShaved P) a b).1 ≤ 2 ^ 25 ∧
      (PhaseProductLowerer.Reference.referenceSiteReserve (ofPolicyShaved P) a b).2 ≤ 2 ^ 25 := by
    intro a b ha hb
    have := sf16r2_siteNeed_le a b
    show max (AF.zeroNeed a b).1
        (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule a b).1 ≤ 2 ^ 25 ∧
      max (AF.zeroNeed a b).2
        (Shor.Balanced.siteNeedOf AF.zeroNeed Shor.Balanced.defaultRule a b).2 ≤ 2 ^ 25
    simp only [AF.zeroNeed]
    constructor <;> omega
  have hres2 : ∀ a b, a ≤ 2 ^ 25 → b ≤ 2 ^ 25 →
      (ReferenceAF.afSiteReserve a b).1 ≤ 2 ^ 25 ∧ (ReferenceAF.afSiteReserve a b).2 ≤ 2 ^ 25 := by
    intro a b _ _
    simp [ReferenceAF.afSiteReserve]
  have key1 := sf16r2_shorNeed_le _ (2 ^ 25) (referenceXWidth inst) (referenceDataWidth inst)
    (referenceWorkWidth inst m) (referenceScratchWidth inst m) hres1 (by omega) (by omega) (by omega)
    (by omega)
  have key2 := sf16r2_shorNeed_le _ (2 ^ 25) (referenceXWidth inst) (referenceDataWidth inst)
    (referenceWorkWidth inst m) (referenceScratchWidth inst m) hres2 (by omega) (by omega) (by omega)
    (by omega)
  have a1 : PhaseProductLowerer.Reference.referenceXReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    key1.1
  have a2 : PhaseProductLowerer.Reference.referenceDataReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.1
  have a3 : PhaseProductLowerer.Reference.referenceWorkReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.2.1
  have a4 : PhaseProductLowerer.Reference.referenceScratchReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key1.2.2.2
  have b1 : ReferenceAF.xReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 := key2.1
  have b2 : ReferenceAF.dataReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.1
  have b3 : ReferenceAF.workReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.2.1
  have b4 : ReferenceAF.scratchReserveSize (ofPolicyShaved P) inst m ≤ 2 ^ 25 + 2 :=
    max_le (by norm_num) key2.2.2.2
  constructor
  · have h := sf16r2_top_of_shape (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)
      (referenceXWidth inst) (PhaseProductLowerer.Reference.referenceXReserveSize (ofPolicyShaved P) inst m)
      (referenceDataWidth inst) (PhaseProductLowerer.Reference.referenceDataReserveSize (ofPolicyShaved P) inst m)
      (referenceWorkWidth inst m) (PhaseProductLowerer.Reference.referenceWorkReserveSize (ofPolicyShaved P) inst m)
      (referenceScratchWidth inst m) (PhaseProductLowerer.Reference.referenceScratchReserveSize (ofPolicyShaved P) inst m)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    unfold sentinel
    omega
  · have h := sf16r2_top_of_shape (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m)
      (referenceXWidth inst) (ReferenceAF.xReserveSize (ofPolicyShaved P) inst m)
      (referenceDataWidth inst) (ReferenceAF.dataReserveSize (ofPolicyShaved P) inst m)
      (referenceWorkWidth inst m) (ReferenceAF.workReserveSize (ofPolicyShaved P) inst m)
      (referenceScratchWidth inst m) (ReferenceAF.scratchReserveSize (ofPolicyShaved P) inst m)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    unfold sentinel
    omega

end

/-- Qubits of two registers and an optional control. -/
def sf16r2_opA (ctrl : Option ℕ) (X Z : Reg) : Set ℕ :=
  {q | q ∈ X.qubits ∨ q ∈ Z.qubits ∨ ctrl = some q}

theorem sf16r2_qAt_mem (A : List ℕ) (i : ℕ) (h : i < A.length) : qAt A i ∈ A := by
  simp only [qAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem _

theorem sf16r2_opsGate_support (A : Set ℕ) (ops : List Op)
    (h : ∀ o ∈ ops, o.gate.qubitSupport ⊆ A) : (opsGate ops).qubitSupport ⊆ A := by
  induction ops with
  | nil => intro q hq; exact absurd hq (by simp [opsGate, Gate.qubitSupport])
  | cons o os ih =>
    intro q hq
    simp only [opsGate, Gate.qubitSupport, Set.mem_union] at hq
    rcases hq with hq | hq
    · exact h o (List.mem_cons_self ..) hq
    · exact ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) hq

theorem sf16r2_tapBlock_support (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) (A : Set ℕ)
    (hb : b ∈ A) (hl : ∀ pθ ∈ lst, pθ.1 ∈ A) (hc : ∀ c, ctrl = some c → c ∈ A) :
    ∀ o ∈ tapBlock ctrl b lst, o.gate.qubitSupport ⊆ A := by
  intro o ho q hq
  unfold tapBlock at ho
  cases ctrl with
  | none =>
    simp only [List.mem_map] at ho
    obtain ⟨pθ, hp, rfl⟩ := ho
    simp only [Op.gate, Gate.qubitSupport, bitReg, ExtReg.ownedQubits, ExtReg.ofReg, Reg.singleton,
      Reg.empty, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hb
    · exact hl _ hp
  | some c =>
    simp only [List.mem_map] at ho
    obtain ⟨pθ, hp, rfl⟩ := ho
    simp only [Op.gate, Gate.qubitSupport, bitReg, ExtReg.ownedQubits, ExtReg.ofReg, Reg.singleton,
      Reg.empty, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hc _ rfl
    · exact hb
    · exact hl _ hp

theorem sf16r2_callChild_support (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, o.gate.qubitSupport ⊆ sf16r2_opA ctrl X Z := by
  intro o ho
  unfold callChild at ho
  split_ifs at ho with h0
  · simp at ho
  · simp only [not_or] at h0
    have hX : 0 < X.qubits.length := Nat.pos_of_ne_zero h0.1
    have hZ : 0 < Z.qubits.length := Nat.pos_of_ne_zero h0.2
    have hX' : X.width = X.qubits.length := rfl
    have hZ' : Z.width = Z.qubits.length := rfl
    have hc : ∀ c, ctrl = some c → c ∈ sf16r2_opA ctrl X Z := fun c hc => Or.inr (Or.inr hc)
    have inX : ∀ i, i < X.qubits.length → qAt X.qubits i ∈ sf16r2_opA ctrl X Z :=
      fun i hi => Or.inl (sf16r2_qAt_mem _ _ hi)
    have inZ : ∀ i, i < Z.qubits.length → qAt Z.qubits i ∈ sf16r2_opA ctrl X Z :=
      fun i hi => Or.inr (Or.inl (sf16r2_qAt_mem _ _ hi))
    have lX : lastQ X ∈ sf16r2_opA ctrl X Z := inX _ (by show X.width - 1 < X.qubits.length; omega)
    have lZ : lastQ Z ∈ sf16r2_opA ctrl X Z := inZ _ (by show Z.width - 1 < Z.qubits.length; omega)
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · unfold compOps at ho
      split_ifs at ho with h1 h2 h3
      · rw [List.mem_append] at ho
        rcases ho with ho | ho
        · refine sf16r2_tapBlock_support ctrl _ _ _ lX ?_ hc o ho
          intro pθ hp
          simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          exact inZ j (by omega)
        · refine sf16r2_tapBlock_support ctrl _ _ _ lZ ?_ hc o ho
          intro pθ hp
          simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨j, hj, rfl⟩ := hp
          exact inX j (by omega)
      · refine sf16r2_tapBlock_support ctrl _ _ _ lX ?_ hc o ho
        intro pθ hp
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact inZ j (by omega)
      · refine sf16r2_tapBlock_support ctrl _ _ _ lZ ?_ hc o ho
        intro pθ hp
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact inX j (by omega)
      · simp at ho
    · intro q hq
      cases ctrl with
      | none =>
        simp only [List.mem_singleton] at ho
        subst ho
        simp only [Op.gate, Gate.qubitSupport, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty,
          Set.mem_ofPred_eq, List.mem_append, List.not_mem_nil, or_false] at hq
        rcases hq with hq | hq
        · exact Or.inl hq
        · exact Or.inr (Or.inl hq)
      | some c =>
        simp only [List.mem_singleton] at ho
        subst ho
        simp only [Op.gate, Gate.qubitSupport, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty,
          Set.mem_ofPred_eq, List.mem_append, List.not_mem_nil, or_false] at hq
        rcases hq with hq | hq | hq
        · exact Or.inr (Or.inr (by rw [hq]))
        · exact Or.inl hq
        · exact Or.inr (Or.inl hq)

theorem sf16r2_strip_body (rho : ℚ) (ctrl : Option ℕ) (fuel : ℕ)
    (ih : ∀ (a : Angle) (X Z : Reg) (sx sz : Bool), ∀ o ∈ stripOpsFuel rho ctrl fuel a X Z sx sz,
      o.gate.qubitSupport ⊆ sf16r2_opA ctrl X Z)
    (a : Angle) (X Z : Reg) (sx sz : Bool) (o : Op)
    (ho : o ∈ (if Z.width = 0 then []
      else if (X.width : ℚ) ≤ rho * (Z.width : ℚ) then callChild 0 ctrl a X Z sx sz
      else (List.range ((X.width + Z.width - 1) / Z.width)).flatMap fun b =>
        stripOpsFuel rho ctrl fuel (a * (2 : ℚ) ^ (b * Z.width))
          (if b + 1 < (X.width + Z.width - 1) / Z.width then (X.drop (b * Z.width)).take Z.width
            else X.drop (((X.width + Z.width - 1) / Z.width - 1) * Z.width)) Z
          (sx && decide (b + 1 = (X.width + Z.width - 1) / Z.width)) sz)) :
    o.gate.qubitSupport ⊆ sf16r2_opA ctrl X Z := by
  split_ifs at ho with h1 h2
  · simp at ho
  · exact sf16r2_callChild_support 0 ctrl a X Z sx sz o ho
  · simp only [List.mem_flatMap, List.mem_range] at ho
    obtain ⟨b, hb, ho⟩ := ho
    refine (ih _ _ _ _ _ o ho).trans ?_
    intro q hq
    rcases hq with hq | hq | hq
    · left
      split_ifs at hq
      · have : q ∈ (X.drop (b * Z.width)).qubits.take Z.width := hq
        exact List.mem_of_mem_drop (List.mem_of_mem_take this)
      · exact List.mem_of_mem_drop hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hq)

theorem sf16r2_stripOpsFuel_support (rho : ℚ) (ctrl : Option ℕ) (fuel : ℕ) :
    ∀ (a : Angle) (X Z : Reg) (sx sz : Bool), ∀ o ∈ stripOpsFuel rho ctrl fuel a X Z sx sz,
      o.gate.qubitSupport ⊆ sf16r2_opA ctrl X Z := by
  induction fuel with
  | zero => intro a X Z sx sz; exact sf16r2_callChild_support 0 ctrl a X Z sx sz
  | succ fuel ih =>
    intro a X₀ Z₀ sx₀ sz₀ o ho
    have hXZ : ∀ q, (q ∈ (if decide (X₀.width < Z₀.width) = true then Z₀ else X₀).qubits ∨
        q ∈ (if decide (X₀.width < Z₀.width) = true then X₀ else Z₀).qubits) →
        q ∈ X₀.qubits ∨ q ∈ Z₀.qubits := by
      intro q hq
      split_ifs at hq <;> tauto
    have hmono : ∀ X Z : Reg, (∀ q, (q ∈ X.qubits ∨ q ∈ Z.qubits) → q ∈ X₀.qubits ∨ q ∈ Z₀.qubits) →
        sf16r2_opA ctrl X Z ⊆ sf16r2_opA ctrl X₀ Z₀ := by
      intro X Z h q hq
      rcases hq with hq | hq | hq
      · exact (h q (Or.inl hq)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact (h q (Or.inr hq)).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hq)
    exact (sf16r2_strip_body rho ctrl fuel ih a
      (if decide (X₀.width < Z₀.width) = true then Z₀ else X₀)
      (if decide (X₀.width < Z₀.width) = true then X₀ else Z₀)
      (if decide (X₀.width < Z₀.width) = true then sz₀ else sx₀)
      (if decide (X₀.width < Z₀.width) = true then sx₀ else sz₀) o ho).trans (hmono _ _ hXZ)

theorem sf16r2_stripGate_support (rho : ℚ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) :
    (opsGate (stripOps rho ctrl a X Z false false)).qubitSupport ⊆ sf16r2_opA ctrl X Z :=
  sf16r2_opsGate_support _ _ (sf16r2_stripOpsFuel_support rho ctrl _ a X Z false false)

theorem sf16r2_macroSite_support (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (hf : ∀ φ x z, (f φ x z).qubitSupport ⊆ {q | q ∈ x.qubits ∨ q ∈ z.qubits})
    (hcf : ∀ c φ x z, (cf c φ x z).qubitSupport ⊆ {q | q = c ∨ q ∈ x.qubits ∨ q ∈ z.qubits})
    (G g : Gate) (h : macroSite? f cf G = some g) : g.qubitSupport ⊆ G.qubitSupport := by
  unfold macroSite? at h
  split at h
  · rename_i xe n₁ ze n₂ core ze' n₃ xe' n₄
    split_ifs at h with hc
    · obtain ⟨-, -, -, -, h5, h6⟩ := hc
      subst h5 h6
      split at h
      · rename_i φ xg zg
        split_ifs at h with hx
        cases h
        intro q hq
        have := hf φ xe'.active ze'.active hq
        simp only [Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq, ExtReg.ownedQubits,
          List.mem_append]
        rcases this with h | h <;> tauto
      · rename_i c φ xg zg
        split_ifs at h with hx
        cases h
        intro q hq
        have := hcf c φ xe'.active ze'.active hq
        simp only [Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq, ExtReg.ownedQubits,
          List.mem_append]
        rcases this with h | h | h <;> tauto
      · simp at h
  · simp at h

theorem sf16r2_unextendBy_support (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (hf : ∀ φ x z, (f φ x z).qubitSupport ⊆ {q | q ∈ x.qubits ∨ q ∈ z.qubits})
    (hcf : ∀ c φ x z, (cf c φ x z).qubitSupport ⊆ {q | q = c ∨ q ∈ x.qubits ∨ q ∈ z.qubits})
    (G : Gate) : (unextendBy f cf G).qubitSupport ⊆ G.qubitSupport := by
  induction G
  case seq U V ihU ihV =>
    unfold unextendBy
    split
    · rename_i g hg
      exact sf16r2_macroSite_support f cf hf hcf _ g hg
    · intro q hq
      simp only [Gate.qubitSupport, Set.mem_union] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inl (ihU hq)
      · exact Or.inr (ihV hq)
  case adj U ih =>
    exact ih
  all_goals exact subset_rfl

/-- **N12a.** The `fullBoardAF 1` rewrite does not enlarge the qubit support. -/
theorem sf16r2_fba_support (G : Gate) : (AF.fullBoardAF 1 G).qubitSupport ⊆ G.qubitSupport := by
  refine sf16r2_unextendBy_support _ _ ?_ ?_ G
  · intro φ x z q hq
    rcases sf16r2_stripGate_support 1 none φ x z hq with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (by simp)
  · intro c φ x z q hq
    rcases sf16r2_stripGate_support 1 (some c) φ x z hq with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Option.some.inj h).symm

theorem sf16r2_interval_disjoint (base catW carW : ℕ) :
    Disjoint (Reg.interval base catW) (Reg.interval (base + catW) carW) := by
  intro q h1 h2
  simp only [Reg.interval, List.mem_map, List.mem_range] at h1 h2
  obtain ⟨i, hi, rfl⟩ := h1
  obtain ⟨j, hj, hji⟩ := h2
  omega

theorem sf16r2_fits_aux (p : KParams) (hW : 4 ≤ p.W) (base : ℕ) (tHost : Option ℕ) (r bu b2 : Bool)
    (h1 : r = true → b2 = true) (h2 : bu = true → b2 = true) (h3 : b2 = true → r = true ∨ bu = true) :
    LayoutFits (if r = true then Form.b2r bigMstar else if bu = true then Form.b2u else Form.b3) p
      (KLayout.above base (if (!b2) = true then 0 else if r = true then p.W else p.W - 3)
        (if (!b2) = true then 0 else if r = true then p.W - 2 else p.W - 3) tHost) := by
  unfold LayoutFits
  refine ⟨hW, sf16r2_interval_disjoint _ _ _, ?_⟩
  cases r <;> cases bu <;> cases b2 <;> simp_all [KLayout.above, sf_interval_width]

/-- **N12b.** The catalyst-form layout fits (also when no scope is kicked: AF-B3). -/
theorem sf16r2_catForm_fits (σ : KScopes) (p : KParams) (hσ : ScopesOK σ p) (base : ℕ) (tHost : Option ℕ) :
    LayoutFits (sf_catForm σ) p (runLayout σ p base tHost) := by
  obtain ⟨hW, -⟩ := hσ
  have hany : (KScope.all.any fun s => match σ s with | some (.b2u) | some (.b2r _) => true | _ => false) = true →
      (σ.anyB2r = true ∨ (KScope.all.any fun s => σ s == some .b2u) = true) := by
    intro h
    obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp h
    cases hσs : σ s with
    | none => simp [hσs] at hs'
    | some f =>
      cases f with
      | b2u => right; exact List.any_eq_true.mpr ⟨s, hs, by simp [hσs]⟩
      | b2r m => left; exact List.any_eq_true.mpr ⟨s, hs, by simp [hσs]⟩
      | b3 => simp [hσs] at hs'
  have hb2 : σ.anyB2r = true → (KScope.all.any fun s => match σ s with | some (.b2u) | some (.b2r _) => true | _ => false) = true := by
    intro h
    obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨s, hs, ?_⟩
    cases hσs : σ s with
    | none => simp [hσs] at hs'
    | some f => cases f <;> simp [hσs] at hs' ⊢
  have hb2u : (KScope.all.any fun s => σ s == some .b2u) = true →
      (KScope.all.any fun s => match σ s with | some (.b2u) | some (.b2r _) => true | _ => false) = true := by
    intro h
    obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨s, hs, ?_⟩
    cases hσs : σ s with
    | none => simp [hσs] at hs'
    | some f => cases f <;> simp [hσs] at hs' ⊢
  exact sf16r2_fits_aux p hW base tHost _ _ _ hb2 hb2u hany

theorem sf16r2_lowerM_support (P : ShorLoweringPolicy) (g : MGate)
    (h : MWorkspaceOK (ofPolicyShaved P) g) :
    ∀ q ∈ ((ofPolicyShaved P).lowerM g h).lowSupport, q ∈ g.qubitSupport := by
  induction g with
  | unitary G =>
    intro q hq
    simp only [PhaseProductLowerer.lowerM, MLowGate.lowSupport] at hq
    exact sf_lowerGate_foot _ (ofPolicyShavedFacts P).footprint G h hq
  | seq a b iha ihb =>
    intro q hq
    simp only [PhaseProductLowerer.lowerM, MLowGate.lowSupport, Finset.mem_union] at hq
    simp only [MGate.qubitSupport, Set.mem_union]
    rcases hq with hq | hq
    · exact Or.inl (iha h.1 q hq)
    · exact Or.inr (ihb h.2 q hq)
  | measureReset q' =>
    intro q hq
    simpa [PhaseProductLowerer.lowerM, MLowGate.lowSupport, MGate.qubitSupport] using hq
  | ffPhase q' j =>
    intro q hq
    simpa [PhaseProductLowerer.lowerM, MLowGate.lowSupport, MGate.qubitSupport] using hq

theorem sf16r2_mapUnitary_support (f : Gate → Gate) (hf : ∀ G, (f G).qubitSupport ⊆ G.qubitSupport)
    (g : MGate) : (ReferenceAF.mapUnitary f g).qubitSupport ⊆ g.qubitSupport := by
  induction g with
  | unitary G => exact hf G
  | seq a b iha ihb =>
    intro q hq
    simp only [ReferenceAF.mapUnitary, MGate.qubitSupport, Set.mem_union] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl (iha hq)
    · exact Or.inr (ihb hq)
  | measureReset q' => exact subset_rfl
  | ffPhase q' j => exact subset_rfl

/-- **N12c.** Semiclassical support bound (REFUTE 3): the printed measured circuit's low support (control and
flag included) is below `layoutTop`. -/
theorem sf16r2_semiclassical_support (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ (ReferenceAF.j5Semiclassical P inst m).lowSupport,
      q < layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) := by
  intro q hq
  have h1 : q ∈ (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m)).qubitSupport :=
    sf16r2_lowerM_support P _
      (ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
        (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _)) q hq
  have h2 := sf16r2_mapUnitary_support (AF.fullBoardAF 1) sf16r2_fba_support _ h1
  have h3 : q ∈ semiclassicalQubits
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m)
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).flag :=
    Readout.orderFindingSemiclassical_support inst.a inst.N _
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m) h2
  refine sf_layoutTop_gt _ q ?_
  rcases h3 with h | h | h | h | h
  · left
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq (ofPolicyShaved P) inst m
    subst h
    exact List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self ..)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## N7: hybrid combinators on bare states -/

/-- Zero-error leaf: kicked circuit equals the printed one. -/
theorem sf16r2_KTrA_of_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (T : Set ℕ) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G)
    (h : lowerGateK P t (ofPolicyShaved P) k rho cls G hws = sf_printed P G hws) :
    sf16r2_KTrA qs P t k rho cls T G hws 0 := by
  intro w _ _
  rw [h, sub_self, norm_zero, zero_mul]

/-- Weakening: larger `T`, larger budget (budget nonnegative scaling). -/
theorem sf16r2_KTrA_mono (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (T T' : Set ℕ) (hT : T ⊆ T') (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) (b b' : ℝ)
    (hb : b ≤ b') (h : sf16r2_KTrA qs P t k rho cls T G hws b) : sf16r2_KTrA qs P t k rho cls T' G hws b' := by
  intro w hw hW
  have hw' : AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w :=
    AFP12.sf_cl_mono (fun b hb q hq => hb q (by
      rcases hq with hq | hq
      · exact Or.inl (hT hq)
      · exact Or.inr hq)) hw
  exact (h w hw' hW).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- printed circuit avoids the catalyst -/
theorem sf16r2_printed_foot (P : ShorLoweringPolicy) (k : KRun) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport) :
    ∀ q ∈ k.lay.cat.qubits, q ∉ (sf_printed P G hws).lowFootprint := by
  intro q hq hq'
  have := sf_N7_printed_footprint P (AF.fullBoardAF 1 G)
    (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) (Finset.mem_coe.2 hq')
  exact hfoot q hq (sf16r2_fba_support G this)

theorem sf16r2_printed_comm (P : ShorLoweringPolicy) (k : KRun) (G : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport)
    (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (sf_printed P G hws) (sf16r2_AttK qs k ψ) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (sf_printed P G hws) ψ) :=
  sf16r2_Att_comm _ _ _ _ (sf16r2_printed_foot P k G hws hfoot) ψ

theorem sf16r2_lowerGateK_seq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G1 G2 : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) :
    lowerGateK P t (ofPolicyShaved P) k rho cls (G1 ;; G2) hws =
      lowerGateK P t (ofPolicyShaved P) k rho cls G1 hws.1 ;; lowerGateK P t (ofPolicyShaved P) k rho cls G2 hws.2 := by
  simp only [lowerGateK, hmac]

theorem sf16r2_printed_seq (P : ShorLoweringPolicy) (G1 G2 : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; G2)) (hmac : macroArgs? (G1 ;; G2) = none) :
    sf_printed P (G1 ;; G2) hws = sf_printed P G1 hws.1 ;; sf_printed P G2 hws.2 := by
  have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq G1 G2) = none := by
    rw [sf_macroSite_eq, hmac]; rfl
  have e : AF.fullBoardAF 1 (Gate.seq G1 G2) = Gate.seq (AF.fullBoardAF 1 G1) (AF.fullBoardAF 1 G2) := by
    simp [AF.fullBoardAF, AF.unextendBy, hn]
  have h' := AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws
  unfold sf_printed
  have hh : (ofPolicyShaved P).GateWorkspaceOK (Gate.seq (AF.fullBoardAF 1 G1) (AF.fullBoardAF 1 G2)) := by
    rw [← e]; exact h'
  rw [PhaseProductLowerer.lowerGate_congr _ e h' hh]
  rfl

/-- Binary seq, per-side invariants `T1` (at `w`) and `T2` (at the printed image of `w`). -/
theorem sf16r2_KTrA_seq (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 : Set ℕ) (G1 G2 : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) (b1 b2 : ℝ)
    (h1 : sf16r2_KTrA qs P t k rho cls T1 G1 hws.1 b1) (h2 : sf16r2_KTrA qs P t k rho cls T2 G2 hws.2 b2)
    (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G1.qubitSupport)
    (hT2 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; G2) hws w →
        AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G2 hws.2
          (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w)) :
    sf16r2_KTrA qs P t k rho cls T1 (G1 ;; G2) hws (b1 + b2) := by
  intro w hCl hW
  obtain ⟨hCl2, hW2⟩ := hT2 w hCl hW
  have hW1 := hW.1
  rw [sf16r2_lowerGateK_seq P t k rho cls G1 G2 hws hmac, sf16r2_printed_seq P G1 G2 hws hmac]
  simp only [LowerGateClass.evalL_seq]
  refine (sf_hybrid_seq (sf_evalLin (qs := qs) (lowerGateK P t (ofPolicyShaved P) k rho cls G2 hws.2))
    (LowerGateClass.evalL (qs := qs) (sf_printed P G2 hws.2)) (sf_N1_norm _)
    (LowerGateClass.evalL (qs := qs) (lowerGateK P t (ofPolicyShaved P) k rho cls G1 hws.1))
    (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1)) (sf16r2_AttK qs k w)).trans ?_
  have a1 := h1 w hCl hW1
  have a2 := h2 _ hCl2 hW2
  rw [sf_N1_norm] at a2
  rw [← sf16r2_printed_comm P k G1 hws.1 hfoot w] at a2
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

/-- Ternary seq `G1 ;; (G2 ;; G3)` with three invariant sets (REFUTE 1: `core` = `U3 ;; (U4 ;; U5)` has the
host dirty at the middle state). -/
theorem sf16r2_KTrA_seq3 (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T1 T2 T3 : Set ℕ) (G1 G2 G3 : Gate)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; (G2 ;; G3)))
    (hmac1 : macroArgs? (G1 ;; (G2 ;; G3)) = none) (hmac2 : macroArgs? (G2 ;; G3) = none) (b1 b2 b3 : ℝ)
    (h1 : sf16r2_KTrA qs P t k rho cls T1 G1 hws.1 b1) (h2 : sf16r2_KTrA qs P t k rho cls T2 G2 hws.2.1 b2)
    (h3 : sf16r2_KTrA qs P t k rho cls T3 G3 hws.2.2 b3)
    (hfoot1 : ∀ q ∈ k.lay.cat.qubits, q ∉ G1.qubitSupport) (hfoot2 : ∀ q ∈ k.lay.cat.qubits, q ∉ G2.qubitSupport)
    (hT2 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs (T2 ∪ sf16r2_catSet k.lay) (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G2 hws.2.1
          (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w))
    (hT3 : ∀ w : qs.State, AFP12.sf_Cl qs (T1 ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (G1 ;; (G2 ;; G3)) hws w →
        AFP12.sf_Cl qs (T3 ∪ sf16r2_catSet k.lay)
          (LowerGateClass.evalL (qs := qs) (sf_printed P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w)) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G3 hws.2.2
          (LowerGateClass.evalL (qs := qs) (sf_printed P G2 hws.2.1)
            (LowerGateClass.evalL (qs := qs) (sf_printed P G1 hws.1) w))) :
    sf16r2_KTrA qs P t k rho cls T1 (G1 ;; (G2 ;; G3)) hws (b1 + b2 + b3) := by
  intro w hCl hW
  obtain ⟨hCl2, hW2⟩ := hT2 w hCl hW
  obtain ⟨hCl3, hW3⟩ := hT3 w hCl hW
  have hW1 := hW.1
  rw [sf16r2_lowerGateK_seq P t k rho cls G1 (G2 ;; G3) hws hmac1,
    sf16r2_printed_seq P G1 (G2 ;; G3) hws hmac1,
    sf16r2_lowerGateK_seq P t k rho cls G2 G3 hws.2 hmac2, sf16r2_printed_seq P G2 G3 hws.2 hmac2]
  simp only [LowerGateClass.evalL_seq]
  set K1 := lowerGateK P t (ofPolicyShaved P) k rho cls G1 hws.1
  set K2 := lowerGateK P t (ofPolicyShaved P) k rho cls G2 hws.2.1
  set K3 := lowerGateK P t (ofPolicyShaved P) k rho cls G3 hws.2.2
  set P1 := sf_printed P G1 hws.1
  set P2 := sf_printed P G2 hws.2.1
  set P3 := sf_printed P G3 hws.2.2
  have s1 := sf_hybrid_seq (sf_evalLin (qs := qs) K3) (LowerGateClass.evalL (qs := qs) P3) (sf_N1_norm _)
    (fun x => LowerGateClass.evalL (qs := qs) K2 (LowerGateClass.evalL (qs := qs) K1 x))
    (fun x => LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 x)) (sf16r2_AttK qs k w)
  have s2 := sf_hybrid_seq (sf_evalLin (qs := qs) K2) (LowerGateClass.evalL (qs := qs) P2) (sf_N1_norm _)
    (LowerGateClass.evalL (qs := qs) K1) (LowerGateClass.evalL (qs := qs) P1) (sf16r2_AttK qs k w)
  have a1 := h1 w hCl hW1
  have a2 := h2 _ hCl2 hW2
  have a3 := h3 _ hCl3 hW3
  rw [sf_N1_norm] at a2
  rw [sf_N1_norm, sf_N1_norm] at a3
  have c1 := sf16r2_printed_comm P k G1 hws.1 hfoot1 w
  have c2 := sf16r2_printed_comm P k G2 hws.2.1 hfoot2 (LowerGateClass.evalL (qs := qs) P1 w)
  have e2 : LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 (sf16r2_AttK qs k w)) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) P2 (LowerGateClass.evalL (qs := qs) P1 w)) := by
    rw [c1, c2]
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk] at s1 s2
  rw [← c1] at a2
  rw [← e2] at a3
  linarith

/-- Adjoint (via `sf_hybrid_adj`): invariants on the FORWARD image `printed (adj G) w`. -/
theorem sf16r2_KTrA_adj (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (T T' : Set ℕ) (G : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK G) (b : ℝ)
    (h : sf16r2_KTrA qs P t k rho cls T' G hws b) (hfoot : ∀ q ∈ k.lay.cat.qubits, q ∉ G.qubitSupport)
    (hI : ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      (ofPolicyShaved P).GateWorkspaceCleanState qs (Gate.adj G) hws w →
        AFP12.sf_Cl qs (T' ∪ sf16r2_catSet k.lay)
          (LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj G) hws) w) ∧
        (ofPolicyShaved P).GateWorkspaceCleanState qs G hws
          (LowerGateClass.evalL (qs := qs) (sf_printed P (Gate.adj G) hws) w)) :
    sf16r2_KTrA qs P t k rho cls T (Gate.adj G) hws b := by
  intro w hCl hW
  obtain ⟨hCl', hW'⟩ := hI w hCl hW
  have e : sf_printed P (Gate.adj G) hws = LowGate.adj (sf_printed P G hws) := rfl
  have eK : lowerGateK P t (ofPolicyShaved P) k rho cls (Gate.adj G) hws =
      LowGate.adj (lowerGateK P t (ofPolicyShaved P) k rho cls G hws) := rfl
  have hfp : ∀ q ∈ k.lay.cat.qubits, q ∉ (LowGate.adj (sf_printed P G hws)).lowFootprint := by
    intro q hq
    simpa [LowGate.lowFootprint] using sf16r2_printed_foot P k G hws hfoot q hq
  rw [eK, e]
  rw [e] at hCl' hW'
  set K := lowerGateK P t (ofPolicyShaved P) k rho cls G hws
  set Pr := sf_printed P G hws
  have hc : LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) (sf16r2_AttK qs k w) =
      sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w) :=
    sf16r2_Att_comm _ _ _ _ hfp w
  have key := sf_hybrid_adj (sf_evalLin (qs := qs) K) (sf_evalLin (qs := qs) Pr)
    (sf_evalLin (qs := qs) (LowGate.adj K)) (sf_evalLin (qs := qs) (LowGate.adj Pr))
    (fun φ => LowerGateClass.evalL_adj_apply K φ) (fun φ => LowerGateClass.evalL_adj_apply Pr φ)
    (fun a => sf_N1_norm _ a) (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) (sf16r2_AttK qs k w))
  simp only [sf_evalLin, LinearMap.coe_mk, AddHom.coe_mk, Readout.evalL_apply_adj] at key
  have hPr : LowerGateClass.evalL (qs := qs) Pr (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w))
      = sf16r2_AttK qs k w := by
    rw [← hc]; exact Readout.evalL_apply_adj Pr _
  rw [key, norm_sub_rev, hc]
  have a : ‖LowerGateClass.evalL (qs := qs) K (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w)) -
      LowerGateClass.evalL (qs := qs) Pr (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w))‖
      ≤ b * ‖LowerGateClass.evalL (qs := qs) (LowGate.adj Pr) w‖ := h _ hCl' hW'
  rw [sf_N1_norm, hPr] at a
  exact a

/-- Budget additivity on seq and adj (`ledgerUnits` additive; `epsOf` linear). -/
theorem sf16r2_budget_seq_adj (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (rho : ℚ)
    (cls : Classifier) (G1 G2 : Gate) (hws : (ofPolicyShaved P).GateWorkspaceOK (G1 ;; G2))
    (hmac : macroArgs? (G1 ;; G2) = none) :
    sf_budget P t k rho cls (G1 ;; G2) hws = sf_budget P t k rho cls G1 hws.1 + sf_budget P t k rho cls G2 hws.2 ∧
    ∀ (G : Gate) (hw : (ofPolicyShaved P).GateWorkspaceOK G),
      sf_budget P t k rho cls (Gate.adj G) hw = sf_budget P t k rho cls G hw := by
  refine ⟨?_, fun G hw => rfl⟩
  unfold sf_budget
  rw [sf16r2_lowerGateK_seq P t (k.withMode .ledger) rho cls G1 G2 hws hmac]
  simp only [ledgerUnits]
  unfold epsOf
  push_cast
  ring

/-! ## N8: macro leaf and unkicked atoms -/

/-! ## N9, N10: QFT twiddle leaf and kicked QFT -/

/-! ## N14: host restoration through step 3 ;; step 4 (on printed states) -/

theorem sf16r2_ket_cl_inv {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    {Q : qs.Basis → Prop} {b : qs.Basis} (h : CleanClosure Q (qs.ket b)) : Q b := by
  by_contra hn
  exact qs.ket_ne_zero b (AFP12.sf_cl_inter_zero Q h (CleanClosure.ket b hn))

/-- **N14.** From a `sf_S ∪ scratch ∪ E`-clean bare state with clean workspace, the printed `step3` then the
printed `step4` restore the scratch (`AF.scratch_host` part 2 lifted by `sf_cl_map`). -/
theorem sf16r2_host_restore (P : ShorLoweringPolicy) (hP : P.Admissible) (c N ctrl : ℕ)
    (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hl : ModMulCoreLayout data work flag ctrl)
    (hc : ctrl ∉ scratch.ownedQubits) (E : Set ℕ)
    (hE : ∀ q ∈ E, q ∉ (step3 N (data.grow 1) scratch flag).sf_writeSupport ∧
      q ∉ (step4 N (data.grow 1) work scratch flag hs4).sf_writeSupport)
    (hws3 : (ofPolicyShaved P).GateWorkspaceOK (step3 N (data.grow 1) scratch flag))
    (hws4 : (ofPolicyShaved P).GateWorkspaceOK (step4 N (data.grow 1) work scratch flag hs4))
    (w : qs.State) (hw0 : AFP12.sf_Cl qs (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E) w)
    (hwc3 : (ofPolicyShaved P).GateWorkspaceCleanState qs (step3 N (data.grow 1) scratch flag) hws3 w)
    (hwc4 : (ofPolicyShaved P).GateWorkspaceCleanState qs (step4 N (data.grow 1) work scratch flag hs4) hws4
      (LowerGateClass.evalL (qs := qs) (sf_printed P (step3 N (data.grow 1) scratch flag) hws3) w)) :
    AFP12.sf_Cl qs (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E)
      (LowerGateClass.evalL (qs := qs) (sf_printed P (step4 N (data.grow 1) work scratch flag hs4) hws4)
        (LowerGateClass.evalL (qs := qs) (sf_printed P (step3 N (data.grow 1) scratch flag) hws3) w)) := by
  -- write-support disjointness
  have hd := AFP12.sf_disjoint_core (c := c) (N := N) (ctrl := ctrl) (flag := flag) hw hs4
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨_, _, d3, d4, _⟩ := hd
  obtain ⟨_, _, n3, n4, _⟩ := hn
  have P3S : AFP12.sf_Pres qs (AFP12.sf_S data work scratch) (step3 N (data.grow 1) scratch flag) :=
    AFP12.sf_pres_of_write n3 d3
  have hd3 : _root_.Disjoint (AFP12.sf_S data work scratch ∪ E) (step3 N (data.grow 1) scratch flag).sf_writeSupport := by
    rw [Set.disjoint_left]
    rintro q (h | h) hq
    · exact Set.disjoint_left.mp d3 h hq
    · exact (hE q h).1 hq
  have hd4 : _root_.Disjoint (AFP12.sf_S data work scratch ∪ E)
      (step4 N (data.grow 1) work scratch flag hs4).sf_writeSupport := by
    rw [Set.disjoint_left]
    rintro q (h | h) hq
    · exact Set.disjoint_left.mp d4 h hq
    · exact (hE q h).2 hq
  have hpres : AFP12.sf_Pres qs (AFP12.sf_S data work scratch ∪ E)
      (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4) :=
    AFP12.sf_pres_seq (AFP12.sf_pres_of_write n3 hd3) (AFP12.sf_pres_of_write n4 hd4)
  -- printed = eval
  have hClS : AFP12.sf_Cl qs (AFP12.sf_S data work scratch) w :=
    AFP12.sf_cl_mono (fun b hb q hq => hb q (Or.inl (Or.inl hq))) hw0
  have h3 := AFP12.sf_Tr_step3 (qs := qs) (y := data) (work := work) (scratch := scratch) (flag := flag)
    P hws3 w hClS hwc3
  have e3 : LowerGateClass.evalL (qs := qs) (sf_printed P (step3 N (data.grow 1) scratch flag) hws3) w =
      qs.eval (step3 N (data.grow 1) scratch flag) w :=
    (lowerGate_correctness qs (ofPolicyShaved P) hP _ _ w h3.1).trans h3.2
  rw [e3] at hwc4 ⊢
  have hClS1 : AFP12.sf_Cl qs (AFP12.sf_S data work scratch) (qs.eval (step3 N (data.grow 1) scratch flag) w) :=
    AFP12.sf_pres_cl P3S hClS
  have h4 := AFP12.sf_Tr_step4 (qs := qs) P hP hs4 hws4 _ hClS1 hwc4
  have e4 : LowerGateClass.evalL (qs := qs)
      (sf_printed P (step4 N (data.grow 1) work scratch flag hs4) hws4)
      (qs.eval (step3 N (data.grow 1) scratch flag) w) =
      qs.eval (step4 N (data.grow 1) work scratch flag hs4) (qs.eval (step3 N (data.grow 1) scratch flag) w) :=
    (lowerGate_correctness qs (ofPolicyShaved P) hP _ _ _ h4.1).trans h4.2
  rw [e4, ← QSemantics.eval_seq]
  -- the lift
  refine AFP12.sf_cl_map (P := AFP12.sf_P0 qs _) (Q := AFP12.sf_P0 qs _)
    (qs.eval (step3 N (data.grow 1) scratch flag ;; step4 N (data.grow 1) work scratch flag hs4))
    (fun a b => GateSemanticsCore.eval_add (qs := qs) _ a b)
    (fun a v => GateSemanticsCore.eval_smul (qs := qs) _ a v) ?_ hw0
  intro b hb
  have hz : ∀ r : Reg, (∀ q ∈ r.qubits, q ∈ (AFP12.sf_S data work scratch ∪ {q | q ∈ scratch.active.qubits} ∪ E)) →
      FreshZero r b :=
    fun r hr => AFP12.sf_freshZero_of_bits r b (fun q hq => hb q (hr q hq))
  obtain ⟨b', hev, hsc, -, -, -⟩ := (scratch_host c N ctrl data work scratch flag hw hs4 hl hc).2 qs b
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inl (List.mem_of_mem_take hq)))))
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inr (Or.inl (List.mem_of_mem_take hq))))))
    (hz _ (fun q hq => Or.inl (Or.inr hq)))
    (hz _ (fun q hq => Or.inl (Or.inl (Or.inr (Or.inr (List.mem_of_mem_take hq))))))
  rw [hev]
  refine CleanClosure.ket b' (fun q hq => ?_)
  rcases hq with (h | h) | h
  · have hag := sf16r2_ket_cl_inv (hev ▸ hpres b)
    exact (hag q (Or.inl h)).trans (hb q (Or.inl (Or.inl h)))
  · exact bit_of_toNat_zero_of_mem _ b' hsc h
  · have hag := sf16r2_ket_cl_inv (hev ▸ hpres b)
    exact (hag q (Or.inr h)).trans (hb q (Or.inr h))

/-! ## N13: the J5 structure with invariants (`rho = 1`, `t = .bands`, `cls = j5Classifier RL`) -/

/-! ## N15: coherent start, catalyst invariance, printed success -/

end Nodes

section NodesM

/-! ## N15c, N16, N17: the printed success bound and the measured side (`QSemantics.{0}`) -/

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

end NodesM

end SF16


end AF
end Shor
