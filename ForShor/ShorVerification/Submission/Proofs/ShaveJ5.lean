import ForShor.ShorVerification.Submission.ShaveJ5
import ForShor.ShorVerification.Implementation.AF.Proofs.Sites
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Lowering
import ForShor.ShorVerification.Implementation.Readout.Proofs.LocalityTight
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# J5 whole-circuit correctness: proofs (package P-AF12)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF12/run1` (`lean/Final.lean`; check-final 4/4,
sf-judge and reference judges faithful, $12.17). Run declarations verbatim (`sf_*`), wrapped in `namespace Shor.AFP12`;
the one dot-notation helper `Gate.sf_writeSupport` is declared as `_root_.Shor.Gate.sf_writeSupport` so `U.sf_writeSupport`
still resolves; the run's skeleton module docstring is dropped. The last section gives the reference names of
`build_scope/packages/P-AF12/_judge/Reference.lean` in `Shor.PhaseProductLowerer.ReferenceAF`.

Results: `J5AgreeStmt P`, `J5CoherentCorrectStmt P`, `J5SemiclassicalCorrectStmt P` for every policy `P`
(`Submission/ShaveJ5.lean`).
-/

namespace Shor

open QSemantics

open PhaseProductLowerer

open _root_.Shor.Reference

namespace AFP12


/-! ## Helper definitions -/

/-- The qubit set of a register. -/
def sf_regSet (r : Reg) : Set ℕ := {q | q ∈ r.qubits}

/-- The macro extension bits: data reserve without the carry, and the work and scratch reserves. -/
def sf_S (y work scratch : ExtReg) : Set ℕ :=
  {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits ∨ q ∈ scratch.reserve.qubits}

/-- The qubits a gate can change (an over-approximation; `idealCtrlModMul` is everything). -/
def _root_.Shor.Gate.sf_writeSupport : Gate → Set ℕ
  | .id => ∅
  | .seq U V => U.sf_writeSupport ∪ V.sf_writeSupport
  | .adj U => U.sf_writeSupport
  | .H p => {p}
  | .X p => {p}
  | .CNOT _ t => {t}
  | .Toffoli _ _ t => {t}
  | .QFT r => sf_regSet r.active
  | .RadixReverse r _ => sf_regSet r
  | .SignedPhaseProd _ _ _ => ∅
  | .CSignedPhaseProd _ _ _ _ => ∅
  | .CmpGeConst _ _ _ flag => {flag}
  | .CSubConst _ data _ _ => sf_regSet data.active
  | .ShiftL r _ => sf_regSet r.active
  | .ShiftR r _ => sf_regSet r.active
  | .Negate r => sf_regSet r.active
  | .AddScaled dst _ _ _ => sf_regSet dst.active
  | .zeroExtend _ _ => ∅
  | .signExtend r n => sf_regSet (r.newBits n)
  | .zeroDealloc _ _ => ∅
  | .signDealloc r n => sf_regSet (r.newBits n)
  | .idealCtrlModMul _ _ _ _ => Set.univ

section Defs

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- `U` does not change the bits of `S`: the image of each ket stays in the span of kets agreeing
with it on `S`. -/
def sf_Pres [GateSemanticsCore qs] (S : Set ℕ) (U : Gate) : Prop :=
  ∀ b : qs.Basis,
    CleanClosure (fun b' : qs.Basis => ∀ q ∈ S, RegEncoding.bit q b' = RegEncoding.bit q b)
      (qs.eval U (qs.ket b))

/-- The kets whose `S`-bits are all zero. -/
def sf_P0 (S : Set ℕ) : qs.Basis → Prop := fun b => ∀ q ∈ S, RegEncoding.bit q b = false

/-- The span of kets with `S`-bits all zero. -/
def sf_Cl (S : Set ℕ) : qs.State → Prop := CleanClosure (sf_P0 qs S)

/-- `G'` agrees with `G` on the span of `S`-clean kets. -/
def sf_Ag [GateSemanticsCore qs] (S : Set ℕ) (G G' : Gate) : Prop :=
  ∀ ψ : qs.State, sf_Cl qs S ψ → qs.eval G' ψ = qs.eval G ψ

/-- Workspace transport: from an `S`-clean state, workspace cleanliness of `G` gives that of `G'`,
and `G'` acts as `G`. -/
noncomputable def sf_Tr [GateSemanticsCore qs] [LowerGateClass qs] (L : PhaseProductLowerer)
    (S : Set ℕ) (G G' : Gate) (hws : L.GateWorkspaceOK G) (hws' : L.GateWorkspaceOK G') : Prop :=
  ∀ ψ : qs.State, sf_Cl qs S ψ →
    L.GateWorkspaceCleanState qs G hws ψ →
      L.GateWorkspaceCleanState qs G' hws' ψ ∧ qs.eval G' ψ = qs.eval G ψ

/-- Branchwise `S`-cleanliness preservation for a measured program. -/
noncomputable def sf_MPres [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]
    (S : Set ℕ) (G : MGate) : Prop :=
  ∀ ψ : MState qs, (∀ r, sf_Cl qs S (ψ r)) → ∀ r, sf_Cl qs S (G.eval ψ r)

/-- Branchwise agreement of two measured programs on `S`-clean branching states. -/
noncomputable def sf_MAg [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]
    (S : Set ℕ) (G G' : MGate) : Prop :=
  ∀ ψ : MState qs, (∀ r, sf_Cl qs S (ψ r)) → G'.eval ψ = G.eval ψ

/-- Measured-program workspace transport (branchwise `sf_Tr`). -/
noncomputable def sf_MTr [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]
    (L : PhaseProductLowerer) (S : Set ℕ) (G G' : MGate) (hws : MWorkspaceOK L G)
    (hws' : MWorkspaceOK L G') : Prop :=
  ∀ ψ : MState qs, (∀ r, sf_Cl qs S (ψ r)) →
    MWorkspaceCleanState qs L G hws ψ →
      MWorkspaceCleanState qs L G' hws' ψ ∧ G'.eval ψ = G.eval ψ

end Defs

/-! ## N2 and N4 (proved) -/

section N2N4

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

omit [GateSemanticsFacts qs] in
/-- N2(i): orthogonality of the `P` and `¬P` closures. -/
theorem sf_cl_orth (P : qs.Basis → Prop) {s d : qs.State}
    (hs : CleanClosure P s) (hd : CleanClosure (fun b => ¬ P b) d) : inner ℂ s d = 0 := by
  induction hs with
  | zero => simp
  | ket b hb =>
    induction hd with
    | zero => simp
    | ket b' hb' =>
      exact qs.ket_inner_eq_zero_of_ne (fun h => hb' (h ▸ hb))
    | add h1 h2 i1 i2 => simp [inner_add_right, i1, i2]
    | smul a h i => simp [inner_smul_right, i]
  | add h1 h2 i1 i2 => simp [inner_add_left, i1, i2]
  | smul a h i => simp [inner_smul_left, i]

omit [GateSemanticsFacts qs] in
/-- N2(ii): every state splits into a `P` part and a `¬P` part. -/
theorem sf_cl_decomp (P : qs.Basis → Prop) (ψ : qs.State) :
    ∃ s d, CleanClosure P s ∧ CleanClosure (fun b => ¬ P b) d ∧ ψ = s + d := by
  refine qs.state_induction
    (fun ψ => ∃ s d, CleanClosure P s ∧ CleanClosure (fun b => ¬ P b) d ∧ ψ = s + d)
    ⟨0, 0, CleanClosure.zero, CleanClosure.zero, by simp⟩ ?_ ?_ ?_ ψ
  · rintro ψ φ ⟨s, d, hs, hd, rfl⟩ ⟨s', d', hs', hd', rfl⟩
    exact ⟨s + s', d + d', hs.add hs', hd.add hd', by abel⟩
  · rintro a ψ ⟨s, d, hs, hd, rfl⟩
    exact ⟨a • s, a • d, hs.smul a, hd.smul a, by simp [smul_add]⟩
  · intro b
    by_cases h : P b
    · exact ⟨qs.ket b, 0, CleanClosure.ket b h, CleanClosure.zero, by simp⟩
    · exact ⟨0, qs.ket b, CleanClosure.zero, CleanClosure.ket b h, by simp⟩

omit [GateSemanticsFacts qs] in
theorem sf_cl_inter_zero (P : qs.Basis → Prop) {v : qs.State}
    (hs : CleanClosure P v) (hd : CleanClosure (fun b => ¬ P b) v) : v = 0 :=
  inner_self_eq_zero.mp (sf_cl_orth P hs hd)

omit [GateSemanticsFacts qs] in
/-- N2(iii): two-sided preservation by `f` gives preservation by its left inverse `g`. -/
theorem sf_cl_adj (P : qs.Basis → Prop) (f g : qs.State → qs.State)
    (hfadd : ∀ x y, f (x + y) = f x + f y) (_hfsmul : ∀ (a : ℂ) x, f (a • x) = a • f x)
    (hgf : ∀ x, g (f x) = x) (hg0 : g 0 = 0)
    (hS : ∀ x, CleanClosure P x → CleanClosure P (f x))
    (hD : ∀ x, CleanClosure (fun b => ¬ P b) x → CleanClosure (fun b => ¬ P b) (f x))
    {ψ : qs.State} (hψ : CleanClosure P ψ) (hfg : f (g ψ) = ψ) : CleanClosure P (g ψ) := by
  obtain ⟨s, d, hs, hd, hdec⟩ := sf_cl_decomp P (g ψ)
  have h1 : ψ = f s + f d := by
    rw [← hfg, hdec, hfadd]
  have h2 : f d = ψ - f s := by rw [h1]; abel
  have h3 : CleanClosure P (f d) := by
    rw [h2]
    have : CleanClosure P (ψ + (-1 : ℂ) • f s) := hψ.add ((hS s hs).smul _)
    simpa [sub_eq_add_neg] using this
  have h4 := sf_cl_inter_zero P h3 (hD d hd)
  have h5 : d = 0 := by
    have := congrArg g h4
    rw [hgf, hg0] at this
    exact this
  rw [hdec, h5, add_zero]
  exact hs

omit [GateSemanticsFacts qs] in
theorem sf_cl_mono {P Q : qs.Basis → Prop} (h : ∀ b, P b → Q b) {ψ : qs.State}
    (hψ : CleanClosure P ψ) : CleanClosure Q ψ := by
  induction hψ with
  | zero => exact CleanClosure.zero
  | ket b hb => exact CleanClosure.ket b (h b hb)
  | add _ _ i1 i2 => exact i1.add i2
  | smul a _ i => exact i.smul a

omit [GateSemanticsFacts qs] in
theorem sf_cl_map {P Q : qs.Basis → Prop} (f : qs.State → qs.State)
    (hfadd : ∀ x y, f (x + y) = f x + f y) (hfsmul : ∀ (a : ℂ) x, f (a • x) = a • f x)
    (hk : ∀ b, P b → CleanClosure Q (f (qs.ket b))) {ψ : qs.State}
    (hψ : CleanClosure P ψ) : CleanClosure Q (f ψ) := by
  induction hψ with
  | zero =>
    have : f 0 = 0 := by simpa using hfsmul (0 : ℂ) 0
    rw [this]; exact CleanClosure.zero
  | ket b hb => exact hk b hb
  | add _ _ i1 i2 => rw [hfadd]; exact i1.add i2
  | smul a _ i => rw [hfsmul]; exact i.smul a

/-- N2: `sf_Pres` is closed under adjoint. -/
theorem sf_pres_adj {S : Set ℕ} {U : Gate} (h : sf_Pres qs S U) : sf_Pres qs S (Gate.adj U) := by
  intro b
  have hadd : ∀ x y, qs.eval U (x + y) = qs.eval U x + qs.eval U y :=
    fun x y => GateSemanticsCore.eval_add (qs := qs) U x y
  have hsm : ∀ (a : ℂ) x, qs.eval U (a • x) = a • qs.eval U x :=
    fun a x => GateSemanticsCore.eval_smul (qs := qs) U a x
  have hg0 : qs.eval (Gate.adj U) 0 = 0 := by
    simp
  refine sf_cl_adj (fun b' : qs.Basis => ∀ q ∈ S, RegEncoding.bit q b' = RegEncoding.bit q b)
    (qs.eval U) (qs.eval (Gate.adj U)) hadd hsm
    (fun x => GateSemanticsCore.eval_adj_apply (qs := qs) U x) hg0 ?_ ?_
    (CleanClosure.ket b (fun _ _ => rfl))
    (GateSemanticsCore.eval_apply_adj (qs := qs) U _)
  · intro x hx
    refine sf_cl_map _ hadd hsm (fun b' hb' => sf_cl_mono ?_ (h b')) hx
    intro b'' h'' q hq
    rw [h'' q hq, hb' q hq]
  · intro x hx
    refine sf_cl_map _ hadd hsm (fun b' hb' => sf_cl_mono ?_ (h b')) hx
    intro b'' h'' hP
    exact hb' (fun q hq => (h'' q hq).symm.trans (hP q hq))

/-- N2: `sf_Pres` is closed under sequencing. -/
theorem sf_pres_seq {S : Set ℕ} {U V : Gate} (hU : sf_Pres qs S U) (hV : sf_Pres qs S V) :
    sf_Pres qs S (U ;; V) := by
  intro b
  have hadd : ∀ x y, qs.eval V (x + y) = qs.eval V x + qs.eval V y :=
    fun x y => GateSemanticsCore.eval_add (qs := qs) V x y
  have hsm : ∀ (a : ℂ) x, qs.eval V (a • x) = a • qs.eval V x :=
    fun a x => GateSemanticsCore.eval_smul (qs := qs) V a x
  rw [QSemantics.eval_seq]
  refine sf_cl_map _ hadd hsm (fun b' hb' => sf_cl_mono ?_ (hV b')) (hU b)
  intro b'' h'' q hq
  rw [h'' q hq, hb' q hq]

/-- N2: a gate preserving the bits of `S` preserves the span of `S`-clean kets. -/
theorem sf_pres_cl {S : Set ℕ} {U : Gate} (h : sf_Pres qs S U) {ψ : qs.State}
    (hψ : sf_Cl qs S ψ) : sf_Cl qs S (qs.eval U ψ) := by
  have hadd : ∀ x y, qs.eval U (x + y) = qs.eval U x + qs.eval U y :=
    fun x y => GateSemanticsCore.eval_add (qs := qs) U x y
  have hsm : ∀ (a : ℂ) x, qs.eval U (a • x) = a • qs.eval U x :=
    fun a x => GateSemanticsCore.eval_smul (qs := qs) U a x
  refine sf_cl_map _ hadd hsm (fun b' hb' => sf_cl_mono ?_ (h b')) hψ
  intro b'' h'' q hq
  rw [h'' q hq]; exact hb' q hq

/-- all listed bits zero implies `FreshZero` of a register -/
theorem sf_freshZero_of_bits {Basis : Type*} [RegEncoding Basis] (r : Reg) (b : Basis)
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = false) : FreshZero r b := by
  unfold FreshZero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < regSize r
  · have := RegEncoding.bit_eq_testBit_toNat (r := r) (b := b) ⟨i, hi⟩
    rw [← this]; exact h _ (List.get_mem _ _)
  · have hlt : RegEncoding.toNat r b < 2 ^ regSize r := by
      simpa [ASize] using RegEncoding.toNat_lt_ASize (r := r) (b := b)
    exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_gt hi)))

/-- N4: the uncontrolled AF site agrees with the macro on `S`-clean states, when the macro's
extension bits lie in `S`. -/
theorem sf_site_agree (S : Set ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    {ψ : qs.State} (hψ : sf_Cl qs S ψ) :
    qs.eval (AF.stripUsingGate 1 phi x z) ψ = qs.eval (Gate.PhaseProdUsing phi x z ws) ψ := by
  induction hψ with
  | zero =>
    have h0 : ∀ U, qs.eval U (0 : qs.State) = 0 := fun U => by
      simp
    rw [h0, h0]
  | ket b hb =>
    have hc : ws.Clean b := ⟨sf_freshZero_of_bits _ b (fun q hq => hb q (hx q hq)),
      sf_freshZero_of_bits _ b (fun q hq => hb q (hz q hq))⟩
    rw [(AF.stripUsing_correct qs 1).1 le_rfl phi x z ws.xz_disjoint,
      AF.phaseProdUsingAF_agrees qs phi x z ws b hc]
  | add h1 h2 i1 i2 =>
    simp only [QSemantics.eval, GateSemanticsCore.eval_add] at i1 i2 ⊢; rw [i1, i2]
  | smul a h i => simp only [QSemantics.eval, GateSemanticsCore.eval_smul] at i ⊢; rw [i]

/-- N4: the controlled twin (needs the control outside both operands). -/
theorem sf_csite_agree (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    {ψ : qs.State} (hψ : sf_Cl qs S ψ) :
    qs.eval (AF.cStripUsingGate 1 ctrl phi x z) ψ = qs.eval (Gate.CPhaseProdUsing ctrl phi x z ws) ψ := by
  induction hψ with
  | zero =>
    have h0 : ∀ U, qs.eval U (0 : qs.State) = 0 := fun U => by
      simp
    rw [h0, h0]
  | ket b hb =>
    have hc : ws.Clean b := ⟨sf_freshZero_of_bits _ b (fun q hq => hb q (hx q hq)),
      sf_freshZero_of_bits _ b (fun q hq => hb q (hz q hq))⟩
    rw [(AF.stripUsing_correct qs 1).2 le_rfl ctrl phi x z ws.xz_disjoint hcx hcz,
      AF.cPhaseProdUsingAF_ket qs ctrl phi x z ws.xz_disjoint hcx hcz b,
      GateSemanticsFacts.eval_CPhaseProdUsing_ket qs ctrl phi x z ws b hc]
  | add h1 h2 i1 i2 =>
    simp only [QSemantics.eval, GateSemanticsCore.eval_add] at i1 i2 ⊢; rw [i1, i2]
  | smul a h i => simp only [QSemantics.eval, GateSemanticsCore.eval_smul] at i ⊢; rw [i]

end N2N4

/-! ## N1 (prover A). NOTE: uses sf_pres_seq and sf_pres_adj, so this block must come AFTER the N2 section. -/

section N1

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem sf_pres_of_basis {S : Set ℕ} {U : Gate} (f : qs.Basis → qs.Basis)
    (hU : ∀ b, qs.eval U (qs.ket b) = qs.ket (f b))
    (hf : ∀ b, ∀ q ∈ S, RegEncoding.bit q (f b) = RegEncoding.bit q b) : sf_Pres qs S U :=
  fun b => by
    rw [hU]; exact CleanClosure.ket _ (hf b)

theorem sf_pres_of_diag {S : Set ℕ} {U : Gate} (s : qs.Basis → ℂ)
    (hU : ∀ b, qs.eval U (qs.ket b) = s b • qs.ket b) : sf_Pres qs S U :=
  fun b => by
    rw [hU]; exact CleanClosure.smul _ (CleanClosure.ket _ (fun _ _ => rfl))

/-- N1. A gate with no `idealCtrlModMul` whose write support avoids `S` preserves the bits of `S`. -/
theorem sf_pres_of_write {S : Set ℕ} {U : Gate} (hU : U.NoIdeal)
    (hS : _root_.Disjoint S U.sf_writeSupport) : sf_Pres qs S U := by
  rw [Set.disjoint_left] at hS
  induction U with
  | id =>
    intro b
    simp only [QSemantics.eval, GateSemanticsCore.eval_id]
    exact CleanClosure.ket _ (fun _ _ => rfl)
  | seq U V ihU ihV =>
    refine sf_pres_seq (ihU hU.1 ?_) (ihV hU.2 ?_)
    · intro q hq h; exact hS hq (Or.inl h)
    · intro q hq h; exact hS hq (Or.inr h)
  | adj U ih => exact sf_pres_adj (ih hU hS)
  | H p =>
    have hp : ∀ q ∈ S, q ≠ p := fun q hq e => hS hq (by simp [Gate.sf_writeSupport, e])
    intro b
    rw [HadamardSemantics.eval_H_ket]
    have hw : ∀ v, ∀ q ∈ S, RegEncoding.bit q (RegEncoding.writeNat (qubitReg p) v b)
        = RegEncoding.bit q b :=
      fun v q hq => RegEncoding.bit_writeNat_out _ _ _ _ (Readout.not_mem_qubitReg.mpr (hp q hq))
    exact CleanClosure.smul _ (CleanClosure.add (CleanClosure.ket _ (hw 0))
      (CleanClosure.smul _ (CleanClosure.ket _ (hw 1))))
  | X p =>
    refine sf_pres_of_basis (Readout.flipBit p) (fun b => Readout.eval_X_ket_flipBit p b) ?_
    intro b q hq
    exact Readout.bit_flipBit_ne (fun e => hS hq (by simp [Gate.sf_writeSupport, e])) b
  | CNOT a t =>
    refine sf_pres_of_basis _ (ClassicalReversibleSemantics.eval_CNOT_ket a t) ?_
    intro b q hq
    exact Readout.bit_cnotBasis_of_ne (fun e => hS hq (by simp [Gate.sf_writeSupport, e])) b
  | Toffoli a a' t =>
    refine sf_pres_of_basis _ (ClassicalReversibleSemantics.eval_Toffoli_ket a a' t) ?_
    intro b q hq
    exact Readout.bit_toffoliBasis_of_ne (fun e => hS hq (by simp [Gate.sf_writeSupport, e])) b
  | QFT r =>
    intro b
    rw [QFTSemantics.eval_QFT_ket]
    refine CleanClosure.smul _ ?_
    refine Finset.sum_induction _ (fun ψ => CleanClosure _ ψ)
      (fun _ _ h1 h2 => CleanClosure.add h1 h2) CleanClosure.zero ?_
    intro y _
    refine CleanClosure.smul _ (CleanClosure.ket _ ?_)
    intro q hq
    exact RegEncoding.bit_writeNat_out _ _ _ _
      (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h))
  | RadixReverse r m =>
    refine sf_pres_of_basis _ (RadixReverseSemantics.eval_RadixReverse_ket_total r m) ?_
    intro b q hq
    exact Readout.bit_radixReverseBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | SignedPhaseProd phi x z =>
    exact sf_pres_of_diag _ (PhaseSemantics.eval_SignedPhaseProd_ket phi x z)
  | CSignedPhaseProd ctrl phi x z =>
    refine sf_pres_of_diag (fun b => if RegEncoding.bit ctrl b then
      Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
        (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) else 1) fun b => ?_
    rw [PhaseSemantics.eval_CSignedPhaseProd_ket]
    split_ifs <;> simp
  | CmpGeConst N d s f =>
    refine sf_pres_of_basis _ (ModularArithmeticSemantics.eval_CmpGeConst_ket N d s f) ?_
    intro b q hq
    exact Readout.bit_cmpGeConstBasis_of_ne (fun e => hS hq (by simp [Gate.sf_writeSupport, e])) b
  | CSubConst N d s f =>
    refine sf_pres_of_basis _ (ModularArithmeticSemantics.eval_CSubConst_ket N d s f) ?_
    intro b q hq
    exact Readout.bit_csubConstBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | ShiftL r n =>
    refine sf_pres_of_basis _ (ArithmeticSemantics.eval_ShiftL_ket_total r n) ?_
    intro b q hq
    exact Readout.bit_shiftLBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | ShiftR r n =>
    refine sf_pres_of_basis _ (ArithmeticSemantics.eval_ShiftR_ket_total r n) ?_
    intro b q hq
    exact Readout.bit_shiftRBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | Negate r =>
    refine sf_pres_of_basis _ (ArithmeticSemantics.eval_Negate_ket_total r) ?_
    intro b q hq
    exact Readout.bit_negateBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | AddScaled d s ng sh =>
    refine sf_pres_of_basis _ (ArithmeticSemantics.eval_AddScaled_ket_total d s ng sh) ?_
    intro b q hq
    exact Readout.bit_addScaledBasis_of_not_mem (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | zeroExtend r n =>
    intro b
    rw [ExtensionSemantics.eval_zeroExtend]
    exact CleanClosure.ket _ (fun _ _ => rfl)
  | signExtend r n =>
    refine sf_pres_of_basis _ (ExtensionSemantics.eval_signExtend_ket_total r n) ?_
    intro b q hq
    exact Readout.bit_signExtendBasis_of_not_mem_exact (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | zeroDealloc r n =>
    intro b
    rw [ExtensionSemantics.eval_zeroDealloc]
    exact CleanClosure.ket _ (fun _ _ => rfl)
  | signDealloc r n =>
    refine sf_pres_of_basis _ (ExtensionSemantics.eval_signDealloc_ket_total r n) ?_
    intro b q hq
    exact Readout.bit_signExtendBasis_of_not_mem_exact (fun h => hS hq (by simpa [Gate.sf_writeSupport, sf_regSet] using h)) b
  | idealCtrlModMul _ _ _ _ => exact hU.elim

end N1

/-! ## N3: write-set disjointness for the circuits -/

section N3

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- Write support of `H_reg`. -/
theorem sf_H_reg_writeSupport (r : Reg) : (H_reg r).sf_writeSupport ⊆ sf_regSet r := by
  have key : ∀ (l : List ℕ) (acc : Gate),
      (l.foldl (fun acc q => Gate.H q ;; acc) acc).sf_writeSupport ⊆
        acc.sf_writeSupport ∪ {q | q ∈ l} := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc q hq
      rcases ih _ hq with h | h
      · simp only [Gate.sf_writeSupport, Set.mem_union, Set.mem_singleton_iff] at h
        rcases h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
  intro q hq
  rcases key _ _ hq with h | h
  · simp [Gate.sf_writeSupport] at h
  · exact h

/-- Write support of `initY1`. -/
theorem sf_initY1_writeSupport (r : Reg) : (initY1 r).sf_writeSupport ⊆ sf_regSet r := by
  intro q hq
  unfold initY1 at hq
  split at hq
  · simp [Gate.sf_writeSupport] at hq
  · rename_i q0 rest h
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hq
    show q ∈ r.qubits
    rw [h, hq]
    exact List.mem_cons_self ..

/-- The macro extension bits are outside the active qubits of `y`, `work`, `scratch`, the carry,
and the flag. -/
theorem sf_S_facts {N : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    {q : ℕ} (hS : q ∈ sf_S y work scratch) :
    q ∉ y.active.qubits ∧ q ∉ (y.reserve.take 1).qubits ∧ q ∉ work.active.qubits ∧
      q ∉ scratch.active.qubits ∧ q ≠ flag := by
  have dyw : ∀ q, q ∈ y.ownedQubits → q ∈ work.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp hw.2.2 h1 h2
  have dys : ∀ q, q ∈ y.ownedQubits → q ∈ scratch.ownedQubits → False := fun q h1 h2 => by
    have := hs4.data_scratch_disjoint
    rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] at this
    exact List.disjoint_left.mp this h1 h2
  have dws : ∀ q, q ∈ work.ownedQubits → q ∈ scratch.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp hs4.work_scratch_disjoint h1 h2
  have fy : flag ∉ y.ownedQubits := by
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have fw := hs4.flag_not_work
  have fs := hs4.flag_not_scratch
  have yar := y.active_reserve_disjoint
  have war := work.active_reserve_disjoint
  have sar := scratch.active_reserve_disjoint
  rw [Disjoint, List.disjoint_left] at yar war sar
  have ynd := y.reserve.nodup
  have yo1 : ∀ q, q ∈ y.active.qubits → q ∈ y.ownedQubits := fun q h => List.mem_append_left _ h
  have yo2 : ∀ q, q ∈ y.reserve.qubits → q ∈ y.ownedQubits := fun q h => List.mem_append_right _ h
  have wo1 : ∀ q, q ∈ work.active.qubits → q ∈ work.ownedQubits := fun q h => List.mem_append_left _ h
  have wo2 : ∀ q, q ∈ work.reserve.qubits → q ∈ work.ownedQubits := fun q h => List.mem_append_right _ h
  have so1 : ∀ q, q ∈ scratch.active.qubits → q ∈ scratch.ownedQubits := fun q h => List.mem_append_left _ h
  have so2 : ∀ q, q ∈ scratch.reserve.qubits → q ∈ scratch.ownedQubits := fun q h => List.mem_append_right _ h
  have ytd : (y.reserve.qubits.take 1).Disjoint (y.reserve.qubits.drop 1) :=
    List.disjoint_take_drop ynd (le_refl 1)
  simp only [sf_S, Set.mem_ofPred_eq, Reg.drop] at hS
  rcases hS with h | h | h
  · have h' := List.mem_of_mem_drop h
    refine ⟨fun h1 => yar h1 h', fun h1 => ?_, fun h1 => dyw q (yo2 q h') (wo1 q h1),
      fun h1 => dys q (yo2 q h') (so1 q h1), fun h1 => fy (h1 ▸ yo2 q h')⟩
    exact List.disjoint_left.mp ytd (by simpa [Reg.take] using h1) h
  · refine ⟨fun h1 => dyw q (yo1 q h1) (wo2 q h), fun h1 => dyw q (yo2 q (List.mem_of_mem_take h1)) (wo2 q h),
      fun h1 => war h1 h, fun h1 => dws q (wo2 q h) (so1 q h1), fun h1 => fw (h1 ▸ wo2 q h)⟩
  · refine ⟨fun h1 => dys q (yo1 q h1) (so2 q h), fun h1 => dys q (yo2 q (List.mem_of_mem_take h1)) (so2 q h),
      fun h1 => dws q (wo1 q h1) (so2 q h), fun h1 => sar h1 h, fun h1 => fs (h1 ▸ so2 q h)⟩

/-- The approximate modular exponentiation contains no `idealCtrlModMul`. -/
theorem sf_noIdeal_modExp {a N : ℕ} {x : Reg} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (modExpApproxValid a N x y work scratch flag hw hs4).NoIdeal := by
  have hm : ∀ (ctrls : List ℕ) (e : ℕ),
      (modExpApproxStepsValid a N y work scratch flag hw hs4 e ctrls).NoIdeal := by
    intro ctrls
    induction ctrls with
    | nil => intro e; exact trivial
    | cons ctrl ctrls ih =>
      intro e
      exact ⟨Readout.cmodMul_noIdeal hw hs4, ih _⟩
  exact hm _ _

/-- N3: the five-step core never writes the macro extension bits. -/
theorem sf_disjoint_core {c N ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    _root_.Disjoint (sf_S y work scratch)
      (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4).sf_writeSupport := by
  rw [Set.disjoint_left]
  intro q hS hq
  obtain ⟨n1, n2, n3, n4, n5⟩ := sf_S_facts hw hs4 hS
  have nH : q ∉ (H_reg work.active).sf_writeSupport := fun h => n3 (sf_H_reg_writeSupport _ h)
  have hSign : ∀ h, cmpLtNWSignQubit scratch h ∈ scratch.active.qubits := fun h =>
    List.get_mem _ _
  have nSg : ∀ h, q ≠ cmpLtNWSignQubit scratch h := fun h e => n4 (e ▸ hSign h)
  simp only [CmodMulInPlaceCore, step1, step2, step3, step4, step5, cmpLtNW, fastConstMulInto,
    cmpLtNWDifference, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing, Gate.sf_writeSupport,
    Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, sf_regSet,
    Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step1Workspace, ModMulCircuitWorkspaceOK.step2Workspace,
    ModMulCircuitWorkspaceOK.step5Workspace,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    ExtReg.withReserve_active, Gate.ExtReg.active_grow_qubits, List.mem_append] at hq
  simp [nH, n1, n2, n3, n4, n5, ExtReg.newBits] at hq

/-- N3: the approximate modular exponentiation never writes the macro extension bits. -/
theorem sf_disjoint_modExp {a N : ℕ} {x : Reg} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    _root_.Disjoint (sf_S y work scratch)
      (modExpApproxValid a N x y work scratch flag hw hs4).sf_writeSupport := by
  have key : ∀ (ctrls : List ℕ) (e : ℕ), _root_.Disjoint (sf_S y work scratch)
      (modExpApproxStepsValid a N y work scratch flag hw hs4 e ctrls).sf_writeSupport := by
    intro ctrls
    induction ctrls with
    | nil => intro e; simp [modExpApproxStepsValid, Gate.sf_writeSupport]
    | cons ctrl ctrls ih =>
      intro e
      simp only [modExpApproxStepsValid, Gate.sf_writeSupport, Set.disjoint_union_right]
      exact ⟨sf_disjoint_core hw hs4, ih _⟩
  exact key _ _

/-- N3: the whole approximate order-finding circuit never writes the macro extension bits. -/
theorem sf_disjoint_orderFindingApprox {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ}
    (hl : OrderFindingSpaceLayout x y work scratch flag)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    _root_.Disjoint (sf_S y work scratch)
      (orderFindingApprox a N x y work scratch flag hw hs4).sf_writeSupport := by
  obtain ⟨n1, n2, n3, n4⟩ := hl
  have dxy : ∀ q, q ∈ x.ownedQubits → q ∈ y.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp n1 h1 h2
  have dxw : ∀ q, q ∈ x.ownedQubits → q ∈ work.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp n2 h1 h2
  have dxs : ∀ q, q ∈ x.ownedQubits → q ∈ scratch.ownedQubits → False := fun q h1 h2 =>
    List.disjoint_left.mp n3 h1 h2
  have hxS : ∀ q, q ∈ x.active.qubits → q ∉ sf_S y work scratch := by
    intro q hq hS
    have hx : q ∈ x.ownedQubits := List.mem_append_left _ hq
    simp only [sf_S, Set.mem_ofPred_eq, Reg.drop] at hS
    rcases hS with h | h | h
    · exact dxy q hx (List.mem_append_right _ (List.mem_of_mem_drop h))
    · exact dxw q hx (List.mem_append_right _ h)
    · exact dxs q hx (List.mem_append_right _ h)
  have hyS : ∀ q, q ∈ y.active.qubits → q ∉ sf_S y work scratch := by
    intro q hq hS
    exact (sf_S_facts hw hs4 hS).1 hq
  rw [Set.disjoint_left]
  intro q hS hq
  have hme := sf_disjoint_modExp (a := a) (x := x.active) hw hs4
  simp only [orderFindingApprox, IQFT, Gate.sf_writeSupport, Set.mem_union] at hq
  rcases hq with h | h | h | h
  · exact hxS q (sf_H_reg_writeSupport _ h) hS
  · exact hyS q (sf_initY1_writeSupport _ h) hS
  · exact Set.disjoint_left.mp hme hS h
  · exact hxS q h hS

/-- N3: the circuit contains no `idealCtrlModMul`. -/
theorem sf_noIdeal_orderFindingApprox {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (orderFindingApprox a N x y work scratch flag hw hs4).NoIdeal := by
  refine ⟨Readout.H_reg_noIdeal _, ?_, sf_noIdeal_modExp hw hs4, trivial⟩
  simp only [initY1]
  split <;> trivial

/-- N3: bit preservation of one modular multiplication (N1 with the above). -/
theorem sf_pres_core {c N ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    sf_Pres qs (sf_S y work scratch) (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4) :=
  sf_pres_of_write (Readout.cmodMul_noIdeal hw hs4) (sf_disjoint_core hw hs4)

/-- N3: bit preservation of the modular exponentiation. -/
theorem sf_pres_modExp {a N : ℕ} {x : Reg} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    sf_Pres qs (sf_S y work scratch) (modExpApproxValid a N x y work scratch flag hw hs4) :=
  sf_pres_of_write (sf_noIdeal_modExp hw hs4) (sf_disjoint_modExp hw hs4)

/-- N3: bit preservation of the whole approximate order-finding circuit. -/
theorem sf_pres_orderFindingApprox {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ}
    (hl : OrderFindingSpaceLayout x y work scratch flag)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    sf_Pres qs (sf_S y work scratch) (orderFindingApprox a N x y work scratch flag hw hs4) :=
  sf_pres_of_write (sf_noIdeal_orderFindingApprox hw hs4) (sf_disjoint_orderFindingApprox hl hw hs4)

/-- N3, instance on the AF layout: the upstream gate `layout.gate` preserves the macro bits. -/
theorem sf_pres_gate_AF {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : PhaseProductLowerer.ReferenceAF.LayoutOK L inst m) :
    sf_Pres qs (sf_S (PhaseProductLowerer.ReferenceAF.data L inst m)
      (PhaseProductLowerer.ReferenceAF.work L inst m)
      (PhaseProductLowerer.ReferenceAF.scratch L inst m)) h.gate :=
  sf_pres_orderFindingApprox (PhaseProductLowerer.ReferenceAF.orderFindingSpaceLayout L inst m)
    h.modMul h.step4Workspace

end N3

/-! ## N5: the `Ag` calculus and per-step rewriting -/

section N5

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem sf_Ag_refl (S : Set ℕ) (G : Gate) : sf_Ag qs S G G := by
  intro ψ _; rfl

theorem sf_Ag_seq {S : Set ℕ} {U U' V V' : Gate} (hU : sf_Pres qs S U)
    (h1 : sf_Ag qs S U U') (h2 : sf_Ag qs S V V') : sf_Ag qs S (U ;; V) (U' ;; V') := by
  intro ψ hψ
  rw [QSemantics.eval_seq, QSemantics.eval_seq, h1 ψ hψ]
  exact h2 _ (sf_pres_cl hU hψ)

theorem sf_Ag_adj {S : Set ℕ} {U U' : Gate} (hU : sf_Pres qs S U) (h : sf_Ag qs S U U') :
    sf_Ag qs S (Gate.adj U) (Gate.adj U') := by
  intro ψ hψ
  have hφ : sf_Cl qs S (qs.eval (Gate.adj U) ψ) := sf_pres_cl (sf_pres_adj hU) hψ
  have e1 : qs.eval U (qs.eval (Gate.adj U) ψ) = ψ :=
    GateSemanticsCore.eval_apply_adj (qs := qs) U ψ
  have e2 : qs.eval U' (qs.eval (Gate.adj U) ψ) = ψ := by rw [h _ hφ, e1]
  calc qs.eval (Gate.adj U') ψ
      = qs.eval (Gate.adj U') (qs.eval U' (qs.eval (Gate.adj U) ψ)) := by rw [e2]
    _ = qs.eval (Gate.adj U) ψ := GateSemanticsCore.eval_adj_apply (qs := qs) U' _

/-- N5: the macro, rewritten by `fullBoardAF 1`, agrees on `S`-clean states. -/
theorem sf_Ag_macro (S : Set ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S) :
    sf_Ag qs S (Gate.PhaseProdUsing phi x z ws) (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws)) := by
  intro ψ hψ
  unfold AF.fullBoardAF
  rw [AF7bP.unextendBy_macro]
  exact sf_site_agree S phi ws hx hz hψ

theorem sf_Ag_cmacro (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S) :
    sf_Ag qs S (Gate.CPhaseProdUsing ctrl phi x z ws)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws)) := by
  intro ψ hψ
  unfold AF.fullBoardAF
  rw [AF7bP.unextendBy_cmacro]
  exact sf_csite_agree S ctrl phi ws hcx hcz hx hz hψ

theorem sf_Ag_macro_strip (S : Set ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S) :
    sf_Ag qs S (Gate.PhaseProdUsing phi x z ws) (AF.stripUsingGate 1 phi x z) :=
  fun _ hψ => sf_site_agree S phi ws hx hz hψ

theorem sf_Ag_cmacro_strip (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S) :
    sf_Ag qs S (Gate.CPhaseProdUsing ctrl phi x z ws) (AF.cStripUsingGate 1 ctrl phi x z) :=
  fun _ hψ => sf_csite_agree S ctrl phi ws hcx hcz hx hz hψ

theorem sf_Ag_mono {S S' : Set ℕ} (h : S' ⊆ S) {G G' : Gate} (hA : sf_Ag qs S' G G') :
    sf_Ag qs S G G' := by
  intro ψ hψ
  exact hA ψ (sf_cl_mono (fun b hb q hq => hb q (h hq)) hψ)

theorem sf_wsup_Hreg (r : Reg) : (H_reg r).sf_writeSupport ⊆ sf_regSet r := by
  have key : ∀ (l : List ℕ) (acc : Gate),
      (l.foldl (fun acc q => Gate.H q ;; acc) acc).sf_writeSupport ⊆
        acc.sf_writeSupport ∪ {q | q ∈ l} := by
    intro l
    induction l with
    | nil => intro acc q hq; exact Or.inl hq
    | cons a l ih =>
      intro acc q hq
      have := ih (Gate.H a ;; acc) hq
      simp only [Gate.sf_writeSupport, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        List.mem_cons] at this ⊢
      tauto
  intro q hq
  have := key r.qubits Gate.id hq
  simp only [Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false, false_or,
    Set.mem_ofPred_eq] at this
  exact this

theorem sf_pres_Hreg {S : Set ℕ} {r : Reg} (h : ∀ q ∈ S, q ∉ r.qubits) :
    sf_Pres qs S (H_reg r) := by
  refine sf_pres_of_write (by simpa using Readout.H_reg_noIdeal r) ?_
  rw [Set.disjoint_left]
  intro q hq hw
  exact h q hq (sf_wsup_Hreg r hw)

theorem sf_pres_macro (S : Set ℕ) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    sf_Pres qs S (Gate.PhaseProdUsing phi x z ws) :=
  sf_pres_of_write (by simp [Gate.PhaseProdUsing, Gate.NoIdeal])
    (by simp [Gate.PhaseProdUsing, Gate.sf_writeSupport])

theorem sf_pres_cmacro (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    sf_Pres qs S (Gate.CPhaseProdUsing ctrl phi x z ws) :=
  sf_pres_of_write (by simp [Gate.CPhaseProdUsing, Gate.NoIdeal])
    (by simp [Gate.CPhaseProdUsing, Gate.sf_writeSupport])

theorem sf_pres_QFT {S : Set ℕ} (r : ExtReg) (h : ∀ q ∈ S, q ∉ r.active.qubits) :
    sf_Pres qs S (Gate.QFT r) := by
  refine sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
  rw [Set.disjoint_left]
  intro q hq hw
  exact h q hq hw

theorem sf_pres_IQFT {S : Set ℕ} (r : ExtReg) (h : ∀ q ∈ S, q ∉ r.active.qubits) :
    sf_Pres qs S (IQFT r) := sf_pres_adj (sf_pres_QFT r h)

theorem sf_Hreg_ne_zE (r : Reg) : ∀ r' n, H_reg r ≠ Gate.zeroExtend r' n := by
  unfold H_reg
  have key : ∀ (l : List ℕ) (acc : Gate), (∀ r' n, acc ≠ Gate.zeroExtend r' n) →
      ∀ r' n, l.foldl (fun acc q => Gate.H q ;; acc) acc ≠ Gate.zeroExtend r' n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q l ih =>
      intro acc h
      apply ih
      intro r' n h'; cases h'
  exact key _ _ (by intro r' n h'; cases h')

theorem sf_S'_notin_work {y work : ExtReg} (hown : ExtReg.OwnedDisjoint y work) :
    ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ work.active.qubits := by
  intro q hq hqa
  rcases hq with h | h
  · exact hown (List.mem_append_right _ (List.mem_of_mem_drop h))
      (List.mem_append_left _ hqa)
  · exact work.active_reserve_disjoint hqa h

theorem sf_S'_notin_grow {y work : ExtReg} (hown : ExtReg.OwnedDisjoint y work) :
    ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ (y.grow 1).active.qubits := by
  intro q hq hqa
  have hqa' : q ∈ y.active.qubits ∨ q ∈ (y.reserve.take 1).qubits := by
    simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hqa
  rcases hq with h | h
  · rcases hqa' with h' | h'
    · exact y.active_reserve_disjoint h' (List.mem_of_mem_drop h)
    · exact List.disjoint_take_drop y.reserve.nodup (le_refl 1) h' h
  · have hy : q ∈ y.ownedQubits := by
      rcases hqa' with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_of_mem_take h')
    exact hown hy (List.mem_append_right _ h)

theorem sf_mulWorkspace_xExt_newBits {N : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    hs4.mulWorkspace.xExt.newBits 1 = work.newBits 1 := by
  show hs4.mulWorkspace.xReserve.take 1 = work.reserve.take 1
  rw [hs4.mul_xReserve_eq]

theorem sf_mulWorkspace_zExt_newBits {N : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    hs4.mulWorkspace.zExt.newBits 1 = scratch.newBits 1 := by
  show hs4.mulWorkspace.zReserve.take 1 = scratch.reserve.take 1
  rw [hs4.mul_zReserve_eq]

theorem sf_mem_grow_owned {y : ExtReg} {q : ℕ} (h : q ∈ (y.reserve.drop 1).qubits) :
    q ∈ (y.grow 1).ownedQubits := by
  simp only [ExtReg.ownedQubits, ExtReg.grow, Reg.append, ExtReg.newBits, ExtReg.remainingReserve,
    Reg.take, Reg.drop, List.mem_append]
  exact Or.inr h

section steps

variable {N c ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
  (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)

theorem sf_Ag_step1 (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits) :
    sf_Ag qs (sf_S y work scratch) (step1 c N ctrl y work hw)
      (AF.fullBoardAF 1 (step1 c N ctrl y work hw)) := by
  have hown := hw.2.2
  refine sf_Ag_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hwk : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ work.active.qubits := by
    intro q hq hqa
    rcases hq with h | h
    · exact hown (List.mem_append_right _ (List.mem_of_mem_drop h))
        (List.mem_append_left _ hqa)
    · exact work.active_reserve_disjoint hqa h
  have hx : ∀ q ∈ (hw.step1Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step1Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  unfold step1 AF.fullBoardAF
  rw [AF7bP.unextendBy_seq _ _ (sf_Hreg_ne_zE _),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h),
    AF7bP.unextendBy_cmacro, AF7bP.Hreg_fix]
  have e2 : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (IQFT hw.step1Workspace.zExt) =
      IQFT hw.step1Workspace.zExt := rfl
  rw [e2]
  exact sf_Ag_seq (sf_pres_Hreg hwk) (sf_Ag_refl _ _)
    (sf_Ag_seq (sf_pres_cmacro _ _ _ _) (sf_Ag_cmacro_strip _ _ _ _ hcy hcw hx hz) (sf_Ag_refl _ _))

theorem sf_Ag_step2 :
    sf_Ag qs (sf_S y work scratch) (step2 N y work hw) (AF.fullBoardAF 1 (step2 N y work hw)) := by
  refine sf_Ag_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step2Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step2Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step2Workspace.zExt.active.qubits := sf_S'_notin_grow hw.2.2
  unfold step2 AF.fullBoardAF
  rw [AF7bP.unextendBy_seq _ _ (by intro r n h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h),
    AF7bP.unextendBy_macro]
  have e : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.QFT hw.step2Workspace.zExt) =
      Gate.QFT hw.step2Workspace.zExt := rfl
  have e2 : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (IQFT hw.step2Workspace.zExt) =
      IQFT hw.step2Workspace.zExt := rfl
  rw [e, e2]
  exact sf_Ag_seq (sf_pres_QFT _ hQ) (sf_Ag_refl _ _)
    (sf_Ag_seq (sf_pres_macro _ _ _) (sf_Ag_macro_strip _ _ _ hx hz) (sf_Ag_refl _ _))

theorem sf_Ag_step3 :
    sf_Ag qs (sf_S y work scratch) (step3 N (y.grow 1) scratch flag)
      (AF.fullBoardAF 1 (step3 N (y.grow 1) scratch flag)) := by
  unfold AF.fullBoardAF
  rw [AF7bP.step3_fix]
  exact sf_Ag_refl _ _

theorem sf_Ag_cmpLtNW :
    sf_Ag qs (sf_S y work scratch) (cmpLtNW N (y.grow 1) work scratch flag hs4)
      (AF.fullBoardAF 1 (cmpLtNW N (y.grow 1) work scratch flag hs4)) := by
  have hnS : ∀ q ∈ sf_S y work scratch, q ∉ scratch.active.qubits := by
    intro q hq hqa
    rcases hq with h | h | h
    · exact hs4.data_scratch_disjoint (sf_mem_grow_owned h) (List.mem_append_left _ hqa)
    · exact hs4.work_scratch_disjoint (List.mem_append_right _ h) (List.mem_append_left _ hqa)
    · exact scratch.active_reserve_disjoint hqa h
  have hnF : flag ∉ sf_S y work scratch := by
    rintro (h | h | h)
    · exact hs4.flag_not_data (sf_mem_grow_owned h)
    · exact hs4.flag_not_work (List.mem_append_right _ h)
    · exact hs4.flag_not_scratch (List.mem_append_right _ h)
  have hx : ∀ q ∈ (hs4.mulWorkspace.xExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_xExt_newBits hs4] at hq
    exact Or.inr (Or.inl (List.mem_of_mem_take hq))
  have hz : ∀ q ∈ (hs4.mulWorkspace.zExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_zExt_newBits hs4] at hq
    exact Or.inr (Or.inr (List.mem_of_mem_take hq))
  have hQ : sf_Pres qs (sf_S y work scratch) (Gate.QFT hs4.mulWorkspace.zExt) :=
    sf_pres_QFT _ hnS
  have hAmul : sf_Ag qs (sf_S y work scratch)
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt))
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        AF.stripUsingGate 1 ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active ;; †(Gate.QFT hs4.mulWorkspace.zExt)) :=
    sf_Ag_seq hQ (sf_Ag_refl _ _)
      (sf_Ag_seq (sf_pres_macro _ _ _) (sf_Ag_macro_strip _ _ _ hx hz) (sf_Ag_refl _ _))
  have hPmul : sf_Pres qs (sf_S y work scratch)
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt)) :=
    sf_pres_seq hQ (sf_pres_seq (sf_pres_macro _ _ _) (sf_pres_adj hQ))
  have hPdiff : sf_Pres qs (sf_S y work scratch)
      (cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow) := by
    refine sf_pres_of_write (by simp [cmpLtNWDifference, Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [cmpLtNWDifference, Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false,
      false_or, or_false] at hw
    rcases hw with hw | hw
    · exact hnS q hq hw
    · exact hnS q hq hw
  have hPcnot : ∀ s, sf_Pres qs (sf_S y work scratch) (Gate.CNOT s flag) := by
    intro s
    refine sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hw
    exact hnF (hw ▸ hq)
  have hdne : ∀ r n, cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow ≠
      Gate.zeroExtend r n := by
    intro r n h; unfold cmpLtNWDifference at h; cases h
  have hA : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1)
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt)) =
      Gate.QFT hs4.mulWorkspace.zExt ;;
        AF.stripUsingGate 1 ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active ;; †(Gate.QFT hs4.mulWorkspace.zExt) := by
    rw [AF7bP.unextendBy_seq _ _ (by intro r n h; cases h),
      AF7bP.unextendBy_seq _ _ (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h),
      AF7bP.unextendBy_macro]
    rfl
  unfold cmpLtNW fastConstMulInto AF.fullBoardAF
  dsimp only
  rw [AF7bP.unextendBy_seq _ _ (by intro r n h; cases h), hA,
    AF7bP.unextendBy_seq _ _ hdne, AF7bP.diff_fix,
    AF7bP.unextendBy_seq _ _ (by intro r n h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; cases h),
    AF7bP.unextendBy_adj, AF7bP.unextendBy_adj, AF7bP.diff_fix, hA]
  exact sf_Ag_seq hPmul hAmul (sf_Ag_seq hPdiff (sf_Ag_refl _ _)
    (sf_Ag_seq (hPcnot _) (sf_Ag_refl _ _)
      (sf_Ag_seq (sf_pres_adj hPdiff) (sf_Ag_refl _ _) (sf_Ag_adj hPmul hAmul))))

theorem sf_Ag_step4 :
    sf_Ag qs (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4)
      (AF.fullBoardAF 1 (step4 N (y.grow 1) work scratch flag hs4)) :=
  sf_Ag_cmpLtNW hs4

theorem sf_Ag_step5 (k5val : ℕ) (_hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits) :
    sf_Ag qs (sf_S y work scratch) (step5 k5val N ctrl y work hw)
      (AF.fullBoardAF 1 (step5 k5val N ctrl y work hw)) := by
  refine sf_Ag_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step5Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step5Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step5Workspace.zExt.active.qubits := sf_S'_notin_work hw.2.2
  have hwk := sf_S'_notin_work hw.2.2
  unfold step5 AF.fullBoardAF
  rw [AF7bP.unextendBy_adj,
    AF7bP.unextendBy_seq _ _ (sf_Hreg_ne_zE _),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h),
    AF7bP.unextendBy_cmacro, AF7bP.Hreg_fix]
  have e2 : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (IQFT hw.step5Workspace.zExt) =
      IQFT hw.step5Workspace.zExt := rfl
  rw [e2]
  exact sf_Ag_adj (sf_pres_seq (sf_pres_Hreg hwk) (sf_pres_seq (sf_pres_cmacro _ _ _ _)
      (sf_pres_IQFT _ hQ)))
    (sf_Ag_seq (sf_pres_Hreg hwk) (sf_Ag_refl _ _)
      (sf_Ag_seq (sf_pres_cmacro _ _ _ _) (sf_Ag_cmacro_strip _ _ _ _ hcg hcw hx hz) (sf_Ag_refl _ _)))

/-- N5: one controlled modular multiplication, as rewritten by `fullBoardAF 1`. -/
theorem sf_Ag_core (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits) :
    sf_Ag qs (sf_S y work scratch) (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) := by
  have hd := sf_disjoint_core (c := c) (N := N) (ctrl := ctrl) (flag := flag) hw hs4
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (step1 c N ctrl y work hw) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (step2 N y work hw) := sf_pres_of_write n2 d2
  have P3 : sf_Pres qs (sf_S y work scratch) (step3 N (y.grow 1) scratch flag) :=
    sf_pres_of_write n3 d3
  have P4 : sf_Pres qs (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4) :=
    sf_pres_of_write n4 d4
  unfold CmodMulInPlaceCore AF.fullBoardAF
  dsimp only
  rw [AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step1 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step2 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step3 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step4 cmpLtNW at h; cases h)]
  exact sf_Ag_seq P1 (sf_Ag_step1 hw hcy hcw)
    (sf_Ag_seq P2 (sf_Ag_step2 hw)
      (sf_Ag_seq P3 (sf_Ag_step3)
        (sf_Ag_seq P4 (sf_Ag_step4 hs4) (sf_Ag_step5 hw _ hcy hcw hcg))))

/-- N5: the modular exponentiation (induction on the control list). -/
theorem sf_Ag_modExp {a : ℕ} {x : Reg}
    (hcy : ∀ q ∈ x.qubits, q ∉ y.active.qubits) (hcw : ∀ q ∈ x.qubits, q ∉ work.active.qubits)
    (hcg : ∀ q ∈ x.qubits, q ∉ (y.grow 1).active.qubits) :
    sf_Ag qs (sf_S y work scratch) (modExpApproxValid a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (modExpApproxValid a N x y work scratch flag hw hs4)) := by
  have key : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∉ y.active.qubits) →
      (∀ q ∈ l, q ∉ work.active.qubits) → (∀ q ∈ l, q ∉ (y.grow 1).active.qubits) →
      sf_Ag qs (sf_S y work scratch) (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)
        (AF.fullBoardAF 1 (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)) := by
    intro l
    induction l with
    | nil => intro e _ _ _; exact sf_Ag_refl _ _
    | cons q l ih =>
      intro e h1 h2 h3
      unfold modExpApproxStepsValid AF.fullBoardAF
      dsimp only
      rw [AF7bP.unextendBy_seq _ _ (by
        intro r n h; unfold CmodMulInPlaceCore at h; cases h)]
      exact sf_Ag_seq (sf_pres_core hw hs4)
        (sf_Ag_core hw hs4 (h1 q (List.mem_cons_self ..)) (h2 q (List.mem_cons_self ..))
          (h3 q (List.mem_cons_self ..)))
        (ih (e + 1) (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h3 q' (List.mem_cons_of_mem _ hq')))
  exact key x.qubits 0 hcy hcw hcg

/-- N5: the whole approximate order-finding circuit. -/
theorem sf_Ag_orderFindingApprox {a : ℕ} {x : ExtReg}
    (hl : OrderFindingSpaceLayout x y work scratch flag) :
    sf_Ag qs (sf_S y work scratch) (orderFindingApprox a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (orderFindingApprox a N x y work scratch flag hw hs4)) := by
  have hd := sf_disjoint_orderFindingApprox (a := a) (N := N) hl hw hs4
  have hn := sf_noIdeal_orderFindingApprox (a := a) (N := N) (x := x) (flag := flag) hw hs4
  unfold orderFindingApprox at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (H_reg x.active) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (initY1 y.active) := sf_pres_of_write n2 d2
  have hxo : ∀ q ∈ x.active.qubits, q ∈ x.ownedQubits := fun q hq => List.mem_append_left _ hq
  have hg : ∀ q, q ∈ (y.grow 1).active.qubits → q ∈ y.ownedQubits := by
    intro q hq
    have hqa : q ∈ y.active.qubits ∨ q ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_of_mem_take h')
  have P3 := sf_pres_modExp (qs := qs) (a := a) (x := x.active) hw hs4
  unfold orderFindingApprox AF.fullBoardAF
  rw [AF7bP.unextendBy_seq _ _ (sf_Hreg_ne_zE _),
    AF7bP.unextendBy_seq _ _ (by
      intro r n h; unfold initY1 at h; split at h <;> cases h),
    AF7bP.unextendBy_seq _ _ (by
      intro r n h; unfold modExpApproxValid at h
      generalize x.active.qubits = l at h
      cases l <;> simp [modExpApproxStepsValid] at h),
    AF7bP.Hreg_fix, AF7bP.initY1_fix]
  have e2 : AF.unextendBy (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (IQFT x) = IQFT x := rfl
  rw [e2]
  exact sf_Ag_seq P1 (sf_Ag_refl _ _) (sf_Ag_seq P2 (sf_Ag_refl _ _)
    (sf_Ag_seq P3 (sf_Ag_modExp hw hs4
      (fun q hq hqy => hl.exponent_data_disjoint (hxo q hq) (List.mem_append_left _ hqy))
      (fun q hq hqw => hl.exponent_work_disjoint (hxo q hq) (List.mem_append_left _ hqw))
      (fun q hq hqg => hl.exponent_data_disjoint (hxo q hq) (hg q hqg))) (sf_Ag_refl _ _)))

end steps

end N5

/-! ## N6: thm:agree -/

theorem sf_thm_agree (P : ShorLoweringPolicy) : ReferenceAF.J5AgreeStmt P := by
  intro _ qs _ _ inst m
  have h := (ReferenceAF.ready_shaved P 1 inst m).layout
  exact sf_Ag_orderFindingApprox (qs := qs) h.modMul h.step4Workspace
    (ReferenceAF.orderFindingSpaceLayout _ inst m) _
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q))



/-! ## N7: lowering workspace transport -/

section N7

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- N7: the AF site programs have a clean workspace on every state (empty reserves). -/
theorem sf_wcs_opsGate (L : PhaseProductLowerer) (ops : List AF.Op)
    (hws : L.GateWorkspaceOK (AF.opsGate ops)) (ψ : qs.State) :
    L.GateWorkspaceCleanState qs (AF.opsGate ops) hws ψ := by
  induction ops generalizing ψ with
  | nil => exact trivial
  | cons o os ih =>
    refine ⟨?_, ih _ _⟩
    cases o with
    | cnot c t => exact trivial
    | tof a b t => exact trivial
    | tap θ a b =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | ctap θ c a b =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | child l θ X Z =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)
    | cchild l c θ X Z =>
      exact AF7aH.clean_univ qs _ _ ψ (AF7aH.fresh0 qs _ _ rfl rfl)

theorem sf_Tr_refl (L : PhaseProductLowerer) (S : Set ℕ) (G : Gate) (hws : L.GateWorkspaceOK G) :
    sf_Tr qs L S G G hws hws := by
  intro ψ _ h
  exact ⟨h, rfl⟩

theorem sf_Tr_seq {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} {U U' V V' : Gate}
    (hws : (ofPolicyShaved P).GateWorkspaceOK (U ;; V))
    (hws' : (ofPolicyShaved P).GateWorkspaceOK (U' ;; V'))
    (hU : sf_Pres qs S U)
    (h1 : sf_Tr qs (ofPolicyShaved P) S U U' hws.1 hws'.1)
    (h2 : sf_Tr qs (ofPolicyShaved P) S V V' hws.2 hws'.2) :
    sf_Tr qs (ofPolicyShaved P) S (U ;; V) (U' ;; V') hws hws' := by
  intro ψ hcl hclean
  obtain ⟨cU, cV⟩ := hclean
  obtain ⟨cU', eU⟩ := h1 ψ hcl cU
  have hLU : LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate U hws.1) ψ =
      qs.eval U ψ := lowerGate_correctness qs (ofPolicyShaved P) hP U hws.1 ψ cU
  have hLU' : LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate U' hws'.1) ψ =
      qs.eval U ψ := by
    rw [lowerGate_correctness qs (ofPolicyShaved P) hP _ _ ψ cU', eU]
  rw [hLU] at cV
  obtain ⟨cV', eV⟩ := h2 (qs.eval U ψ) (sf_pres_cl hU hcl) cV
  refine ⟨⟨cU', ?_⟩, ?_⟩
  · change (ofPolicyShaved P).GateWorkspaceCleanState qs V' hws'.2
      (LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate U' hws'.1) ψ)
    rw [hLU']; exact cV'
  · rw [QSemantics.eval_seq, QSemantics.eval_seq, eU, eV]

theorem sf_Tr_adj_aux {P : ShorLoweringPolicy} (_hP : P.Admissible) {S : Set ℕ} {U U' : Gate}
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj U))
    (hws' : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj U'))
    (hU : sf_Pres qs S U)
    (h : sf_Tr qs (ofPolicyShaved P) S U U' hws hws') :
    sf_Tr qs (ofPolicyShaved P) S (Gate.adj U) (Gate.adj U') hws hws' := by
  intro ψ hcl hclean
  change (ofPolicyShaved P).GateWorkspaceCleanState qs U hws (qs.eval (Gate.adj U) ψ) at hclean
  obtain ⟨cb, e⟩ := h (qs.eval (Gate.adj U) ψ) (sf_pres_cl (sf_pres_adj hU) hcl) hclean
  have hfwd : qs.eval U' (qs.eval (Gate.adj U) ψ) = ψ := by
    rw [e, QSemantics.eval_apply_adj]
  have hback : qs.eval (Gate.adj U') ψ = qs.eval (Gate.adj U) ψ := by
    conv_lhs => rw [← hfwd]
    rw [QSemantics.eval_adj_apply]
  refine ⟨?_, hback⟩
  change (ofPolicyShaved P).GateWorkspaceCleanState qs U' hws' (qs.eval (Gate.adj U') ψ)
  rw [hback]; exact cb

theorem sf_Tr_adj {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} {U U' : Gate}
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj U))
    (hws' : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj U'))
    (hU : sf_Pres qs S U) (_hU' : sf_Pres qs S U')
    (h : sf_Tr qs (ofPolicyShaved P) S U U' hws hws') :
    sf_Tr qs (ofPolicyShaved P) S (Gate.adj U) (Gate.adj U') hws hws' :=
  sf_Tr_adj_aux hP hws hws' hU h

/-- Rewriting the target gate (and its workspace proof) of a transport statement. -/
theorem sf_Tr_congr {L : PhaseProductLowerer} {S : Set ℕ} {G G' G'' : Gate}
    {hws : L.GateWorkspaceOK G} {hws' : L.GateWorkspaceOK G'} {hws'' : L.GateWorkspaceOK G''}
    (e : G'' = G') (h : sf_Tr qs L S G G'' hws hws'') : sf_Tr qs L S G G' hws hws' := by
  subst e; exact h

/-- N7: a macro site and its `fullBoardAF 1` replacement. -/
theorem sf_Tr_macro (P : ShorLoweringPolicy) (S : Set ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.PhaseProdUsing phi x z ws)) :
    sf_Tr qs (ofPolicyShaved P) S (Gate.PhaseProdUsing phi x z ws)
      (AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have e : AF.stripUsingGate 1 phi x z = AF.fullBoardAF 1 (Gate.PhaseProdUsing phi x z ws) :=
    (AF7bP.unextendBy_macro _ _ _ _ _ ws).symm
  have hws'' : (ofPolicyShaved P).GateWorkspaceOK (AF.stripUsingGate 1 phi x z) :=
    e ▸ AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws
  refine sf_Tr_congr e (hws'' := hws'') ?_
  intro ψ hcl hclean
  exact ⟨sf_wcs_opsGate _ _ hws'' ψ, sf_site_agree S phi ws hx hz hcl⟩

theorem sf_Tr_cmacro (P : ShorLoweringPolicy) (S : Set ℕ) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.CPhaseProdUsing ctrl phi x z ws)) :
    sf_Tr qs (ofPolicyShaved P) S (Gate.CPhaseProdUsing ctrl phi x z ws)
      (AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have e : AF.cStripUsingGate 1 ctrl phi x z = AF.fullBoardAF 1 (Gate.CPhaseProdUsing ctrl phi x z ws) :=
    (AF7bP.unextendBy_cmacro _ _ _ _ _ _ ws).symm
  have hws'' : (ofPolicyShaved P).GateWorkspaceOK (AF.cStripUsingGate 1 ctrl phi x z) :=
    e ▸ AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws
  refine sf_Tr_congr e (hws'' := hws'') ?_
  intro ψ hcl hclean
  exact ⟨sf_wcs_opsGate _ _ hws'' ψ, sf_csite_agree S ctrl phi ws hcx hcz hx hz hcl⟩

/-- Transport is monotone in the clean set. -/
theorem sf_Tr_mono {L : PhaseProductLowerer} {S S' : Set ℕ} (h : S' ⊆ S) {G G' : Gate}
    {hws : L.GateWorkspaceOK G} {hws' : L.GateWorkspaceOK G'}
    (hT : sf_Tr qs L S' G G' hws hws') : sf_Tr qs L S G G' hws hws' :=
  fun ψ hψ hc => hT ψ (sf_cl_mono (fun _b hb q hq => hb q (h hq)) hψ) hc

/-- Sequencing, with the `fullBoardAF 1` rewrite computed on the head (not a `zeroExtend`). -/
theorem sf_Tr_fba_seq {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} {U V : Gate}
    (hne : ∀ r n, U ≠ Gate.zeroExtend r n)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (U ;; V)) (hU : sf_Pres qs S U)
    (h1 : sf_Tr qs (ofPolicyShaved P) S U (AF.fullBoardAF 1 U) hws.1
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.1))
    (h2 : sf_Tr qs (ofPolicyShaved P) S V (AF.fullBoardAF 1 V) hws.2
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws.2)) :
    sf_Tr qs (ofPolicyShaved P) S (U ;; V) (AF.fullBoardAF 1 (U ;; V)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have e : AF.fullBoardAF 1 U ;; AF.fullBoardAF 1 V = AF.fullBoardAF 1 (U ;; V) :=
    (AF7bP.unextendBy_seq _ _ hne).symm
  have hws'' : (ofPolicyShaved P).GateWorkspaceOK (AF.fullBoardAF 1 U ;; AF.fullBoardAF 1 V) :=
    ⟨AF.fullBoardAF_wsOK _ rfl 1 _ hws.1, AF.fullBoardAF_wsOK _ rfl 1 _ hws.2⟩
  exact sf_Tr_congr e (hws'' := hws'') (sf_Tr_seq hP hws hws'' hU h1 h2)

/-- Adjoint, with the `fullBoardAF 1` rewrite computed. -/
theorem sf_Tr_fba_adj {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} {U : Gate}
    (hws : (ofPolicyShaved P).GateWorkspaceOK (Gate.adj U)) (hU : sf_Pres qs S U)
    (h : sf_Tr qs (ofPolicyShaved P) S U (AF.fullBoardAF 1 U) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws)) :
    sf_Tr qs (ofPolicyShaved P) S (Gate.adj U) (AF.fullBoardAF 1 (Gate.adj U)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_adj_aux hP hws _ hU h

/-- A gate fixed by `fullBoardAF 1`. -/
theorem sf_Tr_fba_fix {P : ShorLoweringPolicy} {S : Set ℕ} {G : Gate}
    (e : AF.fullBoardAF 1 G = G) (hws : (ofPolicyShaved P).GateWorkspaceOK G) :
    sf_Tr qs (ofPolicyShaved P) S G (AF.fullBoardAF 1 G) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_congr e.symm (hws'' := hws) (sf_Tr_refl _ S G hws)

/-- `H_reg W ;; C-macro ;; IQFT`: the shape of Steps 1 and 5. -/
theorem sf_Tr_hcq {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} (W : Reg)
    (hH : sf_Pres qs S (H_reg W)) (ctrl : ℕ) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hcx : ctrl ∉ x.qubits) (hcz : ctrl ∉ z.qubits)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofPolicyShaved P).GateWorkspaceOK
      (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) :
    sf_Tr qs (ofPolicyShaved P) S (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))
      (AF.fullBoardAF 1 (H_reg W ;; (Gate.CPhaseProdUsing ctrl phi x z ws ;; IQFT ws.zExt))) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_fba_seq hP (sf_Hreg_ne_zE W) hws hH (sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) W) _)
    (sf_Tr_fba_seq hP (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h) _
      (sf_pres_cmacro S ctrl phi ws)
      (sf_Tr_cmacro P S ctrl phi ws hcx hcz hx hz _)
      (sf_Tr_fba_fix (by exact rfl) _))
/-- `QFT r ;; macro ;; IQFT r`: the shape of Step 2 and of the multiplier. -/
theorem sf_Tr_qpq {P : ShorLoweringPolicy} (hP : P.Admissible) {S : Set ℕ} (r : ExtReg)
    (hQ : sf_Pres qs S (Gate.QFT r)) (phi : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, q ∈ S) (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, q ∈ S)
    (hws : (ofPolicyShaved P).GateWorkspaceOK
      (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))) :
    sf_Tr qs (ofPolicyShaved P) S (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))
      (AF.fullBoardAF 1 (Gate.QFT r ;; (Gate.PhaseProdUsing phi x z ws ;; IQFT r))) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_fba_seq hP (by intro r n h; cases h) hws hQ (sf_Tr_fba_fix rfl _)
    (sf_Tr_fba_seq hP (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h) _
      (sf_pres_macro S phi ws)
      (sf_Tr_macro P S phi ws hx hz _)
      (sf_Tr_fba_fix rfl _))

section circuits

variable (P : ShorLoweringPolicy) (hP : P.Admissible)
  {N c ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
  (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)

include hP

theorem sf_Tr_step1 (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step1 c N ctrl y work hw)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch) (step1 c N ctrl y work hw)
      (AF.fullBoardAF 1 (step1 c N ctrl y work hw)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have hown := hw.2.2
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hwk := sf_S'_notin_work hown
  have hx : ∀ q ∈ (hw.step1Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step1Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  exact sf_Tr_hcq hP work.active (sf_pres_Hreg hwk) ctrl _ hw.step1Workspace hcy hcw hx hz hws

theorem sf_Tr_step2
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step2 N y work hw)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch) (step2 N y work hw)
      (AF.fullBoardAF 1 (step2 N y work hw)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step2Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step2Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step2Workspace.zExt.active.qubits := sf_S'_notin_grow hw.2.2
  exact sf_Tr_qpq hP _ (sf_pres_QFT _ hQ) _ hw.step2Workspace hx hz hws

omit hP in
theorem sf_Tr_step3
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step3 N (y.grow 1) scratch flag)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch) (step3 N (y.grow 1) scratch flag)
      (AF.fullBoardAF 1 (step3 N (y.grow 1) scratch flag)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_fba_fix (AF7bP.step3_fix _ _ _ _ _ _) hws

include hs4 in
theorem sf_Tr_step4
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step4 N (y.grow 1) work scratch flag hs4)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4)
      (AF.fullBoardAF 1 (step4 N (y.grow 1) work scratch flag hs4)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have hnS : ∀ q ∈ sf_S y work scratch, q ∉ scratch.active.qubits := by
    intro q hq hqa
    rcases hq with h | h | h
    · exact hs4.data_scratch_disjoint (sf_mem_grow_owned h) (List.mem_append_left _ hqa)
    · exact hs4.work_scratch_disjoint (List.mem_append_right _ h) (List.mem_append_left _ hqa)
    · exact scratch.active_reserve_disjoint hqa h
  have hnF : flag ∉ sf_S y work scratch := by
    rintro (h | h | h)
    · exact hs4.flag_not_data (sf_mem_grow_owned h)
    · exact hs4.flag_not_work (List.mem_append_right _ h)
    · exact hs4.flag_not_scratch (List.mem_append_right _ h)
  have hx : ∀ q ∈ (hs4.mulWorkspace.xExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_xExt_newBits hs4] at hq
    exact Or.inr (Or.inl (List.mem_of_mem_take hq))
  have hz : ∀ q ∈ (hs4.mulWorkspace.zExt.newBits 1).qubits, q ∈ sf_S y work scratch := by
    intro q hq
    rw [sf_mulWorkspace_zExt_newBits hs4] at hq
    exact Or.inr (Or.inr (List.mem_of_mem_take hq))
  have hQ : sf_Pres qs (sf_S y work scratch) (Gate.QFT hs4.mulWorkspace.zExt) :=
    sf_pres_QFT _ hnS
  have hPmul : sf_Pres qs (sf_S y work scratch)
      (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) work.active
          scratch.active hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt)) :=
    sf_pres_seq hQ (sf_pres_seq (sf_pres_macro _ _ _) (sf_pres_adj hQ))
  have hTmul := sf_Tr_qpq (qs := qs) hP _ hQ
    ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) hs4.mulWorkspace hx hz
  have hPdiff : sf_Pres qs (sf_S y work scratch)
      (cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow) := by
    refine sf_pres_of_write (by simp [cmpLtNWDifference, Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [cmpLtNWDifference, Gate.sf_writeSupport, Set.mem_union, Set.mem_empty_iff_false,
      false_or, or_false] at hw
    rcases hw with hw | hw
    · exact hnS q hq hw
    · exact hnS q hq hw
  have hPcnot : ∀ s, sf_Pres qs (sf_S y work scratch) (Gate.CNOT s flag) := by
    intro s
    refine sf_pres_of_write (by simp [Gate.NoIdeal]) ?_
    rw [Set.disjoint_left]
    intro q hq hw
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hw
    exact hnF (hw ▸ hq)
  have hdne : ∀ r n, cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow ≠
      Gate.zeroExtend r n := by
    intro r n h; unfold cmpLtNWDifference at h; cases h
  have hfixd : AF.fullBoardAF 1 (cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow) =
      cmpLtNWDifference (y.grow 1) work scratch hs4.data_can_grow :=
    AF7bP.diff_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _ _ _ _
  exact sf_Tr_fba_seq hP (by intro r n h; cases h) hws hPmul (hTmul _)
    (sf_Tr_fba_seq hP hdne _ hPdiff (sf_Tr_fba_fix hfixd _)
      (sf_Tr_fba_seq hP (by intro r n h; cases h) _ (hPcnot _) (sf_Tr_fba_fix rfl _)
        (sf_Tr_fba_seq hP (by intro r n h; cases h) _ (sf_pres_adj hPdiff)
          (sf_Tr_fba_adj hP _ hPdiff (sf_Tr_fba_fix hfixd _))
          (sf_Tr_fba_adj hP _ hPmul (hTmul _)))))

theorem sf_Tr_step5 (k5val : ℕ) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (step5 k5val N ctrl y work hw)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch) (step5 k5val N ctrl y work hw)
      (AF.fullBoardAF 1 (step5 k5val N ctrl y work hw)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  refine sf_Tr_mono (S' := {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits})
    (fun q hq => ?_) ?_
  · rcases hq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hx : ∀ q ∈ (hw.step5Workspace.xExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inl (List.mem_of_mem_take hq)
  have hz : ∀ q ∈ (hw.step5Workspace.zExt.newBits 1).qubits,
      q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits} :=
    fun q hq => Or.inr (List.mem_of_mem_take hq)
  have hQ : ∀ q ∈ {q | q ∈ (y.reserve.drop 1).qubits ∨ q ∈ work.reserve.qubits},
      q ∉ hw.step5Workspace.zExt.active.qubits := sf_S'_notin_work hw.2.2
  have hwk := sf_S'_notin_work hw.2.2
  exact sf_Tr_fba_adj hP hws (sf_pres_seq (sf_pres_Hreg hwk) (sf_pres_seq (sf_pres_cmacro _ _ _ _)
      (sf_pres_IQFT _ hQ)))
    (sf_Tr_hcq hP work.active (sf_pres_Hreg hwk) ctrl _ hw.step5Workspace hcg hcw hx hz _)

include hw hs4 in
/-- N7: one modular multiplication. -/
theorem sf_Tr_core (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits)
    (hcg : ctrl ∉ (y.grow 1).active.qubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch)
      (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have hd := sf_disjoint_core (c := c) (N := N) (ctrl := ctrl) (flag := flag) hw hs4
  have hn := Readout.cmodMul_noIdeal (cm := c) (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (step1 c N ctrl y work hw) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (step2 N y work hw) := sf_pres_of_write n2 d2
  have P3 : sf_Pres qs (sf_S y work scratch) (step3 N (y.grow 1) scratch flag) :=
    sf_pres_of_write n3 d3
  have P4 : sf_Pres qs (sf_S y work scratch) (step4 N (y.grow 1) work scratch flag hs4) :=
    sf_pres_of_write n4 d4
  exact sf_Tr_fba_seq hP (by intro r n h; unfold step1 at h; cases h) hws P1
    (sf_Tr_step1 P hP hw hcy hcw _)
    (sf_Tr_fba_seq hP (by intro r n h; unfold step2 at h; cases h) _ P2
      (sf_Tr_step2 P hP hw _)
      (sf_Tr_fba_seq hP (by intro r n h; unfold step3 at h; cases h) _ P3
        (sf_Tr_step3 P _)
        (sf_Tr_fba_seq hP (by intro r n h; unfold step4 cmpLtNW at h; cases h) _ P4
          (sf_Tr_step4 P hP hs4 _)
          (sf_Tr_step5 P hP hw _ hcw hcg _))))

include hw hs4 in
/-- N7: the modular exponentiation. -/
theorem sf_Tr_modExp {a : ℕ} {x : Reg}
    (hcy : ∀ q ∈ x.qubits, q ∉ y.active.qubits) (hcw : ∀ q ∈ x.qubits, q ∉ work.active.qubits)
    (hcg : ∀ q ∈ x.qubits, q ∉ (y.grow 1).active.qubits)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (modExpApproxValid a N x y work scratch flag hw hs4)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch)
      (modExpApproxValid a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (modExpApproxValid a N x y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have key : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q ∉ y.active.qubits) →
      (∀ q ∈ l, q ∉ work.active.qubits) → (∀ q ∈ l, q ∉ (y.grow 1).active.qubits) →
      ∀ hws : (ofPolicyShaved P).GateWorkspaceOK
        (modExpApproxStepsValid a N y work scratch flag hw hs4 e l),
      sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch)
        (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)
        (AF.fullBoardAF 1 (modExpApproxStepsValid a N y work scratch flag hw hs4 e l)) hws
        (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
    intro l
    induction l with
    | nil => intro e _ _ _ hws; exact sf_Tr_fba_fix rfl hws
    | cons q l ih =>
      intro e h1 h2 h3 hws
      exact sf_Tr_fba_seq hP (by intro r n h; unfold CmodMulInPlaceCore at h; cases h) hws
        (sf_pres_core hw hs4)
        (sf_Tr_core P hP hw hs4 (h1 q (List.mem_cons_self ..)) (h2 q (List.mem_cons_self ..))
          (h3 q (List.mem_cons_self ..)) _)
        (ih (e + 1) (fun q' hq' => h1 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h2 q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => h3 q' (List.mem_cons_of_mem _ hq')) _)
  exact key x.qubits 0 hcy hcw hcg hws

include hw hs4 in
/-- N7: the whole approximate order-finding circuit. -/
theorem sf_Tr_orderFindingApprox {a : ℕ} {x : ExtReg}
    (hl : OrderFindingSpaceLayout x y work scratch flag)
    (hws : (ofPolicyShaved P).GateWorkspaceOK (orderFindingApprox a N x y work scratch flag hw hs4)) :
    sf_Tr qs (ofPolicyShaved P) (sf_S y work scratch)
      (orderFindingApprox a N x y work scratch flag hw hs4)
      (AF.fullBoardAF 1 (orderFindingApprox a N x y work scratch flag hw hs4)) hws
      (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) := by
  have hd := sf_disjoint_orderFindingApprox (a := a) (N := N) hl hw hs4
  have hn := sf_noIdeal_orderFindingApprox (a := a) (N := N) (x := x) (flag := flag) hw hs4
  unfold orderFindingApprox at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have P1 : sf_Pres qs (sf_S y work scratch) (H_reg x.active) := sf_pres_of_write n1 d1
  have P2 : sf_Pres qs (sf_S y work scratch) (initY1 y.active) := sf_pres_of_write n2 d2
  have hxo : ∀ q ∈ x.active.qubits, q ∈ x.ownedQubits := fun q hq => List.mem_append_left _ hq
  have hg : ∀ q, q ∈ (y.grow 1).active.qubits → q ∈ y.ownedQubits := by
    intro q hq
    have hqa : q ∈ y.active.qubits ∨ q ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_of_mem_take h')
  have P3 := sf_pres_modExp (qs := qs) (a := a) (x := x.active) hw hs4
  exact sf_Tr_fba_seq hP (sf_Hreg_ne_zE _) hws P1
    (sf_Tr_fba_fix (AF7bP.Hreg_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _)
    (sf_Tr_fba_seq hP (by intro r n h; unfold initY1 at h; split at h <;> cases h) _ P2
      (sf_Tr_fba_fix (AF7bP.initY1_fix (AF.stripUsingGate 1) (AF.cStripUsingGate 1) _) _)
      (sf_Tr_fba_seq hP (by
          intro r n h; unfold modExpApproxValid at h
          generalize x.active.qubits = l at h
          cases l <;> simp [modExpApproxStepsValid] at h) _ P3
        (sf_Tr_modExp P hP hw hs4
          (fun q hq hqy => hl.exponent_data_disjoint (hxo q hq) (List.mem_append_left _ hqy))
          (fun q hq hqw => hl.exponent_work_disjoint (hxo q hq) (List.mem_append_left _ hqw))
          (fun q hq hqg => hl.exponent_data_disjoint (hxo q hq) (hg q hqg)) _)
        (sf_Tr_fba_fix rfl _)))

/-- N7: the upstream gate on the AF layout against its `fullBoardAF 1` rewrite. -/
theorem sf_Tr_gate_AF {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    sf_Tr qs (ofPolicyShaved P)
      (sf_S (ReferenceAF.data (ofPolicyShaved P) inst m) (ReferenceAF.work (ofPolicyShaved P) inst m)
        (ReferenceAF.scratch (ofPolicyShaved P) inst m))
      h.gate (h.gateAF 1) hws (AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws) :=
  sf_Tr_orderFindingApprox P hP h.modMul h.step4Workspace
    (ReferenceAF.orderFindingSpaceLayout (ofPolicyShaved P) inst m) hws

end circuits

end N7

/-! ## N8: `LoweredShorReady` on the AF layout -/

section N8

variable (P : ShorLoweringPolicy) (qs : QSemantics) [RegEncoding qs.Basis]
  (inst : ShorOrderFindingInstance) (m : ℕ)

theorem sf_toNat_zero.{u} {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro i
  by_cases hi : i < regSize r
  · let j : Fin (regSize r) := ⟨i, hi⟩
    have hbit :=
      RegEncoding.bit_eq_testBit_toNat (r := r) (b := RegEncoding.zero (Basis := Basis)) j
    calc
      Nat.testBit (RegEncoding.toNat r (RegEncoding.zero (Basis := Basis))) i
          = RegEncoding.bit (r.get j) (RegEncoding.zero (Basis := Basis)) := by
            simpa [j] using hbit.symm
      _ = false := RegEncoding.bit_zero _
  · have hwidth : regSize r ≤ i := Nat.le_of_not_gt hi
    have hlt : RegEncoding.toNat r (RegEncoding.zero (Basis := Basis)) < 2 ^ regSize r := by
      simp
    have hpow : 2 ^ regSize r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hwidth
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow)

theorem sf_freshZero_zero.{u} {Basis : Type u} [RegEncoding Basis] (r : Reg) :
    FreshZero r (RegEncoding.zero (Basis := Basis)) := by
  unfold FreshZero
  exact sf_toNat_zero r

/-- N8: the readiness package of the AF layout, whose circuit is the upstream gate of
`ready_shaved`. -/
theorem sf_loweredShorReady :
    ∃ h : PhaseProductLowerer.LoweredShorReady qs (ofPolicyShaved P) (referencePrecision m) inst.a inst.N
        (ReferenceAF.x (ofPolicyShaved P) inst m) (ReferenceAF.data (ofPolicyShaved P) inst m)
        (ReferenceAF.work (ofPolicyShaved P) inst m) (ReferenceAF.scratch (ofPolicyShaved P) inst m)
        (ReferenceAF.flag (ofPolicyShaved P) inst m) (RegEncoding.zero (Basis := qs.Basis)),
      h.circuit = (ReferenceAF.ready_shaved P 1 inst m).layout.gate := by
  refine ⟨{
    approx := {
      step4_workspace := (ReferenceAF.ready_shaved P 1 inst m).layout.step4Workspace
      exponent_data_disjoint := ReferenceAF.x_data_disjoint _ inst m
      algorithm1_precision := by
        refine ⟨referencePrecision_pos m, referencePrecision_lt_half m, ?_⟩
        have h1 := ReferenceAF.data_width (ofPolicyShaved P) inst m
        have h2 := ReferenceAF.work_width (ofPolicyShaved P) inst m
        simp only [ExtReg.width] at h1 h2
        rw [h1, h2]
        simp [referenceDataWidth, referenceWorkWidth, algorithm1ExtraBits_referencePrecision]
      exponent_zero := sf_toNat_zero _
      data_zero := sf_toNat_zero _
      work_zero := sf_toNat_zero _
      scratch_zero := sf_toNat_zero _
      flag_zero := sf_toNat_zero _ }
    workspace_large_enough :=
      ReferenceAF.shorWorkspaceLargeEnough _ inst m (fun _ _ => rfl)
    workspace_isolated :=
      ⟨ReferenceAF.x_work_disjoint _ inst m, ReferenceAF.x_scratch_disjoint _ inst m,
        ReferenceAF.flag_outside_x _ inst m⟩
    workspace_initially_zero :=
      ⟨sf_freshZero_zero _, sf_freshZero_zero _, sf_freshZero_zero _, sf_freshZero_zero _⟩ }, rfl⟩

end N8

/-! ## N9: success-bound glue, generic in the circuit -/

section N9

/-- N9: any circuit that agrees with the lowered upstream gate on the zero ket meets the declared
bound (the proof of `programOf_success` with the circuit abstracted). -/
theorem sf_success_of_eval_eq (P : ShorLoweringPolicy) (hP : P.Admissible)
    (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
    [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance)
    (h : PhaseProductLowerer.LoweredShorReady qs (ofPolicyShaved P) (referencePrecision m) inst.a inst.N
        (ReferenceAF.x (ofPolicyShaved P) inst m) (ReferenceAF.data (ofPolicyShaved P) inst m)
        (ReferenceAF.work (ofPolicyShaved P) inst m) (ReferenceAF.scratch (ofPolicyShaved P) inst m)
        (ReferenceAF.flag (ofPolicyShaved P) inst m) (RegEncoding.zero (Basis := qs.Basis)))
    (hxw : regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active = Nat.log2 (2 * inst.N ^ 2))
    (hyw : regSize (ReferenceAF.data (ofPolicyShaved P) inst m).active = Nat.log2 (2 * inst.N))
    (C : LowGate)
    (hC : LowerGateClass.evalL (qs := qs) C (qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
      LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerGate h.circuit h.workspace)
        (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :
    referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (C := C) (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  classical
  let η : ℝ := referencePrecision m
  have hws := h.workspace
  have hprob_eq :
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (C := C) (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) =
      probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
        (C := (ofPolicyShaved P).lowerGate h.circuit h.workspace)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold probability_of_success MeasureClass.probMeas
    apply Finset.sum_congr rfl
    intro o _
    rw [hC]
  rw [hprob_eq]
  obtain ⟨K, _, hK, hunif⟩ :=
    PhaseProductLowerer.Shor_correct_approx_lowered_uniform (qs := qs) T hT
  have hb0 :=
    hunif inst (ofPolicyShaved P) hP _ _ _ _ _ (RegEncoding.zero (Basis := qs.Basis))
      hxw hyw η h h.workspace
  have hη : 0 ≤ η := (referencePrecision_pos m).le
  have hloss :
      2 * (regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active : ℝ) *
          Real.sqrt (2 * (K * η)) ≤
        2 * (regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active : ℝ) *
          Real.sqrt (2 * (referenceK * η)) := by
    have : K * η ≤ referenceK * η := mul_le_mul_of_nonneg_right hK hη
    gcongr
  have hb := (sub_le_sub_left hloss _).trans hb0
  have hraw :
      referenceRawSuccessProbabilityAt m inst.N ≤
        probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
          (C := (ofPolicyShaved P).lowerGate h.circuit h.workspace)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    have hreg : regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) =
        regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active := by
      rw [hxw]; simp
    have hform : referenceRawSuccessProbabilityAt m inst.N =
        κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
          2 * (regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active : ℝ) *
            Real.sqrt (2 * (referenceK * η)) := by
      unfold referenceRawSuccessProbabilityAt referenceApproximationErrorAt
      rw [hreg]
    rw [hform]
    exact hb
  have hprob_nonneg :
      0 ≤ probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (ReferenceAF.x (ofPolicyShaved P) inst m).active)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
          (C := (ofPolicyShaved P).lowerGate h.circuit h.workspace)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    unfold probability_of_success
    apply Finset.sum_nonneg
    intro o _
    by_cases h' :
        OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o.1
            (ASize (ReferenceAF.x (ofPolicyShaved P) inst m).active)
          = ord inst.a inst.N inst.coprime
    · simp [r_found, h', MeasureClass.probMeas]
    · simp [r_found, h']
  rw [referenceSuccessProbabilityAt]
  exact max_le hprob_nonneg (le_trans (min_le_right 1 _) hraw)

end N9

/-! ## N10: thm:coherent -/

theorem sf_thm_coherent (P : ShorLoweringPolicy) : ReferenceAF.J5CoherentCorrectStmt P := by
  intro hP qs _ _ _ _ m T hT inst
  obtain ⟨hr, hcirc⟩ := sf_loweredShorReady P qs inst m
  have hrdy := ReferenceAF.ready_shaved P 1 inst m
  have hclean :=
    PhaseProductLowerer.LoweredShorReady.workspace_clean (qs := qs) (L := ofPolicyShaved P) hP hr
  have hwsG : (ofPolicyShaved P).GateWorkspaceOK hrdy.layout.gate := hcirc ▸ hr.workspace
  have key : ∀ (g : Gate) (e : hr.circuit = g) (hw1 : (ofPolicyShaved P).GateWorkspaceOK g),
      (ofPolicyShaved P).GateWorkspaceCleanState qs g hw1
        (qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
    intro g e
    subst e
    intro hw1
    exact hclean
  have hclean' := key _ hcirc hwsG
  have hTr := sf_Tr_gate_AF P hP hrdy.layout hwsG (qs.ket (RegEncoding.zero (Basis := qs.Basis)))
    (CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)) hclean'
  have e1 := PhaseProductLowerer.lowerGate_correctness qs (ofPolicyShaved P) hP
    (hrdy.layout.gateAF 1) hrdy.lowering (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hTr.1
  have e2 := PhaseProductLowerer.lowerGate_correctness qs (ofPolicyShaved P) hP
    hr.circuit hr.workspace (qs.ket (RegEncoding.zero (Basis := qs.Basis))) hclean
  have hxw : regSize (ReferenceAF.x (ofPolicyShaved P) inst m).active = Nat.log2 (2 * inst.N ^ 2) := by
    simpa [ExtReg.width, referenceXWidth] using ReferenceAF.x_width (ofPolicyShaved P) inst m
  have hyw : regSize (ReferenceAF.data (ofPolicyShaved P) inst m).active = Nat.log2 (2 * inst.N) := by
    simpa [ExtReg.width, referenceDataWidth] using ReferenceAF.data_width (ofPolicyShaved P) inst m
  refine sf_success_of_eval_eq P hP qs m T hT inst hr hxw hyw (ReferenceAF.circuitOf hrdy) ?_
  rw [ReferenceAF.circuitOf, e1, e2, hTr.2, hcirc]

/-! ## N11: measured-program transport for the semiclassical circuit -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

-- G.proofs.lean: N11 + N12 (spliced after sf_thm_coherent; depends on black-box sf_Ag_core, sf_Tr_core, sf_Tr_refl, sf_pres_core, sf_S_facts, sf_initY1_writeSupport, sf_pres_of_write)

/-! ## N11: measured-program transport for the semiclassical circuit -/

section N11

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

theorem sf_MPres_unitary {S : Set ℕ} {U : Gate} (h : sf_Pres qs S U) :
    sf_MPres qs S (MGate.unitary U) := by
  intro ψ hψ r
  exact sf_pres_cl h (hψ r)

theorem sf_MPres_seq {S : Set ℕ} {A B : MGate} (hA : sf_MPres qs S A) (hB : sf_MPres qs S B) :
    sf_MPres qs S (MGate.seq A B) := by
  intro ψ hψ r
  exact hB (A.eval ψ) (hA ψ hψ) r

omit [LowerGateClass qs] [GateSemanticsFacts qs] in
/-- `measProj` on a qubit outside `S` preserves the span of `S`-clean kets. -/
theorem sf_cl_measProj {S : Set ℕ} (c o : ℕ) {φ : qs.State} (hφ : sf_Cl qs S φ) :
    sf_Cl qs S (MeasureClass.measProj (qubitReg c) o φ) := by
  refine sf_cl_map (MeasureClass.measProj (qubitReg c) o) (fun x y => map_add _ x y)
    (fun a x => map_smul _ a x) (fun b hb => ?_) hφ
  rw [Readout.measProj_qubitReg_ket]
  split_ifs <;> first | exact CleanClosure.ket b hb | exact CleanClosure.zero

omit [LowerGateClass qs] in
/-- A reset branch on a qubit outside `S` preserves the span of `S`-clean kets. -/
theorem sf_cl_measureResetBranch {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (b : Bool) {φ : qs.State}
    (hφ : sf_Cl qs S φ) : sf_Cl qs S (measureResetBranch c b φ) := by
  cases b
  · exact sf_cl_measProj c 0 hφ
  · simp only [measureResetBranch, ite_true]
    refine sf_pres_cl (sf_pres_of_write (U := Gate.X c) trivial ?_) (sf_cl_measProj c 1 hφ)
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc

omit [MeasureClass qs] [GateSemanticsFacts qs] in
/-- The `ffPhase` phase gate preserves the span of `S`-clean kets. -/
theorem sf_cl_evalL_phase {S : Set ℕ} (q : ℕ) (θ : Angle) {φ : qs.State} (hφ : sf_Cl qs S φ) :
    sf_Cl qs S (LowerGateClass.evalL (LowGate.Phase q θ) φ) := by
  refine sf_cl_map (LowerGateClass.evalL (LowGate.Phase q θ))
    (fun x y => LowerGateClass.evalL_add _ x y) (fun a x => LowerGateClass.evalL_smul _ a x)
    (fun b hb => ?_) hφ
  rw [Readout.evalL_Phase_ket_diag]
  exact CleanClosure.smul _ (CleanClosure.ket b hb)

theorem sf_MPres_measureReset {S : Set ℕ} {c : ℕ} (hc : c ∉ S) :
    sf_MPres qs S (MGate.measureReset c) := by
  intro ψ hψ r
  show sf_Cl qs S (if h : r = [] then 0 else measureResetBranch c (r.getLast h) (ψ r.dropLast))
  split
  · exact CleanClosure.zero
  · exact sf_cl_measureResetBranch hc _ (hψ _)

theorem sf_MPres_ffPhase {S : Set ℕ} {q j : ℕ} :
    sf_MPres qs S (MGate.ffPhase q j) := by
  intro ψ hψ r
  exact sf_cl_evalL_phase q _ (hψ r)

/-- The semiclassical control is outside the macro extension bits. -/
theorem sf_c_not_mem_S {c : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hl : SemiclassicalLayout c y work scratch flag) : c ∉ sf_S y work scratch := by
  intro h
  simp only [sf_S, Set.mem_ofPred_eq, Reg.drop] at h
  rcases h with h | h | h
  · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_drop h))
  · exact hl.c_not_mem_work (List.mem_append_right _ h)
  · exact hl.c_not_mem_scratch (List.mem_append_right _ h)

omit [LowerGateClass qs] [MeasureClass qs] in
/-- `initY1` on the data register preserves the macro extension bits. -/
theorem sf_pres_initY1 {N : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    sf_Pres qs (sf_S y work scratch) (initY1 y.active) := by
  refine sf_pres_of_write ?_ ?_
  · simp only [initY1]
    split <;> trivial
  · rw [Set.disjoint_left]
    intro q hS hq
    exact (sf_S_facts hw hs4 hS).1 (sf_initY1_writeSupport _ hq)

/-- The rounds preserve `S`-cleanliness when every multiplier does and `c ∉ S`. -/
theorem sf_MPres_readoutRounds {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate)
    (hU : ∀ j, sf_Pres qs S (U j)) (m : ℕ) : sf_MPres qs S (readoutRounds U c m) := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MPres_unitary (sf_pres_of_write (U := Gate.id) trivial (by simp [Gate.sf_writeSupport]))
  | succ k ih =>
    exact sf_MPres_seq ih (sf_MPres_seq (sf_MPres_unitary hH) (sf_MPres_seq
      (sf_MPres_unitary (hU k)) (sf_MPres_seq sf_MPres_ffPhase
        (sf_MPres_seq (sf_MPres_unitary hH) (sf_MPres_measureReset hc)))))

/-- N11: the semiclassical circuit preserves `S`-cleanliness (the control lies outside `S`). -/
theorem sf_MPres_orderFindingSemiclassical {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag) :
    sf_MPres qs (sf_S y work scratch) (orderFindingSemiclassical a N c m y work scratch flag hw hs4) := by
  refine sf_MPres_seq (sf_MPres_unitary (sf_pres_initY1 hw hs4))
    (sf_MPres_readoutRounds (sf_c_not_mem_S hl) _ (fun j => ?_) m)
  exact sf_pres_core hw hs4

theorem sf_MAg_unitary {S : Set ℕ} {U U' : Gate} (h : sf_Ag qs S U U') :
    sf_MAg qs S (MGate.unitary U) (MGate.unitary U') := by
  intro ψ hψ
  funext r
  exact h _ (hψ r)

theorem sf_MAg_seq {S : Set ℕ} {A A' B B' : MGate} (hA : sf_MPres qs S A)
    (h1 : sf_MAg qs S A A') (h2 : sf_MAg qs S B B') :
    sf_MAg qs S (MGate.seq A B) (MGate.seq A' B') := by
  intro ψ hψ
  show B'.eval (A'.eval ψ) = B.eval (A.eval ψ)
  rw [h1 ψ hψ, h2 _ (hA ψ hψ)]

/-- Branchwise agreement is reflexive. -/
theorem sf_MAg_refl (S : Set ℕ) (G : MGate) : sf_MAg qs S G G := fun _ _ => rfl

theorem sf_fullBoardAF_initY1 (r : Reg) : AF.fullBoardAF 1 (initY1 r) = initY1 r := by
  unfold initY1
  split <;> rfl

/-- The rounds, rewritten by `fullBoardAF 1` on every unitary part, agree with the original. -/
theorem sf_MAg_readoutRounds {S : Set ℕ} {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate)
    (hU : ∀ j, sf_Pres qs S (U j)) (hAg : ∀ j, sf_Ag qs S (U j) (AF.fullBoardAF 1 (U j))) (m : ℕ) :
    sf_MAg qs S (readoutRounds U c m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m)) := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MAg_unitary (sf_Ag_refl S Gate.id)
  | succ k ih =>
    exact sf_MAg_seq (sf_MPres_readoutRounds hc U hU k) ih
      (sf_MAg_seq (sf_MPres_unitary hH) (sf_MAg_unitary (sf_Ag_refl S (Gate.H c)))
        (sf_MAg_seq (sf_MPres_unitary (hU k)) (sf_MAg_unitary (hAg k))
          (sf_MAg_seq sf_MPres_ffPhase (sf_MAg_refl S _)
            (sf_MAg_seq (sf_MPres_unitary hH) (sf_MAg_unitary (sf_Ag_refl S (Gate.H c)))
              (sf_MAg_refl S _)))))

/-- N11: `mapUnitary (fullBoardAF 1)` agrees with the semiclassical circuit on `S`-clean branches. -/
theorem sf_MAg_orderFindingSemiclassical {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag) :
    sf_MAg qs (sf_S y work scratch) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) := by
  have hcy : c ∉ y.active.qubits := fun h => hl.c_not_mem_data (List.mem_append_left _ h)
  have hcw : c ∉ work.active.qubits := fun h => hl.c_not_mem_work (List.mem_append_left _ h)
  have hcg : c ∉ (y.grow 1).active.qubits := by
    intro hq
    have hqa : c ∈ y.active.qubits ∨ c ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact hcy h'
    · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_take h'))
  refine sf_MAg_seq (sf_MPres_unitary (sf_pres_initY1 hw hs4)) ?_
    (sf_MAg_readoutRounds (sf_c_not_mem_S hl) _ (fun j => sf_pres_core hw hs4)
      (fun j => sf_Ag_core hw hs4 hcy hcw hcg) m)
  show sf_MAg qs _ _ (MGate.unitary (AF.fullBoardAF 1 (initY1 y.active)))
  rw [sf_fullBoardAF_initY1]
  exact sf_MAg_refl _ _

omit [MeasureClass qs] in
theorem sf_Tr_of_eq (L : PhaseProductLowerer) (S : Set ℕ) {G G' : Gate} (e : G' = G)
    (hws : L.GateWorkspaceOK G) (hws' : L.GateWorkspaceOK G') : sf_Tr qs L S G G' hws hws' := by
  subst e
  exact sf_Tr_refl L S _ hws

theorem sf_MTr_unitary {L : PhaseProductLowerer} {S : Set ℕ} {U U' : Gate}
    (hws : L.GateWorkspaceOK U) (hws' : L.GateWorkspaceOK U') (h : sf_Tr qs L S U U' hws hws') :
    sf_MTr qs L S (MGate.unitary U) (MGate.unitary U') hws hws' := by
  intro ψ hψ hc
  refine ⟨fun r => (h _ (hψ r) (hc r)).1, ?_⟩
  funext r
  exact (h _ (hψ r) (hc r)).2

theorem sf_MTr_seq {L : PhaseProductLowerer} (hP : L.policy.Admissible) {S : Set ℕ}
    {A A' B B' : MGate} (hws : MWorkspaceOK L (MGate.seq A B)) (hws' : MWorkspaceOK L (MGate.seq A' B'))
    (hA : sf_MPres qs S A)
    (h1 : sf_MTr qs L S A A' hws.1 hws'.1) (h2 : sf_MTr qs L S B B' hws.2 hws'.2) :
    sf_MTr qs L S (MGate.seq A B) (MGate.seq A' B') hws hws' := by
  intro ψ hψ hc
  obtain ⟨c1, e1⟩ := h1 ψ hψ hc.1
  have lm1 : (lowerM L A' hws'.1).eval ψ = (lowerM L A hws.1).eval ψ := by
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ c1, PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1, e1]
  have hψ2 : ∀ r, sf_Cl qs S ((lowerM L A hws.1).eval ψ r) := by
    intro r
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1]
    exact hA ψ hψ r
  obtain ⟨c2, e2⟩ := h2 _ hψ2 hc.2
  refine ⟨⟨c1, ?_⟩, ?_⟩
  · show MWorkspaceCleanState qs L B' hws'.2 ((lowerM L A' hws'.1).eval ψ)
    rw [lm1]; exact c2
  · show B'.eval (A'.eval ψ) = B.eval (A.eval ψ)
    rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hc.1] at e2
    rw [e1]; exact e2

theorem sf_MTr_measureReset {L : PhaseProductLowerer} {S : Set ℕ} (c : ℕ)
    (hws hws' : MWorkspaceOK L (MGate.measureReset c)) :
    sf_MTr qs L S (MGate.measureReset c) (MGate.measureReset c) hws hws' :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem sf_MTr_ffPhase {L : PhaseProductLowerer} {S : Set ℕ} (c j : ℕ)
    (hws hws' : MWorkspaceOK L (MGate.ffPhase c j)) :
    sf_MTr qs L S (MGate.ffPhase c j) (MGate.ffPhase c j) hws hws' :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem sf_MTr_readoutRounds {L : PhaseProductLowerer} (hP : L.policy.Admissible) {S : Set ℕ}
    {c : ℕ} (hc : c ∉ S) (U : ℕ → Gate) (hU : ∀ j, sf_Pres qs S (U j))
    (hT : ∀ j (h1 : L.GateWorkspaceOK (U j)) (h2 : L.GateWorkspaceOK (AF.fullBoardAF 1 (U j))),
      sf_Tr qs L S (U j) (AF.fullBoardAF 1 (U j)) h1 h2) (m : ℕ)
    (hws : MWorkspaceOK L (readoutRounds U c m))
    (hws' : MWorkspaceOK L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m))) :
    sf_MTr qs L S (readoutRounds U c m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (readoutRounds U c m)) hws hws' := by
  have hH : sf_Pres qs S (Gate.H c) := by
    refine sf_pres_of_write trivial ?_
    simp only [Gate.sf_writeSupport, Set.disjoint_singleton_right]
    exact hc
  induction m with
  | zero =>
    exact sf_MTr_unitary hws hws' (sf_Tr_refl L S Gate.id hws)
  | succ k ih =>
    refine sf_MTr_seq hP hws hws' (sf_MPres_readoutRounds hc U hU k) (ih hws.1 hws'.1) ?_
    refine sf_MTr_seq hP _ _ (sf_MPres_unitary hH) (sf_MTr_unitary _ _ (sf_Tr_refl L S _ _)) ?_
    refine sf_MTr_seq hP _ _ (sf_MPres_unitary (hU k)) (sf_MTr_unitary _ _ (hT k _ _)) ?_
    refine sf_MTr_seq hP _ _ sf_MPres_ffPhase (sf_MTr_ffPhase _ _ _ _) ?_
    exact sf_MTr_seq hP _ _ (sf_MPres_unitary hH) (sf_MTr_unitary _ _ (sf_Tr_refl L S _ _))
      (sf_MTr_measureReset _ _ _)

/-- N11: the semiclassical circuit, general layout. -/
theorem sf_MTr_orderFindingSemiclassical (P : ShorLoweringPolicy) (hP : P.Admissible)
    {a N c m : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag)
    (hws : MWorkspaceOK (ofPolicyShaved P) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hws' : MWorkspaceOK (ofPolicyShaved P)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))) :
    sf_MTr qs (ofPolicyShaved P) (sf_S y work scratch)
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws hws' := by
  have hcy : c ∉ y.active.qubits := fun h => hl.c_not_mem_data (List.mem_append_left _ h)
  have hcw : c ∉ work.active.qubits := fun h => hl.c_not_mem_work (List.mem_append_left _ h)
  have hcg : c ∉ (y.grow 1).active.qubits := by
    intro hq
    have hqa : c ∈ y.active.qubits ∨ c ∈ (y.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact hcy h'
    · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_take h'))
  refine sf_MTr_seq hP hws hws' (sf_MPres_unitary (sf_pres_initY1 hw hs4)) ?_
    (sf_MTr_readoutRounds hP (sf_c_not_mem_S hl) _ (fun j => sf_pres_core hw hs4)
      (fun j h1 h2 => sf_Tr_core P hP hw hs4 hcy hcw hcg h1) m _ _)
  exact sf_MTr_unitary _ _ (sf_Tr_of_eq _ _ (sf_fullBoardAF_initY1 _) _ _)

/-- N11: measured-program workspace transport for the J5 semiclassical gate. -/
theorem sf_MTr_j5 (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (m : ℕ) :
    sf_MTr qs (ofPolicyShaved P)
      (sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).scratch)
      (ReferenceAF.j5SemiclassicalGate P inst m)
      (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (ReferenceAF.j5SemiclassicalGate P inst m))
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _)
      (ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _
        (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
        (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _)) := by
  exact sf_MTr_orderFindingSemiclassical P hP
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace (ofPolicyShaved P) inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalLayout (ofPolicyShaved P) inst m) _ _

/-- N11: the J5 semiclassical circuit acts as the upstream semiclassical gate from the zero ket. -/
theorem sf_semiclassical_transport (P : ShorLoweringPolicy) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    (ReferenceAF.j5Semiclassical P inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (ReferenceAF.j5SemiclassicalGate P inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  let L := ofPolicyShaved P
  let hsetup := (PhaseProductLowerer.Reference.referenceApproxSetup (qs := qs) L inst m).toSemiclassicalShorSetup
    (PhaseProductLowerer.Reference.referenceX_pos L inst m)
  have hinit : ∀ r, sf_Cl qs (sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch)
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)
    · exact CleanClosure.zero
  have hWCS := PhaseProductLowerer.semiclassical_clean (qs := qs) (L := L) hP inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m _)
    (PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m) _
    (Readout.SemiclassicalWorkspaceCleanInput.of_shor
      (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m))
    hsetup.clean_input.2.2.2.2.2.1
  obtain ⟨hW', hE⟩ := sf_MTr_j5 (qs := qs) P hP inst m _ hinit hWCS
  show (PhaseProductLowerer.lowerM L _ _).eval _ = _
  rw [PhaseProductLowerer.lowerM_eval hP _ _ _ hW', hE]

end N11

/-! ## N12: thm:semiclassical -/

end N11

/-! ## N12: thm:semiclassical -/

theorem sf_thm_semiclassical (P : ShorLoweringPolicy) : ReferenceAF.J5SemiclassicalCorrectStmt P := by
  intro hP qs _ _ _ _ m T hT inst
  have htr := sf_semiclassical_transport (qs := qs) P hP inst m
  have hraw := PhaseProductLowerer.Reference.referenceSemiclassical_raw_success (qs := qs)
    (ofPolicyShaved P) m T hT inst
  have hnn := PhaseProductLowerer.Reference.probability_of_success_M_nonneg (qs := qs) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1))
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    (ord inst.a inst.N inst.coprime)
    (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active)
    ((ReferenceAF.j5SemiclassicalGate P inst m).eval
      (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))))
  rw [htr, referenceSuccessProbabilityAt]
  exact max_le hnn ((min_le_right _ _).trans hraw)

/-! ## N13: lem:nv (proved) -/

theorem sf_lem_nv :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      PolicySubmission.Policies.AfPp2048.policy.policy.negation = .oneQubit :=
  ⟨PolicySubmission.Policies.AfPp2048.admissible,
    PolicySubmission.Policies.AfPp2048.negation_default⟩

end AFP12

end Shor


/-! ## Reference-name aliases (P-AF12 `_judge/Reference.lean`) -/

namespace Shor
namespace PhaseProductLowerer
namespace ReferenceAF

theorem j5_agree (P : ShorLoweringPolicy) : J5AgreeStmt P := AFP12.sf_thm_agree P

theorem j5_coherent_correct (P : ShorLoweringPolicy) : J5CoherentCorrectStmt P := AFP12.sf_thm_coherent P

theorem j5_semiclassical_correct (P : ShorLoweringPolicy) : J5SemiclassicalCorrectStmt P :=
  AFP12.sf_thm_semiclassical P

theorem j5_nonvacuous :
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible ∧
      PolicySubmission.Policies.AfPp2048.policy.policy.negation = .oneQubit := AFP12.sf_lem_nv

end ReferenceAF
end PhaseProductLowerer
end Shor
