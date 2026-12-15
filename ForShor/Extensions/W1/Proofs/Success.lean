/-
Provenance (VE-P3 promotion). `sf_runs/VE-P3/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-W1b`
at 702440e6e; check-final PASS, `Shor.W1.sf_W1FamilyE2` kernel-checked, axioms [propext, Classical.choice, Quot.sound];
sf-judge and both reference judges faithful; $4.07), verbatim except the stale skeleton docstring (replaced below),
the reference-name alias `Shor.W1.Reference.ve_p3_main` and a pinned `#guard_msgs`.

Fidelity note (checked at promotion): the blocks `sf_Vblk` (the window Gate with both lookups replaced by the constant
XOR of the block's table value) and the predicate `sf_Sc` (joint word, lookup ancillas and sign qubits zero) are
proof-internal: they instantiate the universally quantified `V` and `S` of the HYPOTHESIS `SCWindowEqIQFTOn`, and
`sf_N6_blockDiag` proves that the actual window Gate `Setup.WG` (with its real lookups) is block diagonal with those
blocks on `CleanClosure sf_Sc`. The claim `W1FamilyE2` fixes the physical law to `scLaw (addrOf ws) (gateOf ws)`, the
law of the real window Gates; it does not let the prover choose the gates or the blocks.
-/
import ForShor.Extensions.W1.Targets
import ForShor.Extensions.W1.Proofs.Readout
import ForShor.Extensions.W1.Proofs.IdealLaw

/-!
# VE-P3: the W1 success composition (`Shor.W1.W1FamilyE2`)

`sf_W1FamilyE2`: from N3, `SCWindowEqIQFTOn` and `W1CoherentDistMSB` (hypotheses of the claim), a W1 run record whose
physical law is the semiclassical record law of the W1 window Gates on the pools. Nodes N1–N16 of the run's sketch;
auxiliary definitions carry the prefix `sf_`.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain

namespace Shor.W1

/-! ## Definitions -/

section Defs

variable {η : ℝ}

/-- Both sign qubits of the phase products are zero (the chain-level form of `Setup.Fresh`). -/
def sf_BFresh {Basis : Type*} [RegEncoding Basis] (B : ChainBase η) (b : Basis) : Prop :=
  ∀ q, (q ∈ (B.env.data.reserve.qubits.drop 1).take 1 ∨ q ∈ B.env.work.reserve.qubits.take 1) →
    RegEncoding.bit q b = false

/-- The chain-level clean predicate: joint word zero, lookup ancillas zero, sign qubits fresh. -/
def sf_Sc {Basis : Type*} [RegEncoding Basis] (B : ChainBase η) (b : Basis) : Prop :=
  RegEncoding.toNat B.Lj b = 0 ∧ RegEncoding.toNat B.anc b = 0 ∧ sf_BFresh B b

/-- The qubits owned by Algorithm 1, at chain level. -/
def sf_Own (B : ChainBase η) (q : ℕ) : Prop :=
  Pieces.Own B.env.data B.env.work B.env.scratch B.flag q

/-- The address-free block of a window: `WG` with both lookups replaced by the constant XOR of the block's
table value. -/
def sf_Vblk (s : Setup η) (v : ℕ) : Gate :=
  Lookup.xorConst s.Lj (s.Tj v) ;; s.GH ;; s.U1g ;; s.GQ1 ;; s.G2 ;; s.G3 ;; s.G4 ;; s.GQ5 ;; s.U5g ;;
    Gate.adj s.GH ;; Lookup.xorConst s.Lj (s.Tj v)

/-- The block family of window `i` of a list of windows (identity past the end). -/
def sf_V {B : ChainBase η} (l : List (Win B)) (i v : ℕ) : Gate :=
  if h : i < l.length then sf_Vblk (l.get ⟨i, h⟩).setup v else Gate.id

/-- The qubits that must stay untouched: the exponent register and all pools. -/
def sf_Q {B : ChainBase η} (ws : List (Win B)) (x : ExtReg) (M : ℕ) : List ℕ :=
  x.active.qubits ++ ((List.range M).flatMap fun i => (addrOf ws i).qubits)

end Defs


/-! ## Nodes -/

section Nodes

variable {η : ℝ}
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs]

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_ptpGate_cc (a : Angle) (T : Reg) (yE zE : ExtReg) (P : qs.Basis → Prop) (ψ : qs.State)
    (h : CleanClosure P ψ) : CleanClosure P (qs.eval (Setup.ptpGate a T yE zE) ψ) := by
  induction h with
  | zero => rw [eval_zero]; exact CleanClosure.zero
  | ket b hb => rw [Setup.ptpGate_ket]; exact CleanClosure.smul _ (CleanClosure.ket b hb)
  | add _ _ ih1 ih2 => rw [eval_add]; exact CleanClosure.add ih1 ih2
  | smul c _ ih => rw [eval_smul]; exact CleanClosure.smul c ih

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_U1g_cc [LowerGateClass qs] [MeasureClass qs] (s : Setup η) (P : qs.Basis → Prop) (ψ : qs.State)
    (h : CleanClosure P ψ) : CleanClosure P (qs.eval s.U1g ψ) :=
  sf_ptpGate_cc qs _ _ _ _ _ _ h

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_U5g_cc [LowerGateClass qs] [MeasureClass qs] (s : Setup η) (P : qs.Basis → Prop) (ψ : qs.State)
    (h : CleanClosure P ψ) : CleanClosure P (qs.eval s.U5g ψ) :=
  sf_ptpGate_cc qs _ _ _ _ _ _ h

/-- **N4.** The block gate preserves every block sector with zero joint word. -/
theorem sf_N4_Vblk_sec (s : Setup η) (v w : ℕ) (ψ : qs.State) (h : CleanClosure (s.Sec w 0) ψ) :
    CleanClosure (s.Sec w 0) (qs.eval (sf_Vblk s v) ψ) := by
  have h1 := s.xor_sec (T := 0) (s.Tj_ASize v) h
  have h2 := s.piece_sec (s.piece_GH 0) h1
  have h3 := sf_U1g_cc qs s _ _ h2
  have h4 := s.piece_sec (s.piece_GQ1 0) h3
  have h5 := s.piece_sec (s.piece_G2 0) h4
  have h6 := s.piece_sec (s.piece_G3 0) h5
  have h7 := s.piece_sec (s.piece_G4 0) h6
  have h8 := s.piece_sec (s.piece_GQ5 0) h7
  have h9 := sf_U5g_cc qs s _ _ h8
  have h10 := s.piece_sec (Pieces.Piece.adj (s.piece_GH 0)) h9
  have h11 := s.xor_sec (s.Tj_ASize v) h10
  rw [Nat.zero_xor, Nat.xor_self] at h11
  simp only [sf_Vblk, eval_seq]
  exact h11

/-- **N5.** On the block sector `v` the window gate is the block gate. -/
theorem sf_N5_WG_block (s : Setup η) (v : ℕ) (ψ : qs.State) (h : CleanClosure (s.Sec v 0) ψ) :
    qs.eval s.WG ψ = qs.eval (sf_Vblk s v) ψ := by
  have h1 := s.xor_sec (T := 0) (s.Tj_ASize v) h
  have h2 := s.piece_sec (s.piece_GH 0) h1
  have h3 := sf_U1g_cc qs s _ _ h2
  have h4 := s.piece_sec (s.piece_GQ1 0) h3
  have h5 := s.piece_sec (s.piece_G2 0) h4
  have h6 := s.piece_sec (s.piece_G3 0) h5
  have h7 := s.piece_sec (s.piece_G4 0) h6
  have h8 := s.piece_sec (s.piece_GQ5 0) h7
  have h9 := sf_U5g_cc qs s _ _ h8
  have h10 := s.piece_sec (Pieces.Piece.adj (s.piece_GH 0)) h9
  simp only [Setup.WG, sf_Vblk, eval_seq]
  rw [Setup.LKJ, s.lookup_on_block _ (fun a _ => s.Tj_ASize a) h,
    s.lookup_on_block _ (fun a _ => s.Tj_ASize a) h10]

/-- **N1.** The block gate depends on the window only through the address width and the constants `k`. -/
theorem sf_N1_Vblk_congr {B : ChainBase η} (w w' : Win B) (hw : w.A.width = w'.A.width) (hk : w.k = w'.k)
    (v : ℕ) : sf_Vblk w.setup v = sf_Vblk w'.setup v := by
  have hK : ∀ v, w.setup.K v = w'.setup.K v := by
    intro v
    show (∏ i ∈ (Finset.range w.A.width).filter (fun i => v.testBit i), w.k i) % B.env.N =
      (∏ i ∈ (Finset.range w'.A.width).filter (fun i => v.testBit i), w'.k i) % B.env.N
    rw [hw, hk]
  have hT : w.setup.Tj v = w'.setup.Tj v := by
    have h1 : w.setup.T₁ = w'.setup.T₁ := funext fun v => by
      show (w.setup.K v + B.env.N - 1) % B.env.N = (w'.setup.K v + B.env.N - 1) % B.env.N
      rw [hK]
    have h2 : w.setup.T₂ = w'.setup.T₂ := funext fun v => by
      show step5Constant (w.setup.K v) B.env.N = step5Constant (w'.setup.K v) B.env.N
      rw [hK]
    show Lookup.jointTable B.L1.width w.setup.T₁ w.setup.T₂ v =
      Lookup.jointTable B.L1.width w'.setup.T₁ w'.setup.T₂ v
    rw [h1, h2]
  unfold sf_Vblk
  rw [hT]
  rfl

theorem sf_support_seq (a b : Gate) (q : ℕ) :
    q ∈ (a ;; b).support ↔ q ∈ a.support ∨ q ∈ b.support := by
  simp only [Gate.support, Gate.writes, Gate.reads, List.mem_append]
  tauto

theorem sf_xs_noIdeal (l : List ℕ) : (Gate.xs l).noIdeal = true := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [Gate.xs, Gate.noIdeal, ih]

theorem sf_xs_support (l : List ℕ) (q : ℕ) (h : q ∈ (Gate.xs l).support) : q ∈ l := by
  induction l with
  | nil => simp [Gate.xs, Gate.support, Gate.writes, Gate.reads] at h
  | cons p l ih =>
    rw [Gate.xs, sf_support_seq] at h
    rcases h with h | h
    · simp [Gate.support, Gate.writes, Gate.reads] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem sf_seqList_noIdeal (l : List Gate) (h : ∀ g ∈ l, g.noIdeal = true) :
    (Lookup.seqList l).noIdeal = true := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [Lookup.seqList, Gate.noIdeal, Bool.and_eq_true]
    exact ⟨h g (List.mem_cons_self ..), ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

theorem sf_seqList_support (l : List Gate) (q : ℕ) (h : q ∈ (Lookup.seqList l).support) :
    ∃ g ∈ l, q ∈ g.support := by
  induction l with
  | nil => simp [Lookup.seqList, Gate.support, Gate.writes, Gate.reads] at h
  | cons g l ih =>
    rw [Lookup.seqList, sf_support_seq] at h
    rcases h with h | h
    · exact ⟨g, List.mem_cons_self .., h⟩
    · obtain ⟨g', hg', hq⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', hq⟩

theorem sf_ptpGate_noIdeal (a : Angle) (T : Reg) (yE zE : ExtReg) :
    (Setup.ptpGate a T yE zE).noIdeal = true := by
  apply sf_seqList_noIdeal
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨ℓ, -, rfl⟩ := hg
  rfl

theorem sf_ptpGate_support (a : Angle) (T : Reg) (yE zE : ExtReg) (q : ℕ)
    (h : q ∈ (Setup.ptpGate a T yE zE).support) :
    q ∈ T.qubits ∨ q ∈ yE.active.qubits ∨ q ∈ zE.active.qubits := by
  obtain ⟨g, hg, hq⟩ := sf_seqList_support _ q h
  simp only [List.mem_map] at hg
  obtain ⟨ℓ, hℓ, rfl⟩ := hg
  have hℓ' : ℓ < T.width := List.mem_range.1 hℓ
  simp only [Gate.support, Gate.writes, Gate.reads, List.mem_append, List.not_mem_nil, List.mem_cons,
    false_or] at hq
  rcases hq with h | h | h
  · exact Or.inl (h ▸ Lookup.qAt_mem T hℓ')
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem sf_grow_split (e : ExtReg) {q : ℕ} (h : q ∈ (e.grow 1).active.qubits) :
    q ∈ e.active.qubits ∨ q ∈ (e.newBits 1).qubits := by
  simpa only [ExtReg.grow, Reg.append, List.mem_append] using h

/-- **N2.** The block gate has no ideal gates, and its support lies in the owned qubits and the joint word. -/
theorem sf_N2_Vblk_support (s : Setup η) (v : ℕ) :
    (sf_Vblk s v).noIdeal = true ∧ ∀ q ∈ (sf_Vblk s v).support, s.own q ∨ q ∈ s.Lj.qubits := by
  have hx : (Lookup.xorConst s.Lj (s.Tj v)).noIdeal = true := by
    rw [Step.xorConst_eq_xs]; exact sf_xs_noIdeal _
  have hxs : ∀ q ∈ (Lookup.xorConst s.Lj (s.Tj v)).support, s.own q ∨ q ∈ s.Lj.qubits := by
    intro q hq
    rw [Step.xorConst_eq_xs] at hq
    exact Or.inr (Lookup.xorTargets_sub _ _ (sf_xs_support _ _ hq))
  have hp : ∀ {G : Gate}, s.piece s.flag G → ∀ q ∈ G.support, s.own q ∨ q ∈ s.Lj.qubits := by
    intro G hG q hq
    rcases Pieces.Piece.support hG q hq with h | h
    · exact Or.inl h
    · exact Or.inl (h ▸ Pieces.own_f)
  have hU1 : (s.U1g).noIdeal = true := sf_ptpGate_noIdeal _ _ _ _
  have hU5 : (s.U5g).noIdeal = true := sf_ptpGate_noIdeal _ _ _ _
  have hU1s : ∀ q ∈ s.U1g.support, s.own q ∨ q ∈ s.Lj.qubits := by
    intro q hq
    rcases sf_ptpGate_support _ _ _ _ q hq with h | h | h
    · exact Or.inr (s.L1_sub h)
    · rcases sf_grow_split _ h with h | h
      · exact Or.inl (Or.inl (s.data_owned h))
      · have h' : q ∈ (s.env.data.reserve.qubits.drop 1).take 1 := h
        exact Or.inl (Or.inl (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))))
    · rcases sf_grow_split _ h with h | h
      · exact Or.inl (Or.inr (Or.inl (s.work_owned h)))
      · have h' : q ∈ s.env.work.reserve.qubits.take 1 := h
        exact Or.inl (Or.inr (Or.inl (List.mem_append_right _ (List.mem_of_mem_take h'))))
  have hU5s : ∀ q ∈ s.U5g.support, s.own q ∨ q ∈ s.Lj.qubits := by
    intro q hq
    rcases sf_ptpGate_support _ _ _ _ q hq with h | h | h
    · exact Or.inr (s.L5_sub h)
    · rcases sf_grow_split _ h with h | h
      · exact Or.inl (Or.inl (s.dataGrow_owned h))
      · have h' : q ∈ (s.env.data.reserve.qubits.drop 1).take 1 := h
        exact Or.inl (Or.inl (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))))
    · rcases sf_grow_split _ h with h | h
      · exact Or.inl (Or.inr (Or.inl (s.work_owned h)))
      · have h' : q ∈ s.env.work.reserve.qubits.take 1 := h
        exact Or.inl (Or.inr (Or.inl (List.mem_append_right _ (List.mem_of_mem_take h'))))
  refine ⟨?_, ?_⟩
  · simp [sf_Vblk, Gate.noIdeal, hx, hU1, hU5, (s.piece_GH 0).1, (s.piece_GQ1 0).1, (s.piece_G2 0).1,
      (s.piece_G3 0).1, (s.piece_G4 0).1, (s.piece_GQ5 0).1]
  · intro q hq
    simp only [sf_Vblk, sf_support_seq] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h
    · exact hxs q h
    · exact hp (s.piece_GH s.flag) q h
    · exact hU1s q h
    · exact hp (s.piece_GQ1 s.flag) q h
    · exact hp (s.piece_G2 s.flag) q h
    · exact hp (s.piece_G3 s.flag) q h
    · exact hp (s.piece_G4 s.flag) q h
    · exact hp (s.piece_GQ5 s.flag) q h
    · exact hU5s q h
    · exact hp (s.piece_GH s.flag).adj q h
    · exact hxs q h

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem sf_wr0 [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (b : qs.Basis) (hb : RegEncoding.bit q b = false) :
    RegEncoding.writeNat (qubitReg q) 0 b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp; rw [Shor.LowerGateClass.bit_writeNat_qubitReg_zero, hb]
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg hp)]

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem sf_wr1 [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (b : qs.Basis) (hb : RegEncoding.bit q b = true) :
    RegEncoding.writeNat (qubitReg q) 1 b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp; rw [Shor.LowerGateClass.bit_writeNat_qubitReg_one, hb]
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg hp)]

/-- `H = (X + P0 - P1)/√2` on a single qubit. -/
theorem sf_H_identity (q : ℕ) (ψ : qs.State) :
    qs.eval (Gate.H q) ψ = ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
      (qs.eval (Gate.X q) ψ + MeasureClass.measProj (qs := qs) (qubitReg q) 0 ψ
        - MeasureClass.measProj (qs := qs) (qubitReg q) 1 ψ) := by
  have := linearMap_ext_ket
    (f := evalL (qs := qs) (Gate.H q))
    (g := ((1 / Real.sqrt (2 : ℝ) : ℂ)) • (evalL (qs := qs) (Gate.X q) +
      (MeasureClass.measProj (qs := qs) (qubitReg q) 0).toLinearMap -
      (MeasureClass.measProj (qs := qs) (qubitReg q) 1).toLinearMap))
    (fun b => by
      simp only [evalL_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        ContinuousLinearMap.coe_coe, HadamardSemantics.eval_H_ket, eval_X_ket',
        Readout.measProj_qubitReg_ket]
      congr 1
      cases hb : RegEncoding.bit q b
      · rw [sf_wr0 qs q b hb]
        have : flipB q b = RegEncoding.writeNat (qubitReg q) 1 b := by simp [flipB, hb]
        rw [this]
        simp [add_comm]
      · rw [sf_wr1 qs q b hb]
        have : flipB q b = RegEncoding.writeNat (qubitReg q) 0 b := by simp [flipB, hb]
        rw [this]
        simp [add_comm]; abel)
  exact LinearMap.congr_fun this ψ

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- If `q ∉ S` and `ψ ∈ Local S b`, the one-qubit projector acts as a scalar 0/1. -/
theorem sf_proj_local [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {S : List ℕ} {b : qs.Basis} {q : ℕ} (hq : q ∉ S) (o : ℕ) {ψ : qs.State}
    (hψ : ψ ∈ Local qs S b) :
    MeasureClass.measProj (qs := qs) (qubitReg q) o ψ =
      if (if RegEncoding.bit q b then 1 else 0) = o then ψ else 0 := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', hb', rfl⟩ := hx
    rw [Readout.measProj_qubitReg_ket, hb' q hq]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul a x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- **N3.** A gate with no ideal parts, whose support misses `Q`, acts off `Q`. -/
theorem sf_N3_actsOff_of_frame (G : Gate) (Q : List ℕ) (hG : G.noIdeal = true)
    (hQ : ∀ q ∈ Q, q ∉ G.support) : ActsOff qs G Q := by
  intro q hq φ
  have hqs := hQ q hq
  have hqw : q ∉ G.writes := fun h => hqs (by simp [Gate.support, h])
  have hP : ∀ o, MeasureClass.measProj (qs := qs) (qubitReg q) o (qs.eval G φ) =
      qs.eval G (MeasureClass.measProj (qs := qs) (qubitReg q) o φ) := by
    intro o
    have := linearMap_ext_ket
      (f := (MeasureClass.measProj (qs := qs) (qubitReg q) o).toLinearMap ∘ₗ evalL (qs := qs) G)
      (g := evalL (qs := qs) G ∘ₗ (MeasureClass.measProj (qs := qs) (qubitReg q) o).toLinearMap)
      (fun b => by
        simp only [LinearMap.comp_apply, evalL_apply, ContinuousLinearMap.coe_coe]
        rw [sf_proj_local qs hqw o (eval_frame G hG b), Readout.measProj_qubitReg_ket]
        split_ifs <;> first | rfl | exact (eval_zero G).symm)
    exact LinearMap.congr_fun this φ
  have hX := eval_X_comm G hG hqs
  refine ⟨hP, (hX φ).symm, ?_⟩
  have hsub : ∀ a b : qs.State, qs.eval G (a - b) = qs.eval G a - qs.eval G b :=
    fun a b => map_sub (evalL (qs := qs) G) a b
  rw [sf_H_identity qs q, sf_H_identity qs q φ, eval_smul, hsub, eval_add, hX φ, hP, hP]

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem sf_cc_sector [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {B : ChainBase η} (w : Win B) (v : ℕ) (φ : qs.State)
    (h : CleanClosure (sf_Sc B) φ) :
    CleanClosure (w.setup.Sec v 0) (MeasureClass.measProj (qs := qs) w.A v φ) := by
  refine cc_map (MeasureClass.measProj (qs := qs) w.A v).toLinearMap (fun b hb => ?_) h
  show CleanClosure _ (MeasureClass.measProj (qs := qs) w.A v (qs.ket b))
  rw [MeasureClass.measProj_ket]
  split_ifs with hv
  · exact CleanClosure.ket b ⟨hv, hb.2.1, hb.1, hb.2.2⟩
  · exact CleanClosure.zero

/-- **N6.** Every window gate is block diagonal on the clean closure of `sf_Sc`, with the blocks `sf_Vblk`. -/
theorem sf_N6_blockDiag {B : ChainBase η} (w : Win B) :
    BlockDiagOn qs (sf_Sc B) w.A w.setup.WG (sf_Vblk w.setup) := by
  intro φ hφ
  have hsum := MeasureClass.measProj_complete (qs := qs) w.A φ
  calc qs.eval w.setup.WG φ
      = qs.eval w.setup.WG (∑ o : Fin (2 ^ regSize w.A), MeasureClass.measProj (qs := qs) w.A o.1 φ) := by
        rw [hsum]
    _ = ∑ o : Fin (2 ^ regSize w.A), qs.eval w.setup.WG (MeasureClass.measProj (qs := qs) w.A o.1 φ) :=
        eval_sum _ _ _
    _ = ∑ o : Fin (2 ^ regSize w.A), qs.eval (sf_Vblk w.setup o.1)
          (MeasureClass.measProj (qs := qs) w.A o.1 φ) :=
        Finset.sum_congr rfl (fun o _ => sf_N5_WG_block qs w.setup o.1 _ (sf_cc_sector qs w o.1 φ hφ))
    _ = ∑ v ∈ Finset.range (2 ^ w.A.width), qs.eval (sf_Vblk w.setup v)
          (MeasureClass.measProj (qs := qs) w.A v φ) :=
        Fin.sum_univ_eq_sum_range (fun v => qs.eval (sf_Vblk w.setup v)
          (MeasureClass.measProj (qs := qs) w.A v φ)) (2 ^ regSize w.A)

theorem sf_N7_Vblk_pres {B : ChainBase η} (w : Win B) (v : ℕ) (φ : qs.State)
    (h : CleanClosure (sf_Sc B) φ) : CleanClosure (sf_Sc B) (qs.eval (sf_Vblk w.setup v) φ) := by
  refine cc_map (evalL (sf_Vblk w.setup v)) (fun b hb => ?_) h
  have h1 := sf_N4_Vblk_sec qs w.setup v (RegEncoding.toNat w.setup.A b) (qs.ket b)
    (CleanClosure.ket b ⟨rfl, hb.2.1, hb.1, hb.2.2⟩)
  exact cc_mono (fun b' hb' => ⟨hb'.2.2.1, hb'.2.1, hb'.2.2.2⟩) h1

theorem sf_win_outside {B : ChainBase η} (w : Win B) {q : ℕ} (hq : q ∈ w.A.qubits) :
    ¬ sf_Own B q ∧ q ∉ B.Lj.qubits ∧ q ∉ B.anc.qubits :=
  ⟨w.setup.A_not_own hq, fun h => w.setup.A_Lj hq h, fun h => w.A_anc hq h⟩

theorem sf_addrOf_mem_win {B : ChainBase η} (l : List (Win B)) {i q : ℕ}
    (hq : q ∈ (addrOf l i).qubits) : ∃ w : Win B, q ∈ w.A.qubits := by
  by_cases h : i < l.length
  · simp only [addrOf, dite_eq_left h] at hq
    exact ⟨_, hq⟩
  · simp [addrOf, h, Reg.empty] at hq

theorem sf_cover {B : ChainBase η} (wm : List (Win B)) (x : ExtReg)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    {q : ℕ} (hq : q ∈ x.active.qubits) : ∃ j < wm.length, q ∈ (addrOf wm j).qubits := by
  obtain ⟨p, hp, rfl⟩ := (Lookup.mem_iff_qAt x.active).1 hq
  have hp' : p < windowOffset (addrOf wm) wm.length := by rw [← hreg]; exact hp
  set L := windowOffset (addrOf wm) wm.length with hL
  set r := L - 1 - p with hr
  have hrL : r < windowOffset (addrOf wm) wm.length := by omega
  have hex : ∃ k, r < windowOffset (addrOf wm) k := ⟨_, hrL⟩
  have hk := Nat.find_spec hex
  have hkmin : ∀ m < Nat.find hex, ¬ r < windowOffset (addrOf wm) m := fun m hm => Nat.find_min hex hm
  have hkle : Nat.find hex ≤ wm.length := Nat.find_min' hex hrL
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk
    simp [windowOffset] at hk
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hj] at hk hkle
  have hPj : windowOffset (addrOf wm) j ≤ r := by
    have := hkmin j (by omega)
    omega
  have hsucc : windowOffset (addrOf wm) (j + 1) =
      windowOffset (addrOf wm) j + (addrOf wm j).width := by
    simp [windowOffset, Finset.sum_range_succ]
  have hmono : windowOffset (addrOf wm) (j + 1) ≤ L := by
    unfold windowOffset
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hkle)
  have hjM : j < wm.length := by omega
  refine ⟨j, hjM, ?_⟩
  rw [hsucc] at hk hmono
  have ht : windowOffset (addrOf wm) j + (addrOf wm j).width - 1 - r < (addrOf wm j).width := by omega
  have := hslice j hjM _ ht
  refine (Lookup.mem_iff_qAt _).2 ⟨_, ht, ?_⟩
  rw [this]
  congr 1
  omega


/-- **N8.** The exponent qubits (covered by the slices of `wm`) and the pool qubits of `ws` are neither owned,
nor in the joint word, nor in the lookup ancillas. -/
theorem sf_N8_outside {B : ChainBase η} (wm ws : List (Win B)) (x : ExtReg)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t)) :
    ∀ q ∈ sf_Q ws x wm.length, ¬ sf_Own B q ∧ q ∉ B.Lj.qubits ∧ q ∉ B.anc.qubits := by
  intro q hq
  unfold sf_Q at hq
  rcases List.mem_append.1 hq with h | h
  · obtain ⟨j, -, hj⟩ := sf_cover wm x hreg hslice h
    obtain ⟨w, hw⟩ := sf_addrOf_mem_win wm hj
    exact sf_win_outside w hw
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
    obtain ⟨w, hw⟩ := sf_addrOf_mem_win ws hi
    exact sf_win_outside w hw

theorem sf_N9_actsOff_unconstrained {B : ChainBase η} (Q : List ℕ)
    (hQ : ∀ q ∈ Q, ¬ sf_Own B q ∧ q ∉ B.Lj.qubits ∧ q ∉ B.anc.qubits) :
    (∀ (w : Win B) (v : ℕ), ActsOff qs (sf_Vblk w.setup v) Q) ∧ Unconstrained qs (sf_Sc B) Q := by
  refine ⟨fun w v => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := sf_N2_Vblk_support w.setup v
    refine sf_N3_actsOff_of_frame qs _ Q h1 fun q hq hs => ?_
    obtain ⟨ho, hl, _⟩ := hQ q hq
    rcases h2 q hs with h | h
    · exact ho h
    · exact hl h
  · intro q hq b hb
    obtain ⟨ho, hl, ha⟩ := hQ q hq
    obtain ⟨h0, h1, h2⟩ := hb
    refine ⟨?_, ?_, ?_⟩
    · rw [Frame.toNat_flipB hl]; exact h0
    · rw [Frame.toNat_flipB ha]; exact h1
    · intro q' hq'
      have hne : q' ≠ q := by
        rintro rfl
        apply ho
        rcases hq' with h | h
        · exact Pieces.own_dr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        · exact Pieces.own_wr (List.mem_of_mem_take h)
      rw [Frame.bit_flipB_ne hne]; exact h2 q' hq'


omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem sf_N10_Sc_b1 [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {B : ChainBase η} (b1 : qs.Basis) (hvalid : B.Valid qs [] b1) : sf_Sc B b1 := by
  refine ⟨hvalid.2.1, hvalid.2.2.1, ?_⟩
  have hd := hvalid.1.1.2.1
  have hw := hvalid.1.1.2.2.2.1
  unfold ExtReg.FreshFor FreshZero at hd hw
  intro q hq
  rcases hq with h | h
  · exact Setup.bits_zero_of_toNat_zero _ hd q (Setup.mem_take_two_of h)
  · exact Setup.bits_zero_of_toNat_zero _ hw q h

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_N11_toNat_x_b1 [LowerGateClass qs] [MeasureClass qs] {B : ChainBase η} (x : ExtReg) (b0 b1 : qs.Basis)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hinput : IdealOrderFindingInput qs x B.env.data b0) :
    RegEncoding.toNat x.active b1 = 0 := by
  obtain ⟨hx0, -, hdisj⟩ := hinput
  unfold initY1 at hinit
  split at hinit
  · have h : qs.ket b0 = qs.ket b1 := (GateSemanticsCore.eval_id (qs := qs) (qs.ket b0)).symm.trans hinit
    rw [← QSemantics.ket_inj qs h]; exact hx0
  · rename_i q rest hq
    rw [Frame.eval_X_ket'] at hinit
    have hb1 := QSemantics.ket_inj qs hinit
    subst hb1
    have hqd : q ∈ B.env.data.ownedQubits := by
      apply List.mem_append_left
      rw [hq]; exact List.mem_cons_self
    have hqx : q ∉ x.active.qubits := fun h =>
      hdisj (List.mem_append_left _ h) hqd
    rw [Frame.toNat_flipB hqx]; exact hx0

theorem sf_N12_bookkeeping {B : ChainBase η} (wm ws : List (Win B)) (x : ExtReg)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits) :
    regSize x.active = windowOffset (addrOf ws) wm.length ∧
    (∀ i < wm.length, (addrOf wm i).width = (addrOf ws i).width) ∧
    (∀ i < wm.length, ∀ t < (addrOf ws i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf ws) wm.length - windowOffset (addrOf ws) i -
          (addrOf ws i).width + t)) ∧
    (∀ i < wm.length, (addrOf ws i).qubits.Disjoint x.active.qubits) ∧
    (∀ i < wm.length, ∀ v, sf_V wm i v = sf_V ws i v) := by
  have hwid : ∀ i < wm.length, (addrOf wm i).width = (addrOf ws i).width := by
    intro i hi
    have hi' : i < ws.length := hlen ▸ hi
    obtain ⟨h1, _⟩ := hwk i hi' hi
    simp only [addrOf, dite_eq_left hi, dite_eq_left hi']
    exact h1.symm
  have hoff : ∀ j ≤ wm.length, windowOffset (addrOf ws) j = windowOffset (addrOf wm) j := by
    intro j hj
    unfold windowOffset
    apply Finset.sum_congr rfl
    intro i hi
    exact (hwid i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)).symm
  refine ⟨?_, hwid, ?_, ?_, ?_⟩
  · rw [hoff _ le_rfl]; exact hreg
  · intro i hi t ht
    have ht' : t < (addrOf wm i).width := by rw [hwid i hi]; exact ht
    rw [hoff _ le_rfl, hoff i hi.le, ← hwid i hi]
    exact hslice i hi t ht'
  · intro i hi
    have hi' : i < ws.length := hlen ▸ hi
    simp only [addrOf, dite_eq_left hi']
    exact hdisjws _ (List.get_mem _ _)
  · intro i hi v
    have hi' : i < ws.length := hlen ▸ hi
    simp only [sf_V, dite_eq_left hi, dite_eq_left hi']
    exact sf_N1_Vblk_congr _ _ (hwk i hi' hi).1.symm (hwk i hi' hi).2.symm v

theorem sf_N13_apply_SCWindowEq {B : ChainBase η} (wm ws : List (Win B)) (x : ExtReg) (b1 : qs.Basis)
    (hSC : SCWindowEqIQFTOn qs)
    (hL : regSize x.active = windowOffset (addrOf ws) wm.length)
    (hw : ∀ i < wm.length, (addrOf wm i).width = (addrOf ws i).width)
    (hX : ∀ i < wm.length, ∀ t < (addrOf ws i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf ws) wm.length - windowOffset (addrOf ws) i -
          (addrOf ws i).width + t))
    (hU : ∀ i < wm.length, BlockDiagOn qs (sf_Sc B) (addrOf ws i) (gateOf ws i) (sf_V ws i))
    (hU' : ∀ i < wm.length, BlockDiagOn qs (sf_Sc B) (addrOf wm i) (gateOf wm i) (sf_V ws i))
    (hV : ∀ i < wm.length, ∀ v, ActsOff qs (sf_V ws i v) (sf_Q ws x wm.length))
    (hVpres : ∀ i < wm.length, ∀ v φ, CleanClosure (sf_Sc B) φ →
      CleanClosure (sf_Sc B) (qs.eval (sf_V ws i v) φ))
    (hUnc : Unconstrained qs (sf_Sc B) (sf_Q ws x wm.length))
    (hS : sf_Sc B b1)
    (hdisj : ∀ i < wm.length, (addrOf ws i).qubits.Disjoint x.active.qubits)
    (hx0 : RegEncoding.toNat x.active b1 = 0)
    (hA0 : ∀ i < wm.length, RegEncoding.toNat (addrOf ws i) b1 = 0) :
    ∀ o : ℕ, scLaw qs (addrOf ws) (gateOf ws) wm.length b1 o =
      MeasureClass.probMeas (qs := qs) x.active o
        (qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)) := by
  intro o
  exact hSC wm.length (addrOf ws) (addrOf wm) (gateOf ws) (gateOf wm) (sf_V ws) x b1 (sf_Sc B) hL hw hX hU hU' hV hVpres hUnc hS hdisj hx0 hA0 o

omit [LowerGateClass qs] [MeasureClass qs] in
theorem sf_N14_norms [LowerGateClass qs] [MeasureClass qs]
    {B : ChainBase η} (wm : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg)
    (b0 b1 : qs.Basis) :
    ‖qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)‖ = 1 ∧
    ‖qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)‖ = 1 := by
  constructor
  · rw [eval_norm_preserved, ket_norm_one]
  · rw [eval_norm_preserved, ket_norm_one]

theorem sf_N15_assemble {B : ChainBase η} (wm ws : List (Win B)) (inst : ShorOrderFindingInstance)
    (x : ExtReg) (b0 b1 : qs.Basis)
    (hN3 : IdealLawAnyLength qs)
    (hCD : W1CoherentDistMSB qs B wm inst x b0 b1)
    (hlen : ws.length = wm.length)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hlaw : ∀ o : ℕ, scLaw qs (addrOf ws) (gateOf ws) wm.length b1 o =
      MeasureClass.probMeas (qs := qs) x.active o
        (qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)))
    (hnorm : ‖qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)‖ = 1 ∧
      ‖qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)‖ = 1) :
    ∃ H : W1RunHyps qs x.active (ASize x.active) (ord inst.a inst.N inst.coprime)
        (2 * (wm.length * stepErr 1600 η)),
      ∀ o, H.pPhys o = scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o := by
  refine ⟨{ pPhys := scLaw qs (addrOf ws) (gateOf ws) ws.length b1
            ψW1 := qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1)
            unit_W1 := hnorm.1
            H_W1 := ?_
            H_sc := ?_ }, fun _ => rfl⟩
  · intro S
    exact w1RunHyps_of_dist x.active (ASize x.active) (ord inst.a inst.N inst.coprime) _ _ hnorm.1 hnorm.2
      hCD (fun o => hN3 inst x B.env.data b0 hbasic hinput o) S
  · intro o _
    show scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o = _
    rw [hlen]; exact hlaw o

/-- **N16 (final claim).** `W1FamilyE2`. -/
theorem sf_W1FamilyE2 (B : ChainBase η) (wm ws : List (Win B)) (inst : ShorOrderFindingInstance)
    (x : ExtReg) (b0 b1 : qs.Basis) : Shor.W1.W1FamilyE2 qs B wm ws inst x b0 b1 := by
  intro hN3 hSC hCD hlen hwk hreg hslice hdisjws hinit hbasic hinput hvalid hpool
  obtain ⟨hL, hw, hX, hdisj, hVV⟩ := sf_N12_bookkeeping wm ws x hlen hwk hreg hslice hdisjws
  have hout := sf_N8_outside wm ws x hreg hslice
  obtain ⟨hV, hUnc⟩ := sf_N9_actsOff_unconstrained qs (sf_Q ws x wm.length) hout
  have hlaw := sf_N13_apply_SCWindowEq qs wm ws x b1 hSC hL hw hX
    (fun i hi => by
      have h : i < ws.length := by omega
      have e : sf_V ws i = sf_Vblk (ws.get ⟨i, h⟩).setup := funext fun v => by simp only [sf_V, dite_eq_left h]
      rw [e]
      simp only [addrOf, gateOf, dite_eq_left h]
      exact sf_N6_blockDiag qs _)
    (fun i hi => by
      have h : i < ws.length := by omega
      have h' : i < wm.length := hi
      have e : sf_V ws i = sf_V wm i := funext (fun v => (hVV i hi v).symm)
      have e2 : sf_V wm i = sf_Vblk (wm.get ⟨i, h'⟩).setup := funext fun v => by simp only [sf_V, dite_eq_left h']
      rw [e, e2]
      simp only [addrOf, gateOf, dite_eq_left h']
      exact sf_N6_blockDiag qs _)
    (fun i hi v => by
      have h : i < ws.length := by omega
      simp only [sf_V, dite_eq_left h]
      exact hV _ v)
    (fun i hi v φ hφ => by
      have h : i < ws.length := by omega
      simp only [sf_V, dite_eq_left h]
      exact sf_N7_Vblk_pres qs _ v φ hφ)
    hUnc (sf_N10_Sc_b1 qs b1 hvalid) hdisj (sf_N11_toNat_x_b1 qs x b0 b1 hinit hinput)
    (fun i hi => by
      have h : i < ws.length := by omega
      simp only [addrOf, dite_eq_left h]
      exact hpool _ (List.get_mem _ _))
  exact sf_N15_assemble qs wm ws inst x b0 b1 hN3 hCD hlen hbasic hinput hlaw (sf_N14_norms qs wm inst x b0 b1)

end Nodes

end Shor.W1

namespace Shor.W1.Reference

/-- Reference-name alias (`packages/VE-P3/_judge/Reference.lean`). -/
theorem ve_p3_main (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] {η : ℝ} (B : Chain.ChainBase η) (wm ws : List (Chain.Win B)) (inst : ShorOrderFindingInstance)
    (x : ExtReg) (b0 b1 : qs.Basis) : W1FamilyE2 qs B wm ws inst x b0 b1 :=
  sf_W1FamilyE2 qs B wm ws inst x b0 b1

end Shor.W1.Reference

/-- info: 'Shor.W1.sf_W1FamilyE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.sf_W1FamilyE2
