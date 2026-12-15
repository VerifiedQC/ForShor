/-
Provenance (VE-P24 promotion bridge, lane ve2; owner APPROVED 2026-12-14). `sf_runs/VE-P24/run1/lean/Final.lean`:
route B v2 sketch-first run on `wb-frozen-VE2l` at 771a292e9. CHECK 1/1, `Shor.VE2.Setup.sf_C2` kernel-checked,
banned [], axioms [propext, Classical.choice, Quot.sound]. The automatic FID check and both independent judges found it
faithful; the transcript flags were reviewed (Lean Init source, its own package root, its own axiom-check scratch).
Claim C2: `Setup.MiddleActsOffClaim`. C1 (`DiagOnSpanClaim`) is `Shor.VE2.diagOnSpan` (`VE2/DiagOnSpan`), by hand.
Verbatim, except for the reference-name alias in `Shor.VE2.Reference` (`packages/VE-P24/_judge/Reference.lean`) and the
pinned `#guard_msgs` axiom check appended.
-/
import ForShor.Extensions.VE2.WinAssembly
import ForShor.Extensions.VE2.Proofs.U4Circuit

open Shor Shor.W1 Shor.W1.Frame

namespace Shor.VE2.Setup

variable {η : ℝ}

/-- The register classes the middle may touch: Algorithm 1's qubits, the joint word, the U4 workspace; it writes
outside the joint word. -/
def sf_C2_Good (s : Setup η) (G : Gate) : Prop :=
  G.noIdeal = true ∧
    (∀ q ∈ G.support, s.w.own q ∨ q ∈ s.w.Lj.qubits ∨ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) ∧
    ∀ q ∈ G.writes, q ∉ s.w.Lj.qubits

theorem sf_C2_good_seq (s : Setup η) {A B : Gate} (hA : sf_C2_Good s A) (hB : sf_C2_Good s B) :
    sf_C2_Good s (A ;; B) := by
  refine ⟨by simp [Gate.noIdeal, hA.1, hB.1], fun q hq => ?_, fun q hq => ?_⟩
  · rcases (sf_support_seq A B q).1 hq with h | h
    · exact hA.2.1 q h
    · exact hB.2.1 q h
  · simp only [Gate.writes, List.mem_append] at hq
    rcases hq with h | h
    · exact hA.2.2 q h
    · exact hB.2.2 q h

theorem sf_C2_good_adj (s : Setup η) {A : Gate} (hA : sf_C2_Good s A) : sf_C2_Good s (Gate.adj A) := hA

theorem sf_C2_good_split (s : Setup η) {A B : Gate} (h : sf_C2_Good s (A ;; B)) :
    sf_C2_Good s A ∧ sf_C2_Good s B := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Gate.noIdeal, Bool.and_eq_true] at h1
  refine ⟨⟨h1.1, fun q hq => h2 q ((sf_support_seq A B q).2 (Or.inl hq)),
      fun q hq => h3 q (by simp [Gate.writes, hq])⟩,
    ⟨h1.2, fun q hq => h2 q ((sf_support_seq A B q).2 (Or.inr hq)),
      fun q hq => h3 q (by simp [Gate.writes, hq])⟩⟩

theorem sf_C2_ws_not_Lj (s : Setup η) (u : U4Inst s) {q : ℕ}
    (hq : q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) : q ∉ s.w.Lj.qubits :=
  (u.ws_out q hq).2.2.2.2.2

/-- A gate touching only owned and U4-workspace qubits is good. -/
theorem sf_C2_good_of (s : Setup η) (u : U4Inst s) {G : Gate} (h0 : G.noIdeal = true)
    (h : ∀ q ∈ G.support, s.w.own q ∨ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) :
    sf_C2_Good s G := by
  refine ⟨h0, fun q hq => (h q hq).elim Or.inl (fun h => Or.inr (Or.inr h)), fun q hq => ?_⟩
  have hs : q ∈ G.support := by simp [Gate.support, hq]
  rcases h q hs with h | h
  · exact fun hL => s.w.L_not_own hL h
  · exact sf_C2_ws_not_Lj s u h

theorem sf_C2_good_piece (s : Setup η) (u : U4Inst s) {G : Gate} (h : s.w.piece s.w.flag G) :
    sf_C2_Good s G :=
  sf_C2_good_of s u h.1 fun q hq => by
    rcases Pieces.Piece.support h q hq with h | h
    · exact Or.inl h
    · exact Or.inl (h ▸ Pieces.own_f)

theorem sf_C2_good_rev (s : Setup η) (u : U4Inst s) (r : Reg) (hr : ∀ q ∈ r.qubits, s.w.own q) :
    sf_C2_Good s (revGate r) := by
  refine sf_C2_good_of s u ?_ ?_
  · apply sf_seqList_noIdeal
    intro g hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    rfl
  · intro q hq
    obtain ⟨g, hg, hq⟩ := sf_seqList_support _ q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hi
    have h1 : i < r.width := by omega
    have h2 : r.width - 1 - i < r.width := by omega
    left
    have hq' : q = Lookup.qAt r i ∨ q = Lookup.qAt r (r.width - 1 - i) := by
      simp only [swapG, Gate.support, Gate.writes, Gate.reads, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      tauto
    rcases hq' with rfl | rfl
    · exact hr _ (Lookup.qAt_mem r h1)
    · exact hr _ (Lookup.qAt_mem r h2)

theorem sf_C2_seqList_writes (l : List Gate) (q : ℕ) (h : q ∈ (Lookup.seqList l).writes) :
    ∃ g ∈ l, q ∈ g.writes := by
  induction l with
  | nil => simp [Lookup.seqList, Gate.writes] at h
  | cons g l ih =>
    simp only [Lookup.seqList, Gate.writes, List.mem_append] at h
    rcases h with h | h
    · exact ⟨g, List.mem_cons_self .., h⟩
    · obtain ⟨g', hg', hq⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', hq⟩

theorem sf_C2_ptp_writes (a : Angle) (T : Reg) (yE zE : ExtReg) (q : ℕ) :
    q ∉ (Setup.ptpGate a T yE zE).writes := by
  intro h
  obtain ⟨g, hg, hq⟩ := sf_C2_seqList_writes _ q h
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hg
  simp [Gate.writes] at hq

theorem sf_C2_good_U1 (s : Setup η) : sf_C2_Good s s.w.U1g := by
  refine ⟨sf_ptpGate_noIdeal _ _ _ _, fun q hq => ?_, fun q hq => absurd hq (sf_C2_ptp_writes _ _ _ _ q)⟩
  rcases sf_ptpGate_support _ _ _ _ q hq with h | h | h
  · exact Or.inr (Or.inl (s.w.L1_sub h))
  · rcases sf_grow_split _ h with h | h
    · exact Or.inl (Or.inl (s.w.data_owned h))
    · have h' : q ∈ (s.w.env.data.reserve.qubits.drop 1).take 1 := h
      exact Or.inl (Or.inl (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))))
  · rcases sf_grow_split _ h with h | h
    · exact Or.inl (Or.inr (Or.inl (s.w.work_owned h)))
    · have h' : q ∈ s.w.env.work.reserve.qubits.take 1 := h
      exact Or.inl (Or.inr (Or.inl (List.mem_append_right _ (List.mem_of_mem_take h'))))

theorem sf_C2_good_U5 (s : Setup η) : sf_C2_Good s s.w.U5g := by
  refine ⟨sf_ptpGate_noIdeal _ _ _ _, fun q hq => ?_, fun q hq => absurd hq (sf_C2_ptp_writes _ _ _ _ q)⟩
  rcases sf_ptpGate_support _ _ _ _ q hq with h | h | h
  · exact Or.inr (Or.inl (s.w.L5_sub h))
  · rcases sf_grow_split _ h with h | h
    · exact Or.inl (Or.inl (s.w.dataGrow_owned h))
    · have h' : q ∈ (s.w.env.data.reserve.qubits.drop 1).take 1 := h
      exact Or.inl (Or.inl (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))))
  · rcases sf_grow_split _ h with h | h
    · exact Or.inl (Or.inr (Or.inl (s.w.work_owned h)))
    · have h' : q ∈ s.w.env.work.reserve.qubits.take 1 := h
      exact Or.inl (Or.inr (Or.inl (List.mem_append_right _ (List.mem_of_mem_take h'))))

theorem sf_C2_opsGate_support (l : List U4C.Op) (q : ℕ) (h : q ∈ (U4C.opsGate l).support) :
    q ∈ U4C.sf_qubits l := by
  obtain ⟨g, hg, hq⟩ := sf_seqList_support _ q h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg
  simp only [U4C.sf_qubits, List.mem_flatMap]
  refine ⟨o, ho, ?_⟩
  cases o <;> simp [U4C.Op.gate, U4C.sf_opQubits, Gate.support, Gate.writes, Gate.reads] at hq ⊢ <;> tauto

theorem sf_C2_opsGate_noIdeal (l : List U4C.Op) : (U4C.opsGate l).noIdeal = true := by
  apply sf_seqList_noIdeal
  intro g hg
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
  cases o <;> rfl

theorem sf_C2_good_sU4 (s : Setup η) (u : U4Inst s) : sf_C2_Good s s.sU4 := by
  rw [u.sU4_eq]
  have hops : ∀ q ∈ U4C.sf_qubits (U4C.computeOps s.w.env.N (regSize s.w.env.work.active) s.g
      s.w.env.work.active.qubits (s.w.env.data.grow 1).active.qubits s.acc.qubits s.pad.qubits s.car.qubits),
      s.w.own q ∨ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits := by
    intro q hq
    have hpad : s.acc.qubits.length ≤ s.pad.qubits.length := by
      have := u.pad_width; simp only [Reg.width] at this; omega
    have hcar : s.car.qubits.length = s.acc.qubits.length - 1 := u.car_width
    have h := U4C.sf_N5d _ _ _ _ _ _ _ _ hpad hcar q hq
    simp only [List.mem_append] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl (Or.inr (Or.inl (s.w.work_owned h)))
    · exact Or.inl (Or.inl (s.w.dataGrow_owned h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  have hacc : s.acc.qubits.getD (s.acc.qubits.length - 1) 0 ∈ s.acc.qubits := by
    have := u.acc_width
    simp only [Reg.width] at this
    exact U4C.sf_getD_mem _ (by omega)
  refine sf_C2_good_of s u ?_ ?_
  · simp [U4C.u4Gate, Gate.noIdeal, sf_C2_opsGate_noIdeal]
  · intro q hq
    simp only [U4C.u4Gate, sf_support_seq] at hq
    rcases hq with h | h | h
    · exact hops q (sf_C2_opsGate_support _ q h)
    · simp only [Gate.support, Gate.writes, Gate.reads, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with h | h
      · subst h; exact Or.inl Pieces.own_f
      · subst h; exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hacc))
    · exact hops q (sf_C2_opsGate_support _ q h)

theorem sf_C2_good_middle (s : Setup η) (u : U4Inst s) : sf_C2_Good s s.middleG := by
  have hRw := sf_C2_good_rev s u s.w.env.work.active (fun q h => Or.inr (Or.inl (s.w.work_owned h)))
  have hRd := sf_C2_good_rev s u (s.w.env.data.grow 1).active (fun q h => Or.inl (s.w.dataGrow_owned h))
  have hG2 : sf_C2_Good s s.w.G2 := sf_C2_good_piece s u (s.w.piece_G2 s.w.flag)
  have hG2' : sf_C2_Good s (Gate.QFT s.w.env.circuit_workspace.step2Workspace.zExt ;;
      (Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
        s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;;
        IQFT s.w.env.circuit_workspace.step2Workspace.zExt)) := by
    simp only [W1.Setup.G2, step2] at hG2
    exact hG2
  obtain ⟨hQ, hPI⟩ := sf_C2_good_split s hG2'
  obtain ⟨hP, hI⟩ := sf_C2_good_split s hPI
  have hGQ1 := sf_C2_good_piece s u (s.w.piece_GQ1 s.w.flag)
  have hG3 := sf_C2_good_piece s u (s.w.piece_G3 s.w.flag)
  have hU1 := sf_C2_good_U1 s
  have hU5 := sf_C2_good_U5 s
  have hU4 := sf_C2_good_sU4 s u
  have S := @sf_C2_good_seq η s
  exact S (S hRw (S hU1 hRw)) (S (S hRw hGQ1) (S (S hQ hRd) (S (S hRd (S hP hRd)) (S (S hRd hI)
    (S hG3 (S hU4 (S (S (sf_C2_good_adj s hGQ1) hRw) (S hRw (S hU5 hRw)))))))))

theorem sf_C2_Lj_not_junk (s : Setup η) {q : ℕ} (hq : q ∈ s.w.Lj.qubits) : q ∉ s.junkQ := by
  intro hj
  have h0 := s.word0
  simp only [QROAM.word, Nat.zero_mul, Reg.take, Reg.drop, List.drop_zero] at h0
  rw [← h0] at hq
  exact List.disjoint_take_drop s.bank.nodup (le_refl _) hq hj

theorem sf_C2_avoid (s : Setup η) (u : U4Inst s) {q : ℕ}
    (hq : q ∈ s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits)
    (hs : s.w.own q ∨ q ∈ s.w.Lj.qubits ∨ q ∈ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) : False := by
  simp only [List.mem_append] at hq
  rcases hq with (hj | hA) | ha
  · have hb : q ∈ s.bank.qubits := List.mem_of_mem_drop hj
    rcases hs with h | h | h
    · exact s.bank_own q hb h
    · exact sf_C2_Lj_not_junk s h hj
    · exact (u.ws_out q h).2.2.2.1 hb
  · rcases hs with h | h | h
    · exact s.w.A_not_own hA h
    · exact s.w.A_Lj hA h
    · exact (u.ws_out q h).2.1 hA
  · rcases hs with h | h | h
    · exact s.w.anc_not_own ha h
    · exact s.w.Lj_anc h ha
    · exact (u.ws_out q h).2.2.1 ha

section NoLower

variable (qs : QSemantics) [RegEncoding qs.Basis]

theorem sf_C2_wr0 (q : ℕ) (b : qs.Basis) (hb : RegEncoding.bit q b = false) :
    RegEncoding.writeNat (qubitReg q) 0 b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp; rw [Shor.LowerGateClass.bit_writeNat_qubitReg_zero, hb]
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg hp)]

theorem sf_C2_wr1 (q : ℕ) (b : qs.Basis) (hb : RegEncoding.bit q b = true) :
    RegEncoding.writeNat (qubitReg q) 1 b = b := by
  apply RegEncoding.basis_ext
  intro p
  by_cases hp : p = q
  · subst hp; rw [Shor.LowerGateClass.bit_writeNat_qubitReg_one, hb]
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (not_mem_qubitReg hp)]

variable [GateSemanticsFacts qs] [MeasureClass qs]

theorem sf_C2_H_identity (q : ℕ) (ψ : qs.State) :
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
      · rw [sf_C2_wr0 qs q b hb]
        have : flipB q b = RegEncoding.writeNat (qubitReg q) 1 b := by simp [flipB, hb]
        rw [this]
        simp [add_comm]
      · rw [sf_C2_wr1 qs q b hb]
        have : flipB q b = RegEncoding.writeNat (qubitReg q) 0 b := by simp [flipB, hb]
        rw [this]
        simp [add_comm]; abel)
  exact LinearMap.congr_fun this ψ

omit [GateSemanticsFacts qs] in
theorem sf_C2_proj_local {S : List ℕ} {b : qs.Basis} {q : ℕ} (hq : q ∉ S) (o : ℕ) {ψ : qs.State}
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

/-- A noIdeal gate not writing `q` commutes with `q`'s projectors. -/
theorem sf_C2_proj_comm (G : Gate) (hG : G.noIdeal = true) {q : ℕ} (hqw : q ∉ G.writes) (o : ℕ)
    (φ : qs.State) :
    MeasureClass.measProj (qs := qs) (qubitReg q) o (qs.eval G φ) =
      qs.eval G (MeasureClass.measProj (qs := qs) (qubitReg q) o φ) := by
  have := linearMap_ext_ket
    (f := (MeasureClass.measProj (qs := qs) (qubitReg q) o).toLinearMap ∘ₗ evalL (qs := qs) G)
    (g := evalL (qs := qs) G ∘ₗ (MeasureClass.measProj (qs := qs) (qubitReg q) o).toLinearMap)
    (fun b => by
      simp only [LinearMap.comp_apply, evalL_apply, ContinuousLinearMap.coe_coe]
      rw [sf_C2_proj_local qs hqw o (eval_frame G hG b), Readout.measProj_qubitReg_ket]
      split_ifs <;> first | rfl | exact (eval_zero G).symm)
  exact LinearMap.congr_fun this φ

theorem sf_C2_actsOff (G : Gate) (Q : List ℕ) (hG : G.noIdeal = true)
    (hQ : ∀ q ∈ Q, q ∉ G.support) : ActsOff qs G Q := by
  intro q hq φ
  have hqs := hQ q hq
  have hqw : q ∉ G.writes := fun h => hqs (by simp [Gate.support, h])
  have hP := fun o => sf_C2_proj_comm qs G hG hqw o
  have hX := eval_X_comm G hG hqs
  refine ⟨fun o => hP o φ, (hX φ).symm, ?_⟩
  have hsub : ∀ a b : qs.State, qs.eval G (a - b) = qs.eval G a - qs.eval G b :=
    fun a b => map_sub (evalL (qs := qs) G) a b
  rw [sf_C2_H_identity qs q, sf_C2_H_identity qs q φ, eval_smul, hsub, eval_add, hX φ, hP, hP]

end NoLower

theorem sf_C2 (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [MeasureClass qs] : s.MiddleActsOffClaim qs := by
  intro u
  have hG := sf_C2_good_middle s u
  refine ⟨?_, ?_⟩
  · have h := sf_C2_actsOff qs s.middleG (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits) hG.1
      (fun q hq hs => sf_C2_avoid s u hq (hG.2.1 q hs))
    intro q hq φ
    exact h q hq φ
  · intro q hq o φ
    exact sf_C2_proj_comm qs s.middleG hG.1 (fun h => hG.2.2 q h hq) o φ

end Shor.VE2.Setup

namespace Shor.VE2.Reference

open Shor Shor.W1 Shor.VE2

/-- Reference-name alias (`packages/VE-P24/_judge/Reference.lean`). -/
theorem ve_p24_middle {η : ℝ} (s : VE2.Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [MeasureClass qs] : s.MiddleActsOffClaim qs :=
  Shor.VE2.Setup.sf_C2 s qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p24_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p24_middle
