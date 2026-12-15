/-
Provenance (W1 engineering: discharge of `W1CoherentDistMSB`). New, by hand.
-/
import ForShor.Extensions.W1.Targets

/-!
# W1: the coherent distance with the most significant window first

`w1CoherentDistMSB_holds` proves `W1CoherentDistMSB` for a chain `wm` whose REVERSE tiles the exponent register
least-significant-first with the constants of the base (`ConstsFrom a 0 wm.reverse`), from an input `b1 = initY1 b0`
valid for the chain:

* the window Gates applied in order are the W1 windows (`seq_WG_eq`: `WG = W` on clean states, and `W` keeps them
  clean, `W_AF`);
* the ideal windows commute on kets with data below `N` (`chainI_ket`, `chainI_reverse`), so the ideal chain in
  most-significant-first order is ForShor's `modExpIdeal'` (`ChainSetup.ideal_chain_eq` on `wm.reverse`);
* the chain bound holds in any window order (`chain_bound_list`), on the prepared state `H_reg x |b1⟩`, which is in
  the chain's valid span (`H_valid`);
* the final IQFT is a common suffix (`dist_eval_common_suffix_le`).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup Shor.W1.Chain

namespace Shor.W1.CoherentMSB

variable {η : ℝ} {B : ChainBase η}

/-- Lookup ancillas and the two sign qubits zero (the `Setup.AF` of every window of `B`). -/
def BAF (B : ChainBase η) {Basis : Type*} [RegEncoding Basis] (b : Basis) : Prop :=
  RegEncoding.toNat B.anc b = 0 ∧ ∀ q, (q ∈ (B.env.data.reserve.qubits.drop 1).take 1 ∨
    q ∈ B.env.work.reserve.qubits.take 1) → RegEncoding.bit q b = false

theorem setup_AF {Basis : Type*} [RegEncoding Basis] (w : Win B) :
    (w.setup.AF : Basis → Prop) = BAF B := rfl

theorem BAF_of_valid {Basis : Type*} [RegEncoding Basis] {qs : QSemantics} [RegEncoding qs.Basis]
    {Z : List ℕ} {b : qs.Basis} (hb : B.Valid qs Z b) : BAF B b := by
  refine ⟨hb.2.2.1, fun q hq => ?_⟩
  rcases hq with h | h
  · exact Setup.bits_zero_of_toNat_zero _ hb.1.1.2.1 q (Setup.mem_take_two_of h)
  · exact Setup.bits_zero_of_toNat_zero _ hb.1.1.2.2.2.1 q h

section Gates

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The W1 window keeps `AF`. -/
theorem W_AF (s : Setup η) {ψ : qs.State} (h : CleanClosure s.AF ψ) : CleanClosure s.AF (s.W qs ψ) := by
  have h1 := s.LKJ_AF h
  have h2 := s.piece_AF (s.piece_GH 0) h1
  have h3 := s.U1_AF h2
  have h4 := s.piece_AF (s.piece_GQ1 0) h3
  have h5 := s.piece_AF (s.piece_G2 0) h4
  have h6 := s.piece_AF (s.piece_G3 0) h5
  have h7 := s.piece_AF (s.piece_G4 0) h6
  have h8 := s.piece_AF (s.piece_GQ5 0) h7
  have h9 : CleanClosure s.AF (s.U5 qs _) := PTP.ptpU_cc qs s.Pt_check s.P_adm _ s.ops5 h8
  have h10 := s.piece_AF (Piece.adj (s.piece_GH 0)) h9
  rw [W_apply]
  exact s.LKJ_AF h10

/-- The window Gates applied in list order are the W1 chain, on clean states. -/
theorem seq_WG_eq (l : List (Win B)) {ψ : qs.State} (h : CleanClosure (BAF B) ψ) :
    qs.eval (Lookup.seqList (l.map fun w => w.setup.WG)) ψ = chainW qs l ψ := by
  induction l generalizing ψ with
  | nil => simp [Lookup.seqList, eval_id]
  | cons w l ih =>
    have h' : CleanClosure w.setup.AF ψ := h
    rw [List.map_cons, Lookup.seqList, eval_seq, w.setup.WG_eq_W h', chainW_cons]
    exact ih (W_AF w.setup h')

theorem range_map_gateOf (l : List (Win B)) :
    (List.range l.length).map (gateOf l) = l.map fun w => w.setup.WG := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < l.length := by simpa using h2
  simp [gateOf, hi]

end Gates

/-! ## The ideal windows on kets -/

section Ideal

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- The window multiplier selected by the address of window `w` on the ket `b`. -/
def Kw (w : Win B) (b : qs.Basis) : ℕ :=
  ∏ i ∈ Finset.range w.A.width, if (RegEncoding.toNat w.A b).testBit i then w.k i else 1

theorem chainI_ket (l : List (Win B)) :
    ∀ b : qs.Basis, RegEncoding.toNat B.env.data.active b < B.env.N →
      qs.eval (chainI l) (qs.ket b) =
        qs.ket (RegEncoding.writeNat B.env.data.active
          (((l.map fun w => Kw w b).prod * RegEncoding.toNat B.env.data.active b) % B.env.N) b) := by
  induction l with
  | nil =>
    intro b hx
    rw [eval_chainI_nil]
    simp only [List.map_nil, List.prod_nil, one_mul, Nat.mod_eq_of_lt hx, RegEncoding.writeNat_toNat]
  | cons w l ih =>
    intro b hx
    have hp : qs.eval w.setup.idealWindow (qs.ket b) =
        qs.ket (RegEncoding.writeNat B.env.data.active
          ((∏ i ∈ Finset.range w.A.width, if (RegEncoding.toNat w.A b).testBit i then w.k i else 1) *
            RegEncoding.toNat B.env.data.active b % B.env.N) b) :=
      w.setup.ideal_prefix b hx _ le_rfl
    rw [eval_chainI_cons, hp]
    set m := (∏ i ∈ Finset.range w.A.width,
      if (RegEncoding.toNat w.A b).testBit i then w.k i else 1) *
        RegEncoding.toNat B.env.data.active b % B.env.N with hm
    have hmN : m < B.env.N := Nat.mod_lt _ w.setup.N_pos
    have hdat : RegEncoding.toNat B.env.data.active (RegEncoding.writeNat B.env.data.active m b) = m :=
      RegEncoding.toNat_writeNat_of_lt _ _ _ (w.setup.data_lt_ASize hmN)
    rw [ih _ (by rw [hdat]; exact hmN), hdat, writeNat_overwrite_same_reg]
    have hK : (l.map fun w' => Kw w' (RegEncoding.writeNat B.env.data.active m b)) =
        l.map fun w' => Kw w' b := by
      refine List.map_congr_left fun w' _ => ?_
      unfold Kw
      rw [Lookup.toNat_writeNat_disjoint (r := w'.A) (L := B.env.data.active) w'.setup.A_data_active m b]
    rw [hK, List.map_cons, List.prod_cons, hm, Nat.mul_mod_mod]
    unfold Kw
    congr 2
    ring

/-- The ideal windows commute on kets with data below `N`. -/
theorem chainI_reverse_ket (l : List (Win B)) (b : qs.Basis)
    (hx : RegEncoding.toNat B.env.data.active b < B.env.N) :
    qs.eval (chainI l.reverse) (qs.ket b) = qs.eval (chainI l) (qs.ket b) := by
  rw [chainI_ket l.reverse b hx, chainI_ket l b hx, List.map_reverse, List.prod_reverse]

theorem chainI_reverse (l : List (Win B)) {ψ : qs.State}
    (h : CleanClosure (fun b : qs.Basis => RegEncoding.toNat B.env.data.active b < B.env.N) ψ) :
    qs.eval (chainI l.reverse) ψ = qs.eval (chainI l) ψ := by
  induction h with
  | zero => rw [eval_zero, eval_zero]
  | ket b hb => exact chainI_reverse_ket l b hb
  | add _ _ ih1 ih2 => rw [eval_add, eval_add, ih1, ih2]
  | smul a _ ih => rw [eval_smul, eval_smul, ih]

end Ideal

/-! ## The prepared state -/

section Prepared

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- The exponent qubits lie outside everything the chain's validity looks at. -/
structure XFree (B : ChainBase η) (x : Reg) : Prop where
  data : ∀ q ∈ x.qubits, q ∉ B.env.data.ownedQubits
  work : ∀ q ∈ x.qubits, q ∉ B.env.work.ownedQubits
  scratch : ∀ q ∈ x.qubits, q ∉ B.env.scratch.ownedQubits
  flag : ∀ q ∈ x.qubits, q ≠ B.flag
  L : ∀ q ∈ x.qubits, q ∉ B.L1.qubits ++ B.L5.qubits
  anc : ∀ q ∈ x.qubits, q ∉ B.anc.qubits

theorem xFree_of_tiling (l : List (Win B)) (x : Reg) (hx : l.flatMap (fun w => w.A.qubits) = x.qubits) :
    XFree B x := by
  have hmem : ∀ q ∈ x.qubits, ∃ w ∈ l, q ∈ w.A.qubits := by
    intro q hq
    rw [← hx] at hq
    simpa using hq
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    obtain ⟨w, -, hw⟩ := hmem q hq <;> obtain ⟨i, rfl⟩ := w.setup.mem_A_get hw
  · exact (w.layout i).2.2.2.1
  · exact (w.layout i).2.2.2.2.1
  · exact w.A_scratch _ hw
  · exact (w.layout i).2.2.2.2.2
  · exact fun h => w.A_L hw h
  · exact fun h => w.A_anc hw h

theorem notin_H {x : Reg} {r : Reg} (h : ∀ q ∈ r.qubits, q ∉ x.qubits) :
    ∀ q ∈ r.qubits, q ∉ (H_reg x).writes :=
  fun q hq hw => h q hq (H_reg_writes x hw)

/-- `H_reg x` keeps the chain's valid kets. -/
theorem H_valid {x : Reg} (hX : XFree B x) {ψ : qs.State} (h : CleanClosure (B.Valid qs []) ψ) :
    CleanClosure (B.Valid qs []) (qs.eval (H_reg x) ψ) := by
  refine cleanClosure_eval _ (H_reg_noIdeal x) (fun b b' hb => ?_) h
  have hD : ∀ q ∈ B.env.data.active.qubits, q ∉ x.qubits :=
    fun q hq hx => hX.data q hx (List.mem_append_left _ hq)
  have hDr : ∀ q ∈ (B.env.data.newBits 2).qubits, q ∉ x.qubits :=
    fun q hq hx => hX.data q hx (List.mem_append_right _ (List.mem_of_mem_take hq))
  have hW : ∀ q ∈ B.env.work.active.qubits, q ∉ x.qubits :=
    fun q hq hx => hX.work q hx (List.mem_append_left _ hq)
  have hWr : ∀ q ∈ (B.env.work.newBits 1).qubits, q ∉ x.qubits :=
    fun q hq hx => hX.work q hx (List.mem_append_right _ (List.mem_of_mem_take hq))
  have hS : ∀ q ∈ B.env.scratch.active.qubits, q ∉ x.qubits :=
    fun q hq hx => hX.scratch q hx (List.mem_append_left _ hq)
  have hSr : ∀ q ∈ (B.env.scratch.newBits 1).qubits, q ∉ x.qubits :=
    fun q hq hx => hX.scratch q hx (List.mem_append_right _ (List.mem_of_mem_take hq))
  have hF : ∀ q ∈ (qubitReg B.flag).qubits, q ∉ x.qubits := by
    intro q hq hx
    simp [qubitReg, Reg.singleton] at hq
    exact hX.flag q hx hq
  have hL : ∀ q ∈ B.Lj.qubits, q ∉ x.qubits := fun q hq hx => hX.L q hx hq
  have hA : ∀ q ∈ B.anc.qubits, q ∉ x.qubits := fun q hq hx => hX.anc q hx hq
  unfold ChainBase.Valid GoodAlgorithm1BasisInput GoodModMulBasisInput ExtReg.FreshFor FreshZero
  rw [agree_toNat (notin_H hD) hb, agree_toNat (notin_H hDr) hb, agree_toNat (notin_H hW) hb,
    agree_toNat (notin_H hWr) hb, agree_toNat (notin_H hF) hb, agree_toNat (notin_H hS) hb,
    agree_toNat (notin_H hSr) hb, agree_toNat (notin_H hL) hb, agree_toNat (notin_H hA) hb]
  simp

/-- `initY1 y` commutes with `H_reg x` when `y` and `x` are disjoint. -/
theorem initY1_comm_H (y x : Reg) (h : ∀ q ∈ y.qubits, q ∉ x.qubits) (ψ : qs.State) :
    qs.eval (initY1 y) (qs.eval (H_reg x) ψ) = qs.eval (H_reg x) (qs.eval (initY1 y) ψ) := by
  cases hq : y.qubits with
  | nil => simp only [initY1, hq, eval_id]
  | cons q l =>
    simp only [initY1, hq]
    refine (eval_X_comm (H_reg x) (H_reg_noIdeal x) (q := q) (fun hs => ?_) ψ).symm
    simp only [Gate.support, List.mem_append, H_reg_reads, List.not_mem_nil, or_false] at hs
    exact h q (by rw [hq]; exact List.mem_cons_self) (H_reg_writes x hs)

end Prepared

/-! ## The discharge -/

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **`W1CoherentDistMSB` holds** for a chain whose reverse tiles `x` least-significant-first with the constants of
the instance's base, from an input `b1 = initY1 b0` that is valid for the chain. -/
theorem w1CoherentDistMSB_holds (B : ChainBase η) (wm : List (Win B)) (inst : ShorOrderFindingInstance)
    (x : ExtReg) (b0 b1 : qs.Basis)
    (hx : wm.reverse.flatMap (fun w => w.A.qubits) = x.active.qubits)
    (hk : ConstsFrom inst.a 0 wm.reverse) (hN : inst.N = B.env.N)
    (hb1 : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1) (hv : B.Valid qs [] b1) :
    W1CoherentDistMSB qs B wm inst x b0 b1 := by
  have hX : XFree B x.active := xFree_of_tiling wm.reverse x.active hx
  set ψ := qs.eval (H_reg x.active) (qs.ket b1) with hψdef
  have hψv : CleanClosure (B.Valid qs []) ψ := H_valid hX (CleanClosure.ket b1 hv)
  have hψn : ‖ψ‖ = 1 := by rw [hψdef, eval_norm_preserved qs, ket_norm_one qs b1]
  have hdisj : ∀ q ∈ B.env.data.active.qubits, q ∉ x.active.qubits :=
    fun q hq hx' => hX.data q hx' (List.mem_append_left _ hq)
  unfold W1CoherentDistMSB coherentWindows
  have e1 : qs.eval (H_reg x.active ;; Lookup.seqList ((List.range wm.length).map (gateOf wm)) ;; IQFT x)
      (qs.ket b1) = qs.eval (IQFT x) (qs.eval (Lookup.seqList (wm.map fun w => w.setup.WG)) ψ) := by
    simp only [eval_seq, range_map_gateOf]
    rfl
  have e2 : qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0) =
      qs.eval (IQFT x) (qs.eval (modExpIdeal' qs inst.a inst.N x.active B.env.data.active) ψ) := by
    simp only [orderFindingIdeal, eval_seq]
    rw [initY1_comm_H _ _ hdisj, hb1]
  rw [e1, e2]
  apply dist_eval_common_suffix_le qs (IQFT x)
  rw [seq_WG_eq wm (cc_mono (fun _ hb => BAF_of_valid (Basis := qs.Basis) hb) hψv)]
  have hI : qs.eval (modExpIdeal' qs inst.a inst.N x.active B.env.data.active) ψ = qs.eval (chainI wm) ψ := by
    rw [hN, ← congrFun (ChainSetup.ideal_chain_eq ⟨B, wm.reverse⟩ inst.a x.active hx hk) ψ]
    exact chainI_reverse wm (cc_mono (fun _ hb => hb.1.1.1) hψv)
  rw [hI]
  have hb := chain_bound_list wm (B := B) (mem_span_of_cc hψv)
  rw [hψn, mul_one] at hb
  exact hb

end Shor.W1.CoherentMSB

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.CoherentMSB.w1CoherentDistMSB_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.CoherentMSB.w1CoherentDistMSB_holds
