import ForShor.Extensions.VE2.RevGate

/-! Bit-reversal relabelling of the coherent VE-2 window on the W1 valid span. -/

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem sf_revGate_ket_inv (r : Reg) (b : qs.Basis) :
    qs.eval (revGate r) (qs.ket b) = qs.ket (revB r (r.width / 2) b) := by
  rw [revGate_ket qs r b, revB_eq]

omit [GateSemanticsFacts qs] in
theorem revB_invol (r : Reg) (b : qs.Basis) :
    revB r (r.width / 2) (revB r (r.width / 2) b) = b := by
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have hj' : r.width - 1 - j < r.width := by omega
    rw [bit_revB_in r _ _ le_rfl j hj]
    by_cases h1 : j < r.width / 2 ∨ r.width - 1 - j < r.width / 2
    · rw [ite_eq_left h1, bit_revB_in r _ _ le_rfl _ hj', ite_eq_left (by omega),
        show r.width - 1 - (r.width - 1 - j) = j by omega]
    · rw [ite_eq_right h1, bit_revB_in r _ _ le_rfl _ hj, ite_eq_right h1]
  · rw [bit_revB_out r _ hq _ le_rfl, bit_revB_out r _ hq _ le_rfl]

theorem sf_revGate_invol (r : Reg) (ψ : qs.State) :
    qs.eval (revGate r) (qs.eval (revGate r) ψ) = ψ := by
  have h := Shor.W1.Frame.linearMap_ext_ket (qs := qs)
    (f := (Shor.W1.Frame.evalL (qs := qs) (revGate r)).comp (Shor.W1.Frame.evalL (qs := qs) (revGate r)))
    (g := LinearMap.id) (fun b => by
      simp only [LinearMap.comp_apply, Shor.W1.Frame.evalL_apply, LinearMap.id_apply]
      rw [sf_revGate_ket_inv, sf_revGate_ket_inv, revB_invol])
  exact congrArg (fun f : qs.State →ₗ[ℂ] qs.State => f ψ) h

theorem sf_revGate_ket_zero (r : Reg) (b : qs.Basis) (h : RegEncoding.toNat r b = 0) :
    qs.eval (revGate r) (qs.ket b) = qs.ket b := by
  rw [sf_revGate_ket_inv]
  congr 1
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have hj' : r.width - 1 - j < r.width := by omega
    rw [bit_revB_in r _ _ le_rfl j hj]
    split_ifs
    · rw [Lookup.bit_qAt r b hj', Lookup.bit_qAt r b hj, h]; simp
    · rfl
  · rw [bit_revB_out r _ hq _ le_rfl]

end Shor.VE2

namespace Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

section N3aux

def n3_setq (q v : ℕ) (b : qs.Basis) : qs.Basis := RegEncoding.writeNat (qubitReg q) v b

noncomputable def n3_c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

noncomputable def n3_hs : List ℕ → qs.Basis → qs.State
  | [], b => qs.ket b
  | q :: l, b => n3_c • (n3_hs l (n3_setq qs q 0 b) +
      (if RegEncoding.bit q b then (-1 : ℂ) else 1) • n3_hs l (n3_setq qs q 1 b))

def n3_hl (l : List ℕ) : Gate := l.foldl (fun acc q => (Gate.H q) ;; acc) Gate.id

variable {qs}

omit [GateSemanticsFacts qs] in
theorem n3_bit_setq_ne {p q : ℕ} (h : p ≠ q) (v : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (n3_setq qs q v b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using h)

omit [GateSemanticsFacts qs] in
theorem n3_bit_setq_self (q v : ℕ) (hv : v < 2) (b : qs.Basis) :
    RegEncoding.bit q (n3_setq qs q v b) = decide (v = 1) := by
  have h1 : RegEncoding.bit q (n3_setq qs q v b) = (RegEncoding.toNat (qubitReg q) (n3_setq qs q v b)).testBit 0 :=
    RegEncoding.bit_eq_testBit_toNat (qubitReg q) (n3_setq qs q v b) ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
  have h2 := RegEncoding.toNat_writeNat_of_lt (qubitReg q) v b (by simpa [ASize, regSize, qubitReg, Reg.singleton, Reg.width] using hv)
  unfold n3_setq at h1 ⊢
  rw [h1, h2]
  interval_cases v <;> simp

omit [GateSemanticsFacts qs] in
theorem n3_setq_comm {p q : ℕ} (h : p ≠ q) (u v : ℕ) (b : qs.Basis) :
    n3_setq qs p u (n3_setq qs q v b) = n3_setq qs q v (n3_setq qs p u b) := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hp : r = p
  · subst hp
    rw [n3_bit_setq_ne h]
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  by_cases hq : r = q
  · subst hq
    rw [n3_bit_setq_ne h.symm]
    exact (RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])).symm
  rw [n3_bit_setq_ne hp, n3_bit_setq_ne hq, n3_bit_setq_ne hq, n3_bit_setq_ne hp]

theorem n3_eval_hl_snoc (l : List ℕ) (q : ℕ) (ψ : qs.State) :
    qs.eval (n3_hl (l ++ [q])) ψ = qs.eval (n3_hl l) (qs.eval (Gate.H q) ψ) := by
  simp only [n3_hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [QSemantics.eval_seq]

theorem n3_c_eq : n3_c = (1 / Real.sqrt 2 : ℂ) := by simp [n3_c]

theorem n3_HK (l : List ℕ) (b : qs.Basis) :
    qs.eval (n3_hl l.reverse) (qs.ket b) = n3_hs qs l b := by
  induction l generalizing b with
  | nil => simp [n3_hl, n3_hs, QSemantics.eval_id]
  | cons q l ih =>
    rw [List.reverse_cons, n3_eval_hl_snoc, HadamardSemantics.eval_H_ket, QSemantics.eval_smul,
      QSemantics.eval_add, QSemantics.eval_smul, ih, ih, n3_hs, n3_c_eq]
    rfl

omit [GateSemanticsFacts qs] in
theorem n3_hs_perm {l l' : List ℕ} (hp : l.Perm l') : l.Nodup → ∀ b, n3_hs qs l b = n3_hs qs l' b := by
  induction hp with
  | nil => intro _ _; rfl
  | cons x _ ih =>
    intro hn b
    have := ih (List.nodup_cons.1 hn).2
    simp only [n3_hs, this]
  | swap x y l =>
    intro hn b
    have hxy : y ≠ x := by
      have := (List.nodup_cons.1 hn).1
      simp at this; exact fun h => this.1 h
    simp only [n3_hs, n3_bit_setq_ne hxy, n3_bit_setq_ne (Ne.symm hxy), n3_setq_comm hxy]
    generalize (if RegEncoding.bit x b = true then (-1:ℂ) else 1) = sq
    generalize (if RegEncoding.bit y b = true then (-1:ℂ) else 1) = sp
    module
  | trans p1 _ ih1 ih2 =>
    intro hn b
    exact (ih1 hn b).trans (ih2 (p1.nodup_iff.1 hn) b)

open Classical in
noncomputable def n3_tau (r : Reg) (q : ℕ) : ℕ :=
  if h : q ∈ r.qubits then Lookup.qAt r (r.width - 1 - Classical.choose ((Lookup.mem_iff_qAt r).1 h)) else q

theorem n3_tau_qAt (r : Reg) {j : ℕ} (hj : j < r.width) :
    n3_tau r (Lookup.qAt r j) = Lookup.qAt r (r.width - 1 - j) := by
  have hm := Lookup.qAt_mem r hj
  unfold n3_tau
  rw [dite_eq_left hm]
  have hs := Classical.choose_spec ((Lookup.mem_iff_qAt r).1 hm)
  have := Lookup.qAt_inj r hs.1 hj hs.2
  rw [this]

theorem n3_tau_out (r : Reg) {q : ℕ} (hq : q ∉ r.qubits) : n3_tau r q = q := by
  unfold n3_tau; rw [dite_eq_right hq]

theorem n3_tau_tau (r : Reg) (q : ℕ) : n3_tau r (n3_tau r q) = q := by
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have hj' : r.width - 1 - j < r.width := by omega
    rw [n3_tau_qAt r hj, n3_tau_qAt r hj', show r.width - 1 - (r.width - 1 - j) = j by omega]
  · rw [n3_tau_out r hq, n3_tau_out r hq]

theorem n3_tau_mem (r : Reg) {q : ℕ} (hq : q ∈ r.qubits) : n3_tau r q ∈ r.qubits := by
  obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
  rw [n3_tau_qAt r hj]
  exact Lookup.qAt_mem r (by omega)

/-- the reversal basis map -/
def n3_rho (r : Reg) (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat (GradQFT.revReg r) (RegEncoding.toNat r b) b

omit [GateSemanticsFacts qs] in
theorem n3_bit_rho (r : Reg) (q : ℕ) (b : qs.Basis) :
    RegEncoding.bit q (n3_rho r b) = RegEncoding.bit (n3_tau r q) b := by
  have e : n3_rho r b = revB r (r.width / 2) b := (revB_eq r b).symm
  rw [e]
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    rw [bit_revB_in r b _ le_rfl j hj, n3_tau_qAt r hj]
    split_ifs with h
    · rfl
    · have : j = r.width - 1 - j := by omega
      rw [← this]
  · rw [bit_revB_out r b hq _ le_rfl, n3_tau_out r hq]

omit [GateSemanticsFacts qs] in
theorem n3_rho_setq (r : Reg) (q v : ℕ) (hv : v < 2) (b : qs.Basis) :
    n3_rho r (n3_setq qs q v b) = n3_setq qs (n3_tau r q) v (n3_rho r b) := by
  apply RegEncoding.basis_ext
  intro p
  rw [n3_bit_rho]
  by_cases hp : p = n3_tau r q
  · subst hp
    rw [n3_bit_setq_self _ _ hv, n3_tau_tau, n3_bit_setq_self _ _ hv]
  · rw [n3_bit_setq_ne hp, n3_bit_rho, n3_bit_setq_ne]
    intro h
    exact hp (by rw [← h, n3_tau_tau])

theorem n3_rev_hs (r : Reg) (l : List ℕ) (b : qs.Basis) :
    qs.eval (revGate r) (n3_hs qs l b) = n3_hs qs (l.map (n3_tau r)) (n3_rho r b) := by
  induction l generalizing b with
  | nil => exact revGate_ket qs r b
  | cons q l ih =>
    have hb : RegEncoding.bit q b = RegEncoding.bit (n3_tau r q) (n3_rho r b) := by
      rw [n3_bit_rho, n3_tau_tau]
    simp only [n3_hs, QSemantics.eval_smul, QSemantics.eval_add, ih, List.map_cons,
      n3_rho_setq r q 0 (by norm_num), n3_rho_setq r q 1 (by norm_num), hb]

end N3aux

theorem sf_revGate_comm_Hreg (r : Reg) (ψ : qs.State) :
    qs.eval (revGate r) (qs.eval (H_reg r) ψ) = qs.eval (H_reg r) (qs.eval (revGate r) ψ) := by
  refine Frame.eval_comm_of_ket (fun b => ?_) ψ
  have hH : ∀ c : qs.Basis, qs.eval (H_reg r) (qs.ket c) = n3_hs qs r.qubits.reverse c := fun c => by
    have := n3_HK (qs := qs) r.qubits.reverse c
    rw [List.reverse_reverse] at this
    exact this
  rw [hH, revGate_ket qs r b, hH, n3_rev_hs]
  have hp : (r.qubits.reverse.map (n3_tau r)).Perm r.qubits.reverse := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.Nodup.map (fun a b h => by rw [← n3_tau_tau r a, h, n3_tau_tau]) (List.nodup_reverse.2 r.nodup)
    · exact List.nodup_reverse.2 r.nodup
    · ext x
      simp only [List.mem_toFinset, List.mem_map, List.mem_reverse]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact n3_tau_mem r hq
      · intro hx; exact ⟨n3_tau r x, n3_tau_mem r hx, n3_tau_tau r x⟩
  exact n3_hs_perm hp (List.Nodup.map (fun a b h => by rw [← n3_tau_tau r a, h, n3_tau_tau]) (List.nodup_reverse.2 r.nodup)) _

end Shor.VE2

namespace Shor.VE2

section Aux
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

omit [GateSemanticsFacts qs] in
theorem n45_bit_elemB {S : List ℕ} {q : ℕ} (hq : q ∈ S) {g : Gate} (hg : Lookup.Avoids S g)
    (b : qs.Basis) : RegEncoding.bit q (Lookup.elemB g b) = RegEncoding.bit q b := by
  cases g with
  | X t =>
    have : q ≠ t := fun h => hg (h ▸ hq)
    exact Lookup.bit_xB_ne this b
  | CNOT c t =>
    have : q ≠ t := fun h => hg.2 (h ▸ hq)
    simp only [Lookup.elemB, Lookup.cnotBasis_eq]
    split_ifs <;> first | rfl | exact Lookup.bit_xB_ne this b
  | Toffoli c₁ c₂ t =>
    have : q ≠ t := fun h => hg.2.2 (h ▸ hq)
    simp only [Lookup.elemB, Lookup.toffoliBasis_eq]
    split_ifs <;> first | rfl | exact Lookup.bit_xB_ne this b
  | _ => exact hg.elim

omit [GateSemanticsFacts qs] in
theorem n45_bit_listB {S : List ℕ} {q : ℕ} (hq : q ∈ S) {l : List Gate}
    (hl : ∀ g ∈ l, Lookup.Avoids S g) (b : qs.Basis) :
    RegEncoding.bit q (Lookup.listB l b) = RegEncoding.bit q b := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih =>
    rw [Lookup.listB_cons, ih (fun g' hg' => hl g' (by simp [hg'])), n45_bit_elemB qs hq (hl g (by simp))]

theorem n45_H_comm_seqList (q : ℕ) {l : List Gate} (hl : ∀ g ∈ l, Lookup.Avoids [q] g)
    (ψ : qs.State) :
    qs.eval (Gate.H q) (qs.eval (Lookup.seqList l) ψ) = qs.eval (Lookup.seqList l) (qs.eval (Gate.H q) ψ) := by
  refine Frame.eval_comm_of_ket (fun b => ?_) ψ
  have hl' : ∀ g ∈ l, Lookup.Avoids (qubitReg q).qubits g := hl
  rw [Lookup.eval_seqList_ket hl, HadamardSemantics.eval_H_ket, HadamardSemantics.eval_H_ket,
    QSemantics.eval_smul, QSemantics.eval_add, QSemantics.eval_smul,
    Lookup.eval_seqList_ket hl, Lookup.eval_seqList_ket hl,
    Lookup.listB_writeNat_comm _ _ hl', Lookup.listB_writeNat_comm _ _ hl',
    n45_bit_listB qs (List.mem_singleton_self q) hl]

theorem n45_foldH {K : Gate} (l : List ℕ)
    (h : ∀ q ∈ l, ∀ ψ : qs.State,
      qs.eval (Gate.H q) (qs.eval K ψ) = qs.eval K (qs.eval (Gate.H q) ψ)) (acc : Gate)
    (hacc : ∀ ψ : qs.State, qs.eval acc (qs.eval K ψ) = qs.eval K (qs.eval acc ψ)) (ψ : qs.State) :
    qs.eval (l.foldl (fun acc q => (Gate.H q) ;; acc) acc) (qs.eval K ψ) =
      qs.eval K (qs.eval (l.foldl (fun acc q => (Gate.H q) ;; acc) acc) ψ) := by
  induction l generalizing acc ψ with
  | nil => exact hacc ψ
  | cons q l ih =>
    refine ih (fun q' hq' => h q' (by simp [hq'])) _ (fun ψ => ?_) ψ
    rw [QSemantics.eval_seq, QSemantics.eval_seq, h q (by simp), hacc]

theorem n45_H_reg_comm {K : Gate} (r : Reg)
    (h : ∀ q ∈ r.qubits, ∀ ψ : qs.State,
      qs.eval (Gate.H q) (qs.eval K ψ) = qs.eval K (qs.eval (Gate.H q) ψ)) (ψ : qs.State) :
    qs.eval (H_reg r) (qs.eval K ψ) = qs.eval K (qs.eval (H_reg r) ψ) :=
  n45_foldH qs r.qubits h Gate.id (fun ψ => by rw [QSemantics.eval_id, QSemantics.eval_id]) ψ

theorem n45_lookupGates_avoids (A L anc : Reg) (T : ℕ → ℕ) (S : List ℕ)
    (hA : ∀ q ∈ A.qubits, q ∉ S) (hL : ∀ q ∈ L.qubits, q ∉ S) (hanc : ∀ q ∈ anc.qubits, q ∉ S)
    (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width) :
    ∀ g ∈ Lookup.lookupGates A L anc T, Lookup.Avoids S g := by
  let Sr : Reg := ⟨S.dedup, List.nodup_dedup S⟩
  have hSr : ∀ q, q ∈ Sr.qubits ↔ q ∈ S := fun q => List.mem_dedup
  intro g hg
  have hAL : A.qubits.Disjoint Sr.qubits := fun {q} h1 h2 => hA q h1 ((hSr q).1 h2)
  have hLanc : Sr.qubits.Disjoint anc.qubits := fun {q} h1 h2 => hanc q h2 ((hSr q).1 h1)
  have key : ∀ g, Lookup.Avoids Sr.qubits g → Lookup.Avoids S g := by
    intro g h
    cases g with
    | X q => exact fun h' => h ((hSr q).2 h')
    | CNOT c t => exact ⟨fun h' => h.1 ((hSr c).2 h'), fun h' => h.2 ((hSr t).2 h')⟩
    | Toffoli c d t =>
      exact ⟨fun h' => h.1 ((hSr c).2 h'), fun h' => h.2.1 ((hSr d).2 h'), fun h' => h.2.2 ((hSr t).2 h')⟩
    | _ => exact h.elim
  apply key
  simp only [Lookup.lookupGates, Lookup.blockGates, List.mem_flatMap, List.mem_append, List.mem_reverse,
    List.mem_map] at hg
  obtain ⟨a, _, hg⟩ := hg
  rcases hg with (hg | ⟨p, hp, rfl⟩) | hg
  · exact Lookup.computeGates_avoids A Sr anc hAL hLanc hw a g hg
  · have hp' := Lookup.xorTargets_sub L _ hp
    have h1 : Lookup.andQubit A anc ∉ Sr.qubits := by
      intro h
      rcases Lookup.andQubit_mem A anc hw hw1 with h' | h'
      · exact hA _ h' ((hSr _).1 h)
      · exact hanc _ h' ((hSr _).1 h)
    exact ⟨h1, fun h => hL _ hp' ((hSr _).1 h)⟩
  · exact Lookup.computeGates_avoids A Sr anc hAL hLanc hw a g hg

end Aux

namespace Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem n45_avoids :
    ∀ g ∈ Lookup.lookupGates s.w.A s.w.Lj s.w.anc s.w.Tj,
      Lookup.Avoids s.w.env.work.active.qubits g :=
  n45_lookupGates_avoids s.w.A s.w.Lj s.w.anc s.w.Tj _
    (fun _ hq hW => s.w.A_not_own hq (Or.inr (Or.inl (s.w.work_owned hW))))
    (fun _ hq hW => s.w.L_not_own hq (Or.inr (Or.inl (s.w.work_owned hW))))
    (fun _ hq hW => s.w.anc_not_own hq (Or.inr (Or.inl (s.w.work_owned hW))))
    s.w.anc_width s.w.A_pos

theorem n45_LKJ_ket (b : qs.Basis) :
    qs.eval s.w.LKJ (qs.ket b) =
      qs.ket (Lookup.listB (Lookup.lookupGates s.w.A s.w.Lj s.w.anc s.w.Tj) b) := by
  unfold W1.Setup.LKJ Lookup.lookupGate
  rw [ite_eq_right (by have := s.w.A_pos; omega), Lookup.eval_seqList_ket (n45_avoids s) b]

theorem sf_revGate_comm_LKJ (ψ : qs.State) :
    qs.eval (revGate s.w.env.work.active) (qs.eval s.w.LKJ ψ) =
      qs.eval s.w.LKJ (qs.eval (revGate s.w.env.work.active) ψ) := by
  refine Frame.eval_comm_of_ket (fun b => ?_) ψ
  set W := s.w.env.work.active with hW
  set l := Lookup.lookupGates s.w.A s.w.Lj s.w.anc s.w.Tj with hl
  have hl'' : ∀ g ∈ l, Lookup.Avoids W.qubits g := n45_avoids s
  have hl' : ∀ g ∈ l, Lookup.Avoids (GradQFT.revReg W).qubits g := by
    intro g hg
    have h : Lookup.Avoids W.qubits g := hl'' g hg
    cases g with
    | X q => simpa [GradQFT.revReg, Lookup.Avoids] using h
    | CNOT c t => simpa [GradQFT.revReg, Lookup.Avoids] using h
    | Toffoli c d t => simpa [GradQFT.revReg, Lookup.Avoids] using h
    | _ => exact h.elim
  have htn : RegEncoding.toNat W (Lookup.listB l b) = RegEncoding.toNat W b := by
    have e : Lookup.listB l b = RegEncoding.writeNat W (RegEncoding.toNat W b) (Lookup.listB l b) := by
      conv_lhs => rw [← RegEncoding.writeNat_toNat W b]
      exact Lookup.listB_writeNat_comm W _ hl'' b
    conv_lhs => rw [e]
    exact RegEncoding.toNat_writeNat_of_lt _ _ _ (RegEncoding.toNat_lt_ASize W b)
  rw [n45_LKJ_ket s qs, revGate_ket qs, revGate_ket qs, n45_LKJ_ket s qs,
    Lookup.listB_writeNat_comm _ _ hl', htn]

theorem sf_GH_comm_LKJ (ψ : qs.State) :
    qs.eval s.w.GH (qs.eval s.w.LKJ ψ) = qs.eval s.w.LKJ (qs.eval s.w.GH ψ) := by
  have hK : s.w.LKJ = Lookup.seqList (Lookup.lookupGates s.w.A s.w.Lj s.w.anc s.w.Tj) := by
    unfold W1.Setup.LKJ Lookup.lookupGate
    rw [ite_eq_right (by have := s.w.A_pos; omega)]
  unfold W1.Setup.GH
  refine n45_H_reg_comm qs _ (fun q hq ψ => ?_) ψ
  rw [hK]
  refine n45_H_comm_seqList qs q (fun g hg => ?_) ψ
  refine n45_lookupGates_avoids s.w.A s.w.Lj s.w.anc s.w.Tj [q]
    (fun q' hq' h => s.w.A_not_own hq' (Or.inr (Or.inl (s.w.work_owned ?_))))
    (fun q' hq' h => s.w.L_not_own hq' (Or.inr (Or.inl (s.w.work_owned ?_))))
    (fun q' hq' h => s.w.anc_not_own hq' (Or.inr (Or.inl (s.w.work_owned ?_))))
    s.w.anc_width s.w.A_pos g hg
  all_goals (rw [List.mem_singleton] at h; subst h; exact hq)

end Setup
end Shor.VE2

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem sf_chainG_collapse (ψ : qs.State) :
    qs.eval s.chainG ψ = qs.eval (s.w.GH ;; s.w.LKJ ;; revGate s.w.env.work.active ;; s.w.U1g ;; s.w.GQ1 ;;
      Shor.step2 s.w.env.N s.w.env.data s.w.env.work s.w.env.circuit_workspace ;; s.w.G3 ;; s.sU4 ;;
      s.w.GQ5 ;; s.w.U5g ;; revGate s.w.env.work.active ;; s.w.LKJ ;; Gate.adj s.w.GH) ψ := by
  have h5 : s.w.GQ5 = Gate.adj s.w.GQ1 := rfl
  have h2 : Shor.step2 s.w.env.N s.w.env.data s.w.env.work s.w.env.circuit_workspace =
      (Gate.QFT s.w.env.circuit_workspace.step2Workspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
          (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
          s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;;
        IQFT s.w.env.circuit_workspace.step2Workspace.zExt) := rfl
  rw [h5, h2]
  simp only [Setup.chainG, QSemantics.eval_seq, sf_revGate_invol]

theorem sf_adj_comm_of_comm (X : Gate) (hX : ∀ x : qs.State,
    qs.eval X (qs.eval s.w.GH x) = qs.eval s.w.GH (qs.eval X x)) (y : qs.State) :
    qs.eval X (qs.eval (Gate.adj s.w.GH) y) = qs.eval (Gate.adj s.w.GH) (qs.eval X y) := by
  have hno : s.w.GH.noIdeal = true := Shor.W1.Pieces.H_reg_noIdeal _
  conv_lhs => rw [← Frame.eval_adj_apply (qs := qs) s.w.GH (qs.eval X (qs.eval (Gate.adj s.w.GH) y))]
  rw [← hX, Frame.eval_adj_right_inv (qs := qs) _ hno]

theorem sf_final_comm (z : qs.State) :
    qs.eval (Gate.adj s.w.GH) (qs.eval s.w.LKJ (qs.eval (revGate s.w.env.work.active) z)) =
      qs.eval (revGate s.w.env.work.active) (qs.eval s.w.LKJ (qs.eval (Gate.adj s.w.GH) z)) := by
  have hR : ∀ x : qs.State, qs.eval (revGate s.w.env.work.active) (qs.eval s.w.GH x) =
      qs.eval s.w.GH (qs.eval (revGate s.w.env.work.active) x) := fun x =>
    sf_revGate_comm_Hreg qs _ x
  have hK : ∀ x : qs.State, qs.eval s.w.LKJ (qs.eval s.w.GH x) =
      qs.eval s.w.GH (qs.eval s.w.LKJ x) := fun x => (sf_GH_comm_LKJ s qs x).symm
  rw [sf_adj_comm_of_comm s qs _ hK, sf_adj_comm_of_comm s qs _ hR, sf_revGate_comm_LKJ s qs]

theorem sf_ket_case (b : qs.Basis) (hb : s.w.Valid qs b) :
    qs.eval s.chainG (qs.ket b) =
      qs.eval (revGate s.w.env.work.active) (qs.eval (s.w.WG4 s.sU4) (qs.ket b)) := by
  have hz : RegEncoding.toNat s.w.env.work.active b = 0 := hb.1.1.2.2.1
  rw [sf_chainG_collapse]
  have h1 : qs.eval (revGate s.w.env.work.active) (qs.eval s.w.LKJ (qs.eval s.w.GH (qs.ket b))) =
      qs.eval s.w.GH (qs.eval s.w.LKJ (qs.ket b)) := by
    have hR : ∀ x : qs.State, qs.eval (revGate s.w.env.work.active) (qs.eval s.w.GH x) =
        qs.eval s.w.GH (qs.eval (revGate s.w.env.work.active) x) := fun x =>
      sf_revGate_comm_Hreg qs _ x
    rw [← sf_GH_comm_LKJ s qs, hR, sf_revGate_comm_LKJ s qs, sf_revGate_ket_zero qs _ b hz]
  simp only [Shor.W1.Setup.WG4, QSemantics.eval_seq]
  rw [h1]
  exact sf_final_comm s qs _

theorem winRelabel : s.WinRelabelClaim qs := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx => obtain ⟨b, hb, rfl⟩ := hx; exact sf_ket_case s qs b hb
  | zero => simp
  | add x y _ _ hx hy => rw [Frame.eval_add, Frame.eval_add, Frame.eval_add, hx, hy]
  | smul a x _ hx => rw [Frame.eval_smul, Frame.eval_smul, Frame.eval_smul, hx]

end Shor.VE2.Setup
