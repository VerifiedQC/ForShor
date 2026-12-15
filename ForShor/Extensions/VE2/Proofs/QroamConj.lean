/-
Provenance (VE-P22 promotion bridge, lane ve2; owner APPROVED 2026-12-14). `sf_runs/VE-P22/run1/lean/Final.lean`:
route B v2 sketch-first run on `wb-frozen-VE2l` at 771a292e9. CHECK 1/1, `sf_qroamConj_holds` kernel-checked, banned [],
axioms [propext, Classical.choice, Quot.sound]. FID and both reference judges found it faithful; the transcript flags
were reviewed (scratch files and its own directories). Claim C1: `Setup.QroamConjClaim` (`†qroam ∘ M ∘ qroam =
LKJ ∘ M ∘ LKJ` on the bank/anc-zero span for a junk-blind middle `M`). Verbatim, except for the reference-name alias in
`Shor.VE2.Reference` (`packages/VE-P22/_judge/Reference.lean`) and the pinned `#guard_msgs` axiom check appended.
-/
import ForShor.Extensions.VE2.QroamConj
import ForShor.Extensions.VE2.Proofs.QROAM
import ForShor.Extensions.W1.Proofs.Readout

open Shor Shor.W1 Shor.W1.Frame Shor.W1.WindowEq

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]

/-- the junk of the QROAM on basis state `b`. -/
noncomputable def sf_J (b : qs.Basis) : ℕ :=
  QROAM.qroamJunk s.Alo.width s.w.Lj.width s.w.Tj
    (RegEncoding.toNat s.Ahi b) (RegEncoding.toNat s.Alo b)

/-- junk-bit qubits S of the junk (a sublist of `junkQ`). -/
noncomputable def sf_S (b : qs.Basis) : List ℕ :=
  ((List.range s.junkQ.length).filter (fun i => (sf_J s qs b / 2 ^ s.w.Lj.width).testBit i)).filterMap
    (fun i => s.junkQ[i]?)

/-- `c = LKJ ket b` as a basis state. -/
noncomputable def sf_c (b : qs.Basis) : qs.Basis :=
  RegEncoding.writeNat s.w.Lj (s.w.Tj (RegEncoding.toNat s.w.A b)) b

/-- projector list pinning A, anc, junkQ, Lj to the bits of `c`. -/
def sf_pairs (c : qs.Basis) : List (ℕ × ℕ) :=
  (s.w.A.qubits ++ s.w.anc.qubits ++ s.junkQ ++ s.w.Lj.qubits).map
    (fun q => (q, if RegEncoding.bit q c then 1 else 0))

/-- Zero-set of the claim. -/
def sf_Z0 (b : qs.Basis) : Prop :=
  RegEncoding.toNat s.bank b = 0 ∧ RegEncoding.toNat s.w.anc b = 0

/-- N1 layout/hypotheses of the ket laws. -/
theorem sf_N1_layout :
    s.bank.qubits = s.w.Lj.qubits ++ s.junkQ
    ∧ s.Ahi.width ≤ s.w.anc.width + 1
    ∧ (∀ v, s.w.Tj v < 2 ^ s.w.Lj.width)
    ∧ s.Alo.qubits.Disjoint s.w.anc.qubits ∧ s.Ahi.qubits.Disjoint s.w.anc.qubits
    ∧ s.Alo.qubits.Disjoint s.bank.qubits ∧ s.Ahi.qubits.Disjoint s.bank.qubits := by
  have hA := s.A_split
  have hAanc := s.w.A_anc
  have hbA := s.bank_A
  have hw : s.w.A.width = s.Alo.width + s.Ahi.width := by
    simp [Reg.width, hA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := s.word0
    simp only [QROAM.word, Reg.take, Reg.drop, Nat.zero_mul, List.drop_zero] at h0
    unfold junkQ Setup.Wd
    rw [← h0]
    exact (List.take_append_drop _ _).symm
  · have := s.w.anc_width; omega
  · intro v
    have := s.w.Tj_ASize v
    simpa [ASize, regSize] using this
  · intro x hx hy; exact hAanc (by rw [hA]; exact List.mem_append_left _ hx) hy
  · intro x hx hy; exact hAanc (by rw [hA]; exact List.mem_append_right _ hx) hy
  · intro x hx hy; exact hbA hy (by rw [hA]; exact List.mem_append_left _ hx)
  · intro x hx hy; exact hbA hy (by rw [hA]; exact List.mem_append_right _ hx)

/-- N1(c): address splitting and zero-iff-bits. -/
theorem sf_N1_toNat (b : qs.Basis) :
    RegEncoding.toNat s.w.A b =
      RegEncoding.toNat s.Ahi b * 2 ^ s.Alo.width + RegEncoding.toNat s.Alo b
    ∧ RegEncoding.toNat s.Alo b < 2 ^ s.Alo.width := by
  have hd : Disjoint s.Alo s.Ahi := s.Alo_Ahi
  have hApp : s.w.A = Reg.append s.Alo s.Ahi hd := by
    cases hA : s.w.A
    simp [Reg.append]
    have := s.A_split
    rw [hA] at this
    exact this
  have := RegEncoding.toNat_append s.Alo s.Ahi hd b
  refine ⟨?_, ?_⟩
  · rw [hApp, this]; simp [ASize, regSize]; ring
  · simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize s.Alo b

theorem sf_N1_zero (R : Reg) (b : qs.Basis) :
    RegEncoding.toNat R b = 0 ↔ ∀ q ∈ R.qubits, RegEncoding.bit q b = false := by
  constructor
  · intro h q hq
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
    have hi' : i.1 < regSize R := i.2
    have := RegEncoding.bit_eq_testBit_toNat R b ⟨i.1, hi'⟩
    have h2 : RegEncoding.bit (R.get ⟨i.1, hi'⟩) b = false :=
      this.trans (by rw [h]; simp)
    rw [← hi]; exact h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < regSize R
    · have := RegEncoding.bit_eq_testBit_toNat R b ⟨i, hi⟩
      have h3 : RegEncoding.bit (R.get ⟨i, hi⟩) b = false := h _ (List.get_mem R.qubits ⟨i, hi⟩)
      have h4 := this.symm.trans h3
      simpa using h4
    · have := RegEncoding.toNat_lt_ASize R b
      simp only [ASize] at this
      have : RegEncoding.toNat R b < 2 ^ i :=
        lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [Nat.testBit_lt_two_pow this]
theorem sf_sum_lt (n W : ℕ) (a : ℕ → ℕ) (h : ∀ j, a j < 2 ^ W) :
    ∑ j ∈ Finset.range n, a j * 2 ^ (j * W) < 2 ^ (n * W) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : a n + 1 ≤ 2 ^ W := h n
    have h2 : 2 ^ ((n + 1) * W) = 2 ^ W * 2 ^ (n * W) := by
      rw [← pow_add]; congr 1; ring
    have h3 : a n * 2 ^ (n * W) + 2 ^ (n * W) ≤ 2 ^ W * 2 ^ (n * W) := by
      nlinarith [Nat.zero_le (2 ^ (n * W))]
    omega

theorem sf_J_lt (b : qs.Basis) : sf_J s qs b < 2 ^ s.bank.width := by
  unfold sf_J QROAM.qroamJunk
  rw [s.bank_width]
  exact sf_sum_lt _ _ _ (fun j => s.w.Tj_ASize _)

theorem sf_S_nodup (b : qs.Basis) : (sf_S s qs b).Nodup := by
  obtain ⟨hl, -⟩ := sf_N1_layout s
  have hnd : s.junkQ.Nodup := by
    have := s.bank.nodup
    rw [hl] at this
    exact (List.nodup_append.1 this).2.1
  unfold sf_S
  apply List.Nodup.filterMap
  · intro a a' x h1 h2
    have e1 : s.junkQ[a]? = some x := h1
    have e2 : s.junkQ[a']? = some x := h2
    have := ((List.Nodup.getElem?_inj ?_ hnd).1 (e1.trans e2.symm))
    · exact this
    · exact (List.getElem?_eq_some_iff.1 e1).1
  · exact (List.nodup_range).filter _

theorem sf_mem_S (b : qs.Basis) (i : ℕ) (hi : i < s.junkQ.length) (q : ℕ) (hq : s.junkQ[i]? = some q) :
    q ∈ sf_S s qs b ↔ (sf_J s qs b / 2 ^ s.w.Lj.width).testBit i = true := by
  obtain ⟨hl, -⟩ := sf_N1_layout s
  have hnd : s.junkQ.Nodup := by
    have := s.bank.nodup
    rw [hl] at this
    exact (List.nodup_append.1 this).2.1
  unfold sf_S
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [List.mem_filter] at ha
    have : a = i := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 hnd).1 (h.trans hq.symm)
    subst this
    simpa using ha.2
  · intro h
    exact ⟨i, by simpa [List.mem_filter, hi] using h, hq⟩

theorem sf_S_sub (b : qs.Basis) : ∀ q ∈ sf_S s qs b, q ∈ s.junkQ := by
  intro q hq
  unfold sf_S at hq
  obtain ⟨i, -, h⟩ := List.mem_filterMap.1 hq
  exact List.mem_of_getElem? h

theorem sf_Lj_zero (b : qs.Basis) (hb : sf_Z0 s qs b) :
    RegEncoding.toNat s.w.Lj b = 0 := by
  obtain ⟨hl, -⟩ := sf_N1_layout s
  have := (sf_N1_zero qs s.bank b).1 hb.1
  rw [sf_N1_zero qs]
  intro q hq
  exact this q (by rw [hl]; exact List.mem_append_left _ hq)

variable [GateSemanticsFacts qs]

theorem sf_N2a (b : qs.Basis) (hb : sf_Z0 s qs b) :
    qs.eval s.qroamG (qs.ket b) = qs.ket (RegEncoding.writeNat s.bank (sf_J s qs b) b) := by
  obtain ⟨-, hw, hT, hAloanc, hAhianc, hAlobank, hAhibank⟩ := sf_N1_layout s
  exact QROAM.sf_qroamKet qs s.Ahi s.Alo s.bank s.w.anc s.Wd s.w.Tj s.Alo_Ahi.symm
    hAhibank hAhianc hAlobank hAloanc s.bank_anc s.bank_width hw hT b hb.1 hb.2

theorem sf_N2b (b : qs.Basis) (hb : sf_Z0 s qs b) :
    qs.eval s.w.LKJ (qs.ket b) = qs.ket (sf_c s qs b) := by
  rw [W1.Setup.LKJ, W1.Lookup.eval_lookupGate_ket _ _ _ _ s.w.A_Lj s.w.A_anc s.w.Lj_anc
    s.w.anc_width (fun a _ => s.w.Tj_ASize a) b hb.2]
  unfold sf_c W1.Lookup.xorWrite
  rw [sf_Lj_zero s qs b hb, Nat.zero_xor]

omit [GateSemanticsFacts qs] in
theorem sf_flip (b : qs.Basis) (hb : sf_Z0 s qs b) :
    flipList (sf_S s qs b) (sf_c s qs b) = RegEncoding.writeNat s.bank (sf_J s qs b) b := by
  obtain ⟨hl, -⟩ := sf_N1_layout s
  have hnd := s.bank.nodup
  rw [hl] at hnd
  obtain ⟨hndL, hndJ, hdisj⟩ := List.nodup_append.1 hnd
  have hzb : ∀ q ∈ s.bank.qubits, RegEncoding.bit q b = false :=
    (sf_N1_zero qs s.bank b).1 hb.1
  apply RegEncoding.basis_ext
  intro q
  rw [flipList_bit _ (sf_S_nodup s qs b)]
  unfold sf_c
  by_cases hqb : q ∈ s.bank.qubits
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hqb
    have hwr : RegEncoding.bit s.bank.qubits[idx] (RegEncoding.writeNat s.bank (sf_J s qs b) b)
        = (sf_J s qs b).testBit idx := by
      have := RegEncoding.bit_eq_testBit_toNat s.bank
        (RegEncoding.writeNat s.bank (sf_J s qs b) b) ⟨idx, hidx⟩
      rw [RegEncoding.toNat_writeNat_of_lt _ _ _
        (by simpa [ASize, regSize] using sf_J_lt s qs b)] at this
      exact this
    rw [hwr]
    have hq? : s.bank.qubits[idx]? = some s.bank.qubits[idx] := List.getElem?_eq_getElem hidx
    have hq2 : (s.w.Lj.qubits ++ s.junkQ)[idx]? = some s.bank.qubits[idx] := by rw [← hl]; exact hq?
    by_cases hidxW : idx < s.w.Lj.width
    · have hL : s.w.Lj.qubits[idx]? = some s.bank.qubits[idx] := by
        rw [List.getElem?_append_left hidxW] at hq2; exact hq2
      have hmemL : s.bank.qubits[idx] ∈ s.w.Lj.qubits := List.mem_of_getElem? hL
      have hnS : s.bank.qubits[idx] ∉ sf_S s qs b := fun h =>
        hdisj _ hmemL _ (sf_S_sub s qs b _ h) rfl
      rw [ite_eq_right hnS]
      have h1 := RegEncoding.bit_eq_testBit_toNat s.w.Lj
        (RegEncoding.writeNat s.w.Lj (s.w.Tj (RegEncoding.toNat s.w.A b)) b) ⟨idx, hidxW⟩
      rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (s.w.Tj_ASize _)] at h1
      have h2 : s.w.Lj.get ⟨idx, hidxW⟩ = s.bank.qubits[idx] := by
        have := (List.getElem?_eq_some_iff.1 hL).2
        simpa [Reg.get] using this
      have h3 : RegEncoding.bit s.bank.qubits[idx] (RegEncoding.writeNat s.w.Lj (s.w.Tj (RegEncoding.toNat s.w.A b)) b) = (s.w.Tj (RegEncoding.toNat s.w.A b)).testBit idx := by
        rw [← h2]; exact h1
      rw [h3]
      obtain ⟨hs1, hs2⟩ := sf_N1_toNat s qs b
      have hw0 := QROAM.sf_qroamWord0 s.Alo.width s.w.Lj.width s.w.Tj
        (RegEncoding.toNat s.Ahi b) (RegEncoding.toNat s.Alo b) hs2 (fun a => s.w.Tj_ASize a)
      rw [← hs1] at hw0
      have : (sf_J s qs b).testBit idx = ((sf_J s qs b) % 2 ^ s.w.Lj.width).testBit idx := by
        rw [Nat.testBit_mod_two_pow]; simp [hidxW]
      rw [this]
      unfold sf_J
      rw [hw0]
    · have hidx2 : idx - s.w.Lj.width < s.junkQ.length := by
        have : s.bank.qubits.length = s.w.Lj.qubits.length + s.junkQ.length := by
          rw [hl]; simp
        have : s.w.Lj.width = s.w.Lj.qubits.length := rfl
        omega
      have hJq : s.junkQ[idx - s.w.Lj.width]? = some s.bank.qubits[idx] := by
        rw [List.getElem?_append_right (by simpa [Reg.width] using hidxW)] at hq2
        simpa [Reg.width] using hq2
      have hnL : s.bank.qubits[idx] ∉ s.w.Lj.qubits := fun h =>
        hdisj _ h _ (List.mem_of_getElem? hJq) rfl
      rw [RegEncoding.bit_writeNat_out _ _ _ _ hnL, hzb _ (List.getElem_mem hidx)]
      have hm := sf_mem_S s qs b _ hidx2 _ hJq
      have : (sf_J s qs b).testBit idx
          = ((sf_J s qs b) / 2 ^ s.w.Lj.width).testBit (idx - s.w.Lj.width) := by
        rw [Nat.testBit_div_two_pow]
        congr 1; omega
      rw [this]
      by_cases ht : (sf_J s qs b / 2 ^ s.w.Lj.width).testBit (idx - s.w.Lj.width) = true
      · have := hm.2 ht
        simp [this, ht]
      · have : s.bank.qubits[idx] ∉ sf_S s qs b := fun h => ht (hm.1 h)
        simp only [Bool.not_eq_true] at ht
        simp [this, ht]
  · have hnL : q ∉ s.w.Lj.qubits := fun h => hqb (by rw [hl]; exact List.mem_append_left _ h)
    have hnS : q ∉ sf_S s qs b := fun h => hqb (by rw [hl]; exact List.mem_append_right _ (sf_S_sub s qs b _ h))
    rw [ite_eq_right hnS, RegEncoding.bit_writeNat_out _ _ _ _ hnL, RegEncoding.bit_writeNat_out _ _ _ _ hqb]

theorem sf_N2c (b : qs.Basis) (hb : sf_Z0 s qs b) :
    qs.eval (Gate.xs (sf_S s qs b)) (qs.ket (sf_c s qs b)) =
      qs.ket (RegEncoding.writeNat s.bank (sf_J s qs b) b) := by
  rw [← sf_flip s qs b hb, xs_eq_seqList, flipList_eq_listB]
  exact Lookup.eval_seqList_ket (S := []) (fun g hg => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    simp [Lookup.Avoids]) _

variable [MeasureClass qs]

theorem sf_N3_proj (M : qs.State →ₗ[ℂ] qs.State)
    (hOff : MapActsOff qs M (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits))
    (hDiag : ∀ q ∈ s.w.Lj.qubits, ∀ (o : ℕ) (φ : qs.State),
      MeasureClass.measProj (qubitReg q) o (M φ) = M (MeasureClass.measProj (qubitReg q) o φ))
    (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ∈ s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits ++ s.w.Lj.qubits) (φ : qs.State) :
    projL l (M φ) = M (projL l φ) := by
  induction l generalizing φ with
  | nil => simp [projL]
  | cons p l ih =>
    simp only [projL, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [ih (fun p' hp' => hl p' (List.mem_cons_of_mem _ hp'))]
    have hp := hl p (by simp)
    rcases List.mem_append.1 hp with h | h
    · exact (hOff p.1 h _).1 p.2
    · exact hDiag p.1 h p.2 _

/-- N3(ii): M commutes with X-lists on junkQ. -/
theorem sf_N3_xs (M : qs.State →ₗ[ℂ] qs.State)
    (hOff : MapActsOff qs M (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits))
    (S : List ℕ) (hS : ∀ q ∈ S, q ∈ s.junkQ) (φ : qs.State) :
    qs.eval (Gate.xs S) (M φ) = M (qs.eval (Gate.xs S) φ) := by
  induction S generalizing φ with
  | nil => simp only [Gate.xs, GateSemanticsCore.eval_id]
  | cons q l ih =>
    simp only [Gate.xs, GateSemanticsCore.eval_seq]
    have h1 := (hOff q (by simp [hS q (by simp)]) φ).2.1
    have h2 := ih (fun p hp => hS p (List.mem_cons_of_mem _ hp)) (qs.eval (Gate.X q) φ)
    exact (congrArg (fun x => qs.eval (Gate.xs l) x) h1).trans h2

omit [GateSemanticsFacts qs] in
theorem sf_projL_ket (l : List (ℕ × ℕ)) (b : qs.Basis) :
    projL l (qs.ket b) =
      if ∀ p ∈ l, (if RegEncoding.bit p.1 b then 1 else 0) = p.2 then qs.ket b else 0 := by
  induction l with
  | nil => simp [projL]
  | cons p l ih =>
    simp only [projL, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ih,
      List.forall_mem_cons]
    by_cases h : ∀ p' ∈ l, (if RegEncoding.bit p'.1 b then 1 else 0) = p'.2
    · rw [ite_eq_left h, Readout.measProj_qubitReg_ket]
      by_cases hp : (if RegEncoding.bit p.1 b then 1 else 0) = p.2
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, h⟩]
      · rw [ite_eq_right hp, ite_eq_right (fun hh => hp hh.1)]
    · rw [ite_eq_right h, map_zero, ite_eq_right (fun hh => h hh.2)]

/-- N4: `M (ket c)` lies in the range of the projector `E`. -/
theorem sf_N4 (M : qs.State →ₗ[ℂ] qs.State)
    (hOff : MapActsOff qs M (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits))
    (hDiag : ∀ q ∈ s.w.Lj.qubits, ∀ (o : ℕ) (φ : qs.State),
      MeasureClass.measProj (qubitReg q) o (M φ) = M (MeasureClass.measProj (qubitReg q) o φ))
    (b : qs.Basis) (_hb : sf_Z0 s qs b) :
    projL (sf_pairs s qs (sf_c s qs b)) (M (qs.ket (sf_c s qs b))) = M (qs.ket (sf_c s qs b)) := by
  rw [sf_N3_proj s qs M hOff hDiag _ ?_]
  · congr 1
    rw [sf_projL_ket, ite_eq_left]
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    rfl
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [List.mem_append] at hq ⊢; tauto

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem sf_toNat_congr (R : Reg) {b1 b2 : qs.Basis}
    (h : ∀ q ∈ R.qubits, RegEncoding.bit q b1 = RegEncoding.bit q b2) :
    RegEncoding.toNat R b1 = RegEncoding.toNat R b2 :=
  Lookup.toNat_eq_of_bits R (fun _ hi => h _ (Lookup.qAt_mem R hi))

noncomputable def sf_gL (U : Gate) : qs.State →ₗ[ℂ] qs.State where
  toFun := qs.eval U
  map_add' := GateSemanticsCore.eval_add U
  map_smul' := GateSemanticsCore.eval_smul U

omit [MeasureClass qs] in
theorem sf_N5_ket (b : qs.Basis) (hb : sf_Z0 s qs b) (b' : qs.Basis)
    (hE : ∀ p ∈ sf_pairs s qs (sf_c s qs b), (if RegEncoding.bit p.1 b' then 1 else 0) = p.2) :
    qs.eval (Gate.xs (sf_S s qs b)) (qs.ket b') =
      qs.eval s.qroamG (qs.eval s.w.LKJ (qs.ket b')) := by
  obtain ⟨hbank, -⟩ := sf_N1_layout s
  have hbit : ∀ q ∈ s.w.A.qubits ++ s.w.anc.qubits ++ s.junkQ ++ s.w.Lj.qubits,
      RegEncoding.bit q b' = RegEncoding.bit q (sf_c s qs b) := by
    intro q hq
    have := hE (q, if RegEncoding.bit q (sf_c s qs b) then 1 else 0)
      (List.mem_map.2 ⟨q, hq, rfl⟩)
    simp only at this
    cases h1 : RegEncoding.bit q b' <;> cases h2 : RegEncoding.bit q (sf_c s qs b) <;>
      simp_all
  have hbitA : ∀ q ∈ s.w.A.qubits, RegEncoding.bit q b' = RegEncoding.bit q (sf_c s qs b) :=
    fun q hq => hbit q (by simp [hq])
  have hbitanc : ∀ q ∈ s.w.anc.qubits, RegEncoding.bit q b' = RegEncoding.bit q (sf_c s qs b) :=
    fun q hq => hbit q (by simp [hq])
  have hbitJ : ∀ q ∈ s.junkQ, RegEncoding.bit q b' = RegEncoding.bit q (sf_c s qs b) :=
    fun q hq => hbit q (by simp [hq])
  have hbitL : ∀ q ∈ s.w.Lj.qubits, RegEncoding.bit q b' = RegEncoding.bit q (sf_c s qs b) :=
    fun q hq => hbit q (by simp [hq])
  have hdisjLJ : ∀ q ∈ s.junkQ, q ∉ s.w.Lj.qubits := by
    intro q hq hq'
    have := s.bank.nodup
    rw [hbank] at this
    exact (List.nodup_append.1 this).2.2 q hq' q hq rfl
  have hc_out : ∀ q ∉ s.w.Lj.qubits, RegEncoding.bit q (sf_c s qs b) = RegEncoding.bit q b :=
    fun q hq => RegEncoding.bit_writeNat_out _ _ _ _ hq
  have hpos : ∀ R : Reg, 0 < ASize R := fun R => by unfold ASize; positivity
  set v := RegEncoding.toNat s.w.A b with hv
  -- toNat on registers inside A
  have hRc : ∀ R : Reg, (∀ q ∈ R.qubits, q ∈ s.w.A.qubits) →
      RegEncoding.toNat R b' = RegEncoding.toNat R b := by
    intro R hR
    rw [sf_toNat_congr qs R (fun q hq => hbitA q (hR q hq))]
    exact Lookup.toNat_writeNat_disjoint (fun q h1 h2 => s.w.A_Lj (hR q h1) h2) _ b
  have hvb' : RegEncoding.toNat s.w.A b' = v := hRc _ (fun q hq => hq)
  have hLjb' : RegEncoding.toNat s.w.Lj b' = s.w.Tj v := by
    rw [sf_toNat_congr qs _ hbitL]
    exact RegEncoding.toNat_writeNat_of_lt _ _ _ (s.w.Tj_ASize v)
  have hancb' : RegEncoding.toNat s.w.anc b' = 0 := by
    rw [sf_N1_zero qs]
    intro q hq
    rw [hbitanc q hq, hc_out q (fun h => s.w.Lj_anc h hq)]
    exact (sf_N1_zero qs _ b).1 hb.2 q hq
  set b'' := RegEncoding.writeNat s.w.Lj 0 b' with hb''
  have hb''_out : ∀ q ∉ s.w.Lj.qubits, RegEncoding.bit q b'' = RegEncoding.bit q b' :=
    fun q hq => RegEncoding.bit_writeNat_out _ _ _ _ hq
  have hb''_nat : ∀ R : Reg, R.qubits.Disjoint s.w.Lj.qubits →
      RegEncoding.toNat R b'' = RegEncoding.toNat R b' :=
    fun R h => Lookup.toNat_writeNat_disjoint h _ b'
  have hRA : ∀ R : Reg, (∀ q ∈ R.qubits, q ∈ s.w.A.qubits) →
      RegEncoding.toNat R b'' = RegEncoding.toNat R b := fun R hR => by
    rw [hb''_nat R (fun q h1 h2 => s.w.A_Lj (hR q h1) h2)]; exact hRc R hR
  have hZ : sf_Z0 s qs b'' := by
    refine ⟨?_, ?_⟩
    · rw [sf_N1_zero qs]
      intro q hq
      rw [hbank] at hq
      rcases List.mem_append.1 hq with hq | hq
      · have : RegEncoding.toNat s.w.Lj b'' = 0 :=
          RegEncoding.toNat_writeNat_of_lt _ _ _ (hpos _)
        exact (sf_N1_zero qs _ b'').1 this q hq
      · rw [hb''_out q (hdisjLJ q hq), hbitJ q hq, hc_out q (hdisjLJ q hq)]
        exact (sf_N1_zero qs _ b).1 hb.1 q (by rw [hbank]; exact List.mem_append_right _ hq)
    · rw [hb''_nat _ (fun q h1 h2 => s.w.Lj_anc h2 h1), hancb']
  have hc'' : sf_c s qs b'' = b' := by
    apply RegEncoding.basis_ext
    intro q
    unfold sf_c
    by_cases hq : q ∈ s.w.Lj.qubits
    · have hAv : RegEncoding.toNat s.w.A b'' = v := hRA _ (fun q hq => hq)
      rw [hAv, RegEncoding.bit_writeNat_in _ _ _ b _ hq]
      exact (hbitL q hq).symm
    · rw [RegEncoding.bit_writeNat_out _ _ _ _ hq, hb''_out q hq]
  have hJ : sf_J s qs b'' = sf_J s qs b := by
    unfold sf_J
    rw [hRA s.Ahi (fun q hq => by rw [s.A_split]; exact List.mem_append_right _ hq),
      hRA s.Alo (fun q hq => by rw [s.A_split]; exact List.mem_append_left _ hq)]
  have hS : sf_S s qs b'' = sf_S s qs b := by
    unfold sf_S; rw [hJ]
  have hL : qs.eval s.w.LKJ (qs.ket b') = qs.ket b'' := by
    rw [W1.Setup.LKJ, Lookup.eval_lookupGate_ket _ _ _ _ s.w.A_Lj s.w.A_anc s.w.Lj_anc
      s.w.anc_width (fun a _ => s.w.Tj_ASize a) b' hancb']
    congr 1
    unfold Lookup.xorWrite
    rw [hvb', hLjb', Nat.xor_self]
  have h2c := sf_N2c s qs b'' hZ
  rw [hc'', hS] at h2c
  rw [h2c, hL, sf_N2a s qs b'' hZ]

/-- N5: core identity on the range of `E`. -/
theorem sf_N5 (b : qs.Basis) (hb : sf_Z0 s qs b) (φ : qs.State)
    (hφ : projL (sf_pairs s qs (sf_c s qs b)) φ = φ) :
    qs.eval (Gate.adj s.qroamG) (qs.eval (Gate.xs (sf_S s qs b)) φ) = qs.eval s.w.LKJ φ := by
  have hext := Frame.linearMap_ext_ket
    (f := sf_gL qs (Gate.xs (sf_S s qs b)) ∘ₗ projL (sf_pairs s qs (sf_c s qs b)))
    (g := sf_gL qs s.qroamG ∘ₗ sf_gL qs s.w.LKJ ∘ₗ projL (sf_pairs s qs (sf_c s qs b)))
    (fun b' => by
      simp only [LinearMap.comp_apply, sf_gL]
      rw [sf_projL_ket]
      split_ifs with h
      · exact sf_N5_ket s qs b hb b' h
      · have z : ∀ U : Gate, qs.eval U (0 : qs.State) = 0 := fun U => (sf_gL qs U).map_zero
        simp [z])
  have := congrArg (fun F => F φ) hext
  simp only [LinearMap.comp_apply, hφ] at this
  change qs.eval _ φ = qs.eval _ (qs.eval _ φ) at this
  rw [this]
  exact GateSemanticsCore.eval_adj_apply (qs := qs) _ _

/-- N6: assembly on kets. -/
theorem sf_N6_ket (M : qs.State →ₗ[ℂ] qs.State)
    (hOff : MapActsOff qs M (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits))
    (hDiag : ∀ q ∈ s.w.Lj.qubits, ∀ (o : ℕ) (φ : qs.State),
      MeasureClass.measProj (qubitReg q) o (M φ) = M (MeasureClass.measProj (qubitReg q) o φ))
    (b : qs.Basis) (hb : sf_Z0 s qs b) :
    qs.eval (Gate.adj s.qroamG) (M (qs.eval s.qroamG (qs.ket b))) =
      qs.eval s.w.LKJ (M (qs.eval s.w.LKJ (qs.ket b))) := by
  have hS : ∀ q ∈ sf_S s qs b, q ∈ s.junkQ := by
    intro q hq
    unfold sf_S at hq
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hq
    exact List.mem_of_getElem? hi |> fun h => by simpa using h
  rw [sf_N2a s qs b hb, ← sf_N2c s qs b hb, sf_N2b s qs b hb,
    ← sf_N3_xs s qs M hOff _ hS]
  exact sf_N5 s qs b hb _ (sf_N4 s qs M hOff hDiag b hb)

end Shor.VE2.Setup

open Shor.VE2 in
theorem sf_qroamConj_holds (η : ℝ) (s : Shor.VE2.Setup η) (qs : QSemantics)
    [RegEncoding qs.Basis] [GateSemanticsFacts qs] [MeasureClass qs] : s.QroamConjClaim qs := by
  intro M hOff hDiag ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, h1, h2, rfl⟩ := hx
    exact Setup.sf_N6_ket s qs M hOff hDiag b ⟨h1, h2⟩
  | zero =>
    have z : ∀ U : Gate, qs.eval U (0 : qs.State) = 0 := fun U => (Setup.sf_gL qs U).map_zero
    simp [z]
  | add x y _ _ hx hy =>
    simp only [GateSemanticsCore.eval_add, map_add, hx, hy]
  | smul a x _ hx =>
    simp only [GateSemanticsCore.eval_smul, map_smul, hx]

namespace Shor.VE2.Reference

open Shor Shor.W1 Shor.VE2

/-- Reference-name alias (`packages/VE-P22/_judge/Reference.lean`). -/
theorem ve_p22_main {η : ℝ} (s : VE2.Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [MeasureClass qs] : s.QroamConjClaim qs :=
  sf_qroamConj_holds η s qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p22_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p22_main
