/-
Provenance (W1 E-D1, E-D2). Adapted from the structure `WindowSetup` and its sections "Derived layout facts" and
"The table" of `projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Window.lean`
(repository `extensions/shortdlp_submissions`, file commit 638452f, HEAD 6fb11a4; written against ForShor a4628e5).
Changes: the one table word `L : ExtReg` (one qubit wider than the data) is replaced by two unsigned words `L1`,
`L5` of the data width loaded together (`Lj = jointReg L1 L5`, table `Tj = jointTable`); the setup carries the PTP
policy and the lowering policy of the ancilla-free phase triple products. The freshness lemmas (`Fresh`, `fresh_*`)
are new.
-/
import ForShor.Extensions.W1.Pieces
import ForShor.Extensions.W1.PTP

/-!
# W1: the setup of one window (E-D1) and its tables (E-D2)

**W1** is the stepping-stone circuit of this campaign: *windowed ForShor Algorithm 1 on variant (e)'s schedule with
the joint `A1 | A5` lookup* (SCOPE.md correction box, HG7 R4-a). It is **not** IntegerFactorization's variant (e):
it uses ForShor's unary `lookupGate` (no QROAM), ForShor's exact `cmpLtNW` step 4 (no signed/measured U4), exact
QFTs (no gradient QFT or catalyst), the ancilla-free PTP for U1/U5 and a coherent erase.

One window (`Setup`) has Algorithm 1's registers (`env`, `flag`, the step-4 workspace), an address register `A`
holding the window value `v`, two table words `L1`, `L5` (data width, unsigned) loaded by ONE lookup of the joint
table `Tj v = A1 v + 2^n · A5 v` into `Lj = L1 ++ L5`, the lookup ancillas `anc`, the constants `k i` (window
multiplier `K v = ∏_{bit i of v} k i mod N`) and the policies of the two phase triple products.

* `A1 v = (K v + N − 1) mod N` (`T₁`, ForShor's step-1 constant) and `A5 v = step5Constant (K v) N` (`T₂`).
* `LKJ`: the joint lookup `lookupGate A Lj anc Tj`; it is also the coherent erase.
* `cfg v`: ForShor's `ModMulConfig` of block `v` (constant `K v`, control an address qubit set in `v`).
* `Fresh`: the two reserve qubits ForShor's phase products grow into (data reserve slot 1, work reserve slot 0)
  are zero; no piece of the window writes them, and every valid Algorithm 1 input has them zero.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step

namespace Shor.W1

/-- **E-D1. One W1 window.** -/
structure Setup (η : ℝ) where
  env : Algorithm1Env η
  flag : ℕ
  step4 : CmpLtNWWorkspace env.N (env.data.grow 1) env.work env.scratch flag
  A : Reg
  A_pos : 0 < A.width
  L1 : Reg
  L5 : Reg
  L1_width : L1.width = regSize env.data.active
  L5_width : L5.width = regSize env.data.active
  L15 : Shor.Disjoint L1 L5
  anc : Reg
  anc_width : A.width ≤ anc.width + 1
  k : ℕ → ℕ
  k_coprime : ∀ i < A.width, Nat.Coprime (k i) env.N
  layout : ∀ i : Fin A.width, ModMulCoreLayout env.data env.work flag (A.get i)
  A_scratch : ∀ q ∈ A.qubits, q ∉ env.scratch.ownedQubits
  A_L : A.qubits.Disjoint (L1.qubits ++ L5.qubits)
  A_anc : A.qubits.Disjoint anc.qubits
  L_anc : (L1.qubits ++ L5.qubits).Disjoint anc.qubits
  L_data : (L1.qubits ++ L5.qubits).Disjoint env.data.ownedQubits
  L_work : (L1.qubits ++ L5.qubits).Disjoint env.work.ownedQubits
  L_scratch : (L1.qubits ++ L5.qubits).Disjoint env.scratch.ownedQubits
  anc_data : anc.qubits.Disjoint env.data.ownedQubits
  anc_work : anc.qubits.Disjoint env.work.ownedQubits
  anc_scratch : anc.qubits.Disjoint env.scratch.ownedQubits
  flag_L : flag ∉ L1.qubits ++ L5.qubits
  flag_anc : flag ∉ anc.qubits
  /-- The PhaseTripleProduct policy of U1 and U5, and its check. -/
  Pt : PTPPolicy
  Pt_check : Pt.check = true
  /-- The lowering policy of the ancilla-free phase products inside the PTP, and its admissibility. -/
  P : ShorLoweringPolicy
  P_adm : P.Admissible

namespace Setup

variable {η : ℝ} (s : Setup η)

/-- Algorithm 1's qubits for this setup. -/
abbrev own (q : ℕ) : Prop := Own s.env.data s.env.work s.env.scratch s.flag q

/-- The ForShor pieces of this setup with control `c`. -/
abbrev piece (c : ℕ) (G : Gate) : Prop := Piece s.env.data s.env.work s.env.scratch s.flag c G

/-- The joint table word `L1 ++ L5`. -/
def Lj : Reg := Lookup.jointReg s.L1 s.L5 s.L15

theorem Lj_qubits : s.Lj.qubits = s.L1.qubits ++ s.L5.qubits := rfl

theorem L1_sub {q : ℕ} (h : q ∈ s.L1.qubits) : q ∈ s.Lj.qubits := List.mem_append_left _ h
theorem L5_sub {q : ℕ} (h : q ∈ s.L5.qubits) : q ∈ s.Lj.qubits := List.mem_append_right _ h

/-! ### Derived layout facts -/

theorem mem_A_get {q : ℕ} (hq : q ∈ s.A.qubits) : ∃ i : Fin s.A.width, s.A.get i = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  exact ⟨⟨i, hi⟩, rfl⟩

theorem A_get_mem (i : Fin s.A.width) : s.A.get i ∈ s.A.qubits := List.get_mem _ _

theorem A_not_own {q : ℕ} (hq : q ∈ s.A.qubits) : ¬ s.own q := by
  obtain ⟨i, rfl⟩ := s.mem_A_get hq
  obtain ⟨-, -, -, hd, hw, hf⟩ := s.layout i
  rintro (h | h | h | h)
  · exact hd h
  · exact hw h
  · exact s.A_scratch _ (s.A_get_mem i) h
  · exact hf h

theorem anc_not_own {q : ℕ} (hq : q ∈ s.anc.qubits) : ¬ s.own q := by
  rintro (h | h | h | h)
  · exact s.anc_data hq h
  · exact s.anc_work hq h
  · exact s.anc_scratch hq h
  · exact s.flag_anc (h ▸ hq)

theorem L_not_own {q : ℕ} (hq : q ∈ s.Lj.qubits) : ¬ s.own q := by
  rintro (h | h | h | h)
  · exact s.L_data hq h
  · exact s.L_work hq h
  · exact s.L_scratch hq h
  · exact s.flag_L (h ▸ hq)

theorem A_Lj : s.A.qubits.Disjoint s.Lj.qubits := s.A_L

theorem Lj_anc : s.Lj.qubits.Disjoint s.anc.qubits := s.L_anc

theorem ctrl_not_data (i : Fin s.A.width) : s.A.get i ∉ s.env.data.active.qubits :=
  fun h => (s.layout i).2.2.2.1 (List.mem_append_left _ h)

theorem N_pos : 0 < s.env.N := lt_trans zero_lt_one s.env.modulus_gt_one

theorem N_le_two_pow : s.env.N ≤ 2 ^ regSize s.env.data.active := s.env.data_capacity

/-! ### E-D2: the tables -/

/-- The window multiplier: the product of the `k i` at the set address bits. -/
def K (v : ℕ) : ℕ :=
  (∏ i ∈ (Finset.range s.A.width).filter (fun i => v.testBit i), s.k i) % s.env.N

/-- `A1 v`, step 1's table value (`T₁`). -/
def T₁ (v : ℕ) : ℕ := (s.K v + s.env.N - 1) % s.env.N

/-- `A5 v`, step 5's table value, ForShor's `step5Constant` (`T₂`). -/
def T₂ (v : ℕ) : ℕ := step5Constant (s.K v) s.env.N

/-- The joint table `A1 v + 2^n · A5 v`. -/
def Tj (v : ℕ) : ℕ := Lookup.jointTable s.L1.width s.T₁ s.T₂ v

/-- **The joint lookup** (and coherent erase): `Lj ^= Tj(A)`. -/
def LKJ : Gate := Lookup.lookupGate s.A s.Lj s.anc s.Tj

/-- The phase-product workspace of step 1. -/
abbrev ws1 : Gate.PhaseProdWorkspace s.env.data.active s.env.work.active :=
  s.env.circuit_workspace.step1Workspace

/-- The phase-product workspace of step 5. -/
abbrev ws5 : Gate.PhaseProdWorkspace (s.env.data.grow 1).active s.env.work.active :=
  s.env.circuit_workspace.step5Workspace

/-- The angle unit `2/N` (a multiple of `π`). -/
def φ : Angle := 2 / (s.env.N : ℚ)

/-- The ideal window: `idealCtrlModMul (k i)` controlled by address bit `i`, for `i < |A|`. -/
def idealWindow : Gate :=
  Lookup.seqList ((List.range s.A.width).map fun i =>
    Gate.idealCtrlModMul (s.k i) s.env.N s.env.data.active (Lookup.qAt s.A i))

/-- The address bit used as the control of block `v`: the first set bit below `|A|`, or bit `0`. -/
noncomputable def ctrlIdx (v : ℕ) : Fin s.A.width := by
  classical
  exact if h : ∃ i, i < s.A.width ∧ v.testBit i = true then
    ⟨Nat.find h, (Nat.find_spec h).1⟩ else ⟨0, s.A_pos⟩

/-- The control qubit of block `v`. -/
noncomputable def ctrl (v : ℕ) : ℕ := s.A.get (s.ctrlIdx v)

theorem ctrlIdx_pos {v : ℕ} (h : ∃ i, i < s.A.width ∧ v.testBit i = true) :
    v.testBit (s.ctrlIdx v) = true := by
  classical
  unfold ctrlIdx
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (Nat.find_spec h).2

theorem ctrlIdx_neg {v : ℕ} (h : ¬ ∃ i, i < s.A.width ∧ v.testBit i = true) :
    v.testBit (s.ctrlIdx v) = false := by
  have := (s.ctrlIdx v).2
  cases hb : v.testBit (s.ctrlIdx v)
  · rfl
  · exact absurd ⟨_, this, hb⟩ h

theorem K_neg {v : ℕ} (h : ¬ ∃ i, i < s.A.width ∧ v.testBit i = true) : s.K v = 1 := by
  unfold K
  rw [Finset.prod_filter, Finset.prod_eq_one, Nat.one_mod_eq_one.2 (ne_of_gt s.env.modulus_gt_one)]
  intro i hi
  exact ite_eq_right_iff.2 fun hb => absurd ⟨i, Finset.mem_range.1 hi, hb⟩ h

theorem coprime_mod {a N : ℕ} (h : Nat.Coprime a N) : Nat.Coprime (a % N) N := by
  unfold Nat.Coprime at *
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem K_coprime (v : ℕ) : Nat.Coprime (s.K v) s.env.N := by
  unfold K
  refine coprime_mod (Nat.Coprime.prod_left fun i hi => s.k_coprime i ?_)
  exact Finset.mem_range.1 (Finset.mem_filter.1 hi).1

theorem T₁_lt (v : ℕ) : s.T₁ v < s.env.N := Nat.mod_lt _ s.N_pos

theorem T₂_lt (v : ℕ) : s.T₂ v < s.env.N := by
  unfold T₂ step5Constant
  split_ifs
  · exact Nat.mod_lt _ s.N_pos
  · exact s.N_pos

theorem T₁_neg {v : ℕ} (h : ¬ ∃ i, i < s.A.width ∧ v.testBit i = true) : s.T₁ v = 0 := by
  unfold T₁
  rw [s.K_neg h, Nat.add_sub_cancel_left, Nat.mod_self]

theorem step5Constant_one {N : ℕ} (hN : 1 < N) : step5Constant 1 N = 0 := by
  classical
  have h : ∃ cinv : ℕ, cinv < N ∧ (1 * cinv) % N = 1 := ⟨1, hN, by simp [Nat.mod_eq_of_lt hN]⟩
  unfold step5Constant
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hf : Nat.find h = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨hN, by simp [Nat.mod_eq_of_lt hN]⟩, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this
    simp
  rw [hf, Nat.add_sub_cancel_left, Nat.mod_self]

theorem T₂_neg {v : ℕ} (h : ¬ ∃ i, i < s.A.width ∧ v.testBit i = true) : s.T₂ v = 0 := by
  unfold T₂
  rw [s.K_neg h, step5Constant_one s.env.modulus_gt_one]

theorem T₁_lt_pow (v : ℕ) : s.T₁ v < 2 ^ s.L1.width := by
  rw [s.L1_width]; exact lt_of_lt_of_le (s.T₁_lt v) s.N_le_two_pow

theorem T₂_lt_pow (v : ℕ) : s.T₂ v < 2 ^ s.L5.width := by
  rw [s.L5_width]; exact lt_of_lt_of_le (s.T₂_lt v) s.N_le_two_pow

theorem Tj_ASize (v : ℕ) : s.Tj v < ASize s.Lj := by
  rw [Lj, Lookup.ASize_jointReg]
  exact Lookup.jointTable_lt (s.T₁_lt_pow v) (s.T₂_lt_pow v)

theorem Tj_neg {v : ℕ} (h : ¬ ∃ i, i < s.A.width ∧ v.testBit i = true) : s.Tj v = 0 := by
  simp [Tj, Lookup.jointTable, s.T₁_neg h, s.T₂_neg h]

/-- The configuration of block `v`: constant `K v`, control `ctrl v`. -/
noncomputable def cfg (v : ℕ) : ModMulConfig η where
  env := s.env
  c := s.K v
  flag := s.flag
  ctrl := s.ctrl v
  coprime := s.K_coprime v
  layout := s.layout (s.ctrlIdx v)
  step4_workspace := s.step4

/-! ### The phase-triple-product operands -/

theorem data_work_disj : s.env.data.ownedQubits.Disjoint s.env.work.ownedQubits :=
  s.env.circuit_workspace.2.2

theorem dataGrow_owned {q : ℕ} (h : q ∈ (s.env.data.grow 1).active.qubits) :
    q ∈ s.env.data.ownedQubits := by
  simp only [ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, List.mem_append] at h
  rcases h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_of_mem_take h)

theorem data_owned {q : ℕ} (h : q ∈ s.env.data.active.qubits) : q ∈ s.env.data.ownedQubits :=
  List.mem_append_left _ h

theorem work_owned {q : ℕ} (h : q ∈ s.env.work.active.qubits) : q ∈ s.env.work.ownedQubits :=
  List.mem_append_left _ h

/-- U1's operands `(L1, data, work)` are pairwise disjoint. -/
theorem ops1 : PTP.AF.Operands s.L1 s.env.data.active s.env.work.active :=
  ⟨fun _ h1 h2 => s.L_data (s.L1_sub h1) (s.data_owned h2),
    fun _ h1 h2 => s.L_work (s.L1_sub h1) (s.work_owned h2),
    fun _ h1 h2 => s.data_work_disj (s.data_owned h1) (s.work_owned h2)⟩

/-- U5's operands `(data with carry, L5, work)` are pairwise disjoint. -/
theorem ops5 : PTP.AF.Operands (s.env.data.grow 1).active s.L5 s.env.work.active :=
  ⟨fun _ h1 h2 => s.L_data (s.L5_sub h2) (s.dataGrow_owned h1),
    fun _ h1 h2 => s.data_work_disj (s.dataGrow_owned h1) (s.work_owned h2),
    fun _ h1 h2 => s.L_work (s.L5_sub h1) (s.work_owned h2)⟩

/-! ### Freshness of the two sign qubits of ForShor's phase products -/

/-- The two reserve qubits ForShor's step-1 and step-5 phase products grow their operands into: slot 1 of the data
reserve (slot 0 is the carry) and slot 0 of the work reserve. -/
def FreshQ (q : ℕ) : Prop :=
  q ∈ (s.env.data.reserve.qubits.drop 1).take 1 ∨ q ∈ s.env.work.reserve.qubits.take 1

/-- Both sign qubits are zero. -/
def Fresh {Basis : Type*} [RegEncoding Basis] (b : Basis) : Prop :=
  ∀ q, s.FreshQ q → RegEncoding.bit q b = false

theorem ws1_x_newBits : (s.ws1.xExt.newBits 1).qubits = (s.env.data.reserve.qubits.drop 1).take 1 := rfl
theorem ws1_z_newBits : (s.ws1.zExt.newBits 1).qubits = s.env.work.reserve.qubits.take 1 := rfl
theorem ws5_x_newBits : (s.ws5.xExt.newBits 1).qubits = (s.env.data.reserve.qubits.drop 1).take 1 := rfl
theorem ws5_z_newBits : (s.ws5.zExt.newBits 1).qubits = s.env.work.reserve.qubits.take 1 := rfl

theorem flag_not_data : s.flag ∉ s.env.data.ownedQubits := (s.layout ⟨0, s.A_pos⟩).2.1
theorem flag_not_work : s.flag ∉ s.env.work.ownedQubits := (s.layout ⟨0, s.A_pos⟩).2.2.1

theorem data_scratch : s.env.data.ownedQubits.Disjoint s.env.scratch.ownedQubits := by
  have h := s.step4.data_scratch_disjoint
  unfold ExtReg.OwnedDisjoint at h
  rwa [Gate.ExtReg.ownedQubits_grow] at h

/-- No ForShor piece writes a sign qubit, and neither does a lookup (they lie outside `Lj`). -/
theorem freshQ_free {q : ℕ} (hq : s.FreshQ q) :
    ¬ Wr s.env.data s.env.work s.env.scratch s.flag q ∧ q ∉ s.Lj.qubits := by
  have hws : s.env.work.ownedQubits.Disjoint s.env.scratch.ownedQubits :=
    s.step4.work_scratch_disjoint
  have hdr := s.env.data.active_reserve_disjoint
  have hwr := s.env.work.active_reserve_disjoint
  unfold Shor.Disjoint at hdr hwr
  rcases hq with h | h
  · have hd1 : q ∈ s.env.data.reserve.qubits.drop 1 := List.mem_of_mem_take h
    have hr : q ∈ s.env.data.reserve.qubits := List.mem_of_mem_drop hd1
    have hown : q ∈ s.env.data.ownedQubits := List.mem_append_right _ hr
    refine ⟨fun hw => ?_, fun ha => s.L_data ha hown⟩
    rcases hw with hw | hw | hw | hw | hw
    · exact hdr hw hr
    · exact List.disjoint_take_drop s.env.data.reserve.nodup (le_refl 1) hw hd1
    · exact s.data_work_disj hown (List.mem_append_left _ hw)
    · exact s.data_scratch hown (List.mem_append_left _ hw)
    · exact s.flag_not_data (hw ▸ hown)
  · have hr : q ∈ s.env.work.reserve.qubits := List.mem_of_mem_take h
    have hown : q ∈ s.env.work.ownedQubits := List.mem_append_right _ hr
    refine ⟨fun hw => ?_, fun ha => s.L_work ha hown⟩
    rcases hw with hw | hw | hw | hw | hw
    · exact s.data_work_disj (List.mem_append_left _ hw) hown
    · exact s.data_work_disj (List.mem_append_right _ (List.mem_of_mem_take hw)) hown
    · exact hwr hw hr
    · exact hws hown (List.mem_append_left _ hw)
    · exact s.flag_not_work (hw ▸ hown)

theorem bits_zero_of_toNat_zero {Basis : Type*} [RegEncoding Basis] (r : Reg) {b : Basis}
    (h : RegEncoding.toNat r b = 0) : ∀ q ∈ r.qubits, RegEncoding.bit q b = false := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
  rw [Lookup.bit_qAt r b hi, h, Nat.zero_testBit]

theorem mem_take_two_of {l : List ℕ} {q : ℕ} (h : q ∈ (l.drop 1).take 1) : q ∈ l.take 2 := by
  match l, h with
  | [], h => simp at h
  | [_], h => simp at h
  | a :: c :: t, h =>
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.mem_singleton] at h
    simp [h]

/-- Every valid Algorithm 1 input has both sign qubits zero. -/
theorem fresh_of_good {Basis : Type*} [RegEncoding Basis] {b : Basis}
    (hd : s.env.data.FreshFor 2 b) (hw : s.env.work.FreshFor 1 b) : s.Fresh b := by
  intro q hq
  unfold ExtReg.FreshFor FreshZero at hd hw
  rcases hq with h | h
  · exact bits_zero_of_toNat_zero _ hd q (mem_take_two_of h)
  · exact bits_zero_of_toNat_zero _ hw q h

/-- The register a phase product grows into by one fresh qubit reads, signed, the unsigned value of its active
part. -/
theorem extToInt_grow_one {Basis : Type*} [RegEncoding Basis] (e : ExtReg) (hcap : e.CanGrow 1) {b : Basis}
    (h0 : ∀ q ∈ (e.newBits 1).qubits, RegEncoding.bit q b = false) :
    extToInt (e.grow 1) b = ((RegEncoding.toNat e.active b : ℕ) : ℤ) := by
  have hz : RegEncoding.toNat (e.newBits 1) b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < (e.newBits 1).width
    · rw [← Lookup.bit_qAt _ b hi]
      exact h0 _ (Lookup.qAt_mem _ hi)
    · have hlt := RegEncoding.toNat_lt_ASize (e.newBits 1) b
      have hle : 2 ^ (e.newBits 1).width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [ASize, regSize] at hlt
      exact Nat.testBit_eq_false_of_lt (by omega)
  have hw1 : (e.newBits 1).qubits.length = 1 := by
    have : 1 ≤ e.reserve.qubits.length := hcap
    show (e.reserve.qubits.take 1).length = 1
    rw [List.length_take]
    omega
  have hval : ExtReg.toNat (e.grow 1) b = RegEncoding.toNat e.active b := by
    unfold ExtReg.toNat
    simp only [ExtReg.grow]
    rw [RegEncoding.toNat_append, hz, mul_zero, add_zero]
  have hwid : (e.grow 1).width = regSize e.active + 1 := by
    show (e.active.qubits ++ (e.newBits 1).qubits).length = e.active.qubits.length + 1
    rw [List.length_append, hw1]
  have hlt : RegEncoding.toNat e.active b < 2 ^ regSize e.active := by
    simpa [ASize] using RegEncoding.toNat_lt_ASize e.active b
  unfold extToInt
  rw [hval, hwid]
  simp [tcDecodeWidth, hlt]

end Setup

end Shor.W1
