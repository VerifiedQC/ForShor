/-
Provenance (W1 E-D5 chain, task T8). Port of items 1, 2 and 4 of
`projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Chain.lean` (repository
`extensions/shortdlp_submissions`, file commit 3e8698c, HEAD 6fb11a4; written against ForShor a4628e5).
HG7 R5: QW's `Chain.lean` imports the padded-PTP `Lowered.lean`; its item 3 (`W_Cl`, `Wlow_eq_Cl`, `LowOK`,
`chainLow`, `lowered_chain_eq`, `lowered_chain_bound`, `lowered_chain_modExp_bound`) depends on it and is NOT
ported. Nothing here imports QW's `Lowered.lean`, `LoweredAlg1*.lean` or `BalancedCopy.lean`.
Changes: `WindowSetup` → `Setup`; the table word `L` → the joint word `Lj`; `W_norm` from `PTP.ptpU_norm`;
`ChainBase` carries the two words and the two policies. Items 2 and 4 are verbatim up to names.
-/
import ForShor.Extensions.W1.Window

/-!
# W1: the chain of windows (E-D5) and its bound (T8)

* `W_norm`: the W1 window is an isometry.
* `ideal_valid`: the ideal window keeps the valid span.
* `ChainBase`, `Win`, `ChainSetup`: the windows share Algorithm 1's registers, the joint word, the lookup
  ancillas and the policies; each has its own address register and constants.
* `chain_bound`: `‖Wchain ψ − eval Ichain ψ‖ ≤ M · stepErr 1600 η · ‖ψ‖` on the valid span.
* `ideal_chain_eq`: windows whose address qubits concatenate to `x`, with `k_j i = a^(2^(start_j+i)) mod N`
  (`ConstsFrom a 0`), have ideal chain `modExpIdeal' qs a N x data` (ForShor's exact modular exponentiation);
  `chain_modExp_bound` combines the two.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup

namespace Shor.W1.Chain

/-! ## Item 1: isometry and validity -/

section Iso

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

omit [LowerGateClass qs] in
/-- `eval` of every gate (including `idealCtrlModMul`, hence `idealWindow`) is an isometry. -/
theorem eval_norm (G : Gate) (ψ : qs.State) : ‖qs.eval G ψ‖ = ‖ψ‖ :=
  eval_norm_preserved qs G ψ

theorem U1_norm {η : ℝ} (s : Setup η) (ψ : qs.State) : ‖s.U1 qs ψ‖ = ‖ψ‖ :=
  PTP.ptpU_norm qs s.Pt_check s.P_adm _ s.ops1 ψ

theorem U5_norm {η : ℝ} (s : Setup η) (ψ : qs.State) : ‖s.U5 qs ψ‖ = ‖ψ‖ :=
  PTP.ptpU_norm qs s.Pt_check s.P_adm _ s.ops5 ψ

/-- **The W1 window is an isometry.** -/
theorem W_norm {η : ℝ} (s : Setup η) (ψ : qs.State) : ‖s.W qs ψ‖ = ‖ψ‖ := by
  rw [W_apply]
  simp only [eval_norm, U1_norm, U5_norm]

end Iso

section Valid

variable {η : ℝ} (s : Setup η)

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- The valid kets of the chain: valid for Algorithm 1, `Lj = 0`, lookup ancillas zero and every qubit of `Z`
zero. -/
def ValidZ (Z : List ℕ) (b : qs.Basis) : Prop :=
  GoodAlgorithm1BasisInput qs s.env.N s.env.data s.env.work s.env.scratch s.flag b ∧
    RegEncoding.toNat s.Lj b = 0 ∧ RegEncoding.toNat s.anc b = 0 ∧
    ∀ q ∈ Z, RegEncoding.bit q b = false

variable {qs}

/-- Writing the data register leaves every register outside Algorithm 1's data qubits. -/
theorem toNat_write_data {r : Reg} (hr : ∀ q ∈ r.qubits, q ∉ s.env.data.ownedQubits) (y : ℕ)
    (b : qs.Basis) :
    RegEncoding.toNat r (RegEncoding.writeNat s.env.data.active y b) = RegEncoding.toNat r b :=
  Lookup.toNat_writeNat_disjoint (fun q hq hd => hr q hq (List.mem_append_left _ hd)) y b

/-- A data value below `N` written into a valid ket gives a valid ket. -/
theorem validZ_writeNat {Z : List ℕ} (hZ : ∀ q ∈ Z, q ∉ s.env.data.active.qubits) {y : ℕ}
    (hy : y < s.env.N) {b : qs.Basis} (hb : ValidZ s qs Z b) :
    ValidZ s qs Z (RegEncoding.writeNat s.env.data.active y b) := by
  obtain ⟨⟨⟨hx, hdf, hw, hwf, hf⟩, hs, hsf⟩, hL, ha, hz⟩ := hb
  have hdw : s.env.data.ownedQubits.Disjoint s.env.work.ownedQubits :=
    s.env.circuit_workspace.2.2
  have hdr := s.env.data.active_reserve_disjoint
  unfold Shor.Disjoint at hdr
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (s.data_lt_ASize hy)]; exact hy
  · unfold ExtReg.FreshFor FreshZero at hdf ⊢
    rw [Lookup.toNat_writeNat_disjoint (fun q hq hd => hdr hd (List.mem_of_mem_take hq))]
    exact hdf
  · rw [toNat_write_data s (fun q hq ho => hdw ho (List.mem_append_left _ hq))]; exact hw
  · unfold ExtReg.FreshFor FreshZero at hwf ⊢
    rw [toNat_write_data s (fun q hq ho =>
      hdw ho (List.mem_append_right _ (List.mem_of_mem_take hq)))]
    exact hwf
  · rw [toNat_write_data s (fun q hq ho => s.flag_not_data (by
      simp [qubitReg, Reg.singleton] at hq; exact hq ▸ ho))]
    exact hf
  · rw [toNat_write_data s (fun q hq ho => s.data_scratch ho (List.mem_append_left _ hq))]; exact hs
  · unfold ExtReg.FreshFor FreshZero at hsf ⊢
    rw [toNat_write_data s (fun q hq ho =>
      s.data_scratch ho (List.mem_append_right _ (List.mem_of_mem_take hq)))]
    exact hsf
  · rw [toNat_write_data s (fun q hq ho => s.L_data hq ho)]; exact hL
  · rw [toNat_write_data s (fun q hq ho => s.anc_data hq ho)]; exact ha
  · intro q hq
    rw [RegEncoding.bit_writeNat_out _ _ _ _ (hZ q hq)]
    exact hz q hq

variable [GateSemanticsFacts qs]

/-- **The ideal window keeps the valid kets (ket form).** -/
theorem ideal_valid_ket {Z : List ℕ} (hZ : ∀ q ∈ Z, q ∉ s.env.data.active.qubits) {b : qs.Basis}
    (hb : ValidZ s qs Z b) :
    ∃ b', ValidZ s qs Z b' ∧ qs.eval s.idealWindow (qs.ket b) = qs.ket b' := by
  rw [idealWindow, s.ideal_prefix b hb.1.1.1 _ le_rfl]
  exact ⟨_, validZ_writeNat s hZ (Nat.mod_lt _ s.N_pos) hb, rfl⟩

/-- **The ideal window keeps the valid span.** -/
theorem ideal_valid {Z : List ℕ} (hZ : ∀ q ∈ Z, q ∉ s.env.data.active.qubits) {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, ValidZ s qs Z b ∧ φ = qs.ket b}) :
    qs.eval s.idealWindow ψ ∈ Submodule.span ℂ {φ | ∃ b, ValidZ s qs Z b ∧ φ = qs.ket b} := by
  refine mem_span_of_cc (cc_map (evalL s.idealWindow) (fun b hb => ?_) (cc_of_mem_span hψ))
  obtain ⟨b', hb', he⟩ := ideal_valid_ket s hZ hb
  rw [evalL_apply, he]
  exact CleanClosure.ket b' hb'

end Valid

/-! ## Item 2: the chain -/

/-- The shared part of a chain of W1 windows. -/
structure ChainBase (η : ℝ) where
  env : Algorithm1Env η
  flag : ℕ
  step4 : CmpLtNWWorkspace env.N (env.data.grow 1) env.work env.scratch flag
  L1 : Reg
  L5 : Reg
  L1_width : L1.width = regSize env.data.active
  L5_width : L5.width = regSize env.data.active
  L15 : Shor.Disjoint L1 L5
  anc : Reg
  L_anc : (L1.qubits ++ L5.qubits).Disjoint anc.qubits
  L_data : (L1.qubits ++ L5.qubits).Disjoint env.data.ownedQubits
  L_work : (L1.qubits ++ L5.qubits).Disjoint env.work.ownedQubits
  L_scratch : (L1.qubits ++ L5.qubits).Disjoint env.scratch.ownedQubits
  anc_data : anc.qubits.Disjoint env.data.ownedQubits
  anc_work : anc.qubits.Disjoint env.work.ownedQubits
  anc_scratch : anc.qubits.Disjoint env.scratch.ownedQubits
  flag_L : flag ∉ L1.qubits ++ L5.qubits
  flag_anc : flag ∉ anc.qubits
  Pt : PTPPolicy
  Pt_check : Pt.check = true
  P : ShorLoweringPolicy
  P_adm : P.Admissible

/-- One window of a chain over `B`: its own address register and constants. -/
structure Win {η : ℝ} (B : ChainBase η) where
  A : Reg
  A_pos : 0 < A.width
  anc_width : A.width ≤ B.anc.width + 1
  k : ℕ → ℕ
  k_coprime : ∀ i < A.width, Nat.Coprime (k i) B.env.N
  layout : ∀ i : Fin A.width, ModMulCoreLayout B.env.data B.env.work B.flag (A.get i)
  A_scratch : ∀ q ∈ A.qubits, q ∉ B.env.scratch.ownedQubits
  A_L : A.qubits.Disjoint (B.L1.qubits ++ B.L5.qubits)
  A_anc : A.qubits.Disjoint B.anc.qubits

/-- The `Setup` of one window. -/
def Win.setup {η : ℝ} {B : ChainBase η} (w : Win B) : Setup η where
  env := B.env
  flag := B.flag
  step4 := B.step4
  A := w.A
  A_pos := w.A_pos
  L1 := B.L1
  L5 := B.L5
  L1_width := B.L1_width
  L5_width := B.L5_width
  L15 := B.L15
  anc := B.anc
  anc_width := w.anc_width
  k := w.k
  k_coprime := w.k_coprime
  layout := w.layout
  A_scratch := w.A_scratch
  A_L := w.A_L
  A_anc := w.A_anc
  L_anc := B.L_anc
  L_data := B.L_data
  L_work := B.L_work
  L_scratch := B.L_scratch
  anc_data := B.anc_data
  anc_work := B.anc_work
  anc_scratch := B.anc_scratch
  flag_L := B.flag_L
  flag_anc := B.flag_anc
  Pt := B.Pt
  Pt_check := B.Pt_check
  P := B.P
  P_adm := B.P_adm

/-- A chain of W1 windows, applied in list order. -/
structure ChainSetup (η : ℝ) where
  base : ChainBase η
  windows : List (Win base)

namespace ChainSetup

variable {η : ℝ} (c : ChainSetup η)

/-- The number of windows. -/
abbrev M : ℕ := c.windows.length

/-- Window `j` as a `Setup`. -/
def window (j : Fin c.windows.length) : Setup η := (c.windows.get j).setup

end ChainSetup

namespace ChainBase

variable {η : ℝ} (B : ChainBase η)

/-- The joint word of the chain. -/
def Lj : Reg := Lookup.jointReg B.L1 B.L5 B.L15

/-- The valid kets of the chain (`Z` zero in addition). -/
def Valid (qs : QSemantics) [RegEncoding qs.Basis] (Z : List ℕ) (b : qs.Basis) : Prop :=
  GoodAlgorithm1BasisInput qs B.env.N B.env.data B.env.work B.env.scratch B.flag b ∧
    RegEncoding.toNat B.Lj b = 0 ∧ RegEncoding.toNat B.anc b = 0 ∧
    ∀ q ∈ Z, RegEncoding.bit q b = false

/-- The span of the valid kets. -/
def ValidSpan (qs : QSemantics) [RegEncoding qs.Basis] (Z : List ℕ) : Submodule ℂ qs.State :=
  Submodule.span ℂ {φ | ∃ b, B.Valid qs Z b ∧ φ = qs.ket b}

end ChainBase

section Chain

variable {η : ℝ} {B : ChainBase η}
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- The composite of the windows' `W`, first window first. -/
noncomputable def chainW : List (Win B) → qs.State →ₗ[ℂ] qs.State
  | [] => LinearMap.id
  | w :: l => chainW l ∘ₗ w.setup.W qs

/-- The `seq` of the windows' ideal windows, first window first. -/
def chainI (l : List (Win B)) : Gate := Lookup.seqList (l.map fun w => w.setup.idealWindow)

variable {qs}

@[simp] theorem chainW_nil (ψ : qs.State) : chainW qs ([] : List (Win B)) ψ = ψ := rfl

theorem chainW_cons (w : Win B) (l : List (Win B)) (ψ : qs.State) :
    chainW qs (w :: l) ψ = chainW qs l (w.setup.W qs ψ) := rfl

omit [LowerGateClass qs] in
theorem eval_chainI_nil (ψ : qs.State) : qs.eval (chainI ([] : List (Win B))) ψ = ψ := eval_id ψ

omit [LowerGateClass qs] in
theorem eval_chainI_cons (w : Win B) (l : List (Win B)) (ψ : qs.State) :
    qs.eval (chainI (w :: l)) ψ = qs.eval (chainI l) (qs.eval w.setup.idealWindow ψ) := by
  rw [chainI, List.map_cons, Lookup.seqList, eval_seq]
  rfl

/-- The chain is an isometry. -/
theorem chainW_norm (l : List (Win B)) (ψ : qs.State) : ‖chainW qs l ψ‖ = ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons w l ih => rw [chainW_cons, ih, W_norm]

omit [LowerGateClass qs] in
/-- The ideal window of a chain window keeps the chain's valid span. -/
theorem ideal_validSpan (w : Win B) {Z : List ℕ} (hZ : ∀ q ∈ Z, q ∉ B.env.data.active.qubits)
    {ψ : qs.State} (hψ : ψ ∈ B.ValidSpan qs Z) :
    qs.eval w.setup.idealWindow ψ ∈ B.ValidSpan qs Z :=
  ideal_valid w.setup hZ hψ

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
theorem validSpan_window (w : Win B) {Z : List ℕ} {ψ : qs.State} (hψ : ψ ∈ B.ValidSpan qs Z) :
    ψ ∈ Submodule.span ℂ {φ | ∃ b, w.setup.Valid qs b ∧ φ = qs.ket b} := by
  refine Submodule.span_mono ?_ hψ
  rintro φ ⟨b, ⟨hg, hL, ha, -⟩, rfl⟩
  exact ⟨b, ⟨hg, hL, ha⟩, rfl⟩

/-- **The chain bound, list form.** -/
theorem chain_bound_list (l : List (Win B)) {ψ : qs.State} (hψ : ψ ∈ B.ValidSpan qs []) :
    ‖chainW qs l ψ - qs.eval (chainI l) ψ‖ ≤ l.length * stepErr 1600 η * ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => simp [eval_chainI_nil]
  | cons w l ih =>
    rw [chainW_cons, eval_chainI_cons]
    set a := w.setup.W qs ψ
    set i := qs.eval w.setup.idealWindow ψ
    have h1 : ‖chainW qs l a - chainW qs l i‖ ≤ stepErr 1600 η * ‖ψ‖ := by
      rw [← map_sub, chainW_norm]
      exact w.setup.window_bound (validSpan_window w hψ)
    have h2 : ‖chainW qs l i - qs.eval (chainI l) i‖ ≤ l.length * stepErr 1600 η * ‖ψ‖ := by
      have := ih (ideal_validSpan w (Z := []) (by simp) hψ)
      rwa [eval_norm] at this
    calc ‖chainW qs l a - qs.eval (chainI l) i‖
        ≤ ‖chainW qs l a - chainW qs l i‖ + ‖chainW qs l i - qs.eval (chainI l) i‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ stepErr 1600 η * ‖ψ‖ + l.length * stepErr 1600 η * ‖ψ‖ := add_le_add h1 h2
      _ = (w :: l).length * stepErr 1600 η * ‖ψ‖ := by push_cast [List.length_cons]; ring

end Chain

namespace ChainSetup

variable {η : ℝ} (c : ChainSetup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **E-D5. The W1 chain** `Wchain`: window 1's `W` first, then window 2's, and so on. -/
noncomputable def Wchain : qs.State →ₗ[ℂ] qs.State := chainW qs c.windows

/-- **The ideal chain**: the `seq` of the windows' ideal windows, in the same order. -/
def Ichain : Gate := chainI c.windows

variable {qs}

/-- **T8. The chain bound.** For every input in the span of the valid kets (valid for Algorithm 1, `Lj = 0`,
lookup ancillas zero), the chain of `M` W1 windows is within `M · stepErr 1600 η · ‖ψ‖` of the ideal chain. -/
theorem chain_bound {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, c.base.Valid qs [] b ∧ φ = qs.ket b}) :
    ‖c.Wchain qs ψ - qs.eval c.Ichain ψ‖ ≤ c.M * stepErr 1600 η * ‖ψ‖ :=
  chain_bound_list c.windows hψ

end ChainSetup

/-! ## Item 4: the ideal chain is ForShor's exact modular exponentiation -/

section ModExp

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

omit [GateSemanticsFacts qs] in
/-- The ideal multiplications of one window, as a gate, are ForShor's `modExpIdealSteps` from
exponent bit `e` on its address qubits, when the constants are `k i = a^(2^(e+i)) mod N`. -/
theorem seqList_range_eq (a N : ℕ) (data : Reg) :
    ∀ (l : List ℕ) (e : ℕ) (k : ℕ → ℕ), (∀ i < l.length, k i = a ^ (2 ^ (e + i)) % N) →
      Lookup.seqList ((List.range l.length).map fun i =>
          Gate.idealCtrlModMul (k i) N data (l.getD i 0)) =
        modExpIdealSteps qs a N data e l
  | [], _, _, _ => rfl
  | q :: l, e, k, hk => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Lookup.seqList,
      modExpIdealSteps]
    congr 1
    · rw [hk 0 (by simp)]
      rfl
    · rw [← seqList_range_eq a N data l (e + 1) (fun i => k (i + 1)) (fun i hi => by
        rw [hk (i + 1) (by simp; omega), show e + (i + 1) = e + 1 + i by omega])]
      rfl

/-- ForShor's ideal steps over a concatenation of control lists. -/
theorem eval_modExpIdealSteps_append (a N : ℕ) (data : Reg) :
    ∀ (l₁ l₂ : List ℕ) (e : ℕ) (ψ : qs.State),
      qs.eval (modExpIdealSteps qs a N data e (l₁ ++ l₂)) ψ =
        qs.eval (modExpIdealSteps qs a N data (e + l₁.length) l₂)
          (qs.eval (modExpIdealSteps qs a N data e l₁) ψ)
  | [], l₂, e, ψ => by
    rw [List.nil_append, List.length_nil, Nat.add_zero, modExpIdealSteps, eval_id]
  | q :: l₁, l₂, e, ψ => by
    rw [List.cons_append, modExpIdealSteps, modExpIdealSteps, eval_seq, eval_seq,
      eval_modExpIdealSteps_append a N data l₁ l₂ (e + 1), List.length_cons,
      show e + 1 + l₁.length = e + (l₁.length + 1) by omega]

omit [GateSemanticsFacts qs] in
/-- The ideal window is ForShor's `modExpIdealSteps` from bit `e` on its address qubits, when its
constants are `k i = a^(2^(e+i)) mod N` for `i < |A|`. -/
theorem idealWindow_eq {η : ℝ} (s : Setup η) (a e : ℕ)
    (hk : ∀ i < s.A.width, s.k i = a ^ (2 ^ (e + i)) % s.env.N) :
    s.idealWindow = modExpIdealSteps qs a s.env.N s.env.data.active e s.A.qubits :=
  seqList_range_eq qs a s.env.N s.env.data.active s.A.qubits e s.k hk

variable {η : ℝ} {B : ChainBase η}

/-- Window constants of one base `a` over consecutive exponent bits, the first window starting at
bit `e`: window `j` starts at bit `start_j = e + |A_1| + ⋯ + |A_{j−1}|` and has
`k_j i = a^(2^(start_j + i)) mod N` for `i < |A_j|`. -/
def ConstsFrom (a : ℕ) : ℕ → List (Win B) → Prop
  | _, [] => True
  | e, w :: l => (∀ i < w.A.width, w.k i = a ^ (2 ^ (e + i)) % B.env.N) ∧
      ConstsFrom a (e + w.A.width) l

variable {qs}

/-- The ideal chain over consecutive windows is `modExpIdealSteps` over the concatenated address
qubits, list form. -/
theorem eval_chainI_eq (a : ℕ) :
    ∀ (l : List (Win B)) (e : ℕ), ConstsFrom a e l → ∀ ψ : qs.State,
      qs.eval (chainI l) ψ =
        qs.eval (modExpIdealSteps qs a B.env.N B.env.data.active e (l.flatMap fun w => w.A.qubits)) ψ
  | [], e, _, ψ => by
    rw [eval_chainI_nil, List.flatMap_nil, modExpIdealSteps, eval_id]
  | w :: l, e, ⟨hw, hl⟩, ψ => by
    rw [eval_chainI_cons, List.flatMap_cons, eval_modExpIdealSteps_append,
      idealWindow_eq qs w.setup a e hw]
    exact eval_chainI_eq a l (e + w.A.width) hl _

namespace ChainSetup

variable (c : ChainSetup η)

/-- **The ideal chain is ForShor's exact modular exponentiation (item 4).** For one base `a`, an
exponent register `x` whose qubits are the windows' address qubits concatenated in order, and
window constants `k_j i = a^(2^(start_j + i)) mod N` (`ConstsFrom a 0`), the ideal chain evaluates
to `modExpIdeal' qs a N x data.active`. -/
theorem ideal_chain_eq (a : ℕ) (x : Reg) (hx : c.windows.flatMap (fun w => w.A.qubits) = x.qubits)
    (hk : ConstsFrom a 0 c.windows) :
    qs.eval c.Ichain = qs.eval (modExpIdeal' qs a c.base.env.N x c.base.env.data.active) := by
  funext ψ
  rw [Ichain, eval_chainI_eq a c.windows 0 hk ψ, hx]
  rfl

/-- **The chain against ForShor's exact modular exponentiation.** Under the hypotheses of
`ideal_chain_eq`, `‖Wchain ψ − eval (modExpIdeal' a N x data) ψ‖ ≤ M · stepErr 1600 η · ‖ψ‖` on the
valid span. -/
theorem chain_modExp_bound (a : ℕ) (x : Reg)
    (hx : c.windows.flatMap (fun w => w.A.qubits) = x.qubits) (hk : ConstsFrom a 0 c.windows)
    [LowerGateClass qs] {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, c.base.Valid qs [] b ∧ φ = qs.ket b}) :
    ‖c.Wchain qs ψ - qs.eval (modExpIdeal' qs a c.base.env.N x c.base.env.data.active) ψ‖ ≤
      c.M * stepErr 1600 η * ‖ψ‖ := by
  rw [← c.ideal_chain_eq a x hx hk]
  exact c.chain_bound hψ


end ChainSetup

end ModExp

end Shor.W1.Chain

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Chain.W_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Chain.W_norm

/-- info: 'Shor.W1.Chain.ChainSetup.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Chain.ChainSetup.chain_bound

/-- info: 'Shor.W1.Chain.ChainSetup.ideal_chain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Chain.ChainSetup.ideal_chain_eq

/-- info: 'Shor.W1.Chain.ChainSetup.chain_modExp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Chain.ChainSetup.chain_modExp_bound
