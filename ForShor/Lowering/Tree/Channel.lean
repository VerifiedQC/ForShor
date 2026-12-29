import ForShor.Lowering.Tree.Grammar
import ForShor.Lowering.Tree.Contract
import ForShor.Lowering.Tree.Node.Template
import ForShor.Lowering.Tree.Registry
import ForShor.Lowering.Tree.Connector.Statements
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.Lowering.Tree.Connector.Structural
import ForShor.Lowering.Tree.Transfer

/-!
# The channel layer: measured lowerings as branching ensembles

Definitions (first part) and proofs (second part) of the channel semantics of `MLowGate`.

* `evalCh` runs an `MLowGate` on a `Branch` (weighted leaves, each with its measurement
  record) over `evalL` and `measureResetBranchL`; `Branch.pr`, `Branch.mass`, `tvB` are the
  record law, its total mass and the total-variation distance (`TV = ½ · ‖·‖₁`).
* C1 `evalCh_single`, `evalCh_mass`: one-leaf semantics and mass conservation under
  `LowUnitary`.
* C2 `channel_seq_tv_add`, `channel_seq_tv_add_sharp`, `channel_seq_L1`: stage-wise TV errors
  add along a sequence of `ChStage`s (operator-norm stages count `2ε`, half-diamond stages `κ`),
  and the bound is attained.
* C3 `channel_expected_t_linear`, `channel_expected_t_review_case`: expected T is linear in the
  branch law.
* C4 `channel_mixture_fresh`, `SamplingSite.card_pick`, `sampling_law_exact`,
  `not_indepPerSite_shared`, `mixClose_of_opNorm`, `mixClose_of_opNorm_sharp`: sampled synthesis
  with a fresh draw per site is the mixture run, with the exact per-site law; a shared draw is
  not per-site independent.
* C5 `measured_not_coherent`, `contract_measured_not_coherent`: a lowering with a measurement is
  not coherent.
* C6 `channelCostEnv` and `channel_errSound_id/exact/seq/adj`, `errSound_of_opNorm`,
  `errSound_of_halfDiamond`: a `CostEnv` whose `errSound` is ledger-weighted half-diamond
  closeness to the ideal skeleton. Its ideal substitution `f` must fix every exact leaf
  (`idealLow_of_exact`), so exact unitaries — including Clifford+T phases — carry an empty
  ledger (`CostEnv.errSound_exact`), while an approximated rotation keeps its item.

`LowUnitary` is an explicit hypothesis, not a class. Concrete witnesses at the standard model
`Shor.Model.qs` (including `nv_lowUnitary` and `channelCostEnv` instantiated as `EC`) are in
`NonVacuity.lean` (`NonVacuityChannel`).
-/
namespace ForShor.Lowering.Tree
open Shor
section Channel
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
/-- One weighted leaf of a branching ensemble: classical mixture weight `w`, the measurement
record so far, and an (unnormalised) state. Probability of the leaf is `w * ‖st‖^2`. -/
structure Leaf (qs : QSemantics) where
  w : ℚ
  rcd : Record
  st : qs.State

/-- A branching ensemble. Unlike `List (ℚ × qs.State)` each leaf carries its `Record`. -/
abbrev Branch (qs : QSemantics) := List (Leaf qs)

/-- C1: the channel semantics of `MLowGate` on a branch, over `evalL` and
`measureResetBranchL`. -/
noncomputable def evalCh : MLowGate → Branch qs → Branch qs
  | .unitary u, b => b.map fun l => { l with st := LowerGateClass.evalL u l.st }
  | .seq a c, b => evalCh c (evalCh a b)
  | .measureReset q, b => b.flatMap fun l =>
      [⟨l.w, l.rcd ++ [false], measureResetBranchL q false l.st⟩,
       ⟨l.w, l.rcd ++ [true], measureResetBranchL q true l.st⟩]
  | .ffPhase q j, b => b.map fun l =>
      { l with st := LowerGateClass.evalL (LowGate.Phase q (ffAngle j l.rcd)) l.st }

/-- Record readout: the coherent sum of the leaves at record `r`. -/
def Branch.comp (b : Branch qs) (r : Record) : qs.State :=
  ((b.filter (fun l => decide (l.rcd = r))).map fun l => (l.w : ℂ) • l.st).sum

/-- Probability of record `r` (`w` is a classical mixture weight: `w * ‖st‖²`, not `w²`). -/
noncomputable def Branch.pr (b : Branch qs) (r : Record) : ℝ :=
  ((b.filter (fun l => decide (l.rcd = r))).map fun l => (l.w : ℝ) * ‖l.st‖ ^ 2).sum

/-- Total mass (total probability) of a branch. -/
noncomputable def Branch.mass (b : Branch qs) : ℝ :=
  (b.map fun l => (l.w : ℝ) * ‖l.st‖ ^ 2).sum

/-- All weights nonnegative. -/
def Branch.Nn (b : Branch qs) : Prop := ∀ l ∈ b, 0 ≤ l.w

/-- Multiply every weight by `w`. -/
def scaleW (w : ℚ) (b : Branch qs) : Branch qs := b.map fun l => { l with w := w * l.w }

/-- Standard total variation distance of the outcome-record laws: `TV = ½ · ‖·‖₁`. -/
noncomputable def tvB (b b' : Branch qs) : ℝ :=
  (1 / 2) * ∑ r ∈ (b.map (·.rcd) ++ b'.map (·.rcd)).toFinset, |b.pr r - b'.pr r|

/-- `LowUnitary`: the explicit hypothesis that every low gate acts as a unitary on `qs.State`
(isometry, and `evalL (adj g)` is a right inverse). Not a class. -/
structure LowUnitary (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop where
  norm_eval : ∀ g ψ, ‖LowerGateClass.evalL (qs := qs) g ψ‖ = ‖ψ‖
  eval_adj : ∀ g φ,
    LowerGateClass.evalL (qs := qs) g (LowerGateClass.evalL (qs := qs) (.adj g) φ) = φ

variable (qs) in
/-- Operator-norm error of a low unitary against its ideal: `∀ψ, ‖u ψ - û ψ‖ ≤ ε‖ψ‖`. -/
def OpNormErr (ε : ℚ) (u û : LowGate) : Prop :=
  ∀ ψ : qs.State, ‖LowerGateClass.evalL u ψ - LowerGateClass.evalL û ψ‖ ≤ ε * ‖ψ‖

variable (qs) in
/-- Operational half-diamond closeness: for every nonnegative-weight ensemble `b` and every
test circuit `c`, the record-TV of `c∘g` against `c∘i` on `b` is at most `κ · mass b`. -/
def Close (κ : ℚ) (g i : MLowGate) : Prop :=
  ∀ (b : Branch qs) (c : MLowGate), b.Nn →
    tvB (evalCh c (evalCh g b)) (evalCh c (evalCh i b)) ≤ κ * b.mass

variable (qs) in
/-- `HalfDiamondErr` is `Close`. -/
abbrev HalfDiamondErr := @Close qs

/-- A unitary stage (error `ε` in operator norm) or an instrument stage (error `κ` in
half-diamond), each with its actual and ideal circuit. -/
inductive ChStage (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] : Type
  | uni (u û : LowGate) (ε : ℚ) (h : OpNormErr qs ε u û) : ChStage qs
  | ins (g ĝ : MLowGate) (κ : ℚ) (h : Close qs κ g ĝ) : ChStage qs

namespace ChStage
/-- The actual circuit of a stage. -/
def act : ChStage qs → MLowGate
  | .uni u _ _ _ => .unitary u
  | .ins g _ _ _ => g

/-- The ideal circuit of a stage. -/
def ideal : ChStage qs → MLowGate
  | .uni _ û _ _ => .unitary û
  | .ins _ ĝ _ _ => ĝ

/-- ε-part (operator-norm) of a stage's error, sharp unit weight 1. -/
def eps : ChStage qs → ℚ
  | .uni _ _ ε _ => ε
  | .ins _ _ _ _ => 0

/-- κ-part (half-diamond) of a stage's error. -/
def kap : ChStage qs → ℚ
  | .uni _ _ _ _ => 0
  | .ins _ _ κ _ => κ

end ChStage
/-- Run a list of circuits left to right. -/
noncomputable def runCh (ps : List MLowGate) (b : Branch qs) : Branch qs :=
  ps.foldl (fun b p => evalCh p b) b

/-- Sum of the operator-norm parts. -/
def sumEps (st : List (ChStage qs)) : ℚ := (st.map ChStage.eps).sum

/-- Sum of the instrument (half-diamond) parts. -/
def sumKap (st : List (ChStage qs)) : ℚ := (st.map ChStage.kap).sum

/-- Ledger → TV budget: `OperatorNorm ↦ 2`, `HalfDiamond ↦ 1` (the literal `2Σε + Σκ`). -/
def ledgerTV (e : List ErrorItem) : ℚ :=
  (e.map fun x => (if x.unit = ErrUnit.OperatorNorm then (2 : ℚ) else 1) * x.value).sum

/-- Replace every non-structural leaf of a low gate by `f leaf` ("exact version of a
synthesised leaf"); structural `id`, `seq`, `adj` are kept. -/
def idealLow (f : LowGate → LowGate) : LowGate → LowGate
  | .id => .id
  | .seq a b => .seq (idealLow f a) (idealLow f b)
  | .adj a => .adj (idealLow f a)
  | l => f l

/-- The ideal skeleton of a measured circuit: same structure, unitary leaves replaced
by `idealLow f`, `measureReset`/`ffPhase` leaves replaced by `fm` (the exact version of
an instrument). -/
def idealM (f : LowGate → LowGate) (fm : MLowGate → MLowGate) : MLowGate → MLowGate
  | .unitary g => .unitary (idealLow f g)
  | .seq a b => .seq (idealM f fm a) (idealM f fm b)
  | m => fm m

end Channel

/-- Exact expected T of a construction: `tOfToffoli * Toffolis + Σ tOfAngle(angles)`
(exactly the RHS of `Sat.texact_eq`; kept as the named target of `sat_tExact`, not an
independent definition of cost). **`ffPhase` is priced at its listed angle `0`**, as
`rotationAnglesM` (Contract) lists it; its record-weighted expected T (Born weights) is NOT
claimed here. -/
def tExactOf (E : CostEnv) (g : MLowGate) : ℚ :=
  E.tOfToffoli * (toffoliCount E.negation g : ℚ) + ((rotationAnglesM g).map E.tOfAngle).sum

/-- Does the construction contain a measurement or a record-controlled phase? -/
def hasMeas : MLowGate → Bool
  | .unitary _ => false
  | .seq a b => hasMeas a || hasMeas b
  | .measureReset _ => true
  | .ffPhase _ _ => true

/-- A sampling site: `n` candidate circuits with integer counts summing to `2^B` (`B ≤ 168`
random bits), and the ideal circuit it approximates. -/
structure SamplingSite where
  n : ℕ
  hn : 0 < n
  B : ℕ
  hB : B ≤ 168
  cnt : Fin n → ℕ
  hsum : ∑ j, cnt j = 2 ^ B
  circ : Fin n → MLowGate
  ideal : MLowGate

/-- First `j` with `u < ∑_{i ≤ j} cnt i` (junk, index `0`, for `u ≥ 2^B`). -/
def SamplingSite.pick (s : SamplingSite) (u : ℕ) : Fin s.n :=
  match (List.finRange s.n).find?
      (fun j => decide (u < ∑ i : Fin s.n, if i ≤ j then s.cnt i else 0)) with
  | some j => j
  | none => ⟨0, s.hn⟩

/-- Designed weight of candidate `j`: `cnt j / 2^B`. -/
def SamplingSite.weight (s : SamplingSite) (j : Fin s.n) : ℚ := s.cnt j / 2 ^ s.B

/-- A finite probability space with `K` independent-or-not integer draws. -/
structure DrawModel (K : ℕ) where
  Ω : Type
  [fintype : Fintype Ω]
  μ : Ω → ℚ
  μ_nn : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω, μ ω = 1
  d : Fin K → Ω → ℕ

attribute [instance] DrawModel.fintype
/-- Joint law of the draw vector. -/
def DrawModel.law {K : ℕ} (D : DrawModel K) (x : Fin K → ℕ) : ℚ :=
  ∑ ω, if ∀ k, D.d k ω = x k then D.μ ω else 0

/-- Marginal law of draw `k`. -/
def DrawModel.marg {K : ℕ} (D : DrawModel K) (k : Fin K) (x : ℕ) : ℚ :=
  ∑ ω, if D.d k ω = x then D.μ ω else 0

/-- Per-site independence for the sites `S` of one shot: draw `k` is uniform on
`range (2 ^ (S k).B)` (marginal `0` outside the range) and the joint law is the product of the
marginals. -/
def IndepPerSite {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite) : Prop :=
  (∀ k, ∀ x, D.marg k x = if x < 2 ^ (S k).B then 1 / 2 ^ (S k).B else 0) ∧
    ∀ x : Fin K → ℕ, D.law x = ∏ k, D.marg k (x k)

/-- Restriction of a draw model to a subfamily of draws along `e`; with `e` the embedding of
one shot's sites into a `shots × sites` index this is the per-shot model. -/
def DrawModel.restrict {K K' : ℕ} (D : DrawModel K') (e : Fin K → Fin K') : DrawModel K where
  Ω := D.Ω
  fintype := D.fintype
  μ := D.μ
  μ_nn := D.μ_nn
  μ_sum := D.μ_sum
  d := fun k => D.d (e k)

section Mixture
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
/-- One mixture step at a site: all candidate circuits, weighted by their designed weights. -/
noncomputable def mixStep (s : SamplingSite) (b : Branch qs) : Branch qs :=
  (List.finRange s.n).flatMap fun j => scaleW (s.weight j) (evalCh (s.circ j) b)

/-- Mixture run through all sites in order. -/
noncomputable def mixRun {K : ℕ} (S : Fin K → SamplingSite) (b : Branch qs) : Branch qs :=
  (List.finRange K).foldl (fun b k => mixStep (S k) b) b

/-- The ideal run through all sites. -/
noncomputable def idealRun {K : ℕ} (S : Fin K → SamplingSite) (b : Branch qs) : Branch qs :=
  runCh (List.ofFn fun k => (S k).ideal) b

/-- The sampled run: average over the draw space of the circuits picked by the draws. -/
noncomputable def sampledRun {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite)
    (b : Branch qs) : Branch qs :=
  (Finset.univ : Finset D.Ω).toList.flatMap fun ω =>
    scaleW (D.μ ω) (runCh (List.ofFn fun k => (S k).circ ((S k).pick (D.d k ω))) b)

/-- Certified per-site bound: the mixture is `κ`-close to the ideal in half-diamond. -/
def MixClose (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (κ : ℚ) (s : SamplingSite) : Prop :=
  ∀ (b : Branch qs) (c : MLowGate), b.Nn →
    tvB (evalCh c (mixStep s b)) (evalCh c (evalCh s.ideal b)) ≤ κ * b.mass

end Mixture

/-- The shared-draw model: `Ω = Fin 4` uniform, two draws that are the same variable. -/
def sharedD : DrawModel 2 where
  Ω := Fin 4
  μ := fun _ => 1 / 4
  μ_nn := fun _ => by norm_num
  μ_sum := by simp
  d := fun _ ω => (ω : ℕ)

end ForShor.Lowering.Tree

/-! # Proof nodes; helpers are `sf_`-prefixed. -/
namespace ForShor.Lowering.Tree
open Shor
section Claims
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

theorem sf_pr_cons (l : Leaf qs) (b : Branch qs) (r : Record) :
    Branch.pr (l :: b) r = (if l.rcd = r then (l.w : ℝ) * ‖l.st‖ ^ 2 else 0) + b.pr r := by
  by_cases h : l.rcd = r <;> simp [Branch.pr, List.filter_cons, h]

theorem sf_pr_nil (r : Record) : Branch.pr ([] : Branch qs) r = 0 := by simp [Branch.pr]

theorem sf_pr_append (b b' : Branch qs) (r : Record) : (b ++ b').pr r = b.pr r + b'.pr r := by
  simp [Branch.pr, List.filter_append]

theorem sf_mass_cons (l : Leaf qs) (b : Branch qs) :
    Branch.mass (l :: b) = (l.w : ℝ) * ‖l.st‖ ^ 2 + b.mass := by
  simp [Branch.mass]

theorem sf_mass_append (b b' : Branch qs) : (b ++ b').mass = b.mass + b'.mass := by
  simp [Branch.mass]

theorem sf_pr_scaleW (w : ℚ) (b : Branch qs) (r : Record) : (scaleW w b).pr r = (w : ℝ) * b.pr r := by
  induction b with
  | nil => simp [scaleW, Branch.pr]
  | cons l b ih =>
    have : scaleW w (l :: b) = ⟨w * l.w, l.rcd, l.st⟩ :: scaleW w b := rfl
    rw [this, sf_pr_cons, sf_pr_cons, ih]
    split_ifs <;> push_cast <;> ring

theorem sf_mass_scaleW (w : ℚ) (b : Branch qs) : (scaleW w b).mass = (w : ℝ) * b.mass := by
  induction b with
  | nil => simp [scaleW, Branch.mass]
  | cons l b ih =>
    have : scaleW w (l :: b) = ⟨w * l.w, l.rcd, l.st⟩ :: scaleW w b := rfl
    rw [this, sf_mass_cons, sf_mass_cons, ih]
    push_cast; ring

theorem sf_pr_nonneg {b : Branch qs} (hb : b.Nn) (r : Record) : 0 ≤ b.pr r := by
  induction b with
  | nil => simp [Branch.pr]
  | cons l b ih =>
    rw [sf_pr_cons]
    have h1 := hb l (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    have : 0 ≤ (l.w : ℝ) * ‖l.st‖ ^ 2 := mul_nonneg (Rat.cast_nonneg.2 h1) (sq_nonneg _)
    split_ifs <;> linarith

theorem sf_mass_nonneg {b : Branch qs} (hb : b.Nn) : 0 ≤ b.mass := by
  induction b with
  | nil => simp [Branch.mass]
  | cons l b ih =>
    rw [sf_mass_cons]
    have h1 := hb l (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    have : 0 ≤ (l.w : ℝ) * ‖l.st‖ ^ 2 := mul_nonneg (Rat.cast_nonneg.2 h1) (sq_nonneg _)
    linarith

theorem sf_pr_eq_zero {b : Branch qs} {r : Record} (h : r ∉ b.map (·.rcd)) : b.pr r = 0 := by
  induction b with
  | nil => simp [Branch.pr]
  | cons l b ih =>
    rw [sf_pr_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [if_neg (fun e => h.1 e.symm), ih h.2]; simp

theorem sf_sum_pr_eq_mass (b : Branch qs) (T : Finset Record) (hT : ∀ l ∈ b, l.rcd ∈ T) :
    ∑ r ∈ T, b.pr r = b.mass := by
  induction b with
  | nil => simp [Branch.pr, Branch.mass]
  | cons l b ih =>
    simp_rw [sf_pr_cons]
    rw [Finset.sum_add_distrib, sf_mass_cons, ih (fun x hx => hT x (by simp [hx])),
      Finset.sum_ite_eq]
    rw [if_pos (hT l (by simp))]

theorem sf_sum_pr_le_mass {b : Branch qs} (hb : b.Nn) (T : Finset Record) :
    ∑ r ∈ T, b.pr r ≤ b.mass := by
  classical
  have hsub : T ⊆ T ∪ (b.map (·.rcd)).toFinset := Finset.subset_union_left
  calc ∑ r ∈ T, b.pr r ≤ ∑ r ∈ T ∪ (b.map (·.rcd)).toFinset, b.pr r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sf_pr_nonneg hb r)
    _ = b.mass := sf_sum_pr_eq_mass b _ (fun l hl => by
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩)

theorem sf_tvB_eq (b b' : Branch qs) (T : Finset Record)
    (h : ∀ l ∈ b, l.rcd ∈ T) (h' : ∀ l ∈ b', l.rcd ∈ T) :
    tvB b b' = (1 / 2) * ∑ r ∈ T, |b.pr r - b'.pr r| := by
  unfold tvB
  congr 1
  apply Finset.sum_subset
  · intro r hr
    simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact h l hl
    · exact h' l hl
  · intro r _ hr
    simp only [List.mem_toFinset, List.mem_append, not_or] at hr
    rw [sf_pr_eq_zero hr.1, sf_pr_eq_zero hr.2]; simp

/-- helper: union of record sets -/
theorem sf_tvB_union (x y z : Branch qs) : ∃ T : Finset Record,
    (∀ l ∈ x, l.rcd ∈ T) ∧ (∀ l ∈ y, l.rcd ∈ T) ∧ (∀ l ∈ z, l.rcd ∈ T) := by
  classical
  refine ⟨(x.map (·.rcd) ++ y.map (·.rcd) ++ z.map (·.rcd)).toFinset, ?_, ?_, ?_⟩ <;>
  · intro l hl; simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    first | exact Or.inl (Or.inl ⟨l, hl, rfl⟩) | exact Or.inl (Or.inr ⟨l, hl, rfl⟩) | exact Or.inr ⟨l, hl, rfl⟩

theorem sf_tvB_comm (b b' : Branch qs) : tvB b b' = tvB b' b := by
  obtain ⟨T, hx, hy, -⟩ := sf_tvB_union b b' b
  rw [sf_tvB_eq b b' T hx hy, sf_tvB_eq b' b T hy hx]
  congr 1
  exact Finset.sum_congr rfl (fun r _ => abs_sub_comm _ _)

theorem sf_tvB_self (b : Branch qs) : tvB b b = 0 := by simp [tvB]

theorem sf_tvB_nonneg (b b' : Branch qs) : 0 ≤ tvB b b' := by
  unfold tvB
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun r _ => abs_nonneg _))

theorem sf_tvB_triangle (x y z : Branch qs) : tvB x z ≤ tvB x y + tvB y z := by
  obtain ⟨T, hx, hy, hz⟩ := sf_tvB_union x y z
  rw [sf_tvB_eq x z T hx hz, sf_tvB_eq x y T hx hy, sf_tvB_eq y z T hy hz, ← mul_add,
    ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun r _ => abs_sub_le _ _ _)

theorem sf_tvB_le_half_mass {b b' : Branch qs} (hb : b.Nn) (hb' : b'.Nn) :
    tvB b b' ≤ (1 / 2) * (b.mass + b'.mass) := by
  obtain ⟨T, hx, hy, -⟩ := sf_tvB_union b b' b
  rw [sf_tvB_eq b b' T hx hy, ← sf_sum_pr_eq_mass b T hx, ← sf_sum_pr_eq_mass b' T hy,
    ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum (fun r _ => ?_)
  have := sf_pr_nonneg hb r
  have := sf_pr_nonneg hb' r
  rw [abs_le]; constructor <;> linarith

theorem sf_pr_flatMap {ι : Type} (L : List ι) (F : ι → Branch qs) (r : Record) :
    Branch.pr (L.flatMap F) r = (L.map fun i => (F i).pr r).sum := by
  induction L with
  | nil => simp [Branch.pr]
  | cons a L ih => simp [List.flatMap_cons, sf_pr_append, ih]

theorem sf_sum_map_sub {ι : Type} (L : List ι) (f g : ι → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun i => f i - g i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem sf_abs_sum_le {ι : Type} (L : List ι) (f : ι → Record → ℝ) (T : Finset Record) :
    ∑ r ∈ T, |(L.map fun i => f i r).sum| ≤ (L.map fun i => ∑ r ∈ T, |f i r|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc ∑ r ∈ T, |f a r + (L.map fun i => f i r).sum|
        ≤ ∑ r ∈ T, (|f a r| + |(L.map fun i => f i r).sum|) :=
          Finset.sum_le_sum (fun r _ => abs_add_le _ _)
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := by linarith

theorem sf_tvB_flatMap_le {ι : Type} (L : List ι) (w : ι → ℚ) (X : ι → Branch qs) (Y : Branch qs)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hsum : (L.map w).sum = 1) (hX : ∀ i ∈ L, (X i).Nn) (hY : Y.Nn) :
    tvB (L.flatMap fun i => scaleW (w i) (X i)) Y ≤ (L.map fun i => (w i : ℝ) * tvB (X i) Y).sum := by
  classical
  set T : Finset Record := ((L.flatMap fun i => (X i).map (·.rcd)) ++ Y.map (·.rcd)).toFinset with hT
  have hXT : ∀ i ∈ L, ∀ l ∈ X i, l.rcd ∈ T := by
    intro i hi l hl
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨i, hi, l, hl, rfl⟩
  have hYT : ∀ l ∈ Y, l.rcd ∈ T := by
    intro l hl
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inr ⟨l, hl, rfl⟩
  have hZT : ∀ l ∈ (L.flatMap fun i => scaleW (w i) (X i)), l.rcd ∈ T := by
    intro l hl
    simp only [List.mem_flatMap, scaleW, List.mem_map] at hl
    obtain ⟨i, hi, l', hl', rfl⟩ := hl
    exact hXT i hi l' hl'
  rw [sf_tvB_eq _ _ T hZT hYT]
  have hterm : (L.map fun i => (w i : ℝ) * tvB (X i) Y)
      = L.map fun i => (w i : ℝ) * ((1/2) * ∑ r ∈ T, |(X i).pr r - Y.pr r|) := by
    apply List.map_congr_left
    intro i hi
    rw [sf_tvB_eq _ _ T (hXT i hi) hYT]
  rw [hterm]
  have hpr : ∀ r, Branch.pr (L.flatMap fun i => scaleW (w i) (X i)) r - Y.pr r
      = (L.map fun i => (w i : ℝ) * ((X i).pr r - Y.pr r)).sum := by
    intro r
    rw [sf_pr_flatMap]
    simp only [sf_pr_scaleW]
    have hw1 : ((L.map fun i => (w i : ℝ)).sum) = 1 := by
      have h := congrArg (Rat.cast : ℚ → ℝ) hsum
      rw [Rat.cast_list_sum, List.map_map] at h
      simpa [Function.comp_def] using h
    have hY1 : Y.pr r = (L.map fun i => (w i : ℝ) * Y.pr r).sum := by
      rw [List.sum_map_mul_right, hw1, one_mul]
    conv_lhs => rw [hY1]
    rw [sf_sum_map_sub]
    congr 1
    apply List.map_congr_left; intro i _; ring
  simp_rw [hpr]
  have key := sf_abs_sum_le L (fun i r => (w i : ℝ) * ((X i).pr r - Y.pr r)) T
  have e : ∀ i ∈ L, ∑ r ∈ T, |(w i : ℝ) * ((X i).pr r - Y.pr r)|
      = (w i : ℝ) * ∑ r ∈ T, |(X i).pr r - Y.pr r| := by
    intro i hi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.2 (hw i hi))]
  rw [List.map_congr_left e] at key
  have : (L.map fun i => (w i : ℝ) * ((1/2) * ∑ r ∈ T, |(X i).pr r - Y.pr r|)).sum
      = (1/2) * (L.map fun i => (w i : ℝ) * ∑ r ∈ T, |(X i).pr r - Y.pr r|).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left; intro i _; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left key (by norm_num)

theorem sf_tvB_append_le (x x' y y' : Branch qs) (hx : x.Nn) (hx' : x'.Nn) (hy : y.Nn) (hy' : y'.Nn) :
    tvB (x ++ x') (y ++ y') ≤ tvB x y + tvB x' y' := by
  classical
  set T : Finset Record := (x.map (·.rcd) ++ x'.map (·.rcd) ++ y.map (·.rcd) ++ y'.map (·.rcd)).toFinset with hT
  have h1 : ∀ l ∈ x, l.rcd ∈ T := fun l hl => by
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨l, hl, rfl⟩))
  have h2 : ∀ l ∈ x', l.rcd ∈ T := fun l hl => by
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have h3 : ∀ l ∈ y, l.rcd ∈ T := fun l hl => by
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  have h4 : ∀ l ∈ y', l.rcd ∈ T := fun l hl => by
    simp only [hT, List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inr ⟨l, hl, rfl⟩
  have h12 : ∀ l ∈ x ++ x', l.rcd ∈ T := fun l hl => by
    rcases List.mem_append.1 hl with h | h
    exacts [h1 l h, h2 l h]
  have h34 : ∀ l ∈ y ++ y', l.rcd ∈ T := fun l hl => by
    rcases List.mem_append.1 hl with h | h
    exacts [h3 l h, h4 l h]
  rw [sf_tvB_eq _ _ T h12 h34, sf_tvB_eq x y T h1 h3, sf_tvB_eq x' y' T h2 h4, ← mul_add,
    ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum (fun r _ => ?_)
  rw [sf_pr_append, sf_pr_append]
  have := abs_add_le (x.pr r - y.pr r) (x'.pr r - y'.pr r)
  calc _ = |(x.pr r - y.pr r) + (x'.pr r - y'.pr r)| := by ring_nf
    _ ≤ _ := this

theorem sf_evalCh_nil (g : MLowGate) : evalCh g ([] : Branch qs) = [] := by
  induction g with
  | unitary u => simp [evalCh]
  | seq a c iha ihc => simp [evalCh, iha, ihc]
  | measureReset q => simp [evalCh]
  | ffPhase q j => simp [evalCh]

theorem sf_evalCh_append (g : MLowGate) (b b' : Branch qs) :
    evalCh g (b ++ b') = evalCh g b ++ evalCh g b' := by
  induction g generalizing b b' with
  | unitary u => simp [evalCh]
  | seq a c iha ihc => simp only [evalCh]; rw [iha, ihc]
  | measureReset q => simp [evalCh, List.flatMap_append]
  | ffPhase q j => simp [evalCh]

theorem sf_evalCh_cons (g : MLowGate) (l : Leaf qs) (b : Branch qs) :
    evalCh g (l :: b) = evalCh g [l] ++ evalCh g b := by
  have := sf_evalCh_append g [l] b
  simpa using this

theorem sf_evalCh_flatMap {α : Type} (g : MLowGate) (L : List α) (F : α → Branch qs) :
    evalCh g (L.flatMap F) = L.flatMap fun a => evalCh g (F a) := by
  induction L with
  | nil => simp [sf_evalCh_nil]
  | cons a L ih => simp [List.flatMap_cons, sf_evalCh_append, ih]

theorem sf_evalCh_scaleW (g : MLowGate) (w : ℚ) (b : Branch qs) :
    evalCh g (scaleW w b) = scaleW w (evalCh g b) := by
  induction g generalizing b with
  | unitary u => simp [evalCh, scaleW, Function.comp_def]
  | seq a c iha ihc => simp only [evalCh]; rw [iha, ihc]
  | measureReset q =>
    induction b with
    | nil => simp [scaleW, evalCh]
    | cons l b ih =>
      have e : scaleW w (l :: b) = ⟨w * l.w, l.rcd, l.st⟩ :: scaleW w b := rfl
      rw [e]
      simp only [evalCh, List.flatMap_cons, scaleW, List.map_append, List.map_cons, List.map_nil] at ih ⊢
      rw [ih]
  | ffPhase q j => simp [evalCh, scaleW, Function.comp_def]

theorem sf_evalCh_id (b : Branch qs) : evalCh (.unitary .id) b = b := by
  simp only [evalCh, LowerGateClass.evalL_id]
  induction b with
  | nil => rfl
  | cons l b ih => simp

theorem sf_evalCh_weights (g : MLowGate) (b : Branch qs) : ∀ l' ∈ evalCh g b, ∃ l ∈ b, l'.w = l.w := by
  induction g generalizing b with
  | unitary u =>
    intro l' hl'
    simp only [evalCh, List.mem_map] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    exact ⟨l, hl, rfl⟩
  | seq a c iha ihc =>
    intro l' hl'
    obtain ⟨m, hm, e⟩ := ihc _ l' hl'
    obtain ⟨l, hl, e2⟩ := iha b m hm
    exact ⟨l, hl, e.trans e2⟩
  | measureReset q =>
    intro l' hl'
    simp only [evalCh, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl'
    obtain ⟨l, hl, h | h⟩ := hl' <;> exact ⟨l, hl, by rw [h]⟩
  | ffPhase q j =>
    intro l' hl'
    simp only [evalCh, List.mem_map] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    exact ⟨l, hl, rfl⟩

theorem sf_Nn_evalCh {g : MLowGate} {b : Branch qs} (hb : b.Nn) : (evalCh g b).Nn := by
  intro l' hl'
  obtain ⟨l, hl, e⟩ := sf_evalCh_weights g b l' hl'
  rw [e]; exact hb l hl

theorem sf_nodup_flatMap_pair (R : List Record) :
    R.Nodup → (R.flatMap fun ρ => [ρ ++ [false], ρ ++ [true]]).Nodup := by
  induction R with
  | nil => simp
  | cons a R ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp, ih h.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨ρ, hρ, hy⟩ := hy
    apply h.1
    have : a = ρ := by
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        (rw [hx] at hy; exact (List.append_inj' hy (by simp)).1)
    rw [this]; exact hρ

theorem sf_nodup_evalCh (g : MLowGate) (b : Branch qs) :
    (b.map (·.rcd)).Nodup → ((evalCh g b).map (·.rcd)).Nodup := by
  induction g generalizing b with
  | unitary u => intro h; simpa [evalCh, Function.comp_def] using h
  | seq a c iha ihc => intro h; exact ihc _ (iha b h)
  | measureReset q =>
    intro h
    have : (evalCh (MLowGate.measureReset q) b).map (·.rcd)
        = (b.map (·.rcd)).flatMap fun ρ => [ρ ++ [false], ρ ++ [true]] := by
      simp only [evalCh, List.map_flatMap, List.flatMap_map]
      rfl
    rw [this]; exact sf_nodup_flatMap_pair _ h
  | ffPhase q j => intro h; simpa [evalCh, Function.comp_def] using h

theorem sf_runCh_nil (b : Branch qs) : runCh [] b = b := rfl

theorem sf_runCh_cons (p : MLowGate) (ps : List MLowGate) (b : Branch qs) :
    runCh (p :: ps) b = runCh ps (evalCh p b) := rfl

/-- Right-nested sequential composition of a list of circuits ending in `c`. -/
def sf_seqTo : List MLowGate → MLowGate → MLowGate
  | [], c => c
  | p :: ps, c => .seq p (sf_seqTo ps c)
theorem sf_evalCh_runCh (ps : List MLowGate) (b : Branch qs) (c : MLowGate) :
    evalCh c (runCh ps b) = evalCh (sf_seqTo ps c) b := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih => rw [sf_runCh_cons, ih]; rfl

theorem sf_runCh_append (ps qs' : List MLowGate) (b : Branch qs) :
    runCh (ps ++ qs') b = runCh qs' (runCh ps b) := by
  simp [runCh, List.foldl_append]

theorem sf_comp_nil (r : Record) : Branch.comp ([] : Branch qs) r = 0 := by simp [Branch.comp]

theorem sf_comp_cons (l : Leaf qs) (b : Branch qs) (r : Record) :
    Branch.comp (l :: b) r = (if l.rcd = r then (l.w : ℂ) • l.st else 0) + b.comp r := by
  by_cases h : l.rcd = r <;> simp [Branch.comp, List.filter_cons, h]

theorem sf_comp_append (b b' : Branch qs) (r : Record) : (b ++ b').comp r = b.comp r + b'.comp r := by
  simp [Branch.comp, List.filter_append]

theorem sf_mrb_add (p : ℕ) (c : Bool) (φ χ : qs.State) :
    measureResetBranchL p c (φ + χ) = measureResetBranchL p c φ + measureResetBranchL p c χ := by
  cases c <;> simp [measureResetBranchL, map_add, LowerGateClass.evalL_add]

theorem sf_mrb_smul (p : ℕ) (c : Bool) (a : ℂ) (φ : qs.State) :
    measureResetBranchL p c (a • φ) = a • measureResetBranchL p c φ := by
  cases c <;> simp [measureResetBranchL, map_smul, LowerGateClass.evalL_smul]

theorem sf_measureResetBranchL_zero (q : ℕ) (c : Bool) :
    measureResetBranchL (qs := qs) q c 0 = 0 := by
  simpa using sf_mrb_smul (qs := qs) q c 0 0

theorem sf_eval_smul (P : MLowGate) (a : ℂ) (ψ : MState qs) :
    P.eval (a • ψ) = a • P.eval ψ := by
  induction P generalizing ψ with
  | unitary g => funext r; exact LowerGateClass.evalL_smul g a (ψ r)
  | seq a' b iha ihb => simp only [MLowGate.eval]; rw [iha, ihb]
  | measureReset p =>
    funext r
    simp only [MLowGate.eval, Pi.smul_apply]
    split
    · simp
    · exact sf_mrb_smul p _ a _
  | ffPhase p j => funext r; exact LowerGateClass.evalL_smul _ a (ψ r)

theorem sf_comp_map_st (A : Record → qs.State → qs.State)
    (hadd : ∀ r x y, A r (x + y) = A r x + A r y) (hsmul : ∀ r (a : ℂ) x, A r (a • x) = a • A r x)
    (b : Branch qs) (r : Record) :
    Branch.comp (b.map fun l => ({ l with st := A l.rcd l.st } : Leaf qs)) r = A r (b.comp r) := by
  have h0 : A r 0 = 0 := by simpa using hsmul r 0 0
  induction b with
  | nil => simp [sf_comp_nil, h0]
  | cons l b ih =>
    simp only [List.map_cons, sf_comp_cons, ih, hadd]
    by_cases h : l.rcd = r
    · subst h; simp [hsmul]
    · simp [h, h0]

theorem sf_comp_pair (q : ℕ) (w : ℚ) (ρ : Record) (st : qs.State) (r' : Record) (c : Bool) :
    Branch.comp ([⟨w, ρ ++ [false], measureResetBranchL q false st⟩,
      ⟨w, ρ ++ [true], measureResetBranchL q true st⟩] : Branch qs) (r' ++ [c])
      = if ρ = r' then (w : ℂ) • measureResetBranchL q c st else 0 := by
  cases c <;> by_cases h : ρ = r' <;> simp [sf_comp_cons, sf_comp_nil, h]

theorem sf_comp_pair_nil (q : ℕ) (w : ℚ) (ρ : Record) (st : qs.State) :
    Branch.comp ([⟨w, ρ ++ [false], measureResetBranchL q false st⟩,
      ⟨w, ρ ++ [true], measureResetBranchL q true st⟩] : Branch qs) [] = 0 := by
  simp [sf_comp_cons, sf_comp_nil]

theorem sf_comp_measureReset (q : ℕ) (b : Branch qs) (r : Record) :
    (evalCh (.measureReset q) b).comp r =
      MLowGate.eval (.measureReset q) (fun r' => b.comp r') r := by
  induction b with
  | nil =>
    simp only [evalCh, List.flatMap_nil, sf_comp_nil, MLowGate.eval]
    split
    · rfl
    · exact (sf_measureResetBranchL_zero _ _).symm
  | cons l b ih =>
    have e : evalCh (.measureReset q) (l :: b) =
        [⟨l.w, l.rcd ++ [false], measureResetBranchL q false l.st⟩,
         ⟨l.w, l.rcd ++ [true], measureResetBranchL q true l.st⟩] ++ evalCh (.measureReset q) b := by
      simp [evalCh, List.flatMap_cons]
    rw [e, sf_comp_append, ih]
    rcases List.eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
    <;> try simp only [List.concat_eq_append]
    · simp [MLowGate.eval, sf_comp_pair_nil]
    · rw [sf_comp_pair]
      simp only [MLowGate.eval, List.append_ne_nil_of_right_ne_nil, ne_eq, List.cons_ne_self,
        not_false_eq_true, dif_neg, List.getLast_append_singleton, List.dropLast_concat,
        List.append_eq_nil_iff, List.cons_ne_nil, and_false]
      rw [sf_comp_cons, sf_mrb_add]
      by_cases h : l.rcd = r' <;> simp [h, sf_mrb_smul, sf_measureResetBranchL_zero]

theorem sf_comp_evalCh (g : MLowGate) (b : Branch qs) (r : Record) :
    (evalCh g b).comp r = g.eval (fun r' => b.comp r') r := by
  induction g generalizing b r with
  | unitary u =>
    exact sf_comp_map_st (fun _ => LowerGateClass.evalL u)
      (fun _ x y => LowerGateClass.evalL_add u x y) (fun _ a x => LowerGateClass.evalL_smul u a x) b r
  | seq a c iha ihc =>
    simp only [evalCh, MLowGate.eval]
    rw [ihc]
    congr 1
    funext r'
    exact iha b r'
  | measureReset q => exact sf_comp_measureReset q b r
  | ffPhase q j =>
    exact sf_comp_map_st (fun r => LowerGateClass.evalL (LowGate.Phase q (ffAngle j r)))
      (fun r x y => LowerGateClass.evalL_add _ x y) (fun r a x => LowerGateClass.evalL_smul _ a x) b r

/-- The record-state concentrated at `ρ`. -/
def sf_delta (ρ : Record) (φ : qs.State) : MState qs := fun r => if r = ρ then φ else 0
theorem sf_comp_single (ρ : Record) (φ : qs.State) :
    (fun r => Branch.comp ([⟨1, ρ, φ⟩] : Branch qs) r) = sf_delta ρ φ := by
  funext r
  by_cases h : r = ρ
  · subst h; simp [sf_delta, sf_comp_cons, sf_comp_nil]
  · have h' : ρ ≠ r := fun e => h e.symm
    simp [sf_delta, sf_comp_cons, sf_comp_nil, h, h']

/-- **C1.** -/
theorem evalCh_single (g : MLowGate) (w : ℚ) (ψ : qs.State) (r : Record) :
    (evalCh g [⟨w, [], ψ⟩]).comp r = (w : ℂ) • (g.eval (MState.init ψ)) r := by
  rw [sf_comp_evalCh]
  have : (fun r' => Branch.comp ([⟨w, [], ψ⟩] : Branch qs) r') = (w : ℂ) • MState.init ψ := by
    funext r'
    by_cases h : r' = [] <;> simp [sf_comp_cons, sf_comp_nil, MState.init, h, eq_comm]
  rw [this, sf_eval_smul]
  rfl

theorem sf_eval_adj_of_class (g : LowGate) (φ : qs.State) :
    LowerGateClass.evalL (qs := qs) g (LowerGateClass.evalL (.adj g) φ) = φ := by
  have h1 := fun ψ => LowerGateClass.evalL_adj_apply (qs := qs) g ψ
  have h2 := fun ψ => LowerGateClass.evalL_adj_apply (qs := qs) (.adj g) ψ
  have inj : ∀ x y, LowerGateClass.evalL (qs := qs) (.adj g) x = LowerGateClass.evalL (qs := qs) (.adj g) y → x = y := by
    intro x y h
    rw [← h2 x, ← h2 y, h]
  apply inj
  exact h1 _

theorem sf_regSize_qubitReg (q : ℕ) : regSize (qubitReg q) = 1 := rfl

theorem sf_proj_pyth (q : ℕ) (φ : qs.State) :
    ‖MeasureClass.measProj (qubitReg q) 0 φ‖ ^ 2 + ‖MeasureClass.measProj (qubitReg q) 1 φ‖ ^ 2
      = ‖φ‖ ^ 2 := by
  have hc := MeasureClass.measProj_complete (qs := qs) (qubitReg q) φ
  rw [sf_regSize_qubitReg] at hc
  rw [Fin.sum_univ_eq_sum_range (fun o => MeasureClass.measProj (qubitReg q) o φ) (2 ^ 1)] at hc
  norm_num [Finset.sum_range_succ] at hc
  have hi : inner ℂ (MeasureClass.measProj (qubitReg q) 0 φ)
      (MeasureClass.measProj (qubitReg q) 1 φ) = 0 := by
    rw [MeasureClass.measProj_selfAdjoint, MeasureClass.measProj_orthogonal (qubitReg q) 0 1 φ (by decide)]
    exact inner_zero_right _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
  rw [hc] at h
  rw [sq, sq, sq]; linarith

theorem sf_branch_norm (U : LowUnitary qs) (q : ℕ) (φ : qs.State) :
    ‖measureResetBranchL q false φ‖ ^ 2 + ‖measureResetBranchL q true φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have : ‖measureResetBranchL q true φ‖ = ‖MeasureClass.measProj (qubitReg q) 1 φ‖ := by
    simp only [measureResetBranchL, if_true]
    exact U.norm_eval _ _
  rw [this]
  simp only [measureResetBranchL, if_false, Bool.false_eq_true]
  exact sf_proj_pyth q φ

theorem sf_mass_map_norm (b : Branch qs) (f : Leaf qs → Leaf qs) (hw : ∀ l, (f l).w = l.w)
    (hn : ∀ l, ‖(f l).st‖ = ‖l.st‖) : Branch.mass (b.map f) = b.mass := by
  induction b with
  | nil => rfl
  | cons l b ih =>
    rw [List.map_cons, sf_mass_cons, sf_mass_cons, ih, hw, hn]

/-- **C1b.** -/
theorem evalCh_mass (U : LowUnitary qs) (g : MLowGate) (b : Branch qs) :
    (evalCh g b).mass = b.mass := by
  induction g generalizing b with
  | unitary u =>
    exact sf_mass_map_norm b (fun l => { l with st := LowerGateClass.evalL u l.st }) (fun _ => rfl) (fun l => U.norm_eval _ _)
  | seq a c iha ihc => simp only [evalCh]; rw [ihc, iha]
  | measureReset q =>
    induction b with
    | nil => simp [evalCh, Branch.mass]
    | cons l b ih =>
      have e : evalCh (.measureReset q) (l :: b) =
          [⟨l.w, l.rcd ++ [false], measureResetBranchL q false l.st⟩,
           ⟨l.w, l.rcd ++ [true], measureResetBranchL q true l.st⟩] ++ evalCh (.measureReset q) b := by
        simp [evalCh, List.flatMap_cons]
      rw [e, sf_mass_append, ih, sf_mass_cons, sf_mass_cons, sf_mass_cons]
      have := sf_branch_norm U q l.st
      have h2 : (l.w : ℝ) * ‖measureResetBranchL q false l.st‖ ^ 2
          + (l.w : ℝ) * ‖measureResetBranchL q true l.st‖ ^ 2 = (l.w : ℝ) * ‖l.st‖ ^ 2 := by
        rw [← mul_add, this]
      have h3 : Branch.mass ([] : Branch qs) = 0 := rfl
      simp only [sf_mass_cons, h3]
      linarith
  | ffPhase q j =>
    exact sf_mass_map_norm b (fun l => { l with st := LowerGateClass.evalL (LowGate.Phase q (ffAngle j l.rcd)) l.st }) (fun _ => rfl) (fun l => U.norm_eval _ _)

theorem sf_mass_evalCh_nonneg (U : LowUnitary qs) {b : Branch qs} (g : MLowGate) (hb : b.Nn) :
    0 ≤ (evalCh g b).mass := by
  rw [evalCh_mass U]; exact sf_mass_nonneg hb

theorem sf_tvB_le_mass (U : LowUnitary qs) {b b' : Branch qs} (hb : b.Nn) (hb' : b'.Nn)
    (hm : b.mass = b'.mass) : tvB b b' ≤ b.mass := by
  have := sf_tvB_le_half_mass hb hb'
  rw [← hm] at this
  linarith

theorem sf_comp_eq_zero {b : Branch qs} {r : Record} (h : r ∉ b.map (·.rcd)) : b.comp r = 0 := by
  induction b with
  | nil => exact sf_comp_nil r
  | cons l b ih =>
    rw [sf_comp_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [if_neg (fun e => h.1 e.symm), ih h.2]; simp

theorem sf_pr_of_nodup {B : Branch qs} (hn : (B.map (·.rcd)).Nodup) (h1 : ∀ l ∈ B, l.w = 1)
    (r : Record) : B.pr r = ‖B.comp r‖ ^ 2 := by
  induction B with
  | nil => simp [Branch.pr, sf_comp_nil]
  | cons l B ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    have hw : l.w = 1 := h1 l (by simp)
    have ih' := ih hn.2 (fun x hx => h1 x (by simp [hx]))
    rw [sf_pr_cons, sf_comp_cons]
    by_cases h : l.rcd = r
    · have h0 : r ∉ B.map (·.rcd) := h ▸ hn.1
      rw [if_pos h, if_pos h, sf_pr_eq_zero h0, sf_comp_eq_zero h0, hw]
      simp
    · rw [if_neg h, if_neg h, ih']; simp

theorem sf_weight_one_evalCh (g : MLowGate) (b : Branch qs) (h : ∀ l ∈ b, l.w = 1) :
    ∀ l ∈ evalCh g b, l.w = 1 := by
  intro l hl
  obtain ⟨l0, h0, e⟩ := sf_evalCh_weights g b l hl
  rw [e]; exact h l0 h0

noncomputable def sf_C (c : MLowGate) (ρ r : Record) (φ : qs.State) : qs.State :=
  (evalCh c [⟨1, ρ, φ⟩]).comp r

theorem sf_C_eq (c : MLowGate) (ρ r : Record) (φ : qs.State) :
    sf_C c ρ r φ = (c.eval (sf_delta ρ φ)) r := by
  unfold sf_C; rw [sf_comp_evalCh, sf_comp_single]

theorem sf_eval_add (P : MLowGate) (ψ φ : MState qs) :
    P.eval (ψ + φ) = P.eval ψ + P.eval φ := by
  induction P generalizing ψ φ with
  | unitary g => funext r; exact LowerGateClass.evalL_add g (ψ r) (φ r)
  | seq a b iha ihb => simp only [MLowGate.eval]; rw [iha, ihb]
  | measureReset p =>
    funext r
    simp only [MLowGate.eval, Pi.add_apply]
    split
    · simp
    · exact sf_mrb_add p _ _ _
  | ffPhase p j => funext r; exact LowerGateClass.evalL_add _ _ _

theorem sf_delta_add (ρ : Record) (φ χ : qs.State) :
    sf_delta ρ (φ + χ) = sf_delta ρ φ + sf_delta ρ χ := by
  funext r; by_cases h : r = ρ <;> simp [sf_delta, h]

theorem sf_C_sub (c : MLowGate) (ρ r : Record) (φ χ : qs.State) :
    sf_C c ρ r (φ - χ) = sf_C c ρ r φ - sf_C c ρ r χ := by
  have h : ∀ φ χ : qs.State, sf_C c ρ r (φ + χ) = sf_C c ρ r φ + sf_C c ρ r χ := by
    intro φ χ
    rw [sf_C_eq, sf_C_eq, sf_C_eq, sf_delta_add, sf_eval_add]; rfl
  apply eq_sub_of_add_eq
  rw [← h]; simp

theorem sf_pr_single (c : MLowGate) (ρ r : Record) (φ : qs.State) :
    (evalCh c [⟨1, ρ, φ⟩]).pr r = ‖sf_C c ρ r φ‖ ^ 2 :=
  sf_pr_of_nodup (sf_nodup_evalCh c _ (by simp)) (sf_weight_one_evalCh c _ (by simp)) r

theorem sf_mass_single (U : LowUnitary qs) (c : MLowGate) (ρ : Record) (φ : qs.State) :
    (evalCh c [⟨1, ρ, φ⟩]).mass = ‖φ‖ ^ 2 := by
  rw [evalCh_mass U]; simp [Branch.mass]

theorem sf_Nn_single (c : MLowGate) (ρ : Record) (φ : qs.State) :
    (evalCh c [⟨1, ρ, φ⟩]).Nn :=
  sf_Nn_evalCh (by intro l hl; simp at hl; subst hl; norm_num)

theorem sf_comp_sum_sq_aux (U : LowUnitary qs) (c : MLowGate) (ρ : Record) (φ : qs.State)
    (T : Finset Record) (hT : ∀ l ∈ evalCh c [⟨1, ρ, φ⟩], l.rcd ∈ T) :
    ∑ s ∈ T, ‖(evalCh c [⟨1, ρ, φ⟩]).comp s‖ ^ 2 = ‖φ‖ ^ 2 := by
  have : ∀ s, ‖(evalCh c [⟨1, ρ, φ⟩]).comp s‖ ^ 2 = (evalCh c [⟨1, ρ, φ⟩]).pr s := fun s =>
    (sf_pr_of_nodup (sf_nodup_evalCh c _ (by simp)) (sf_weight_one_evalCh c _ (by simp)) s).symm
  simp_rw [this]
  rw [sf_sum_pr_eq_mass _ T hT, sf_mass_single U]

theorem sf_sum_C_le (U : LowUnitary qs) (c : MLowGate) (ρ : Record) (χ : qs.State)
    (T : Finset Record) : ∑ r ∈ T, ‖sf_C c ρ r χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := by
  simp_rw [← sf_pr_single]
  have := sf_sum_pr_le_mass (sf_Nn_single c ρ χ) T
  rwa [sf_mass_single U] at this

theorem sf_leaf_est (U : LowUnitary qs) (c : MLowGate) (ρ : Record) (φ φ' : qs.State)
    (m t : ℝ) (hφ : ‖φ‖ ≤ m) (hφ' : ‖φ'‖ ≤ m) (ht : ‖φ - φ'‖ ≤ t) (T : Finset Record) :
    ∑ r ∈ T, |‖sf_C c ρ r φ‖ ^ 2 - ‖sf_C c ρ r φ'‖ ^ 2| ≤ 2 * t * m := by
  set x : Record → ℝ := fun r => ‖sf_C c ρ r φ‖ with hx
  set y : Record → ℝ := fun r => ‖sf_C c ρ r φ'‖ with hy
  set z : Record → ℝ := fun r => ‖sf_C c ρ r (φ - φ')‖ with hz
  have hm : 0 ≤ m := le_trans (norm_nonneg _) hφ
  have ht0 : 0 ≤ t := le_trans (norm_nonneg _) ht
  have h1 : ∀ r, |x r ^ 2 - y r ^ 2| ≤ z r * (x r + y r) := by
    intro r
    have e : |x r ^ 2 - y r ^ 2| = |x r - y r| * (x r + y r) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      show _ = _
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have := abs_norm_sub_norm_le (sf_C c ρ r φ) (sf_C c ρ r φ')
    simpa [hx, hy, hz, sf_C_sub] using this
  have hS := Finset.sum_mul_sq_le_sq_mul_sq T z (fun r => x r + y r)
  have hz2 : ∑ r ∈ T, z r ^ 2 ≤ t ^ 2 := by
    calc ∑ r ∈ T, z r ^ 2 ≤ ‖φ - φ'‖ ^ 2 := sf_sum_C_le U c ρ _ T
      _ ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hxy : ∑ r ∈ T, (x r + y r) ^ 2 ≤ 4 * m ^ 2 := by
    have a1 : ∑ r ∈ T, x r ^ 2 ≤ m ^ 2 :=
      (sf_sum_C_le U c ρ φ T).trans (pow_le_pow_left₀ (norm_nonneg _) hφ 2)
    have a2 : ∑ r ∈ T, y r ^ 2 ≤ m ^ 2 :=
      (sf_sum_C_le U c ρ φ' T).trans (pow_le_pow_left₀ (norm_nonneg _) hφ' 2)
    calc ∑ r ∈ T, (x r + y r) ^ 2 ≤ ∑ r ∈ T, (2 * x r ^ 2 + 2 * y r ^ 2) :=
          Finset.sum_le_sum (fun r _ => by nlinarith [sq_nonneg (x r - y r)])
      _ = 2 * ∑ r ∈ T, x r ^ 2 + 2 * ∑ r ∈ T, y r ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * m ^ 2 := by linarith
  have hsq : (∑ r ∈ T, z r * (x r + y r)) ^ 2 ≤ (2 * t * m) ^ 2 := by
    calc _ ≤ (∑ r ∈ T, z r ^ 2) * ∑ r ∈ T, (x r + y r) ^ 2 := hS
      _ ≤ t ^ 2 * (4 * m ^ 2) :=
          mul_le_mul hz2 hxy (Finset.sum_nonneg (fun r _ => sq_nonneg _)) (sq_nonneg _)
      _ = (2 * t * m) ^ 2 := by ring
  have hS0 : ∑ r ∈ T, z r * (x r + y r) ≤ 2 * t * m :=
    abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  exact (Finset.sum_le_sum (fun r _ => h1 r)).trans hS0

/-- Isometry of the record readout: `∑_s ‖C_s^ρ φ‖² = ‖φ‖²` for the test circuit `c` run from
record `ρ`; `C_s^ρ φ` is the component at `s` of `evalCh c [⟨1, ρ, φ⟩]`. -/
theorem sf_comp_sum_sq (U : LowUnitary qs) (c : MLowGate) (ρ : Record) (φ : qs.State)
    (T : Finset Record) (hT : ∀ l ∈ evalCh c [⟨1, ρ, φ⟩], l.rcd ∈ T) :
    ∑ s ∈ T, ‖(evalCh c [⟨1, ρ, φ⟩]).comp s‖ ^ 2 = ‖φ‖ ^ 2 :=
  sf_comp_sum_sq_aux U c ρ φ T hT

/-! ## The unitary-stage estimate -/
theorem sf_pr_leaf (c : MLowGate) (w : ℚ) (ρ r : Record) (φ : qs.State) :
    (evalCh c [⟨w, ρ, φ⟩]).pr r = w * ‖sf_C c ρ r φ‖ ^ 2 := by
  have : ([⟨w, ρ, φ⟩] : Branch qs) = scaleW w [⟨1, ρ, φ⟩] := by simp [scaleW]
  rw [this, sf_evalCh_scaleW, sf_pr_scaleW, sf_pr_single]

theorem sf_uni_claim (U : LowUnitary qs) {ε : ℚ} {u û : LowGate} (h : OpNormErr qs ε u û)
    (c : MLowGate) (T : Finset Record) :
    ∀ (b : Branch qs), b.Nn →
    ∑ r ∈ T, |(evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r|
      ≤ 2 * ε * b.mass := by
  intro b
  induction b with
  | nil => intro _; simp [evalCh, sf_evalCh_nil, sf_pr_nil, Branch.mass]
  | cons l b ih =>
    intro hb
    have hl := hb l (by simp)
    have ih' := ih (fun x hx => hb x (by simp [hx]))
    have e1 : ∀ v : LowGate, evalCh (.unitary v) (l :: b)
        = ⟨l.w, l.rcd, LowerGateClass.evalL v l.st⟩ :: evalCh (.unitary v) b := fun v => rfl
    have key : ∀ v : LowGate, evalCh c (evalCh (.unitary v) (l :: b))
        = evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL v l.st⟩] ++ evalCh c (evalCh (.unitary v) b) :=
      fun v => by rw [e1 v]; exact sf_evalCh_cons c _ _
    simp only [key, sf_pr_append]
    have hhead : ∑ r ∈ T, |(evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r|
        ≤ l.w * (2 * ε * ‖l.st‖ ^ 2) := by
      simp_rw [sf_pr_leaf, ← mul_sub, abs_mul, abs_of_nonneg (Rat.cast_nonneg.2 hl : (0:ℝ) ≤ l.w)]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.2 hl)
      have := sf_leaf_est U c l.rcd (LowerGateClass.evalL u l.st) (LowerGateClass.evalL û l.st)
        ‖l.st‖ (ε * ‖l.st‖) (U.norm_eval _ _).le (U.norm_eval _ _).le (h l.st) T
      linarith
    have hsum : ∑ r ∈ T, |((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          + (evalCh c (evalCh (.unitary u) b)).pr r)
          - ((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r
          + (evalCh c (evalCh (.unitary û) b)).pr r)|
        ≤ ∑ r ∈ T, (|(evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r|
          + |(evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r|) := by
      apply Finset.sum_le_sum; intro r _
      calc _ = |((evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL u l.st⟩]).pr r
          - (evalCh c [⟨l.w, l.rcd, LowerGateClass.evalL û l.st⟩]).pr r)
          + ((evalCh c (evalCh (.unitary u) b)).pr r - (evalCh c (evalCh (.unitary û) b)).pr r)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [Finset.sum_add_distrib] at hsum
    rw [sf_mass_cons]
    have : (l.w : ℝ) * (2 * ε * ‖l.st‖ ^ 2) + 2 * ε * Branch.mass b
        = 2 * ε * ((l.w : ℝ) * ‖l.st‖ ^ 2 + Branch.mass b) := by ring
    linarith

theorem sf_uni_step_aux (U : LowUnitary qs) {ε : ℚ} {u û : LowGate} (h : OpNormErr qs ε u û)
    (b : Branch qs) (hb : b.Nn) (c : MLowGate) :
    tvB (evalCh c (evalCh (.unitary u) b)) (evalCh c (evalCh (.unitary û) b)) ≤ ε * b.mass := by
  unfold tvB
  have := sf_uni_claim U h c
    ((evalCh c (evalCh (.unitary u) b)).map (·.rcd) ++ (evalCh c (evalCh (.unitary û) b)).map (·.rcd)).toFinset b hb
  linarith

theorem sf_uni_step (U : LowUnitary qs) {ε : ℚ} {u û : LowGate} (h : OpNormErr qs ε u û)
    (b : Branch qs) (hb : b.Nn) (c : MLowGate) :
    tvB (evalCh c (evalCh (.unitary u) b)) (evalCh c (evalCh (.unitary û) b)) ≤ ε * b.mass :=
  sf_uni_step_aux U h b hb c

/-! ## Sequential composition of ledgers -/
theorem sf_stage_step (U : LowUnitary qs) (s : ChStage qs) (b : Branch qs) (hb : b.Nn) (c : MLowGate) :
    tvB (evalCh c (evalCh s.act b)) (evalCh c (evalCh s.ideal b)) ≤ (s.eps + s.kap) * b.mass := by
  cases s with
  | uni u û ε h =>
    simpa [ChStage.act, ChStage.ideal, ChStage.eps, ChStage.kap] using sf_uni_step U h b hb c
  | ins g ĝ κ h =>
    simpa [ChStage.act, ChStage.ideal, ChStage.eps, ChStage.kap] using h b c hb

theorem sf_eps_nonneg_of_nonzero (s : ChStage qs) (ψ : qs.State) (hψ : ψ ≠ 0)
    (hs : ∃ u û ε h, s = ChStage.uni u û ε h ∧ ψ = ψ) : 0 ≤ s.eps := by
  obtain ⟨u, û, ε, h, rfl, _⟩ := hs
  simp only [ChStage.eps]
  have h1 := h ψ
  have h2 : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
  by_contra hneg
  push_neg at hneg
  have : (ε : ℝ) < 0 := by exact_mod_cast hneg
  nlinarith [norm_nonneg (LowerGateClass.evalL (qs := qs) u ψ - LowerGateClass.evalL (qs := qs) û ψ)]

theorem sf_seq_sharp (U : LowUnitary qs) (st : List (ChStage qs)) :
    ∀ (b : Branch qs), b.Nn →
      tvB (runCh (st.map ChStage.act) b) (runCh (st.map ChStage.ideal) b)
        ≤ (sumEps st + sumKap st) * b.mass := by
  induction st with
  | nil =>
    intro b _
    simp [sf_runCh_nil, sf_tvB_self, sumEps, sumKap]
  | cons s st ih =>
    intro b hb
    have hb1 : (evalCh s.act b).Nn := sf_Nn_evalCh hb
    have hm1 : (evalCh s.act b).mass = b.mass := evalCh_mass U _ _
    have hR : ∀ x : Branch qs, runCh (st.map ChStage.ideal) x
        = evalCh (sf_seqTo (st.map ChStage.ideal) (.unitary .id)) x := by
      intro x; rw [← sf_evalCh_runCh, sf_evalCh_id]
    have h1 := ih (evalCh s.act b) hb1
    rw [hm1] at h1
    have h2 := sf_stage_step U s b hb (sf_seqTo (st.map ChStage.ideal) (.unitary .id))
    rw [← hR, ← hR] at h2
    have h3 := sf_tvB_triangle (runCh (st.map ChStage.act) (evalCh s.act b))
      (runCh (st.map ChStage.ideal) (evalCh s.act b)) (runCh (st.map ChStage.ideal) (evalCh s.ideal b))
    simp only [List.map_cons, sf_runCh_cons]
    have e1 : sumEps (s :: st) = s.eps + sumEps st := by simp [sumEps]
    have e2 : sumKap (s :: st) = s.kap + sumKap st := by simp [sumKap]
    rw [e1, e2]
    push_cast
    nlinarith

/-- **C2s.** -/
theorem channel_seq_tv_add_sharp (U : LowUnitary qs) (st : List (ChStage qs)) (b : Branch qs)
    (hb : b.Nn) (hε : ∀ s ∈ st, 0 ≤ s.eps) :
    tvB (runCh (st.map ChStage.act) b) (runCh (st.map ChStage.ideal) b)
      ≤ (sumEps st + sumKap st) * b.mass := sf_seq_sharp U st b hb

theorem sf_opNormErr_nonneg {ε : ℚ} {u û : LowGate} (h : OpNormErr qs ε u û) : 0 ≤ ε := by
  have h1 := h (qs.ket RegEncoding.zero)
  rw [ket_norm_one] at h1
  have := norm_nonneg (LowerGateClass.evalL (qs := qs) u (qs.ket RegEncoding.zero)
    - LowerGateClass.evalL (qs := qs) û (qs.ket RegEncoding.zero))
  have : (0 : ℝ) ≤ ε := by linarith
  exact_mod_cast this

theorem sf_eps_nonneg (s : ChStage qs) : 0 ≤ s.eps := by
  cases s with
  | uni u û ε h => exact sf_opNormErr_nonneg h
  | ins g ĝ κ h => exact le_refl _

theorem sf_sumEps_nonneg (st : List (ChStage qs)) : 0 ≤ sumEps st := by
  unfold sumEps
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
  exact sf_eps_nonneg s

/-- **C2.** -/
theorem channel_seq_tv_add (U : LowUnitary qs) (st : List (ChStage qs)) (b : Branch qs)
    (hb : b.Nn) :
    tvB (runCh (st.map ChStage.act) b) (runCh (st.map ChStage.ideal) b)
      ≤ (2 * sumEps st + sumKap st) * b.mass := by
  have h := sf_seq_sharp U st b hb
  have h0 : (0 : ℝ) ≤ (sumEps st : ℝ) := by exact_mod_cast sf_sumEps_nonneg st
  have := mul_nonneg h0 (sf_mass_nonneg hb)
  push_cast at h ⊢
  nlinarith

/-- **C2L.** -/
theorem channel_seq_L1 (U : LowUnitary qs) (st : List (ChStage qs)) (b : Branch qs)
    (hb : b.Nn) (hε : ∀ s ∈ st, 0 ≤ s.eps) :
    2 * tvB (runCh (st.map ChStage.act) b) (runCh (st.map ChStage.ideal) b)
      ≤ (2 * sumEps st + 2 * sumKap st) * b.mass := by
  have h := sf_seq_sharp U st b hb
  push_cast at h ⊢
  nlinarith

/-! ## Expected T is linear under composition -/
/-- **C3.** -/
theorem channel_expected_t_linear (E : CostEnv) (L : Finset ℕ) {c₁ c₂ : Cost} {a b : MLowGate}
    (h₁ : Sat E L c₁ a) (h₂ : Sat E (MLowGate.after a L) c₂ b) :
    tExactOf E (.seq a b) = tExactOf E a + tExactOf E b ∧
    (Cost.seq c₁ c₂).tExact = c₁.tExact + c₂.tExact ∧
    Sat E L (Cost.seq c₁ c₂) (.seq a b) := by
  refine ⟨?_, Cost.seq_tExact c₁ c₂, conn_seq h₁ h₂⟩
  simp only [tExactOf, toffoliCount_seq, rotationAnglesM_seq, Multiset.map_add, Multiset.sum_add]
  push_cast; ring

/-- **C3r.** Interpretation: for any two `Cost`s with `tExact = 5/2` and `7/2`, the composite has
`tExact = 6`, its root ceiling is `6`, and per-node ceilings would add to `7`. -/
theorem channel_expected_t_review_case (c₁ c₂ : Cost) (h₁ : c₁.tExact = 5 / 2)
    (h₂ : c₂.tExact = 7 / 2) :
    (Cost.seq c₁ c₂).tExact = 6 ∧ ⌈(Cost.seq c₁ c₂).tExact⌉ = 6 ∧
      ⌈c₁.tExact⌉ + ⌈c₂.tExact⌉ = 7 := by
  have e : (Cost.seq c₁ c₂).tExact = 6 := by rw [Cost.seq_tExact, h₁, h₂]; norm_num
  refine ⟨e, ?_, ?_⟩
  · rw [e]; norm_num
  · rw [h₁, h₂]; norm_num [Int.ceil_eq_iff]

/-! ## Measured circuits are not coherent -/
/-- **C5.** -/
theorem measured_not_coherent (g : MLowGate) (h : hasMeas g = true) : coherentM g = false := by
  induction g with
  | unitary u => simp [hasMeas] at h
  | seq a b iha ihb =>
    simp only [hasMeas, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [coherentM, iha h]
    · simp [coherentM, ihb h]
  | measureReset q => rfl
  | ffPhase q j => rfl

/-- **C5c.** -/
theorem contract_measured_not_coherent (E : CostEnv) (c : CoreContract) (H : Honours E c)
    (h : hasMeas c.den = true) :
    c.coherent = false ∧ c.adjointable = false ∧ adjM c.den = none := by
  have hnc : coherentM c.den = false := measured_not_coherent _ h
  have hc : c.coherent = false := by
    by_contra hne
    have h1 : c.coherent = true := by simpa using hne
    have := H.coherent_spec h1
    simp [hnc] at this
  have ha : c.adjointable = false := by
    by_contra hne
    have h1 : c.adjointable = true := by simpa using hne
    have := (H.adjointable_spec h1).1
    simp [hc] at this
  exact ⟨hc, ha, adjM_eq_none_of_not_coherent c.den hnc⟩

/-! ## Exact sampling -/
/-- **C4a.** -/
theorem sf_cum_split (s : SamplingSite) (j : Fin s.n) :
    (∑ i : Fin s.n, if i ≤ j then s.cnt i else 0) =
      (∑ i : Fin s.n, if i < j then s.cnt i else 0) + s.cnt j := by
  have e : s.cnt j = ∑ i : Fin s.n, if i = j then s.cnt i else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.le, h.ne]
  · subst h; simp
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

theorem sf_cum_last (s : SamplingSite) :
    (∑ i : Fin s.n, if i ≤ ⟨s.n - 1, by have := s.hn; omega⟩ then s.cnt i else 0) = 2 ^ s.B := by
  rw [← s.hsum]
  apply Finset.sum_congr rfl
  intro i _
  have : i ≤ (⟨s.n - 1, by have := s.hn; omega⟩ : Fin s.n) := by
    rw [Fin.le_def]; have := i.2; simp; omega
  simp [this]

theorem sf_pick_spec (s : SamplingSite) {u : ℕ} (hu : u < 2 ^ s.B) {j : Fin s.n}
    (h : s.pick u = j) :
    u < (∑ i : Fin s.n, if i ≤ j then s.cnt i else 0) ∧
      ∀ i < j, (∑ k : Fin s.n, if k ≤ i then s.cnt k else 0) ≤ u := by
  unfold SamplingSite.pick at h
  split at h
  · rename_i j' hj'
    have h' := h
    rw [List.find?_eq_some_iff_getElem] at hj'
    obtain ⟨hp, idx, hidx, hget, hbefore⟩ := hj'
    simp only [decide_eq_true_eq] at hp
    have hj : j' = j := h
    subst hj
    refine ⟨hp, ?_⟩
    intro i hi
    have hidx2 : idx < s.n := by simpa using hidx
    have hv : j'.val = idx := by
      have := List.getElem_finRange (n := s.n) (i := idx) (h := hidx)
      rw [this] at hget
      have := congrArg Fin.val hget
      simpa using this.symm
    have hlt : i.val < idx := by have := Fin.lt_def.1 hi; omega
    have := hbefore i.val hlt
    have hl : (List.finRange s.n)[i.val]'(by simpa using i.2) = i := by
      rw [List.getElem_finRange]; rfl
    rw [hl] at this
    simpa using this
  · rename_i hn
    rw [List.find?_eq_none] at hn
    exfalso
    have := hn ⟨s.n - 1, by have := s.hn; omega⟩ (List.mem_finRange _)
    rw [sf_cum_last] at this
    simp at this; omega

theorem sf_lo_le (s : SamplingSite) {u : ℕ} {j : Fin s.n}
    (h : ∀ i < j, (∑ k : Fin s.n, if k ≤ i then s.cnt k else 0) ≤ u) :
    (∑ i : Fin s.n, if i < j then s.cnt i else 0) ≤ u := by
  by_cases hj : j.val = 0
  · have : (∑ i : Fin s.n, if i < j then s.cnt i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : ¬ i < j := by rw [Fin.lt_def]; omega
      simp [this]
    omega
  · have hi : (⟨j.val - 1, by have := j.2; omega⟩ : Fin s.n) < j := by
      rw [Fin.lt_def]; simp; omega
    refine le_trans (le_of_eq ?_) (h _ hi)
    apply Finset.sum_congr rfl
    intro k _
    have : k < j ↔ k ≤ (⟨j.val - 1, by have := j.2; omega⟩ : Fin s.n) := by
      rw [Fin.lt_def, Fin.le_def]; simp; omega
    simp [this]

theorem SamplingSite.card_pick (s : SamplingSite) (j : Fin s.n) :
    ((Finset.range (2 ^ s.B)).filter (fun u => s.pick u = j)).card = s.cnt j := by
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin s.n)),
      ((Finset.range (2 ^ s.B)).filter (fun u => s.pick u = j)).card ≤ s.cnt j := by
    intro j _
    have hsub : (Finset.range (2 ^ s.B)).filter (fun u => s.pick u = j) ⊆
        Finset.Ico (∑ i : Fin s.n, if i < j then s.cnt i else 0)
          ((∑ i : Fin s.n, if i < j then s.cnt i else 0) + s.cnt j) := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨h1, h2⟩ := sf_pick_spec s hu.1 hu.2
      rw [sf_cum_split] at h1
      rw [Finset.mem_Ico]
      exact ⟨sf_lo_le s h2, h1⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hsum : ∑ j, ((Finset.range (2 ^ s.B)).filter (fun u => s.pick u = j)).card
      = ∑ j, s.cnt j := by
    have := (Finset.card_eq_sum_card_fiberwise (f := s.pick) (s := Finset.range (2 ^ s.B))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    rw [Finset.card_range] at this
    rw [s.hsum]; exact this.symm
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum j (Finset.mem_univ _)

theorem sf_weight_nn (s : SamplingSite) (j : Fin s.n) : 0 ≤ s.weight j := by
  unfold SamplingSite.weight; positivity

theorem sf_weight_sum (s : SamplingSite) : ∑ j, s.weight j = 1 := by
  unfold SamplingSite.weight
  rw [← Finset.sum_div]
  have : (∑ j, (s.cnt j : ℚ)) = 2 ^ s.B := by
    have := congrArg (fun n : ℕ => (n : ℚ)) s.hsum
    simpa using this
  rw [this]; exact div_self (by positivity)

theorem sf_mu_zero_outside {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite)
    (hI : IndepPerSite D S) (k : Fin K) (ω : D.Ω) (h : ¬ D.d k ω < 2 ^ (S k).B) : D.μ ω = 0 := by
  have h1 := hI.1 k (D.d k ω)
  rw [if_neg h] at h1
  unfold DrawModel.marg at h1
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => by
    split_ifs
    · exact D.μ_nn ω'
    · exact le_rfl)).1 h1 ω (Finset.mem_univ _)
  simpa using this

theorem sf_marg_fibre {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite)
    (hI : IndepPerSite D S) (k : Fin K) (j : Fin (S k).n) :
    ∑ x ∈ (Finset.range (2 ^ (S k).B)).filter (fun u => (S k).pick u = j), D.marg k x
      = (S k).weight j := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ) / 2 ^ (S k).B) (fun x hx => by
    rw [hI.1 k x, if_pos (Finset.mem_range.1 (Finset.mem_filter.1 hx).1)])]
  rw [Finset.sum_const, SamplingSite.card_pick]
  unfold SamplingSite.weight
  rw [nsmul_eq_mul]; ring

/-- **C4c.** -/
theorem sampling_law_exact {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite)
    (hI : IndepPerSite D S) (k : Fin K) (j : Fin (S k).n) :
    (∑ ω, if (S k).pick (D.d k ω) = j then D.μ ω else 0) = (S k).weight j := by
  rw [← sf_marg_fibre D S hI k j]
  have pt : ∀ ω : D.Ω, (if (S k).pick (D.d k ω) = j then D.μ ω else 0) =
      ∑ x ∈ (Finset.range (2 ^ (S k).B)).filter (fun u => (S k).pick u = j),
        if D.d k ω = x then D.μ ω else 0 := by
    intro ω
    by_cases hlt : D.d k ω < 2 ^ (S k).B
    · rw [Finset.sum_ite_eq]
      by_cases hp : (S k).pick (D.d k ω) = j
      · rw [if_pos hp, if_pos]; simp [hlt, hp]
      · rw [if_neg hp, if_neg]; simp [hp]
    · rw [sf_mu_zero_outside D S hI k ω hlt]; simp
  rw [Finset.sum_congr rfl (fun ω _ => pt ω), Finset.sum_comm]
  rfl

theorem sf_pick_law {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite) (hI : IndepPerSite D S)
    (σ : ∀ k, Fin (S k).n) :
    (∑ ω, if (∀ k, (S k).pick (D.d k ω) = σ k) then D.μ ω else 0) = ∏ k, (S k).weight (σ k) := by
  classical
  let F : ∀ k, Finset ℕ := fun k => (Finset.range (2 ^ (S k).B)).filter (fun u => (S k).pick u = σ k)
  have pt : ∀ ω : D.Ω, (if (∀ k, (S k).pick (D.d k ω) = σ k) then D.μ ω else 0) =
      ∑ x ∈ Fintype.piFinset F, if (∀ k, D.d k ω = x k) then D.μ ω else 0 := by
    intro ω
    by_cases h0 : D.μ ω = 0
    · simp [h0]
    · have hlt : ∀ k, D.d k ω < 2 ^ (S k).B := fun k => by
        by_contra hh; exact h0 (sf_mu_zero_outside D S hI k ω hh)
      have e : ∀ x : Fin K → ℕ, (∀ k, D.d k ω = x k) ↔ (fun k => D.d k ω) = x := by
        intro x; exact (funext_iff).symm
      simp_rw [e]
      rw [Finset.sum_ite_eq]
      by_cases hp : ∀ k, (S k).pick (D.d k ω) = σ k
      · rw [if_pos hp, if_pos]
        rw [Fintype.mem_piFinset]
        intro k
        simp [F, hlt k, hp k]
      · rw [if_neg hp, if_neg]
        rw [Fintype.mem_piFinset]
        intro hh
        apply hp; intro k
        have := hh k
        simp [F] at this
        exact this.2
  rw [Finset.sum_congr rfl (fun ω _ => pt ω), Finset.sum_comm]
  have : ∀ x ∈ Fintype.piFinset F, (∑ ω, if (∀ k, D.d k ω = x k) then D.μ ω else 0) =
      ∏ k, D.marg k (x k) := fun x _ => hI.2 x
  rw [Finset.sum_congr rfl this, ← Finset.prod_univ_sum (fun k => F k) (fun k y => D.marg k y)]
  exact Finset.prod_congr rfl (fun k _ => sf_marg_fibre D S hI k (σ k))

/-- **C4neg.** -/
theorem not_indepPerSite_shared (S : Fin 2 → SamplingSite) (hS : ∀ k, (S k).B = 2) :
    ¬ IndepPerSite sharedD S := by
  rintro ⟨h1, h2⟩
  have h := h2 ![0, 1]
  have hl : sharedD.law ![0, 1] = 0 := by
    unfold DrawModel.law
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg]
    intro hh
    have a := hh 0
    have b := hh 1
    simp [sharedD] at a b
    omega
  rw [hl, Fin.prod_univ_two, h1, h1, hS 0, hS 1] at h
  simp at h

/-! ## Mixture algebra -/
theorem sf_mass_flatMap {ι : Type} (L : List ι) (F : ι → Branch qs) :
    Branch.mass (L.flatMap F) = (L.map fun i => (F i).mass).sum := by
  induction L with
  | nil => simp [Branch.mass]
  | cons a L ih => simp [List.flatMap_cons, sf_mass_append, ih]

theorem sf_Nn_scaleW {w : ℚ} (hw : 0 ≤ w) {b : Branch qs} (hb : b.Nn) : (scaleW w b).Nn := by
  intro l hl
  obtain ⟨l0, h0, rfl⟩ := List.mem_map.1 hl
  exact mul_nonneg hw (hb l0 h0)

theorem sf_mixStep_Nn (s : SamplingSite) {b : Branch qs} (hb : b.Nn) : (mixStep s b).Nn := by
  intro l hl
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hl
  exact sf_Nn_scaleW (sf_weight_nn s j) (sf_Nn_evalCh hb) l hj

theorem sf_mixStep_mass (U : LowUnitary qs) (s : SamplingSite) (b : Branch qs) :
    (mixStep s b).mass = b.mass := by
  unfold mixStep
  rw [sf_mass_flatMap]
  simp_rw [sf_mass_scaleW, evalCh_mass U]
  have : ∑ j, (s.weight j : ℝ) = 1 := by exact_mod_cast sf_weight_sum s
  rw [Fin.sum_univ_def] at this
  have h2 : (List.map (fun j => (s.weight j : ℝ) * b.mass) (List.finRange s.n)).sum
      = (List.map (fun j => (s.weight j : ℝ)) (List.finRange s.n)).sum * b.mass := by
    rw [List.sum_map_mul_right]
  rw [h2, this, one_mul]

theorem sf_mixStep_pr (s : SamplingSite) (b : Branch qs) (c : MLowGate) (r : Record) :
    (evalCh c (mixStep s b)).pr r
      = ∑ j, (s.weight j : ℝ) * (evalCh c (evalCh (s.circ j) b)).pr r := by
  unfold mixStep
  rw [sf_evalCh_flatMap, sf_pr_flatMap, Fin.sum_univ_def]
  simp_rw [sf_evalCh_scaleW, sf_pr_scaleW]

theorem sf_mixRun_Nn {K : ℕ} (S : Fin K → SamplingSite) {b : Branch qs} (hb : b.Nn) : (mixRun S b).Nn := by
  unfold mixRun
  have : ∀ (ks : List (Fin K)) (x : Branch qs), x.Nn → (ks.foldl (fun b k => mixStep (S k) b) x).Nn := by
    intro ks
    induction ks with
    | nil => intro x hx; exact hx
    | cons k ks ih => intro x hx; exact ih _ (sf_mixStep_Nn _ hx)
  exact this _ _ hb

theorem sf_mixRun_mass (U : LowUnitary qs) {K : ℕ} (S : Fin K → SamplingSite) (b : Branch qs) :
    (mixRun S b).mass = b.mass := by
  unfold mixRun
  have : ∀ (ks : List (Fin K)) (x : Branch qs), (ks.foldl (fun b k => mixStep (S k) b) x).mass = x.mass := by
    intro ks
    induction ks with
    | nil => intro x; rfl
    | cons k ks ih => intro x; rw [List.foldl_cons, ih, sf_mixStep_mass U]
  exact this _ _

theorem sf_mixClose_sharp_aux (U : LowUnitary qs) (s : SamplingSite) (û : LowGate)
    (u : Fin s.n → LowGate) (hû : s.ideal = .unitary û) (hu : ∀ j, s.circ j = .unitary (u j))
    (ε : Fin s.n → ℚ) (hε : ∀ j, OpNormErr qs (ε j) (u j) û) :
    MixClose qs (∑ j, s.weight j * ε j) s := by
  intro b c hb
  rw [hû]
  have hmix : evalCh c (mixStep s b)
      = (List.finRange s.n).flatMap fun j => scaleW (s.weight j) (evalCh c (evalCh (s.circ j) b)) := by
    unfold mixStep; rw [sf_evalCh_flatMap]; simp_rw [sf_evalCh_scaleW]
  rw [hmix]
  have hsum : ((List.finRange s.n).map s.weight).sum = 1 := by
    rw [← Fin.sum_univ_def]; exact sf_weight_sum s
  have h1 := sf_tvB_flatMap_le (List.finRange s.n) s.weight
    (fun j => evalCh c (evalCh (s.circ j) b)) (evalCh c (evalCh (.unitary û) b))
    (fun j _ => sf_weight_nn s j) hsum
    (fun j _ => sf_Nn_evalCh (sf_Nn_evalCh hb)) (sf_Nn_evalCh (sf_Nn_evalCh hb))
  refine h1.trans ?_
  have h2 : ∀ j, (s.weight j : ℝ) * tvB (evalCh c (evalCh (s.circ j) b)) (evalCh c (evalCh (.unitary û) b))
      ≤ (s.weight j : ℝ) * ((ε j : ℝ) * b.mass) := by
    intro j
    apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.2 (sf_weight_nn s j))
    rw [hu j]; exact sf_uni_step U (hε j) b hb c
  have h3 : ((List.finRange s.n).map fun j => (s.weight j : ℝ) *
      tvB (evalCh c (evalCh (s.circ j) b)) (evalCh c (evalCh (.unitary û) b))).sum
      ≤ ∑ j, (s.weight j : ℝ) * ((ε j : ℝ) * b.mass) := by
    rw [Fin.sum_univ_def]
    exact List.sum_le_sum (fun j _ => h2 j)
  refine h3.trans (le_of_eq ?_)
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **C4b, sharp (constant `1`).** -/
theorem mixClose_of_opNorm_sharp (U : LowUnitary qs) (s : SamplingSite) (û : LowGate)
    (u : Fin s.n → LowGate) (hû : s.ideal = .unitary û) (hu : ∀ j, s.circ j = .unitary (u j))
    (ε : Fin s.n → ℚ) (hε : ∀ j, OpNormErr qs (ε j) (u j) û) :
    MixClose qs (∑ j, s.weight j * ε j) s :=
  sf_mixClose_sharp_aux U s û u hû hu ε hε

/-- **C4b (constant `2`).** -/
theorem mixClose_of_opNorm (U : LowUnitary qs) (s : SamplingSite) (û : LowGate)
    (u : Fin s.n → LowGate) (hû : s.ideal = .unitary û) (hu : ∀ j, s.circ j = .unitary (u j))
    (ε : Fin s.n → ℚ) (hε : ∀ j, OpNormErr qs (ε j) (u j) û) (hε0 : ∀ j, 0 ≤ ε j) :
    MixClose qs (2 * ∑ j, s.weight j * ε j) s := by
  intro b c hb
  have h := mixClose_of_opNorm_sharp U s û u hû hu ε hε b c hb
  have h0 : (0 : ℚ) ≤ ∑ j, s.weight j * ε j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (sf_weight_nn s j) (hε0 j))
  have h0' : (0 : ℝ) ≤ ((∑ j, s.weight j * ε j : ℚ) : ℝ) := by exact_mod_cast h0
  have := mul_nonneg h0' (sf_mass_nonneg hb)
  push_cast at h this ⊢
  nlinarith

theorem sf_mix_hybrid_list (U : LowUnitary qs) {K : ℕ} (S : Fin K → SamplingSite) (κ : Fin K → ℚ)
    (hκ : ∀ k, MixClose qs (κ k) (S k)) :
    ∀ (ks : List (Fin K)) (b : Branch qs) (c : MLowGate), b.Nn →
      tvB (evalCh c (ks.foldl (fun b k => mixStep (S k) b) b))
          (evalCh c (runCh (ks.map fun k => (S k).ideal) b))
        ≤ (ks.map fun k => (κ k : ℝ)).sum * b.mass := by
  intro ks
  induction ks with
  | nil => intro b c _; simp [sf_runCh_nil, sf_tvB_self]
  | cons k ks ih =>
    intro b c hb
    have hb' : (mixStep (S k) b).Nn := sf_mixStep_Nn _ hb
    have hm : (mixStep (S k) b).mass = b.mass := sf_mixStep_mass U _ _
    have h1 := ih (mixStep (S k) b) c hb'
    rw [hm] at h1
    have h2 := hκ k b (sf_seqTo (ks.map fun k => (S k).ideal) c) hb
    rw [← sf_evalCh_runCh, ← sf_evalCh_runCh] at h2
    have h3 := sf_tvB_triangle (evalCh c ((ks.foldl (fun b k => mixStep (S k) b)) (mixStep (S k) b)))
      (evalCh c (runCh (ks.map fun k => (S k).ideal) (mixStep (S k) b)))
      (evalCh c (runCh (ks.map fun k => (S k).ideal) (evalCh (S k).ideal b)))
    simp only [List.foldl_cons, List.map_cons, sf_runCh_cons, List.sum_cons]
    push_cast
    nlinarith

theorem sf_mix_hybrid (U : LowUnitary qs) {K : ℕ} (S : Fin K → SamplingSite) (κ : Fin K → ℚ)
    (hκ : ∀ k, MixClose qs (κ k) (S k)) (b : Branch qs) (hb : b.Nn) (c : MLowGate) :
    tvB (evalCh c (mixRun S b)) (evalCh c (idealRun S b)) ≤ (∑ k, (κ k : ℝ)) * b.mass := by
  have h := sf_mix_hybrid_list U S κ hκ (List.finRange K) b c hb
  unfold mixRun idealRun
  rw [List.ofFn_eq_map, Fin.sum_univ_def]
  exact h

/-! ## The sampled run equals the mixture run (law level) -/
theorem sf_mixRun_zero (S : Fin 0 → SamplingSite) (b : Branch qs) : mixRun S b = b := by
  simp [mixRun]

theorem sf_mixRun_succ {K : ℕ} (S : Fin (K + 1) → SamplingSite) (b : Branch qs) :
    mixRun S b = mixStep (S (Fin.last K)) (mixRun (fun k : Fin K => S k.castSucc) b) := by
  unfold mixRun
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp

theorem sf_runCh_ofFn_succ {K : ℕ} (g : Fin (K + 1) → MLowGate) (b : Branch qs) :
    runCh (List.ofFn g) b = evalCh (g (Fin.last K)) (runCh (List.ofFn fun k : Fin K => g k.castSucc) b) := by
  unfold runCh
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp

theorem sf_sum_sel_succ {K : ℕ} (S : Fin (K + 1) → SamplingSite) (G : (∀ k, Fin (S k).n) → ℝ) :
    ∑ σ : (∀ k, Fin (S k).n), G σ
      = ∑ j : Fin (S (Fin.last K)).n, ∑ σ' : (∀ k : Fin K, Fin (S k.castSucc).n),
          G (Fin.snoc (α := fun k => Fin (S k).n) σ' j) := by
  rw [← (Fin.snocEquiv (fun k => Fin (S k).n)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sf_mixRun_expand : ∀ (K : ℕ) (S : Fin K → SamplingSite) (b : Branch qs) (c : MLowGate)
    (r : Record), (evalCh c (mixRun S b)).pr r
      = ∑ σ : (∀ k : Fin K, Fin (S k).n), (∏ k, ((S k).weight (σ k) : ℝ)) *
          (evalCh c (runCh (List.ofFn fun k => (S k).circ (σ k)) b)).pr r := by
  intro K
  induction K with
  | zero =>
    intro S b c r
    rw [sf_mixRun_zero]
    simp [runCh]
  | succ K ih =>
    intro S b c r
    rw [sf_mixRun_succ, sf_mixStep_pr, sf_sum_sel_succ]
    apply Finset.sum_congr rfl
    intro j _
    have := ih (fun k => S k.castSucc) b (.seq ((S (Fin.last K)).circ j) c) r
    have e : (evalCh c (evalCh ((S (Fin.last K)).circ j) (mixRun (fun k : Fin K => S k.castSucc) b))).pr r
        = (evalCh (.seq ((S (Fin.last K)).circ j) c) (mixRun (fun k : Fin K => S k.castSucc) b)).pr r := rfl
    rw [e, this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ' _
    rw [Fin.prod_univ_castSucc, sf_runCh_ofFn_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    show _ = _
    rw [← mul_assoc, mul_comm ((S (Fin.last K)).weight j : ℝ)]
    rfl

theorem sf_sampled_expand {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite) (b : Branch qs)
    (c : MLowGate) (r : Record) :
    (evalCh c (sampledRun D S b)).pr r
      = ∑ ω, (D.μ ω : ℝ) *
          (evalCh c (runCh (List.ofFn fun k => (S k).circ ((S k).pick (D.d k ω))) b)).pr r := by
  unfold sampledRun
  rw [sf_evalCh_flatMap, sf_pr_flatMap]
  simp only [sf_evalCh_scaleW, sf_pr_scaleW]
  exact Finset.sum_map_toList _ _

theorem sf_sampled_eq_mix {K : ℕ} (D : DrawModel K) (S : Fin K → SamplingSite)
    (hI : IndepPerSite D S) (b : Branch qs) (c : MLowGate) (r : Record) :
    (evalCh c (sampledRun D S b)).pr r = (evalCh c (mixRun S b)).pr r := by
  classical
  rw [sf_sampled_expand, sf_mixRun_expand]
  let G : (∀ k, Fin (S k).n) → ℝ := fun σ =>
    (evalCh c (runCh (List.ofFn fun k => (S k).circ (σ k)) b)).pr r
  have hw : ∀ σ : (∀ k, Fin (S k).n), (∏ k, ((S k).weight (σ k) : ℝ)) =
      ∑ ω, if (∀ k, (S k).pick (D.d k ω) = σ k) then (D.μ ω : ℝ) else 0 := by
    intro σ
    have := congrArg (fun q : ℚ => (q : ℝ)) (sf_pick_law D S hI σ)
    simp only [Rat.cast_sum, Rat.cast_prod, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero] at this
    exact this.symm
  have step : ∀ ω : D.Ω, (D.μ ω : ℝ) * G (fun k => (S k).pick (D.d k ω)) =
      ∑ σ : (∀ k, Fin (S k).n),
        (if (∀ k, (S k).pick (D.d k ω) = σ k) then (D.μ ω : ℝ) else 0) * G σ := by
    intro ω
    have e : ∀ σ : (∀ k, Fin (S k).n), (∀ k, (S k).pick (D.d k ω) = σ k) ↔
        (fun k => (S k).pick (D.d k ω)) = σ := fun σ => (funext_iff).symm
    simp_rw [e]
    rw [Finset.sum_congr rfl (fun σ _ => by rw [ite_mul, zero_mul])]
    rw [Finset.sum_ite_eq]; simp
  show ∑ ω, (D.μ ω : ℝ) * G (fun k => (S k).pick (D.d k ω)) = ∑ σ, (∏ k, ((S k).weight (σ k) : ℝ)) * G σ
  rw [Finset.sum_congr rfl (fun ω _ => step ω), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hw σ, Finset.sum_mul]

theorem sf_tvB_congr_pr {b₁ b₂ b₃ b₄ : Branch qs} (h₁ : ∀ r, b₁.pr r = b₃.pr r)
    (h₂ : ∀ r, b₂.pr r = b₄.pr r) : tvB b₁ b₂ = tvB b₃ b₄ := by
  classical
  let T : Finset Record := (b₁.map (·.rcd) ++ b₂.map (·.rcd) ++ b₃.map (·.rcd) ++ b₄.map (·.rcd)).toFinset
  have m1 : ∀ l ∈ b₁, l.rcd ∈ T := fun l hl => by
    simp only [T, List.mem_toFinset, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl ⟨l, hl, rfl⟩))
  have m2 : ∀ l ∈ b₂, l.rcd ∈ T := fun l hl => by
    simp only [T, List.mem_toFinset, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have m3 : ∀ l ∈ b₃, l.rcd ∈ T := fun l hl => by
    simp only [T, List.mem_toFinset, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  have m4 : ∀ l ∈ b₄, l.rcd ∈ T := fun l hl => by
    simp only [T, List.mem_toFinset, List.mem_append, List.mem_map]; exact Or.inr ⟨l, hl, rfl⟩
  rw [sf_tvB_eq b₁ b₂ T m1 m2, sf_tvB_eq b₃ b₄ T m3 m4]
  simp only [h₁, h₂]

/-- **C4.** -/
theorem channel_mixture_fresh (U : LowUnitary qs) {K : ℕ} (D : DrawModel K)
    (S : Fin K → SamplingSite) (hI : IndepPerSite D S)
    (κ : Fin K → ℚ) (hκ : ∀ k, MixClose qs (κ k) (S k)) (b : Branch qs) (hb : b.Nn)
    (c : MLowGate) :
    tvB (evalCh c (sampledRun D S b)) (evalCh c (idealRun S b))
      ≤ (∑ k, κ k) * b.mass := by
  rw [sf_tvB_congr_pr (b₃ := evalCh c (mixRun S b)) (b₄ := evalCh c (idealRun S b))
    (fun r => sf_sampled_eq_mix D S hI b c r) (fun r => rfl)]
  have := sf_mix_hybrid U S κ hκ b hb c
  push_cast
  exact this

/-! ## The channel cost environment -/
theorem sf_ledgerTV_nil : ledgerTV [] = 0 := by simp [ledgerTV]

theorem sf_ledgerTV_append (e e' : List ErrorItem) :
    ledgerTV (e ++ e') = ledgerTV e + ledgerTV e' := by
  simp [ledgerTV, List.map_append, List.sum_append]

theorem sf_close_seq (U : LowUnitary qs) {κ₁ κ₂ : ℚ} {a a' b b' : MLowGate}
    (h₁ : Close qs κ₁ a a') (h₂ : Close qs κ₂ b b') : Close qs (κ₁ + κ₂) (.seq a b) (.seq a' b') := by
  intro x c hx
  have e1 := h₁ x (.seq b c) hx
  have e2 := h₂ (evalCh a' x) c (sf_Nn_evalCh hx)
  rw [evalCh_mass U] at e2
  have e3 := sf_tvB_triangle (evalCh c (evalCh b (evalCh a x))) (evalCh c (evalCh b (evalCh a' x)))
    (evalCh c (evalCh b' (evalCh a' x)))
  simp only [evalCh] at e1 e2 ⊢
  push_cast
  nlinarith

theorem sf_adjM_idealM (f : LowGate → LowGate) (fm : MLowGate → MLowGate) {a h : MLowGate}
    (ha : adjM a = some h) : adjM (idealM f fm a) = some (idealM f fm h) := by
  induction a generalizing h with
  | unitary g =>
    simp only [adjM, Option.some.injEq] at ha
    subst ha
    simp [idealM, adjM, idealLow]
  | seq a b iha ihb =>
    simp only [adjM] at ha
    cases hA : adjM a with
    | none => simp [hA] at ha
    | some a' =>
      cases hB : adjM b with
      | none => simp [hA, hB] at ha
      | some b' =>
        simp only [hA, hB, Option.some.injEq] at ha
        subst ha
        simp [idealM, adjM, iha hA, ihb hB]
  | measureReset q => simp [adjM] at ha
  | ffPhase q j => simp [adjM] at ha

theorem sf_adjM_inverse (U : LowUnitary qs) {a h : MLowGate} (ha : adjM a = some h) (b : Branch qs) :
    evalCh h (evalCh a b) = b ∧ evalCh a (evalCh h b) = b := by
  induction a generalizing h b with
  | unitary g =>
    simp only [adjM, Option.some.injEq] at ha
    subst ha
    constructor
    · simp [evalCh, Function.comp_def, LowerGateClass.evalL_adj_apply]
    · simp [evalCh, Function.comp_def, U.eval_adj]
  | seq a c iha ihc =>
    simp only [adjM] at ha
    split at ha
    · rename_i a' c' ha' hc'
      simp only [Option.some.injEq] at ha
      subst ha
      constructor
      · simp only [evalCh]
        rw [(ihc hc' _).1, (iha ha' _).1]
      · simp only [evalCh]
        rw [(iha ha' _).2, (ihc hc' _).2]
    · exact absurd ha (by simp)
  | measureReset q => simp [adjM] at ha
  | ffPhase q j => simp [adjM] at ha

/-- **C6a.** `errSound [] (.unitary .id)` at the channel `errSound`. -/
theorem channel_errSound_id (U : LowUnitary qs) (f : LowGate → LowGate) (fm : MLowGate → MLowGate) :
    Close qs (ledgerTV []) (.unitary .id) (idealM f fm (.unitary .id)) := by
  rw [sf_ledgerTV_nil]
  intro b c _
  simp [idealM, idealLow, sf_tvB_self]

/-- An ideal substitution that fixes every exact leaf fixes every exact gate: `idealLow` only
rebuilds `id`/`seq`/`adj` and maps each leaf by `f`. -/
theorem idealLow_of_exact {f : LowGate → LowGate} (hf : ∀ l, ExactLow l → f l = l) :
    ∀ {u : LowGate}, ExactLow u → idealLow f u = u := by
  intro u hu
  induction u with
  | id => rfl
  | seq a b iha ihb =>
    obtain ⟨ha, hb⟩ := exactLow_seq.mp hu
    simp only [idealLow, iha ha, ihb hb]
  | adj a ih => simp only [idealLow, ih (exactLow_adj.mp hu)]
  | _ => exact hf _ hu

/-- **C6a'.** `errSound [] (.unitary u)` at the channel `errSound`, for every exact `u`, when
the ideal substitution `f` fixes the exact leaves (an exactly realised `T`, `S` or `Z` phase is
its own ideal; an approximated rotation is not, and keeps its item). -/
theorem channel_errSound_exact (U : LowUnitary qs) {f : LowGate → LowGate}
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) {u : LowGate}
    (hu : ExactLow u) :
    Close qs (ledgerTV []) (.unitary u) (idealM f fm (.unitary u)) := by
  rw [sf_ledgerTV_nil]
  intro b c _
  simp [idealM, idealLow_of_exact hf hu, sf_tvB_self]

/-- **C6b.** -/
theorem channel_errSound_seq (U : LowUnitary qs) (f : LowGate → LowGate) (fm : MLowGate → MLowGate)
    {e e' : List ErrorItem} {a b : MLowGate}
    (ha : Close qs (ledgerTV e) a (idealM f fm a)) (hb : Close qs (ledgerTV e') b (idealM f fm b)) :
    Close qs (ledgerTV (e ++ e')) (.seq a b) (idealM f fm (.seq a b)) := by
  rw [sf_ledgerTV_append]
  exact sf_close_seq U ha hb

/-- **C6c.** -/
theorem channel_errSound_adj (U : LowUnitary qs) (f : LowGate → LowGate) (fm : MLowGate → MLowGate)
    {e : List ErrorItem} {a h : MLowGate}
    (ha : Close qs (ledgerTV e) a (idealM f fm a)) (hadj : adjM a = some h) :
    Close qs (ledgerTV e) h (idealM f fm h) := by
  intro x c hx
  have hadj' := sf_adjM_idealM f fm hadj
  have hw : (evalCh h x).Nn := sf_Nn_evalCh hx
  have hwm : (evalCh h x).mass = x.mass := evalCh_mass U _ _
  have i1 := (sf_adjM_inverse U hadj x).2
  have i2 := (sf_adjM_inverse U hadj' (evalCh h x)).1
  have := ha (evalCh h x) (.seq (idealM f fm h) c) hw
  simp only [evalCh] at this
  rw [i1, i2, hwm] at this
  rw [sf_tvB_comm]
  exact this

/-- **C6.** The channel cost environment: `errSound` is ledger-weighted half-diamond closeness to
the ideal skeleton. `f` is the ideal substitution of the synthesised leaves; `hf` says it fixes
every exact leaf (`ExactLow`), which is what makes `errSound_exact` hold. -/
noncomputable def channelCostEnv (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) : CostEnv :=
  { E₀ with
    errSound := fun e g => Close qs (ledgerTV e) g (idealM f fm g)
    errSound_id := channel_errSound_id U f fm
    errSound_exact := fun hu => channel_errSound_exact U fm hf hu
    errSound_seq := fun ha hb => channel_errSound_seq U f fm ha hb
    errSound_adj := fun ha hadj => channel_errSound_adj U f fm ha hadj }

/-- **C6d.** -/
theorem errSound_of_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) {u : LowGate} (h : OpNormErr qs ε u (idealLow f u)) :
    (channelCostEnv E₀ U f fm hf).errSound [⟨name, ErrUnit.OperatorNorm, ε⟩] (.unitary u) := by
  show Close qs (ledgerTV [⟨name, ErrUnit.OperatorNorm, ε⟩]) (.unitary u) (idealM f fm (.unitary u))
  intro x c hx
  have h1 := sf_uni_step U h x hx c
  have hl : ledgerTV [⟨name, ErrUnit.OperatorNorm, ε⟩] = 2 * ε := by simp [ledgerTV]
  rw [hl]
  have := mul_nonneg (show (0:ℝ) ≤ ε by exact_mod_cast hε) (sf_mass_nonneg hx)
  simp only [idealM] at h1 ⊢
  push_cast
  nlinarith

/-- **C6e.** -/
theorem errSound_of_halfDiamond (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {κ : ℚ}
    {g : MLowGate} (h : Close qs κ g (idealM f fm g)) :
    (channelCostEnv E₀ U f fm hf).errSound [⟨name, ErrUnit.HalfDiamond, κ⟩] g := by
  show Close qs (ledgerTV [⟨name, ErrUnit.HalfDiamond, κ⟩]) g (idealM f fm g)
  have hl : ledgerTV [⟨name, ErrUnit.HalfDiamond, κ⟩] = κ := by simp [ledgerTV]
  rw [hl]; exact h

end Claims
end ForShor.Lowering.Tree
