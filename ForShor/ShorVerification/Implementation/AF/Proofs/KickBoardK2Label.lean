import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Final
import ForShor.Emit.Reflect.AFKickBoardQ

/-!
# The J5 kick board peaks against the printed full-board label (lane K2; lane G's `KickBoardQ`, G19)

The printer (`KickBoardQ.choose`, `covered`) claims a peak statement for a printed choice when the scopes take one
form `f` on every scope (`stmtForm`), `4 ≤ W ≤ 64`, and the statement's right-hand side (`stmtQ`) equals the printed
`Q`. This module proves that this rule is sound for the two policy J5 boards:

* `k2_stmtForm_spec`: `stmtForm` returns `f` only on the constant scope map `fun _ => some f`, `f ≠ AF-B3`, and on
  J5 only at the one-qubit negation;
* `k2_leaf_of_form`: that map is `leafScopes l` for a leaf `l` with `LeafForm l f` (AF-B2u: `uniform`; AF-B2r at
  threshold `j`: `cma _ (some j)`), so the statements' circuit is the printed one;
* `j5Semi_label`, `j5Coh_label`: the printed scope map's circuit peaks at `stmtQ`, for every policy, every `p` with
  `4 ≤ W ≤ 64`, every 2048-bit instance (the coherent one where `referenceXWidth inst = KickBoardQ.rounds = 4095`,
  the printer's constant; otherwise the peak is `stmtQ + (referenceXWidth inst − 4095)`, `j5Coh_label_any`);
* `j5Semi_printed`, `j5Coh_printed`: under `covered`'s own conditions on a printed choice `k` (minus the theorem
  name), the printed circuit at the printed `k.p` peaks at the printed `k.Q`;
* the audited cells' arithmetic (`PREDICT.md`) and two uncovered scope sets, as `example`s.
-/

set_option autoImplicit false

namespace Shor
namespace AF
namespace KickBoardQ

open KickForm KickLower KickCert KickBoards PhaseProductLowerer

/-- `stmtForm` names a form only for a constant scope map in a non-AF-B3 form, at the one-qubit negation on J5. -/
theorem k2_stmtForm_spec {P : ShorLoweringPolicy} {c : Circuit} {plain : Bool} {σ : KScopes} {f : Form}
    (h : stmtForm P c plain σ = some f) :
    (∀ s, σ s = some f) ∧ f ≠ .b3 ∧ (c = .j5 → P.negation = .oneQubit) := by
  unfold stmtForm at h
  split at h
  · rename_i f0 h1
    split_ifs at h with hc
    · cases h
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨hb3, hall⟩, hneg⟩, -⟩ := hc
      refine ⟨fun s => hall s (by cases s <;> simp [KScope.all]), ?_, ?_⟩
      · intro e; subst e; simp at hb3
      · intro hj; subst hj
        rcases hneg with h' | h'
        · cases h'
        · exact h'
  · cases h

/-- A constant scope map in a non-AF-B3 form is a leaf's (`LeafForm`). -/
theorem k2_leaf_of_form (f : Form) (hf : f ≠ .b3) :
    ∃ l : PhaseLeaf, LeafForm l f ∧ leafScopes l = fun _ => some f := by
  cases f with
  | b3 => exact absurd rfl hf
  | b2u =>
    have hl : LeafForm .uniform .b2u := Or.inl ⟨rfl, rfl⟩
    exact ⟨.uniform, hl, funext (SF17p.leafScopes_form hl).1⟩
  | b2r j =>
    let c : ErrorCeiling := ⟨1, 1, by decide, by decide, by decide⟩
    have hl : LeafForm (.cma c (some j)) (.b2r j) := Or.inr ⟨c, some j, .rossSelinger, rfl, rfl⟩
    exact ⟨.cma c (some j), hl, funext (SF17p.leafScopes_form hl).1⟩

/-- **The semiclassical J5 label is sound**: wherever `stmtForm` names a form, the printed scope map's circuit peaks
at `stmtQ .j5Semi`. -/
theorem j5Semi_label (P : ShorLoweringPolicy) (hP : P.Admissible) (plain : Bool) (σ : KScopes) (f : Form)
    (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    (j5SemiclassicalK P σ p inst Reference.m2048).peakQubitsFor P.negation
        (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
          RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run σ p RL).lay.cat) =
      stmtQ .j5Semi f p.W := by
  obtain ⟨hall, hf, hneg⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact j5_semiclassical_kick_peak P hP (hneg rfl) l f p hl hW4 hW64 inst hN

/-- **The coherent J5 label, any instance**: the printed scope map's circuit peaks at the statement's right-hand side. -/
theorem j5Coh_label_any (P : ShorLoweringPolicy) (hP : P.Admissible) (plain : Bool) (σ : KScopes) (f : Form)
    (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 8795 + catW f p.W + max 3 (2 + carW f p.W) := by
  obtain ⟨hall, hf, hneg⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  have e : σ = leafScopes l := by rw [hls]; exact funext hall
  subst e
  exact j5_coherent_kick_peak P hP (hneg rfl) l f p hl hW4 hW64 inst hN h hws

/-- **The coherent J5 label is sound** at the printer's exponent width (`referenceXWidth inst = 4095`). -/
theorem j5Coh_label (P : ShorLoweringPolicy) (hP : P.Admissible) (plain : Bool) (σ : KScopes) (f : Form)
    (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : Reference.referenceXWidth inst = rounds)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P σ p inst Reference.m2048).lay.cat) =
      stmtQ .j5Coh f p.W := by
  rw [j5Coh_label_any P hP plain σ f hσ p hW4 hW64 inst hN h hws, hx]
  rfl

/-- The printer's exponent width (`rounds = 4095`, its instance `2^2047 + 1`) holds exactly for the 2048-bit moduli
with `2 N² < 2^4096` (`N < √2 · 2^2047`); above, `referenceXWidth = 4096`. -/
theorem k2_xW_rounds_iff (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    Reference.referenceXWidth inst = rounds ↔ 2 * inst.N ^ 2 < 2 ^ 4096 := by
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  unfold Reference.referenceXWidth rounds
  rw [Nat.log2_eq_log_two] at hb ⊢
  constructor
  · intro h
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * inst.N ^ 2)
    rw [h, Nat.succ_eq_add_one] at this
    simpa only [Nat.reduceAdd] using this
  · intro h
    have hpos : 2 * inst.N ^ 2 ≠ 0 := by
      have : 0 < inst.N := lt_of_lt_of_le (by positivity) hN.1
      positivity
    have := Nat.log_lt_of_lt_pow hpos h
    omega

/-- Above the printer's width the coherent J5 circuit peaks one qubit over the printed `stmtQ`. -/
theorem j5Coh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (plain : Bool) (σ : KScopes) (f : Form)
    (hσ : stmtForm P .j5 plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P σ p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P σ p inst Reference.m2048).lay.cat) =
      stmtQ .j5Coh f p.W + 1 := by
  have hb := QubitCount.log2_two_mul_sq_bounds hN
  have hne : Reference.referenceXWidth inst ≠ rounds := fun e => hx ((k2_xW_rounds_iff inst hN).1 e)
  have h4096 : Reference.referenceXWidth inst = 4096 := by
    unfold Reference.referenceXWidth at hb ⊢; unfold rounds at hne
    unfold Reference.referenceXWidth at hne
    omega
  rw [j5Coh_label_any P hP plain σ f hσ p hW4 hW64 inst hN h hws, h4096]
  cases f <;> simp only [stmtQ, stmtCatW, stmtCarW, rounds, catW, carW] <;> omega

/-- **A covered printed semiclassical choice** (`covered`'s conditions, minus the theorem's name): the printed
circuit at Lean's `W, g` peaks at the printed `Q`. -/
theorem j5Semi_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .j5Semi) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .j5Semi f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    (j5SemiclassicalK P σ k.p inst Reference.m2048).peakQubitsFor P.negation
        (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
          RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run σ k.p RL).lay.cat) = k.Q := by
  have hc : k.circuit = .j5 := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact j5Semi_label P hP plain σ f hσ k.p hW4 hW64 inst hN

/-- **A covered printed coherent choice**: the printed circuit at Lean's `W, g` peaks at the printed `Q`, on every
instance whose exponent register has the printer's width. -/
theorem j5Coh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k)
    (hb : BoardPeak.of k.circuit k.coherent (treeOf board) = .j5Coh) (f : Form)
    (hσ : stmtForm P k.circuit plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .j5Coh f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hx : Reference.referenceXWidth inst = rounds)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P σ k.p h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  have hc : k.circuit = .j5 := by
    revert hb; cases treeOf board <;> cases k.circuit <;> cases k.coherent <;> simp [BoardPeak.of]
  rw [hc] at hσ
  rw [← hQ]
  exact j5Coh_label P hP plain σ f hσ k.p hW4 hW64 inst hN hx h hws

/-! ## The audited policy J5 cells (`build_scope/lanes/G/PREDICT.md`): right-hand side = printed `Q` -/

/-- PP-4 / PP-6: J5 coherent, every scope AF-B2u, `W = 47`: 12,980. -/
example : stmtQ .j5Coh .b2u 47 = 12980 := by decide
/-- PP-7: J5 coherent, every scope AF-B2r automatic, `W = 47`, `g = 2`: 12,984. -/
example : stmtQ .j5Coh (.b2r 0) 47 = 12984 := by decide
/-- K-1: J5 coherent, every scope AF-B2r at 13, `W = 48`, `g = 4`: 12,986. -/
example : stmtQ .j5Coh (.b2r 13) 48 = 12986 := by decide
/-- K-7: J5 semiclassical, every scope AF-B2u, `W = 48`: 8,888. -/
example : stmtQ .j5Semi .b2u 48 = 8888 := by decide

/-! ## Uncovered scope sets: one kicked scope (K-2: `step1` AF-B2r 13; F-8: `qftData` AF-B2r automatic) -/

example (P : ShorLoweringPolicy) (plain : Bool) :
    stmtForm P .j5 plain (fun s => if s = .step1 then some (.b2r 13) else none) = none := by
  simp [stmtForm, KScope.all]

example (P : ShorLoweringPolicy) (plain : Bool) :
    stmtForm P .j5 plain (fun s => if s = .qftData then some (.b2r 0) else none) = none := by
  simp [stmtForm]

/-- AF-B2r with no register kick: the printer's carries are `W − 3` (subs' rule), the layout's and the statement's
`W − 2`; the proved peak is then one above the window rule's figure, so `covered`'s `stmtQ = Q` test fails. -/
theorem k2_noReg_gap (j W : ℕ) (hW : 4 ≤ W) :
    stmtQ .j5Semi (.b2r j) W = 8796 + W + maxWindow (windowList .j5 false (W - 3)
      { any := true, ctrl := true, twiddle := true }) + 1 ∧
    stmtQ .j5Coh (.b2r j) W = rounds + 8795 + W + maxWindow (windowList .j5 true (W - 3)
      { any := true, ctrl := true, twiddle := true }) + 1 := by
  simp only [stmtQ, stmtCatW, stmtCarW, maxWindow, windowList]
  simp
  omega

end KickBoardQ
end AF
end Shor
