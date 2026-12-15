/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). The aux-slot relation generalises lane ve's `Emb`
(`VE2/MGateXLaws`) to many blocks: IF-native measured AND-adjoints add outcome-independent record slots.
-/
import ForShor.Extensions.VE2.LoweredPure

/-!
# Simulation of a lane-ve branching run by a lowered one with AND aux slots

`Sim K π amp Ψ Φ`: the lowered branching state `Ψ` carries, after a common prefix of `K` slots, the slot pattern
`π` (`true`: an aux slot written by a measured AND-adjoint, `false`: a slot of lane ve's run); its branch at `x`
is `amp x` times `Φ`'s branch at `proj K π x` (the aux slots deleted), and both are zero off their lengths.

Step lemmas:
* `Sim.map`: both runs apply branchwise linear maps that agree on `Φ`'s branches;
* `Sim.pure`: the lowered run applies a pure native program `p` (`PureAndClaim`), lane ve's a map that `p`'s
  coherent run agrees with; the pattern gains `|AND-adjoints of p|` aux slots, the amplitude `(1/√2)` each;
* `Sim.measure`: both measure and reset the same qubit (one shared slot).
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- The tail slots of `x` marked `false` (lane ve's slots) in `π`. -/
def keepMain : List Bool → Record → Record
  | [], _ => []
  | _ :: _, [] => []
  | t :: π, b :: x => if t then keepMain π x else b :: keepMain π x

/-- Delete the aux slots: keep the first `K` slots and the `false`-marked tail slots. -/
def proj (K : ℕ) (π : List Bool) (x : Record) : Record := x.take K ++ keepMain π (x.drop K)

/-- The number of lane-ve slots of a pattern. -/
def nMain (π : List Bool) : ℕ := (π.filter (! ·)).length

theorem keepMain_append : ∀ (π π' : List Bool) (x z : Record), x.length = π.length →
    keepMain (π ++ π') (x ++ z) = keepMain π x ++ keepMain π' z
  | [], π', x, z, h => by
    have : x = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | t :: π, π', [], z, h => by simp at h
  | t :: π, π', b :: x, z, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, keepMain]
    split_ifs
    · exact keepMain_append π π' x z h
    · rw [keepMain_append π π' x z h]; rfl

theorem keepMain_replicate_true : ∀ (s : ℕ) (z : Record), keepMain (List.replicate s true) z = []
  | 0, _ => rfl
  | s + 1, [] => rfl
  | s + 1, b :: z => by simp only [List.replicate_succ, keepMain, ite_true]; exact keepMain_replicate_true s z

theorem keepMain_replicate_false : ∀ (z : Record), keepMain (List.replicate z.length false) z = z
  | [] => rfl
  | b :: z => by
    simp only [List.length_cons, List.replicate_succ, keepMain, Bool.false_eq_true, ite_false]
    rw [keepMain_replicate_false z]

theorem length_keepMain : ∀ (π : List Bool) (x : Record), x.length = π.length → (keepMain π x).length = nMain π
  | [], x, _ => rfl
  | t :: π, [], h => by simp at h
  | t :: π, b :: x, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    cases t <;> simp [keepMain, nMain, length_keepMain π x h] at *

theorem nMain_append (π π' : List Bool) : nMain (π ++ π') = nMain π + nMain π' := by
  simp [nMain, List.filter_append]

theorem nMain_cons_true (π : List Bool) : nMain (true :: π) = nMain π := by simp [nMain]

theorem nMain_cons_false (π : List Bool) : nMain (false :: π) = nMain π + 1 := by simp [nMain]

theorem nMain_replicate_true (s : ℕ) : nMain (List.replicate s true) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ, nMain_cons_true, ih]

theorem nMain_replicate_false (s : ℕ) : nMain (List.replicate s false) = s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ, nMain_cons_false, ih]

theorem nMain_nil : nMain [] = 0 := rfl
theorem nMain_single_false : nMain [false] = 1 := rfl

theorem proj_append {K : ℕ} {π π' : List Bool} {x z : Record} (hx : x.length = K + π.length) :
    proj K (π ++ π') (x ++ z) = proj K π x ++ keepMain π' z := by
  unfold proj
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    keepMain_append π π' _ z (by simp; omega), List.append_assoc]

theorem length_proj {K : ℕ} {π : List Bool} {x : Record} (hx : x.length = K + π.length) :
    (proj K π x).length = K + nMain π := by
  unfold proj
  rw [List.length_append, length_keepMain π _ (by simp; omega), List.length_take]
  omega

variable {qs : QSemantics.{0}}

/-- **The simulation relation.** -/
structure Sim (K : ℕ) (π : List Bool) (amp : Record → ℂ) (Ψ Φ : MState qs) : Prop where
  low : ∀ x : Record, x.length ≠ K + π.length → Ψ x = 0
  main : ∀ y : Record, y.length ≠ K + nMain π → Φ y = 0
  rel : ∀ x : Record, x.length = K + π.length → Ψ x = amp x • Φ (proj K π x)

/-- The start: both runs from the same branching state, no tail yet. -/
theorem Sim.init [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {K : ℕ} {Ψ : MState qs} (h : ∀ x : Record, x.length ≠ K → Ψ x = 0) : Sim K [] (fun _ => 1) Ψ Ψ := by
  refine ⟨fun x hx => h x (by rwa [List.length_nil, Nat.add_zero] at hx),
    fun y hy => h y (by rwa [nMain_nil, Nat.add_zero] at hy), fun x hx => ?_⟩
  show Ψ x = (1 : ℂ) • Ψ (proj K [] x)
  rw [one_smul]
  unfold proj
  rw [show keepMain [] (x.drop K) = [] from rfl, List.append_nil,
    List.take_of_length_le (by rw [List.length_nil, Nat.add_zero] at hx; omega)]

/-- **Both runs apply branchwise linear maps that agree on lane ve's branches.** -/
theorem Sim.map [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ)
    (Fl Fm : qs.State → qs.State) (hl0 : Fl 0 = 0) (hm0 : Fm 0 = 0) (hls : ∀ (a : ℂ) v, Fl (a • v) = a • Fl v)
    (hagree : ∀ y, Fl (Φ y) = Fm (Φ y)) :
    Sim K π amp (fun x => Fl (Ψ x)) (fun y => Fm (Φ y)) := by
  refine ⟨fun x hx => show Fl (Ψ x) = 0 by rw [h.low x hx, hl0],
    fun y hy => show Fm (Φ y) = 0 by rw [h.main y hy, hm0], fun x hx => ?_⟩
  show Fl (Ψ x) = amp x • Fm (Φ (proj K π x))
  rw [h.rel x hx, hls, hagree]

/-- **A pure native program against a lane-ve map** (`PureAndClaim`). -/
theorem Sim.pure [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ)
    (p : NProg) (hp : p.Pure) (Fm : qs.State → qs.State) (hm0 : Fm 0 = 0)
    (hagree : ∀ y, LowerGateClass.evalL (NProg.coh p) (Φ y) = Fm (Φ y)) (hok : ∀ y, AndOK p (Φ y)) :
    Sim K (π ++ List.replicate p.numMeas true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas)
      ((NProg.toX p).eval Ψ) (fun y => Fm (Φ y)) := by
  have hok' : ∀ x, AndOK p (Ψ x) := by
    intro x
    by_cases hx : x.length = K + π.length
    · rw [h.rel x hx]; exact andOK_smul p _ (hok _)
    · rw [h.low x hx, show (0 : qs.State) = (0 : ℂ) • Φ [] by rw [zero_smul]]
      exact andOK_smul p 0 (hok _)
  obtain ⟨hA, hB⟩ := pureAnd (qs := qs) p hp (K + π.length) Ψ h.low hok'
  refine ⟨fun x hx => hB x (by rw [List.length_append, List.length_replicate, ← Nat.add_assoc] at hx; exact hx),
    fun y hy => show Fm (Φ y) = 0 by
      rw [h.main y (by rwa [nMain_append, nMain_replicate_true, Nat.add_zero] at hy), hm0], fun x hx => ?_⟩
  rw [List.length_append, List.length_replicate] at hx
  obtain ⟨x0, z, rfl, hx0, hz⟩ : ∃ x0 z : Record, x = x0 ++ z ∧ x0.length = K + π.length ∧ z.length = p.numMeas :=
    ⟨x.take (K + π.length), x.drop (K + π.length), (List.take_append_drop _ x).symm, by simp; omega,
      by simp; omega⟩
  show (NProg.toX p).eval Ψ (x0 ++ z) = _ • Fm (Φ (proj K (π ++ List.replicate p.numMeas true) (x0 ++ z)))
  rw [hA x0 z hx0 hz, h.rel x0 hx0, LowerGateClass.evalL_smul, hagree, smul_smul, proj_append hx0,
    keepMain_replicate_true, List.append_nil, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), mul_comm]

variable [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **Both runs measure and reset the same qubit.** -/
theorem Sim.measure {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs} (h : Sim K π amp Ψ Φ)
    {L : PhaseProductLowerer} (hL : L.policy.Admissible) (q : ℕ) :
    Sim K (π ++ [false]) (fun x => amp x.dropLast) ((MLowGateX.measureReset q).eval Ψ)
      ((MGateX.measureReset q).eval Φ) := by
  have eL : ∀ x, (MLowGateX.measureReset q).eval Ψ x =
      if hx : x = [] then 0 else measureResetBranchL q (x.getLast hx) (Ψ x.dropLast) := fun _ => rfl
  have eM : ∀ y, (MGateX.measureReset q).eval Φ y =
      if hy : y = [] then 0 else measureResetBranch q (y.getLast hy) (Φ y.dropLast) := fun _ => rfl
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [eL]; split_ifs with h0
    · rfl
    · have : x.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
      rw [h.low _ (by rw [List.length_dropLast]; rw [List.length_append, List.length_singleton] at hx; omega),
        measureResetBranchL_zero]
  · rw [eM]; split_ifs with h0
    · rfl
    · have : y.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
      rw [h.main _ (by rw [List.length_dropLast]; rw [nMain_append, nMain_single_false] at hy; omega),
        measureResetBranch_zero]
  · simp only [List.length_append, List.length_singleton] at hx
    obtain ⟨x0, b, rfl⟩ : ∃ x0 b, x = x0 ++ [b] := by
      rcases List.eq_nil_or_concat x with h0 | ⟨x0, b, h1⟩
      · rw [h0] at hx; rw [List.length_nil] at hx; omega
      · exact ⟨x0, b, by rw [h1, List.concat_eq_append]⟩
    have hl : x0.length = K + π.length := by rw [List.length_append, List.length_singleton] at hx; omega
    rw [eL, dite_eq_right (by simp)]
    simp only [List.getLast_append_singleton, List.dropLast_concat]
    rw [h.rel x0 hl, measureResetBranchL_smul, measureResetBranchL_eq hL, proj_append hl,
      show keepMain [false] [b] = [b] from rfl, eM, dite_eq_right (by simp)]
    simp

end Shor.VE2.Native
