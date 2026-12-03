import Hybrid.AuthorizationSupport
import Hybrid.PolicyMiddle

/-!
# Lemma 13: an authorized policy call

`QuantumAuthorized` (`LoanSchedule.lean`) has constructors for `H`, radix, physical gates and
`BoundPhase` circuits only, so the policy middle (a ForShor-lowered `LowGate` reading two clean
pools) has no authorization there. `LoanSchedule.lean` is a proved file and is not edited: the
extension is a new inductive `QuantumAuthorizedP` that embeds the old one and adds one constructor,
a policy product at operands held as unlocked data, on pools granted as clean workspace.

Soundness of the new constructor (the judgment proper):
* `policyMiddle_access`: a policy call addresses only accessible identities (operands and pools),
  from `policyMiddle_footprint`; lifted to the whole inductive by `QuantumAuthorizedP.support`.
* `policyMiddle_returnsClean`: for an admissible policy the call returns the pools clean on
  `pl.code`, from `policyMiddle_preserves`.

Grade 0; no circuit, emission or cost change (every definition here is a predicate on existing
circuits).
-/

namespace Hybrid

open Shor ArithmeticAQFT PhaseProduct.Physical

/-- The pools are granted to `e` as clean workspace. -/
def PoolsGranted (e : Authority Nat) (pl : PolicyPools) : Prop :=
  ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, e.role q = .clean

/-- The operands are unlocked data of `e`. -/
def OperandsData (e : Authority Nat) (x z : Reg) : Prop :=
  ∀ q ∈ x.qubits ++ z.qubits, e.role q = .data ∧ q ∉ e.controls

/-- `QuantumAuthorized` with one more constructor: a policy product on granted clean pools. -/
inductive QuantumAuthorizedP (e : Authority Nat) : LowGate → Prop where
  | base {u} : QuantumAuthorized e u → QuantumAuthorizedP e u
  | seq {u v} : QuantumAuthorizedP e u → QuantumAuthorizedP e v → QuantumAuthorizedP e (u ;; v)
  | adj {u} : QuantumAuthorizedP e u → QuantumAuthorizedP e u.adj
  | policy (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
      (x z : Reg) (θ : Angle) :
      PoolsGranted e pl → OperandsData e x z → QuantumAuthorizedP e (policyMiddle Lw pl x z θ)

def MiddleAuthorizedP (e : Authority Nat) (wires : List Nat) (m : Middle) : Prop :=
  ∀ x z θ, Shor.Disjoint x z → x.qubits ⊆ wires → z.qubits ⊆ wires → QuantumAuthorizedP e (m x z θ)

theorem MiddleAuthorized.toP {e : Authority Nat} {wires : List Nat} {m : Middle}
    (h : MiddleAuthorized e wires m) : MiddleAuthorizedP e wires m :=
  fun x z θ hd hx hz => .base (h x z θ hd hx hz)

/-! ## Soundness of the new constructor -/

/-- Every identity a granted policy call addresses is accessible: it is an operand (role `.data`)
or a pool qubit (role `.clean`). -/
theorem policyMiddle_access (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (pl : PolicyPools) {e : Authority Nat}
    {x z : Reg} (θ : Angle) (hp : PoolsGranted e pl) (ho : OperandsData e x z) :
    ∀ q ∈ (policyMiddle Lw pl x z θ).usedQubits, q ∈ e.access := by
  intro q hq
  have hm := policyMiddle_footprint Lw F pl x z θ hq
  simp only [Finset.mem_union, List.mem_toFinset] at hm
  change e.role q ≠ .frame
  rcases hm with ((hx | hz) | hX) | hZ
  · rw [(ho q (List.mem_append_left _ hx)).1]; decide
  · rw [(ho q (List.mem_append_right _ hz)).1]; decide
  · rw [hp q (List.mem_append_left _ hX)]; decide
  · rw [hp q (List.mem_append_right _ hZ)]; decide

/-- For an admissible policy the granted clean workspace is returned clean: the call preserves
the span of basis states whose pools are zero. -/
theorem policyMiddle_returnsClean (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (pl : PolicyPools)
    (x z : Reg) (θ : Angle) :
    Preserves (evalLowCLM (policyMiddle Lw pl x z θ)) pl.code :=
  policyMiddle_preserves Lw hP pl x z θ

/-- **Support.** Every literal identity of an authorized circuit (old constructors, adjoints and
policy calls) is accessible. -/
theorem QuantumAuthorizedP.support {e : Authority Nat} {g : LowGate} (h : QuantumAuthorizedP e g) :
    ∀ q ∈ g.usedQubits, q ∈ e.access := by
  induction h with
  | base h => exact h.support
  | seq _ _ ia ib =>
    intro q hq
    exact (Finset.mem_union.mp hq).elim (ia q) (ib q)
  | adj _ ih => exact ih
  | policy Lw F pl x z θ hp ho => exact policyMiddle_access Lw F pl θ hp ho

/-- The policy middle is authorized on `wires` when the wires are unlocked data and the pools
granted clean. -/
theorem policyMiddle_authorizedP (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (pl : PolicyPools) {e : Authority Nat}
    {wires : List Nat} (hp : PoolsGranted e pl)
    (hdata : ∀ q ∈ wires, e.role q = .data ∧ q ∉ e.controls) :
    MiddleAuthorizedP e wires (policyMiddle Lw pl) := by
  intro x z θ _ hx hz
  refine .policy Lw F pl x z θ hp ?_
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact hdata q (hx h)
  · exact hdata q (hz h)

/-! ## Lifts of the existing structural lemmas -/

theorem scaledCT_authorizedP (e : Authority Nat) (wires : List Nat) (m : Middle)
    (hm : MiddleAuthorizedP e wires m) (mutable : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls)
    (k : Int) (r : Reg) (hr : r.qubits ⊆ wires) :
    QuantumAuthorizedP e (scaledCT m k r) := by
  rw [scaledCT]
  split
  · exact .base .id
  split
  · have hmemb : r.lowQubit (by omega) ∈ r.qubits := List.get_mem _ _
    have h := mutable _ (hr hmemb)
    exact .base (.h _ h.1 h.2)
  next n0 n1 =>
    have hl : (leftReg r).qubits ⊆ wires := fun _ h => hr (List.mem_of_mem_take h)
    have hz : (rightReg r).qubits ⊆ wires := fun _ h => hr (List.mem_of_mem_drop h)
    have hd : Shor.Disjoint (leftReg r) (rightReg r) :=
      List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)
    exact .seq (scaledCT_authorizedP e wires m hm mutable k (rightReg r) hz)
      (.seq (hm _ _ _ hd hl hz)
        (.seq (scaledCT_authorizedP e wires m hm mutable k (leftReg r) hl)
          (.base (.radix _ _ (fun _ hq => mutable _ (hr hq))))))
termination_by regSize r
decreasing_by all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

namespace TransferChoices

def AuthorizedP (p : TransferChoices) (e : Authority Nat) (wires : List Nat) : Prop :=
  MiddleAuthorizedP e wires p.accumulator ∧ MiddleAuthorizedP e wires p.scaledLow ∧
  MiddleAuthorizedP e wires p.ordinaryLow ∧ MiddleAuthorizedP e wires p.first ∧
  MiddleAuthorizedP e wires p.second ∧ MiddleAuthorizedP e wires p.high

theorem Authorized.toP {p : TransferChoices} {e : Authority Nat} {wires : List Nat}
    (h : p.Authorized e wires) : p.AuthorizedP e wires :=
  ⟨h.1.toP, h.2.1.toP, h.2.2.1.toP, h.2.2.2.1.toP, h.2.2.2.2.1.toP, h.2.2.2.2.2.toP⟩

theorem circuit_authorizedP (p : TransferChoices) {e : Authority Nat} {wires : List Nat}
    (hp : p.AuthorizedP e wires) (hm : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls)
    (a : Int) (x high z : Reg) (hx : x.qubits ⊆ wires) (hh : high.qubits ⊆ wires)
    (hz : z.qubits ⊆ wires) (hd : Shor.Disjoint x z) (hdh : Shor.Disjoint high z) :
    QuantumAuthorizedP e (p.circuit a x high z) := by
  have hf := scaledCT_authorizedP e wires p.accumulator hp.1 hm 1 z hz
  have hxl := scaledCT_authorizedP e wires p.scaledLow hp.2.1 hm a x hx
  have hxs := scaledCT_authorizedP e wires p.ordinaryLow hp.2.2.1 hm 1 x hx
  have h1 := hp.2.2.2.1 x z (2*(a:ℚ)/(ASize x*ASize z)) hd hx hz
  have h2 := hp.2.2.2.2.1 x z (-2/(ASize x*ASize z)) hd hx hz
  have hhi := hp.2.2.2.2.2 high z (2*(a:ℚ)/ASize z) hdh hh hz
  unfold TransferChoices.circuit splitActions
  split
  · exact .seq hf (.seq h1 (.seq (.seq hxl (.adj hxs)) (.seq h2 (.adj hf))))
  · exact .seq hf (.seq (.seq hhi h1) (.seq (.seq hxl (.adj hxs)) (.seq h2 (.adj hf))))

/-- Every slot of `p` taking the same middle. -/
def uniform (m : Middle) : TransferChoices := ⟨m, m, m, m, m, m⟩

theorem uniform_authorizedP {m : Middle} {e : Authority Nat} {wires : List Nat}
    (h : MiddleAuthorizedP e wires m) : (uniform m).AuthorizedP e wires :=
  ⟨h, h, h, h, h, h⟩

end TransferChoices

/-- The streamed body with one middle at every product and CT site is the uniform chosen body. -/
theorem streamBody_eq_uniform (m : Middle) (l : Layout) (M : Nat) :
    streamBody m l M = (TransferChoices.uniform m).circuit (-(M:ℤ)) l.lowWork l.highWork l.accum := by
  unfold streamBody splitTransferWithHigh TransferChoices.circuit
  by_cases h : regSize l.highWork = 0
  · simp only [ite_eq_left h]
    try rfl
  · simp only [ite_eq_right h]
    try rfl

theorem streamedComparator_eq_chosen (m : Middle) (l : Layout) (M : Nat) :
    streamedComparator m l M = chosenComparator (TransferChoices.uniform m) l M := by
  unfold streamedComparator chosenComparator
  rw [streamBody_eq_uniform]

#print axioms MiddleAuthorized.toP
#print axioms policyMiddle_access
#print axioms policyMiddle_returnsClean
#print axioms QuantumAuthorizedP.support
#print axioms policyMiddle_authorizedP
#print axioms scaledCT_authorizedP
#print axioms TransferChoices.Authorized.toP
#print axioms TransferChoices.circuit_authorizedP
#print axioms TransferChoices.uniform_authorizedP
#print axioms streamBody_eq_uniform
#print axioms streamedComparator_eq_chosen

end Hybrid
