import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.SeqAdjRepeat

/-!
# Pebbling schedule compatibility and exact cost (`pebble_sig_compat`, `node_sound_pebble_schedule`)

Proves that a pebbling schedule over nodes matching their register signatures
(`sigCompat`) expands via `Seq` and `Adj` into a well-formed circuit whose
cost is `Sat` (`node_sound_pebble_schedule` via `conn_seq` and `conn_adj_full`)
and whose clean steps preserve the live set (`pebble_sig_compat`).
-/

namespace ForShor.Lowering.Tree.Pebble

open Shor ForShor.Lowering.Tree

/-- Mirror of the Rust register signature on one own-work node. -/
structure RegSig where
  inW : List ℕ
  outW : ℕ
  clean : Bool
  adjointable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Mirror of a declared DAG edge: node `dst` reads output of `src` into input slot `slot`. -/
structure Edge where
  src : ℕ
  dst : ℕ
  slot : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Declared pebbling DAG over `m` nodes. -/
structure PebbleDag where
  m : ℕ
  edges : List Edge
  outputs : Finset ℕ

/-- A schedule step: compute or uncompute node `j`. -/
inductive Step
  | compute (j : ℕ)
  | uncompute (j : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Decidable check that the DAG matches the register signatures. -/
def sigCompatB (sig : ℕ → RegSig) (d : PebbleDag) : Bool :=
  (d.edges.all fun e =>
    decide (e.src < e.dst ∧ e.dst < d.m) &&
    match (sig e.dst).inW[e.slot]? with
    | some w => decide (w = (sig e.src).outW)
    | none => false) &&
  ((List.range d.m).all fun j =>
    if j ∈ d.outputs then true
    else (sig j).clean && (sig j).adjointable)

/-- Prop form of `sigCompatB`: every edge `src → dst` is topological (`src < dst < m`)
with matching width, and every non-output node is `clean` and `adjointable`. -/
def sigCompat (sig : ℕ → RegSig) (d : PebbleDag) : Prop :=
  sigCompatB sig d = true

/-- Every step in the schedule references a valid node `< d.m`, and every
`uncompute j` references a non-output node. -/
def scheduleOk (d : PebbleDag) (s : List Step) : Prop :=
  ∀ st ∈ s, match st with
    | .compute j => j < d.m
    | .uncompute j => j < d.m ∧ j ∉ d.outputs

/-- Node `j` honours its contract, is clean on `L`, and satisfies its signature flags. -/
structure NodeHonoursSig (E : CostEnv) (L : Finset ℕ) (c : CoreContract) (s : RegSig) : Prop where
  honours : Honours E c
  in_eq : c.inLive = L
  clean_true : c.clean = true
  adj_if_sig : s.adjointable = true → c.adjointable = true

/-- Lowering of one schedule step: `c.den` for `compute`, `adjM c.den` for `uncompute`. -/
def stepGate (node : ℕ → CoreContract) : Step → MLowGate
  | .compute j => (node j).den
  | .uncompute j => (adjM (node j).den).getD (.unitary .id)

/-- Expanded circuit of a pebbling schedule. -/
def expandGate (node : ℕ → CoreContract) : List Step → MLowGate
  | [] => .unitary .id
  | st :: sts => .seq (stepGate node st) (expandGate node sts)

/-- Cost of one schedule step (an uncompute step has the same cost as its compute step). -/
def stepCost (node : ℕ → CoreContract) : Step → Cost
  | .compute j => (node j).cost
  | .uncompute j => (node j).cost

/-- Folded cost of a pebbling schedule starting from live set `L`. -/
def scheduleCost (node : ℕ → CoreContract) (L : Finset ℕ) : List Step → Cost
  | [] => { peakQubits := L.card }
  | st :: sts => Cost.seq (stepCost node st) (scheduleCost node L sts)

private theorem sigCompat_non_output {sig : ℕ → RegSig} {d : PebbleDag}
    (hsig : sigCompat sig d) {j : ℕ} (hj : j < d.m) (hout : j ∉ d.outputs) :
    (sig j).clean = true ∧ (sig j).adjointable = true := by
  unfold sigCompat sigCompatB at hsig
  simp only [Bool.and_eq_true] at hsig
  have hall := List.all_eq_true.mp hsig.2 j (List.mem_range.mpr hj)
  rw [ite_eq_right hout, Bool.and_eq_true] at hall
  exact hall

/-- Every valid step of a signature-compatible schedule satisfies `Sat`, preserves
`L`, and is `wfM` on `L`. -/
theorem step_sat_and_clean (E : CostEnv) (sig : ℕ → RegSig) (d : PebbleDag)
    (node : ℕ → CoreContract) (L : Finset ℕ) (st : Step)
    (hsig : sigCompat sig d)
    (hst : match st with | .compute j => j < d.m | .uncompute j => j < d.m ∧ j ∉ d.outputs)
    (hnode : ∀ j < d.m, NodeHonoursSig E L (node j) (sig j)) :
    Sat E L (stepCost node st) (stepGate node st) ∧
    MLowGate.after (stepGate node st) L = L ∧
    wfM (stepGate node st) L := by
  cases st with
  | compute j =>
    have hn := hnode j hst
    have hsat : Sat E L (node j).cost (node j).den := hn.in_eq ▸ hn.honours.cost_exact
    have hafter : MLowGate.after (node j).den L = L := by
      rw [← hn.in_eq, hn.honours.live_out, hn.honours.clean_spec hn.clean_true]
    have hwf : wfM (node j).den L := hn.in_eq ▸ hn.honours.wf_den
    exact ⟨hsat, hafter, hwf⟩
  | uncompute j =>
    obtain ⟨hj, hout⟩ := hst
    have hn := hnode j hj
    have hflags := sigCompat_non_output hsig hj hout
    have hadj_true := hn.adj_if_sig hflags.2
    obtain ⟨_, hadj_some⟩ := hn.honours.adjointable_spec hadj_true
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hadj_some
    have hgate : stepGate node (.uncompute j) = h := by
      simp [stepGate, hh]
    rw [hgate]
    have hsat_body : Sat E L (node j).cost (node j).den := hn.in_eq ▸ hn.honours.cost_exact
    have hafter_body : MLowGate.after (node j).den L = L := by
      rw [← hn.in_eq, hn.honours.live_out, hn.honours.clean_spec hn.clean_true]
    have hwf_body : wfM (node j).den L := hn.in_eq ▸ hn.honours.wf_den
    refine ⟨conn_adj_full hwf_body hsat_body hh hafter_body,
      after_adj (node j).den h L hwf_body hh hafter_body,
      wfM_adj (node j).den h L hwf_body hh hafter_body⟩

/-- **`pebble_sig_compat`.** Every schedule accepted by `scheduleOk` under
`sigCompat` preserves the live set `L` and is well-formed (`wfM`). -/
theorem pebble_sig_compat (E : CostEnv) (sig : ℕ → RegSig) (d : PebbleDag)
    (node : ℕ → CoreContract) (s : List Step) (L : Finset ℕ)
    (hsig : sigCompat sig d) (hok : scheduleOk d s)
    (hnode : ∀ j < d.m, NodeHonoursSig E L (node j) (sig j)) :
    MLowGate.after (expandGate node s) L = L ∧
    wfM (expandGate node s) L := by
  induction s with
  | nil =>
    simp [expandGate, MLowGate.after, QubitCount.after, wfM, QubitCount.WellFormed]
  | cons st sts ih =>
    have hst := hok st List.mem_cons_self
    have hsts : scheduleOk d sts := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    obtain ⟨_, hafter1, hwf1⟩ := step_sat_and_clean E sig d node L st hsig hst hnode
    obtain ⟨hafter2, hwf2⟩ := ih hsts
    refine ⟨?_, ?_⟩
    · show MLowGate.after (expandGate node sts) (MLowGate.after (stepGate node st) L) = L
      rw [hafter1, hafter2]
    · show wfM (stepGate node st) L ∧ wfM (expandGate node sts) (MLowGate.after (stepGate node st) L)
      rw [hafter1]
      exact ⟨hwf1, hwf2⟩

set_option linter.unusedVariables false in
/-- **`node_sound_pebble_schedule`.** For every width in range, the expanded
pebbling schedule satisfies `Sat` for `scheduleCost node L s`. -/
theorem node_sound_pebble_schedule (E : CostEnv) (n : ℕ) (hn : inRange n)
    (sig : ℕ → RegSig) (d : PebbleDag) (node : ℕ → CoreContract) (s : List Step)
    (hsig : sigCompat sig d) (hok : scheduleOk d s)
    (hnode : ∀ j < d.m, NodeHonoursSig E L (node j) (sig j)) :
    Sat E L (scheduleCost node L s) (expandGate node s) := by
  induction s with
  | nil =>
    exact sat_id E L
  | cons st sts ih =>
    have hst := hok st List.mem_cons_self
    have hsts : scheduleOk d sts := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    obtain ⟨hsat1, hafter1, _⟩ := step_sat_and_clean E sig d node L st hsig hst hnode
    have hsat2 := ih hsts
    exact conn_seq hsat1 (hafter1.symm ▸ hsat2)

end ForShor.Lowering.Tree.Pebble
