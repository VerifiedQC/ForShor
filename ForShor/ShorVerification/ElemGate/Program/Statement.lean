import ForShor.ShorVerification.ElemGate.Unitary
import ForShor.ShorVerification.Framework.Quantum.Measurement

/-!
# Programs: unitary circuits, measurement and classical control

`Prog` is the program language above `ElemGate`: elementary circuits, measurement of a qubit into a classical bit,
and branching on a Boolean expression over the classical bits (`Cond`). A program denotes, from each classical store,
one branch per sequence of measurement outcomes: the final store and the linear operator applied to the state on that
branch. The squared norm of a branch's output is the probability of that branch.

`Prog.Implements S f` says the program acts as the basis map `f` on the basis states satisfying `S`: on every branch it
sends `ket β` to `cᵢ • ket (f β)`, with branch weights `cᵢ` that do not depend on `β` and whose squared norms sum to
`1`. `Prog.Realizes C U` says the same of the map `U` on the states satisfying `C`. `Resources` counts the gates and
measurements of a program, worst case over the arms of a branch. `Branch.prob` is the probability of a branch and
`Prog.prob` the probability that a run ends in a store with a given property.

`Prog.rename ρ` replaces every qubit and classical bit `n` by `ρ n`; `Reg.rename` renames the qubits of a register.
-/

namespace Shor

/-- The classical memory: the value of every classical bit. -/
abbrev Store := ℕ → Bool

/-- A branch condition: a Boolean expression over the classical bits. -/
inductive Cond : Type
  | const : Bool → Cond
  /-- `bit c`: classical bit `c` is set. -/
  | bit : ℕ → Cond
  | not : Cond → Cond
  | and : Cond → Cond → Cond
  | or : Cond → Cond → Cond
deriving Inhabited, DecidableEq, Repr

/-- The value of a condition in a store. -/
def Cond.eval : Cond → Store → Bool
  | .const v, _ => v
  | .bit c, σ => σ c
  | .not e, σ => !e.eval σ
  | .and e e', σ => e.eval σ && e'.eval σ
  | .or e e', σ => e.eval σ || e'.eval σ

/-- The program language. -/
inductive Prog : Type
  | skip : Prog
  | gate : ElemGate → Prog
  | seq : Prog → Prog → Prog
  /-- `measure q c`: measure qubit `q` in the computational basis into classical bit `c`. -/
  | measure : ℕ → ℕ → Prog
  /-- `ifc e P Q`: run `P` if `e` holds in the store, else `Q`. -/
  | ifc : Cond → Prog → Prog → Prog
deriving Inhabited

/-- The classical bits a program may write. -/
def Prog.writes : Prog → List ℕ
  | .skip | .gate _ => []
  | .seq P Q => P.writes ++ Q.writes
  | .measure _ c => [c]
  | .ifc _ P Q => P.writes ++ Q.writes

/-- Counts of gates by kind and of measurements. -/
structure Resources where
  toffoli : ℕ
  cnot : ℕ
  h : ℕ
  x : ℕ
  rotation : ℕ
  measure : ℕ
deriving DecidableEq, Inhabited

instance : Zero Resources := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance : Add Resources :=
  ⟨fun a b => ⟨a.toffoli + b.toffoli, a.cnot + b.cnot, a.h + b.h, a.x + b.x, a.rotation + b.rotation,
    a.measure + b.measure⟩⟩

instance : Max Resources :=
  ⟨fun a b => ⟨max a.toffoli b.toffoli, max a.cnot b.cnot, max a.h b.h, max a.x b.x, max a.rotation b.rotation,
    max a.measure b.measure⟩⟩

/-- The number of gates in a resource vector: everything but measurements. -/
def Resources.gates (r : Resources) : ℕ := r.toffoli + r.cnot + r.h + r.x + r.rotation

/-- The resources of an elementary circuit; a `SWAP` costs nothing. -/
def ElemGate.resources : ElemGate → Resources
  | .id => 0
  | .seq U V => U.resources + V.resources
  | .adj U => U.resources
  | .H _ => { (0 : Resources) with h := 1 }
  | .X _ => { (0 : Resources) with x := 1 }
  | .Phase _ _ => { (0 : Resources) with rotation := 1 }
  | .CNOT _ _ => { (0 : Resources) with cnot := 1 }
  | .Toffoli _ _ _ => { (0 : Resources) with toffoli := 1 }
  | .SWAP _ _ => 0

/-- The resources of a program: worst case over the arms of each `ifc`. -/
def Prog.resources : Prog → Resources
  | .skip => 0
  | .gate E => E.resources
  | .seq P Q => P.resources + Q.resources
  | .measure _ _ => { (0 : Resources) with measure := 1 }
  | .ifc _ P Q => max P.resources Q.resources

section Semantics

variable (qs : QSemantics)

/-- One run of a program: one outcome for each measurement on its path. -/
structure Branch where
  /-- The classical bits at the end of the run. -/
  store : Store
  /-- What the run does to the quantum state: its gates composed with the projectors for its outcomes. -/
  op : Op qs

variable {qs} in
/-- The run `b` continued by the run `b'`: the store `b'` ends in, and the operator of `b` followed by that of `b'`. -/
def Branch.andThen (b b' : Branch qs) : Branch qs where
  store := b'.store
  op := b'.op ∘ₗ b.op

/-- The branches of running one program and then another: every branch of the first, continued by each branch the
second has from the store that branch ends in. -/
def seqBranches (first : List (Branch qs)) (second : Store → List (Branch qs)) : List (Branch qs) :=
  first.flatMap fun b => (second b.store).map fun b' => b.andThen b'

variable {qs} in
/-- On the basis states satisfying `S`, the branch `b` acts as the map `f` scaled by `z`. -/
def Branch.ActsAs (b : Branch qs) (z : ℂ) (S : qs.Basis → Prop) (f : qs.Basis → qs.Basis) : Prop :=
  ∀ β, S β → b.op (qs.ket β) = z • qs.ket (f β)

variable {qs} in
/-- On the states satisfying `C`, the branch `b` acts as the map `U` scaled by `z`. -/
def Branch.ScalesOn (b : Branch qs) (z : ℂ) (C : qs.State → Prop) (U : qs.State → qs.State) : Prop :=
  ∀ ψ, C ψ → b.op ψ = z • U ψ

/-- `weights` has one weight per branch, and each branch satisfies `acts` with its weight. -/
def Weighted (acts : Branch qs → ℂ → Prop) (branches : List (Branch qs)) (weights : List ℂ) : Prop :=
  weights.length = branches.length ∧ ∀ b z, (b, z) ∈ branches.zip weights → acts b z

/-- The sum of the squared norms of a list of weights. -/
noncomputable def normSqSum (c : List ℂ) : ℝ := (c.map fun z => ‖z‖ ^ 2).sum

variable {qs} in
/-- The probability of the branch `b` from the state `ψ`: the squared norm of its output. -/
noncomputable def Branch.prob (b : Branch qs) (ψ : qs.State) : ℝ := ‖b.op ψ‖ ^ 2

variable [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

/-- The branches of a program from a store, one per sequence of measurement outcomes. -/
def Prog.branches : Prog → Store → List (Branch qs)
  | .skip, σ => [⟨σ, LinearMap.id⟩]
  | .gate E, σ => [⟨σ, E.toOp qs⟩]
  | .seq P Q, σ => seqBranches qs (P.branches σ) (Q.branches)
  | .measure q c, σ =>
    [⟨Function.update σ c false, (MeasureClass.measProj (qs := qs) (qubitReg q) 0 : Op qs)⟩,
     ⟨Function.update σ c true, (MeasureClass.measProj (qs := qs) (qubitReg q) 1 : Op qs)⟩]
  | .ifc e P Q, σ => if e.eval σ then P.branches σ else Q.branches σ

/-- `P` acts as the basis map `f` on the basis states satisfying `S`: from every store, each branch acts as `f`
scaled by a weight, and the squared norms of the weights sum to `1`. -/
def Prog.Implements (P : Prog) (S : qs.Basis → Prop) (f : qs.Basis → qs.Basis) : Prop :=
  ∀ σ, ∃ weights, Weighted qs (fun b z => b.ActsAs z S f) (P.branches qs σ) weights ∧ normSqSum weights = 1

/-- `P` acts as the map `U` on the states satisfying `C`: from every store, each branch acts as `U` scaled by a
weight, and the squared norms of the weights sum to `1`. -/
def Prog.Realizes (P : Prog) (C : qs.State → Prop) (U : qs.State → qs.State) : Prop :=
  ∀ σ, ∃ weights, Weighted qs (fun b z => b.ScalesOn z C U) (P.branches qs σ) weights ∧ normSqSum weights = 1

/-- The probability that `P`, run from the store `σ` on the state `ψ`, ends in a store satisfying `p`. -/
noncomputable def Prog.prob (P : Prog) (σ : Store) (ψ : qs.State) (p : Store → Bool) : ℝ :=
  (((P.branches qs σ).filter fun b => p b.store).map fun b => b.prob ψ).sum

end Semantics

/-! ## Renaming -/

/-- The condition with every classical bit `c` replaced by `ρ c`. -/
def Cond.rename (ρ : ℕ → ℕ) : Cond → Cond
  | .const v => .const v
  | .bit c => .bit (ρ c)
  | .not e => .not (e.rename ρ)
  | .and e e' => .and (e.rename ρ) (e'.rename ρ)
  | .or e e' => .or (e.rename ρ) (e'.rename ρ)

/-- The program with every qubit and every classical bit `n` replaced by `ρ n`. -/
def Prog.rename (ρ : ℕ → ℕ) : Prog → Prog
  | .skip => .skip
  | .gate E => .gate (E.rename ρ)
  | .seq P Q => .seq (P.rename ρ) (Q.rename ρ)
  | .measure q c => .measure (ρ q) (ρ c)
  | .ifc e P Q => .ifc (e.rename ρ) (P.rename ρ) (Q.rename ρ)

/-- The register with every qubit `q` replaced by `ρ q`, for an injective `ρ`. -/
def Reg.rename {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) (r : Reg) : Reg := ⟨r.qubits.map ρ, r.nodup.map hρ⟩

end Shor
