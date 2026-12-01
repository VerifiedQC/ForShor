# IR plan: loops and calls in `Prog`

## Goal

`Prog` becomes a language in which the whole order-finding circuit can be written, with three properties.

1. **It has loops.** A repeated block is written once, with what changes from one iteration to the next given as arguments. The program is never unfolded to be stored or printed.
2. **It prints at large `n`.** The printed size is the size of the distinct blocks plus their argument tables, not the size of the circuit, so order finding at `n = 2048` is a file, not a stream of every gate.
3. **It is the compiled circuit.** Order finding written in `Prog` is proved to have, once its loops are unfolded, the same operations in the same order as `elemOrderFindingProgram`, the `LowGate` circuit compiled to `Prog`. Its correctness and its gate count are then the ones already proved.

There stay two languages below `LowGate`: `ElemGate` for unitary circuits and `Prog` for programs. Loops are added to `Prog`; there is no third language and no new gate.

## The change

A block is written once and run many times, so it takes arguments: the qubits it acts on and the angles of its phases. Two things change to allow that. The angle of a phase gate may mention a parameter, and `Prog` gains a loop and a call.

### Angles

```lean
/-- An angle written in terms of the number parameters of the enclosing block. -/
inductive AngleExp : Type
  | num : Angle → AngleExp
  /-- `param j`: number parameter `j` of the enclosing block. -/
  | param : ℕ → AngleExp
  | add : AngleExp → AngleExp → AngleExp
  | mul : AngleExp → AngleExp → AngleExp

instance : Coe Angle AngleExp := ⟨.num⟩

inductive ElemGate : Type
  | id : ElemGate
  | seq : ElemGate → ElemGate → ElemGate
  | adj : ElemGate → ElemGate
  | H : ℕ → ElemGate
  | X : ℕ → ElemGate
  | Phase : ℕ → AngleExp → ElemGate
  | CNOT : ℕ → ℕ → ElemGate
  | Toffoli : ℕ → ℕ → ℕ → ElemGate
  | SWAP : ℕ → ℕ → ElemGate
```

- `Phase` stays the only phase gate. Its angle is a number, a parameter of the block it sits in, or a sum or product of those.
- A number is an angle expression with no parameter, so every gate written today keeps its meaning, and `.Phase q θ` with `θ : Angle` still elaborates through the coercion.
- `AngleExp.eval θs` is the value of an expression when parameter `j` is `θs[j]`. A parameter with no value is `0`.
- `evalE_Phase_ket` is stated at `θ.eval []`: a phase whose parameter is unfilled is the identity. A complete program contains none.

### Loops and calls

```lean
/-- The arguments of one run of a body: a qubit for each placeholder it names, and angles in order. -/
structure Args where
  qubits : List (ℕ × ℕ)
  angles : List AngleExp

inductive Prog : Type
  | skip : Prog
  | gate : ElemGate → Prog
  | seq : Prog → Prog → Prog
  | measure : ℕ → ℕ → Prog
  | ifc : Cond → Prog → Prog → Prog
  /-- `loop body shared rows`: `body` once for each row of `rows`, in order. A run takes its qubits from its row and,
  where the row gives none, from `shared`; its number parameters are the angles of `shared` followed by those of its
  row. -/
  | loop : Prog → Args → List Args → Prog
  /-- `call name body args`: `body` run once with the arguments `args`. `name` identifies the body in print. -/
  | call : String → Prog → Args → Prog
```

**A body is a program on placeholders and parameters.** The qubits a body mentions are placeholders, and a run replaces each by the qubit its arguments give. Classical bits are replaced by the same map, as `Prog.rename` does. The angles a body mentions may use `param j`, and a run replaces parameter `j` by its `j`-th angle argument.

**An argument angle is an expression.** A block that runs another passes an angle written in terms of its own parameters, such as `c · φ`.

**The loop.** `loop body shared rows` is a for-each loop: iteration `i` runs `body` with row `i`. Whatever depends on the iteration (a control qubit, a position in a register, an angle) is an argument in the row; whatever every iteration uses is in `shared`. The number of iterations is `rows.length`.

**The call.** A body used in several places is wrapped in `call` under one name at each use, and printed once.

**Recursion.** A recursive construction is a recursive Lean function that returns a program: at each size it builds one body, and that body calls the body of the next size. Every size is known when the program is built, so the language needs no recursion of its own.

### Four examples

These are sketches: names such as `rowsUp`, `modMulBody` and `φ₁` stand for what the sentence above each describes.

A block with an angle parameter `φ`, run twice. Written once, it is two gates; unfolded, it is `Phase q₀ (1/8)`, `Phase q₁ (1/4)`, `Phase q₀ (3/8)`, `Phase q₁ (3/4)`:

```lean
leaf := .seq (.gate (.Phase 0 (.param 0))) (.gate (.Phase 1 (.mul (.num 2) (.param 0))))

.seq (.call "leaf" leaf ⟨[(0, q₀), (1, q₁)], [.num (1/8)]⟩)
     (.call "leaf" leaf ⟨[(0, q₀), (1, q₁)], [.num (3/8)]⟩)
```

Hadamards on a register `x`:

```lean
.loop (.gate (.H 0)) ⟨[], []⟩ (x.qubits.map fun q => ⟨[(0, q)], []⟩)
```

The Cuccaro ripple, as a loop of `maj` up the register and a loop of `uma` back down, each row naming the carry, target and source qubits of one position:

```lean
.seq (.loop (.gate (maj 0 1 2)) ⟨[], []⟩ rowsUp) (.loop (.gate (uma 0 1 2)) ⟨[], []⟩ rowsDown)
```

The exponent loop of order finding. Every exponent bit runs the same modular multiplication on the same registers; only the control qubit and the two angles of steps 1 and 5 change:

```lean
.loop modMulBody ⟨dataWorkScratchFlag, []⟩ (exponentBits.map fun e => ⟨[(ctrl, x[e])], [.num (φ₁ e), .num (φ₅ e)]⟩)
```

## The meaning of a loop

```lean
/-- A flat program run with the arguments `a`: each placeholder replaced by its qubit, each parameter by its angle. -/
def Prog.inst (a : Args) : Prog → Prog

/-- The program with every loop and call replaced by its runs in sequence. -/
def Prog.flatten : Prog → Prog
  | .loop body shared rows => seqList (rows.map fun r => body.flatten.inst (r.over shared))
  | .call _ body a => body.flatten.inst a
  | .seq P Q => .seq P.flatten Q.flatten
  | .ifc e P Q => .ifc e P.flatten Q.flatten
  | P => P
```

- **Branches.** The branches of a loop are those of its runs in sequence. The five existing arms of `Prog.branches` stay as they are, so every proof that unfolds it still checks; the arms for `loop` and `call` are the branches of the flattened program.
- **Resources.** `(loop body shared rows).resources` is `rows.length` times `body.resources`, and a `call` costs what its body costs. A count is read off the loops; nothing is unfolded.
- **A proof rule.** `Implements.loop`: if run `i` implements `fᵢ` on `Sᵢ`, and `fᵢ` maps `Sᵢ` into `Sᵢ₊₁`, the loop implements `fₙ₋₁ ∘ … ∘ f₀` on `S₀`. The same for `Realizes`.

## Printing

One document, `forshor.program/v1`: a table of named bodies, each printed once, and the main program. A body and a loop in it, with illustrative numbers:

```json
{"name": "leaf",
 "body": [{"op": "Phase", "q": 0, "angle": {"param": 0}},
          {"op": "Phase", "q": 1, "angle": {"mul": ["2", {"param": 0}]}}]}

{"op": "loop",
 "body": [{"op": "call", "name": "modmul"}],
 "shared": {"qubits": [[0, 4096, 2050]]},
 "rows": [{"qubits": [[9000, 0]], "angles": ["3/221", "17/221"]}]}
```

A loop prints its body, its shared arguments and one row per iteration; runs of consecutive qubits print as ranges. The printed size is the sum of the bodies and the rows.

## Order finding in `Prog`

`orderFindingProg D s inst pool : Prog`, a Lean function with the arguments of `elemOrderFindingProgram`:

- the Hadamards on the exponent register, as a loop;
- the modular exponentiation, as the exponent loop above, whose body calls the five steps;
- each phase product and each QFT, as one body per width with its angle as a parameter, calling the body of the next width at that angle times a constant;
- each `AddScaled` and `Negate`, as a call of the design's adder or negation at that width;
- the inverse of a block, as its own body, built in reverse as `compile` builds it with its `inv` flag.

## The equivalence

`Prog.ops` is the list of operations of a flat program: its gates, measurements and branches in order, with sequences flattened and each phase carrying the value of its angle.

```lean
theorem orderFindingProg_ops (hD : D.RenameInvariant) :
    (orderFindingProg D s inst pool).flatten.ops = (elemOrderFindingProgram D s inst pool).ops
```

Programs with the same operations have the same branches and the same resources, so `ElemOrderFindingCorrect` and the gate-count bound hold of `orderFindingProg`.

The theorem is proved block by block, from the leaves up. Sharing one body between two uses of a lowering function rests on two facts about that function:

- **Rename invariance.** On renamed registers it gives its output renamed. This is `DesignParam.RenameInvariant` for a design.
- **Linearity in the angle.** At angle `φ` it gives its output at angle `1` with every phase scaled by `φ`. The shared body is that output with each phase `c` written `c · φ`.

## Order of work

### 1. Angle expressions in `Phase`

- `Basic.lean`: `AngleExp`, `AngleExp.eval`, `AngleExp.subst`, the coercion from `Angle`; `Phase` takes an `AngleExp`; `evalE_Phase_ket` at `θ.eval []`; `ElemGate.substAngles`.
- `Unitary.lean`: `unitary_Phase`.
- `Compiler/Statement.lean` and `Compiler/Proofs/Elementary.lean`: the `Phase` line of `LowGate.circuit` and the `Phase` case of `Simulates`.
- `ForShor/Emit/Design/ProgJson.lean`: the adjoint of a phase and the printing of an angle.
- These are the places that read the angle of a `Phase`; every other match ignores it.

### 2. Loops in `Prog`

- `Program/Statement.lean`: `Args`, `loop` and `call`, `Prog.inst`, `Prog.flatten`; the new arms of `Prog.writes`, `Prog.resources`, `Prog.branches` and `Prog.rename`.
- `Program/Proofs/`: `branches_loop` and `branches_call` (the runs in sequence), `resources_flatten`, `flatten_rename`.
- `Program/Main.lean`: `Implements.loop`, `Realizes.loop`; the new cases of `sum_prob_branches` and `branch_store_of_not_mem_writes`, the two proofs by induction on a program.
- Everything outside `Program/` builds unchanged.

### 3. Operations

- `Prog.ops`; `branches_eq_of_ops_eq` and `resources_eq_of_ops_eq`.

### 4. The printer

- `ForShor/Emit/Design/ProgJson.lean`: `loop`, `call` and angle expressions in `forshor.program/v1`, each named body printed once.
- A Python flattener for the document, compared at small sizes with `Prog.flatten` printed by Lean.

### 5. The two adders as loops

- `cuccaroAdd` and `gidneyAdd` written with `loop`, each proved to have the operations of the existing adder, so `cuccaroDesign_correct` and `gidneyDesign_correct` hold of them.
- This is the first use of the language and the test of how proofs about loops go, on circuits already understood.

### 6. The compiler with calls

- `compileShared D pool inv g`: `compile` with each adder and negation a `call`, and each shift a loop of the rotation by one.
- `compileShared_ops`: for a rename-invariant design, flattened it has the operations of `compile`.

### 7. The blocks of order finding

- The naive leaves and the constant arithmetic: rename invariance and linearity in the angle, and one body each.
- The phase product and the QFT: one body per width, forward and inverse, with the lemma that a call of it has the operations of the compiled function, by induction on the width.

### 8. Order finding

- `orderFindingProg`, `orderFindingProg_ops`, and correctness and the gate-count bound as corollaries.

### 9. Printing at `n = 2048`

- `lean_exe forshor_program`: prints `orderFindingProg` for a design, a policy and an instance.
- A count that visits each named body once, equal to `Prog.resources`.

## Open points

- **Where a row's map is injective.** The rename lemmas of `DesignParameters/Proofs/Rename.lean` take a map injective everywhere. A row gives a finite list of pairs, injective on the qubits of the body.
- **Names.** Two calls with one name must carry one body. This is a theorem about `orderFindingProg`, not a check when printing.
- **How many bodies.** One per width, and the reserve split gives the top chunk the leftover qubits, so a body may also depend on its reserve size.
- **Linearity in the angle.** It is not proved of the lowering. The emitter's templates take the angle as a parameter and agree with the circuit at sampled widths.
- **Rows grow with the loop.** A loop of 4096 iterations prints 4096 rows. A row is a few numbers, so this is small, but a loop whose rows follow a rule (`x[i]` at step `i`) could print the rule in place of the table.
