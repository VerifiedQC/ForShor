import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubits

/-!
# The qubit count of a tree, in a form the kernel evaluates once per piece

The kernel reduces by substitution and does not memoize. `Tree.peakNeedD` therefore
re-evaluates a node's exact width in each of its checkpoints' widths. It also re-evaluates a
table's reachable rows, whose states are closures, in every width the table is used at. On a
large table that is minutes per node.

`Tree.peakNeedF` computes the same number with every piece evaluated once:
- **Tables.** Each band's reachable rows and checkpoint rows are forced to literals once, at
  the root (`forceTables`). The kernel evaluates `TableRows.ofTableF`, which forces each state
  before the next; it equals `TableRows.ofTable`: the start state's rows and the rows the
  program writes (the same members as upstream's `exactReachRows`, `mem_reach_rows`, so the same
  maximum, `demandL_ofTable`), and upstream's `checkpointRowsFrom` read into a list
  (`TableRows.ofTableF_eq`).
- **Nodes.** A node's width is forced once (`forceN`), and its checkpoint widths are built
  once from the literal rows (`forceNs`).
- **Chains.** A `bands` chain does the same at every level.

Every forcing combinator is the identity (`forceN_eq`, …), so the theorem is plain equality:
`peakNeedF_eq : peakNeedF P (litsOf P) t wx wz = peakNeed P t wx wz`.
-/

namespace Shor
namespace Tree

open QubitCount
open Operations (valid_ops)
open RecursivePhaseWorkspace (immediateXNeedBy immediateZNeedBy nextWidthBy immediateNeedBy limbWidth
  PhaseSide)

/-! ## Forcing: identities that make the kernel reduce a value to a literal once -/

section Force

universe u
variable {β : Sort u}

/-- Continue with `n`, reduced to a literal first. -/
def forceN (n : ℕ) (k : ℕ → β) : β :=
  Nat.casesOn (motive := fun _ => β) n (k 0) (fun m => k (m + 1))

theorem forceN_eq (n : ℕ) (k : ℕ → β) : forceN n k = k n := by cases n <;> rfl

/-- Continue with `z`, reduced to a constructor of a literal first. -/
def forceI (z : ℤ) (k : ℤ → β) : β :=
  match z with
  | .ofNat n => forceN n fun n' => k (.ofNat n')
  | .negSucc n => forceN n fun n' => k (.negSucc n')

theorem forceI_eq (z : ℤ) (k : ℤ → β) : forceI z k = k z := by
  cases z <;> simp [forceI, forceN_eq]

def forceNs : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | a :: as, k => forceN a fun a' => forceNs as fun r => k (a' :: r)

theorem forceNs_eq : ∀ (l : List ℕ) (k : List ℕ → β), forceNs l k = k l
  | [], _ => rfl
  | a :: as, k => by simp only [forceNs, forceN_eq, forceNs_eq as]

def forceRow : List ℤ → (List ℤ → β) → β
  | [], k => k []
  | a :: as, k => forceI a fun a' => forceRow as fun r => k (a' :: r)

theorem forceRow_eq : ∀ (l : List ℤ) (k : List ℤ → β), forceRow l k = k l
  | [], _ => rfl
  | a :: as, k => by simp only [forceRow, forceI_eq, forceRow_eq as]

def forceRows : List (List ℤ) → (List (List ℤ) → β) → β
  | [], k => k []
  | r :: rs, k => forceRow r fun r' => forceRows rs fun t => k (r' :: t)

theorem forceRows_eq : ∀ (l : List (List ℤ)) (k : List (List ℤ) → β), forceRows l k = k l
  | [], _ => rfl
  | r :: rs, k => by simp only [forceRows, forceRow_eq, forceRows_eq rs]

/-- Continue with a limb box (a list of `(lo, hi)` bounds), every bound reduced to a literal first. -/
def forceBox : List (ℤ × ℤ) → (List (ℤ × ℤ) → β) → β
  | [], k => k []
  | (a, b) :: bs, k => forceI a fun a' => forceI b fun b' => forceBox bs fun r => k ((a', b') :: r)

theorem forceBox_eq : ∀ (l : List (ℤ × ℤ)) (k : List (ℤ × ℤ) → β), forceBox l k = k l
  | [], _ => rfl
  | (a, b) :: bs, k => by simp only [forceBox, forceI_eq, forceBox_eq bs]

end Force

/-! ## A table's rows, as lists -/

/-- A register as the list of its coefficients. -/
def rowList {k : ℕ} (r : Register k) : List ℤ := (List.finRange k).map r

/-- A list of coefficients read back as a register. -/
def rowFn (k : ℕ) (l : List ℤ) : Register k := fun j => l.getD j.1 0

theorem rowFn_rowList {k : ℕ} (r : Register k) : rowFn k (rowList r) = r := by
  funext j
  simp [rowFn, rowList, List.getD_eq_getElem?_getD]

/-- What the widths read from a table: every row its registers hold, and the row at each
checkpoint. -/
structure TableRows where
  rows : List (List ℤ)
  cps : List (List ℤ)

/-- A state as the list of its registers' coefficient lists. -/
def stL {k : ℕ} (σ : State k) : List (List ℤ) := (List.finRange k).map fun i => rowList (σ i)

/-- A listed state read back as a state. -/
def fromL (k : ℕ) (s : List (List ℤ)) : State k := fun i j => (s.getD i.1 []).getD j.1 0

theorem fromL_stL {k : ℕ} (σ : State k) : fromL k (stL σ) = σ := by
  funext i j
  simp [fromL, stL, rowList, List.getD_eq_getElem?_getD]

/-! ### The rows a table's registers hold, as a list without the repeats a step does not make

A step of a program rewrites at most one register, so the states a run visits hold nothing but the
start state's `k` rows and the one row each executed operation writes. `TableRows.ofTable` lists
exactly those: `k + (executed operations)` rows where the rows of every visited state would be
`(operations + 1) * k`. The two lists have the same members (`mem_reach_rows`), and the widths read
only a maximum over the rows (`exactListMax_congr_of_mem`), so they are equal
(`demandL_ofTable`). -/

/-- The register an operation rewrites (none for `phaseProduct`). -/
def opDst {k : ℕ} : valid_ops k → Option (Fin k)
  | .shiftL i _ => some i
  | .shiftR i _ => some i
  | .negate i => some i
  | .addScaled d _ _ _ => some d
  | .phaseProduct _ => none

/-- The row of `σ` that `opDst` names, as a list of at most one row. -/
def wrow {k : ℕ} (σ : State k) : Option (Fin k) → List (List ℤ)
  | none => []
  | some i => [rowList (σ i)]

/-- The rows the executed operations write, in order: after each operation that runs, the row it
rewrote. Stops where `applyOp?` stops, as `exactReachStates` does. -/
def writtenRows {k : ℕ} : State k → Prog k → List (List ℤ)
  | _, [] => []
  | σ, op :: ops =>
      match applyOp? σ op with
      | none => []
      | some σ' => wrow σ' (opDst op) ++ writtenRows σ' ops

/-- Upstream's rows of a table, read into lists: the start state's rows and the rows the program
writes (not the rows of every visited state; see `mem_reach_rows`). -/
def TableRows.ofTable (T : ToomCookTable) : TableRows :=
  ⟨stL (State.start_state (k := T.k)) ++ writtenRows State.start_state T.ops,
    (checkpointRowsFrom State.start_state T.ops).map rowList⟩

/-- The rows of every band of a policy, in band order. -/
def litsOf (P : ShorLoweringPolicy) : List TableRows :=
  P.bands.map fun b => TableRows.ofTable b.table

/-- A listed state's rows are those of the state it was listed from. -/
theorem mem_stL {k : ℕ} (σ : State k) (l : List ℤ) : l ∈ stL σ ↔ ∃ i, rowList (σ i) = l := by
  simp [stL]

theorem wrow_mem {k : ℕ} (σ : State k) (d : Option (Fin k)) {l : List ℤ} (h : l ∈ wrow σ d) :
    l ∈ stL σ := by
  cases d with
  | none => simp [wrow] at h
  | some i =>
      simp only [wrow, List.mem_singleton] at h
      subst h
      exact (mem_stL σ _).mpr ⟨i, rfl⟩

theorem setReg_apply_ne {k : ℕ} (σ : State k) (i : Fin k) (r : Register k) (j : Fin k) (h : j ≠ i) :
    State.setReg σ i r j = σ j := by
  simp [State.setReg, h]

/-- One operation rewrites at most one register: either `σ' = σ` (no register), or `σ'` is `σ` with
the register `opDst op` replaced. -/
theorem applyOp?_rows {k : ℕ} {σ σ' : State k} {op : valid_ops k} (h : applyOp? σ op = some σ') :
    (opDst op = none ∧ σ' = σ) ∨ (∃ i, opDst op = some i ∧ ∃ r, σ' = State.setReg σ i r) := by
  cases op with
  | shiftL i n =>
      right
      have h' : State.shiftLReg σ i n = σ' := by
        exact Option.some.inj h
      exact ⟨i, rfl, Register.shiftL (σ i) n, h'.symm⟩
  | shiftR i n =>
      right
      refine ⟨i, rfl, ?_⟩
      have h2 : State.shiftRReg? σ i n = some σ' := by
        exact h
      cases hr : Register.shiftR? (σ i) n with
      | none =>
          exfalso
          have h3 : State.shiftRReg? σ i n = none := by
            simp [State.shiftRReg?, hr]
          rw [h3] at h2
          cases h2
      | some r' =>
          have h3 : State.shiftRReg? σ i n = some (State.setReg σ i r') := by
            simp [State.shiftRReg?, hr]
          rw [h3] at h2
          exact ⟨r', (Option.some.inj h2).symm⟩
  | negate i =>
      right
      have h' : State.negateReg σ i = σ' := by
        exact Option.some.inj h
      exact ⟨i, rfl, Register.negate (σ i), h'.symm⟩
  | addScaled d s b sh =>
      right
      have h' : State.addScaledReg σ d s b sh = σ' := by
        exact Option.some.inj h
      exact ⟨d, rfl, Register.addScaled (σ d) (σ s) b sh, h'.symm⟩
  | phaseProduct i =>
      left
      have h' : σ = σ' := by
        exact Option.some.inj h
      exact ⟨rfl, h'.symm⟩

/-- Every row of the state after an operation is a row of the state before it or the row the
operation wrote. -/
theorem stL_step {k : ℕ} {σ σ' : State k} {op : valid_ops k} (h : applyOp? σ op = some σ') {l : List ℤ}
    (hl : l ∈ stL σ') : l ∈ stL σ ∨ l ∈ wrow σ' (opDst op) := by
  rcases applyOp?_rows h with ⟨_, rfl⟩ | ⟨i, hi, r, rfl⟩
  · exact Or.inl hl
  · obtain ⟨j, rfl⟩ := (mem_stL _ l).mp hl
    by_cases hj : j = i
    · subst hj
      right
      rw [hi]
      simp [wrow]
    · left
      rw [setReg_apply_ne σ i r j hj]
      exact (mem_stL σ _).mpr ⟨j, rfl⟩

/-- **The rows of every visited state are the start state's rows and the rows written.** -/
theorem mem_reach_rows {k : ℕ} : ∀ (ops : Prog k) (σ : State k) (l : List ℤ),
    l ∈ (exactReachStates σ ops).flatMap stL ↔ l ∈ stL σ ∨ l ∈ writtenRows σ ops
  | [], σ, l => by simp [exactReachStates, writtenRows]
  | op :: ops, σ, l => by
      simp only [exactReachStates, writtenRows]
      cases hs : applyOp? σ op with
      | none => simp
      | some σ' =>
          have ih := mem_reach_rows ops σ' l
          have hB : l ∈ stL σ' → l ∈ stL σ ∨ l ∈ wrow σ' (opDst op) := fun hl => stL_step hs hl
          have hC : l ∈ wrow σ' (opDst op) → l ∈ stL σ' := fun hl => wrow_mem σ' _ hl
          simp only [exactTab_eq, List.flatMap_cons, List.mem_append, ih]
          tauto

theorem mem_exactReachRows_iff {k : ℕ} (ops : Prog k) (r : Register k) :
    r ∈ exactReachRows ops ↔ ∃ s ∈ exactReachStates State.start_state ops, ∃ i, s i = r := by
  simp [exactReachRows]

theorem exactListMax_congr_of_mem {A B : List ℕ} (h1 : ∀ a ∈ A, a ∈ B) (h2 : ∀ b ∈ B, b ∈ A) :
    exactListMax A = exactListMax B :=
  le_antisymm (exactListMax_le fun a ha => le_exactListMax (h1 a ha))
    (exactListMax_le fun b hb => le_exactListMax (h2 b hb))

/-! ### The same rows, every state forced before the next is computed

Upstream's states are closures, and each one refers to the previous one, so evaluating a late
state's entries walks back through every earlier operation. `reachF` and `checkpointsF` force
each state into a literal list and continue from a function that reads that list. -/

/-- `exactReachStates`, listed, each state forced once. -/
def reachF {k : ℕ} : State k → Prog k → List (List (List ℤ))
  | σ, [] => [stL σ]
  | σ, op :: ops => forceRows (stL σ) fun lit =>
      lit :: (match applyOp? (fromL k lit) op with
        | none => []
        | some σ' => reachF σ' ops)

theorem reachF_eq {k : ℕ} : ∀ (ops : Prog k) (σ : State k),
    reachF σ ops = (exactReachStates σ ops).map stL
  | [], σ => by simp [reachF, exactReachStates]
  | op :: ops, σ => by
      simp only [reachF, forceRows_eq, fromL_stL, exactReachStates, List.map_cons]
      congr 1
      cases applyOp? σ op with
      | none => rfl
      | some σ' => simp only [exactTab_eq, reachF_eq ops σ']

/-- `checkpointRowsFrom`, listed, each state forced once. -/
def checkpointsF {k : ℕ} : State k → Prog k → List (List ℤ)
  | _, [] => []
  | σ, op :: ops => forceRows (stL σ) fun lit =>
      (checkpointRowOf (fromL k lit) op).map rowList ++
        (match applyOp? (fromL k lit) op with
          | none => []
          | some σ' => checkpointsF σ' ops)

theorem checkpointsF_eq {k : ℕ} : ∀ (ops : Prog k) (σ : State k),
    checkpointsF σ ops = (checkpointRowsFrom σ ops).map rowList
  | [], σ => by simp [checkpointsF, checkpointRowsFrom, checkpointRowsArr]
  | op :: ops, σ => by
      simp only [checkpointsF, forceRows_eq, fromL_stL, checkpointRowsFrom, checkpointRowsArr,
        arrState_stArr, List.map_append]
      congr 1
      cases applyOp? σ op with
      | none => rfl
      | some σ' => simpa only [checkpointRowsFrom] using checkpointsF_eq ops σ'

/-- `writtenRows`, each state forced once. -/
def writtenF {k : ℕ} : State k → Prog k → List (List ℤ)
  | _, [] => []
  | σ, op :: ops => forceRows (stL σ) fun lit =>
      match applyOp? (fromL k lit) op with
      | none => []
      | some σ' => wrow σ' (opDst op) ++ writtenF σ' ops

theorem writtenF_eq {k : ℕ} : ∀ (ops : Prog k) (σ : State k), writtenF σ ops = writtenRows σ ops
  | [], σ => rfl
  | op :: ops, σ => by
      simp only [writtenF, forceRows_eq, fromL_stL, writtenRows]
      cases applyOp? σ op with
      | none => rfl
      | some σ' => simp only [writtenF_eq ops σ']

/-- `TableRows.ofTable`, computed with every state forced once. -/
def TableRows.ofTableF (T : ToomCookTable) : TableRows :=
  ⟨stL (State.start_state (k := T.k)) ++ writtenF State.start_state T.ops,
    checkpointsF State.start_state T.ops⟩

theorem TableRows.ofTableF_eq (T : ToomCookTable) : TableRows.ofTableF T = TableRows.ofTable T := by
  simp only [TableRows.ofTableF, TableRows.ofTable, writtenF_eq, checkpointsF_eq]

/-- `litsOf`, computed with every state forced once: the form the kernel evaluates. -/
def litsOfF (P : ShorLoweringPolicy) : List TableRows :=
  P.bands.map fun b => TableRows.ofTableF b.table

theorem litsOfF_eq (P : ShorLoweringPolicy) : litsOfF P = litsOf P := by
  simp only [litsOfF, litsOf, TableRows.ofTableF_eq]

universe v in
def forceTable {β : Sort v} (t : TableRows) (k : TableRows → β) : β :=
  forceRows t.rows fun r => forceRows t.cps fun c => k ⟨r, c⟩

universe v in
theorem forceTable_eq {β : Sort v} (t : TableRows) (k : TableRows → β) : forceTable t k = k t := by
  simp only [forceTable, forceRows_eq]

universe v in
def forceTables {β : Sort v} : List TableRows → (List TableRows → β) → β
  | [], k => k []
  | t :: ts, k => forceTable t fun t' => forceTables ts fun r => k (t' :: r)

universe v in
theorem forceTables_eq {β : Sort v} : ∀ (l : List TableRows) (k : List TableRows → β),
    forceTables l k = k l
  | [], _ => rfl
  | t :: ts, k => by simp only [forceTables, forceTable_eq, forceTables_eq ts]

/-! ## Widths from the rows -/

/-- The limb box of an operand of width `w` at lower-limb width `W`: the `(lo, hi)` bounds of each
of the `k` chunks. They depend on the widths, not on the row. -/
def boxL (k w W : ℕ) : List (ℤ × ℤ) :=
  (List.finRange k).map fun j => (exactLimbLo w W j, exactLimbHi w W j)

/-- `exactRowDemand` of a listed row over a listed box: the bounds are read from the list, not
recomputed for every entry of every row. -/
def rowDemandL (bx : List (ℤ × ℤ)) (r : List ℤ) : ℕ :=
  max (-(List.zipWith (fun (c : ℤ) (b : ℤ × ℤ) => min (c * b.1) (c * b.2)) r bx).sum).toNat
    ((List.zipWith (fun (c : ℤ) (b : ℤ × ℤ) => max (c * b.1) (c * b.2)) r bx).sum + 1).toNat

theorem rowDemandL_boxL {k : ℕ} (w W : ℕ) (r : Register k) :
    rowDemandL (boxL k w W) (rowList r) = exactRowDemand w W r := by
  simp only [rowDemandL, boxL, rowList, exactRowDemand, exactRowLo, exactRowHi,
    List.zipWith_map, List.zipWith_self]

/-- `exactDemand` over listed rows, the two boxes computed once. -/
def demandL (k xw zw : ℕ) (rows : List (List ℤ)) : ℕ :=
  forceBox (boxL k xw (exactLimbWidth k xw zw)) fun bx =>
  forceBox (boxL k zw (exactLimbWidth k xw zw)) fun bz =>
    exactListMax (rows.map fun l => max (rowDemandL bx l) (rowDemandL bz l))

theorem demandL_ofTable (T : ToomCookTable) (xw zw : ℕ) :
    demandL T.k xw zw (TableRows.ofTable T).rows = exactDemand T.ops xw zw := by
  have hrows : (TableRows.ofTable T).rows
      = stL (State.start_state (k := T.k)) ++ writtenRows State.start_state T.ops := rfl
  unfold demandL exactDemand
  simp only [forceBox_eq]
  rw [hrows]
  apply exactListMax_congr_of_mem
  · intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    have hl' := (mem_reach_rows T.ops State.start_state l).mpr (List.mem_append.mp hl)
    obtain ⟨s, hs, hls⟩ := List.mem_flatMap.mp hl'
    obtain ⟨i, rfl⟩ := (mem_stL s l).mp hls
    refine List.mem_map.mpr ⟨s i, ?_, ?_⟩
    · exact (mem_exactReachRows_iff T.ops (s i)).mpr ⟨s, hs, i, rfl⟩
    · simp only [rowDemandL_boxL]
  · intro b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, i, rfl⟩ := (mem_exactReachRows_iff T.ops r).mp hr
    refine List.mem_map.mpr ⟨rowList (s i), ?_, ?_⟩
    · have hfl : rowList (s i) ∈ (exactReachStates State.start_state T.ops).flatMap stL :=
        List.mem_flatMap.mpr ⟨s, hs, (mem_stL s _).mpr ⟨i, rfl⟩⟩
      exact List.mem_append.mpr ((mem_reach_rows T.ops State.start_state _).mp hfl)
    · simp only [rowDemandL_boxL]

/-- The exact width, the demand evaluated once. -/
def exactWidthL (k xw zw : ℕ) (rows : List (List ℤ)) : ℕ :=
  max (forceN (demandL k xw zw rows) fun D => 1 + exactLeastExp D D 0) (floorSignedWidthOfWidths k xw zw)

/-- The child width of table `T` under rule `R`, from its rows. -/
def widthL (R : WidthRule) (T : ToomCookTable) (tr : TableRows) (wx wz : ℕ) : ℕ :=
  match R with
  | .scan => nextWidthBy .scan T.ops wx wz
  | .exact => exactWidthL T.k wx wz tr.rows

theorem widthL_ofTable (R : WidthRule) (T : ToomCookTable) (wx wz : ℕ) :
    widthL R T (TableRows.ofTable T) wx wz = nextWidthBy R T.ops wx wz := by
  cases R with
  | scan => rfl
  | exact =>
      rw [← levelWidth_compile T .exact wx wz]
      simp only [widthL, exactWidthL, forceN_eq, demandL_ofTable]
      rfl

/-- `checkpointWidth`, with the step's width `W` given and the row read from the list. -/
def cpWidthL (T : ToomCookTable) (tr : TableRows) (W wx wz l : ℕ) : ℕ :=
  match tr.cps[l]? with
  | none => W
  | some r =>
      min W (max (rowSignedWidth wx (exactLimbWidth T.k wx wz) (rowFn T.k r))
        (rowSignedWidth wz (exactLimbWidth T.k wx wz) (rowFn T.k r)))

theorem cpWidthL_ofTable (R : WidthRule) (T : ToomCookTable) (wx wz l : ℕ) :
    cpWidthL T (TableRows.ofTable T) (nextWidthBy R T.ops wx wz) wx wz l = checkpointWidth R T wx wz l := by
  simp only [cpWidthL, TableRows.ofTable, checkpointWidth, List.getElem?_map]
  cases (checkpointRowsFrom State.start_state T.ops)[l]? with
  | none => rfl
  | some r => simp only [Option.map_some, rowFn_rowList]

/-- The `2k - 1` checkpoint widths of one step, `cpWidthL` at each checkpoint, the two boxes
computed once for all of them (and each row's demand once per side). -/
def cpsL (T : ToomCookTable) (tr : TableRows) (W wx wz : ℕ) : List ℕ :=
  forceBox (boxL T.k wx (exactLimbWidth T.k wx wz)) fun bx =>
  forceBox (boxL T.k wz (exactLimbWidth T.k wx wz)) fun bz =>
    (List.range (q T.k)).map fun l =>
      match tr.cps[l]? with
      | none => W
      | some r =>
          min W (max (forceN (rowDemandL bx r) fun D => 1 + exactLeastExp D D 0)
            (forceN (rowDemandL bz r) fun D => 1 + exactLeastExp D D 0))

theorem cpsL_ofTable (T : ToomCookTable) (W wx wz : ℕ) :
    cpsL T (TableRows.ofTable T) W wx wz
      = (List.range (q T.k)).map (cpWidthL T (TableRows.ofTable T) W wx wz) := by
  simp only [cpsL, forceBox_eq]
  apply List.map_congr_left
  intro l _
  simp only [cpWidthL, TableRows.ofTable, List.getElem?_map]
  cases (checkpointRowsFrom State.start_state T.ops)[l]? with
  | none => rfl
  | some r => simp only [Option.map_some, rowDemandL_boxL, rowFn_rowList, forceN_eq, rowSignedWidth]

/-- A side's chunk growth to the width `W`. -/
def growL (k w wPhase W : ℕ) : ℕ :=
  ∑ i : Fin k, (W - phaseSplitLogicalWidth w wPhase k i)

theorem growL_x (R : WidthRule) {k : ℕ} (ops : Prog k) (wx wz : ℕ) :
    growL k wx (limbWidth k wx wz) (nextWidthBy R ops wx wz) = immediateXNeedBy R ops wx wz := rfl

theorem growL_z (R : WidthRule) {k : ℕ} (ops : Prog k) (wx wz : ℕ) :
    growL k wz (limbWidth k wx wz) (nextWidthBy R ops wx wz) = immediateZNeedBy R ops wx wz := rfl

/-! ## The chains and the tree -/

/-- The first band whose threshold is at most `n`, with its rows. -/
def chooseL (P : ShorLoweringPolicy) (L : List TableRows) (n : ℕ) : Option (ToomCookTable × TableRows) :=
  ((P.bands.zip L).find? fun b => decide (b.1.threshold ≤ n)).map fun b => (b.1.table, b.2)

theorem chooseL_litsOf (P : ShorLoweringPolicy) (n : ℕ) :
    chooseL P (litsOf P) n = (P.choose n).map fun T => (T, TableRows.ofTable T) := by
  simp only [chooseL, litsOf, ShorLoweringPolicy.choose]
  generalize P.bands = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
      by_cases hb : b.threshold ≤ n
      · simp [hb]
      · simpa [hb] using ih

/-- `Rec.peakReserve` by fuel, every level's width evaluated once. -/
def bandsF (P : ShorLoweringPolicy) (L : List TableRows) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, wx, wz =>
      match chooseL P L (max wx wz) with
      | none => 0
      | some (T, tr) =>
          forceN (widthL P.widthRule T tr wx wz) fun W =>
            if W < max wx wz then
              growL T.k wx (limbWidth T.k wx wz) W + growL T.k wz (limbWidth T.k wx wz) W
                + max (bandsF P L f W W) (Policy.opsScratch P.negation T.ops W)
            else 0

theorem bandsF_eq (P : ShorLoweringPolicy) :
    ∀ (f wx wz : ℕ), max wx wz < f → bandsF P (litsOf P) f wx wz = Rec.peakReserve P wx wz := by
  intro f
  induction f with
  | zero => intro wx wz h; omega
  | succ f ih =>
      intro wx wz h
      rw [bandsF, Rec.peakReserve, chooseL_litsOf]
      cases hT : P.choose (max wx wz) with
      | none => rfl
      | some T =>
          simp only [Option.map_some, forceN_eq, widthL_ofTable, growL_x, growL_z]
          by_cases hrec : nextWidthBy P.widthRule T.ops wx wz < max wx wz
          · simp only [hrec, ↓reduceIte, ↓reduceDIte]
            rw [ih _ _ (by rw [max_self]; omega)]
          · simp only [hrec, ↓reduceIte, ↓reduceDIte]

/-- **`peakNeed` with every piece evaluated once**, from the rows `L` of the policy's bands: nothing
is shared between two visits of a node. The reference for `peakNeedF`, which computes the same number
with one step per `(band, wx, wz)` (`peakNeedF_eq`). -/
def peakNeedU (P : ShorLoweringPolicy) (L : List TableRows) : ShorLoweringTree → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .bands, wx, wz => bandsF P L (max wx wz + 1) wx wz
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          forceN (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) fun W =>
            if h : arity = q T.k ∧ W < max wx wz then
              forceNs (cpsL T (L.getD band ⟨[], []⟩) W wx wz) fun cs =>
                growL T.k wx (limbWidth T.k wx wz) W + growL T.k wz (limbWidth T.k wx wz) W
                  + max (annMax (fun l => peakNeedU P L (children (Fin.cast h.1.symm l))
                            (cs.getD l.val W) (cs.getD l.val W))
                          (annotatePhaseTermsAux T.k 0 T.ops))
                      (Policy.opsScratch P.negation T.ops W)
            else 0

theorem litsOf_getD {P : ShorLoweringPolicy} {band : ℕ} {T : ToomCookTable} (h : P.tableAt band = some T) :
    (litsOf P).getD band ⟨[], []⟩ = TableRows.ofTable T := by
  simp only [ShorLoweringPolicy.tableAt, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  simp [litsOf, List.getD_eq_getElem?_getD, hb]

theorem peakNeedU_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ∀ wx wz, peakNeedU P (litsOf P) t wx wz = peakNeed P t wx wz := by
  induction t with
  | leaf => intro _ _; rfl
  | bands => intro wx wz; exact bandsF_eq P _ wx wz (Nat.lt_succ_self _)
  | node band arity children ih =>
      intro wx wz
      simp only [peakNeedU, peakNeed]
      cases hT : P.tableAt band with
      | none => rfl
      | some T =>
          simp only [litsOf_getD hT, forceN_eq, widthL_ofTable, forceNs_eq, cpsL_ofTable, growL_x, growL_z]
          by_cases h : arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz
          · rw [dite_eq_left h, dite_eq_left h]
            congr 2
            congr 1
            funext l
            have hl : l.val < q T.k := l.isLt
            have hget : ((List.range (q T.k)).map
                (cpWidthL T (TableRows.ofTable T) (nextWidthBy P.widthRule T.ops wx wz) wx wz)).getD l.val
                  (nextWidthBy P.widthRule T.ops wx wz) = checkpointWidth P.widthRule T wx wz l.val := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
              exact cpWidthL_ofTable _ _ _ _ _
            rw [hget, ih]
          · rw [dite_eq_right h, dite_eq_right h]

/-! ## One step per `(band, wx, wz)`

A node's visit starts from three numbers that depend only on its band and its operands' widths:
the common width `W`, the `2k - 1` checkpoint widths, and the arithmetic's scratch at `W`. The same
`(band, wx, wz)` is visited many times (the checkpoints of one level of a Toom-3 table call the same
band at the same width, and so do the levels above them). `peakNeedK` threads a memo of these steps
through its one traversal, in continuation-passing style as the forcing combinators are. The memo is
an index and never an authority: every entry was produced by `stepOf` inside the kernel, and
`MemoOK` says so; a hit returns what a miss would compute (`withStep_spec`). -/

/-- What a node visit needs that depends only on `(band, wx, wz)`: its common width, its checkpoint
widths and its scratch (the last two only where the node can recurse). -/
structure NodeStep where
  W : ℕ
  cs : List ℕ
  scr : ℕ

/-- The steps seen so far, keyed by `(band, wx, wz)`, newest first. -/
abbrev Memo := List ((ℕ × ℕ × ℕ) × NodeStep)

/-- The step of band `band`, whose table is `T`, at widths `wx`, `wz`: the specification of a memo
entry. -/
def stepOf (P : ShorLoweringPolicy) (L : List TableRows) (band : ℕ) (T : ToomCookTable) (wx wz : ℕ) :
    NodeStep :=
  ⟨widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz,
    if widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz < max wx wz then
      cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz
    else [],
    if widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz < max wx wz then
      Policy.opsScratch P.negation T.ops (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)
    else 0⟩

/-- Every entry is the step `stepOf` computes. -/
def MemoOK (P : ShorLoweringPolicy) (L : List TableRows) (m : Memo) : Prop :=
  ∀ e ∈ m, ∃ T, P.tableAt e.1.1 = some T ∧ e.2 = stepOf P L e.1.1 T e.1.2.1 e.1.2.2

/-- Continue with the step of `(band, wx, wz)`, from the memo or computed once, forced to literals, and
added to it. -/
def withStep (P : ShorLoweringPolicy) (L : List TableRows) (m : Memo) (band : ℕ) (T : ToomCookTable)
    (wx wz : ℕ) (k : NodeStep → Memo → ℕ) : ℕ :=
  match m.find? (fun e => decide (e.1 = (band, wx, wz))) with
  | some e => k e.2 m
  | none =>
      forceN (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) fun W =>
      forceNs (if W < max wx wz then cpsL T (L.getD band ⟨[], []⟩) W wx wz else []) fun cs =>
      forceN (if W < max wx wz then Policy.opsScratch P.negation T.ops W else 0) fun scr =>
        k ⟨W, cs, scr⟩ (((band, wx, wz), ⟨W, cs, scr⟩) :: m)

theorem withStep_spec (P : ShorLoweringPolicy) (L : List TableRows) (m : Memo) (band : ℕ)
    (T : ToomCookTable) (wx wz : ℕ) (hT : P.tableAt band = some T) (hm : MemoOK P L m) :
    ∃ m1, MemoOK P L m1 ∧ ∀ k, withStep P L m band T wx wz k = k (stepOf P L band T wx wz) m1 := by
  cases hf : m.find? (fun e => decide (e.1 = (band, wx, wz))) with
  | none =>
      refine ⟨((band, wx, wz), stepOf P L band T wx wz) :: m, ?_, fun k => ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨T, hT, rfl⟩
        · exact hm e he
      · simp only [withStep, hf, forceN_eq, forceNs_eq, stepOf]
  | some e =>
      refine ⟨m, hm, fun k => ?_⟩
      have he := List.mem_of_find?_eq_some hf
      have hk : e.1 = (band, wx, wz) := by simpa using List.find?_some hf
      obtain ⟨T', hT', hs⟩ := hm e he
      rw [hk] at hT' hs
      try dsimp only at hT' hs
      rw [hT] at hT'
      cases Option.some.inj hT'
      simp only [withStep, hf]
      rw [hs]

/-- The largest charge over the checkpoints an annotated program calls, each charge read by a visit
that threads the memo: `annMax` with the memo carried from one checkpoint to the next. -/
def annMaxK {k : ℕ} (visit : Fin (q k) → Memo → (ℕ → Memo → ℕ) → ℕ) :
    List (AnnotatedOp k) → Memo → (ℕ → Memo → ℕ) → ℕ
  | [], m, c => c 0 m
  | ⟨.phaseProduct _, some l⟩ :: rest, m, c =>
      visit l m fun v m1 => forceN v fun v' =>
        annMaxK visit rest m1 fun r m2 => c (max v' r) m2
  | _ :: rest, m, c => annMaxK visit rest m c

theorem annMaxK_spec (P : ShorLoweringPolicy) (L : List TableRows) {k : ℕ}
    (visit : Fin (q k) → Memo → (ℕ → Memo → ℕ) → ℕ) (E : Fin (q k) → ℕ)
    (hv : ∀ (l : Fin (q k)) (m : Memo), MemoOK P L m →
      ∃ m', MemoOK P L m' ∧ ∀ c, visit l m c = c (E l) m') :
    ∀ (ann : List (AnnotatedOp k)) (m : Memo), MemoOK P L m →
      ∃ m', MemoOK P L m' ∧ ∀ c, annMaxK visit ann m c = c (annMax E ann) m' := by
  intro ann
  induction ann with
  | nil => intro m hm; exact ⟨m, hm, fun c => rfl⟩
  | cons a rest ih =>
      intro m hm
      obtain ⟨op, t⟩ := a
      cases op with
      | phaseProduct i =>
          cases t with
          | none =>
              obtain ⟨m', hm', h⟩ := ih m hm
              exact ⟨m', hm', fun c => by simp only [annMaxK, annMax]; exact h c⟩
          | some l =>
              obtain ⟨m1, hm1, h1⟩ := hv l m hm
              obtain ⟨m2, hm2, h2⟩ := ih m1 hm1
              refine ⟨m2, hm2, fun c => ?_⟩
              simp only [annMaxK, annMax]
              rw [h1]
              simp only [forceN_eq]
              rw [h2]
      | shiftL _ _ =>
          obtain ⟨m', hm', h⟩ := ih m hm
          exact ⟨m', hm', fun c => by simp only [annMaxK, annMax]; exact h c⟩
      | shiftR _ _ =>
          obtain ⟨m', hm', h⟩ := ih m hm
          exact ⟨m', hm', fun c => by simp only [annMaxK, annMax]; exact h c⟩
      | negate _ =>
          obtain ⟨m', hm', h⟩ := ih m hm
          exact ⟨m', hm', fun c => by simp only [annMaxK, annMax]; exact h c⟩
      | addScaled _ _ _ _ =>
          obtain ⟨m', hm', h⟩ := ih m hm
          exact ⟨m', hm', fun c => by simp only [annMaxK, annMax]; exact h c⟩

/-- **`peakNeed` with every piece evaluated once and every step once**: `peakNeedU` with the steps of
`(band, wx, wz)` shared through a memo threaded through the traversal. `c` receives the value and the
memo. -/
def peakNeedK (P : ShorLoweringPolicy) (L : List TableRows) :
    ShorLoweringTree → ℕ → ℕ → Memo → (ℕ → Memo → ℕ) → ℕ
  | .leaf, _, _, m, c => c 0 m
  | .bands, wx, wz, m, c => forceN (bandsF P L (max wx wz + 1) wx wz) fun v => c v m
  | .node band arity children, wx, wz, m, c =>
      match P.tableAt band with
      | none => c 0 m
      | some T =>
          withStep P L m band T wx wz fun s m1 =>
            if h : arity = q T.k ∧ s.W < max wx wz then
              annMaxK (fun l m2 c2 => peakNeedK P L (children (Fin.cast h.1.symm l))
                  (s.cs.getD l.val s.W) (s.cs.getD l.val s.W) m2 c2)
                (annotatePhaseTermsAux T.k 0 T.ops) m1 fun a m3 =>
                  c (growL T.k wx (limbWidth T.k wx wz) s.W + growL T.k wz (limbWidth T.k wx wz) s.W
                      + max a s.scr) m3
            else c 0 m1

theorem peakNeedK_spec (P : ShorLoweringPolicy) (L : List TableRows) (t : ShorLoweringTree) :
    ∀ (wx wz : ℕ) (m : Memo), MemoOK P L m →
      ∃ m', MemoOK P L m' ∧ ∀ c, peakNeedK P L t wx wz m c = c (peakNeedU P L t wx wz) m' := by
  induction t with
  | leaf => intro wx wz m hm; exact ⟨m, hm, fun c => rfl⟩
  | bands =>
      intro wx wz m hm
      exact ⟨m, hm, fun c => by simp only [peakNeedK, peakNeedU, forceN_eq]⟩
  | node band arity children ih =>
      intro wx wz m hm
      cases hT : P.tableAt band with
      | none => exact ⟨m, hm, fun c => by simp only [peakNeedK, peakNeedU, hT]⟩
      | some T =>
          obtain ⟨m1, hm1, hws⟩ := withStep_spec P L m band T wx wz hT hm
          by_cases h : arity = q T.k ∧ widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz < max wx wz
          · have hW : (stepOf P L band T wx wz).W
                = widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz := rfl
            have hcs : (stepOf P L band T wx wz).cs
                = cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz := by
              simp only [stepOf, h.2, ↓reduceIte]
            have hscr : (stepOf P L band T wx wz).scr
                = Policy.opsScratch P.negation T.ops (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) := by
              simp only [stepOf, h.2, ↓reduceIte]
            have hv : ∀ (l : Fin (q T.k)) (m2 : Memo), MemoOK P L m2 → ∃ m', MemoOK P L m' ∧ ∀ c,
                peakNeedK P L (children (Fin.cast h.1.symm l))
                    ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                      l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz))
                    ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                      l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)) m2 c
                  = c (peakNeedU P L (children (Fin.cast h.1.symm l))
                    ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                      l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz))
                    ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                      l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz))) m' :=
              fun l m2 hm2 => ih (Fin.cast h.1.symm l) _ _ m2 hm2
            obtain ⟨m3, hm3, hann⟩ := annMaxK_spec P L _ _ hv (annotatePhaseTermsAux T.k 0 T.ops) m1 hm1
            refine ⟨m3, hm3, fun c => ?_⟩
            have hU : peakNeedU P L (.node band arity children) wx wz
                = growL T.k wx (limbWidth T.k wx wz) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)
                  + growL T.k wz (limbWidth T.k wx wz) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)
                  + max (annMax (fun l => peakNeedU P L (children (Fin.cast h.1.symm l))
                      ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                        l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz))
                      ((cpsL T (L.getD band ⟨[], []⟩) (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) wx wz).getD
                        l.val (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)))
                      (annotatePhaseTermsAux T.k 0 T.ops))
                    (Policy.opsScratch P.negation T.ops (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz)) := by
              simp only [peakNeedU, hT, forceN_eq]
              rw [dite_eq_left h]
              simp only [forceNs_eq]
            rw [hU]
            simp only [peakNeedK, hT]
            rw [hws]
            simp only [hW, hcs, hscr]
            rw [dite_eq_left h, hann]
          · have hK : ¬ (arity = q T.k ∧ (stepOf P L band T wx wz).W < max wx wz) := h
            have hU : peakNeedU P L (.node band arity children) wx wz = 0 := by
              simp only [peakNeedU, hT, forceN_eq]
              rw [dite_eq_right h]
            refine ⟨m1, hm1, fun c => ?_⟩
            rw [hU]
            simp only [peakNeedK, hT]
            rw [hws, dite_eq_right hK]

/-- **`peakNeed` with every piece evaluated once and every step once**, from the rows `L` of the
policy's bands: `peakNeedK` with an empty memo. -/
def peakNeedF (P : ShorLoweringPolicy) (L : List TableRows) (t : ShorLoweringTree) (wx wz : ℕ) : ℕ :=
  peakNeedK P L t wx wz [] fun v _ => v

theorem peakNeedF_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ∀ wx wz, peakNeedF P (litsOf P) t wx wz = peakNeed P t wx wz := by
  intro wx wz
  obtain ⟨m', _, h⟩ := peakNeedK_spec P (litsOf P) t wx wz [] (fun e he => by simp at he)
  rw [← peakNeedU_eq P t wx wz]
  exact h (fun v _ => v)

/-- The qubit count with `peakNeedF`, the tables' rows forced once: the form a submission's
numeral is about. -/
theorem signedPhaseProductQubitsF (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (hws : WorkspaceOK P t x z) :
    (lowerSignedPhaseProd P t phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active)
      = x.width + z.width + forceTables (litsOfF P) (fun L => peakNeedF P L t x.width z.width) := by
  rw [forceTables_eq, litsOfF_eq, peakNeedF_eq]
  exact signedPhaseProductQubits P hP t phi x z hws

/-! ## The widths a tree's calls run at

The price of a tree and the figure the results site draws read, for every call, the widths the lowering
hands it. `widthCode` lists them in preorder, from the same definitions the lowering uses
(`nextWidthBy`, `checkpointWidth`): `[0, wx, wz]` a call lowered as a leaf (a leaf, or a node whose band
is missing, whose arity is not its table's `2k − 1`, or whose common width does not shrink the call),
`[1, wx, wz]` a call handed to the thresholds, and `[2, band, k, wx, wz, W, arity]` followed by the
children's codes for a node that recurses: its common width `W < max wx wz` and each child called on
two operands of its own checkpoint width. A node is emitted only when it shrinks its call, so every
node of a kernel-checked code shrinks. `widthCodeF` is the same list with each table's rows and each
node's widths forced once (`widthCodeF_eq`). -/

def widthCode (P : ShorLoweringPolicy) : ShorLoweringTree → ℕ → ℕ → List ℕ
  | .leaf, wx, wz => [0, wx, wz]
  | .bands, wx, wz => [1, wx, wz]
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => [0, wx, wz]
      | some T =>
          if arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz then
            [2, band, T.k, wx, wz, nextWidthBy P.widthRule T.ops wx wz, arity] ++
              ((List.finRange arity).map fun l =>
                widthCode P (children l) (checkpointWidth P.widthRule T wx wz l.val)
                  (checkpointWidth P.widthRule T wx wz l.val)).flatten
          else [0, wx, wz]

def widthCodeF (P : ShorLoweringPolicy) (L : List TableRows) : ShorLoweringTree → ℕ → ℕ → List ℕ
  | .leaf, wx, wz => [0, wx, wz]
  | .bands, wx, wz => [1, wx, wz]
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => [0, wx, wz]
      | some T =>
          forceN (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) fun W =>
            if arity = q T.k ∧ W < max wx wz then
              forceNs (cpsL T (L.getD band ⟨[], []⟩) W wx wz) fun cs =>
                [2, band, T.k, wx, wz, W, arity] ++
                  ((List.finRange arity).map fun l =>
                    widthCodeF P L (children l) (cs.getD l.val W) (cs.getD l.val W)).flatten
            else [0, wx, wz]

theorem widthCodeF_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ∀ wx wz, widthCodeF P (litsOf P) t wx wz = widthCode P t wx wz := by
  induction t with
  | leaf => intro _ _; rfl
  | bands => intro _ _; rfl
  | node band arity children ih =>
      intro wx wz
      simp only [widthCodeF, widthCode]
      cases hT : P.tableAt band with
      | none => rfl
      | some T =>
          simp only [litsOf_getD hT, forceN_eq, widthL_ofTable, forceNs_eq, cpsL_ofTable]
          by_cases h : arity = q T.k ∧ nextWidthBy P.widthRule T.ops wx wz < max wx wz
          · rw [ite_eq_left h, ite_eq_left h]
            congr 2
            apply List.map_congr_left
            intro l _
            have hl : l.val < q T.k := h.1 ▸ l.isLt
            have hget : ((List.range (q T.k)).map
                (cpWidthL T (TableRows.ofTable T) (nextWidthBy P.widthRule T.ops wx wz) wx wz)).getD l.val
                  (nextWidthBy P.widthRule T.ops wx wz) = checkpointWidth P.widthRule T wx wz l.val := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]
              exact cpWidthL_ofTable _ _ _ _ _
            rw [hget, ih]
          · rw [ite_eq_right h, ite_eq_right h]

end Tree
end Shor

#print axioms Shor.Tree.peakNeedF_eq
#print axioms Shor.Tree.signedPhaseProductQubitsF
#print axioms Shor.Tree.widthCodeF_eq
