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
  before the next; it equals `TableRows.ofTable`, upstream's own `exactReachRows` and
  `checkpointRowsFrom` read into lists (`TableRows.ofTableF_eq`).
- **Nodes.** A node's width is forced once (`forceN`), and its checkpoint widths are built
  once from the literal rows (`forceNs`).
- **Chains.** A `bands` chain does the same at every level.

Every forcing combinator is the identity (`forceN_eq`, …), so the theorem is plain equality:
`peakNeedF_eq : peakNeedF P (litsOf P) t wx wz = peakNeed P t wx wz`.
-/

namespace Shor
namespace Tree

open QubitCount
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

/-- Upstream's rows of a table, read into lists. -/
def TableRows.ofTable (T : ToomCookTable) : TableRows :=
  ⟨(exactReachRows T.ops).map rowList, (checkpointRowsFrom State.start_state T.ops).map rowList⟩

/-- The rows of every band of a policy, in band order. -/
def litsOf (P : ShorLoweringPolicy) : List TableRows :=
  P.bands.map fun b => TableRows.ofTable b.table

/-! ### The same rows, every state forced before the next is computed

Upstream's states are closures, and each one refers to the previous one, so evaluating a late
state's entries walks back through every earlier operation. `reachF` and `checkpointsF` force
each state into a literal list and continue from a function that reads that list. -/

/-- A state as the list of its registers' coefficient lists. -/
def stL {k : ℕ} (σ : State k) : List (List ℤ) := (List.finRange k).map fun i => rowList (σ i)

/-- A listed state read back as a state. -/
def fromL (k : ℕ) (s : List (List ℤ)) : State k := fun i j => (s.getD i.1 []).getD j.1 0

theorem fromL_stL {k : ℕ} (σ : State k) : fromL k (stL σ) = σ := by
  funext i j
  simp [fromL, stL, rowList, List.getD_eq_getElem?_getD]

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

/-- `TableRows.ofTable`, computed with every state forced once. -/
def TableRows.ofTableF (T : ToomCookTable) : TableRows :=
  ⟨(reachF State.start_state T.ops).flatten, checkpointsF State.start_state T.ops⟩

theorem TableRows.ofTableF_eq (T : ToomCookTable) : TableRows.ofTableF T = TableRows.ofTable T := by
  simp only [TableRows.ofTableF, TableRows.ofTable, reachF_eq, checkpointsF_eq, exactReachRows,
    List.map_flatMap]
  congr 1
  simp only [List.flatMap, List.map_map, Function.comp_def]
  rfl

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

/-- `exactDemand` over listed rows. -/
def demandL (k xw zw : ℕ) (rows : List (List ℤ)) : ℕ :=
  exactListMax (rows.map fun l =>
    max (exactRowDemand xw (exactLimbWidth k xw zw) (rowFn k l))
      (exactRowDemand zw (exactLimbWidth k xw zw) (rowFn k l)))

theorem demandL_ofTable (T : ToomCookTable) (xw zw : ℕ) :
    demandL T.k xw zw (TableRows.ofTable T).rows = exactDemand T.ops xw zw := by
  simp only [demandL, TableRows.ofTable, exactDemand, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, rowFn_rowList]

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

/-- **`peakNeed` with every piece evaluated once**, from the rows `L` of the policy's bands. -/
def peakNeedF (P : ShorLoweringPolicy) (L : List TableRows) : ShorLoweringTree → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .bands, wx, wz => bandsF P L (max wx wz + 1) wx wz
  | .node band arity children, wx, wz =>
      match P.tableAt band with
      | none => 0
      | some T =>
          forceN (widthL P.widthRule T (L.getD band ⟨[], []⟩) wx wz) fun W =>
            if h : arity = q T.k ∧ W < max wx wz then
              forceNs ((List.range (q T.k)).map (cpWidthL T (L.getD band ⟨[], []⟩) W wx wz)) fun cs =>
                growL T.k wx (limbWidth T.k wx wz) W + growL T.k wz (limbWidth T.k wx wz) W
                  + max (annMax (fun l => peakNeedF P L (children (Fin.cast h.1.symm l))
                            (cs.getD l.val W) (cs.getD l.val W))
                          (annotatePhaseTermsAux T.k 0 T.ops))
                      (Policy.opsScratch P.negation T.ops W)
            else 0

theorem litsOf_getD {P : ShorLoweringPolicy} {band : ℕ} {T : ToomCookTable} (h : P.tableAt band = some T) :
    (litsOf P).getD band ⟨[], []⟩ = TableRows.ofTable T := by
  simp only [ShorLoweringPolicy.tableAt, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  simp [litsOf, List.getD_eq_getElem?_getD, hb]

theorem peakNeedF_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    ∀ wx wz, peakNeedF P (litsOf P) t wx wz = peakNeed P t wx wz := by
  induction t with
  | leaf => intro _ _; rfl
  | bands => intro wx wz; exact bandsF_eq P _ wx wz (Nat.lt_succ_self _)
  | node band arity children ih =>
      intro wx wz
      simp only [peakNeedF, peakNeed]
      cases hT : P.tableAt band with
      | none => rfl
      | some T =>
          simp only [litsOf_getD hT, forceN_eq, widthL_ofTable, forceNs_eq, growL_x, growL_z]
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
              forceNs ((List.range (q T.k)).map (cpWidthL T (L.getD band ⟨[], []⟩) W wx wz)) fun cs =>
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
          simp only [litsOf_getD hT, forceN_eq, widthL_ofTable, forceNs_eq]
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
