import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.WidthSoundness
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Interpolation
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.PolicyWorkspace

/-!
# Per-checkpoint child widths for the tree lowering

One recursive step of a table works at the common width `W` (`nextSignedWidthBy`):
every register slot is grown to `W` bits and the table's arithmetic runs at `W`.
The row a slot holds at a given phase-product checkpoint usually needs fewer
bits than `W`. This file provides what the tree lowering needs to hand each
checkpoint's recursive call only those bits:

* `ExtReg.narrow e c`: the low `c` active bits of `e`, with the same reserve.
  `extToInt_narrow_of_fits`: when the signed value of `e` fits `c` bits, the
  narrowed register reads the same value.
* `checkpointRowsFrom`: the row held at each `phaseProduct` of a program, in
  program order, derived from the program's own run.
* `rowSignedWidth`, `checkpointWidth`: the exact signed width of a row over an
  operand's limb box, and the width handed to checkpoint `l`'s child (one
  common width for both operands, never above `W`).
* `checkpoint_fits`: on every source basis state, the value of the slot at
  checkpoint `l` fits `checkpointWidth … l` signed bits, on both operands.
-/

namespace Shor
open Gate
open Operations
open scoped BigOperators

/-! ## Narrowing an extendable register -/

/-- The low `c` active bits of `e`, with `e`'s whole reserve. -/
def ExtReg.narrow (e : ExtReg) (c : ℕ) : ExtReg :=
  ExtReg.withReserve (e.active.take c) e.reserve (by
    have h := e.active_reserve_disjoint
    rw [Disjoint, List.disjoint_left] at h ⊢
    intro q hq
    exact h (List.mem_of_mem_take hq))

theorem ExtReg.narrow_width (e : ExtReg) (c : ℕ) : (e.narrow c).width = min c e.width := by
  simp [ExtReg.narrow, ExtReg.width, ExtReg.withReserve, regSize, Reg.width, Reg.take]

theorem ExtReg.narrow_width_of_le (e : ExtReg) {c : ℕ} (hc : c ≤ e.width) :
    (e.narrow c).width = c := by
  rw [ExtReg.narrow_width]; exact min_eq_left hc

@[simp] theorem ExtReg.narrow_reserve (e : ExtReg) (c : ℕ) : (e.narrow c).reserve = e.reserve := rfl

@[simp] theorem ExtReg.narrow_capacity (e : ExtReg) (c : ℕ) : (e.narrow c).capacity = e.capacity := rfl

theorem ExtReg.narrow_owned_subset (e : ExtReg) (c : ℕ) :
    (e.narrow c).ownedQubits ⊆ e.ownedQubits := by
  intro q hq
  simp only [ExtReg.ownedQubits, ExtReg.narrow, ExtReg.withReserve, Reg.take, List.mem_append] at hq ⊢
  rcases hq with hq | hq
  · exact Or.inl (List.mem_of_mem_take hq)
  · exact Or.inr hq

theorem ExtReg.ownedDisjoint_narrow {x z : ExtReg} (h : ExtReg.OwnedDisjoint x z) (c c' : ℕ) :
    ExtReg.OwnedDisjoint (x.narrow c) (z.narrow c') :=
  List.disjoint_of_subset_left (ExtReg.narrow_owned_subset x c)
    (List.disjoint_of_subset_right (ExtReg.narrow_owned_subset z c') h)

theorem ExtReg.ctrlDisjoint_narrow {ctrl : ℕ} {x z : ExtReg} (h : ExtReg.CtrlDisjoint ctrl x z)
    (c c' : ℕ) : ExtReg.CtrlDisjoint ctrl (x.narrow c) (z.narrow c') :=
  ⟨fun hq => h.1 (ExtReg.narrow_owned_subset x c hq),
   fun hq => h.2 (ExtReg.narrow_owned_subset z c' hq)⟩

/-- Narrowing keeps the reserves, so it keeps them clean. -/
theorem recursiveWorkspaceCleanBasis_narrow {Basis : Type u} [RegEncoding Basis] {x z : ExtReg}
    {b : Basis} (h : RecursiveWorkspaceCleanBasis x z b) (c c' : ℕ) :
    RecursiveWorkspaceCleanBasis (x.narrow c) (z.narrow c') b := h

/-! ## The value of a narrowed register -/

theorem tcDecodeWidth_cases {w : ℕ} (n : ℕ) (hw : 0 < w) :
    (tcDecodeWidth w n = (n : ℤ) ∧ n < 2 ^ (w - 1)) ∨
    (tcDecodeWidth w n = (n : ℤ) - ((2 ^ w : ℕ) : ℤ) ∧ 2 ^ (w - 1) ≤ n) := by
  cases w with
  | zero => omega
  | succ s =>
      simp only [tcDecodeWidth, Nat.add_sub_cancel]
      split
      · exact Or.inl ⟨rfl, ‹_›⟩
      · exact Or.inr ⟨rfl, Nat.le_of_not_lt ‹_›⟩

/-- Two's-complement decoding of the low `c` bits agrees with decoding at the
full width when the full value fits `c` signed bits. -/
theorem tcDecodeWidth_low_of_fits {W c n lo hi : ℕ} (hcW : c ≤ W)
    (hlo : lo < 2 ^ c) (hsplit : n = lo + 2 ^ c * hi)
    (hfit : FitsSignedWidth c (tcDecodeWidth W n)) :
    tcDecodeWidth c lo = tcDecodeWidth W n := by
  obtain ⟨hc, hmin, hmax⟩ := hfit
  have hW : 0 < W := lt_of_lt_of_le hc hcW
  unfold signedMin at hmin
  unfold signedMax at hmax
  have hpcN : (2 : ℕ) ^ c = 2 * 2 ^ (c - 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp [pow_succ, Nat.mul_comm]
  have hpWN : (2 : ℕ) ^ W = 2 ^ c * 2 ^ (W - c) := by
    rw [← pow_add]; congr 1; omega
  have hd1 : ((2 ^ c : ℕ) : ℤ) ∣ tcDecodeWidth W n - (lo : ℤ) := by
    rcases tcDecodeWidth_cases n hW with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, hsplit]; exact ⟨(hi : ℤ), by push_cast; ring⟩
    · rw [h, hsplit, hpWN]; exact ⟨(hi : ℤ) - ((2 ^ (W - c) : ℕ) : ℤ), by push_cast; ring⟩
  have hu : (tcDecodeWidth c lo = (lo : ℤ) ∧ lo < 2 ^ (c - 1)) ∨
      (tcDecodeWidth c lo = (lo : ℤ) - ((2 ^ c : ℕ) : ℤ) ∧ 2 ^ (c - 1) ≤ lo) :=
    tcDecodeWidth_cases lo hc
  have hd2 : ((2 ^ c : ℕ) : ℤ) ∣ tcDecodeWidth c lo - (lo : ℤ) := by
    rcases hu with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; simp
    · rw [h]; exact ⟨-1, by ring⟩
  obtain ⟨t, ht⟩ : ((2 ^ c : ℕ) : ℤ) ∣ tcDecodeWidth W n - tcDecodeWidth c lo := by
    have h := dvd_sub hd1 hd2
    have e : tcDecodeWidth W n - (lo : ℤ) - (tcDecodeWidth c lo - (lo : ℤ))
        = tcDecodeWidth W n - tcDecodeWidth c lo := by ring
    rwa [e] at h
  have hpc : ((2 ^ c : ℕ) : ℤ) = 2 * ((2 ^ (c - 1) : ℕ) : ℤ) := by
    rw [hpcN]; push_cast; ring
  have hloZ : (lo : ℤ) < ((2 ^ c : ℕ) : ℤ) := by exact_mod_cast hlo
  have hApos : (0 : ℤ) < ((2 ^ (c - 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  rw [hpc] at ht hloZ
  have hur : -(((2 ^ (c - 1) : ℕ) : ℤ)) ≤ tcDecodeWidth c lo ∧
      tcDecodeWidth c lo < ((2 ^ (c - 1) : ℕ) : ℤ) := by
    rcases hu with ⟨h, hlt⟩ | ⟨h, hge⟩
    · have : (lo : ℤ) < ((2 ^ (c - 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [h]; constructor <;> omega
    · have : ((2 ^ (c - 1) : ℕ) : ℤ) ≤ (lo : ℤ) := by exact_mod_cast hge
      rw [h, hpc]; constructor <;> omega
  generalize ((2 ^ (c - 1) : ℕ) : ℤ) = A at *
  generalize tcDecodeWidth W n = v at *
  generalize tcDecodeWidth c lo = u at *
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · exfalso; nlinarith
    · exact h
    · exfalso; nlinarith
  subst ht0
  linarith

/-- A register whose signed value fits `c ≤ width` bits reads the same value
on its low `c` bits. -/
theorem extToInt_narrow_of_fits {Basis : Type u} [RegEncoding Basis]
    (e : ExtReg) (c : ℕ) (b : Basis) (hc : c ≤ e.width)
    (hfit : FitsSignedWidth c (extToInt e b)) :
    extToInt (e.narrow c) b = extToInt e b := by
  have hsplit := toNat_take_drop (Basis := Basis) e.active c hc b
  have hlo : RegEncoding.toNat (e.active.take c) b < 2 ^ c := by
    have h := RegEncoding.toNat_lt_ASize (e.active.take c) b
    have hw : regSize (e.active.take c) = c := by
      have hc' : c ≤ e.active.qubits.length := hc
      simp [regSize, Reg.width, Reg.take, hc']
    simpa [ASize, hw] using h
  unfold extToInt at hfit ⊢
  rw [ExtReg.narrow_width_of_le e hc]
  exact tcDecodeWidth_low_of_fits hc hlo hsplit hfit

/-! ## The rows held at the checkpoints -/

/-- The row a `phaseProduct` operation acts on (none for the other operations). -/
def checkpointRowOf {k : ℕ} (σ : State k) : valid_ops k → List (Register k)
  | .phaseProduct i => [σ i]
  | _ => []

/-- `checkpointRowsFrom`, carrying the state as arrays (as `exactReachArr`
does), so that compiled code evaluates every entry once. -/
def checkpointRowsArr {k : ℕ} : Array (Array ℤ) → Prog k → List (Register k)
  | _, [] => []
  | a, op :: ops =>
      checkpointRowOf (arrState a) op ++
        (match applyOp? (arrState a) op with
          | none => []
          | some σ' => checkpointRowsArr (stArr σ') ops)

/-- The row held by the register slot of each `phaseProduct` operation of the
program, in program order, when the program runs from `σ`. Stops at an inexact
right shift (where `run?` fails), as `exactReachStates` does. -/
def checkpointRowsFrom {k : ℕ} (σ : State k) (ops : Prog k) : List (Register k) :=
  checkpointRowsArr (stArr σ) ops

theorem checkpointRowsArr_getElem? {k : ℕ} :
    ∀ (pre : Prog k) (i : Fin k) (rest : Prog k) (a : Array (Array ℤ)) (τ : State k),
      run? pre (arrState a) = some τ →
      (checkpointRowsArr a (pre ++ valid_ops.phaseProduct i :: rest))[phaseProductCount pre]?
        = some (τ i)
  | [], i, rest, a, τ, h => by
      simp only [run?, Option.some.injEq] at h
      subst h
      simp [checkpointRowsArr, checkpointRowOf, phaseProductCount]
  | op :: pre, i, rest, a, τ, h => by
      simp only [run?] at h
      cases hs : applyOp? (arrState a) op with
      | none => rw [hs] at h; cases h
      | some σ1 =>
          rw [hs] at h
          have ih := checkpointRowsArr_getElem? pre i rest (stArr σ1) τ (by rw [arrState_stArr]; exact h)
          cases op <;>
            simp only [List.cons_append, checkpointRowsArr, checkpointRowOf, hs,
              phaseProductCount, List.nil_append, List.getElem?_cons_succ] <;>
            exact ih

/-- The checkpoint numbered `phaseProductCount pre` holds the row the prefix
`pre` leaves in its slot. -/
theorem checkpointRowsFrom_getElem? {k : ℕ} (pre : Prog k) (i : Fin k) (rest : Prog k)
    (σ τ : State k) (h : run? pre σ = some τ) :
    (checkpointRowsFrom σ (pre ++ valid_ops.phaseProduct i :: rest))[phaseProductCount pre]?
      = some (τ i) :=
  checkpointRowsArr_getElem? pre i rest (stArr σ) τ (by rw [arrState_stArr]; exact h)

/-! ## The widths -/

/-- The exact signed width of row `r` over the limb box of an operand of
width `w` split at lower-limb width `Wl`: `1 + ⌈log₂ D⌉` for the row's demand
`D`, the least `E ≥ 1` such that a signed `E`-bit register holds every value
of the row. -/
def rowSignedWidth (w Wl : ℕ) {k : ℕ} (r : Register k) : ℕ :=
  1 + exactLeastExp (exactRowDemand w Wl r) (exactRowDemand w Wl r) 0

theorem rowSignedWidth_spec (w Wl : ℕ) {k : ℕ} (r : Register k) :
    exactRowDemand w Wl r ≤ 2 ^ (rowSignedWidth w Wl r - 1) := by
  have h := (exactLeastExp_spec (exactRowDemand w Wl r) (exactRowDemand w Wl r) 0
    (by simpa using Nat.lt_two_pow_self.le) (fun _ h => absurd h (Nat.not_lt_zero _))).1
  simpa [rowSignedWidth] using h

/-- The operand width handed to the recursive call at checkpoint `l` of one
step of table `T` on operands of widths `wx`, `wz`: the exact signed width of
the row held there, on the wider-demanding of the two operands, and never more
than the step's common width. One width for both operands. -/
def checkpointWidth (R : WidthRule) (T : ToomCookTable) (wx wz l : ℕ) : ℕ :=
  match (checkpointRowsFrom State.start_state T.ops)[l]? with
  | none => RecursivePhaseWorkspace.nextWidthBy R T.ops wx wz
  | some r =>
      min (RecursivePhaseWorkspace.nextWidthBy R T.ops wx wz)
        (max (rowSignedWidth wx (exactLimbWidth T.k wx wz) r)
          (rowSignedWidth wz (exactLimbWidth T.k wx wz) r))

theorem checkpointWidth_le (R : WidthRule) (T : ToomCookTable) (wx wz l : ℕ) :
    checkpointWidth R T wx wz l ≤ RecursivePhaseWorkspace.nextWidthBy R T.ops wx wz := by
  unfold checkpointWidth
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- **Range of a checkpoint.** On every source basis state, the row held at
the checkpoint numbered `phaseProductCount pre` fits `checkpointWidth` signed
bits, on both operands. -/
theorem checkpoint_fits (R : WidthRule) (qs : QSemantics) [RegEncoding qs.Basis]
    (T : ToomCookTable) {x z : ExtReg} (layout : Gate.PhaseProductLayout x z T.k)
    (hcap : (initSignedLayoutState layout).CanGrowToNeeds (neededWidthsBy R x z T.ops))
    (b : qs.Basis) {pre rest : Prog T.k} {i : Fin T.k} {τ : State T.k}
    (hops : T.ops = pre ++ valid_ops.phaseProduct i :: rest)
    (hrun : run? pre State.start_state = some τ) :
    FitsSignedWidth (checkpointWidth R T x.width z.width (phaseProductCount pre))
        (evalRowX (qs := qs) (initSignedLayoutState layout) (τ i) b) ∧
    FitsSignedWidth (checkpointWidth R T x.width z.width (phaseProductCount pre))
        (evalRowZ (qs := qs) (initSignedLayoutState layout) (τ i) b) := by
  have hrow : (checkpointRowsFrom State.start_state T.ops)[phaseProductCount pre]? = some (τ i) := by
    rw [hops]; exact checkpointRowsFrom_getElem? pre i rest _ τ hrun
  have hW := allocated_widths_sound_by R qs layout T.ops hcap b (σ := τ) ⟨pre, _, hops, hrun⟩
  have hnext : RecursivePhaseWorkspace.nextWidthBy R T.ops x.width z.width
      = commonNeededWidth (neededWidthsBy R x z T.ops) :=
    Policy.nextSignedWidthBy_eq_widthModel R T.ops x z
  have hWx := hW.1 i
  have hWz := hW.2 i
  rw [targetSignedLayoutState_xslot_width_by R layout T.ops i hcap, ← hnext] at hWx
  rw [targetSignedLayoutState_zslot_width_by R layout T.ops i hcap, ← hnext] at hWz
  have hrx : FitsSignedWidth (rowSignedWidth x.width (exactLimbWidth T.k x.width z.width) (τ i))
      (evalRowX (qs := qs) (initSignedLayoutState layout) (τ i) b) := by
    obtain ⟨hlo, hhi⟩ := exact_row_bounds _ _ (τ i) (sourceChunkXInt_box qs layout b)
    exact fits_of_exactDemand (by unfold rowSignedWidth; omega) hlo hhi (rowSignedWidth_spec _ _ _)
  have hrz : FitsSignedWidth (rowSignedWidth z.width (exactLimbWidth T.k x.width z.width) (τ i))
      (evalRowZ (qs := qs) (initSignedLayoutState layout) (τ i) b) := by
    obtain ⟨hlo, hhi⟩ := exact_row_bounds _ _ (τ i) (sourceChunkZInt_box qs layout b)
    exact fits_of_exactDemand (by unfold rowSignedWidth; omega) hlo hhi (rowSignedWidth_spec _ _ _)
  unfold checkpointWidth
  rw [hrow]
  dsimp only
  rcases le_total (RecursivePhaseWorkspace.nextWidthBy R T.ops x.width z.width)
      (max (rowSignedWidth x.width (exactLimbWidth T.k x.width z.width) (τ i))
        (rowSignedWidth z.width (exactLimbWidth T.k x.width z.width) (τ i))) with h | h
  · rw [min_eq_left h]; exact ⟨hWx, hWz⟩
  · rw [min_eq_right h]
    exact ⟨FitsSignedWidth_mono (le_max_left _ _) hrx, FitsSignedWidth_mono (le_max_right _ _) hrz⟩

end Shor
