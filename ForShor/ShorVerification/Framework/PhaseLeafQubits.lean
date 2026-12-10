import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.Audit

/-! # The qubits and the T of the signed-product leaf

`Shor.PhaseLeaf.signedProduct` builds every leaf product by the signed-product arithmetic
(`KickShell.signedProduct`) instead of the board's digital product. This file states what the two hold
and cost on an `lx x lz` leaf, as plain arithmetic on the widths, and the charge a policy that declares the
form pays for its qubits. Nothing here is a count of a lowered circuit: `Implementation/QubitCount/LeafPeak.lean`
puts the charge into the order-finding peak.

* `shellQubitsTotal lx lz = 2 (lx + lz) + 2 lz + 1`, the qubits of the signed-product leaf's compute (its
  operands, the product register, the carry row and one ancilla).
* `boardLeafQubits lx lz = 4 max(lx, lz)`, those of the board's digital leaf in the same count.
* `shellQubitCharge lx lz`, their difference where the shell holds more and `0` where the board's leaf holds
  more: `2 w + 1` on a `w x w` leaf. A leaf of any other form has charge `0` (`PhaseLeaf.charge`).
* `phaseCharge l shapes`: the largest charge among the leaf shapes one phase runs. A phase's leaves run one
  after another, so the phase pays its largest leaf's, not the sum.

The T side is the same closed forms the pricer's engine split gives: `16 w^2 + 24 w - 16` for the board leaf and
`16 w^2` for the shell on a `w x w` leaf (Toffoli and And T; the rotation T is the same). Lean has no T count of a
lowered circuit, so these are arithmetic statements, not costs proved of a circuit.

The two grids at the end are the values of the pricer's functions (`signed_product_leaf.shell_qubits_total`,
`board_leaf_qubits`, `shell_qubit_charge`, `shell_leaf_t_square`, `board_leaf_t_square`) on the grid; `#guard`
checks this file's definitions against them. -/

namespace Shor

namespace PhaseLeaf

/-- The qubits the signed-product leaf holds on an `lx x lz` leaf. -/
def shellQubitsTotal (lx lz : Nat) : Nat := 2 * (lx + lz) + 2 * lz + 1

/-- The qubits the board's digital leaf holds on an `lx x lz` leaf, in the same count. -/
def boardLeafQubits (lx lz : Nat) : Nat := 4 * max lx lz

/-- What the signed-product leaf holds above the board's leaf (natural subtraction: `0` where the board's
leaf holds more). -/
def shellQubitCharge (lx lz : Nat) : Nat := shellQubitsTotal lx lz - boardLeafQubits lx lz

/-- The charge of a leaf of this form on an `lx x lz` leaf: the signed-product leaf's, `0` for every other. -/
def charge : PhaseLeaf → Nat → Nat → Nat
  | .signedProduct, lx, lz => shellQubitCharge lx lz
  | _, _, _ => 0

/-- The charge of one phase: its largest leaf's. -/
def phaseCharge (l : PhaseLeaf) (shapes : List (Nat × Nat)) : Nat :=
  shapes.foldr (fun s a => max (l.charge s.1 s.2) a) 0

theorem shellQubitCharge_square (w : Nat) : shellQubitCharge w w = 2 * w + 1 := by
  unfold shellQubitCharge shellQubitsTotal boardLeafQubits
  rw [Nat.max_self]
  omega

theorem shellQubitCharge_le_total (lx lz : Nat) : shellQubitCharge lx lz ≤ shellQubitsTotal lx lz := by
  unfold shellQubitCharge; omega

theorem shellQubitCharge_eq_zero_iff (lx lz : Nat) :
    shellQubitCharge lx lz = 0 ↔ shellQubitsTotal lx lz ≤ boardLeafQubits lx lz := by
  unfold shellQubitCharge; omega

theorem shellQubitsTotal_eq_boardLeafQubits_add_charge_of_le (lx lz : Nat)
    (h : boardLeafQubits lx lz ≤ shellQubitsTotal lx lz) :
    shellQubitsTotal lx lz = boardLeafQubits lx lz + shellQubitCharge lx lz := by
  unfold shellQubitCharge; omega

theorem charge_signedProduct (lx lz : Nat) : PhaseLeaf.signedProduct.charge lx lz = shellQubitCharge lx lz := rfl

theorem charge_eq_zero_of_ne (l : PhaseLeaf) (h : l.isSignedProduct = false) (lx lz : Nat) : l.charge lx lz = 0 := by
  cases l <;> simp_all [charge, isSignedProduct]

theorem phaseCharge_nil (l : PhaseLeaf) : l.phaseCharge [] = 0 := rfl

theorem phaseCharge_cons (l : PhaseLeaf) (s : Nat × Nat) (t : List (Nat × Nat)) :
    l.phaseCharge (s :: t) = max (l.charge s.1 s.2) (l.phaseCharge t) := rfl

theorem phaseCharge_eq_zero_of_ne (l : PhaseLeaf) (h : l.isSignedProduct = false) (shapes : List (Nat × Nat)) :
    l.phaseCharge shapes = 0 := by
  induction shapes with
  | nil => rfl
  | cons s t ih => rw [phaseCharge_cons, ih, charge_eq_zero_of_ne l h]; rfl

theorem charge_le_phaseCharge (l : PhaseLeaf) (shapes : List (Nat × Nat)) (s : Nat × Nat) (hs : s ∈ shapes) :
    l.charge s.1 s.2 ≤ l.phaseCharge shapes := by
  induction shapes with
  | nil => cases hs
  | cons t u ih =>
    rw [phaseCharge_cons]
    rcases List.mem_cons.mp hs with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A phase's charge is a leaf's charge or `0` (the empty phase). -/
theorem phaseCharge_eq_zero_or_mem (l : PhaseLeaf) (shapes : List (Nat × Nat)) :
    l.phaseCharge shapes = 0 ∨ ∃ s ∈ shapes, l.phaseCharge shapes = l.charge s.1 s.2 := by
  induction shapes with
  | nil => exact Or.inl rfl
  | cons t u ih =>
    rw [phaseCharge_cons]
    rcases Nat.le_total (l.charge t.1 t.2) (l.phaseCharge u) with h | h
    · rw [Nat.max_eq_right h]
      rcases ih with h0 | ⟨s, hs, he⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, he⟩
    · rw [Nat.max_eq_left h]
      exact Or.inr ⟨t, List.mem_cons_self .., rfl⟩

/-! ### The closed forms of the T side -/

/-- T of the board's digital leaf on a `w x w` leaf (Toffoli and And T, compute and uncompute). -/
def boardLeafT (w : Nat) : Nat := 16 * w * w + 24 * w - 16

/-- T of the signed-product leaf on a `w x w` leaf. -/
def shellLeafT (w : Nat) : Nat := 16 * w * w

theorem boardLeafT_sub_shellLeafT (w : Nat) (hw : 1 ≤ w) : boardLeafT w - shellLeafT w = 24 * w - 16 := by
  unfold boardLeafT shellLeafT; omega

theorem shellLeafT_lt_boardLeafT (w : Nat) (hw : 1 ≤ w) : shellLeafT w < boardLeafT w := by
  unfold boardLeafT shellLeafT; omega

/-! ### The values of the pricer's functions on a grid -/

-- sha256 adc51a4d5930ef2f53971a2ed7fd289be5cdec243d36c2c7ad1148f71f1512d4
/-- (lx, lz, shell total, board leaf, charge) -/
def chargeGrid : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 1, 7, 4, 3),
  (1, 2, 11, 8, 3),
  (1, 3, 15, 12, 3),
  (1, 5, 23, 20, 3),
  (1, 8, 35, 32, 3),
  (1, 11, 47, 44, 3),
  (1, 12, 51, 48, 3),
  (1, 20, 83, 80, 3),
  (1, 29, 119, 116, 3),
  (1, 64, 259, 256, 3),
  (1, 402, 1611, 1608, 3),
  (2, 1, 9, 8, 1),
  (2, 2, 13, 8, 5),
  (2, 3, 17, 12, 5),
  (2, 5, 25, 20, 5),
  (2, 8, 37, 32, 5),
  (2, 11, 49, 44, 5),
  (2, 12, 53, 48, 5),
  (2, 20, 85, 80, 5),
  (2, 29, 121, 116, 5),
  (2, 64, 261, 256, 5),
  (2, 402, 1613, 1608, 5),
  (3, 1, 11, 12, 0),
  (3, 2, 15, 12, 3),
  (3, 3, 19, 12, 7),
  (3, 5, 27, 20, 7),
  (3, 8, 39, 32, 7),
  (3, 11, 51, 44, 7),
  (3, 12, 55, 48, 7),
  (3, 20, 87, 80, 7),
  (3, 29, 123, 116, 7),
  (3, 64, 263, 256, 7),
  (3, 402, 1615, 1608, 7),
  (4, 1, 13, 16, 0),
  (4, 2, 17, 16, 1),
  (4, 3, 21, 16, 5),
  (4, 5, 29, 20, 9),
  (4, 8, 41, 32, 9),
  (4, 11, 53, 44, 9),
  (4, 12, 57, 48, 9),
  (4, 20, 89, 80, 9),
  (4, 29, 125, 116, 9),
  (4, 64, 265, 256, 9),
  (4, 402, 1617, 1608, 9),
  (5, 1, 15, 20, 0),
  (5, 2, 19, 20, 0),
  (5, 3, 23, 20, 3),
  (5, 5, 31, 20, 11),
  (5, 8, 43, 32, 11),
  (5, 11, 55, 44, 11),
  (5, 12, 59, 48, 11),
  (5, 20, 91, 80, 11),
  (5, 29, 127, 116, 11),
  (5, 64, 267, 256, 11),
  (5, 402, 1619, 1608, 11),
  (8, 1, 21, 32, 0),
  (8, 2, 25, 32, 0),
  (8, 3, 29, 32, 0),
  (8, 5, 37, 32, 5),
  (8, 8, 49, 32, 17),
  (8, 11, 61, 44, 17),
  (8, 12, 65, 48, 17),
  (8, 20, 97, 80, 17),
  (8, 29, 133, 116, 17),
  (8, 64, 273, 256, 17),
  (8, 402, 1625, 1608, 17),
  (10, 1, 25, 40, 0),
  (10, 2, 29, 40, 0),
  (10, 3, 33, 40, 0),
  (10, 5, 41, 40, 1),
  (10, 8, 53, 40, 13),
  (10, 11, 65, 44, 21),
  (10, 12, 69, 48, 21),
  (10, 20, 101, 80, 21),
  (10, 29, 137, 116, 21),
  (10, 64, 277, 256, 21),
  (10, 402, 1629, 1608, 21),
  (11, 1, 27, 44, 0),
  (11, 2, 31, 44, 0),
  (11, 3, 35, 44, 0),
  (11, 5, 43, 44, 0),
  (11, 8, 55, 44, 11),
  (11, 11, 67, 44, 23),
  (11, 12, 71, 48, 23),
  (11, 20, 103, 80, 23),
  (11, 29, 139, 116, 23),
  (11, 64, 279, 256, 23),
  (11, 402, 1631, 1608, 23),
  (12, 1, 29, 48, 0),
  (12, 2, 33, 48, 0),
  (12, 3, 37, 48, 0),
  (12, 5, 45, 48, 0),
  (12, 8, 57, 48, 9),
  (12, 11, 69, 48, 21),
  (12, 12, 73, 48, 25),
  (12, 20, 105, 80, 25),
  (12, 29, 141, 116, 25),
  (12, 64, 281, 256, 25),
  (12, 402, 1633, 1608, 25),
  (16, 1, 37, 64, 0),
  (16, 2, 41, 64, 0),
  (16, 3, 45, 64, 0),
  (16, 5, 53, 64, 0),
  (16, 8, 65, 64, 1),
  (16, 11, 77, 64, 13),
  (16, 12, 81, 64, 17),
  (16, 20, 113, 80, 33),
  (16, 29, 149, 116, 33),
  (16, 64, 289, 256, 33),
  (16, 402, 1641, 1608, 33),
  (20, 1, 45, 80, 0),
  (20, 2, 49, 80, 0),
  (20, 3, 53, 80, 0),
  (20, 5, 61, 80, 0),
  (20, 8, 73, 80, 0),
  (20, 11, 85, 80, 5),
  (20, 12, 89, 80, 9),
  (20, 20, 121, 80, 41),
  (20, 29, 157, 116, 41),
  (20, 64, 297, 256, 41),
  (20, 402, 1649, 1608, 41),
  (29, 1, 63, 116, 0),
  (29, 2, 67, 116, 0),
  (29, 3, 71, 116, 0),
  (29, 5, 79, 116, 0),
  (29, 8, 91, 116, 0),
  (29, 11, 103, 116, 0),
  (29, 12, 107, 116, 0),
  (29, 20, 139, 116, 23),
  (29, 29, 175, 116, 59),
  (29, 64, 315, 256, 59),
  (29, 402, 1667, 1608, 59),
  (31, 1, 67, 124, 0),
  (31, 2, 71, 124, 0),
  (31, 3, 75, 124, 0),
  (31, 5, 83, 124, 0),
  (31, 8, 95, 124, 0),
  (31, 11, 107, 124, 0),
  (31, 12, 111, 124, 0),
  (31, 20, 143, 124, 19),
  (31, 29, 179, 124, 55),
  (31, 64, 319, 256, 63),
  (31, 402, 1671, 1608, 63),
  (35, 1, 75, 140, 0),
  (35, 2, 79, 140, 0),
  (35, 3, 83, 140, 0),
  (35, 5, 91, 140, 0),
  (35, 8, 103, 140, 0),
  (35, 11, 115, 140, 0),
  (35, 12, 119, 140, 0),
  (35, 20, 151, 140, 11),
  (35, 29, 187, 140, 47),
  (35, 64, 327, 256, 71),
  (35, 402, 1679, 1608, 71),
  (48, 1, 101, 192, 0),
  (48, 2, 105, 192, 0),
  (48, 3, 109, 192, 0),
  (48, 5, 117, 192, 0),
  (48, 8, 129, 192, 0),
  (48, 11, 141, 192, 0),
  (48, 12, 145, 192, 0),
  (48, 20, 177, 192, 0),
  (48, 29, 213, 192, 21),
  (48, 64, 353, 256, 97),
  (48, 402, 1705, 1608, 97),
  (64, 1, 133, 256, 0),
  (64, 2, 137, 256, 0),
  (64, 3, 141, 256, 0),
  (64, 5, 149, 256, 0),
  (64, 8, 161, 256, 0),
  (64, 11, 173, 256, 0),
  (64, 12, 177, 256, 0),
  (64, 20, 209, 256, 0),
  (64, 29, 245, 256, 0),
  (64, 64, 385, 256, 129),
  (64, 402, 1737, 1608, 129),
  (100, 1, 205, 400, 0),
  (100, 2, 209, 400, 0),
  (100, 3, 213, 400, 0),
  (100, 5, 221, 400, 0),
  (100, 8, 233, 400, 0),
  (100, 11, 245, 400, 0),
  (100, 12, 249, 400, 0),
  (100, 20, 281, 400, 0),
  (100, 29, 317, 400, 0),
  (100, 64, 457, 400, 57),
  (100, 402, 1809, 1608, 201),
  (402, 1, 809, 1608, 0),
  (402, 2, 813, 1608, 0),
  (402, 3, 817, 1608, 0),
  (402, 5, 825, 1608, 0),
  (402, 8, 837, 1608, 0),
  (402, 11, 849, 1608, 0),
  (402, 12, 853, 1608, 0),
  (402, 20, 885, 1608, 0),
  (402, 29, 921, 1608, 0),
  (402, 64, 1061, 1608, 0),
  (402, 402, 2413, 1608, 805),
  (2048, 1, 4101, 8192, 0),
  (2048, 2, 4105, 8192, 0),
  (2048, 3, 4109, 8192, 0),
  (2048, 5, 4117, 8192, 0),
  (2048, 8, 4129, 8192, 0),
  (2048, 11, 4141, 8192, 0),
  (2048, 12, 4145, 8192, 0),
  (2048, 20, 4177, 8192, 0),
  (2048, 29, 4213, 8192, 0),
  (2048, 64, 4353, 8192, 0),
  (2048, 402, 5705, 8192, 0)]

/-- (w, shell leaf T, board leaf T) for the w x w leaf -/
def leafTGrid : List (Nat × Nat × Nat) :=
  [(1, 16, 24),
  (2, 64, 96),
  (3, 144, 200),
  (4, 256, 336),
  (5, 400, 504),
  (8, 1024, 1200),
  (10, 1600, 1824),
  (11, 1936, 2184),
  (16, 4096, 4464),
  (29, 13456, 14136),
  (31, 15376, 16104),
  (64, 65536, 67056),
  (402, 2585664, 2595296),
  (2048, 67108864, 67158000)]

#guard chargeGrid.all fun (lx, lz, tot, bd, c) =>
  shellQubitsTotal lx lz == tot && boardLeafQubits lx lz == bd && shellQubitCharge lx lz == c
    && PhaseLeaf.signedProduct.charge lx lz == c

#guard leafTGrid.all fun (w, s, b) => shellLeafT w == s && boardLeafT w == b

#guard chargeGrid.length == 209 && leafTGrid.length == 14

end PhaseLeaf

#assert_axioms Shor.PhaseLeaf.shellQubitCharge_square
#assert_axioms Shor.PhaseLeaf.shellQubitCharge_le_total
#assert_axioms Shor.PhaseLeaf.shellQubitCharge_eq_zero_iff
#assert_axioms Shor.PhaseLeaf.shellQubitsTotal_eq_boardLeafQubits_add_charge_of_le
#assert_axioms Shor.PhaseLeaf.charge_eq_zero_of_ne
#assert_axioms Shor.PhaseLeaf.phaseCharge_eq_zero_of_ne
#assert_axioms Shor.PhaseLeaf.charge_le_phaseCharge
#assert_axioms Shor.PhaseLeaf.phaseCharge_eq_zero_or_mem
#assert_axioms Shor.PhaseLeaf.boardLeafT_sub_shellLeafT
#assert_axioms Shor.PhaseLeaf.shellLeafT_lt_boardLeafT

end Shor
