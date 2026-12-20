import ForShor.Extensions.VE2.Windowed.BorrowedQuery
import ForShor.Extensions.VE2.Windowed.ChunkResult

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PrefixLookup

open GeneralLeaf ChunkProgram

/-- Total z-register width for `d` full chunks of size `k` plus one terminal chunk of size `r`. -/
def wzOf (d k r : ℕ) : ℕ := d * k + r

/-- Normalized base wire `p(h) = wz + h * A` for output word `h`. -/
def wordBase (d k r A h : ℕ) : ℕ := wzOf d k r + h * A

/-- Normalized heap start `n = p(d + 1) = wz + (d + 1) * A`. -/
def frontier (d k r A : ℕ) : ℕ := wordBase d k r A (d + 1)

/-- Transient forward scratch spill `δ = r - 1` on the terminal chunk `h = d`. -/
def spill (r : ℕ) : ℕ := r - 1

/-- Ascending contiguous wire interval `[a, a + l)`. -/
def interval (a l : ℕ) : List ℕ := (List.range l).map (a + ·)

/-- Width `b_h` of chunk `h`: `r` on the terminal chunk `h = d`, `k` otherwise. -/
def chunkLen (d k r h : ℕ) : ℕ := if h = d then r else k

/-- Logical z-bit indices `B_h = [h * k, h * k + b_h)` of chunk `h`. -/
def chunkIdx (d k r h : ℕ) : List ℕ := interval (h * k) (chunkLen d k r h)

/-- Full chunk partition `[B_0, ..., B_d]` of `[0, wz)`. -/
def chunksOf (d k r : ℕ) : List (List ℕ) :=
  (List.range (d + 1)).map (chunkIdx d k r)

/-- First (lowest-significance) address wire of chunk `h` under `zWire wz i = wz - 1 - i`. -/
def addrFirst (d k r h : ℕ) : ℕ := zWire (wzOf d k r) (h * k)

/-- Remaining address wires of chunk `h` in low-first order. -/
def addrRest (d k r h : ℕ) : List ℕ :=
  (interval (h * k + 1) (chunkLen d k r h - 1)).map (zWire (wzOf d k r))

/-- Complete low-first address wire list of chunk `h`. -/
def addrWires (d k r h : ℕ) : List ℕ :=
  (chunkIdx d k r h).map (zWire (wzOf d k r))

/-- Reversed physical word-port map: bit `j` of block `B` resides at `p(h) + (A - 1 - j)`. -/
def wordSource (d k r A : ℕ) : List ℕ → ℕ → ℕ := fun B j =>
  wordBase d k r A (B.headD 0 / k) + (A - 1 - j)

/-- Output word wire list of chunk `h` in bit order `j = 0, ..., A - 1`
    (physical slots descend from `p(h) + A - 1` down to `p(h)`). -/
def wordWires (d k r A h : ℕ) : List ℕ :=
  (List.range A).map fun j => wordBase d k r A h + (A - 1 - j)

/-- Table function indexed by traversal bits `u`, low-significance first. -/
def chunkTable (τ : ℚ) (wz A : ℕ) (B : List ℕ) (u : List Bool) : ℕ :=
  ((B.zip u).map fun p => if p.2 then Leaf.encC τ wz A p.1 else 0).sum % 2 ^ A

/-- Forward helper wires for chunk `h`: `[p(h + 1), p(h + 1) + b_h - 1)`.
    Nonterminal visits borrow the next unloaded word; terminal `h = d` spills into `[n, n + δ)`. -/
def fwdHelpers (d k r A h : ℕ) : List ℕ :=
  interval (wordBase d k r A (h + 1)) (chunkLen d k r h - 1)

/-- Reverse helper wires for chunk `h`. The first reverse visit (`h = d`) borrows the first
    `r - 1` released MSB-first Y ports (not the last forward scratch list); later reverse
    visits (`h < d`) borrow the already-zeroed word `h + 1`. -/
def revHelpers (d k r A : ℕ) (releasedY : List ℕ) (h : ℕ) : List ℕ :=
  if h = d then releasedY.take (spill r)
  else interval (wordBase d k r A (h + 1)) (chunkLen d k r h - 1)

/-- Single native chunk query on chunk `h` with helper allocation `S`. -/
def visitChunk (τ : ℚ) (d k r A h : ℕ) (S : List ℕ) : NProg :=
  query (addrFirst d k r h) (addrRest d k r h) S
    (wordWires d k r A h) (chunkTable τ (wzOf d k r) A (chunkIdx d k r h))

/-- Forward prefix program loading chunks `0, 1, ..., h - 1` in ascending order. -/
def forwardPrefix (τ : ℚ) (d k r A : ℕ) : ℕ → NProg
  | 0 => []
  | h + 1 => forwardPrefix τ d k r A h ++ visitChunk τ d k r A h (fwdHelpers d k r A h)

/-- Full forward lookup pass loading all `d + 1` chunks. -/
def forwardProg (τ : ℚ) (d k r A : ℕ) : NProg :=
  forwardPrefix τ d k r A (d + 1)

/-- Reverse unquery prefix program clearing chunks `h - 1, ..., 0` in descending order. -/
def unqueryPrefix (τ : ℚ) (d k r A : ℕ) (releasedY : List ℕ) : ℕ → NProg
  | 0 => []
  | h + 1 => visitChunk τ d k r A h (revHelpers d k r A releasedY h) ++
      unqueryPrefix τ d k r A releasedY h

/-- Full reverse unquery pass clearing all `d + 1` chunks. -/
def unqueryProg (τ : ℚ) (d k r A : ℕ) (releasedY : List ℕ) : NProg :=
  unqueryPrefix τ d k r A releasedY (d + 1)

/-- Per-chunk AND/measurement count `2^(l + 1) - 4`. -/
def chunkAnds (l : ℕ) : ℕ := 2 ^ (l + 1) - 4

/-- Exact AND/measurement count of the first `h` chunks. -/
def prefixCost (d k r : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => prefixCost d k r h + chunkAnds (chunkLen d k r h)

/-- Static purity, classicality, support bound, and exact gate counts for a pass. -/
structure PassStatic (cap count : ℕ) (p : NProg) : Prop where
  pure : p.Pure
  cl : ∀ o ∈ p, sf_Cl o
  support : Within (fun q => q < cap) p
  ands : cnt NOp.nAnd p = count
  adjs : cnt NOp.nAdj p = count
  meas : p.numMeas = count
  tcost : p.tcost = 4 * count

/-- Loaded-prefix state invariant at prefix length `h ≤ d + 1` relative to reference basis `a`.
    Chunks `0, ..., h - 1` hold their exact `ChunkLaw.lookup` words on `[wz, p(h))`;
    every wire outside `[wz, p(h))` agrees with `a` (preserving addresses, unloaded or
    cleared words `[p(h), n)`, released Y ports, controls, catalyst, and spectators). -/
structure PrefixLoaded (τ : ℚ) (d k r A h : ℕ) (a x : Model.qs.Basis) : Prop where
  loaded : ∀ i < h, ∀ j < A,
    RegEncoding.bit (wordBase d k r A i + (A - 1 - j)) x =
      (ChunkLaw.lookup τ (wzOf d k r) A (chunkIdx d k r i)
        (fun t => RegEncoding.bit (zWire (wzOf d k r) t) a)).testBit j
  frame : ∀ q, q < wzOf d k r ∨ wordBase d k r A h ≤ q →
    RegEncoding.bit q x = RegEncoding.bit q a

/-- Basis obtained from `y` by zeroing exactly the word region `[wz, n)` while preserving
    every address wire `< wz` and every spectator / control / catalyst wire `≥ n`. -/
def clearWords (d k r A : ℕ) (y : Model.qs.Basis) : Model.qs.Basis :=
  fun q => if wzOf d k r ≤ q ∧ q < frontier d k r A then false else RegEncoding.bit q y

noncomputable section

/-- Sparse heap compiled over the chunked word ports starting at `n = frontier d k r A`. -/
def sparseHeap (τ : ℚ) (d k r A : ℕ) : Wired.Heap :=
  Wired.compileSparse (wordSource d k r A) τ (wzOf d k r) A (frontier d k r A) (chunksOf d k r)

/-- Released MSB-first Y ports `(sparseHeap).bits.reverse` matching `yWire A H j`. -/
def releasedYPorts (τ : ℚ) (d k r A : ℕ) : List ℕ :=
  (sparseHeap τ d k r A).bits.reverse

/-- Joined heap `Q ++ G` passed into `SparseJoin.measured_borrowed_erase`. -/
def joinedHeap (τ : ℚ) (d k r A : ℕ) : Wired.Heap :=
  SparseJoin.joined (wordSource d k r A) τ (wzOf d k r) A (frontier d k r A)
    (chunksOf d k r) (forwardProg τ d k r A)

end

theorem prefixLoaded_zero_self (τ : ℚ) (d k r A : ℕ) (a : Model.qs.Basis) :
    PrefixLoaded τ d k r A 0 a a where
  loaded := fun _ hi => (Nat.not_lt_zero _ hi).elim
  frame := fun _ _ => rfl

theorem prefixLoaded_zero_eq (τ : ℚ) (d k r A : ℕ) (a x : Model.qs.Basis)
    (h : PrefixLoaded τ d k r A 0 a x) : x = a := by
  apply RegEncoding.basis_ext
  intro q
  apply h.frame q
  simp only [wordBase, Nat.zero_mul, Nat.add_zero]
  exact Nat.lt_or_ge q (wzOf d k r)

theorem clearWords_bit (d k r A : ℕ) (y : Model.qs.Basis) (q : ℕ) :
    RegEncoding.bit q (clearWords d k r A y) =
      if wzOf d k r ≤ q ∧ q < frontier d k r A then false else RegEncoding.bit q y := rfl

#print axioms prefixLoaded_zero_self
#print axioms prefixLoaded_zero_eq
#print axioms clearWords_bit

end Shor.VE2.Native.PrefixLookup
