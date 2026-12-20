import ForShor.Extensions.VE2.Windowed.BorrowedQuery
import ForShor.Extensions.VE2.Windowed.ChunkResult

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit

open GeneralLeaf ChunkProgram
noncomputable section

structure Block where
  first : ℕ
  rest : List ℕ
  fwd : List ℕ
  rev : List ℕ

def Block.B (b : Block) := b.first :: b.rest

abbrev Source := List ℕ → ℕ → ℕ

def D (wz : ℕ) (b : Block) := b.B.map (zWire wz)

def R (source : Source) (A : ℕ) (b : Block) :=
  (List.range A).map (source b.B)

def table (τ : ℚ) (wz A : ℕ) (B : List ℕ) (u : List Bool) : ℕ :=
  ((B.zip u).map fun p => if p.2 then Leaf.encC τ wz A p.1 else 0).sum % 2 ^ A

def visit (source : Source) (τ : ℚ) (wz A : ℕ) (b : Block) (S : List ℕ) : NProg :=
  query (zWire wz b.first) (b.rest.map (zWire wz)) S (R source A b) (table τ wz A b.B)

def Q (source : Source) (τ : ℚ) (wz A : ℕ) : List Block → NProg
  | [] => []
  | b :: bs => visit source τ wz A b b.fwd ++ Q source τ wz A bs

def U (source : Source) (τ : ℚ) (wz A : ℕ) : List Block → NProg
  | [] => []
  | b :: bs => U source τ wz A bs ++ visit source τ wz A b b.rev

def cost : List Block → ℕ
  | [] => 0
  | b :: bs => (2 ^ (b.B.length + 1) - 4) + cost bs

structure Layout (source : Source) (wz A cap : ℕ) (b : Block) (S : List ℕ) : Prop where
  distinct : (zWire wz b.first :: (b.rest.map (zWire wz) ++ S ++ R source A b)).Nodup
  enough : (b.rest.map (zWire wz)).length ≤ S.length
  scratch : ∀ q ∈ S, wz ≤ q
  support : ∀ q ∈ D wz b ++ S ++ R source A b, q < cap

def ports (source : Source) (A : ℕ) (b : Block) := R source A b ++ b.fwd ++ b.rev

structure LocalGood (source : Source) (wz A n δ bound : ℕ) (b : Block) : Prop where
  address : ∀ q ∈ D wz b, q < wz
  word : ∀ q ∈ R source A b, wz ≤ q ∧ q < n
  forward : Layout source wz A (n + δ) b b.fwd
  reverse : Layout source wz A bound b b.rev

/-- Only an earlier *word* persists across later visits. -/
def Apart (source : Source) (A : ℕ) (b : Block) (bs : List Block) : Prop :=
  ∀ c ∈ bs, ∀ q ∈ ports source A c, q ∉ R source A b

def Good (source : Source) (wz A n δ bound : ℕ) : List Block → Prop
  | [] => True
  | b :: bs => LocalGood source wz A n δ bound b ∧ Apart source A b bs ∧
      Good source wz A n δ bound bs

def Ready (source : Source) (A : ℕ) (t : Model.qs.Basis) : List Block → Prop
  | [] => True
  | b :: bs => (∀ q ∈ ports source A b, RegEncoding.bit q t = false) ∧
      Ready source A t bs

structure Static (cap count : ℕ) (p : NProg) : Prop where
  pure : p.Pure
  cl : ∀ o ∈ p, sf_Cl o
  support : Within (fun q => q < cap) p
  ands : cnt NOp.nAnd p = count
  adjs : cnt NOp.nAdj p = count
  meas : p.numMeas = count
  tcost : p.tcost = 4 * count

def Loaded (source : Source) (τ : ℚ) (wz A n : ℕ) (b : Block)
    (t y : Model.qs.Basis) : Prop :=
  ∀ j < A, source b.B j < n ∧ RegEncoding.bit (source b.B j) y =
    (ChunkLaw.lookup τ wz A b.B (fun i => RegEncoding.bit (zWire wz i) t)).testBit j

end
end Shor.VE2.Native.Visit
