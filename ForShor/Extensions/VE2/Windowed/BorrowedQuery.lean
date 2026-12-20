import ForShor.Extensions.VE2.SparseJoin

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.SparseJoin

open GeneralLeaf

/-- `Query` with transient access to `[n, n + δ)`. The heap still starts at `n`. -/
structure BorrowedQuery (source : List ℕ → ℕ → ℕ) (τ : ℚ) (wz A n δ : ℕ)
    (chunks : List (List ℕ)) (Q : NProg) : Prop where
  mono : wz ≤ n
  pure : Q.Pure
  cl : ∀ o ∈ Q, sf_Cl o
  bound : Within (fun q => q < n + δ) Q
  run : ∀ a : Model.qs.Basis, Wired.Clean wz a → ∃ x,
    EncodeY.Runs Model.qs Q a x ∧ Wired.Clean n x ∧
      ∀ B ∈ chunks, ∀ j < A, ChunkLaw.possible τ wz A B j →
        source B j < n ∧ RegEncoding.bit (source B j) x =
          (ChunkLaw.lookup τ wz A B (fun i => RegEncoding.bit (zWire wz i) a)).testBit j

end Shor.VE2.Native.SparseJoin
