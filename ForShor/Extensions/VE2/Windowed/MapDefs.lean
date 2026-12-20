import ForShor.Extensions.VE2.Windowed.EmitLedger
import ForShor.Extensions.VE2.Windowed.EraseDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

def MapAgree {B D : Type*} [RegEncoding B] [RegEncoding D]
    (ρ : ℕ → ℕ) (S : Finset ℕ) (x : B) (u : D) : Prop :=
  ∀ i ∈ S, RegEncoding.bit (ρ i) u = RegEncoding.bit i x

def MapFrame {D : Type*} [RegEncoding D] (ρ : ℕ → ℕ) (S : Finset ℕ) (u v : D) : Prop :=
  ∀ i ∉ S.image ρ, RegEncoding.bit i v = RegEncoding.bit i u

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
