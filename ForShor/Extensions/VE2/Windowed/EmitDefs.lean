import ForShor.Extensions.VE2.Windowed.ShiftCleanup
import ForShor.Extensions.VE2.FamilyLedger

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

def relabel (ρ : ℕ → ℕ) : NOp → NOp
  | .x q => .x (ρ q)
  | .cx c t => .cx (ρ c) (ρ t)
  | .cz a b => .cz (ρ a) (ρ b)
  | .h q => .h (ρ q)
  | .rot q j ng => .rot (ρ q) j ng
  | .and a b t u v => .and (ρ a) (ρ b) (ρ t) u v
  | .andAdj a b t u v => .andAdj (ρ a) (ρ b) (ρ t) u v
  | .meas q => .meas (ρ q)
  | .ffz f a b => .ffz f (ρ a) (ρ b)
  | .ffrot f q j ng => .ffrot f (ρ q) j ng
  | .When f o => .When f (relabel ρ o)

def mapped (ρ : ℕ → ℕ) (p : NProg) : NProg := p.map (relabel ρ)

noncomputable def physical56 (R : RunLayout) (extras : List ℕ) : NProg :=
  let g := gatherP R extras
  g ++ mapped (place R extras) (GeneralLeaf.program 77 117 heap56) ++ NProg.adj g

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
