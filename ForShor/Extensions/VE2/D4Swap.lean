import ForShor.Extensions.VE2.D4Joint

namespace Shor.VE2.Native.D4.Receipt
open Interpolation TreePeak TCount RunLayout

def ppRows := Tree.rows false 3 tree2 u2

/-- Permute only x and z. The receipt, phase coefficient and widths at each
position stay put, as do every other row and both site annotations. -/
def badRows := ppRows.zipIdx.map fun (r,i) =>
  let donor := if i = 5 then ppRows.getD 10 r else if i = 10 then ppRows.getD 5 r else r
  { r with x := donor.x, z := donor.z }

def details (i : ℕ) := book2.entries[i]?.map fun entry =>
  let row := entry.2
  (entry.1,row.index,row.wx,row.wz,row.acc,row.wrapper.dst.t,row.wrapper.dst.cost,
    row.leaf.dst.t,row.leaf.dst.cost)

def bitAt60 (rows : List (Option (Words Pair))) : Bool :=
  match rows[5]? with
  | some (some w) => w.2.1 (2^1848,1) 0
  | _ => false

section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem equal_charge :
    details 5 = some ([1,4],60,77,77,117,305,21148,268,21148) ∧
    details 10 = some ([3,1],65,77,77,117,305,21148,268,21148) ∧
    tcount tDag 305 = some 21148 ∧ tcount tDag 268 = some 21148 := by
  have table (j : ℕ) (hj : j < tDag.length) := Reference.ve_p17_sound _ _ Reference.ve_p17_certified j hj
  exact ⟨rfl,rfl,(table 305 (by decide +kernel)).trans rfl,(table 268 (by decide +kernel)).trans rfl⟩

theorem same_ledger : badRows.map Row.r = ppRows.map Row.r := rfl

-- At the highest radix-2^264 limb the outer values are 1 and -1.
-- The inner evaluations are 8 and -1, with distinct low bits.
theorem bit_gap : 2^1848 < (2:ℕ)^2106 ∧
    bitAt60 (ppRows.map fun r => some (view r)) = false ∧
    bitAt60 (badRows.map fun r => some (view r)) = true := by decide +kernel

theorem swap_rejected : ¬ Joint book2 u2 tree2 badRows 2 u2Root tu2Root siteS2 siteT2 := by
  intro h
  have eq := congrArg bitAt60 (h.words.2.trans joint2.words.2.symm)
  change bitAt60 (badRows.map fun r => some (view r)) = bitAt60 (ppRows.map fun r => some (view r)) at eq
  rw [bit_gap.2.2,bit_gap.2.1] at eq
  contradiction

#print axioms equal_charge
#print axioms same_ledger
#print axioms bit_gap
#print axioms swap_rejected
end
end Shor.VE2.Native.D4.Receipt
