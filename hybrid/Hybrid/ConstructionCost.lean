import Hybrid.Resources

namespace Hybrid.ConstructionCost

open Shor

/-- Abstract construction jobs. Charge list stages per visited cons cell, grid
cells for indexing/phase formation/short gate templates, and ripple stages
for constructing the adders and taking their reverses. Arithmetic on one
symbolic coefficient is one job. This is a source-level tariff, with no
assumption about elaborator, evaluator, allocation, or bigint timing. -/
def gridWork (x z : Nat) : Nat := 8*(x+z+1) + 8*x*z

def kmyWork (k : Nat) : Nat := 64*(k+1) + 8*(3*k^2+9*k-2) + 32*(8*k-4)

/-- The three strips use separate grid builders; the lower square uses the
actual one-level KMY plan. Include operand scanning and the disjointness
check with a quadratic membership traversal. -/
def siteWork (x z : Nat) : Nat :=
  let k := min x z / 2
  let prep := 16*(x+z+1) + x*z
  if 2 ≤ k then
    prep + kmyWork k + gridWork (2*k) (z-2*k) +
      gridWork (x-2*k) (2*k) + gridWork (x-2*k) (z-2*k)
  else prep + gridWork x z

theorem siteWork_bound (x z : Nat) : siteWork x z ≤ 512*(x*z+x+z+1) := by
  let k := min x z / 2
  have hx : 2*k ≤ x := by dsimp [k]; omega
  have hz : 2*k ≤ z := by dsimp [k]; omega
  have hm := Nat.mul_le_mul hx hz
  change (if 2 ≤ k then 16*(x+z+1)+x*z + kmyWork k +
    gridWork (2*k) (z-2*k) + gridWork (x-2*k) (2*k) + gridWork (x-2*k) (z-2*k)
    else 16*(x+z+1)+x*z + gridWork x z) ≤ _
  split
  · have hparts : 2*k*(z-2*k)+(x-2*k)*(2*k)+(x-2*k)*(z-2*k)+4*k^2 = x*z := by
      have ha : 2*k + (x-2*k) = x := by omega
      have hb : 2*k + (z-2*k) = z := by omega
      calc
        _ = (2*k+(x-2*k))*(2*k+(z-2*k)) := by ring
        _ = _ := by rw [ha,hb]
    simp only [kmyWork,gridWork]
    have h1 : (3*k^2+9*k-2) ≤ 3*k^2+9*k := Nat.sub_le _ _
    have h2 : 8*k-4 ≤ 8*k := Nat.sub_le _ _
    nlinarith only [hx,hz,hm,hparts,h1,h2,Nat.sub_le x (2*k),Nat.sub_le z (2*k)]
  · simp only [gridWork,Nat.mul_assoc]
    omega

/-- The exact CT recursion paired with its construction tariff. The split
charges list scans, outer sequence nodes and the radix descriptor. -/
def ct (id : String) (a : ℤ) (r : Reg) : LowGate × Nat :=
  if h0 : regSize r = 0 then (.id,1)
  else if h1 : regSize r = 1 then (.H (r.lowQubit (by omega)),2)
  else
    let l := leftReg r
    let z := rightReg r
    let L := ct id a l
    let Z := ct id a z
    let m := (largestSquareResolver id).middle l z (2*(a:ℚ)/ASize r)
    (Z.1 ;; m ;; L.1 ;; .RadixReverse r (regSize r/2),
      L.2 + Z.2 + siteWork (regSize l) (regSize z) + 16*(regSize r+1))
termination_by regSize r
decreasing_by
  all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

theorem ct_circuit (id : String) (a : ℤ) (r : Reg) :
    (ct id a r).1 = scaledCT (largestSquareResolver id).middle a r := by
  rw [ct,scaledCT]
  by_cases h0 : regSize r = 0
  · simp [h0]
  by_cases h1 : regSize r = 1
  · simp [h1]
  simp only [h0,h1,dite_false]
  rw [ct_circuit id a (leftReg r),ct_circuit id a (rightReg r)]
termination_by regSize r
decreasing_by
  all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

theorem ct_bound (id : String) (a : ℤ) (r : Reg) :
    (ct id a r).2 ≤ 2048*(regSize r)^2+1 := by
  by_cases hn : 2 ≤ regSize r
  · have h0 : regSize r ≠ 0 := by omega
    have h1 : regSize r ≠ 1 := by omega
    rw [ct]
    simp only [h0,h1,dite_false]
    let x := regSize (leftReg r)
    let z := regSize (rightReg r)
    have hl : x = regSize r/2 := regSize_leftReg r
    have hz : z = regSize r-regSize r/2 := regSize_rightReg r
    have hsum : x+z = regSize r := by omega
    have hp : 1 ≤ x := by omega
    have hq : 1 ≤ z := by omega
    have hxz : x ≤ x*z := by simpa using Nat.mul_le_mul_left x hq
    have hzx : z ≤ x*z := by simpa using Nat.mul_le_mul_right z hp
    have hb1 := ct_bound id a (leftReg r)
    have hb2 := ct_bound id a (rightReg r)
    have hb3 := siteWork_bound x z
    change (ct id a (leftReg r)).2 + (ct id a (rightReg r)).2 + siteWork x z +
      16*(regSize r+1) ≤ _
    change _ ≤ 2048*x^2+1 at hb1
    change _ ≤ 2048*z^2+1 at hb2
    rw [←hsum]
    nlinarith only [hb1,hb2,hb3,hxz,hzx,hp]
  · by_cases h0 : regSize r = 0
    · rw [ct]; simp [h0]
    · have h1 : regSize r = 1 := by omega
      rw [ct]; simp [h1]
termination_by regSize r
decreasing_by
  all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

/-- Traverse the exact outer execution schedule. A gate here is an already
built fragment; Step 3 charges building its gradients separately. Sequence
and adjoint each charge one node, with repeated subtrees charged per
occurrence even when an implementation shares them. -/
def scheduleWork (id : String) : Execution → Nat
  | .gate _ => 1
  | .ct _ a r => (ct id a r).2
  | .product _ x z _ => siteWork (regSize x) (regSize z)
  | .seq u v => 1 + scheduleWork id u + scheduleWork id v
  | .adj u => 1 + scheduleWork id u

def comparator (id : String) (l : Layout) (N : Nat) : LowGate × Nat :=
  let e := Execution.comparator (largestSquareResolver id).middle l N
  (e.lower, 16 + scheduleWork id e)

def step3 (id : String) {data : Reg} {helper flag : Nat}
    (l : Step3.Layout data helper flag) (N : Nat) : LowGate × Nat :=
  let e := Execution.step3 (largestSquareResolver id).middle l N
  (e.lower, 32*(regSize (Step3.wide l)+1) + scheduleWork id e)

theorem comparator_circuit (id : String) (l : Layout) (N : Nat) :
    (comparator id l N).1 = streamedComparator (largestSquareResolver id).middle l N :=
  Execution.comparator_lower _ _ _

theorem step3_circuit (id : String) {data : Reg} {helper flag : Nat}
    (l : Step3.Layout data helper flag) (N : Nat) :
    (step3 id l N).1 = Step3.step3 (largestSquareResolver id).middle l N :=
  Execution.step3_lower _ _ _

theorem comparator_bound (id : String) (l : Layout) (N : Nat) :
    (comparator id l N).2 ≤
      128 + 8192*(regSize l.accum^2 + regSize l.lowWork^2) +
      2048*(regSize l.lowWork*regSize l.accum+regSize l.lowWork+regSize l.accum+1) +
      1024*(regSize l.highWork*regSize l.accum+regSize l.highWork+regSize l.accum+1) := by
  have a := ct_bound id 1 l.accum
  have b := ct_bound id (-(N:ℤ)) l.lowWork
  have c := ct_bound id 1 l.lowWork
  have d := siteWork_bound (regSize l.lowWork) (regSize l.accum)
  have e := siteWork_bound (regSize l.highWork) (regSize l.accum)
  by_cases hh : regSize l.highWork = 0 <;>
    simp only [comparator,Execution.comparator,Execution.body,hh,ite_true,ite_false,scheduleWork] <;>
    omega

theorem step3_bound (id : String) {data : Reg} {helper flag : Nat}
    (l : Step3.Layout data helper flag) (N : Nat) :
    (step3 id l N).2 ≤
      128+32*regSize (Step3.wide l)+8192*regSize (Step3.wide l)^2 +
      4096*regSize data^2+1024*(regSize data+1) := by
  have a := ct_bound id 1 (Step3.wide l)
  have b := ct_bound id 1 data
  have c := siteWork_bound 1 (regSize data)
  simp only [step3,Execution.step3,scheduleWork,show regSize (qubitReg flag) = 1 from rfl]
  omega

#print axioms comparator_circuit
#print axioms step3_circuit
#print axioms comparator_bound
#print axioms step3_bound
#print axioms siteWork_bound
#print axioms ct_circuit
#print axioms ct_bound

end Hybrid.ConstructionCost