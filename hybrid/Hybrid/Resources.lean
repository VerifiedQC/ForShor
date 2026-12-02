import Hybrid.RectFamily
import Hybrid.CTProvider
import Hybrid.CircuitIR
import Hybrid.ExecutedSites

namespace Hybrid.Resources

open Shor PhaseProduct.Physical
open PhaseProduct.Physical.Cuccaro PhaseProduct.Physical.KMY

local infixr:65 " +ᵣ " => GateResources.seq

private theorem seq_zero (r : GateResources) : r +ᵣ ({} : GateResources) = r := by
  cases r
  simp [GateResources.seq]

private theorem zero_seq (r : GateResources) : ({} : GateResources) +ᵣ r = r := by
  cases r
  simp [GateResources.seq]

private theorem seq_assoc (a b c : GateResources) :
    (a +ᵣ b) +ᵣ c = a +ᵣ (b +ᵣ c) := by
  cases a; cases b; cases c
  simp [GateResources.seq,Nat.add_assoc,max_assoc]

private theorem seq_comm (a b : GateResources) : a +ᵣ b = b +ᵣ a := by
  cases a; cases b
  simp [GateResources.seq,Nat.add_comm,max_comm]

private theorem total_seq (a b : GateResources) : (a +ᵣ b).totalGates = a.totalGates+b.totalGates := by
  simp [GateResources.seq,GateResources.totalGates]
  omega

def physical (M : LowGateResourceModel) (p : Circuit Nat) : GateResources :=
  LowGate.resources M (lowerPhysical p)

theorem physical_append (M : LowGateResourceModel) (a b : Circuit Nat) :
    physical M (a++b) = physical M a +ᵣ physical M b := by
  induction a with
  | nil => simp [physical,StreamedComparator.ForShor.lowerPhased,LowGate.resources,zero_seq]
  | cons g a ih =>
    change LowGate.resources M (StreamedComparator.ForShor.lowerPhaseGate g) +ᵣ physical M (a++b) =
      (LowGate.resources M (StreamedComparator.ForShor.lowerPhaseGate g) +ᵣ physical M a) +ᵣ physical M b
    rw [ih,seq_assoc]

theorem physical_inverse (M : LowGateResourceModel) (p : Circuit Nat) :
    physical M (inverse p) = physical M p := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [inverse_cons,physical_append,ih,seq_comm]
    cases g <;> rfl

def cells (control : Option Nat) (n : Nat) : GateResources :=
  match control with
  | none => {cnot := 2*n, rz := 3*n}
  | some _ => {cnot := 2*n, toffoli := 2*n, rz := 5*n}

def ripple (n : Nat) : GateResources := {cnot := 2*n, toffoli := n}

theorem cells_add (control : Option Nat) (a b : Nat) :
    cells control (a+b) = cells control a +ᵣ cells control b := by
  cases control <;> simp [cells,GateResources.seq,Nat.mul_add]

theorem ripple_add (a b : Nat) : ripple (a+b) = ripple a +ᵣ ripple b := by
  simp [ripple,GateResources.seq,Nat.mul_add]

theorem cell_exact (M : LowGateResourceModel) (k : Option Nat) (a b : Nat) (φ : ℚ) :
    physical M (cell k a b φ) = cells k 1 := by
  cases k <;> rfl

private theorem sequence_exact (M : LowGateResourceModel) (k : Option Nat)
    {n : Nat} (f : Fin n → Circuit Nat) (m : Nat)
    (h : ∀ i, physical M (f i) = cells k m) :
    physical M (PhaseProduct.Physical.sequence f) = cells k (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul]; cases k <;> rfl
  | succ n ih =>
    simp only [PhaseProduct.Physical.sequence,physical_append,h,ih (fun i => f i.succ) (fun i => h i.succ)]
    rw [←cells_add,Nat.succ_mul,Nat.add_comm]

theorem product_exact (M : LowGateResourceModel) (k : Option Nat) (x z : List Nat) (t : ℚ) :
    physical M (product k x z t) = cells k (x.length*z.length) := by
  unfold product phaseGrid
  apply sequence_exact
  intro i
  have h := sequence_exact M k
    (fun j : Fin z.length => cell k (x.get i) (z.get j) (t*2^i.val*2^j.val))
    1 (fun j => cell_exact M k _ _ _)
  simpa only [Nat.mul_one] using h

private theorem up_exact (M : LowGateResourceModel) (d : Nat) (x : Cells Nat) :
    physical M (up d x) = ripple x.length := by
  induction x generalizing d with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨a,b⟩ := p
    simp only [up,physical_append,ih,List.length_cons]
    rw [Nat.add_comm, ripple_add]
    rfl

private theorem down_exact (M : LowGateResourceModel) (d : Nat) (x : Cells Nat) :
    physical M (down d x) = ripple x.length := by
  induction x generalizing d with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨a,b⟩ := p
    simp only [down,physical_append,ih,List.length_cons,ripple_add]
    rfl

private theorem wrap_exact (M : LowGateResourceModel) (a b : Circuit Nat) :
    physical M (wrap a b) = physical M a +ᵣ physical M b +ᵣ physical M a := by
  simp only [wrap,physical_append,physical_inverse]

private theorem against_exact (M : LowGateResourceModel) (k : Option Nat) (d : Nat)
    (z : Cells Nat) (t : ℚ) :
    physical M (against k d z t) = cells k (2*z.length) := by
  simp only [against,physical_append,product_exact,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,
    src,dst,List.length_map,←cells_add,two_mul]

/-- Literal internal KMY vector includes its phase-grid cells, both passes
of every reversible ripple, and no phase normalization or gate cancellation. -/
theorem internal_exact (M : LowGateResourceModel) (k : Option Nat) (d e : Nat)
    (x z : Cells Nat) (t : ℚ) :
    physical M (internalNode k d e x z t) =
      cells k (2*((x.length+1)*z.length)+8*z.length+2*x.length+x.length*z.length) +ᵣ
      ripple (4*(x.length+z.length)) := by
  simp only [internalNode,node,reuse,dirty,physical_append,product_exact,against_exact,wrap_exact,
    up_exact,down_exact,src,dst,List.length_map,List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add,Nat.one_mul]
  cases k <;> simp [cells,ripple,GateResources.seq] <;> (repeat' first | apply And.intro | exact True.intro | ring)

theorem plan_exact {site : PhaseSite} (M : LowGateResourceModel) (p : KMYPlan site) :
    LowGate.resources M p.provider.circuit =
      cells site.control (3*p.rightFull.length^2+9*p.rightFull.length-2) +ᵣ
        ripple (8*p.rightFull.length-4) := by
  have he : p.leftShort.length + 1 = p.rightFull.length := by simpa using p.equalHalves
  change physical M p.trace.program = _
  rw [p.program_eq,internal_exact]
  have hcells : 2*((p.leftShort.length+1)*p.rightFull.length)+8*p.rightFull.length+
      2*p.leftShort.length+p.leftShort.length*p.rightFull.length =
      3*p.rightFull.length^2+9*p.rightFull.length-2 := by
    rw [← he]
    have hv : 3*(p.leftShort.length+1)^2+9*(p.leftShort.length+1) =
        2*((p.leftShort.length+1)*(p.leftShort.length+1))+8*(p.leftShort.length+1)+
          2*p.leftShort.length+p.leftShort.length*(p.leftShort.length+1)+2 := by ring
    omega
  have hripple : 4*(p.leftShort.length+p.rightFull.length) = 8*p.rightFull.length-4 := by omega
  rw [hcells,hripple]

theorem grid_exact (M : LowGateResourceModel) (site : PhaseSite) (h : site.Apart) :
    LowGate.resources M (site.grid h).circuit = cells site.control (site.left.length*site.right.length) :=
  product_exact M _ _ _ _

#print axioms physical_append
#print axioms physical_inverse
#print axioms product_exact
#print axioms internal_exact
#print axioms plan_exact
#print axioms grid_exact


theorem rectangle_exact {site : PhaseSite} (M : LowGateResourceModel) (r : Rectangle site)
    (h : site.Apart) (p : PhaseProvider r.lower) (root : p.authority = r.lower.rootAuthority) :
    LowGate.resources M (r.provider h p root).circuit =
      LowGate.resources M p.circuit +ᵣ
      cells site.control (r.x0.length*r.z1.length+r.x1.length*r.z0.length+r.x1.length*r.z1.length) := by
  change physical M (PhaseComposition.trace (r.parts h p root)).program = _
  simp only [Rectangle.parts,Rectangle.part,PhaseComposition.trace,PhasePart.trace,
    PhaseProvider.call,Trace.program,physical_append]
  change LowGate.resources M p.circuit +ᵣ
    physical M (product site.control r.x0 r.z1 (site.coefficient*2^r.z0.length)) +ᵣ
    physical M (product site.control r.x1 r.z0 (site.coefficient*2^r.x0.length)) +ᵣ
    physical M (product site.control r.x1 r.z1 (site.coefficient*2^(r.x0.length+r.z0.length))) +ᵣ
    ({} : GateResources) = _
  rw [product_exact,product_exact,product_exact,seq_zero,←cells_add,←cells_add,Nat.add_assoc]

theorem rectangleKMY_exact (M : LowGateResourceModel) (site : PhaseSite) (a : site.Apart)
    (k : Nat) (hk : 2 ≤ k) (hx : 2*k ≤ site.left.length) (hz : 2*k ≤ site.right.length) :
    LowGate.resources M (rectangleKMY site a k hk hx hz).circuit =
      (cells site.control (3*k^2+9*k-2) +ᵣ ripple (8*k-4)) +ᵣ
      cells site.control
        (2*k*(site.right.length-2*k)+(site.left.length-2*k)*(2*k)+
          (site.left.length-2*k)*(site.right.length-2*k)) := by
  let r := Rectangle.split site (2*k)
  have hl : r.lower.left.length = 2*k := by
    simp [r,Rectangle.split,Rectangle.lower,Rectangle.subsite,List.length_take,Nat.min_eq_left hx]
  have hr : r.lower.right.length = 2*k := by
    simp [r,Rectangle.split,Rectangle.lower,Rectangle.subsite,List.length_take,Nat.min_eq_left hz]
  let p := KMYGeometry.plan r.lower k
    (Rectangle.sub_apart a _ _ r.x0_sub r.z0_sub _ _) hk hl hr
  change LowGate.resources M (r.provider a p.provider rfl).circuit = _
  rw [rectangle_exact M r a p.provider rfl,plan_exact]
  have hs : p.rightFull.length = k := KMYGeometry.paired_length _ _ hr
  rw [hs]
  simp [r,Rectangle.split,Rectangle.lower,Rectangle.subsite,List.length_take,Nat.min_eq_left hx,Nat.min_eq_left hz]

/-- Exact structural recurrence for actual CT execution. The radix cost is
the caller's explicit logical tariff for a block permutation. -/
theorem scaledCT_census_rec (M : LowGateResourceModel) (middle : Middle) (a : Int)
    (r : Reg) (hr : 2 ≤ regSize r) :
    LowGate.resources M (scaledCT middle a r) =
      LowGate.resources M (scaledCT middle a (rightReg r)) +ᵣ
      LowGate.resources M (middle (leftReg r) (rightReg r)
        (2 * (a : ℚ) / ASize r)) +ᵣ
      LowGate.resources M (scaledCT middle a (leftReg r)) +ᵣ
      M.radixReverse r (regSize r/2) := by
  rw [scaledCT]
  simp [show regSize r ≠ 0 by omega, show regSize r ≠ 1 by omega,LowGate.resources]

theorem scaledCT_census_empty (M : LowGateResourceModel) (middle : Middle) (a : Int)
    (r : Reg) (hr : regSize r = 0) :
    LowGate.resources M (scaledCT middle a r) = ({} : GateResources) := by
  rw [scaledCT]
  simp [hr,LowGate.resources]

theorem scaledCT_census_single (M : LowGateResourceModel) (middle : Middle) (a : Int)
    (r : Reg) (hr : regSize r = 1) :
    LowGate.resources M (scaledCT middle a r) = ({h := 1} : GateResources) := by
  rw [scaledCT]
  simp [hr,LowGate.resources]

/-- Width-product middle tariff and a linear radix tariff give a quadratic
bound. The theorem applies to the emitted CT, not a cost assigned by width
without checking the actual resolver. -/
theorem scaledCT_total_bound (M : LowGateResourceModel) (middle : Middle) (a : Int)
    (middleRate radixRate : Nat)
    (hm : ∀ x z θ, (LowGate.resources M (middle x z θ)).totalGates ≤
      middleRate * regSize x * regSize z)
    (hp : ∀ r, (M.radixReverse r (regSize r/2)).totalGates ≤ radixRate * regSize r)
    (r : Reg) :
    (LowGate.resources M (scaledCT middle a r)).totalGates ≤
      (middleRate+2*radixRate+1) * (regSize r)^2 := by
  by_cases hn : 2 ≤ regSize r
  · let l := leftReg r
    let z := rightReg r
    let C := middleRate+2*radixRate+1
    have hl : regSize l = regSize r / 2 := regSize_leftReg r
    have hz : regSize z = regSize r - regSize r / 2 := regSize_rightReg r
    have hsum : regSize l + regSize z = regSize r := by omega
    have hl' : 0 < regSize l := by omega
    have hz' : 0 < regSize z := by omega
    have ha := scaledCT_total_bound M middle a middleRate radixRate hm hp l
    have hb := scaledCT_total_bound M middle a middleRate radixRate hm hp z
    have hc := hm l z (2*(a:ℚ)/ASize r)
    have hd := hp r
    have hr : regSize r ≤ 2*regSize l*regSize z := by
      have h1 := Nat.mul_le_mul_left (regSize l) (show 1 ≤ regSize z by omega)
      have h2 := Nat.mul_le_mul_right (regSize z) (show 1 ≤ regSize l by omega)
      simp only [Nat.one_mul,Nat.mul_one] at h1 h2
      rw [Nat.mul_assoc]
      omega
    have hmul := Nat.mul_le_mul_left radixRate hr
    have hlocal : middleRate*regSize l*regSize z + radixRate*(2*regSize l*regSize z) ≤
        2*C*regSize l*regSize z := by
      calc
        _ = (middleRate+2*radixRate) * (regSize l*regSize z) := by ring
        _ ≤ (2*C) * (regSize l*regSize z) :=
          Nat.mul_le_mul_right _ (by dsimp [C]; omega)
        _ = _ := by ring
    have hbudget : C * (regSize l)^2 + C * (regSize z)^2 + 2*C*regSize l*regSize z =
        C * (regSize r)^2 := by rw [←hsum]; ring
    rw [scaledCT_census_rec M middle a r hn]
    simp only [total_seq]
    change (LowGate.resources M (scaledCT middle a z)).totalGates +
        ((LowGate.resources M (middle l z (2*(a:ℚ)/ASize r))).totalGates +
        ((LowGate.resources M (scaledCT middle a l)).totalGates +
        (M.radixReverse r (regSize r/2)).totalGates)) ≤ C*(regSize r)^2
    change _ ≤ C * (regSize l)^2 at ha
    change _ ≤ C * (regSize z)^2 at hb
    omega
  · by_cases h0 : regSize r = 0
    · simp [scaledCT_census_empty M middle a r h0,GateResources.totalGates,h0]
    · have h1 : regSize r = 1 := by omega
      simp [scaledCT_census_single M middle a r h1,GateResources.totalGates,h1]
termination_by regSize r
decreasing_by
  all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

#print axioms rectangle_exact
#print axioms rectangleKMY_exact
#print axioms scaledCT_census_rec
#print axioms scaledCT_total_bound


theorem cells_total_bound (ctrl : Option Nat) (n : Nat) :
    (cells ctrl n).totalGates ≤ 9*n := by
  cases ctrl <;> simp [cells,GateResources.totalGates] <;> omega

private theorem square_total_bound (ctrl : Option Nat) (k : Nat) (hk : 2 ≤ k) :
    (cells ctrl (3*k^2+9*k-2) +ᵣ ripple (8*k-4)).totalGates ≤ 40*(2*k)*(2*k) := by
  have h := cells_total_bound ctrl (3*k^2+9*k-2)
  have hpow : k ≤ k^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  have hrhs : 40*(2*k)*(2*k) = 160*k^2 := by ring
  have hRip : (ripple (8*k-4)).totalGates = 2*(8*k-4)+(8*k-4) := by
    simp [ripple,GateResources.totalGates]
  rw [total_seq,hrhs,hRip]
  omega

/-- Uniform width-product bound derived from the emitted internal KMY
node and all three (possibly empty) grid strips. -/
theorem rectangleKMY_total_bound (M : LowGateResourceModel) (site : PhaseSite) (a : site.Apart)
    (k : Nat) (hk : 2 ≤ k) (hx : 2*k ≤ site.left.length) (hz : 2*k ≤ site.right.length) :
    (LowGate.resources M (rectangleKMY site a k hk hx hz).circuit).totalGates ≤
      40*site.left.length*site.right.length := by
  let X := site.left.length - 2*k
  let Z := site.right.length - 2*k
  let strips := 2*k*Z + X*(2*k) + X*Z
  have hs := square_total_bound site.control k hk
  have hstrip := cells_total_bound site.control strips
  have htotal : 40*(2*k)*(2*k)+40*strips = 40*site.left.length*site.right.length := by
    have hl : site.left.length = 2*k+X := by dsimp [X]; omega
    have hr : site.right.length = 2*k+Z := by dsimp [Z]; omega
    calc
      _ = 40*(2*k+X)*(2*k+Z) := by dsimp [strips]; ring
      _ = _ := by rw [←hl,←hr]
  rw [rectangleKMY_exact, total_seq]
  change (cells site.control (3*k^2+9*k-2) +ᵣ ripple (8*k-4)).totalGates +
    (cells site.control strips).totalGates ≤ _
  omega

theorem largestSquare_total_bound (M : LowGateResourceModel) (site : PhaseSite) (a : site.Apart) :
    (LowGate.resources M (largestSquarePolicy site a).circuit).totalGates ≤
      40*site.left.length*site.right.length := by
  unfold largestSquarePolicy
  dsimp only
  split
  · exact rectangleKMY_total_bound M site a _ _ _ _
  · rw [grid_exact]
    have h := cells_total_bound site.control (site.left.length*site.right.length)
    rw [Nat.mul_assoc]
    omega

theorem largestSquare_middle_total (M : LowGateResourceModel) (id : String) (x z : Reg) (θ : Angle) :
    (LowGate.resources M ((largestSquareResolver id).middle x z θ)).totalGates ≤
      40 * regSize x * regSize z := by
  unfold CTResolver.middle
  split
  · exact largestSquare_total_bound M _ _
  · simp [LowGate.resources,GateResources.totalGates]

theorem largestSquare_CT_total (M : LowGateResourceModel) (id : String) (a : Int) (T : Nat)
    (tariff : ∀ r, (M.radixReverse r (regSize r/2)).totalGates ≤ T * regSize r) (r : Reg) :
    (LowGate.resources M (scaledCT (largestSquareResolver id).middle a r)).totalGates ≤
      (40+2*T+1)*(regSize r)^2 :=
  scaledCT_total_bound M _ a 40 T (largestSquare_middle_total M id) tariff r

#print axioms cells_total_bound
#print axioms rectangleKMY_total_bound
#print axioms largestSquare_total_bound
#print axioms largestSquare_middle_total
#print axioms largestSquare_CT_total


theorem gradient_exact (M : LowGateResourceModel) (xs : List Nat) (angle : ℚ) :
    LowGate.resources M (gradientWires xs angle) = ({rz := xs.length} : GateResources) := by
  induction xs generalizing angle with
  | nil => rfl
  | cons q xs ih =>
    simp [gradientWires,LowGate.resources,ih,GateResources.seq,Nat.add_comm]

def ctCost (M : LowGateResourceModel) (middle : Middle) (a : Int) (r : Reg) : Nat :=
  (LowGate.resources M (scaledCT middle a r)).totalGates

def productCost (M : LowGateResourceModel) (middle : Middle) (x z : Reg) (φ : Angle) : Nat :=
  (LowGate.resources M (middle x z φ)).totalGates

theorem streamBody_total_exact (M : LowGateResourceModel) (middle : Middle) (l : Layout) (N : Nat) :
    let a : Int := -(N : Int)
    (LowGate.resources M (streamBody middle l N)).totalGates =
      2 * ctCost M middle 1 l.accum +
      ctCost M middle a l.lowWork + ctCost M middle 1 l.lowWork +
      productCost M middle l.lowWork l.accum (2*(a:ℚ)/(ASize l.lowWork*ASize l.accum)) +
      productCost M middle l.lowWork l.accum (-2/(ASize l.lowWork*ASize l.accum)) +
      (if regSize l.highWork = 0 then 0
        else productCost M middle l.highWork l.accum (2*(a:ℚ)/ASize l.accum)) := by
  rw [←Execution.body_lower,←Execution.resources_lower]
  simp only [Execution.body]
  split
  all_goals simp only [Execution.resources,Execution.lower,total_seq,ctCost,productCost]
  all_goals push_cast
  all_goals omega

theorem stream_total_exact (M : LowGateResourceModel) (middle : Middle) (l : Layout) (N : Nat) :
    (LowGate.resources M (streamedComparator middle l N)).totalGates =
      6 + 2*(LowGate.resources M (streamBody middle l N)).totalGates := by
  simp only [streamedComparator,computeCopyUncompute,LowGate.resources,total_seq]
  have hc : (LowGate.resources M (maskedCopy l)).totalGates = 3 := rfl
  rw [hc]
  omega

theorem step3_total_exact (M : LowGateResourceModel) (middle : Middle)
    {data : Reg} {helper flag : Nat} (l : Step3.Layout data helper flag) (N : Nat) :
    (LowGate.resources M (Step3.step3 middle l N)).totalGates =
      3+4*ctCost M middle 1 (Step3.wide l)+2*regSize (Step3.wide l)+
      2*ctCost M middle 1 data+
      productCost M middle (qubitReg flag) data (2 * (-(N:ℤ):ℚ) / ASize data) := by
  rw [←Execution.step3_lower,←Execution.resources_lower]
  simp only [Execution.step3,Execution.resources,Execution.lower,ctCost,productCost,phaseGradient,
    gradient_exact,LowGate.resources,total_seq]
  simp [GateResources.totalGates,regSize,Reg.width]
  omega

theorem largestSquare_stream_total_bound (M : LowGateResourceModel) (id : String)
    (T : Nat) (tariff : ∀ r, (M.radixReverse r (regSize r/2)).totalGates ≤ T * regSize r)
    (l : Layout) (N : Nat) :
    (LowGate.resources M (streamedComparator (largestSquareResolver id).middle l N)).totalGates ≤
      6 + 4*(40+2*T+1)*(regSize l.accum^2 + regSize l.lowWork^2) +
      80*(2*regSize l.lowWork + regSize l.highWork)*regSize l.accum := by
  let a : Int := -(N:Int)
  let m := (largestSquareResolver id).middle
  let C := 40+2*T+1
  have hF : ctCost M m 1 l.accum ≤ C*regSize l.accum^2 :=
    largestSquare_CT_total M id 1 T tariff _
  have hL : ctCost M m a l.lowWork ≤ C*regSize l.lowWork^2 :=
    largestSquare_CT_total M id a T tariff _
  have hI : ctCost M m 1 l.lowWork ≤ C*regSize l.lowWork^2 :=
    largestSquare_CT_total M id 1 T tariff _
  have hp : ∀ φ, productCost M m l.lowWork l.accum φ ≤ 40*regSize l.lowWork*regSize l.accum :=
    largestSquare_middle_total M id _ _
  have hh : ∀ φ, productCost M m l.highWork l.accum φ ≤ 40*regSize l.highWork*regSize l.accum :=
    largestSquare_middle_total M id _ _
  have harea : 80*(2*regSize l.lowWork + regSize l.highWork)*regSize l.accum =
      4*(40*regSize l.lowWork*regSize l.accum)+2*(40*regSize l.highWork*regSize l.accum) := by ring
  rw [stream_total_exact,streamBody_total_exact,harea]
  change _ ≤ 6+4*C*(regSize l.accum^2+regSize l.lowWork^2)+
     (4*(40*regSize l.lowWork*regSize l.accum)+2*(40*regSize l.highWork*regSize l.accum))
  have hC : 4*C*(regSize l.accum^2+regSize l.lowWork^2) =
      4*(C*regSize l.accum^2)+4*(C*regSize l.lowWork^2) := by ring
  rw [hC]
  have h1 := hp (2*(a:ℚ)/(ASize l.lowWork*ASize l.accum))
  have h2 := hp (-2/(ASize l.lowWork*ASize l.accum))
  have h3 := hh (2*(a:ℚ)/ASize l.accum)
  change 6+2*(2*ctCost M m 1 l.accum + ctCost M m a l.lowWork + ctCost M m 1 l.lowWork +
      productCost M m l.lowWork l.accum (2*(a:ℚ)/(ASize l.lowWork*ASize l.accum)) +
      productCost M m l.lowWork l.accum (-2/(ASize l.lowWork*ASize l.accum)) +
      (if regSize l.highWork = 0 then 0 else productCost M m l.highWork l.accum (2*(a:ℚ)/ASize l.accum))) ≤ _
  split <;> omega

theorem largestSquare_step3_total_bound (M : LowGateResourceModel) (id : String)
    (T : Nat) (tariff : ∀ r, (M.radixReverse r (regSize r/2)).totalGates ≤ T * regSize r)
    {data : Reg} {helper flag : Nat} (l : Step3.Layout data helper flag) (N : Nat) :
    (LowGate.resources M (Step3.step3 (largestSquareResolver id).middle l N)).totalGates ≤
      3+4*((40+2*T+1)*regSize (Step3.wide l)^2)+2*regSize (Step3.wide l)+
      2*((40+2*T+1)*regSize data^2)+40*regSize data := by
  rw [step3_total_exact]
  have hwide := largestSquare_CT_total M id 1 T tariff (Step3.wide l)
  have hdata := largestSquare_CT_total M id 1 T tariff data
  have hp := largestSquare_middle_total M id (qubitReg flag) data (2 * (-(N:ℤ):ℚ) / ASize data)
  change ctCost M (largestSquareResolver id).middle 1 (Step3.wide l) ≤ _ at hwide
  change ctCost M (largestSquareResolver id).middle 1 data ≤ _ at hdata
  change productCost M (largestSquareResolver id).middle (qubitReg flag) data (2 * (-(N:ℤ):ℚ) / ASize data) ≤ _ at hp
  simp only [show regSize (qubitReg flag) = 1 from rfl,Nat.mul_one] at hp
  omega

#print axioms gradient_exact
#print axioms streamBody_total_exact
#print axioms stream_total_exact
#print axioms step3_total_exact
#print axioms largestSquare_stream_total_bound
#print axioms largestSquare_step3_total_bound

end Hybrid.Resources
