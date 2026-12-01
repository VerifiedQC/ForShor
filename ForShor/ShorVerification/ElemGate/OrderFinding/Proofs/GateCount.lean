import ForShor.ShorVerification.ElemGate.OrderFinding.Statement
import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Cost
import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.BoundModel.Shor

/-!
# The compiled gate count, node by node

`gates_compile_le`: under a design whose programs have at most `c * (width + 1)` gates, the compiled program of any
lowered circuit, or of its inverse, has at most as many gates as the lowered circuit is charged under
`designCostModel c`. `gateCount_designCostModel_le`: that charge is at most `c + 2` times the charge under the
bound model of `BoundModel/`, whose asymptotic bound is `BoundModel.Policy.shorGateCountBoundFor_of_admissible`.
-/

namespace Shor

namespace ElemGate

theorem gateCount_rotateUp1 : ∀ l : List ℕ, (rotateUp1 l).gateCount = 0
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => by
    show (rotateUp1 (b :: l)).gateCount + 0 = 0
    rw [gateCount_rotateUp1 (b :: l)]

theorem gateCount_rotateUp (l : List ℕ) : ∀ n, (rotateUp l n).gateCount = 0
  | 0 => rfl
  | n + 1 => by
    show (rotateUp1 l).gateCount + (rotateUp l n).gateCount = 0
    rw [gateCount_rotateUp1, gateCount_rotateUp l n]

theorem gateCount_fanOut (c : ℕ) : ∀ ts : List ℕ, (fanOut c ts).gateCount = ts.length
  | [] => rfl
  | t :: ts => by
    show 1 + (fanOut c ts).gateCount = (t :: ts).length
    rw [gateCount_fanOut c ts, List.length_cons]; omega

theorem gateCount_signFan_le (l ts : List ℕ) : (signFan l ts).gateCount ≤ ts.length := by
  unfold signFan
  split
  · exact (gateCount_fanOut _ ts).le
  · exact Nat.zero_le _

theorem gateCount_shiftL_le (l : List ℕ) (n : ℕ) : (shiftL l n).gateCount ≤ min n l.length := by
  unfold shiftL
  split
  · show (rotateUp l n).gateCount + (signFan l (l.take n)).gateCount ≤ min n l.length
    rw [gateCount_rotateUp]
    have h := gateCount_signFan_le l (l.take n)
    rw [List.length_take] at h
    omega
  · exact Nat.zero_le _

theorem gateCount_shiftR_le (l : List ℕ) (n : ℕ) : (shiftR l n).gateCount ≤ min n l.length := by
  unfold shiftR
  split
  · show (signFan l (l.take n)).gateCount + (rotateUp l (l.length - n)).gateCount ≤ min n l.length
    rw [gateCount_rotateUp]
    have h := gateCount_signFan_le l (l.take n)
    rw [List.length_take] at h
    omega
  · exact Nat.zero_le _

theorem gateCount_radixReverse (l : List ℕ) (m : ℕ) : (radixReverse l m).gateCount = 0 := by
  unfold radixReverse
  split
  · exact gateCount_rotateUp _ _
  · rfl

end ElemGate

/-- The scaled-addition program: the design's adder and at most two sign fan-outs. -/
theorem gates_addScaled_le (D : DesignParam) {c : ℕ}
    (hadd : ∀ (sub : Bool) (a b anc : Reg), (D.add sub a b anc).resources.gates ≤ c * (regSize a + 1)) (pool : Reg)
    (sub : Bool) (dst src : ExtReg) (sh : ℕ) :
    (LowGate.addScaled D pool sub dst src sh).resources.gates ≤ (c + 2) * (dst.width + 1) := by
  unfold LowGate.addScaled
  split
  · have ha : regSize (dst.active.drop sh) ≤ dst.width := by
      simp [regSize, Reg.width, Reg.drop, ExtReg.width]
    have hfan := ElemGate.gateCount_signFan_le src.active.qubits
      (pool.take (regSize (dst.active.drop sh) - src.width)).qubits
    have hext : (pool.take (regSize (dst.active.drop sh) - src.width)).qubits.length ≤
        regSize (dst.active.drop sh) := by
      simp only [Reg.take, List.length_take]
      omega
    have hA := hadd sub (dst.active.drop sh)
      (Reg.ofList ((src.active.take (regSize (dst.active.drop sh))).qubits ++
        (pool.take (regSize (dst.active.drop sh) - src.width)).qubits))
      ((pool.drop (regSize (dst.active.drop sh) - src.width)).take (D.addAnc (regSize (dst.active.drop sh))))
    show (Prog.resources (.gate _) + (Prog.resources (D.add _ _ _ _) + Prog.resources (.gate _))).gates ≤ _
    rw [Resources.gates_add, Resources.gates_add, Prog.resources_gate, ElemGate.gates_resources]
    have hmono : c * (regSize (dst.active.drop sh) + 1) ≤ c * (dst.width + 1) := Nat.mul_le_mul_left _ (by omega)
    have : (c + 2) * (dst.width + 1) = c * (dst.width + 1) + 2 * (dst.width + 1) := by ring
    omega
  · exact Nat.zero_le _

theorem gates_gate_adjIf (inv : Bool) (E : ElemGate) : (Prog.gate (E.adjIf inv)).resources.gates = E.gateCount := by
  rw [Prog.resources_gate, ElemGate.gates_resources, ElemGate.gateCount_adjIf]

/-- The compiled program, or that of the inverse, has at most the gates the lowered circuit is charged under the
design's cost model. -/
theorem gates_compile_le (D : DesignParam) {c : ℕ}
    (hadd : ∀ (sub : Bool) (a b anc : Reg), (D.add sub a b anc).resources.gates ≤ c * (regSize a + 1))
    (hneg : ∀ r anc : Reg, (D.negate r anc).resources.gates ≤ c * (regSize r + 1)) (pool : Reg) :
    ∀ (inv : Bool) (g : LowGate), (g.compile D pool inv).resources.gates ≤ LowGate.gateCount (designCostModel c) g
  | inv, .seq U V => by
    have hU := gates_compile_le D hadd hneg pool inv U
    have hV := gates_compile_le D hadd hneg pool inv V
    cases inv
    · show (Prog.resources _ + Prog.resources _).gates ≤ LowGate.gateCount _ U + LowGate.gateCount _ V
      rw [Resources.gates_add]; omega
    · show (Prog.resources _ + Prog.resources _).gates ≤ LowGate.gateCount _ U + LowGate.gateCount _ V
      rw [Resources.gates_add]; omega
  | inv, .adj U => gates_compile_le D hadd hneg pool (!inv) U
  | _, .Negate r => hneg r.active _
  | inv, .AddScaled dst src negSrc sh => gates_addScaled_le D hadd pool (xor negSrc inv) dst src sh
  | inv, .id | inv, .zeroExtend _ _ | inv, .zeroDealloc _ _ => (gates_gate_adjIf inv _).le
  | inv, .H _ | inv, .X _ | inv, .Phase _ _ | inv, .CNOT _ _ | inv, .Toffoli _ _ _ => (gates_gate_adjIf inv _).le
  | inv, .ShiftL r n => (gates_gate_adjIf inv _).trans_le (ElemGate.gateCount_shiftL_le r.active.qubits n)
  | inv, .ShiftR r n => (gates_gate_adjIf inv _).trans_le (ElemGate.gateCount_shiftR_le r.active.qubits n)
  | inv, .signExtend r n | inv, .signDealloc r n =>
    (gates_gate_adjIf inv _).trans_le (le_trans (ElemGate.gateCount_signFan_le r.active.qubits (r.newBits n).qubits)
      (by simp only [ExtReg.newBits, Reg.take, List.length_take]; exact Nat.min_le_left _ _))
  | inv, .RadixReverse r m => (gates_gate_adjIf inv _).trans_le (ElemGate.gateCount_radixReverse r.qubits m).le

/-- The charge under the design's cost model is at most `c + 2` times the charge under the bound model. -/
theorem gateCount_designCostModel_le (c : ℕ) : ∀ g : LowGate,
    LowGate.gateCount (designCostModel c) g ≤
      (c + 2) * LowGate.gateCount (BoundModel.shorGateCostModelFor .oneQubit) g
  | .id => Nat.zero_le _
  | .seq U V => by
    have hU := gateCount_designCostModel_le c U
    have hV := gateCount_designCostModel_le c V
    show LowGate.gateCount _ U + LowGate.gateCount _ V ≤ (c + 2) * (LowGate.gateCount _ U + LowGate.gateCount _ V)
    rw [Nat.mul_add]
    omega
  | .adj U => gateCount_designCostModel_le c U
  | .H _ | .X _ | .Phase _ _ | .CNOT _ _ | .Toffoli _ _ _ => by
    show 1 ≤ (c + 2) * 1
    omega
  | .ShiftL r n | .ShiftR r n => by
    show min n r.width ≤ (c + 2) * (34 * r.width + 1)
    exact le_trans (le_trans (Nat.min_le_right _ _) (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  | .Negate r => by
    show c * (r.width + 1) ≤ (c + 2) * (34 * r.width + 1)
    exact Nat.mul_le_mul (by omega) (by omega)
  | .AddScaled dst _ _ _ => by
    show (c + 2) * (dst.width + 1) ≤ (c + 2) * (9 * dst.width + 2)
    exact Nat.mul_le_mul_left _ (by omega)
  | .zeroExtend _ _ | .zeroDealloc _ _ | .RadixReverse _ _ => Nat.zero_le _
  | .signExtend _ n | .signDealloc _ n => by
    show n ≤ (c + 2) * n
    exact Nat.le_mul_of_pos_left n (by omega)

end Shor
