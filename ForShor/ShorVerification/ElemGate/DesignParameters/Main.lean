import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Cost
import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Rename

/-!
# The two designs are correct and of linear cost

`cuccaroDesign_correct` is `cuccaroDesign.Correct qs`: the Cuccaro adder adds, its adjoint subtracts and the
borrowing negation negates, each on clean scratch. `cuccaro_compile_correct` is the compiler's correctness theorem at
this design, with no hypothesis on the design left. `cuccaroDesign_linearCost`: each program has at most `19 (w + 1)`
gates, the bound set by the negation.

`uncomputeAnd_correct`: measurement clears a qubit holding the AND of two others, with one measurement and no Toffoli
(`uncomputeAnd_resources`). `gidneyDesign_correct` and `gidneyDesign_linearCost` are the same theorems for Gidney's
adder, which uses it. `gidney_toffoli_le` and `cuccaro_toffoli_eq` compare the two adders: at width `w`, at most
`w - 1` Toffolis against `2 w`. `negate_toffoli_eq`: the negation both designs share spends `4 w + 8 ⌊w / 2⌋ - 16`
Toffolis at width `w ≥ 6`, on one clean scratch qubit, two when `w` is odd.

`cuccaroDesign_renameInvariant` and `gidneyDesign_renameInvariant`: neither design depends on which qubits it is given,
so each can be emitted once per width on placeholder registers and renamed into place.
-/

namespace Shor

open RegEncoding ElemGate

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

omit [MeasureClass qs] in
/-- The adjoint of the Cuccaro adder subtracts, on a basis state whose carry qubit is clear. -/
theorem evalE_adj_cuccaroAdd (a b anc : Reg) (β : qs.Basis) (hab : Disjoint a b) (haa : Disjoint a anc)
    (hba : Disjoint b anc) (hw : regSize b = regSize a) (hanc : regSize anc = 1) (h0 : toNat anc β = 0) :
    ElemGateClass.evalE (.adj (cuccaroAdd a b anc)) (qs.ket β) =
      qs.ket (writeNat a ((toNat a β + (2 ^ regSize a - toNat b β)) % 2 ^ regSize a) β) := by
  have hA : toNat a β < 2 ^ regSize a := toNat_lt_ASize a β
  have hB : toNat b β < 2 ^ regSize a := by
    have := toNat_lt_ASize b β; rwa [ASize, hw] at this
  obtain ⟨R, hR⟩ : ∃ R, R = (toNat a β + (2 ^ regSize a - toNat b β)) % 2 ^ regSize a := ⟨_, rfl⟩
  have hR_lt : R < 2 ^ regSize a := by rw [hR]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hfwd : ElemGateClass.evalE (cuccaroAdd a b anc) (qs.ket (writeNat a R β)) = qs.ket β := by
    rw [evalE_ket_of_classical _ (classical_cuccaroAdd a b anc),
      basisMap_cuccaroAdd a b anc _ hab haa hba hw hanc
        (by rw [toNat_left_write_right anc a (Disjoint.symm haa)]; exact h0),
      toNat_writeNat_of_lt a R β hR_lt, toNat_left_write_right b a (Disjoint.symm hab), hR,
      sub_add_mod hA hB, writeNat_overwrite_same_reg, writeNat_toNat]
  rw [← hR, ← hfwd, ElemGateClass.evalE_adj_apply]

/-- The reference design meets the obligation of a submission. -/
theorem cuccaroDesign_correct : cuccaroDesign.Correct qs where
  add sub a b anc hab haa hba hw hanc := Prog.Implements.gate fun β h0 => by
    cases sub
    · show ElemGateClass.evalE (cuccaroAdd a b anc) (qs.ket β) = _
      rw [evalE_ket_of_classical _ (classical_cuccaroAdd a b anc),
        basisMap_cuccaroAdd a b anc β hab haa hba hw hanc h0]
      rfl
    · exact evalE_adj_cuccaroAdd a b anc β hab haa hba hw hanc h0
  negate r anc hd hw := Prog.Implements.gate fun β h0 => by
    show ElemGateClass.evalE (borrowNegate r anc) (qs.ket β) = _
    rw [evalE_ket_of_classical _ (classical_borrowNegate r anc), basisMap_borrowNegate r anc β hd hw h0]

/-- Under the reference design, the compiled program realizes a lowered circuit on every state whose pool is clean,
and the lowered circuit leaves the pool clean. -/
theorem cuccaro_compile_correct [LowerGateClass qs] (g : LowGate) (pool : Reg)
    (hdisj : ∀ q ∈ pool.qubits, q ∉ g.support) (hsize : g.scratch cuccaroDesign ≤ regSize pool) :
    (g.compile cuccaroDesign pool false).Realizes qs (CleanOn qs pool) (LowerGateClass.evalL g) ∧
      ∀ ψ : qs.State, CleanOn qs pool ψ → CleanOn qs pool (LowerGateClass.evalL g ψ) :=
  compile_correct cuccaroDesign cuccaroDesign_correct g pool hdisj hsize

/-- The reference design has linear cost, with constant `19`. -/
theorem cuccaroDesign_linearCost : cuccaroDesign.LinearCost := by
  refine ⟨19, fun sub a b anc => ?_, fun r anc => ?_⟩
  · show ((cuccaroAdd a b anc).adjIf sub).resources.gates ≤ _
    rw [ElemGate.gates_resources, gateCount_adjIf]
    have := gateCount_cuccaroAdd a b anc
    omega
  · show (borrowNegate r anc).resources.gates ≤ _
    rw [ElemGate.gates_resources]
    have := gateCount_borrowNegate r anc
    omega

/-- Measurement clears a qubit holding the AND of two others: two branches of weight `1 / √2`. -/
theorem uncomputeAnd_correct {a b t c : ℕ} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (uncomputeAnd a b t c).Implements qs (fun β => bit t β = (bit a β && bit b β))
      (fun β => writeNat (qubitReg t) 0 β) :=
  uncomputeAnd_implements hab hat hbt

/-- Clearing an AND by measurement costs one measurement and no Toffoli. -/
theorem uncomputeAnd_resources (a b t c : ℕ) :
    (uncomputeAnd a b t c).resources = { toffoli := 0, cnot := 1, h := 3, x := 1, rotation := 0, measure := 1 } :=
  rfl

/-- Gidney's design meets the obligation of a submission. -/
theorem gidneyDesign_correct : gidneyDesign.Correct qs where
  add sub a b anc hab haa hba hw hanc := by
    cases sub
    · exact (gidneyAdd_implements a b anc hab haa hba hw hanc).congr fun _ _ => rfl
    · exact (gidneySub_implements a b anc hab haa hba hw hanc).congr fun _ _ => rfl
  negate r anc hd hw := Prog.Implements.gate fun β h0 => by
    show ElemGateClass.evalE (borrowNegate r anc) (qs.ket β) = _
    rw [evalE_ket_of_classical _ (classical_borrowNegate r anc), basisMap_borrowNegate r anc β hd hw h0]

/-- Gidney's design has linear cost, with constant `19`. -/
theorem gidneyDesign_linearCost : gidneyDesign.LinearCost := by
  refine ⟨19, fun sub a b anc => ?_, fun r anc => ?_⟩
  · have hadd := gates_gidneyAdd a b anc
    cases sub
    · show (gidneyAdd a b anc).resources.gates ≤ _
      omega
    · show (Prog.resources (.gate _) + (Prog.resources (gidneyAdd a b anc) + Prog.resources (.gate _))).gates ≤ _
      rw [Resources.gates_add, Resources.gates_add, Prog.resources_gate, ElemGate.gates_resources, gateCount_xAll]
      have : a.qubits.length = regSize a := rfl
      omega
  · show (borrowNegate r anc).resources.gates ≤ _
    rw [ElemGate.gates_resources]
    have := gateCount_borrowNegate r anc
    omega

/-- Gidney's adder spends at most `w - 1` Toffolis at width `w`. -/
theorem gidney_toffoli_le (a b anc : Reg) : (gidneyDesign.add false a b anc).resources.toffoli ≤ regSize a - 1 :=
  toffoli_gidneyAdd a b anc

/-- The Cuccaro adder spends `2 w` Toffolis at width `w`. -/
theorem cuccaro_toffoli_eq (a b anc : Reg) (hw : regSize b = regSize a) (hanc : regSize anc = 1) :
    (cuccaroDesign.add false a b anc).resources.toffoli = 2 * regSize a := by
  obtain ⟨c, hc⟩ : ∃ c, anc.qubits = [c] := List.length_eq_one_iff.1 hanc
  show (cuccaroAdd a b anc).resources.toffoli = _
  unfold cuccaroAdd
  rw [hc]
  exact toffoli_ripple c a.qubits b.qubits hw.symm

/-- The negation of both designs spends `4 w + 8 ⌊w / 2⌋ - 16` Toffolis at width `w ≥ 6`, `8 w - 16` when `w` is
even, on one clean scratch qubit, two when `w` is odd. -/
theorem negate_toffoli_eq (r anc : Reg) (hw : regSize anc = cuccaroDesign.negateAnc (regSize r))
    (h6 : 6 ≤ regSize r) :
    (cuccaroDesign.negate r anc).resources.toffoli = 4 * regSize r + 8 * (regSize r / 2) - 16 :=
  toffoli_borrowNegate r anc hw h6

/-- The reference design does not depend on which qubits it is given. -/
theorem cuccaroDesign_renameInvariant : cuccaroDesign.RenameInvariant :=
  fun _ hρ => ⟨fun sub a b anc => by
    show Prog.gate _ = Prog.gate _
    rw [cuccaroAdd_rename hρ, adjIf_rename],
    fun r anc => congrArg Prog.gate (borrowNegate_rename hρ r anc)⟩

/-- Gidney's design does not depend on which qubits it is given. -/
theorem gidneyDesign_renameInvariant : gidneyDesign.RenameInvariant :=
  fun _ hρ => ⟨fun sub a b anc => by
    cases sub
    · exact gidneyAdd_rename hρ a b anc
    · exact gidneySub_rename hρ a b anc,
    fun r anc => congrArg Prog.gate (borrowNegate_rename hρ r anc)⟩

end Shor
