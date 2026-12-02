import ApproxQFT.Proofs.DirectPhase
import ApproxQFT.Model.Bridge

namespace ArithmeticAQFT
open Shor

noncomputable section

private abbrev ideal (r : Reg) := evalHighCLM (.QFT (.ofReg r))
private abbrev normFactor (n : ℕ) : ℂ := 1 / Real.sqrt (n : ℝ)

private theorem ideal_ket (r : Reg) (b : Model.qs.Basis) :
    ideal r (Model.qs.ket b) = normFactor (ASize r) •
      ∑ k : Fin (ASize r), qftPhase (ASize r) (RegEncoding.toNat r b) k.val •
        Model.qs.ket (RegEncoding.writeNat r k.val b) :=
  QFTSemantics.eval_QFT_ket (qs := Model.qs) (.ofReg r) b

/-- Expand the right and left Fourier matrices across the actual pair circuit.
Every basis write stays within its indicated half-register. -/
private theorem direct_digit_sum (r : Reg) (b : Model.qs.Basis) :
    let l := leftReg r
    let t := rightReg r
    let A := ASize l
    let B := ASize t
    ideal l (evalLowCLM (phaseProgram (CrossPair.all r)) (ideal t (Model.qs.ket b))) =
      (normFactor B * normFactor A) • ∑ j : Fin B, ∑ i : Fin A,
        qftPhase (A*B) (RegEncoding.toNat l b + A * RegEncoding.toNat t b) (B*i.val+j.val) •
          Model.qs.ket (RegEncoding.writeNat l i.val (RegEncoding.writeNat t j.val b)) := by
  dsimp only
  let l := leftReg r
  let t := rightReg r
  let A := ASize l
  let B := ASize t
  let U := evalLowCLM (phaseProgram (CrossPair.all r))
  have hAB : A * B = ASize r := Asize_eq_lr r _ (Nat.div_le_self _ 2)
  have diag (j : Fin B) : U (Model.qs.ket (RegEncoding.writeNat t j.val b)) =
      qftPhase (A*B) (RegEncoding.toNat l b) j.val •
        Model.qs.ket (RegEncoding.writeNat t j.val b) := by
    have phase := eval_fullPhase_ket (qs := Model.qs) r (RegEncoding.writeNat t j.val b)
    change U _ = qftPhase (ASize r) (RegEncoding.toNat l (RegEncoding.writeNat t j.val b))
      (RegEncoding.toNat t (RegEncoding.writeNat t j.val b)) • _ at phase
    rw [toNat_left_after_write_right Model.qs r b j.val,
      RegEncoding.toNat_writeNat_of_lt t j.val b j.isLt, ← hAB] at phase
    exact phase
  change ideal l (U (ideal t _)) = _
  rw [ideal_ket t]
  simp only [map_smul, map_sum, diag, ideal_ket l]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h := step4_phase_combine_lowLeft A B (RegEncoding.toNat l b)
    (RegEncoding.toNat t b) i.val j.val (by simp [A, ASize]) (by simp [B, ASize])
  change normFactor B * (_ * (_ * (normFactor A * _))) = (normFactor B * normFactor A) * _
  have read_eq : RegEncoding.toNat l (RegEncoding.writeNat t j.val b) = RegEncoding.toNat l b :=
    toNat_left_after_write_right Model.qs r b j.val
  rw [← h, read_eq]
  ring

/-- Balanced direct split on an arbitrary ambient state, including entangled spectators. -/
theorem eval_direct_split (r : Reg) (ψ : Model.State) :
    evalLowCLM (.RadixReverse r (regSize r / 2))
      (evalHighCLM (.QFT (.ofReg (leftReg r))) (evalLowCLM (phaseProgram (CrossPair.all r))
        (evalHighCLM (.QFT (.ofReg (rightReg r))) ψ))) = evalHighCLM (.QFT (.ofReg r)) ψ := by
  let F := (evalLowCLM (.RadixReverse r (regSize r / 2))).comp
    ((ideal (leftReg r)).comp ((evalLowCLM (phaseProgram (CrossPair.all r))).comp (ideal (rightReg r))))
  apply LinearMap.congr_fun (f := F.toLinearMap) (g := (ideal r).toLinearMap) _ ψ
  apply Model.lift_ext
  intro b
  change Model.qs.eval (.RadixReverse r (regSize r / 2)) (ideal (leftReg r)
    (evalLowCLM (phaseProgram (CrossPair.all r)) (ideal (rightReg r) (Model.qs.ket b)))) = ideal r _
  rw [direct_digit_sum]
  let m := regSize r / 2
  let l := leftReg r
  let t := rightReg r
  let A := ASize l
  let B := ASize t
  have hm : m ≤ regSize r := Nat.div_le_self _ _
  rw [eval_RadixReverse_digitRev_sum Model.qs r m b l t A B _ hm rfl rfl rfl rfl]
  change _ = Model.qs.eval (.QFT (.ofReg r)) (Model.qs.ket b)
  rw [eval_QFT_ket_as_split_sum Model.qs r b m l t A B hm rfl rfl rfl rfl]
  congr 1
  exact radix_reverse_reindex_sum A B (by simp [B, ASize])
    (fun y => qftPhase (A*B) (RegEncoding.toNat l b + A * RegEncoding.toNat t b) y •
      Model.qs.ket (RegEncoding.writeNat r y b))

end
end ArithmeticAQFT
