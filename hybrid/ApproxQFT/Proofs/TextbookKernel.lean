import ApproxQFT.Construction.Textbook
import ApproxQFT.Proofs.TruncatedKernel

namespace ArithmeticAQFT
open Shor Finset

private def reverseReg (r : Reg) : Reg := ⟨r.qubits.reverse, by simpa using r.nodup⟩

private noncomputable abbrev normFactor (N : ℕ) : ℂ := 1 / Real.sqrt (N : ℝ)

/-- Intermediate layout: read in the original order, write the output on reversed wires. -/
private noncomputable def bodyState (r : Reg) (m : ℕ) (b : Model.ModelBasis) : Model.State :=
  normFactor (ASize r) • ∑ y : Fin (ASize r),
    turnPhase (truncKernelTurns (regSize r) m (Model.mToNat r b) y.val) •
      Model.ket (Model.mWriteNat (reverseReg r) y.val b)

private theorem controls_ket (r : Reg) (q m : ℕ) (b : Model.ModelBasis) :
    evalLowCLM (textbookControls r.qubits q m) (Model.ket b) =
      turnPhase (crossTurns (regSize r) 1 m (Model.mToNat r b)
        (Model.mToNat (qubitReg q) b)) • Model.ket b := by
  let a := r.qubits.length
  let k := fun i : Fin a => a+1-i.val
  let f := fun i : Fin a => truncTerm (a+1) m (Model.mToNat r b) (Model.mToNat (qubitReg q) b) i.val 0
  let g := fun i : Fin a => LowGate.CPhase (r.get i) q (2/2^(k i))
  have hbit : (Model.mToNat (qubitReg q) b).testBit 0 = b q :=
    Model.testBit_mToNat (qubitReg q) b ⟨0, by simp⟩
  have single (i : Fin a) (hk : k i ≤ m) :
      evalLowCLM (g i) (Model.ket b) = turnPhase (f i) • Model.ket b := by
    change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) = _
    dsimp only [g]
    rw [LowerGateClass.evalL_CPhase_ket (qs := Model.qs)]
    congr 1
    have hp : 0 < k i := by dsimp [k]; omega
    simp only [f, truncTerm, Nat.add_zero, ← show k i = a+1-i.val from rfl, hp, hk, true_and,
      hbit, Model.testBit_mToNat r b i, turnPhase, Angle.toReal, LowerGateClass.basisBitInt]
    cases hc : b (r.get i) <;> cases ht : b q <;> simp [hc, ht]
    congr 1
    ring
  have many (is : List (Fin a)) :
      evalLowCLM (LowGate.sequence ((is.filter fun i => k i ≤ m).map g)) (Model.ket b) =
        turnPhase ((is.map f).sum) • Model.ket b := by
    induction is with
    | nil => simp [LowGate.sequence, evalLowCLM_apply, LowerGateClass.evalL_id, turnPhase]
    | cons i is ih =>
      by_cases hk : k i ≤ m
      · simp only [List.filter_cons, decide_eq_true hk, ↓reduceIte, List.map_cons, List.sum_cons,
          turnPhase_add]
        change evalLowCLM _ (evalLowCLM (g i) (Model.ket b)) = _
        rw [single i hk, map_smul, ih, smul_smul]
      · have hz : f i = 0 := by
          unfold f truncTerm
          exact ite_eq_right fun h => hk (by simpa [k] using h.2.1)
        simpa [hk, hz] using ih
  change evalLowCLM (LowGate.sequence ((((List.finRange a).reverse.filter fun i => k i ≤ m).map g))) _ = _
  rw [many, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [crossTurns, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_one]
  rfl

private theorem reverse_writes (r : Reg) (y : Fin (ASize r)) (b : Model.ModelBasis) :
    (reverseSwaps r.qubits).run (Model.mWriteNat (reverseReg r) y.val b) = Model.mWriteNat r y.val b := by
  let c := Model.mWriteNat (reverseReg r) y.val b
  obtain ⟨hm, hf⟩ := reverseSwaps_action r.qubits r.nodup c
  have bits (xs : List ℕ) (d : Model.ModelBasis) :
      Model.toNatList xs d = (xs.map d).foldr Nat.bit 0 := by
    induction xs <;> simp [*]
  apply Model.eq_of_agree_off (r := r)
  · intro q hq
    change (reverseSwaps r.qubits).run c q = _
    rw [hf q hq, Model.mWriteNat_agree_off r _ _ q hq]
    exact Model.mWriteNat_agree_off _ _ _ q (by simpa [reverseReg] using hq)
  · have hy : y.val < ASize (reverseReg r) := by simpa [ASize, regSize, Reg.width, reverseReg] using y.isLt
    rw [Model.mToNat_mWriteNat b y.isLt]
    change Model.toNatList r.qubits ((reverseSwaps r.qubits).run c) = _
    rw [bits, hm, ← List.map_reverse, ← bits]
    exact Model.mToNat_mWriteNat b hy

private theorem body_step (l r : Reg) (q m : ℕ) (hm : 1 ≤ m)
    (cat : r.qubits = l.qubits ++ [q])
    (ih : ∀ b, evalLowCLM (textbookBody l.qubits m) (Model.ket b) = bodyState l m b)
    (b : Model.ModelBasis) :
    evalLowCLM (textbookBody r.qubits m) (Model.ket b) = bodyState r m b := by
  let a := regSize l
  let A := ASize l
  let t := qubitReg q
  let xL := Model.mToNat l b
  let xH := Model.mToNat t b
  have hq : q ∉ l.qubits := by
    have hd := r.nodup
    rw [cat] at hd
    exact fun h => (List.nodup_append'.mp hd).2.2 h (by simp)
  have hn : regSize r = a+1 := by simp [regSize, Reg.width, cat, a]
  have hA : A*2 = ASize r := by simp [A, ASize, hn, pow_succ, a]
  have hX : Model.mToNat r b = 2^a*xH+xL := by
    change Model.toNatList r.qubits b = _
    rw [cat, Model.toNatList_append, Nat.add_comm]
    rfl
  have hnorm : normFactor (ASize r) = normFactor 2 * normFactor A := by
    change normFactor (2^regSize r) = _
    rw [hn]
    simpa [normFactor, A, ASize, a] using qft_norm_split (a+1) 1 (by omega)
  let writeQ := fun j : Fin 2 => Model.mWriteNat t j.val b
  have readL (j : Fin 2) : Model.mToNat l (writeQ j) = xL :=
    Model.mToNat_mWriteNat_of_disjoint (fun u hu => by
      change u ∉ [q]
      simpa using show u ≠ q from fun e => hq (e ▸ hu)) _ _
  have readQ (j : Fin 2) : Model.mToNat t (writeQ j) = j.val :=
    Model.mToNat_mWriteNat b j.isLt
  have across (j : Fin 2) : evalLowCLM (textbookControls l.qubits q m) (Model.ket (writeQ j)) =
      turnPhase (crossTurns a 1 m xL j.val) • Model.ket (writeQ j) := by
    have h := controls_ket l q m (writeQ j)
    change _ = turnPhase (crossTurns a 1 m (Model.mToNat l (writeQ j)) (Model.mToNat t (writeQ j))) • _ at h
    rwa [readL, readQ] at h
  have hwrite (j : Fin 2) (i : Fin A) :
      Model.mWriteNat (reverseReg l) i.val (writeQ j) =
        Model.mWriteNat (reverseReg r) (2*i.val+j.val) b := by
    let d := Model.mWriteNat (reverseReg l) i.val (writeQ j)
    have hc : (reverseReg r).qubits = [q] ++ (reverseReg l).qubits := by simp [reverseReg, cat]
    have hi : i.val < ASize (reverseReg l) := by simpa [reverseReg, ASize, regSize, Reg.width, A] using i.isLt
    have hu : 2*i.val+j.val < ASize (reverseReg r) := by
      have hr : ASize (reverseReg r) = ASize r := by simp [ASize, regSize, Reg.width, reverseReg]
      rw [hr, ← hA]
      omega
    apply Model.eq_of_agree_off (r := reverseReg r)
    · intro u hu
      rw [hc] at hu
      have hu₁ : u ∉ (reverseReg l).qubits := fun h => hu (List.mem_append_right _ h)
      have hu₂ : u ∉ t.qubits := fun h => hu (List.mem_append_left _ h)
      rw [Model.mWriteNat_agree_off _ _ _ u hu₁, show writeQ j u = b u from Model.mWriteNat_agree_off _ _ _ u hu₂,
        Model.mWriteNat_agree_off _ _ _ u (hc ▸ hu)]
    · rw [Model.mToNat_mWriteNat b hu]
      change Model.toNatList (reverseReg r).qubits d = _
      rw [hc, Model.toNatList_append]
      change Model.mToNat t d + 2 * Model.mToNat (reverseReg l) d = _
      have ht : Model.mToNat t d = j.val := by
        change Model.mToNat t (Model.mWriteNat (reverseReg l) _ _) = _
        rw [Model.mToNat_mWriteNat_of_disjoint (fun u hu => by
          have e : u = q := by simpa [t] using hu
          simpa [e, reverseReg] using hq), readQ]
      rw [ht, Model.mToNat_mWriteNat _ hi, Nat.add_comm]
  let H := evalLowCLM (.H q)
  let C := evalLowCLM (textbookControls l.qubits q m)
  let L := evalLowCLM (textbookBody l.qubits m)
  have hh : H (Model.ket b) = truncKernelState t m b := by
    have h := eval_truncPlan_kernel t m hm b
    have eqH : lowerPlan (truncPlan t m) = .H q := by rw [truncPlan]; rfl
    rw [eqH] at h
    exact h
  let F := fun y => turnPhase (truncKernelTurns (regSize r) m (Model.mToNat r b) y) •
    Model.ket (Model.mWriteNat (reverseReg r) y b)
  have reindex := radix_reverse_reindex_sum A 2 (by decide) F
  rw [hA] at reindex
  rw [cat, textbookBody_snoc]
  change L (C (H (Model.ket b))) = normFactor (ASize r) • ∑ y : Fin (ASize r), F y.val
  rw [hnorm, ← reindex, hh]
  unfold truncKernelState
  change L (C (normFactor 2 • ∑ j : Fin 2, turnPhase (truncKernelTurns 1 m xH j.val) •
    Model.ket (writeQ j))) = _
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
  apply sum_congr rfl
  intro j _
  rw [across j, map_smul, ih]
  simp only [bodyState, Finset.smul_sum, smul_smul, F]
  apply sum_congr rfl
  intro i _
  rw [hwrite, readL, hn, hX]
  congr 1
  have phases := truncKernel_split a 1 m xL xH i.val j.val (Model.mToNat_lt l b) j.isLt
  rw [show (2:ℕ)^1 = 2 from rfl] at phases
  rw [phases, turnPhase_add, turnPhase_add]
  change _ = (normFactor 2 * normFactor A) * _
  ring

private theorem body_ket (r : Reg) (m : ℕ) (hm : 1 ≤ m) (b : Model.ModelBasis) :
    evalLowCLM (textbookBody r.qubits m) (Model.ket b) = bodyState r m b := by
  rcases r with ⟨xs, hd⟩
  induction xs using List.reverseRecOn generalizing b with
  | nil =>
    rw [show textbookBody [] m = .id from textbookBody_nil m]
    unfold bodyState
    rw [show ASize (⟨[],hd⟩ : Reg) = 1 from rfl, Fin.sum_univ_one]
    have hw : Model.mWriteNat (reverseReg ⟨[],hd⟩) 0 b = b := by
      funext u
      exact Model.mWriteNat_agree_off _ _ _ u (by simp [reverseReg])
    simp [normFactor, regSize, Reg.width, truncKernelTurns, turnPhase, hw,
      evalLowCLM_apply, LowerGateClass.evalL_id]
  | append_singleton xs q ih =>
    have hxs := (List.nodup_append.mp hd).1
    exact body_step ⟨xs,hxs⟩ _ q m hm rfl (fun d => ih d hxs) b

/-- Action of the physical descending ladder, including its final whole-register reversal. -/
theorem eval_textbookLadder_kernel (r : Reg) (m : ℕ) (hm : 1 ≤ m) (b : Model.qs.Basis) :
    evalLowCLM (textbookLadder r m) (Model.qs.ket b) = truncKernelState r m b := by
  change evalLowCLM (reverseSwaps r.qubits).circuit
    (evalLowCLM (textbookBody r.qubits m) (Model.ket b)) = _
  rw [body_ket r m hm b]
  simp only [bodyState, truncKernelState, map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  exact (WireSwaps.eval_ket _ _).trans (congrArg Model.ket (reverse_writes r y b))

/-- The textbook ladder and the triangular CT plan agree on every ambient state. -/
theorem eval_textbookLadder_eq_truncPlan (r : Reg) (m : ℕ) (hm : 1 ≤ m) (ψ : Model.State) :
    evalLowCLM (textbookLadder r m) ψ = evalLowCLM (lowerPlan (truncPlan r m)) ψ := by
  apply LinearMap.congr_fun (f := (evalLowCLM (textbookLadder r m)).toLinearMap)
    (g := (evalLowCLM (lowerPlan (truncPlan r m))).toLinearMap) _ ψ
  apply Model.lift_ext
  intro b
  exact (eval_textbookLadder_kernel r m hm b).trans (eval_truncPlan_kernel r m hm b).symm

theorem eval_textbookLadder_adj_eq_truncPlan (r : Reg) (m : ℕ) (hm : 1 ≤ m) (ψ : Model.State) :
    evalLowCLM (textbookLadder r m).adj ψ = evalLowCLM (lowerPlan (truncPlan r m)).adj ψ := by
  let V := lowerPlan (truncPlan r m)
  calc
    _ = evalLowCLM (textbookLadder r m).adj (evalLowCLM V (evalLowCLM V.adj ψ)) := by
      rw [evalLow_adj_right]
    _ = _ := by rw [← eval_textbookLadder_eq_truncPlan r m hm, evalLow_adj_left]

end ArithmeticAQFT
