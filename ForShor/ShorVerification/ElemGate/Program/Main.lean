import ForShor.ShorVerification.ElemGate.Program.Proofs.Probability
import ForShor.ShorVerification.ElemGate.Program.Proofs.Resources

/-!
# Proof rules for programs, and conservation of probability

`Prog.Implements` is closed under sequencing (`Prog.Implements.seq`), under branching when both arms implement the
same map (`Prog.Implements.ifc`), under restricting the precondition (`Prog.Implements.mono`) and under changing the
map off the precondition (`Prog.Implements.congr`); `Prog.Realizes` has the same rules. A unitary circuit that maps
basis states to basis states implements its basis map (`Prog.Implements.gate`), and every circuit realizes its action
(`Prog.Realizes.gate`).

`Prog.sum_prob_branches`: from every store, the probabilities of the branches add up to the squared norm of the state.
`Prog.Realizes.sum_map_branches`: summed over the branches of a program that realizes `U`, a quantity that scales with
the squared norm takes its value at `U ψ`.
-/

namespace Shor

section Composition

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

/-- If `P` implements `f` on `S`, `Q` implements `g` on `S'`, and `f` maps `S` into `S'`, then `P` followed by `Q`
implements `g ∘ f` on `S`. -/
theorem Prog.Implements.seq {P Q : Prog} {S S' : qs.Basis → Prop} {f g : qs.Basis → qs.Basis}
    (hP : P.Implements qs S f) (hQ : Q.Implements qs S' g) (hf : ∀ β, S β → S' (f β)) :
    (Prog.seq P Q).Implements qs S (g ∘ f) := by
  intro σ
  obtain ⟨cP, hw, hn⟩ := hP σ
  choose cQ hcQ using hQ
  obtain ⟨c, hc, hc'⟩ := hw.seqBranches (C := fun b z => b.ActsAs z S (g ∘ f)) (Q.branches qs) cQ hcQ
    fun a z a' d ha ha' β hβ => by
    change (a'.op ∘ₗ a.op) (qs.ket β) = _
    rw [LinearMap.comp_apply, ha β hβ, map_smul, ha' (f β) (hf β hβ), smul_smul, mul_comm]
    rfl
  exact ⟨c, hc, hc'.trans hn⟩

/-- If both arms implement `f` on `S`, so does the branch on any condition. -/
theorem Prog.Implements.ifc {P Q : Prog} {S : qs.Basis → Prop} {f : qs.Basis → qs.Basis} (e : Cond)
    (hP : P.Implements qs S f) (hQ : Q.Implements qs S f) : (Prog.ifc e P Q).Implements qs S f := by
  intro σ
  simp only [Prog.branches]
  split
  · exact hP σ
  · exact hQ σ

/-- A program that implements `f` on `S` implements it on any smaller precondition. -/
theorem Prog.Implements.mono {P : Prog} {S S' : qs.Basis → Prop} {f : qs.Basis → qs.Basis}
    (hP : P.Implements qs S f) (hS : ∀ β, S' β → S β) : P.Implements qs S' f := by
  intro σ
  obtain ⟨c, hc, hn⟩ := hP σ
  exact ⟨c, hc.imp fun _ _ hb β hβ => hb β (hS β hβ), hn⟩

/-- If `P` realizes `U` on `C`, `Q` realizes `V` on `C'`, and `U` maps `C` into `C'`, then `P` followed by `Q`
realizes `V ∘ U` on `C`. -/
theorem Prog.Realizes.seq {P Q : Prog} {C C' : qs.State → Prop} {U V : qs.State → qs.State}
    (hP : P.Realizes qs C U) (hQ : Q.Realizes qs C' V) (hU : ∀ ψ, C ψ → C' (U ψ)) :
    (Prog.seq P Q).Realizes qs C (V ∘ U) := by
  intro σ
  obtain ⟨cP, hw, hn⟩ := hP σ
  choose cQ hcQ using hQ
  obtain ⟨c, hc, hc'⟩ := hw.seqBranches (C := fun b z => b.ScalesOn z C (V ∘ U)) (Q.branches qs) cQ hcQ
    fun a z a' d ha ha' ψ hψ => by
    change (a'.op ∘ₗ a.op) ψ = _
    rw [LinearMap.comp_apply, ha ψ hψ, map_smul, ha' (U ψ) (hU ψ hψ), smul_smul, mul_comm]
    rfl
  exact ⟨c, hc, hc'.trans hn⟩

/-- If both arms realize `U` on `C`, so does the branch on any condition. -/
theorem Prog.Realizes.ifc {P Q : Prog} {C : qs.State → Prop} {U : qs.State → qs.State} (e : Cond)
    (hP : P.Realizes qs C U) (hQ : Q.Realizes qs C U) : (Prog.ifc e P Q).Realizes qs C U := by
  intro σ
  simp only [Prog.branches]
  split
  · exact hP σ
  · exact hQ σ

/-- A program realizes any map that agrees on `C` with one it realizes. -/
theorem Prog.Realizes.congr {P : Prog} {C : qs.State → Prop} {U V : qs.State → qs.State}
    (hP : P.Realizes qs C U) (h : ∀ ψ, C ψ → U ψ = V ψ) : P.Realizes qs C V := by
  intro σ
  obtain ⟨c, hc, hn⟩ := hP σ
  exact ⟨c, hc.imp fun _ _ hb ψ hψ => (hb ψ hψ).trans (by rw [h ψ hψ]), hn⟩

end Composition

section Circuits

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

/-- A circuit that sends each basis state satisfying `S` to the basis state `f` gives, as a program, implements `f`
on `S`, with one branch of weight `1`. -/
theorem Prog.Implements.gate {E : ElemGate} {S : qs.Basis → Prop} {f : qs.Basis → qs.Basis}
    (h : ∀ β, S β → ⟦E⟧ₑ (qs.ket β) = qs.ket (f β)) : (Prog.gate E).Implements qs S f := by
  intro σ
  refine ⟨[1], ⟨rfl, ?_⟩, by simp [normSqSum]⟩
  intro b z hm β hβ
  simp only [Prog.branches, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [one_smul]
  exact h β hβ

theorem Prog.Implements.skip (S : qs.Basis → Prop) : Prog.skip.Implements qs S id := by
  intro σ
  refine ⟨[1], ⟨rfl, ?_⟩, by simp [normSqSum]⟩
  intro b z hm β _
  simp only [Prog.branches, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  simp

/-- A program implements any map that agrees on `S` with one it implements. -/
theorem Prog.Implements.congr {P : Prog} {S : qs.Basis → Prop} {f g : qs.Basis → qs.Basis}
    (hP : P.Implements qs S f) (h : ∀ β, S β → f β = g β) : P.Implements qs S g := by
  intro σ
  obtain ⟨c, ⟨hl, hc⟩, hn⟩ := hP σ
  exact ⟨c, ⟨hl, fun b z hm β hβ => (hc b z hm β hβ).trans (by rw [h β hβ])⟩, hn⟩

/-- A circuit, as a program, realizes its action on every state, with one branch of weight `1`. -/
theorem Prog.Realizes.gate (E : ElemGate) (C : qs.State → Prop) :
    (Prog.gate E).Realizes qs C (ElemGateClass.evalE E) := by
  intro σ
  refine ⟨[1], ⟨rfl, ?_⟩, by simp [normSqSum]⟩
  intro b z hm ψ _
  simp only [Prog.branches, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [one_smul]
  rfl

end Circuits

section Probability

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

/-- From every store and state, the probabilities of a program's branches add up to the squared norm of the state:
no probability is lost or created. -/
theorem Prog.sum_prob_branches (P : Prog) :
    ∀ (σ : Store) (ψ : qs.State), ((P.branches qs σ).map fun b => b.prob ψ).sum = ‖ψ‖ ^ 2 := by
  induction P with
  | skip =>
    intro σ ψ
    simp [Prog.branches, Branch.prob]
  | gate E =>
    intro σ ψ
    simp only [Prog.branches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Branch.prob]
    exact congrArg (· ^ 2) (ElemGate.norm_evalE E ψ)
  | seq P Q ihP ihQ =>
    intro σ ψ
    rw [Prog.branches_seq, sum_prob_seqBranches _ _ ihQ, ihP]
  | measure q c =>
    intro σ ψ
    simp only [Prog.branches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Branch.prob,
      ContinuousLinearMap.coe_coe]
    exact norm_sq_measProj_qubitReg q ψ
  | ifc e P Q ihP ihQ =>
    intro σ ψ
    simp only [Prog.branches]
    split
    · exact ihP σ ψ
    · exact ihQ σ ψ

/-- Summed over the branches of a program that realizes `U` on `C`, a quantity that scales with the squared norm of a
scalar takes its value at `U ψ`. -/
theorem Prog.Realizes.sum_map_branches {P : Prog} {C : qs.State → Prop} {U : qs.State → qs.State}
    (hP : P.Realizes qs C U) (σ : Store) {ψ : qs.State} (hψ : C ψ) (F : qs.State → ℝ)
    (hF : ∀ (z : ℂ) (φ : qs.State), F (z • φ) = ‖z‖ ^ 2 * F φ) :
    ((P.branches qs σ).map fun b => F (b.op ψ)).sum = F (U ψ) := by
  obtain ⟨c, hc, hn⟩ := hP σ
  rw [weighted_iff_forall₂] at hc
  have key : ∀ (L : List (Branch qs)) (c : List ℂ), List.Forall₂ (fun b z => b.ScalesOn z C U) L c →
      (L.map fun b => F (b.op ψ)).sum = normSqSum c * F (U ψ) := by
    intro L c h
    induction h with
    | nil => simp [normSqSum]
    | cons hb _ ih => rw [List.map_cons, List.sum_cons, ih, hb ψ hψ, hF, normSqSum_cons]; ring
  rw [key _ _ hc, hn, one_mul]

/-- The probability that a run ends in some store is the squared norm of the state. -/
theorem Prog.prob_true (P : Prog) (σ : Store) (ψ : qs.State) : P.prob qs σ ψ (fun _ => true) = ‖ψ‖ ^ 2 := by
  simp only [Prog.prob, List.filter_true]
  exact P.sum_prob_branches σ ψ

end Probability

end Shor
