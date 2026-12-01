import ForShor.ShorVerification.ElemGate.Program.Statement
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Lemmas on branches

How `seqBranches` unfolds and what its members are; that a branch keeps every classical bit the program does not
write; the arithmetic of `normSqSum`; and `Weighted.seqBranches`: weights for two lists of branches combine into
weights for their sequence, each continued branch weighted by the product of the two.
-/

namespace Shor

variable {qs : QSemantics}

theorem seqBranches_nil (K : Store → List (Branch qs)) : seqBranches qs [] K = [] := rfl

theorem seqBranches_cons (b : Branch qs) (L : List (Branch qs)) (K : Store → List (Branch qs)) :
    seqBranches qs (b :: L) K = (K b.store).map (fun b' => b.andThen b') ++ seqBranches qs L K := rfl

theorem mem_seqBranches {L : List (Branch qs)} {K : Store → List (Branch qs)} {b : Branch qs} :
    b ∈ seqBranches qs L K ↔ ∃ a ∈ L, ∃ a' ∈ K a.store, b = a.andThen a' := by
  simp only [seqBranches, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, a', ha', rfl⟩
    exact ⟨a, ha, a', ha', rfl⟩
  · rintro ⟨a, ha, a', ha', rfl⟩
    exact ⟨a, ha, a', ha', rfl⟩

section Program

variable [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

theorem Prog.branches_seq (P Q : Prog) (σ : Store) :
    (Prog.seq P Q).branches qs σ = seqBranches qs (P.branches qs σ) (Q.branches qs) := rfl

/-- At the end of every branch, a bit the program does not write keeps its initial value. -/
theorem Prog.branch_store_of_not_mem_writes (P : Prog) :
    ∀ (σ : Store) (b : Branch qs), b ∈ P.branches qs σ → ∀ c, c ∉ P.writes → b.store c = σ c := by
  induction P with
  | skip =>
    intro σ b hb c _
    simp only [Prog.branches, List.mem_singleton] at hb
    rw [hb]
  | gate E =>
    intro σ b hb c _
    simp only [Prog.branches, List.mem_singleton] at hb
    rw [hb]
  | seq P Q ihP ihQ =>
    intro σ b hb c hc
    simp only [Prog.writes, List.mem_append, not_or] at hc
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_seqBranches.1 hb
    exact (ihQ a.store a' ha' c hc.2).trans (ihP σ a ha c hc.1)
  | measure q c' =>
    intro σ b hb c hc
    simp only [Prog.writes, List.mem_singleton] at hc
    simp only [Prog.branches, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Function.update_of_ne hc _ _
  | ifc e P Q ihP ihQ =>
    intro σ b hb c hc
    simp only [Prog.writes, List.mem_append, not_or] at hc
    simp only [Prog.branches] at hb
    split at hb
    · exact ihP σ b hb c hc.1
    · exact ihQ σ b hb c hc.2

end Program

theorem normSqSum_nil : normSqSum [] = 0 := rfl

theorem normSqSum_cons (z : ℂ) (c : List ℂ) : normSqSum (z :: c) = ‖z‖ ^ 2 + normSqSum c := by
  simp [normSqSum]

theorem normSqSum_append (c d : List ℂ) : normSqSum (c ++ d) = normSqSum c + normSqSum d := by
  simp [normSqSum]

theorem normSqSum_map_mul (c : List ℂ) (z : ℂ) :
    normSqSum (c.map (· * z)) = normSqSum c * ‖z‖ ^ 2 := by
  simp only [normSqSum, List.map_map, Function.comp_def, norm_mul, mul_pow]
  exact List.sum_map_mul_right (l := c) (f := fun x : ℂ => ‖x‖ ^ 2) (r := ‖z‖ ^ 2)

/-- `Weighted` as a relation between the two lists, position by position. -/
theorem weighted_iff_forall₂ {acts : Branch qs → ℂ → Prop} {L : List (Branch qs)} {c : List ℂ} :
    Weighted qs acts L c ↔ List.Forall₂ acts L c := by
  rw [List.forall₂_iff_zip, Weighted, eq_comm]

theorem Weighted.imp {acts acts' : Branch qs → ℂ → Prop} {L : List (Branch qs)} {c : List ℂ}
    (h : Weighted qs acts L c) (himp : ∀ b z, acts b z → acts' b z) : Weighted qs acts' L c :=
  weighted_iff_forall₂.2 ((weighted_iff_forall₂.1 h).imp himp)

/-- Weights for the branches `L`, and weights of total `1` for the branches `K` gives from every store, combine into
weights for the sequenced branches with the same total as those for `L`: a continued branch gets the product of the
two weights. -/
theorem Weighted.seqBranches {A B C : Branch qs → ℂ → Prop} {L : List (Branch qs)} {cL : List ℂ}
    (h : Weighted qs A L cL) (K : Store → List (Branch qs)) (cK : Store → List ℂ)
    (hK : ∀ σ, Weighted qs B (K σ) (cK σ) ∧ normSqSum (cK σ) = 1)
    (hcomp : ∀ a z a' d, A a z → B a' d → C (a.andThen a') (d * z)) :
    ∃ c, Weighted qs C (Shor.seqBranches qs L K) c ∧ normSqSum c = normSqSum cL := by
  simp only [weighted_iff_forall₂] at h hK ⊢
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons a z as cs haz _ ih =>
    obtain ⟨c, hc, hn⟩ := ih
    refine ⟨(cK a.store).map (· * z) ++ c, ?_, ?_⟩
    · rw [seqBranches_cons]
      refine List.rel_append ?_ hc
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        ((hK a.store).1.imp fun a' d hd => hcomp a z a' d haz hd))
    · rw [normSqSum_append, normSqSum_map_mul, (hK a.store).2, one_mul, hn, normSqSum_cons]

end Shor
