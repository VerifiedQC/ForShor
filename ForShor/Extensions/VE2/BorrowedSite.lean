import ForShor.Extensions.VE2.LoweredGradFrame
import ForShor.Extensions.VE2.LoweredPure

/-! The two site programs below are separate. Only their action on clean,
prepared inputs is compared. In particular, the physical program can permute
computational basis states of the catalyst. -/
namespace Shor.VE2.Native.Borrowed
open Grad GradFrame
open LowerGateClass (evalL evalL_seq evalL_smul evalL_add)

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {cat hel : Reg} {Q P : qs.Basis → Prop} {n r : LowGate} {ψ : qs.State}

/-- Physical and compact sites have the same scalar on each allowed gradient
ket. The scalar can depend on the data, but cannot change the returned ket. -/
def OnGrad (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (cat : Reg) (Q : qs.Basis → Prop) (n r : LowGate) : Prop :=
  ∀ b : qs.Basis, RegEncoding.toNat cat b = 0 → Q b → ∃ z : ℂ,
    evalL n (gradState cat b) = z • gradState cat b ∧
    evalL r (gradState cat b) = z • gradState cat b

theorem OnGrad.seq {m s : LowGate} (a : OnGrad qs cat Q n r) (b : OnGrad qs cat Q m s) :
    OnGrad qs cat Q (n ;; m) (r ;; s) := by
  intro x hx hq
  obtain ⟨z, hn, hr⟩ := a x hx hq
  obtain ⟨w, hm, hs⟩ := b x hx hq
  exact ⟨z * w, by rw [evalL_seq, hn, evalL_smul, hm, smul_smul],
    by rw [evalL_seq, hr, evalL_smul, hs, smul_smul]⟩

/-- The frame on the preimage may include arbitrary additional correlations. -/
theorem OnGrad.transport (a : OnGrad qs cat Q n r) (sub : ∀ b, P b → Q b)
    (h : Prepared cat P ψ) : evalL n ψ = evalL r ψ ∧ Prepared cat P (evalL n ψ) := by
  obtain ⟨χ, hc, rfl⟩ := h
  induction hc with
  | zero =>
    simp only [MGate.lowGate_evalL_zero_state, true_and]
    exact ⟨0, .zero, (MGate.lowGate_evalL_zero_state _).symm⟩
  | ket b hb =>
    obtain ⟨z, hn, hr⟩ := a b hb.1 (sub b hb.2)
    rw [Reference.ve_p8_prep qs cat b hb.1, hn, hr]
    exact ⟨rfl, z • qs.ket b, .smul z (.ket b hb), by rw [evalL_smul, Reference.ve_p8_prep qs cat b hb.1]⟩
  | add _ _ ih ij =>
    obtain ⟨ei, x, hx, ex⟩ := ih
    obtain ⟨ej, y, hy, ey⟩ := ij
    rw [evalL_add, evalL_add, evalL_add]
    exact ⟨by rw [ei, ej], x + y, .add hx hy, by rw [ex, ey, evalL_add]⟩
  | smul z _ ih =>
    obtain ⟨e, x, hx, ex⟩ := ih
    rw [evalL_smul, evalL_smul, evalL_smul]
    exact ⟨by rw [e], z • x, .smul z hx, by rw [ex, evalL_smul]⟩

/-- Frame on the physical state, rather than just its preimage. -/
theorem prepared_frame (h : Prepared cat P ψ)
    (stable : ∀ b, P b → ∀ k < 2 ^ cat.width, Q (RegEncoding.writeNat cat k b)) :
    CleanClosure Q ψ := by
  obtain ⟨χ, hc, rfl⟩ := h
  induction hc with
  | zero => rw [MGate.lowGate_evalL_zero_state]; exact .zero
  | add _ _ ih ij => rw [evalL_add]; exact .add ih ij
  | smul z _ ih => rw [evalL_smul]; exact .smul z ih
  | ket b hb =>
    rw [Reference.ve_p8_prep qs cat b hb.1]
    unfold gradState
    apply Finset.sum_induction _ _ (fun _ _ h₁ h₂ => CleanClosure.add h₁ h₂) CleanClosure.zero
    exact fun k hk => .smul _ (.ket _ (stable b hb.2 k (Finset.mem_range.mp hk)))

theorem OnGrad.restore (a : OnGrad qs cat Q n r) (sub : ∀ b, P b → Q b)
    (clean : ∀ b, P b → RegEncoding.toNat hel b = 0) (hd : hel.qubits.Disjoint cat.qubits)
    (h : Prepared cat P ψ) : CleanClosure (fun b => RegEncoding.toNat hel b = 0) (evalL n ψ) := by
  refine prepared_frame (a.transport sub h).2 (fun b hb k _ => ?_)
  exact (W1.Lookup.toNat_writeNat_disjoint hd k b).trans (clean b hb)

/-- Use the diagonal identification and independence on the compact side only. -/
theorem of_phase {D : Leaf.DiagPhase qs} (e : ∀ φ, evalL r φ = D.op φ) (hi : Independent cat D)
    (kickback : ∀ b, RegEncoding.toNat cat b = 0 → Q b →
      evalL n (gradState cat b) = phase D b • gradState cat b) : OnGrad qs cat Q n r := by
  intro b hb hq
  refine ⟨phase D b, kickback b hb hq, ?_⟩
  have step := (GradFrame.site_step (Q := Q) e hi (.ket b ⟨hb, hq⟩)).2
  rw [Reference.ve_p8_prep qs cat b hb, e (qs.ket b), D.op_ket, evalL_smul,
    Reference.ve_p8_prep qs cat b hb] at step
  exact step

/-- A compute gate need only act correctly on the catalyst writes in the
gradient expansion. Its adjoint actually uncomputes the encoded scratch. -/
theorem compute_kick (u v : LowGate) (f : qs.Basis → qs.Basis) (b : qs.Basis) (z : ℂ)
    (enc : ∀ k < 2 ^ cat.width, evalL u (qs.ket (RegEncoding.writeNat cat k b)) =
      qs.ket (RegEncoding.writeNat cat k (f b)))
    (row : evalL v (gradState cat (f b)) = z • gradState cat (f b)) :
    evalL (u ;; v ;; LowGate.adj u) (gradState cat b) = z • gradState cat b := by
  have hu : evalL u (gradState cat b) = gradState cat (f b) := by
    unfold gradState
    rw [sf_evalL_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [evalL_smul, enc k (Finset.mem_range.mp hk)]
  rw [evalL_seq, evalL_seq, hu, row, evalL_smul, ← hu, LowerGateClass.evalL_adj_apply]

def additions (B src : ExtReg) : List (ℕ × Bool) → LowGate
  | [] => .id
  | (sh, ng) :: xs => LowGate.AddScaled B src ng sh ;; additions B src xs

variable [GateSemanticsFacts qs]

/-- Exact VE-P8 weighted rows; no diagonal law on unprepared kets. -/
theorem rows (B src : ExtReg) (hd : ExtReg.ActiveDisjoint B src) (xs : List (ℕ × Bool)) (b : qs.Basis) :
    evalL (additions B src xs) (gradState B.active b) =
      kick B.active.width (rowsWeight xs * extToInt src b) • gradState B.active b := by
  have he (l : List (ℕ × Bool)) (φ : qs.State) : evalL (additions B src l) φ = qs.eval (rowsGate B src l) φ := by
    induction l generalizing φ with
    | nil => rw [additions, rowsGate, LowerGateClass.evalL_id, qs.eval_id]
    | cons x l ih =>
      obtain ⟨sh, ng⟩ := x
      rw [additions, rowsGate, evalL_seq, qs.eval_seq, ih, LowerGateClass.evalL_addScaled]
  exact (he xs _).trans (Reference.ve_p8_rows qs B src xs b hd)

/-- A general row-block certificate. The only phase equation is on the
encoded integer, compared to the compact site's phase on the original label. -/
theorem of_rows {D : Leaf.DiagPhase qs} (B src : ExtReg) (hd : ExtReg.ActiveDisjoint B src)
    (xs : List (ℕ × Bool)) (u : LowGate) (f : qs.Basis → qs.Basis)
    (e : ∀ φ, evalL r φ = D.op φ) (hi : Independent B.active D)
    (enc : ∀ b, RegEncoding.toNat B.active b = 0 → Q b → ∀ k < 2 ^ B.active.width,
      evalL u (qs.ket (RegEncoding.writeNat B.active k b)) = qs.ket (RegEncoding.writeNat B.active k (f b)))
    (angle : ∀ b, RegEncoding.toNat B.active b = 0 → Q b →
      kick B.active.width (rowsWeight xs * extToInt src (f b)) = phase D b) :
    OnGrad qs B.active Q (u ;; additions B src xs ;; LowGate.adj u) r := by
  refine of_phase e hi fun b hb hq => ?_
  rw [← angle b hb hq]
  exact compute_kick u _ f b _ (enc b hb hq) (rows B src hd xs (f b))

end Shor.VE2.Native.Borrowed
