import PhaseProduct.Physical.Borrow

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- The physical linear operator is a bijective isometry on every reference slice. -/
theorem evolve_isometry [Fintype Q] {R : Type} (p : Circuit Q) (hp : Valid p)
    (ψ : Bits Q × R → ℂ) (r : R) :
    ∑ t : Bits Q, ‖evolve p hp ψ (t,r)‖ ^ 2 = ∑ s : Bits Q, ‖ψ (s,r)‖ ^ 2 := by
  classical
  let e := basisEquiv p hp
  have h := e.sum_comp (fun t => ‖evolve p hp ψ (t,r)‖ ^ 2)
  rw [← h]
  apply Finset.sum_congr rfl
  intro s _
  change ‖evolve p hp ψ ((run p s).1,r)‖ ^ 2 = _
  rw [evolve_norm]

theorem evolve_bijective {R : Type} (p : Circuit Q) (hp : Valid p) :
    Function.Bijective (evolve (R := R) p hp) := by
  constructor
  · exact Function.LeftInverse.injective (evolve_inverse p hp)
  · intro ψ
    refine ⟨evolve (inverse p) (inverse_valid hp) ψ, ?_⟩
    simpa only [inverse_inverse] using evolve_inverse (inverse p) (inverse_valid hp) ψ

theorem Gate.congr_on {A : Set Q} (g : Gate Q) (ha : g.address ⊆ A)
    {s t : Bits Q} (hs : ∀ q ∈ A, s q = t q) :
    (∀ q ∈ A, g.step s q = g.step t q) ∧ g.angle s = g.angle t := by
  cases g with
  | x b =>
    have hb := hs b (ha (by simp [Gate.address]))
    exact ⟨fun q hq => by
      by_cases h : q = b
      · subst q; simp [Gate.step, hb]
      · simp [Gate.step, h, hs q hq], rfl⟩
  | cx a b =>
    have hb := hs b (ha (by simp [Gate.address]))
    have hc := hs a (ha (by simp [Gate.address]))
    exact ⟨fun q hq => by
      by_cases h : q = b
      · subst q; simp [Gate.step, hb, hc]
      · simp [Gate.step, h, hs q hq], rfl⟩
  | ccx a b c =>
    have h1 := hs a (ha (by simp [Gate.address]))
    have h2 := hs b (ha (by simp [Gate.address]))
    have h3 := hs c (ha (by simp [Gate.address]))
    exact ⟨fun q hq => by
      by_cases h : q = c
      · subst q; simp [Gate.step, h1, h2, h3]
      · simp [Gate.step, h, hs q hq], rfl⟩
  | phase a v =>
    have h1 := hs a (ha (by simp [Gate.address]))
    exact ⟨hs, by simp [Gate.angle,h1]⟩

theorem run_congr_on {A : Set Q} {p : Circuit Q} (hp : Supported p A)
    {s t : Bits Q} (hs : ∀ q ∈ A, s q = t q) :
    (∀ q ∈ A, (run p s).1 q = (run p t).1 q) ∧ (run p s).2 = (run p t).2 := by
  induction p generalizing s t with
  | nil => exact ⟨hs,rfl⟩
  | cons g p ih =>
    obtain ⟨hs',hφ⟩ := g.congr_on (hp g (List.mem_cons_self ..)) hs
    obtain ⟨he,hψ⟩ := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hs'
    exact ⟨he, congrArg₂ (· + ·) hφ hψ⟩

theorem exact_append {l : Layout Q} {p q : Circuit Q} {f g : Logical l → ℚ}
    (hp : Exact p l f) (hq : Exact q l g) : Exact (p ++ q) l (fun v => f v + g v) := by
  intro s hs
  simp [run_append, hp s hs, hq s hs]

/-- The occurrence-specific context is part of the realization type. -/
structure Realization (e : Authority Q) (f : Logical e.role → ℚ) where
  program : Circuit Q
  checked : ∀ s, Clean e.role s → Checked e s program
  exact : Exact program e.role f

theorem Realization.valid {e : Authority Q} {f : Logical e.role → ℚ} (a : Realization e f) :
    Valid a.program := (a.checked (fun _ => false) (fun _ _ => rfl)).valid

theorem Realization.reference {R : Type} {e : Authority Q} {f : Logical e.role → ℚ}
    (a : Realization e f) (ψ : Payload e.role × R → ℂ) :
    evolve a.program a.valid (embed e.role ψ) = embed e.role (ideal e.role f ψ) :=
  exact_reference a.valid a.exact ψ

def Realization.seq {e : Authority Q} {f g : Logical e.role → ℚ}
    (a : Realization e f) (b : Realization e g) : Realization e (fun v => f v + g v) where
  program := a.program ++ b.program
  checked s hs := Checked.seq (a.checked s hs) (by rw [a.exact s hs]; exact b.checked s hs)
  exact := exact_append a.exact b.exact

/-- An explicitly bound child may be replaced by any implementation certified for
this exact authority. At exit the caller sees the original intermediate state. -/
theorem substitute_bound {e : Authority Q} {g : Grant Q} {l : Layout Q} {f : Logical l → ℚ}
    (b : Binding e g l) (s : Bits Q) (hs : Clean l s)
    (old new : Realization (childAuthority e g l) f) :
    Checked e s new.program ∧ run old.program s = run new.program s := by
  exact ⟨Checked.call g l f b hs (new.checked s hs) new.exact,
    (old.exact s hs).trans (new.exact s hs).symm⟩

/-- Rebinding a wire in two successive children is allowed. Their grant and clean
preconditions may differ. Both apply to the parent's state at this sequence's entry. -/
theorem sequential_returns {e : Authority Q} {g h : Grant Q} {l m : Layout Q}
    {f : Logical l → ℚ} {v : Logical m → ℚ} (bl : Binding e g l) (bm : Binding e h m)
    (a : Realization (childAuthority e g l) f) (b : Realization (childAuthority e h m) v)
    (s : Bits Q) (hl : Clean l s) (hm : Clean m s) :
    Checked e s (a.program ++ b.program) ∧
    run (a.program ++ b.program) s = (s,f (toLogical l s) + v (toLogical m s)) := by
  have ha := Checked.call g l f bl hl (a.checked s hl) a.exact
  have hb := Checked.call h m v bm hm (b.checked s hm) b.exact
  constructor
  · apply Checked.seq ha
    simpa only [a.exact s hl] using hb
  · simp [run_append, a.exact s hl, b.exact s hm, childAuthority]

theorem root_support {e : Authority Q} {s : Bits Q} {p : Circuit Q} (hp : Checked e s p)
    (onlyLogical : ∀ q ∈ e.access, e.role q = .data ∨ e.role q = .control) :
    Supported p {q | e.role q = .data ∨ e.role q = .control} :=
  fun g hg q hq => onlyLogical q (hp.supported g hg hq)

end PhaseProduct.Physical
