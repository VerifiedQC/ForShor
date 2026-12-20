import ForShor.Extensions.VE2.Windowed.SharedDefs

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable {π : List Bool} {Ψ Φ : MState Model.qs} {p q : NProg}

theorem sharedLast (x : Record) (hx : x.length = (π ++ [false]).length) :
    x.getLastD false = (proj 0 (π ++ [false]) x).getLastD false := by
  rw [List.length_append, List.length_singleton] at hx
  obtain ⟨u, b, rfl⟩ : ∃ u b, x = u ++ [b] := by
    rcases List.eq_nil_or_concat x with he | ⟨u, b, he⟩
    · rw [he, List.length_nil] at hx
      omega
    · exact ⟨u, b, by rw [he, List.concat_eq_append]⟩
  have hu : u.length = 0 + π.length := by
    rw [List.length_append, List.length_singleton] at hx
    omega
  rw [proj_append hu, show keepMain [false] [b] = [b] from rfl]
  simp

theorem sharedAdj (h : NormalizedSim π Ψ Φ) (a b t : ℕ) (v w : Bool) :
    let op := (NOp.andAdj a b t v w).toX
    NormalizedSim (π ++ [false]) (op.eval Ψ) (op.eval Φ) := by
  obtain ⟨amp, s, n⟩ := (h.sharedUnitary (LowGate.H t)).sharedReset t
  exact ⟨amp, s.mapHistory n (fun x => x.getLastD false) (fun y => y.getLastD false)
    (fun bit => if bit then andFixL a b v w else LowGate.id)
    (fun x hx _ => sharedLast x (by simpa only [Nat.zero_add] using hx))⟩

theorem sharedStep {o u : NOp} (e : SharedOp π o u) (τ : List Bool)
    (h : NormalizedSim (π ++ τ) Ψ Φ) :
    NormalizedSim (π ++ τ ++ List.replicate o.numMeas false)
      (o.toX.eval Ψ) (u.toX.eval Φ) := by
  have select {f g : Record → Bool} (r : ReadsTogether π f g) (gate : LowGate) :
      NormalizedSim (π ++ τ)
        ((MLowGateX.ffLow fun x => if f x then gate else LowGate.id).eval Ψ)
        ((MLowGateX.ffLow fun y => if g y then gate else LowGate.id).eval Φ) := by
    obtain ⟨amp, s, n⟩ := h
    exact ⟨amp, s.mapHistory n f g (fun bit => if bit then gate else LowGate.id)
      (fun x hx _ => r τ x (by simpa only [Nat.zero_add] using hx))⟩
  cases e with
  | reset q => exact h.sharedReset q
  | phase r a b =>
    simp only [NOp.numMeas, List.replicate_zero, List.append_nil]
    exact select r (czL a b)
  | plain o hp =>
    have hu := h.sharedUnitary o.coh
    cases o <;> simp only [NOp.Pure, NOp.numMeas, List.replicate_zero, List.append_nil] at hp ⊢
    case andAdj a b t v w => exact sharedAdj h a b t v w
    all_goals first | exact False.elim hp | exact hu
  | @controlled f g r o hp =>
    have hu := select r o.coh
    cases o <;> simp only [NOp.Pure, NOp.numMeas, List.replicate_zero, List.append_nil] at hp ⊢
    all_goals try exact False.elim hp
    all_goals try exact hu
    case andAdj a b t v w =>
      obtain ⟨amp, s, n⟩ := (select r (LowGate.H t)).sharedReset t
      refine ⟨amp, s.mapHistory n (fun x => (f x, x.getLastD false))
        (fun y => (g y, y.getLastD false)) (fun bits =>
          if bits.1 then (if bits.2 then andFixL a b v w else LowGate.id) else LowGate.id) ?_⟩
      intro x hx _
      rw [Nat.zero_add] at hx
      have hx' : x.length = (π ++ (τ ++ [false])).length := by
        rw [← List.append_assoc]
        exact hx
      have h1 : f x = g (proj 0 (π ++ τ ++ [false]) x) := by
        rw [List.append_assoc]
        exact r (τ ++ [false]) x hx'
      exact Prod.ext h1 (sharedLast x hx)

theorem sharedList (e : List.Forall₂ (SharedOp π) p q) (τ : List Bool)
    (h : NormalizedSim (π ++ τ) Ψ Φ) : SharedRun (π ++ τ) Ψ Φ p q := by
  induction e generalizing τ Ψ Φ with
  | nil =>
    simp only [SharedRun, NProg.numMeas, List.map_nil, List.sum_nil, List.replicate_zero,
      List.append_nil]
    exact h.sharedUnitary LowGate.id
  | @cons o u p q head _ ih =>
    have step := sharedStep head τ h
    rw [List.append_assoc] at step
    have rest := ih _ step
    have count : NProg.numMeas (o :: p) = o.numMeas + NProg.numMeas p := by
      simp [NProg.numMeas]
    unfold SharedRun at rest ⊢
    rw [count, List.replicate_add]
    simp only [List.append_assoc] at rest ⊢
    exact rest

theorem sameProgram (hp : ∀ o ∈ p, o.Pure ∨ ∃ t, o = .meas t)
    (h : NormalizedSim π Ψ Φ) : SharedRun π Ψ Φ p p := by
  have e : List.Forall₂ (SharedOp π) p p := by
    induction p with
    | nil => exact .nil
    | cons o p ih =>
      refine .cons ?_ (ih fun u hu => hp u (List.mem_cons_of_mem _ hu))
      rcases hp o (by simp) with pureOp | ⟨t, rfl⟩
      · exact .plain o pureOp
      · exact .reset t
  have entry : NormalizedSim (π ++ []) Ψ Φ := by simpa only [List.append_nil] using h
  simpa only [List.append_nil] using sharedList e [] entry

#print axioms sharedLast
#print axioms sharedAdj
#print axioms sharedStep
#print axioms sharedList
#print axioms sameProgram

end Shor.VE2.Native.Installed
