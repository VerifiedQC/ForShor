import ForShor.Extensions.VE2.M1Projected
import ForShor.Extensions.VE2.PulseState

/-! Conservation for the dynamic invocation itself. An enabled call uses the
entire measured program. A disabled call embeds the empty local history once,
at the all-zero suffix. No comparison with a padded `When` is needed. -/
namespace Shor.VE2.Native.M1

open Forward.Pulse GuardPadding

variable {qs : QSemantics} {ψ : MState qs} {k : ℕ}

private theorem vector_mass (hl : Len k ψ) :
    HasSum (recordProb ψ) (∑ x : List.Vector Bool k, recordProb ψ x.1) := by
  have inj : Function.Injective (fun x : List.Vector Bool k => x.1) :=
    fun _ _ e => Subtype.ext e
  rw [← inj.hasSum_iff]
  · exact hasSum_fintype (fun x : List.Vector Bool k => recordProb ψ x.1)
  · intro r hr
    have ne : r.length ≠ k := fun e => hr ⟨⟨r, e⟩, rfl⟩
    simp [recordProb, hl r ne]

variable [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

theorem call_length (p : NProg) (o : ℕ) (ψ : MState qs) :
    Len (o + 1 + p.numMeas) (call p o ψ) := by
  intro r hr
  simp only [call, hr, false_and, ite_false]

private theorem call_append (p : NProg) (o : ℕ) (ψ : MState qs) (x z : Record)
    (hx : x.length = o + 1) (hz : z.length = p.numMeas) :
    call p o ψ (x ++ z) =
      if x.getD o false = true then p.toX.eval (MState.init (ψ x)) z
      else if z = List.replicate p.numMeas false then ψ x else 0 := by
  have take : (x ++ z).take (o + 1) = x := by rw [← hx, List.take_left]
  have drop : (x ++ z).drop (o + 1) = z := by rw [← hx, List.drop_left]
  have len : (x ++ z).length = o + 1 + p.numMeas := by rw [List.length_append, hx, hz]
  simp only [call, len, take, drop, true_and]
  cases flag : x.getD o false <;> simp [dynamic, localLog, MState.init]

variable [GateSemanticsFacts qs] {L : PhaseProductLowerer}

theorem eval_mass (hL : L.policy.Admissible) (g : MLowGateX) (iso : Cat.Iso qs g)
    {s : ℝ} (hm : HasSum (recordProb ψ) s) : HasSum (recordProb (g.eval ψ)) s := by
  rw [← Cat.eval_asMeasured hL]
  exact hasSum_recordProb_eval _ iso hm

/-- Squared mass on one prefix, without conditioning by division. In particular
this holds for an impossible input prefix and for a zero-measurement call. -/
theorem call_fiber_mass (hL : L.policy.Admissible) (p : NProg) (o : ℕ) (ψ : MState qs)
    (x : Record) (hx : x.length = o + 1) :
    (∑ z : List.Vector Bool p.numMeas, recordProb (call p o ψ) (x ++ z.1)) =
      recordProb ψ x := by
  cases flag : x.getD o false with
  | false =>
    let zero : List.Vector Bool p.numMeas := ⟨List.replicate p.numMeas false, List.length_replicate⟩
    rw [Fintype.sum_eq_single zero]
    · rw [recordProb, call_append p o ψ x _ hx zero.2, flag]
      simp [zero, recordProb]
    · intro z hz
      have ne : z.1 ≠ List.replicate p.numMeas false := fun e => hz (Subtype.ext e)
      rw [recordProb, call_append p o ψ x _ hx z.2, flag]
      simp [ne]
  | true =>
    have init : Len 0 (MState.init (ψ x)) := by
      intro z hz
      have ne : z ≠ [] := fun e => hz (by rw [e]; rfl)
      simp [MState.init, ne]
    have out : Len p.numMeas (p.toX.eval (MState.init (ψ x))) := by
      simpa only [Nat.zero_add] using len_prog init p
    have mass := eval_mass (qs := qs) hL p.toX (Cat.program_iso p)
      (MGate.hasSum_recordProb_init (qs := qs) (ψ x))
    refine Eq.trans ?_ ((vector_mass out).unique mass)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [recordProb, call_append p o ψ x _ hx z.2, ite_eq_left flag, recordProb]

/-- Exact support at the flag is essential: the call takes only `o+1` bits. -/
theorem call_mass (hL : L.policy.Admissible) (p : NProg) (o : ℕ)
    (hl : Len (o + 1) ψ) {s : ℝ} (hm : HasSum (recordProb ψ) s) :
    HasSum (recordProb (call p o ψ)) s := by
  have total := vector_mass (call_length p o ψ)
  rw [FiberNorm.sum_append (o + 1) p.numMeas (recordProb (call p o ψ))] at total
  have same : (∑ x : List.Vector Bool (o + 1),
      ∑ z : List.Vector Bool p.numMeas, recordProb (call p o ψ) (x.1 ++ z.1)) = s := by
    refine Eq.trans ?_ ((vector_mass hl).unique hm)
    exact Finset.sum_congr rfl fun x _ => call_fiber_mass hL p o ψ x.1 x.2
  rwa [same] at total

end Shor.VE2.Native.M1
