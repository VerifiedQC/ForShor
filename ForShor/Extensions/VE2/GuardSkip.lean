import ForShor.Extensions.VE2.LoweredWinSim
import ForShor.Extensions.VE2.NativeCausal

/-! M1: a disabled native call emits no local outcomes. A padded `When`
executes the resets even when disabled. Compare the two instruments at a
fixed incoming history, without choosing or renormalizing any measurement. -/
namespace Shor.VE2.Native.GuardPadding

def width (on : Bool) (n : ℕ) := if on then n else 0

def localLog (on : Bool) (z : Record) : Record := if on then z else []

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Local call semantics with invocation-local outcome names. A skipped call
is the identity at the empty local history. A pure enabled call needs no
inherited classical inputs beyond its enable bit. -/
noncomputable def dynamic (p : NProg) (on : Bool) (v : qs.State) : MState qs :=
  if on then p.toX.eval (MState.init v) else MState.init v

/-- Padded outcomes away from the image of the short log have zero state. -/
def Matches (n : ℕ) (on : Bool) (padded short : MState qs) : Prop :=
  ∀ z : Record, z.length = n → padded z =
    if on ∨ z = List.replicate n false then short (localLog on z) else 0

variable [GateSemanticsFacts qs]

theorem guard_matches (p : NProg) (hp : p.Pure) (o k : ℕ) (ho : o < k) (Ψ : MState qs)
    (hs : ∀ x : Record, x.length ≠ k → Ψ x = 0)
    (ht : ∀ x : Record, x.length = k → x.getD o false = true → AndOK p (Ψ x))
    (hf : ∀ x : Record, x.length = k → x.getD o false = false → ∀ t ∈ adjTargets p,
      CleanClosure (fun b => RegEncoding.bit t b = false) (Ψ x))
    (x : Record) (hx : x.length = k) :
    Matches p.numMeas (x.getD o false)
      (fun z => ((NProg.when (fun r => r.getD o false) p).toX.eval Ψ) (x ++ z))
      (dynamic p (x.getD o false) (Ψ x)) := by
  intro z hz
  have h := (guardedAnd (fun r => r.getD o false) o (Slots.slot_fixed o) p hp k Ψ ho hs ht hf).1 x z hx hz
  cases e : x.getD o false
  · rw [e] at h
    simpa [dynamic, localLog, MState.init] using h
  · have h0 : ∀ r : Record, r.length ≠ 0 → MState.init (Ψ x) r = 0 := by
      intro r hr
      have ne : r ≠ [] := fun eq => hr (by rw [eq]; rfl)
      simp [MState.init, ne]
    have ha : ∀ r, AndOK p (MState.init (Ψ x) r) := by
      intro r
      unfold MState.init
      split
      · exact ht x hx e
      · exact andOK_zero_of p (ht x hx e)
    have hu := (pureAnd (qs := qs) p hp 0 _ h0 ha).1 [] z rfl hz
    rw [e, ite_eq_left rfl] at h
    simp only [List.nil_append, MState.init, ite_true] at hu
    simpa [dynamic, localLog, MState.init] using h.trans hu.symm

/-- Specialize at the post-flag simulation cut. Q1 supplies both the enabled
AND relation and the disabled target zeros on the compact branches. -/
theorem u4_matches {η : ℝ} {R : RunLayout} {s : Setup η} {i K : ℕ} {π : List Bool}
    (H : WinHyp (qs := qs) R i s K π) {P : List Bool} {a : Record → ℂ} {Ψ Φ : MState qs}
    (ho : R.oFlag i = K + P.length) (sim : Sim K (P ++ [false]) a Ψ Φ)
    (hb : ∀ y : Record, H.Ib (y.getLastD false) (Φ y))
    (x : Record) (hx : x.length = R.oFlag i + 1) :
    Matches R.u4B.numMeas (x.getD (R.oFlag i) false)
      (fun z => ((NProg.when (fun r => r.getD (R.oFlag i) false) R.u4B).toX.eval Ψ) (x ++ z))
      (dynamic R.u4B (x.getD (R.oFlag i) false) (Ψ x)) := by
  have he : K + (P ++ [false]).length = R.oFlag i + 1 := by simp [ho, Nat.add_assoc]
  refine guard_matches R.u4B (pure_u4Block _ _ _ _ _ _ _ _ _ _) (R.oFlag i)
    (K + (P ++ [false]).length) (by omega) Ψ sim.low ?_ ?_ x (hx.trans he.symm)
  · intro r hr hr1
    have inv := hb (proj K (P ++ [false]) r)
    rw [proj_last hr, ← ho, hr1] at inv
    rw [sim.rel r hr]
    exact andOK_smul _ _ (H.aU4 _ inv).2
  · intro r hr hr0 t ht
    have inv := hb (proj K (P ++ [false]) r)
    rw [proj_last hr, ← ho, hr0] at inv
    rw [sim.rel r hr]
    exact CleanClosure.smul _ (H.aU4f _ inv t ht)

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- Any zero-preserving continuation weight on the shortened history. This
includes the squared norm of a later branch times a selected event indicator. -/
theorem Matches.sum {n : ℕ} {on : Bool} {padded short : MState qs}
    (h : Matches n on padded short) (F : Record → qs.State → ℝ) (h0 : ∀ r, F r 0 = 0) :
    (∑ z : List.Vector Bool n, F (localLog on z.1) (padded z.1)) =
      ∑ z : List.Vector Bool (width on n), F z.1 (short z.1) := by
  cases on
  · let zero : List.Vector Bool n := ⟨List.replicate n false, List.length_replicate⟩
    change _ = ∑ z : List.Vector Bool 0, F z.1 (short z.1)
    rw [Fintype.sum_eq_single zero, Fintype.sum_eq_single (List.Vector.nil : List.Vector Bool 0)]
    · rw [h zero.1 zero.2]
      simp [zero, localLog, List.Vector.nil]
    · intro z hz
      exact (hz (Subtype.ext (List.eq_nil_of_length_eq_zero z.2))).elim
    · intro z hz
      have hn : z.1 ≠ List.replicate n false := fun e => hz (Subtype.ext e)
      rw [h z.1 z.2]
      simp [hn, h0]
  · change _ = ∑ z : List.Vector Bool n, F z.1 (short z.1)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [h z.1 z.2]
    simp [localLog]

end Shor.VE2.Native.GuardPadding
