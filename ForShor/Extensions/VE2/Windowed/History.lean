import ForShor.Extensions.VE2.LoweredFibers
import ForShor.Extensions.VE2.Windowed.SlotTransport

open Shor Shor.W1
namespace Shor.VE2.Native

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}

theorem Sim.measureLowLow (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp) (q : ℕ) :
    Sim K (π ++ [false]) (fun x => amp x.dropLast)
      ((MLowGateX.measureReset q).eval Ψ) ((MLowGateX.measureReset q).eval Φ) ∧
    FiberNorm K (π ++ [false]) (fun x => amp x.dropLast) := by
  have support (S : MState qs) (n : ℕ) (h : ∀ r : Record, r.length ≠ n → S r = 0)
      (r : Record) (hr : r.length ≠ n + 1) : (MLowGateX.measureReset q).eval S r = 0 := by
    simp only [MLowGateX.eval]
    split_ifs with he
    · rfl
    · have : r.length ≠ 0 := fun e => he (List.eq_nil_of_length_eq_zero e)
      rw [h r.dropLast (by rw [List.length_dropLast]; omega), measureResetBranchL_zero]
  have branch (S : MState qs) (u : Record) (b : Bool) :
      (MLowGateX.measureReset q).eval S (u ++ [b]) = measureResetBranchL q b (S u) := by
    simp [MLowGateX.eval]
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩, hn.measure⟩
  · apply support Ψ _ hs.low x
    rw [List.length_append, List.length_singleton] at hx
    omega
  · apply support Φ _ hs.main y
    rw [nMain_append, nMain_single_false] at hy
    omega
  · rw [List.length_append, List.length_singleton] at hx
    obtain ⟨u, b, rfl⟩ : ∃ u b, x = u ++ [b] := by
      rcases List.eq_nil_or_concat x with he | ⟨u, b, he⟩
      · rw [he, List.length_nil] at hx
        omega
      · exact ⟨u, b, by rw [he, List.concat_eq_append]⟩
    have hu : u.length = K + π.length := by
      rw [List.length_append, List.length_singleton] at hx
      omega
    rw [branch, hs.rel u hu, measureResetBranchL_smul, proj_append hu,
      show keepMain [false] [b] = [b] from rfl, branch, List.dropLast_concat]

/-- Only the classical selectors must agree, and only on live physical branches. -/
theorem Sim.mapHistory (hs : Sim K π amp Ψ Φ) (hn : FiberNorm K π amp)
    {α : Type} (f g : Record → α) (gate : α → LowGate)
    (hread : ∀ x : Record, x.length = K + π.length → Ψ x ≠ 0 → f x = g (proj K π x)) :
    Sim K π amp ((MLowGateX.ffLow (fun x => gate (f x))).eval Ψ)
      ((MLowGateX.ffLow (fun y => gate (g y))).eval Φ) ∧ FiberNorm K π amp := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩, hn.map⟩
  · simp only [MLowGateX.eval, hs.low x hx, MGate.lowGate_evalL_zero_state]
  · simp only [MLowGateX.eval, hs.main y hy, MGate.lowGate_evalL_zero_state]
  · simp only [MLowGateX.eval]
    rw [← LowerGateClass.evalL_smul, ← hs.rel x hx]
    by_cases hz : Ψ x = 0
    · simp only [hz, MGate.lowGate_evalL_zero_state]
    · rw [hread x hx hz]

theorem retimedFlag_getD (P : Installed) (R : RunLayout) (i : ℕ) (τ : List Bool)
    (hc : K + nMain π = R.oFlag i)
    (hp : K + π.length = R.oFlag i + (P.privatePrefix i + P.beforeFlag i))
    (x : Record) (hx : x.length = K + (π ++ (false :: τ)).length) :
    x.getD ((P.retime R).oFlag i) false =
      (proj K (π ++ (false :: τ)) x).getD (R.oFlag i) false := by
  have at_cut (u : Record) (b : Bool) (z : Record) : (u ++ b :: z).getD u.length false = b := by
    simp [List.getD]
  rw [List.length_append, List.length_cons] at hx
  obtain ⟨u, b, z, hu, rfl⟩ : ∃ (u : Record) (b : Bool) (z : Record),
      u.length = K + π.length ∧ x = u ++ b :: z := by
    have hd := List.take_append_drop (K + π.length) x
    cases he : x.drop (K + π.length) with
    | nil =>
      have h := congrArg List.length he
      rw [List.length_drop, List.length_nil] at h
      omega
    | cons b z =>
      rw [he] at hd
      exact ⟨_, b, z, by rw [List.length_take]; omega, hd.symm⟩
  rw [proj_append hu, show keepMain (false :: τ) (b :: z) = b :: keepMain τ z from rfl,
    Installed.flag_index, ← hp, ← hu, ← hc, ← length_proj hu, at_cut, at_cut]

theorem Sim.retimedFlagFF {τ : List Bool} (hs : Sim K (π ++ (false :: τ)) amp Ψ Φ)
    (hn : FiberNorm K (π ++ (false :: τ)) amp) (P : Installed) (R : RunLayout) (i a b : ℕ)
    (hc : K + nMain π = R.oFlag i)
    (hp : K + π.length = R.oFlag i + (P.privatePrefix i + P.beforeFlag i)) :
    Sim K (π ++ (false :: τ)) amp
      ((NOp.ffz (fun x => x.getD ((P.retime R).oFlag i) false) a b).toX.eval Ψ)
      ((NOp.ffz (fun y => y.getD (R.oFlag i) false) a b).toX.eval Φ) ∧
    FiberNorm K (π ++ (false :: τ)) amp := by
  exact hs.mapHistory hn (fun x => x.getD ((P.retime R).oFlag i) false)
    (fun y => y.getD (R.oFlag i) false) (fun flag => if flag then czL a b else LowGate.id)
    (fun x hx _ => retimedFlag_getD P R i τ hc hp x hx)

#print axioms Sim.measureLowLow
#print axioms Sim.mapHistory
#print axioms retimedFlag_getD
#print axioms Sim.retimedFlagFF

end Shor.VE2.Native
