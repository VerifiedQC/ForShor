import ForShor.Extensions.VE2.PhysicalErase
import ForShor.Extensions.VE2.LoweredWinStatic

/-! Compare the two erase executions at a raw history, without replacing the
synthesized catalyst by a gradient. The entire incoming log is retained. -/
namespace Shor.VE2.Native.M1

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem same_raw {k : ℕ} {π : List Bool} {a : Record → ℂ} {u v w : MState qs}
    (hu : Sim k π a u w) (hv : Sim k π a v w) : u = v := by
  funext x
  by_cases hx : x.length = k + π.length
  · exact (hu.rel x hx).trans (hv.rel x hx).symm
  · exact (hu.low x hx).trans (hv.low x hx).symm

/-- The low-first and reference erases leave identical raw states, including
each measured bank string and every AND outcome. The comparison state for
`Sim.erase` is the actual reference input, not an ideal window. -/
theorem erase_raw {η : ℝ} {R : RunLayout} {i K : ℕ} {s : Setup η} {π : List Bool}
    (st : WinStatic R i s K π) (B : ℕ → ℕ) (fit : ∀ v, B v < 2 ^ s.bank.width)
    (k : ℕ) (u v : MState qs)
    (hu : ∀ x : Record, x.length ≠ k → u x = 0)
    (hv : ∀ x : Record, x.length ≠ k → v x = 0)
    (tag : ∀ x : Record, x.length = k → u x = qs.eval (PhysicalErase.retag s B) (v x))
    (clean : ∀ x, CleanClosure (fun b => s.sf_P qs b ∧
      RegEncoding.toNat (R.eOh (R.sched.getD i 0)) b = 0 ∧
      RegEncoding.toNat (R.eAnc (R.sched.getD i 0)) b = 0) (v x)) :
    let c := R.sched.getD i 0
    (eraseN s.w.A s.bank (R.eOh c) (R.eAnc c) B k).toX.eval u =
      (eraseN s.w.A s.bank (R.eOh c) (R.eAnc c) s.B k).toX.eval v := by
  have keep (x : Record) (hx : x.length = k + ([] : List Bool).length) : proj k [] x = x := by
    change x.length = k at hx
    simp only [proj, keepMain, List.append_nil, List.take_of_length_le hx.le]
  have reflSim : Sim k [] (fun _ => 1) v v := by
    refine ⟨hv, hv, fun x hx => ?_⟩
    rw [keep x hx, one_smul]
  have ref := Sim.erase (nativeEraseBlock_proof qs) s _ _ st.eA2 st.eoh st.eanc
    st.ed1 st.ed2 st.ed3 st.ed4 st.ed5 st.ed6 st.eB reflSim clean
  have phys := PhysicalErase.sim s B _ _ st.eA2 st.eoh st.eanc
    st.ed2 st.ed3 st.ed4 st.ed5 st.ed6 fit (K := k) (π := []) (amp := fun _ => 1)
    (Ψ := u) (Φ := v) hu hv (fun x hx => by rw [keep x hx, one_smul, tag x hx]) clean
  exact same_raw phys ref

end Shor.VE2.Native.M1
