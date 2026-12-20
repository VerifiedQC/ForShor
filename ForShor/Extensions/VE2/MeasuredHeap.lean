import ForShor.Extensions.VE2.InverseOps
import ForShor.Extensions.VE2.LoweredPureOps
import ForShor.Extensions.VE2.ForwardCoh

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.EncodeY

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- A legal pure run starting at a single old record. Every new bit string
of the prescribed length contributes, and the old record is retained verbatim. -/
theorem Runs.measured_at {p : NProg} {x out : qs.Basis}
    (h : Runs qs p x out) (hp : p.Pure) (pre : Record) :
    let Ψ : MState qs := fun r => if r = pre then qs.ket x else 0
    Forward.OK p Ψ ∧
      (∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + p.numMeas ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • qs.ket out
        else 0) := by
  intro Ψ
  have hself : Ψ pre = qs.ket x := by simp [Ψ]
  have hzero (u : Record) (hu : u ≠ pre) : Ψ u = 0 := by simp [Ψ, hu]
  have hs (u : Record) (hu : u.length ≠ pre.length) : Ψ u = 0 :=
    hzero u (fun he => hu (congrArg List.length he))
  have legal (u : Record) : AndOK p (Ψ u) ∧ Forward.CohOK p (Ψ u) := by
    by_cases hu : u = pre
    · rw [hu, hself]
      exact ⟨h.adjoints, h.computes⟩
    · rw [hzero u hu]
      exact ⟨andOK_zero_of p h.adjoints, Forward.coh_zero p h.computes⟩
  have ha : ∀ u, AndOK p (Ψ u) := fun u => (legal u).1
  refine ⟨Forward.of_pure p hp (k := pre.length) (Ψ := Ψ) hs ha (fun u => (legal u).2), ?_⟩
  obtain ⟨branch, offLength⟩ := pureAnd (qs := qs) p hp pre.length Ψ hs ha
  intro r
  by_cases hl : r.length = pre.length + p.numMeas
  · -- Split the output even if its first bits name a zero input branch.
    have he := branch (r.take pre.length) (r.drop pre.length)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rw [List.take_append_drop] at he
    rw [he]
    by_cases ht : r.take pre.length = pre
    · rw [if_pos (And.intro hl ht), ht, hself, h.ket]
    · rw [hzero _ ht, MGate.lowGate_evalL_zero_state, smul_zero]
      simp [ht]
  · rw [offLength r hl]
    simp [hl]

/-- The measured native round trip restores the entire input ket on each
valid branch. Both legs can write records. -/
theorem Runs.measured_round_trip_at {p : NProg} {x out : qs.Basis}
    (h : Runs qs p x out) (hp : p.Pure) (hc : ∀ o ∈ p, sf_Cl o) (pre : Record) :
    let pair : NProg := p ++ NProg.adj p
    let s := p.numMeas + (NProg.adj p).numMeas
    let Ψ : MState qs := fun r => if r = pre then qs.ket x else 0
    pair.numMeas = s ∧ Forward.OK pair Ψ ∧
      (∀ r : Record, pair.toX.eval Ψ r =
        if r.length = pre.length + s ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ s • qs.ket x
        else 0) := by
  intro pair s Ψ
  have count : pair.numMeas = s := NProg.numMeas_append p (NProg.adj p)
  have run := h.append (inverse_runs qs hc h)
  obtain ⟨hok, heval⟩ := run.measured_at (pure_append hp (pure_adj hp)) pre
  refine ⟨count, hok, ?_⟩
  intro r
  rw [← count]
  exact heval r

/-- Fresh record, including explicit exclusion of every wrong length. -/
theorem Runs.measured_round_trip {p : NProg} {x out : qs.Basis}
    (h : Runs qs p x out) (hp : p.Pure) (hc : ∀ o ∈ p, sf_Cl o) :
    let pair : NProg := p ++ NProg.adj p
    let s := p.numMeas + (NProg.adj p).numMeas
    let Ψ := MState.init (qs.ket x)
    pair.numMeas = s ∧ Forward.OK pair Ψ ∧
      (∀ z : Record, z.length = s → pair.toX.eval Ψ z =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ s • qs.ket x) ∧
      (∀ z : Record, z.length ≠ s → pair.toX.eval Ψ z = 0) := by
  intro pair s Ψ
  obtain ⟨count, hok, heval⟩ := h.measured_round_trip_at hp hc []
  refine ⟨count, hok, ?_, ?_⟩
  · intro z hz
    have he := heval z
    have test : z.length = ([] : Record).length + s ∧ z.take ([] : Record).length = [] :=
      ⟨by simpa only [List.length_nil, Nat.zero_add] using hz, rfl⟩
    rw [if_pos test] at he
    exact he
  · intro z hz
    have he := heval z
    have test : ¬ (z.length = ([] : Record).length + s ∧ z.take ([] : Record).length = []) := by
      intro ht
      exact hz (by simpa only [List.length_nil, Nat.zero_add] using ht.1)
    rw [if_neg test] at he
    exact he

/-- A real measured adjoint: one clean-target AND followed by its native
inverse. Both one-bit outcomes are covered, even if the seed needs cleaning. -/
theorem measured_round_trip_witness (qs : QSemantics) [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (seed : qs.Basis) :
    let p : NProg := [.and 0 1 2 true true]
    let pair : NProg := p ++ NProg.adj p
    ∃ x out : qs.Basis,
      (x = seed ∨ x = flipB 2 seed) ∧ RegEncoding.bit 2 x = false ∧
      p ≠ [] ∧ p.Pure ∧ (∀ o ∈ p, sf_Cl o) ∧ Runs qs p x out ∧
      pair.numMeas = 1 ∧ Forward.OK pair (MState.init (qs.ket x)) ∧
      (∀ b : Bool, pair.toX.eval (MState.init (qs.ket x)) [b] =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x) ∧
      (∀ r : Record, r.length ≠ 1 → pair.toX.eval (MState.init (qs.ket x)) r = 0) := by
  intro p pair
  have clean : ∃ x : qs.Basis, (x = seed ∨ x = flipB 2 seed) ∧ RegEncoding.bit 2 x = false := by
    cases hb : RegEncoding.bit 2 seed with
    | false => exact ⟨seed, Or.inl rfl, hb⟩
    | true => exact ⟨flipB 2 seed, Or.inr rfl, by simp [hb]⟩
  obtain ⟨x, hseed, hx⟩ := clean
  let op := NOp.and 0 1 2 true true
  have ho : sf_Cl op := by simp [op, sf_Cl]
  have hp : p.Pure := pure_cons (o := op) True.intro pure_nil
  have hc : ∀ o ∈ p, sf_Cl o := by
    intro o hm
    have he : o = op := List.mem_singleton.mp hm
    rw [he]
    exact ho
  have run : Runs qs p x (sf_stepB op x) := by
    change Runs qs [op] x (sf_stepB op x)
    constructor
    · rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
        sf_coh_ket_op op ho]
    · exact ⟨True.intro, True.intro⟩
    · exact ⟨⟨ho.1, ho.2.1, ho.2.2, CleanClosure.ket x hx⟩, True.intro⟩
  obtain ⟨count, hok, good, bad⟩ := run.measured_round_trip hp hc
  have one : p.numMeas + (NProg.adj p).numMeas = 1 := rfl
  rw [one] at count good bad
  refine ⟨x, sf_stepB op x, hseed, hx, by simp [p], hp, hc, run, count, hok, ?_, bad⟩
  intro b
  simpa only [pow_one] using good [b] rfl

end Shor.VE2.Native.EncodeY
