import ForShor.Extensions.VE2.HeapAdder

open Shor Shor.W1

namespace Shor.VE2.Native.HeapFullAdder

variable (a b c s t : ℕ)
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem cleanTarget (hd : [a, b, c, s, t].Nodup) (x : qs.Basis)
    (ht : RegEncoding.bit t x = false) :
    Forward.CohOK (program a b c s t) (qs.ket x) := by
  let pre : NProg := [.cx a s, .cx b s, .cx c s, .cx c a, .cx c b]
  let rest : NProg := [.and a b t true true, .cx c t, .cx c b, .cx c a]
  have hpre : ∀ o ∈ pre, sf_Cl o := by
    intro o ho
    exact (HeapFullAdder.classical a b c s t hd).1 o (List.mem_append_left rest ho)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hab, _, _, hat⟩, ⟨_, _, hbt⟩, ⟨_, hct⟩, hst, _⟩ := hd
  have hfresh : t ∉ pre.flatMap NOp.qubits := by
    simp [pre, NOp.qubits, Ne.symm hat, Ne.symm hbt, Ne.symm hct, Ne.symm hst]
  have hz : RegEncoding.bit t (sf_runB pre x) = false := by
    rw [sf_bit_runB, sf_runF_of_not_mem pre _ t hfresh]
    exact ht
  refine (Forward.coh_append (qs := qs) pre rest (qs.ket x)).mpr ⟨?_, ?_⟩
  · simp [pre, Forward.CohOK]
  · rw [sf_coh_ket (qs := qs) pre hpre x]
    exact ⟨⟨hab, hat, hbt, CleanClosure.ket _ hz⟩, trivial, trivial, trivial, trivial⟩

theorem ket (hd : [a, b, c, s, t].Nodup) (x : qs.Basis)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    LowerGateClass.evalL (NProg.coh (program a b c s t)) (qs.ket x) =
      qs.ket (output a b c s t x) ∧
    AndOK (program a b c s t) (qs.ket x) ∧
    Forward.CohOK (program a b c s t) (qs.ket x) := by
  have ha : sf_AndF (program a b c s t) (sf_bits x) := by
    apply sf_AndF_of_noAdj
    intro o ho i j k u v he
    subst o
    simp [program] at ho
  obtain ⟨he, hok⟩ := sf_ket_and (qs := qs) (program a b c s t)
    (HeapFullAdder.classical a b c s t hd).1 x ha
  rw [compute a b c s t hd x hs ht] at he
  exact ⟨he, hok, cleanTarget (qs := qs) a b c s t hd x ht⟩

theorem adjKet (hd : [a, b, c, s, t].Nodup) (x : qs.Basis)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (program a b c s t)))
      (qs.ket (output a b c s t x)) = qs.ket x ∧
    AndOK (NProg.adj (program a b c s t)) (qs.ket (output a b c s t x)) ∧
    Forward.CohOK (NProg.adj (program a b c s t)) (qs.ket (output a b c s t x)) := by
  obtain ⟨ha, hrestore⟩ := uncompute a b c s t hd x hs ht
  obtain ⟨he, hok⟩ := sf_ket_and (qs := qs) (NProg.adj (program a b c s t))
    (HeapFullAdder.classical a b c s t hd).2 (output a b c s t x) ha
  rw [hrestore] at he
  refine ⟨he, hok, ?_⟩
  simp [program, NProg.adj, NOp.adjOp, Forward.CohOK]

variable [MeasureClass qs]

private theorem enabledFresh (p : NProg) (hp : p.Pure) (φ : qs.State)
    (ha : AndOK p φ) (hc : Forward.CohOK p φ) :
    Forward.OK (qs := qs) p (fun r => if r = [] then φ else 0) := by
  refine Forward.of_pure (qs := qs) p hp (k := 0) ?_ ?_ ?_
  · intro r hr
    exact if_neg (fun h => hr (congrArg List.length h))
  · intro r
    by_cases h : r = []
    · rw [if_pos h]; exact ha
    · rw [if_neg h]
      simpa only [zero_smul] using andOK_smul (qs := qs) p 0 ha
  · intro r
    by_cases h : r = []
    · rw [if_pos h]; exact hc
    · rw [if_neg h]; exact Forward.coh_zero (qs := qs) p hc

theorem enabled (hd : [a, b, c, s, t].Nodup) (x : qs.Basis)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    Forward.OK (qs := qs) (program a b c s t)
      (fun r => if r = [] then qs.ket x else 0) ∧
    Forward.OK (qs := qs) (NProg.adj (program a b c s t))
      (fun r => if r = [] then qs.ket (output a b c s t x) else 0) := by
  obtain ⟨_, ha, hc⟩ := ket (qs := qs) a b c s t hd x hs ht
  obtain ⟨_, ha', hc'⟩ := adjKet (qs := qs) a b c s t hd x hs ht
  constructor
  · refine enabledFresh (qs := qs) _ ?_ (qs.ket x) ha hc
    simp [program, NProg.Pure, NOp.Pure]
  · refine enabledFresh (qs := qs) _ ?_ (qs.ket (output a b c s t x)) ha' hc'
    simp [program, NProg.adj, NOp.adjOp, NProg.Pure, NOp.Pure]

/-- Input 101, clean scratch, and a set spectator. Both directions start on fresh records. -/
theorem nonvacuity :
    ∃ x : qs.Basis, ([0, 1, 2, 3, 4] : List ℕ).Nodup ∧
      RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = false ∧
      RegEncoding.bit 2 x = true ∧ RegEncoding.bit 3 x = false ∧
      RegEncoding.bit 4 x = false ∧ RegEncoding.bit 5 x = true ∧
      RegEncoding.bit 3 (output 0 1 2 3 4 x) = false ∧
      RegEncoding.bit 4 (output 0 1 2 3 4 x) = true ∧
      RegEncoding.bit 5 (output 0 1 2 3 4 x) = true ∧
      LowerGateClass.evalL (NProg.coh (program 0 1 2 3 4)) (qs.ket x) =
        qs.ket (output 0 1 2 3 4 x) ∧
      LowerGateClass.evalL (NProg.coh (NProg.adj (program 0 1 2 3 4)))
        (qs.ket (output 0 1 2 3 4 x)) = qs.ket x ∧
      Forward.OK (qs := qs) (program 0 1 2 3 4) (fun r => if r = [] then qs.ket x else 0) ∧
      Forward.OK (qs := qs) (NProg.adj (program 0 1 2 3 4))
        (fun r => if r = [] then qs.ket (output 0 1 2 3 4 x) else 0) := by
  let setBit (i : ℕ) (z : qs.Basis) := RegEncoding.writeNat (qubitReg i) 1 z
  have readSet (i j : ℕ) (z : qs.Basis) :
      RegEncoding.bit j (setBit i z) = if j = i then true else RegEncoding.bit j z :=
    sf_bit_wq i j true z
  let x := setBit 0 (setBit 2 (setBit 5 RegEncoding.zero))
  have hd : ([0, 1, 2, 3, 4] : List ℕ).Nodup := by decide
  have bits : RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = false ∧
      RegEncoding.bit 2 x = true ∧ RegEncoding.bit 3 x = false ∧
      RegEncoding.bit 4 x = false ∧ RegEncoding.bit 5 x = true := by
    simp [x, readSet, RegEncoding.bit_zero]
  obtain ⟨h0, h1, h2, hs, ht, h5⟩ := bits
  refine ⟨x, hd, h0, h1, h2, hs, ht, h5, ?_, ?_, ?_,
    (ket (qs := qs) 0 1 2 3 4 hd x hs ht).1,
    (adjKet (qs := qs) 0 1 2 3 4 hd x hs ht).1,
    enabled (qs := qs) 0 1 2 3 4 hd x hs ht⟩
  all_goals
    simp only [output, sf_bit_wq]
    simp [h0, h1, h2, h5]

end Shor.VE2.Native.HeapFullAdder
