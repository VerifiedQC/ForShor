import ForShor.Extensions.VE2.Windowed.Suffix

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

private theorem live_write_cat {τ : ℚ} {w wz A : ℕ} {H : Wired.Heap}
    {b : Model.qs.Basis} {x z : ℕ → Bool} (hr : Realized τ wz A H)
    (hb : Live w wz H x z b) (k : ℕ) :
    Live w wz H x z (RegEncoding.writeNat (cat w H) k b) := by
  obtain ⟨width, port, _⟩ := cat_ports w A H
  have outside (q : ℕ) (hq : q < catStart w H ∨ catStart w H + 33 ≤ q) :
      RegEncoding.bit q (RegEncoding.writeNat (cat w H) k b) = RegEncoding.bit q b := by
    apply RegEncoding.bit_writeNat_out (cat w H) k b q
    intro mem
    obtain ⟨i, hi, eq⟩ := (W1.Lookup.mem_iff_qAt (cat w H)).mp mem
    rw [width] at hi
    rw [port i hi] at eq
    omega
  have hn := hr.mono
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (outside (xWire w H i) (by unfold xWire catStart; omega)).trans (hb.control i hi)
  · intro j hj
    exact (outside (zWire wz j) (by unfold zWire catStart; omega)).trans (hb.source j hj)
  · intro q lo hi
    exact (outside q (by unfold catStart; omega)).trans (hb.clean q lo hi)
  · intro d hd
    exact (outside (catStart w H + 33 + d) (by omega)).trans (hb.scratch d hd)

private theorem trip_suffixes {Q U : NProg} (cl : ∀ o ∈ Q, sf_Cl o)
    {t : Model.qs.Basis} (run : EncodeY.Runs Model.qs (Q ++ U) t t) :
    EncodeY.Runs Model.qs (NProg.adj Q) (sf_runB Q t) t ∧
    EncodeY.Runs Model.qs U (sf_runB Q t) t := by
  have ket := sf_coh_ket (qs := Model.qs) Q cl t
  have ha := (sf_andOK_append Q U (Model.qs.ket t)).mp run.adjoints
  have hf := (Forward.coh_append Q U (Model.qs.ket t)).mp run.computes
  have undo := run.ket
  rw [ket] at ha hf
  rw [sf_coh_append, ket] at undo
  have forward : EncodeY.Runs Model.qs Q t (sf_runB Q t) := ⟨ket, ha.1, hf.1⟩
  exact ⟨EncodeY.inverse_runs Model.qs cl forward, ⟨undo, ha.2, hf.2⟩⟩

-- Both suffixes act on the same weighted sum of turnaround kets.
private theorem suffix_sum (p : NProg) (R : Reg) (width : R.width = 33)
    (b : Model.qs.Basis) (m : ℕ → Model.qs.Basis) (κ : ℂ)
    (runs : ∀ k, EncodeY.Runs Model.qs p (m k) (RegEncoding.writeNat R k b)) :
    let η := ∑ k ∈ Finset.range (2 ^ 33), (κ * Grad.sf_c 33 33 k) • Model.qs.ket (m k)
    AndOK p η ∧ Forward.CohOK p η ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh η =
        κ • Grad.gradState (qs := Model.qs) R b := by
  intro η
  rw [grad_sum R width b, Finset.smul_sum]
  simp_rw [smul_smul]
  refine Fused60.catalyst_linear p (2 ^ 33) (by positivity)
    (fun k => (κ * Grad.sf_c 33 33 k) • Model.qs.ket (m k))
    (fun k => (κ * Grad.sf_c 33 33 k) • Model.qs.ket (RegEncoding.writeNat R k b)) ?_
  intro k _
  have h := runs k
  refine ⟨andOK_smul p (κ * Grad.sf_c 33 33 k) h.adjoints,
    Forward.coh_smul p (κ * Grad.sf_c 33 33 k) h.computes, ?_⟩
  rw [LowerGateClass.evalL_smul, h.ket]

theorem measured_erase (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap) (Q G U : NProg)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : Realized τ wz A H)
    (splitProg : H.prog = Q ++ G) (hp : U.Pure)
    (trip : ∀ (t : Model.qs.Basis) (x z : ℕ → Bool), Live w wz H x z t →
      EncodeY.Runs Model.qs (Q ++ U) t t) :
    MeasuredOn τ w wz A H (eraseProgram w A H G U) := by
  intro b x z hb target φ
  let P := H.prog ++ body w A H ++ NProg.adj G
  have decomp : program w A H = P ++ NProg.adj Q := by
    simp only [program, P, splitProg, adj_append, List.append_assoc]
  have measured := (measured_realized τ w wz A H hw hA hr).2.2.2
  have result := measured b x z hb [] 1
  have old : (program w A H).Pure ∧ AndOK (program w A H) φ ∧
      Forward.CohOK (program w A H) φ ∧
      LowerGateClass.evalL (qs := Model.qs) (program w A H).coh φ =
        Grad.kick 33 target • φ :=
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩
  rw [decomp] at old
  have pureP : NProg.Pure P := fun o ho => old.1 o (List.mem_append.mpr (Or.inl ho))
  have cl : ∀ o ∈ Q, sf_Cl o := by
    intro o ho
    apply hr.cl o
    rw [splitProg]
    exact List.mem_append.mpr (Or.inl ho)
  let m := fun k : ℕ => sf_runB Q (RegEncoding.writeNat (cat w H) k b)
  have both (k : ℕ) := trip_suffixes cl (trip _ x z (live_write_cat hr hb k))
  have width := (cat_ports w A H).1
  have rev := suffix_sum (NProg.adj Q) (cat w H) width b m (Grad.kick 33 target)
    (fun k => (both k).1)
  have undo := suffix_sum U (cat w H) width b m (Grad.kick 33 target)
    (fun k => (both k).2)
  exact measured_replace_suffix P (NProg.adj Q) U φ _ (Grad.kick 33 target • φ)
    old.2.1 old.2.2.1 old.2.2.2 rev.2.2 (pure_append pureP hp)
    undo.1 undo.2.1 undo.2.2

#print axioms measured_erase

end
end Shor.VE2.Native.GeneralLeaf
