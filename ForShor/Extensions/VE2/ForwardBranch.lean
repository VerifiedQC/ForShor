import ForShor.Extensions.VE2.ForwardU4
import ForShor.Extensions.VE2.NativeU3Forward

open Shor Shor.W1.Step

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/- Disabled records do not supply inputs to enabled computes. This permits
use of Q1's `guard_step` on a masked input without assuming its additional
skipped-adjoint condition on the real state. This is *only* a safety result. -/
private def AgreeOn (f : Record → Bool) (o : ℕ) (Ψ Φ : MState qs) : Prop :=
  ∀ r : Record, (r.length ≤ o ∨ f r = true) → Ψ r = Φ r

private theorem agree_step {f : Record → Bool} {o : ℕ} (hf : ReadsSlot f o)
    (g : MLowGateX) {Ψ Φ : MState qs} (h : AgreeOn f o Ψ Φ) : AgreeOn f o (g.eval Ψ) (g.eval Φ) := by
  induction g generalizing Ψ Φ with
  | seq _ _ ih ik => exact ik (ih h)
  | measureReset t =>
    intro r hr
    simp only [MLowGateX.eval]
    split
    · rfl
    · rename_i hn
      rw [h r.dropLast ?_]
      by_cases ht : r.dropLast.length ≤ o
      · exact Or.inl ht
      · have hl : o < r.length := by rw [List.length_dropLast] at ht; omega
        right
        rw [← hf _ [r.getLast hn] (by omega), List.dropLast_append_getLast hn]
        exact hr.resolve_left hl.not_ge
  | _ => intro r hr; simp only [MLowGateX.eval, h r hr]

private theorem agree_when {f : Record → Bool} {o : ℕ} (hf : ReadsSlot f o)
    (p : NProg) {Ψ Φ : MState qs} (h : AgreeOn f o Ψ Φ) (hk : OK (NProg.when f p) Φ) :
    OK (NProg.when f p) Ψ := by
  induction p generalizing Ψ Φ with
  | nil => trivial
  | cons op p ih =>
    refine ⟨fun r hr => ?_, ih (agree_step hf (NOp.When f op).toX h) hk.2⟩
    rw [h r (Or.inr hr)]
    exact hk.1 r hr

theorem guarded [GateSemanticsFacts qs] (f : Record → Bool) (o : ℕ) (hf : ReadsSlot f o)
    (p : NProg) (hp : p.Pure) {Ψ : MState qs} (hs : ∀ r : Record, r.length ≠ o+1 → Ψ r = 0)
    (ha : ∀ r, AndOK p (Ψ r)) (hc : ∀ r, CohOK p (Ψ r)) : OK (NProg.when f p) Ψ := by
  let Φ : MState qs := fun r => if f r then Ψ r else 0
  have hag : AgreeOn f o Ψ Φ := by
    intro r hr
    rcases hr with h | h
    · simp [Φ,hs r (by omega)]
    · simp [Φ,h]
  apply agree_when hf p hag
  apply of_guard f o hf p hp (by omega : o < o+1) _ _ _ (coh_zero p (hc []))
  · intro r _ h t _; simp only [Φ,h,Bool.false_eq_true,ite_false]; exact CleanClosure.zero
  · intro r h; simp [Φ,hs r h]
  · intro r _ h; simpa only [Φ,h,ite_true] using ha r
  · intro r _ h; simpa only [Φ,h,ite_true] using hc r

omit [LowerGateClass qs] in
private theorem fixed {t : ℕ} {φ : qs.State} (h : ZeroAt t φ) :
    MeasureClass.measProj (qubitReg t) 0 φ = φ := by
  unfold ZeroAt at h
  induction h with
  | zero => exact map_zero _
  | ket b hb => simp [Readout.measProj_qubitReg_ket, hb]
  | add _ _ h k => rw [map_add,h,k]
  | smul a _ h => rw [map_smul,h]

omit [LowerGateClass qs] in
theorem joint {φ : qs.State} (S : List ℕ) (h : ∀ t ∈ S, ZeroAt t φ) :
    CleanClosure (fun b => ∀ t ∈ S, RegEncoding.bit t b = false) φ := by
  induction S with
  | nil =>
    exact qs.state_induction _ .zero (fun _ _ => CleanClosure.add) (fun a _ => CleanClosure.smul a)
      (fun b => .ket b (by simp)) φ
  | cons q S ih =>
    have ht := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    rw [← fixed (h q List.mem_cons_self)]
    refine cc_map (MeasureClass.measProj (qs := qs) (qubitReg q) 0).toLinearMap (fun b hb => ?_) ht
    change CleanClosure _ (MeasureClass.measProj (qubitReg q) 0 (qs.ket b))
    rw [Readout.measProj_qubitReg_ket]
    cases hq : RegEncoding.bit q b
    · exact .ket _ (by simpa [hq] using hb)
    · exact CleanClosure.zero

theorem cleanU3 (n N : ℕ) (dc H : Reg) (flag : ℕ) (hn : 1 ≤ n) (hdc : dc.width = n+1)
    (hH : H.width = 2*n+1) (hN : N < 2^(n+1)) (hd : (dc.qubits ++ H.qubits ++ [flag]).Nodup)
    {k : ℕ} {Ψ : MState qs} (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (hz : Clean (flag :: H.qubits).toFinset Ψ) : OK (u3N n N dc.qubits flag H.qubits) Ψ := by
  let P := fun x : qs.Basis => RegEncoding.bit flag x = false ∧ RegEncoding.toNat H x = 0
  have hx : ∀ r, CleanClosure P (Ψ r) := by
    intro r
    refine Shor.W1.Step.cc_mono (fun x h => ?_) (joint (flag :: H.qubits) (fun _ h => hz _ (List.mem_toFinset.mpr h) r))
    exact ⟨h _ List.mem_cons_self, (sf_toNat_eq_zero_iff _ _).mpr (fun _ hm => h _ (List.mem_cons_of_mem _ hm))⟩
  have h0 : P RegEncoding.zero := ⟨RegEncoding.bit_zero _, (sf_toNat_eq_zero_iff _ _).mpr (fun _ _ => RegEncoding.bit_zero _)⟩
  have hk := fun x (h : P x) => (sf_NativeU3Ket qs n N dc H flag hn hdc hH hN hd x h.1 h.2).2
  have hf := fun x (h : P x) => coh_u3N n N dc H flag hn hdc hH hd x h.2
  exact of_pure _ (pure_u3N n N dc.qubits flag H.qubits) hs
    (fun r => andOK_of_cc _ hk (andOK_zero_of _ (hk _ h0)) (hx r))
    (fun r => coh_of_cc _ (coh_zero _ (hf _ h0)) hf (hx r))

theorem cleanU4 [GateSemanticsFacts qs] (spec : NativeU4Spec qs) (n m N g : ℕ)
    (dc work acc rp gh : Reg) (f o : ℕ) (hN : N < 2^n) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdc : dc.width = n+1) (hwk : work.width = m) (hwc : u4Wc n m N g = n+g+2)
    (hacc : acc.width = n+g+2) (hrp : rp.width = g+1) (hgh : gh.width = 3*(n+g+2)-1)
    (hd : (dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup)
    (hf : f ∉ dc.qubits ++ work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits)
    (hrows : ∀ r ∈ u4RowPlan n m N g, r.w ≤ u4Wc n m N g)
    {Ψ : MState qs} (hs : ∀ r : Record, r.length ≠ o → Ψ r = 0)
    (hz : Clean (acc.qubits ++ rp.qubits ++ gh.qubits).toFinset Ψ) :
    OK (u4MeasN n m N g dc.qubits work.qubits f acc.qubits rp.qubits gh.qubits o) Ψ := by
  let head : NProg := [.h f,.meas f]
  let Φ := head.toX.eval Ψ
  let start : NProg := [.x f,.h f]
  let body := u4BodyN n m N g dc.qubits work.qubits f acc.qubits rp.qubits gh.qubits
  let S := (acc.qubits ++ rp.qubits ++ gh.qubits).toFinset
  have hout : f ∉ S := by simp [S]; simp at hf; tauto
  have hclean : Clean S (start.toX.eval Φ) := by
    have hh := (sound (head ++ start) (S := S) (by rfl) hz).2
    rw [eval_append] at hh
    simpa [head, start, post, advance, NOp.qubits, resets, Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_notMem hout, Φ] using hh
  have hlen : ∀ r : Record, r.length ≠ o + 1 → Φ r = 0 := by
    intro r hr
    simp only [Φ, head, NProg.toX, NOp.toX, MLowGateX.eval, LowerGateClass.evalL_id]
    split
    · rfl
    · rename_i hne
      have hp : 0 < r.length := List.length_pos_of_ne_nil hne
      rw [hs _ (by rw [List.length_dropLast]; omega), MGate.lowGate_evalL_zero_state, measureResetBranchL_zero]
  let P := fun x : qs.Basis => ∀ t ∈ acc.qubits ++ rp.qubits ++ gh.qubits, RegEncoding.bit t x = false
  have h0 : P RegEncoding.zero := fun _ _ => RegEncoding.bit_zero _
  have back : ∀ x, P x → AndOK body (qs.ket x) := by
    intro x hx
    refine (spec n m N g dc work acc rp gh f hN hn hm hdc hwk hwc hacc hrp hgh hd hf x ?_ ?_ ?_).2
    all_goals rw [sf_toNat_eq_zero_iff]; intro t ht; exact hx t (by simp [ht])
  have pairedBody : Return qs f body := by
    unfold Reg.width at hacc hrp hgh
    exact signed qs n m N g _ _ f _ _ _ hdc hwk (by omega) (by omega) (by omega) (by omega)
      (by omega) acc.nodup hf hrows
  have front := fun x (h : P x) => (pairedBody x (back x h)).1
  have hspan (r : Record) : CleanClosure P (LowerGateClass.evalL start.coh (Φ r)) := by
    have h := joint (acc.qubits ++ rp.qubits ++ gh.qubits) (φ := start.toX.eval Φ r)
      (fun _ h => hclean _ (List.mem_toFinset.mpr h) r)
    simpa only [start, NProg.toX, NProg.coh, MLowGateX.eval, NOp.toX, NOp.coh,
      LowerGateClass.evalL_seq, LowerGateClass.evalL_id] using h
  rw [u4MeasN_eq, append]
  refine ⟨⟨fun _ => trivial, fun _ => trivial, trivial⟩, ?_⟩
  refine guarded _ o (fun r z hr => List.getD_append _ _ _ _ hr) _
    (pure_u4Block _ _ _ _ _ _ _ _ _ _) hlen ?_ ?_
  · intro r
    unfold u4Block
    rw [sf_andOK_append, sf_andOK_append]
    exact ⟨⟨⟨trivial,trivial,trivial⟩, andOK_of_cc _ back (andOK_zero_of _ (back _ h0)) (hspan r)⟩,
      trivial,trivial,trivial⟩
  · intro r
    unfold u4Block
    rw [coh_append, coh_append]
    exact ⟨⟨⟨trivial,trivial,trivial⟩, coh_of_cc _ (coh_zero _ (front _ h0)) front (hspan r)⟩,
      trivial,trivial,trivial⟩

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.cleanU3
#print axioms Shor.VE2.Native.Forward.cleanU4
