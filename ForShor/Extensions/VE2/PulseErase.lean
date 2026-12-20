import ForShor.Extensions.VE2.PulseState
import ForShor.Extensions.VE2.NativeErase

/-! Only the scratch consequence of Q1b is needed. The measured bank is
reset even on arbitrary input, and the resolved tail is diagonal on clean
one-hot and unary helpers. No address/junk invariant is needed. -/

open Shor Shor.W1 Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout} {Ψ : MState qs}

theorem measure_all (l : List ℕ) (Ψ : MState qs) : Z l ((NProg.toX (l.map NOp.meas)).eval Ψ) := by
  induction l generalizing Ψ with
  | nil => intro _ h; contradiction
  | cons q l ih =>
    intro t ht
    by_cases hm : t ∈ l
    · exact ih _ t hm
    have e : t = q := (List.mem_cons.mp ht).resolve_right hm
    subst t
    have hz : Clean ∅ Ψ := by simp [Clean]
    have h := advance_clean hz (.meas q) q (by simp [advance,resets])
    apply keep_prog h (l.map NOp.meas)
    intro o ho
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho
    simp [NOp.qubits]; exact fun he => hm (he.symm ▸ hx)

theorem erase_keep_width [GateSemanticsFacts qs] (h : R.Shape) (i c : ℕ) (hc : 9 ≤ c ∧ c ≤ 27)
    (hl : Len (R.oErase i) Ψ) (hz : Z (idle R) Ψ) : Z (ready R) ((R.eraseP i c).toX.eval Ψ) := by
  let o := R.oErase i
  let k := 2^(c/2+1)-2
  let A := R.A c
  let oh := R.hp.take k
  let anc := (R.hp.drop k).take (c-c/2-1)
  let tail := EraseProof.sf_tail A R.bank oh anc (R.B i) o
  let head := R.bank.qubits.map NOp.h ++ R.bank.qubits.map NOp.meas
  let Φ := (NProg.toX head).eval Ψ
  have he : R.eraseP i c = head ++ tail := EraseProof.sf_N1_eraseN ..
  have hlen : Len (o + R.bank.width) Φ := by
    have hw : NProg.numMeas head = R.bank.width := by
      simp [head,NProg.numMeas,Function.comp_def,NOp.numMeas,Reg.width,List.map_const']
    rw [← hw]; exact len_prog hl _
  have hz' : Z (ready R) Φ := by
    intro t ht
    rcases List.mem_append.mp ht with a | b
    · apply keep_prog (hz t a) head
      intro u hu
      have notin := (bank_off h).symm a
      rcases List.mem_append.mp hu with hm | hm <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm <;>
        simp [NOp.qubits] <;> exact fun e => notin (e.symm ▸ hq)
    · unfold Φ head
      rw [eval_append]
      exact measure_all _ _ _ b
  have hw : A.width = c := by unfold A RunLayout.A; rw [width_take,h.pool,min_eq_left (by omega)]
  have hp := h.hp
  have hk : k ≤ 16382 := by
    have bound : 2 ^ (c/2+1) ≤ (16384 : ℕ) :=
      Nat.pow_le_pow_right (by decide) (show c/2+1 ≤ 14 by omega)
    unfold k
    omega
  have hout : oh.qubits.Disjoint anc.qubits := by
    have nd := R.hp.nodup
    have ds : (R.hp.qubits.take k).Disjoint (R.hp.qubits.drop k) :=
      List.disjoint_of_nodup_append (by rw [List.take_append_drop]; exact nd)
    exact fun _ x y => ds x (List.mem_of_mem_take y)
  have action (r : Record) (x : qs.Basis) (hx : ∀ t ∈ ready R, RegEncoding.bit t x = false) :
      AndOK (EraseProof.sf_resolve r tail) (qs.ket x) ∧
      LowerGateClass.evalL (NProg.coh (EraseProof.sf_resolve r tail)) (qs.ket x) =
        dotSign (slotBlock o R.bank.width r) (R.B i (RegEncoding.toNat A x)) • qs.ket x := by
    have hhp : ∀ q ∈ R.hp.qubits, RegEncoding.bit q x = false := fun q hq =>
      hx q (List.mem_append_left _ (List.mem_cons_of_mem _ hq))
    refine EraseProof.sf_N9_core A R.bank oh anc (R.B i) o r (by omega) ?_ ?_
      (fun _ a => (partitions h).2.2.2.2.2.2 (List.mem_of_mem_take a))
      (fun _ a b => offHP h (R.A_iface c a) (List.mem_of_mem_take b))
      (fun _ a b => offHP h (R.A_iface c a) (List.mem_of_mem_drop (List.mem_of_mem_take b)))
      (fun _ a b => offHP h (R.bank_iface a) (List.mem_of_mem_take b))
      (fun _ a b => offHP h (R.bank_iface a) (List.mem_of_mem_drop (List.mem_of_mem_take b))) hout x
      ((sf_toNat_eq_zero_iff _ _).mpr (fun _ ht => hhp _ (List.mem_of_mem_take ht)))
      ((sf_toNat_eq_zero_iff _ _).mpr (fun _ ht => hhp _ (List.mem_of_mem_drop (List.mem_of_mem_take ht))))
    · unfold oh; rw [width_take]
      rw [hw,min_eq_left (by omega)]
    · unfold anc; rw [width_take,width_drop,hw]; omega
  have ha (r : Record) : AndOK (EraseProof.sf_resolve r tail) (Φ r) :=
    andOK_of_cc _ (fun _ h => (action r _ h).1)
      (andOK_zero_of _ (action r RegEncoding.zero (fun _ _ => RegEncoding.bit_zero _)).1) (hz'.span r)
  obtain ⟨ea,eb⟩ := EraseProof.pureAndFF tail _ (EraseProof.sf_tail_pureFF A R.bank oh anc (R.B i) o) Φ hlen
    (fun r _ => EraseProof.sf_andOKAt_resolve _ _ _ (ha r))
  rw [he,eval_append]
  apply branch (k := o + R.bank.width) (n := tail.numMeas) eb
  intro r z hr hy t ht
  rw [ea _ _ hr hy, EraseProof.sf_cohAt_resolve]
  refine CleanClosure.smul _ (cc_map_of_ket _ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _)
    (fun x hx => ?_) (hz'.span r))
  rw [(action r x hx).2]
  exact .smul _ (.ket _ (hx _ ht))

theorem erase_keep [GateSemanticsFacts qs] (h : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26)
    (hl : Len (R.oErase i) Ψ) (hz : Z (idle R) Ψ) : Z (ready R) ((R.eraseP i c).toX.eval Ψ) :=
  erase_keep_width h i c (by omega) hl hz

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.erase_keep
