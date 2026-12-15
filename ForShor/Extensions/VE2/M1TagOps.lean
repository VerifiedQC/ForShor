import ForShor.Extensions.VE2.M1Tag

set_option warningAsError true

namespace Shor.VE2.Native.M1
open W1 LowerGateClass GradQFT

variable {η : ℝ} {s : Setup η} {B : ℕ → ℕ} {L : List ℕ}
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

private theorem offId : Compose.SiteOff qs .id L := by
  intro q _ φ
  simp only [evalL_id, implies_true, and_self]

private theorem offSeq {g k : LowGate} (a : Compose.SiteOff qs g L) (b : Compose.SiteOff qs k L) :
    Compose.SiteOff qs (.seq g k) L := by
  intro q h φ
  simp only [evalL_seq]
  exact ⟨fun j => by rw [(b q h _).1, (a q h _).1], by rw [(b q h _).2.1, (a q h _).2.1],
    by rw [(b q h _).2.2, (a q h _).2.2]⟩

private theorem offX {t : ℕ} (ht : t ∉ L) : Compose.SiteOff qs (.X t) L := by
  intro q hq φ
  have ne : t ≠ q := fun e => ht (e.symm ▸ hq)
  apply lf_comm_of_moves
  refine ⟨1, fun _ _ => 1, fun _ b => flipB t b, fun b => ?_, fun _ _ _ => rfl,
    fun _ b v => ?_, fun _ b => bit_flipB_ne ne.symm b⟩
  · rw [evalL_X_flip, Fin.sum_univ_one, one_smul]
  · exact Lookup.xB_writeNat_comm (qubitReg q) v (by simpa [qubitReg, Reg.singleton] using ne) b

private theorem offToffoli {a b t : ℕ} (ha : a ∉ L) (hb : b ∉ L) (ht : t ∉ L) :
    Compose.SiteOff qs (.Toffoli a b t) L := by
  intro q hq φ
  have ne {p : ℕ} (hp : p ∉ L) : p ∉ (qubitReg q).qubits := fun h => hp ((List.mem_singleton.mp h).symm ▸ hq)
  apply lf_comm_of_moves
  refine ⟨1, fun _ _ => 1, fun _ x => toffoliBasis a b t x, fun x => ?_, fun _ _ _ => rfl,
    fun _ x v => ?_, fun _ x => Readout.bit_toffoliBasis_of_ne (show q ≠ t from fun e => ht (e ▸ hq)) x⟩
  · rw [evalL_Toffoli_ket, Fin.sum_univ_one, one_smul]
  · exact Lookup.elemB_writeNat_comm (qubitReg q) v (g := .Toffoli a b t) ⟨ne ha, ne hb, ne ht⟩ x

private theorem offCZ {a b : ℕ} (ha : a ∉ L) (hb : b ∉ L) : Compose.SiteOff qs (czL a b) L := by
  intro q hq
  exact fragOff _ (by unfold czL; repeat first | apply sf_IsoFrag.seq | apply sf_IsoFrag.phase | apply sf_IsoFrag.cnot)
    q (by simp [czL, fragWires]; grind)

private theorem offIf {a : ℕ} (ha : a ∉ L) (v : Bool) : Compose.SiteOff qs (xIf v a) L := by
  cases v
  · exact offX ha
  · exact offId

private def Safe (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] (L : List ℕ) : MLowGateX → Prop
  | .unitary g => Compose.SiteOff qs g L
  | .seq g k => Safe qs L g ∧ Safe qs L k
  | .measureReset t => t ∉ L
  | .ffLow f => ∀ r, Compose.SiteOff qs (f r) L
  | .ffPhase t _ => t ∉ L

private theorem offPhase {t : ℕ} (ht : t ∉ L) (θ : Angle) : Compose.SiteOff qs (.Phase t θ) L := by
  intro q hq
  exact lf_comm_of_moves (moves_phase (show t ≠ q from fun e => ht (e.symm ▸ hq)) θ)

private theorem safeGuard (f : Record → Bool) (g : MLowGateX) (h : Safe qs L g) : Safe qs L (guard f g) := by
  induction g with
  | seq _ _ a b => exact ⟨a h.1, b h.2⟩
  | measureReset => exact h
  | unitary => intro r; dsimp only; split; exact h; exact offId
  | ffLow => intro r; dsimp only; split; exact h r; exact offId
  | ffPhase => intro r; dsimp only; split; exact offPhase h _; exact offId

private theorem safeOp (o : NOp) (h : ∀ q ∈ o.qubits, q ∉ L) : Safe qs L o.toX := by
  induction o with
  | x t => exact offX (h _ List.mem_cons_self)
  | h t =>
    intro q hq
    exact lf_comm_of_moves (moves_H (show t ≠ q from fun e => h t List.mem_cons_self (e.symm ▸ hq)))
  | cx c t =>
    intro q hq
    exact lf_comm_of_moves (moves_cnot (show c ≠ q from fun e => h c (by simp [NOp.qubits]) (e.symm ▸ hq))
      (show t ≠ q from fun e => h t (by simp [NOp.qubits]) (e.symm ▸ hq)))
  | cz a b => exact offCZ (h a List.mem_cons_self) (h b (by simp [NOp.qubits]))
  | rot q _ _ => exact offPhase (h q List.mem_cons_self) _
  | and a b t v w =>
    have ha := h a (by simp [NOp.qubits])
    have hb := h b (by simp [NOp.qubits])
    exact offSeq (offIf ha v) (offSeq (offIf hb w) (offSeq
      (offToffoli ha hb (h t (by simp [NOp.qubits]))) (offSeq (offIf hb w) (offIf ha v))))
  | andAdj a b t v w =>
    have ha := h a (by simp [NOp.qubits])
    have hb := h b (by simp [NOp.qubits])
    have ht := h t (by simp [NOp.qubits])
    refine ⟨fun q hq => lf_comm_of_moves (moves_H (show t ≠ q from fun e => ht (e.symm ▸ hq))), ht, ?_⟩
    intro r; dsimp only; split
    · exact offSeq (offIf ha v) (offSeq (offIf hb w) (offSeq (offCZ ha hb) (offSeq (offIf hb w) (offIf ha v))))
    · exact offId
  | meas q => exact h q List.mem_cons_self
  | ffz f a b =>
    intro r; dsimp only; split
    · exact offCZ (h a List.mem_cons_self) (h b (by simp [NOp.qubits]))
    · exact offId
  | ffrot _ q _ _ => intro r; dsimp only; split; exact offPhase (h q List.mem_cons_self) _; exact offId
  | When f o ih => exact safeGuard f _ (ih h)

private theorem safeTags (m : Mask s B) (g : MLowGateX) (hg : Safe qs (protectedBits s) g)
    {u v : MState qs} (h : Tags s B u v) : Tags s B (g.eval u) (g.eval v) := by
  induction g generalizing u v with
  | seq _ _ a b => exact b hg.2 (a hg.1 h)
  | unitary => exact fun r => (h r).off m hg
  | ffLow => exact fun r => (h r).off m (hg r)
  | ffPhase => exact fun r => (h r).off m (offPhase hg _)
  | measureReset t =>
    have ht : t ∉ protectedBits s := hg
    have hb : t ∉ s.bank.qubits := fun hm => ht (by simp [protectedBits, hm])
    intro r
    simp only [MLowGateX.eval]
    split
    · exact ⟨.zero, (QSemantics.eval_zero _ _).symm⟩
    · unfold measureResetBranchL
      split
      · exact ((h _).project m hb _).off m (offX ht)
      · exact (h _).project m hb _

theorem Tags.prog {u v : MState qs} (h : Tags s B u v) (m : Mask s B) (p : NProg)
    (hp : Within (· ∉ protectedBits s) p) : Tags s B (p.toX.eval u) (p.toX.eval v) := by
  induction p generalizing u v with
  | nil => exact fun r => (h r).off m offId
  | cons o p ih =>
    exact ih (safeTags m _ (safeOp o (hp _ List.mem_cons_self)) h) (fun a ha => hp a (List.mem_cons_of_mem _ ha))

end Shor.VE2.Native.M1

#print axioms Shor.VE2.Native.M1.Tags.prog
