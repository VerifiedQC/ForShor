import ForShor.Extensions.VE2.PulsePrefix
import ForShor.Extensions.VE2.LoweredWinStatic

/-! The comparison ancillas of the destination window are spectators of the entire
preceding measured pulse execution. No statement about an ideal catalyst is used. -/
set_option warningAsError true

namespace Shor.VE2.Native.IFLookup

open W1 RunLayout Words Forward Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i t : ℕ} {b : qs.Basis}

/-- Locality certificate for an inactive wire. The middle-component footprint is
supplied by the same `middle_within` used for the bank retag transport. -/
structure Away (R : RunLayout) (t : ℕ) where
  wires : List ℕ
  outside : t ∉ wires
  bank : t ∉ R.bank.qubits
  pool : t ∉ R.pool.qubits
  hp : t ∉ R.hp.qubits
  work : t ∉ R.work.qubits
  cat : t ∉ R.cat.qubits
  uses : ∀ j, (∀ l, l = R.workQ ∨ l = R.dcQ → Within (· ∈ wires) (R.qftP l)) ∧
    Within (· ∈ wires) R.u3P ∧ Within (· ∈ wires) (R.u4P j)

private def Still (t : ℕ) (ψ : MState qs) : Prop := ∀ x, ZeroAt t (ψ x)

private theorem hadamards (l : List ℕ) (ht : t ∉ l) {ψ : MState qs} (hz : Still t ψ) :
    Still t ((NProg.toX (l.map NOp.h)).eval ψ) := by
  apply keep_prog hz
  intro o ho
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
  exact fun hx => ht ((List.mem_singleton.mp hx).symm ▸ hq)

private theorem pre (a : Away R t) (j : ℕ) {ψ : MState qs} (hz : Still t ψ) :
    Still t ((R.window j).pre.toX.eval ψ) := by
  apply hadamards _ _ hz
  intro ht
  rcases List.mem_append.mp ht with hx | hx
  · exact a.pool (List.mem_of_mem_take hx)
  · exact a.work hx

private theorem ports (h : R.PulseLink S) (hj : i < R.sched.length) (a : Away R t) :
    let c := R.sched.getD i 0
    (∀ o ∈ R.lookupP i c, t ∉ o.qubits) ∧ (∀ o ∈ R.eraseP i c, t ∉ o.qubits) := by
  let c := R.sched.getD i 0
  let anc := R.hp.take (c - R.k - 1)
  have w := h.link.window i hj
  have st := h.staticAt hj
  have hp : t ∉ R.hp.qubits := fun e => a.hp e
  have sizes : (R.Ahi c).width = anc.width + 1 ∧ 1 ≤ anc.width := h.lookup_widths hj
  obtain ⟨hh, ha⟩ := sizes
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by
    unfold c; rw [w.bank, w.lo, w.word, (S i).bank_width]
  have hl := (support_lookupN (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) (by omega) hh ha hb).1
  have hw : (R.A c).width = (S i).w.A.width := congrArg Reg.width w.addr
  have he := (support_eraseN (R.A c) R.bank (R.eOh c) (R.eAnc c) (R.B i) (R.oErase i)
    (by rw [hw]; exact st.eA2) (by rw [hw]; exact st.eoh) (by rw [hw]; exact st.eanc)).1
  constructor
  · intro o ho ht
    have x := hl (mem_support.mpr ⟨o, ho, ht⟩)
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at x
    rcases x with ((x | x) | x) | x
    · exact a.pool (List.mem_of_mem_take (List.mem_of_mem_drop x))
    · exact a.pool (List.mem_of_mem_take (List.mem_of_mem_take x))
    · exact a.bank x
    · exact hp (List.mem_of_mem_take x)
  · intro o ho ht
    have x := he (mem_support.mpr ⟨o, ho, ht⟩)
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at x
    rcases x with (x | x) | (x | x)
    · exact a.pool (List.mem_of_mem_take x)
    · exact a.bank x
    · exact hp (List.mem_of_mem_take x)
    · exact hp (List.mem_of_mem_drop (List.mem_of_mem_take x))

variable [GateSemanticsFacts qs]

private theorem readout (a : Away R t) (c n : ℕ) (hc : c ≤ R.pool.width)
    {ψ : MState qs} (hz : Still t ψ) : Still t ((replay (R.readoutP c n)).eval ψ) := by
  have one (o : NOp) (ho : o ∈ R.readoutP c n) {φ : MState qs} (hf : Still t φ) :
      Still t ((replayOp o).eval φ) := by
    obtain ⟨j,hj,ho'⟩ := List.mem_flatMap.mp ho
    have hj' := List.mem_range.mp hj
    let q := Lookup.qAt (R.A c) (c - 1 - j)
    have hm : q ∈ R.pool.qubits := List.mem_of_mem_take (Lookup.qAt_mem (R.A c)
      (by rw [A, width_take, min_eq_left hc]; omega))
    have ne : q ≠ t := fun e => a.pool (e ▸ hm)
    rcases List.mem_append.mp ho' with hg | hg
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hg
      intro x
      simp only [replayOp, MLowGateX.eval]
      split
      · exact word_keep ne _ (hf x)
      · rw [LowerGateClass.evalL_id]; exact hf x
    · simp at hg
      rcases hg with rfl | rfl
      · exact keep_one hf (.h q) (by simp [NOp.qubits, Ne.symm ne])
      · exact keep_one hf (.meas q) (by simp [NOp.qubits, Ne.symm ne])
  have all (p : NProg) (hs : p ⊆ R.readoutP c n) (φ : MState qs) (hf : Still t φ) :
      Still t ((replay p).eval φ) := by
    induction p generalizing φ with
    | nil => simpa only [replay, List.foldr_nil, MLowGateX.eval, LowerGateClass.evalL_id] using hf
    | cons o p ih =>
      exact ih (fun _ h => hs (List.mem_cons_of_mem _ h)) _ (one o (hs List.mem_cons_self) hf)
  exact all _ (List.Subset.refl _) _ hz

private theorem advance (h : R.PulseLink S) (hi : i < R.sched.length) (d : R.PhaseInputs S qs i)
    (a : Away R t) {ψ : MState qs} (hz : Still t ψ) : Still t ((R.window i).pulseX.eval ψ) := by
  obtain ⟨lk, er⟩ := ports h hi a
  obtain ⟨qft, u3, u4⟩ := a.uses i
  have step {p : NProg} (hp : Within (· ∈ a.wires) p) {φ : MState qs} (hf : Still t φ) :
      Still t (p.toX.eval φ) := keep_prog hf p fun o ho ht => a.outside (hp o ho t ht)
  have site {g : LowGate} (hg : g ∈ [R.site1 i, R.site2 i, R.site5 i]) {φ : MState qs} (hf : Still t φ) :
      Still t ((MLowGateX.unitary g).eval φ) := fun x => d.preserves hg (hf x)
  have w := qft R.workQ (.inl rfl)
  have c := qft R.dcQ (.inr rfl)
  have z1 := site (g := R.site1 i) (by simp) (keep_prog (pre a i hz) _ lk)
  have z4 := site (g := R.site2 i) (by simp) (step c (step (within_adj w) z1))
  have z7 := step u4 (step u3 (step (within_adj c) z4))
  have z10 := site (g := R.site5 i) (by simp) (step w z7)
  have z11 := keep_prog z10 _ er
  have id_keep {φ : MState qs} (hφ : Still t φ) : Still t ((MLowGateX.unitary LowGate.id).eval φ) := by
    intro x
    change ZeroAt t (LowerGateClass.evalL LowGate.id (φ x))
    rw [LowerGateClass.evalL_id]
    exact hφ x
  have hw : t ∉ R.work.qubits := a.work
  have bound : R.sched.getD i 0 ≤ R.pool.width := (h.width hi).2.trans_eq h.fixed.pool.symm
  exact readout a (R.sched.getD i 0) (R.offset i) bound
    (hadamards _ hw (id_keep z11))

private theorem prepared (a : Away R t) (hz : RegEncoding.bit t b = false) :
    Still t (Forward.Pulse.init R (qs := qs) b) := by
  intro x
  change ZeroAt t (LowerGateClass.evalL (substitutePrep R.run.prep) (MState.init (qs.ket b) x))
  rw [native_assignment]
  have aux (n : ℕ) (hn : n ≤ R.cat.width) :
      ZeroAt t (LowerGateClass.evalL (actualPrefix R.cat n) (MState.init (qs.ket b) x)) := by
    induction n with
    | zero =>
      rw [show actualPrefix R.cat 0 = LowGate.id from rfl, LowerGateClass.evalL_id]
      cases x
      · exact CleanClosure.ket _ hz
      · exact CleanClosure.zero
    | succ n ih =>
      have ne : Lookup.qAt R.cat n ≠ t := by
        intro he
        have hm : t ∈ R.cat.qubits := he ▸ Lookup.qAt_mem _ hn
        exact a.cat hm
      rw [prefix_succ, stepWord, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq]
      exact word_keep ne _ (h_keep ne (ih (by omega)))
  exact aux _ le_rfl

/-- Full synthesized prefix and current prelude, for any wire satisfying the locality certificate. -/
theorem spectator_prefix_on (h : R.PulseLink S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (a : Away R t)
    (hz : RegEncoding.bit t b = false) :
    ∀ x, ZeroAt t ((R.window i).pre.toX.eval (prefixState R (Forward.Pulse.init R (qs := qs) b) i) x) := by
  have walk (j : ℕ) (hj : j ≤ i) : Still t (prefixState R (Forward.Pulse.init R (qs := qs) b) j) := by
    induction j with
    | zero => exact prepared a hz
    | succ j ih =>
      have hj' := lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans hi.le)
      rw [prefixState, List.range_succ, List.map_append, List.foldl_append]
      exact advance h hj' (phases j hj') a (ih (by omega))
  exact pre a i (walk i le_rfl)

theorem spectator_prefix (h : R.Linked S) (hi : i < R.sched.length)
    (phases : ∀ j < R.sched.length, R.PhaseInputs S qs j) (a : Away R t)
    (hz : RegEncoding.bit t b = false) :
    ∀ x, ZeroAt t ((R.window i).pre.toX.eval (prefixState R (Forward.Pulse.init R (qs := qs) b) i) x) :=
  spectator_prefix_on h.pulseLink hi phases a hz

end Shor.VE2.Native.IFLookup

#print axioms Shor.VE2.Native.IFLookup.spectator_prefix
