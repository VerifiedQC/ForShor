/-
Provenance (VE-2, D1 completion; by hand). ForShor's `MSemantics` conservation proofs (`eval_support`,
`hasSum_recordProb_eval`, `eval_init_hasSum`) and `Lowerer/Readout/Lowering.lean` (`lowerM`, `lowerM_eval`)
re-proved for `MGateX`, plus the aux-slot elimination.
-/
import ForShor.Extensions.VE2.MGateX

/-!
# `MGateX`: conservation, lowering, aux-slot elimination

* `MGateX.numMeas`, `eval_support`, `eval_init_support`: as ForShor's.
* `MGateX.Isom P`: every `ffLow f` in `P` is norm-preserving at every record. The per-gate lemmas are
  `isom_phase` (`LowGate.Phase`, from ForShor's `norm_evalL_phase`) and `isom_lowC` (classical `Gate`
  corrections). `LowerGateClass` has no general isometry axiom for `LowGate`, so this is a hypothesis.
* `hasSum_recordProb_eval`, `eval_init_hasSum`: conservation of probability under `Isom`; `measureReset` reuses
  ForShor's `MGate.hasSum_recordProb_measureReset` verbatim (the clauses are the same).
* `MWorkspaceOKX`, `lowerMX`, `MWorkspaceCleanStateX`, `lowerMX_eval`: ForShor's lowering, `ffLow` copied.
* **Aux-slot elimination.** `ins k z r = r.take k ++ z ++ r.drop k` inserts a block `z` of `ℓ` aux outcomes at
  record position `k`. `Emb k ℓ c Ψ Φ`: every branch of `Ψ` is `c z • Φ r` at `ins k z r`, and `Ψ` vanishes off
  those records. `Obliv k ℓ C C'`: `C` reads the record only through `C'`'s view with the block removed (its
  `ffLow`s factor through the removal; its `ffPhase`s read only slots `< k`).
  - `emb_of_block`: an aux block whose branches are `c z • W(ψ r)` gives `Emb` against the unitary `W`.
  - `Obliv.emb`: an oblivious continuation keeps `Emb`.
  - `lawSel_eq_of_emb`: under `Emb` with `Σ_z |c z|² = 1`, the readout law of `Ψ` (any selector `sel` that
    ignores the block) is the readout law of `Φ`. This is how ForShor's and W1's readout laws apply with
    erase/U4 measurements interleaved: the measured program's law is the law of the coherent program.
-/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

/-! ## Conservation -/

def MGateX.numMeas : MGateX → ℕ
  | .unitary _ => 0
  | .seq a b => a.numMeas + b.numMeas
  | .measureReset _ => 1
  | .ffPhase _ _ => 0
  | .ffLow _ => 0

section Conservation

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

theorem eval_support (P : MGateX) {ψ : MState qs} {k : ℕ} (h : ∀ r : Record, r.length ≠ k → ψ r = 0) :
    ∀ r : Record, r.length ≠ k + P.numMeas → P.eval ψ r = 0 := by
  induction P generalizing ψ k with
  | unitary g =>
    intro r hr
    simp only [MGateX.numMeas, Nat.add_zero] at hr
    rw [eval_unitary, h r hr, MGate.gate_eval_zero_state]
  | ffPhase q j =>
    intro r hr
    simp only [MGateX.numMeas, Nat.add_zero] at hr
    show LowerGateClass.evalL _ (ψ r) = 0
    rw [h r hr, MGate.lowGate_evalL_zero_state]
  | ffLow f =>
    intro r hr
    simp only [MGateX.numMeas, Nat.add_zero] at hr
    rw [eval_ffLow, h r hr, MGate.lowGate_evalL_zero_state]
  | seq a b iha ihb =>
    intro r hr
    rw [eval_seq]
    exact ihb (iha h) r (by simpa [MGateX.numMeas, Nat.add_assoc] using hr)
  | measureReset q =>
    intro r hr
    have e : (MGateX.measureReset q).eval ψ = (MGate.measureReset q).eval ψ := rfl
    rw [e]
    exact MGate.eval_support (MGate.measureReset q) h r (by simpa [MGateX.numMeas, MGate.numMeas] using hr)

theorem eval_init_support (P : MGateX) (ψ₀ : qs.State) (r : Record) (h : r.length ≠ P.numMeas) :
    P.eval (MState.init ψ₀) r = 0 := by
  refine eval_support P (k := 0) ?_ r (by simpa using h)
  intro r' hr'
  have : r' ≠ [] := fun h' => hr' (by simp [h'])
  simp [MState.init, this]

end Conservation

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] in
/-- Every `ffLow` of the program preserves norms, at every record. -/
def MGateX.Isom : MGateX → Prop
  | .seq a b => MGateX.Isom a ∧ MGateX.Isom b
  | .ffLow f => ∀ (r : Record) (ψ : qs.State), ‖LowerGateClass.evalL (f r) ψ‖ = ‖ψ‖
  | _ => True

section Isom

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem isom_phase [LowerGateClass qs] (q : ℕ) (θ : Record → Angle) :
    MGateX.Isom qs (.ffLow fun r => LowGate.Phase q (θ r)) := fun _ ψ => norm_evalL_phase q _ ψ

theorem isom_lowC [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] {L : PhaseProductLowerer}
    (hL : L.policy.Admissible) (G : Record → Gate) (hc : ∀ r, Classical (G r)) :
    MGateX.Isom qs (.ffLow fun r => lowC L (G r) (hc r)) := fun r ψ => by
  rw [evalL_lowC hL, norm_eval_gate]

end Isom

section HasSum

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-- **Conservation of probability** for `MGateX`, under `Isom`. -/
theorem hasSum_recordProb_eval (P : MGateX) (hP : P.Isom qs) {ψ : MState qs} {s : ℝ}
    (h : HasSum (recordProb ψ) s) : HasSum (recordProb (P.eval ψ)) s := by
  induction P generalizing ψ s with
  | unitary g =>
    have : recordProb ((MGateX.unitary g).eval ψ) = recordProb ψ := by
      funext r; simp only [recordProb, eval_unitary, norm_eval_gate]
    rwa [this]
  | ffPhase q j =>
    have : recordProb ((MGateX.ffPhase q j).eval ψ) = recordProb ψ := by
      funext r
      show ‖LowerGateClass.evalL _ (ψ r)‖ ^ 2 = ‖ψ r‖ ^ 2
      rw [norm_evalL_phase]
    rwa [this]
  | ffLow f =>
    have : recordProb ((MGateX.ffLow f).eval ψ) = recordProb ψ := by
      funext r; simp only [recordProb, eval_ffLow, hP r (ψ r)]
    rwa [this]
  | seq a b iha ihb => exact ihb hP.2 (iha hP.1 h)
  | measureReset q => exact MGate.hasSum_recordProb_measureReset q h

theorem eval_init_hasSum (P : MGateX) (hP : P.Isom qs) (ψ₀ : qs.State) :
    HasSum (fun r => recordProb (P.eval (MState.init ψ₀)) r) (‖ψ₀‖ ^ 2) :=
  hasSum_recordProb_eval P hP (MGate.hasSum_recordProb_init ψ₀)

end HasSum

/-! ## Lowering (ForShor's `lowerM`, with `ffLow` copied) -/

section Lowering

def MWorkspaceOKX (L : PhaseProductLowerer) : MGateX → Prop
  | .unitary g => L.GateWorkspaceOK g
  | .seq a b => MWorkspaceOKX L a ∧ MWorkspaceOKX L b
  | .measureReset _ => True
  | .ffPhase _ _ => True
  | .ffLow _ => True

def lowerMX (L : PhaseProductLowerer) : (g : MGateX) → MWorkspaceOKX L g → MLowGateX
  | .unitary g, h => .unitary (L.lowerGate g h)
  | .seq a b, h => .seq (lowerMX L a h.1) (lowerMX L b h.2)
  | .measureReset q, _ => .measureReset q
  | .ffPhase q j, _ => .ffPhase q j
  | .ffLow f, _ => .ffLow f

variable {qs : QSemantics} [RegEncoding qs.Basis]

noncomputable def MWorkspaceCleanStateX (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (L : PhaseProductLowerer) :
    (g : MGateX) → MWorkspaceOKX L g → MState qs → Prop
  | .unitary u, h, ψ => ∀ r, L.GateWorkspaceCleanState qs u h (ψ r)
  | .seq a b, h, ψ =>
      MWorkspaceCleanStateX qs L a h.1 ψ ∧ MWorkspaceCleanStateX qs L b h.2 ((lowerMX L a h.1).eval ψ)
  | .measureReset _, _, _ => True
  | .ffPhase _ _, _, _ => True
  | .ffLow _, _, _ => True

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **The lowering of `MGateX` is correct** on branching states clean for it. -/
theorem lowerMX_eval {L : PhaseProductLowerer} (hP : L.policy.Admissible) :
    ∀ (G : MGateX) (hws : MWorkspaceOKX L G) (ψ : MState qs),
      MWorkspaceCleanStateX qs L G hws ψ → (lowerMX L G hws).eval ψ = G.eval ψ := by
  intro G
  induction G with
  | unitary u =>
      intro h ψ hc
      funext r
      exact PhaseProductLowerer.lowerGate_correct qs L hP u h (ψ r) (hc r)
  | seq a b iha ihb =>
      intro h ψ hc
      show (lowerMX L b h.2).eval ((lowerMX L a h.1).eval ψ) = b.eval (a.eval ψ)
      rw [ihb h.2 _ hc.2, iha h.1 ψ hc.1]
  | measureReset q =>
      intro _ ψ _
      funext r
      show (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast))
        = (if h : r = [] then 0 else measureResetBranch q (r.getLast h) (ψ r.dropLast))
      split
      · rfl
      · exact PhaseProductLowerer.measureResetBranchL_eq hP _ _ _
  | ffPhase q j => intro _ _ _; rfl
  | ffLow f => intro _ _ _; rfl

end Lowering

/-! ## Aux-slot elimination -/

section Aux

/-- Insert the block `z` at record position `k`. -/
def ins (k : ℕ) (z r : Record) : Record := r.take k ++ z ++ r.drop k

theorem length_ins (k : ℕ) (z r : Record) : (ins k z r).length = r.length + z.length := by
  unfold ins
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem ins_of_length {k : ℕ} {r : Record} (h : r.length = k) (z : Record) : ins k z r = r ++ z := by
  unfold ins
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]

theorem ins_append {k : ℕ} {r : Record} (h : k ≤ r.length) (z : Record) (b : Bool) :
    ins k z (r ++ [b]) = ins k z r ++ [b] := by
  unfold ins
  rw [List.take_append_of_le_length h, List.drop_append_of_le_length h]
  simp

theorem getD_ins {k : ℕ} {r : Record} (h : k ≤ r.length) (z : Record) {i : ℕ} (hi : i < k) (d : Bool) :
    (ins k z r).getD i d = r.getD i d := by
  unfold ins
  have hl : (r.take k).length = k := List.length_take_of_le h
  rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt hi]

theorem ins_inj {k ℓ : ℕ} {z₁ z₂ r₁ r₂ : Record} (hz₁ : z₁.length = ℓ) (hz₂ : z₂.length = ℓ)
    (h₁ : k ≤ r₁.length) (h₂ : k ≤ r₂.length) (h : ins k z₁ r₁ = ins k z₂ r₂) : z₁ = z₂ ∧ r₁ = r₂ := by
  unfold ins at h
  have l₁ : (r₁.take k).length = k := List.length_take_of_le h₁
  have l₂ : (r₂.take k).length = k := List.length_take_of_le h₂
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨ht, hd⟩ := List.append_inj h (by rw [l₁, l₂])
  obtain ⟨hz, hd'⟩ := List.append_inj hd (by rw [hz₁, hz₂])
  refine ⟨hz, ?_⟩
  rw [← List.take_append_drop k r₁, ← List.take_append_drop k r₂, ht, hd']

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-- `Ψ` is `Φ` with an aux block of `ℓ` outcomes, of amplitude `c z`, inserted at record position `k`. -/
structure Emb (k ℓ : ℕ) (c : Record → ℂ) (Ψ Φ : MState qs) : Prop where
  hin : ∀ r z, z.length = ℓ → k ≤ r.length → Ψ (ins k z r) = c z • Φ r
  hout : ∀ x, (∀ r z, z.length = ℓ → k ≤ r.length → x ≠ ins k z r) → Ψ x = 0
  hshort : ∀ r, r.length < k → Φ r = 0

/-- `C` reads the record only through `C'`'s view of it with the aux block at `[k, k + ℓ)` removed. -/
inductive Obliv (k ℓ : ℕ) : MGateX → MGateX → Prop
  | unitary (g : Gate) : Obliv k ℓ (.unitary g) (.unitary g)
  | seq {a a' b b' : MGateX} : Obliv k ℓ a a' → Obliv k ℓ b b' → Obliv k ℓ (.seq a b) (.seq a' b')
  | measureReset (q : ℕ) : Obliv k ℓ (.measureReset q) (.measureReset q)
  | ffPhase (q j : ℕ) (hj : j ≤ k) : Obliv k ℓ (.ffPhase q j) (.ffPhase q j)
  | ffLow {f f' : Record → LowGate}
      (hf : ∀ r z, z.length = ℓ → k ≤ r.length → f (ins k z r) = f' r) : Obliv k ℓ (.ffLow f) (.ffLow f')

theorem measureResetBranch_smul {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (b : Bool) (a : ℂ) (φ : qs.State) :
    measureResetBranch q b (a • φ) = a • measureResetBranch q b φ := by
  unfold measureResetBranch
  split_ifs
  · rw [map_smul, QSemantics.eval_smul]
  · rw [map_smul]

theorem measureResetBranch_zero (q : ℕ) (b : Bool) : measureResetBranch (qs := qs) q b 0 = 0 := by
  have := measureResetBranch_smul (qs := qs) q b 0 0
  rwa [zero_smul, zero_smul] at this

theorem ffAngle_ins {k : ℕ} {r : Record} (h : k ≤ r.length) (z : Record) {j : ℕ} (hj : j ≤ k) :
    ffAngle j (ins k z r) = ffAngle j r := by
  unfold ffAngle
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_ins h z (by rw [Finset.mem_range] at hi; omega)]

/-- **An oblivious continuation keeps the embedding.** -/
theorem Obliv.emb {k ℓ : ℕ} {C C' : MGateX} (hC : Obliv k ℓ C C') :
    ∀ {c : Record → ℂ} {Ψ Φ : MState qs}, Emb k ℓ c Ψ Φ → Emb k ℓ c (C.eval Ψ) (C'.eval Φ) := by
  induction hC with
  | unitary g =>
    intro c Ψ Φ h
    refine ⟨fun r z hz hr => ?_, fun x hx => ?_, fun r hr => ?_⟩
    · rw [eval_unitary, eval_unitary, h.hin r z hz hr, QSemantics.eval_smul]
    · rw [eval_unitary, h.hout x hx, MGate.gate_eval_zero_state]
    · rw [eval_unitary, h.hshort r hr, MGate.gate_eval_zero_state]
  | seq _ _ iha ihb => intro c Ψ Φ h; exact ihb (iha h)
  | ffPhase q j hj =>
    intro c Ψ Φ h
    refine ⟨fun r z hz hr => ?_, fun x hx => ?_, fun r hr => ?_⟩
    · show LowerGateClass.evalL _ (Ψ (ins k z r)) = c z • LowerGateClass.evalL _ (Φ r)
      rw [h.hin r z hz hr, ffAngle_ins hr z hj, LowerGateClass.evalL_smul]
    · show LowerGateClass.evalL _ (Ψ x) = 0
      rw [h.hout x hx, MGate.lowGate_evalL_zero_state]
    · show LowerGateClass.evalL _ (Φ r) = 0
      rw [h.hshort r hr, MGate.lowGate_evalL_zero_state]
  | ffLow hf =>
    intro c Ψ Φ h
    refine ⟨fun r z hz hr => ?_, fun x hx => ?_, fun r hr => ?_⟩
    · rw [eval_ffLow, eval_ffLow, h.hin r z hz hr, hf r z hz hr, LowerGateClass.evalL_smul]
    · rw [eval_ffLow, h.hout x hx, MGate.lowGate_evalL_zero_state]
    · rw [eval_ffLow, h.hshort r hr, MGate.lowGate_evalL_zero_state]
  | measureReset q =>
    intro c Ψ Φ h
    have eΨ : ∀ x, (MGateX.measureReset q).eval Ψ x =
        if hx : x = [] then 0 else measureResetBranch q (x.getLast hx) (Ψ x.dropLast) := fun _ => rfl
    have eΦ : ∀ x, (MGateX.measureReset q).eval Φ x =
        if hx : x = [] then 0 else measureResetBranch q (x.getLast hx) (Φ x.dropLast) := fun _ => rfl
    -- a record one shorter than every inserted record is not inserted
    have hnotin : ∀ y : Record, y.length < k + ℓ → Ψ y = 0 := fun y hy =>
      h.hout y fun r z hz hr he => by
        have := congrArg List.length he
        rw [length_ins] at this
        omega
    refine ⟨fun r z hz hr => ?_, fun x hx => ?_, fun r hr => ?_⟩
    · rcases List.eq_nil_or_concat r with rfl | ⟨r₀, b, rfl⟩
      · -- `k = 0`, `r = []`
        have hk : k = 0 := by simpa using hr
        subst hk
        rw [eΦ, dite_eq_left rfl, smul_zero, eΨ]
        split_ifs with hx
        · rfl
        · rw [hnotin _ (by
            rw [List.length_dropLast, length_ins]
            have : (ins 0 z []).length ≠ 0 := fun h0 => hx (List.eq_nil_of_length_eq_zero h0)
            rw [length_ins] at this
            simp only [List.length_nil] at this ⊢
            omega), measureResetBranch_zero]
      · rw [List.concat_eq_append] at hr ⊢
        by_cases hk : k ≤ r₀.length
        · rw [ins_append hk, eΨ, eΦ, dite_eq_right (by simp), dite_eq_right (by simp)]
          simp only [List.dropLast_concat, List.getLast_concat]
          rw [h.hin r₀ z hz hk, measureResetBranch_smul]
        · -- `r = r₀ ++ [b]` of length exactly `k`
          have hlen : (r₀ ++ [b]).length = k := by simp at hr ⊢; omega
          rw [eΦ, dite_eq_right (by simp)]
          simp only [List.dropLast_concat]
          rw [h.hshort r₀ (by omega), measureResetBranch_zero, smul_zero, eΨ]
          split_ifs with hx
          · rfl
          · rw [hnotin _ (by
              rw [List.length_dropLast, length_ins, hlen]
              have : (ins k z (r₀ ++ [b])).length = k + ℓ := by rw [length_ins, hlen, hz]
              omega), measureResetBranch_zero]
    · rw [eΨ]
      split_ifs with hx0
      · rfl
      · obtain ⟨y, b, rfl⟩ : ∃ y b, x = y ++ [b] := by
          rcases List.eq_nil_or_concat x with h0 | ⟨y, b, h1⟩
          · exact absurd h0 hx0
          · exact ⟨y, b, by rw [h1, List.concat_eq_append]⟩
        simp only [List.dropLast_concat]
        rw [h.hout y (fun r z hz hr he => hx (r ++ [b]) z hz (by simp; omega) (by
          rw [ins_append hr, he])), measureResetBranch_zero]
    · rw [eΦ]
      split_ifs with hx0
      · rfl
      · rw [h.hshort _ (by rw [List.length_dropLast]; omega), measureResetBranch_zero]

/-- **The embedding from an aux block.** If, from `ψ` (records of length `k`), the block's branch at `r ++ z`
is `c z • W(ψ r)` and its output lives on records of length `k + ℓ`, then it embeds the unitary `W` run. -/
theorem emb_of_block {k ℓ : ℕ} {c : Record → ℂ} {ψ Ψ : MState qs} (W : Gate)
    (hψ : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hΨ : ∀ x : Record, x.length ≠ k + ℓ → Ψ x = 0)
    (hblk : ∀ r z : Record, r.length = k → z.length = ℓ → Ψ (r ++ z) = c z • qs.eval W (ψ r)) :
    Emb k ℓ c Ψ ((MGateX.unitary W).eval ψ) := by
  refine ⟨fun r z hz hr => ?_, fun x hx => ?_, fun r hr => ?_⟩
  · by_cases hk : r.length = k
    · rw [ins_of_length hk, hblk r z hk hz, eval_unitary]
    · rw [eval_unitary, hψ r hk, MGate.gate_eval_zero_state, smul_zero]
      exact hΨ _ (by rw [length_ins, hz]; omega)
  · refine hΨ x fun hl => hx (x.take k) (x.drop k) (by simp; omega) (by simp; omega) ?_
    rw [ins_of_length (by simp; omega)]
    exact (List.take_append_drop k x).symm
  · rw [eval_unitary, hψ r (by omega), MGate.gate_eval_zero_state]

/-- The readout law of a branching state under a record selector. -/
noncomputable def lawSel (sel : Record → ℕ) (Ψ : MState qs) (o : ℕ) : ℝ :=
  ∑' x : Record, if sel x = o then recordProb Ψ x else 0

/-- **Aux-slot elimination (law).** If `Ψ` embeds `Φ` with an aux block of total weight `Σ_z |c z|² = 1`, and the
selector ignores the block, the readout laws agree. -/
theorem lawSel_eq_of_emb {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs]
    {k ℓ : ℕ} {c : Record → ℂ} {Ψ Φ : MState qs} (h : Emb k ℓ c Ψ Φ)
    (hc : ∑ z : Fin ℓ → Bool, ‖c (List.ofFn z)‖ ^ 2 = 1) (hΦ : Summable (recordProb Φ))
    (sel sel' : Record → ℕ) (hsel : ∀ r z, z.length = ℓ → k ≤ r.length → sel (ins k z r) = sel' r) (o : ℕ) :
    lawSel sel Ψ o = lawSel sel' Φ o := by
  classical
  set a : (Fin ℓ → Bool) → ℝ := fun z => ‖c (List.ofFn z)‖ ^ 2
  set g : Record → ℝ := fun r => if sel' r = o then recordProb Φ r else 0
  have hrp : ∀ r, 0 ≤ recordProb Φ r := fun r => by unfold recordProb; positivity
  have hg : Summable g := hΦ.of_nonneg_of_le (fun r => by
      simp only [g]; split_ifs
      · exact hrp r
      · exact le_rfl) (fun r => by
      simp only [g]; split_ifs
      · exact le_rfl
      · exact hrp r)
  have hprod : (∑' z, a z) * (∑' r, g r) = ∑' p : (Fin ℓ → Bool) × Record, a p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm (Summable.of_finite (f := fun z => ‖a z‖)) hg.norm
  have ha : ∑' z, a z = 1 := by rw [tsum_fintype]; exact hc
  rw [ha, one_mul] at hprod
  unfold lawSel
  change ∑' x, (if sel x = o then recordProb Ψ x else 0) = ∑' r, g r
  rw [hprod]
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => ins k (List.ofFn p.1.1) p.1.2) ?_ ?_ ?_
  · rintro ⟨⟨z₁, r₁⟩, h₁⟩ ⟨⟨z₂, r₂⟩, h₂⟩ he
    have hr₁ : k ≤ r₁.length := by
      by_contra hn
      apply h₁
      simp only [g, h.hshort r₁ (by omega), recordProb, norm_zero]
      simp
    have hr₂ : k ≤ r₂.length := by
      by_contra hn
      apply h₂
      simp only [g, h.hshort r₂ (by omega), recordProb, norm_zero]
      simp
    obtain ⟨hz, hr⟩ := ins_inj (List.length_ofFn) (List.length_ofFn) hr₁ hr₂ he
    have := List.ofFn_injective hz
    simp_all
  · intro x hx
    have hΨx : Ψ x ≠ 0 := by
      intro h0
      apply hx
      simp [recordProb, h0]
    by_contra hnot
    apply hΨx
    refine h.hout x fun r z hz hr he => hnot ?_
    obtain ⟨zf, rfl⟩ : ∃ zf : Fin ℓ → Bool, List.ofFn zf = z :=
      ⟨fun i => z.get ⟨i, by omega⟩, by apply List.ext_get <;> simp [hz]⟩
    refine ⟨⟨(zf, r), ?_⟩, he.symm⟩
    intro h0
    apply hx
    rw [he]
    have h0' : a zf * g r = 0 := h0
    simp only [hsel r _ hz hr, recordProb, h.hin r _ hz hr, norm_smul, mul_pow]
    rcases mul_eq_zero.1 h0' with h1 | h1
    · simp only [a] at h1
      split_ifs <;> simp [h1]
    · simp only [g, recordProb] at h1
      split_ifs at h1 ⊢ <;> simp [h1]
  · rintro ⟨⟨z, r⟩, hp⟩
    have hr : k ≤ r.length := by
      by_contra hn
      apply hp
      simp only [g, h.hshort r (by omega), recordProb, norm_zero]
      simp
    simp only [hsel r _ List.length_ofFn hr, recordProb, h.hin r _ List.length_ofFn hr, norm_smul, mul_pow, a, g]
    split_ifs <;> simp

end Aux

end Shor.VE2

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.lawSel_eq_of_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.lawSel_eq_of_emb

/-- info: 'Shor.VE2.Obliv.emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Obliv.emb
