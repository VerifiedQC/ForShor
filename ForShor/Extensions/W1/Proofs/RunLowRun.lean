/-
Provenance (W1 round 8, by hand). The run statement for the LOWERED W1 circuit (T6 composed into the run).
-/
import ForShor.Extensions.W1.Proofs.RunLow

/-!
# One run of the lowered W1 circuit

* `lowOf ws hws j`: window `j`'s lowered gate `Wlow` (T6's lowered window: ForShor's compiler over the ancilla-free
  lowerer `ofPolicyShaved B.P`, the PTPs as `PTP.ptpU`); `w1Low ws hws` the lowered W1 semiclassical circuit
  (`MLowGate`) on the pools, every other Gate part lowered by the same lowerer.
* `w1_lowered_law_eq`: its record law is the Gate-level `scLaw` of `w1_run_CF_sharp`, from a start ket whose
  scratch, data reserve after the carry and work reserve are zero (`ResClean`) and which is valid for the chain.
* `w1_run_low`: **one run of the lowered W1 circuit succeeds with probability `≥ κ / log(log₂ N + 1) − M · winErr ε`**
  (premises of `w1_run_CF_sharp`, plus the lowering workspace `hws` of every pool window and `ResClean b1`).
* `w1_run_e_low`: at variant (e)'s shape, `≥ 0.0112`.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0 Shor.W1.Run Shor.W1.Sharp
open Shor.W1.Lowered Shor.W1.Low Shor.W1.RunSharp

namespace Shor.W1.LowRun

variable {η : ℝ} {B : ChainBase η}

/-- The lowering workspace of every window of a list. -/
def AllLowWS (ws : List (Win B)) : Prop := ∀ j (hj : j < ws.length), LowWS (ws.get ⟨j, hj⟩).setup

/-- Window `j`'s lowered gate (T6's `Wlow`). -/
noncomputable def lowOf (ws : List (Win B)) (hws : AllLowWS ws) (j : ℕ) : LowGate :=
  if hj : j < ws.length then Wlow (ws.get ⟨j, hj⟩).setup (hws j hj) else LowGate.id

/-- The lowerer of the non-window parts: the chain's ancilla-free lowerer. -/
abbrev LB (B : ChainBase η) : PhaseProductLowerer := PhaseProductLowerer.ofPolicyShaved B.P

/-- **The lowered W1 semiclassical circuit** on the pools `ws`. -/
noncomputable def w1Low (ws : List (Win B)) (hws : AllLowWS ws) : MLowGate :=
  windowReadoutL (LB B) (addrOf ws) (lowOf ws hws) ws.length

/-- The start ket's lowering workspace is clean: scratch (active and reserve), the data reserve after the carry
and the work reserve are zero. -/
def ResClean {Basis : Type*} [RegEncoding Basis] (B : ChainBase η) (b : Basis) : Prop :=
  FreshZero (exponentScratchCleanReg x0 B.env.scratch (x0_disj _)) b ∧ FreshZero (B.env.data.reserve.drop 1) b ∧
    FreshZero B.env.work.reserve b

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem jb_of_valid [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (w : Win B) {b : qs.Basis} (hv : B.Valid qs [] b) (hc : ResClean B b) : w.setup.Jb b := by
  obtain ⟨⟨⟨-, hdf, -, hwf, -⟩, -, -⟩, -, hanc, -⟩ := hv
  exact ⟨⟨hc, hanc⟩, hanc, w.setup.fresh_of_good hdf hwf⟩

/-- All windows of a chain have the same invariant. -/
theorem jb_congr [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (w w' : Win B) (b : qs.Basis) : w.setup.Jb b ↔ w'.setup.Jb b := Iff.rfl

variable [GateSemanticsFacts qs] [LowerGateClass qs]

theorem pool_frame [MeasureClass qs] (w : Win B) :
    ∀ b b' : qs.Basis, Agree w.A.qubits b b' → (w.setup.Jb b ↔ w.setup.Jb b') := by
  refine w.setup.Jb_frame (fun q hq => ?_)
  obtain ⟨i, rfl⟩ := w.setup.mem_A_get hq
  have hl := w.layout i
  exact ⟨hl.2.2.2.1, hl.2.2.2.2.1, w.A_scratch _ hq,
    fun ha => w.A_anc hq ha⟩

variable [MeasureClass qs]

/-- **The lowered W1 circuit has the Gate-level record law.** -/
theorem w1_lowered_law_eq (ws : List (Win B)) (hws : AllLowWS ws) (w₀ : Win B) (b1 : qs.Basis)
    (hJ : w₀.setup.Jb b1) (o : ℕ) :
    scLawL qs (LB B) (addrOf ws) (lowOf ws hws) ws.length b1 o =
      scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o := by
  refine scLawL_eq (L := LB B) B.P_adm (addrOf ws) (gateOf ws) (lowOf ws hws) (Pr := w₀.setup.Jb) ws.length
    (fun i hi b b' hb => ?_) (fun i hi φ hφ => ?_) b1 hJ o
  · have e : addrOf ws i = (ws.get ⟨i, hi⟩).A := by unfold addrOf; rw [dite_eq_left hi]
    rw [e] at hb
    exact pool_frame (ws.get ⟨i, hi⟩) b b' hb
  · have e1 : lowOf ws hws i = Wlow (ws.get ⟨i, hi⟩).setup (hws i hi) := by unfold lowOf; rw [dite_eq_left hi]
    have e2 : gateOf ws i = (ws.get ⟨i, hi⟩).setup.WG := by unfold gateOf; rw [dite_eq_left hi]
    rw [e1, e2]
    exact (ws.get ⟨i, hi⟩).setup.low_window (hws i hi) hφ

/-- **One run of the lowered W1 circuit succeeds** with probability `≥ κ / log(log₂ N + 1) − M · winErr ε`, for
every free window `ε`. -/
theorem w1_run_low {ε : ℝ} (hε : WinOK ε B.env.data.active B.env.work.active) (wm ws : List (Win B))
    (hws : AllLowWS ws) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hy : regSize B.env.data.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hvalid : B.Valid qs [] b1) (hclean : ResClean B b1) (hpool : ∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0)
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        (scLawL qs (LB B) (addrOf ws) (lowOf ws hws) ws.length b1)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - wm.length * winErr ε B.env.data.active B.env.work.active := by
  have h := w1_run_CF_sharp hε wm ws inst x b0 b1 T hT hlen hwk hreg hslice hdisjws hinit hbasic hy hinput hvalid
    hpool hk hN
  rcases ws with _ | ⟨w₀, ws'⟩
  · have e : scLawL qs (LB B) (addrOf ([] : List (Win B))) (lowOf [] hws) ([] : List (Win B)).length b1 =
        scLaw qs (addrOf ([] : List (Win B))) (gateOf ([] : List (Win B))) ([] : List (Win B)).length b1 := by
      funext o
      exact scLawL_eq (L := LB B) B.P_adm _ _ _ (Pr := fun _ => True) 0 (fun i hi => absurd hi (by omega))
        (fun i hi => absurd hi (by omega)) b1 trivial o
    rw [e]; exact h
  · have e : scLawL qs (LB B) (addrOf (w₀ :: ws')) (lowOf (w₀ :: ws') hws) (w₀ :: ws').length b1 =
        scLaw qs (addrOf (w₀ :: ws')) (gateOf (w₀ :: ws')) (w₀ :: ws').length b1 :=
      funext (w1_lowered_law_eq (w₀ :: ws') hws w₀ b1 (jb_of_valid w₀ hvalid hclean))
    rw [e]; exact h

/-- **The lowered W1 circuit at variant (e)'s shape** (pad 58, 157 windows, `N` of 2048 bits, `ε = 2⁻²¹`):
success `≥ 0.0112`. -/
theorem w1_run_e_low (wm ws : List (Win B)) (hws : AllLowWS ws) (inst : ShorOrderFindingInstance) (x : ExtReg)
    (b0 b1 : qs.Basis) (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (hpad : regSize B.env.work.active = regSize B.env.data.active + 58) (hM : wm.length = 157)
    (h2048 : Nat.log2 inst.N = 2047)
    (hlen : ws.length = wm.length)
    (hwk : ∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k)
    (hreg : regSize x.active = windowOffset (addrOf wm) wm.length)
    (hslice : ∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t))
    (hdisjws : ∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits)
    (hinit : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1)
    (hbasic : BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active))
    (hy : regSize B.env.data.active = Nat.log2 (2 * inst.N))
    (hinput : IdealOrderFindingInput qs x B.env.data b0)
    (hvalid : B.Valid qs [] b1) (hclean : ResClean B b1) (hpool : ∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0)
    (hk : W1ConstsMSB inst.a wm) (hN : inst.N = B.env.N) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        (scLawL qs (LB B) (addrOf ws) (lowOf ws hws) ws.length b1)
      ≥ 112 / 10000 := by
  have h := w1_run_low (winOK_e hpad) wm ws hws inst x b0 b1 T hT hlen hwk hreg hslice hdisjws hinit hbasic hy
    hinput hvalid hclean hpool hk hN
  rw [winErr_e hpad, hM, h2048] at h
  exact le_trans e_bound_numeric h

end Shor.W1.LowRun

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.LowRun.w1_run_e_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.LowRun.w1_run_e_low
