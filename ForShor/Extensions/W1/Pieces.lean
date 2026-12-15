/-
Provenance (W1 task T3, piece frames): the section `Support` (lines 46–252) of
`projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Window.lean` (repository
`extensions/shortdlp_submissions`, file commit 638452f, HEAD 6fb11a4; written against ForShor a4628e5), verbatim,
in the namespace `Shor.W1.Pieces` (was `ShortDLPBridge.Window`).
-/
import ForShor.Extensions.W1.Step

/-!
# W1: the frame of every ForShor piece of one multiplication

Every ForShor gate of Algorithm 1 (`H_reg work`, the two phase products, the QFTs, steps 2, 3, 4 and the five-step
core) has no ideal gate, writes only data with its carry bit, work, scratch and the flag (`Wr`), and reads only
Algorithm 1's qubits and the control (`Own`).
-/

open Shor
open Shor.W1.Frame

namespace Shor.W1.Pieces

/-! ## Write and support sets of the ForShor pieces -/

section Support

variable (data work scratch : ExtReg) (flag : ℕ)

/-- The qubits the ForShor pieces of one multiplication may change: data with its carry bit,
work, scratch, and the flag. -/
def Wr (q : ℕ) : Prop :=
  q ∈ data.active.qubits ∨ q ∈ data.reserve.qubits.take 1 ∨ q ∈ work.active.qubits ∨
    q ∈ scratch.active.qubits ∨ q = flag

/-- The qubits owned by Algorithm 1. -/
def Own (q : ℕ) : Prop :=
  q ∈ data.ownedQubits ∨ q ∈ work.ownedQubits ∨ q ∈ scratch.ownedQubits ∨ q = flag

variable {data work scratch flag}

theorem Wr.own {q : ℕ} (h : Wr data work scratch flag q) : Own data work scratch flag q := by
  unfold Wr at h
  unfold Own ExtReg.ownedQubits
  rcases h with h | h | h | h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inl (List.mem_append_right _ (List.mem_of_mem_take h))
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `H_reg` over a fold. -/
theorem hfold_writes (l : List ℕ) (acc : Gate) (q : ℕ) :
    q ∈ (l.foldl (fun acc q => Gate.H q ;; acc) acc).writes → q ∈ l ∨ q ∈ acc.writes := by
  induction l generalizing acc with
  | nil => exact Or.inr
  | cons p l ih =>
    intro h
    rcases ih _ h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · simp only [Gate.writes, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exact Or.inr h

theorem hfold_reads_eq (l : List ℕ) (acc : Gate) (hacc : acc.reads = []) :
    (l.foldl (fun acc q => Gate.H q ;; acc) acc).reads = [] := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons p l ih => exact ih _ (by simp [Gate.reads, hacc])

theorem hfold_noIdeal (l : List ℕ) (acc : Gate) (hacc : acc.noIdeal = true) :
    (l.foldl (fun acc q => Gate.H q ;; acc) acc).noIdeal = true := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons p l ih => exact ih _ (by simp [Gate.noIdeal, hacc])

theorem H_reg_noIdeal (r : Reg) : (H_reg r).noIdeal = true :=
  hfold_noIdeal _ _ rfl

theorem H_reg_reads (r : Reg) : (H_reg r).reads = [] :=
  hfold_reads_eq _ _ rfl

theorem H_reg_writes (r : Reg) {q : ℕ} (h : q ∈ (H_reg r).writes) : q ∈ r.qubits := by
  rcases hfold_writes _ _ q h with h | h
  · exact h
  · simp [Gate.writes] at h

variable (hws : ModMulCircuitWorkspaceOK data work)

variable (N : ℕ)

theorem own_da {q : ℕ} (h : q ∈ data.active.qubits) : Own data work scratch flag q :=
  Or.inl (List.mem_append_left _ h)
theorem own_dr {q : ℕ} (h : q ∈ data.reserve.qubits) : Own data work scratch flag q :=
  Or.inl (List.mem_append_right _ h)
theorem own_wa {q : ℕ} (h : q ∈ work.active.qubits) : Own data work scratch flag q :=
  Or.inr (Or.inl (List.mem_append_left _ h))
theorem own_wr {q : ℕ} (h : q ∈ work.reserve.qubits) : Own data work scratch flag q :=
  Or.inr (Or.inl (List.mem_append_right _ h))
theorem own_sa {q : ℕ} (h : q ∈ scratch.active.qubits) : Own data work scratch flag q :=
  Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))
theorem own_sr {q : ℕ} (h : q ∈ scratch.reserve.qubits) : Own data work scratch flag q :=
  Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))
theorem own_f : Own data work scratch flag flag := Or.inr (Or.inr (Or.inr rfl))

theorem sign_mem (scratch : ExtReg) (h : 0 < regSize scratch.active) :
    cmpLtNWSignQubit scratch h ∈ scratch.active.qubits := List.get_mem _ _

/-- Split a disjunction of memberships `h` and close `Own _ ∨ _ = ctrl` case by case. -/
local macro "window_own_tac " h:ident : tactic => `(tactic| (
  repeat' (first | (rcases ($h : _ ∨ _) with $h:ident | $h:ident) | fail)
  all_goals (repeat (first
    | replace $h:ident := List.mem_of_mem_take $h
    | replace $h:ident := List.mem_of_mem_drop $h))
  all_goals first
    | exact Or.inl (own_da $h) | exact Or.inl (own_dr $h) | exact Or.inl (own_wa $h)
    | exact Or.inl (own_wr $h) | exact Or.inl (own_sa $h) | exact Or.inl (own_sr $h)
    | exact Or.inr $h | (subst $h; exact Or.inl own_f)
    | (rw [$h:ident]; exact Or.inl (own_sa (sign_mem _ _)))))

/-- Split a disjunction of memberships `h` and close `Wr _`. -/
local macro "window_wr_tac " h:ident : tactic => `(tactic| (
  unfold Wr
  repeat' (first | (rcases ($h : _ ∨ _) with $h:ident | $h:ident) | fail)
  all_goals first
    | exact Or.inl $h | exact Or.inr (Or.inl $h) | exact Or.inr (Or.inr (Or.inl $h))
    | exact Or.inr (Or.inr (Or.inr (Or.inl $h))) | exact Or.inr (Or.inr (Or.inr (Or.inr $h)))))

/-- A ForShor piece of one multiplication: no ideal gate, writes inside `Wr`, touches only
Algorithm 1's qubits and the control. -/
def Piece (data work scratch : ExtReg) (flag ctrl : ℕ) (G : Gate) : Prop :=
  G.noIdeal = true ∧ (∀ q ∈ G.writes, Wr data work scratch flag q) ∧
    ∀ q ∈ G.reads, Own data work scratch flag q ∨ q = ctrl

theorem Piece.seq {ctrl : ℕ} {G G' : Gate} (h : Piece data work scratch flag ctrl G)
    (h' : Piece data work scratch flag ctrl G') : Piece data work scratch flag ctrl (G ;; G') := by
  refine ⟨by simp [Gate.noIdeal, h.1, h'.1], fun q hq => ?_, fun q hq => ?_⟩
  · simp only [Gate.writes, List.mem_append] at hq
    exact hq.elim (h.2.1 q) (h'.2.1 q)
  · simp only [Gate.reads, List.mem_append] at hq
    exact hq.elim (h.2.2 q) (h'.2.2 q)

theorem Piece.adj {ctrl : ℕ} {G : Gate} (h : Piece data work scratch flag ctrl G) :
    Piece data work scratch flag ctrl (Gate.adj G) := h

theorem Piece.support {ctrl : ℕ} {G : Gate} (h : Piece data work scratch flag ctrl G) :
    ∀ q ∈ G.support, Own data work scratch flag q ∨ q = ctrl := by
  intro q hq
  simp only [Gate.support, List.mem_append] at hq
  exact hq.elim (fun hw => Or.inl (h.2.1 q hw).own) (h.2.2 q)

/-- Unfold a piece's write or read list down to register memberships. -/
local macro "window_piece_simp " h:ident : tactic => `(tactic| simp only [step2, step3, step4,
    cmpLtNW, fastConstMulInto, cmpLtNWDifference, IQFT, Gate.PhaseProdUsing,
    Gate.CPhaseProdUsing, Gate.writes, Gate.reads,
    ModMulCircuitWorkspaceOK.step1Workspace, ModMulCircuitWorkspaceOK.step2Workspace,
    ModMulCircuitWorkspaceOK.step5Workspace,
    Gate.PhaseProdWorkspace.ofExtRegs, Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.xExt,
    ExtReg.grow, ExtReg.remainingReserve, Reg.drop, Reg.append, ExtReg.newBits, Reg.take,
    ExtReg.withReserve_active, ExtReg.withReserve_reserve, List.mem_append, List.not_mem_nil,
    false_or, or_false, List.mem_cons] at $h:ident)

theorem piece_H (ctrl : ℕ) : Piece data work scratch flag ctrl (H_reg work.active) :=
  ⟨H_reg_noIdeal _, fun _ hq => Or.inr (Or.inr (Or.inl (H_reg_writes _ hq))),
    fun q hq => by rw [H_reg_reads] at hq; simp at hq⟩

theorem piece_IQFT1 (ctrl : ℕ) : Piece data work scratch flag ctrl (IQFT hws.step1Workspace.zExt) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · window_piece_simp hq
    window_wr_tac hq
  · simp [IQFT, Gate.reads] at hq

theorem piece_IQFT5 (ctrl : ℕ) : Piece data work scratch flag ctrl (IQFT hws.step5Workspace.zExt) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · window_piece_simp hq
    window_wr_tac hq
  · simp [IQFT, Gate.reads] at hq

theorem piece_CPPU1 (ctrl : ℕ) (phi : Angle) :
    Piece data work scratch flag ctrl
      (Gate.CPhaseProdUsing ctrl phi data.active work.active hws.step1Workspace) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · simp [Gate.CPhaseProdUsing, Gate.writes] at hq
  · window_piece_simp hq
    window_own_tac hq

theorem piece_CPPU5 (ctrl : ℕ) (phi : Angle) :
    Piece data work scratch flag ctrl
      (Gate.CPhaseProdUsing ctrl phi (data.grow 1).active work.active hws.step5Workspace) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · simp [Gate.CPhaseProdUsing, Gate.writes] at hq
  · window_piece_simp hq
    window_own_tac hq

theorem piece_step2 (ctrl : ℕ) : Piece data work scratch flag ctrl (step2 N data work hws) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · window_piece_simp hq
    window_wr_tac hq
  · window_piece_simp hq
    window_own_tac hq

theorem piece_step3 (ctrl : ℕ) : Piece data work scratch flag ctrl (step3 N (data.grow 1) scratch flag) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · window_piece_simp hq
    window_wr_tac hq
  · window_piece_simp hq
    window_own_tac hq

variable (h4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)

theorem piece_step4 (ctrl : ℕ) :
    Piece data work scratch flag ctrl (step4 N (data.grow 1) work scratch flag h4) := by
  refine ⟨rfl, fun q hq => ?_, fun q hq => ?_⟩
  · window_piece_simp hq
    window_wr_tac hq
  · window_piece_simp hq
    simp only [h4.mul_xReserve_eq, h4.mul_zReserve_eq] at hq
    window_own_tac hq


/-- The five-step core of ForShor is a piece. -/
theorem piece_core (c ctrl : ℕ) :
    Piece data work scratch flag ctrl
      (CmodMulInPlaceCore c N ctrl data work scratch flag hws h4) :=
  ((piece_H ctrl).seq ((piece_CPPU1 hws ctrl _).seq (piece_IQFT1 hws ctrl))).seq
    ((piece_step2 hws N ctrl).seq ((piece_step3 N ctrl).seq ((piece_step4 N h4 ctrl).seq
      ((piece_H ctrl).seq ((piece_CPPU5 hws ctrl _).seq (piece_IQFT5 hws ctrl))).adj)))

end Support

end Shor.W1.Pieces
