import ApproxQFT.Model.Bridge
import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Implementation.Lowerer.QFT

namespace ArithmeticAQFT

open Shor

/-- Exactly the two pools selected by the lowerer, in allocation order. -/
def exactReserve (L : PhaseProductLowerer) (r : ExtReg) : List ℕ :=
  (L.qftXWork r).qubits ++ (L.qftZWork r).qubits

theorem exactReserve_disjoint (L : PhaseProductLowerer) (r : ExtReg)
    (h : L.QFTReserveOK r) : r.active.qubits.Disjoint (exactReserve L r) :=
  List.disjoint_append_right.mpr
    ⟨h.explicitWorkspace.data_x_disjoint, h.explicitWorkspace.data_z_disjoint⟩

theorem read_zero_iff (bits : List ℕ) (b : Model.ModelBasis) :
    Model.toNatList bits b = 0 ↔ ∀ q ∈ bits, b q = false := by
  induction bits with
  | nil => simp
  | cons q bits ih => cases h : b q <;> simp [Model.toNatList, Nat.bit, h, ih]

theorem workspaceClean_iff (x z : Reg) (ψ : Model.State) :
    QFTWorkspaceCleanState Model.qs x z ψ ↔
      ψ ∈ cleanReserveCode Model.qs (x.qubits ++ z.qubits) := by
  let S := cleanReserveCode Model.qs (x.qubits ++ z.qubits)
  constructor
  · intro h
    refine CleanClosure.rec (motive := fun v _ => v ∈ S) S.zero_mem ?_
      (fun _ _ ih ih' => S.add_mem ih ih') (fun a {_} _ ih => S.smul_mem a ih) h
    intro b hclean
    apply Submodule.subset_span
    refine ⟨b, ?_, rfl⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (read_zero_iff x.qubits b).mp hclean.1 _ hq
    · exact (read_zero_iff z.qubits b).mp hclean.2 _ hq
  · intro h
    induction h using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨b, hb, rfl⟩ := hψ
      exact CleanClosure.ket b
        ⟨(read_zero_iff x.qubits b).mpr (fun q hq => hb q (List.mem_append_left _ hq)),
         (read_zero_iff z.qubits b).mpr (fun q hq => hb q (List.mem_append_right _ hq))⟩
    | zero => exact CleanClosure.zero
    | add _ _ _ _ ih ih' => exact CleanClosure.add ih ih'
    | smul a _ _ ih => exact CleanClosure.smul a ih

/-- Any matrix acting only on the data register preserves a disjoint zero-reserve code.
The inverse Fourier matrix is a second instance of this same statement. -/
theorem blockMap_preserves_reserve (r : Reg) (reserve : List ℕ)
    (hd : r.qubits.Disjoint reserve) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    {ψ : Model.State} (hψ : ψ ∈ cleanReserveCode Model.qs reserve) :
    Model.liftMap (Model.blockVec r M) ψ ∈ cleanReserveCode Model.qs reserve := by
  let S := cleanReserveCode Model.qs reserve
  suffices h : S ≤ S.comap (Model.liftMap (Model.blockVec r M)) from h hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  change Model.liftMap _ (Model.ket b) ∈ S
  rw [Model.liftMap_ket, Model.blockVec_eq]
  apply S.sum_mem
  intro y _
  apply S.smul_mem
  apply Submodule.subset_span
  refine ⟨Model.mWriteNat r y.val b, ?_, rfl⟩
  intro q hq
  have hout : q ∉ r.qubits := fun hm => hd hm hq
  change Model.mWriteNat r y.val b q = false
  simpa [Model.mWriteNat, hout] using hb q hq

theorem inverseQFT_preserves_reserve (r : ExtReg) (reserve : List ℕ)
    (hd : r.active.qubits.Disjoint reserve) {ψ : Model.State}
    (hψ : ψ ∈ cleanReserveCode Model.qs reserve) :
    evalHighCLM (.adj (.QFT r)) ψ ∈ cleanReserveCode Model.qs reserve :=
  blockMap_preserves_reserve r.active reserve hd (star (Model.qftMatrix r.width)) hψ

end ArithmeticAQFT
