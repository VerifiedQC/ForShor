import ForShor.Extensions.HRSHybrid.ShaveQftBand

/-!
# Proof of `ShaveQftBandStmt` (by hand)

The exact AF QFT is `scaledCT (policyMiddle L pools) 1`, by `scaledCT_policy_eq_lowerQFTPlan`. Lemma 8
(`approxCTWith_error_on`) bounds the banded transform against it by `ctBound`. Its premises are:
- the register is off the pools;
- `PoolFit` at the exact splits, which is ForShor's QFT condition (`qftWorkspaceOK_iff_ctSplits`);
- `PoolFit` at the retained splits. These are high views of the exact ones, and the AF need is zero.
-/

namespace Hybrid
namespace QftBand

open Shor ArithmeticAQFT

theorem bandedQFT_error : ShaveQftBandStmt := by
  intro L hN hP r h c
  let pl := reservePools L r h
  have hws : L.QFTWorkspaceOK r.active pl.X pl.Z := h.explicitWorkspace
  obtain ⟨hx, hz, hfit⟩ := (qftWorkspaceOK_iff_ctSplits L pl r.active).mp hws
  have hexact : L.lowerQFT r h = scaledCT (policyMiddle L pl) 1 r.active :=
    (scaledCT_policy_eq_lowerQFTPlan L pl r.active hws).symm
  show GateErrorOn (retainedCode pl.code) (approxCTWith (policyMiddle L pl) c r.active) (L.lowerQFT r h)
    (ctBound (regSize r.active) c)
  rw [hexact]
  refine approxCTWith_error_on L hP pl c r.active (List.disjoint_append_right.mpr ⟨hx, hz⟩) ?_ hfit
  intro p hp
  unfold approxSplits at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfit q hq
  have e : ∀ (x : Reg) (t : ℕ), (highReg x t).qubits ⊆ x.qubits := fun _ _ _ hm => List.mem_of_mem_drop hm
  refine ⟨List.disjoint_of_subset_left (e _ _) (List.disjoint_of_subset_right (e _ _) h1),
    List.disjoint_of_subset_left (e _ _) h2, List.disjoint_of_subset_left (e _ _) h3,
    List.disjoint_of_subset_left (e _ _) h4, List.disjoint_of_subset_left (e _ _) h5, ?_, ?_⟩
  · simpa [hN, AF.zeroNeed] using h6
  · simpa [hN, AF.zeroNeed] using h7

end QftBand
end Hybrid
