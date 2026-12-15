import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Parts

/-!
# The J5 kick certificate: nodes proved by hand (lane K, after P-AF16r run 1)

* N9d `sf_N9_printed_site`: a printed macro site (`fullBoardAF 1` of a `PhaseProdUsing` / `CPhaseProdUsing`
  occurrence, lowered by `ofPolicyShaved P`) is the lowering of its strip op stream.
-/

namespace Shor
namespace AF
namespace SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer

/-- N9d. -/
theorem sf_N9_printed_site (P : ShorLoweringPolicy) (_hP : P.Admissible) (ctrl : Option ℕ) (phi : Angle)
    (x z : Reg) (G : Gate) (hG : macroArgs? G = some (ctrl, phi, x, z))
    (hws : (ofPolicyShaved P).GateWorkspaceOK G) :
    sf_printed P G hws = lowerOps (ofPolicyShaved P) (stripOps 1 ctrl phi x z false false) := by
  cases G with
  | seq U V =>
    have hn : AF.macroSite? (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V) =
        some (sf_stripSite ctrl phi x z) := by
      have := sf_macroSite_eq (AF.stripUsingGate 1) (AF.cStripUsingGate 1) (Gate.seq U V)
      rw [hG] at this
      simpa [sf_stripSite] using this
    have e : AF.fullBoardAF 1 (Gate.seq U V) = sf_stripSite ctrl phi x z := by
      simp [AF.fullBoardAF, AF.unextendBy, hn]
    have h' := AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 _ hws
    unfold sf_printed
    rw [PhaseProductLowerer.lowerGate_congr _ e h' (by rw [← e]; exact h')]
    cases ctrl with
    | none => exact sf_lowerGate_opsGate _ _ _
    | some c => exact sf_lowerGate_opsGate _ _ _
  | _ => simp [macroArgs?] at hG

end SF16
end AF
end Shor
