import ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Semantics

/-!
# Balanced phase products: static workspace

The layout/allocation half of `Correctness.lean`, which needs nothing of the Shor correctness chain:
`splitGate_ok` (every block product of a plan that passes `fitsB` gets ForShor's static workspace
predicate: the block registers are owned-disjoint and the existing reserves cover the extension bits
plus `Policy.reserveNeed` at the block width) and so `balance_ok` (`balance` never needs more static
workspace than the source circuit). Split out so that `Lowered.lean`, and with it
`QubitCount.Statement`, can name the pass's lowering without the correctness proofs.
-/

namespace Shor
namespace Balanced

open Gate

/-! ## Static workspace (layout / allocation) -/

/-- ForShor's static predicate for a product of kind `c`. -/
def Ctl.OK (P : ShorLoweringPolicy) : Ctl → ExtReg → ExtReg → Prop
  | .none, x, z => Policy.WorkspaceOK P x z
  | .ctrl q, x, z => Policy.CWorkspaceOK P q x z

theorem Ctl.gateOK {P : ShorLoweringPolicy} {c : Ctl} {φ : Angle} {x z : ExtReg} (h : c.OK P x z) :
    Policy.GateWorkspaceOK P (c.gate φ x z) := by
  cases c <;> exact h

theorem Ctl.OK.disjoint {P : ShorLoweringPolicy} {c : Ctl} {x z : ExtReg} (h : c.OK P x z) :
    ExtReg.OwnedDisjoint x z := by
  cases c with
  | none => exact h.owned_disjoint
  | ctrl q => exact h.owned_disjoint

theorem Ctl.OK.away {P : ShorLoweringPolicy} {c : Ctl} {x z : ExtReg} (h : c.OK P x z) : c.Away x z := by
  cases c with
  | none => trivial
  | ctrl q => exact h.control_disjoint

theorem Ctl.Away.swap {c : Ctl} {x z : ExtReg} (h : c.Away x z) : c.Away z x := by
  cases c with
  | none => trivial
  | ctrl q => exact ⟨h.2, h.1⟩

theorem ownedDisjoint_swap {x z : ExtReg} (h : ExtReg.OwnedDisjoint x z) : ExtReg.OwnedDisjoint z x :=
  List.Disjoint.symm h

/-- One block product's static workspace, from the fit numbers. -/
theorem blockOK {P : ShorLoweringPolicy} {c : Ctl} {x z X : ExtReg} (a d t : ℕ)
    (hX : X.ownedQubits ⊆ x.ownedQubits)
    (hXw : X.width + a = t) (hzw : z.width + d = t)
    (hxa : a + (Policy.reserveNeed P t t).1 ≤ X.capacity)
    (hzd : d + (Policy.reserveNeed P t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    c.OK P (X.grow a) (z.grow d) := by
  have hXa : X.CanGrow a := by unfold ExtReg.CanGrow; omega
  have hzd' : z.CanGrow d := by unfold ExtReg.CanGrow; omega
  have base : Policy.WorkspaceOK P (X.grow a) (z.grow d) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow, Gate.ExtReg.ownedQubits_grow]
      exact ownedDisjoint_mono hd hX (fun _ h => h)
    · rw [ExtReg.width_grow X a hXa, ExtReg.width_grow z d hzd', hXw, hzw,
        ExtReg.capacity_grow X a hXa]
      omega
    · rw [ExtReg.width_grow X a hXa, ExtReg.width_grow z d hzd', hXw, hzw,
        ExtReg.capacity_grow z d hzd']
      omega
  cases c with
  | none => exact base
  | ctrl q =>
      refine ⟨base, ?_, ?_⟩
      · rw [Gate.ExtReg.ownedQubits_grow]; exact fun h => hc.1 (hX h)
      · rw [Gate.ExtReg.ownedQubits_grow]; exact hc.2

theorem lowGate_ok {P : ShorLoweringPolicy} {c : Ctl} {φ : Angle} {x z : ExtReg} {w t : ℕ}
    (hw : w < x.width) (ht : w + 1 ≤ t) (hzt : z.width ≤ t)
    (hx : (t - w) + (Policy.reserveNeed P t t).1 ≤ x.capacity)
    (hz : (t - z.width) + (Policy.reserveNeed P t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    Policy.GateWorkspaceOK P (lowGate c φ x z w t) := by
  refine ⟨trivial, trivial, Ctl.gateOK ?_, trivial, trivial⟩
  exact blockOK (t - w) (t - z.width) t (lowBlock_owned_sub x w)
    (by rw [lowBlock_width x w (by omega)]; omega) (by omega) (by simpa using hx) hz hd hc

theorem topGate_ok {P : ShorLoweringPolicy} {c : Ctl} {φ : Angle} {x z : ExtReg} {t : ℕ}
    (hxt : x.width ≤ t) (hzt : z.width ≤ t)
    (hx : (t - x.width) + (Policy.reserveNeed P t t).1 ≤ x.capacity)
    (hz : (t - z.width) + (Policy.reserveNeed P t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    Policy.GateWorkspaceOK P (topGate c φ x z t) := by
  refine ⟨trivial, trivial, Ctl.gateOK ?_, trivial, trivial⟩
  exact blockOK (t - x.width) (t - z.width) t (fun _ h => h) (by omega) (by omega) hx hz hd hc

/-- **Layout/allocation of the balanced split.** -/
theorem splitGate_ok (P : ShorLoweringPolicy) (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg),
      fitsB P bs t x z = true → ExtReg.OwnedDisjoint x z → c.Away x z →
      Policy.GateWorkspaceOK P (splitGate c φ bs t x z)
  | [], φ, t, x, z, hfit, hd, hc => by
      obtain ⟨h1, h2, h3, h4⟩ := fitsB_nil.mp hfit
      exact topGate_ok h1 h2 h3 h4 hd hc
  | blk :: bs, φ, t, x, z, hfit, hd, hc => by
      obtain ⟨hw, ht, hzt, hx, hz, hrest⟩ := fitsB_cons.mp hfit
      exact ⟨lowGate_ok hw ht hzt hx hz hd hc,
        splitGate_ok P c bs _ t _ z hrest
          (ownedDisjoint_mono hd (highPart_owned_sub x blk.w) (fun _ h => h))
          (ctlAway_mono hc (highPart_owned_sub x blk.w) (fun _ h => h))⟩

theorem siteGate_ok (P : ShorLoweringPolicy) (R : Rule) (c : Ctl) (φ : Angle) (x z : ExtReg)
    (h : c.OK P x z) : Policy.GateWorkspaceOK P (siteGate P R c φ x z) := by
  unfold siteGate
  split_ifs with h1 h2
  · split
    · split_ifs with hf
      · exact splitGate_ok P c _ φ _ x z hf h.disjoint h.away
      · exact Ctl.gateOK h
    · exact Ctl.gateOK h
  · split
    · split_ifs with hf
      · exact splitGate_ok P c _ φ _ z x hf (ownedDisjoint_swap h.disjoint) h.away.swap
      · exact Ctl.gateOK h
    · exact Ctl.gateOK h
  · exact Ctl.gateOK h

/-- `balance` needs no more static workspace than its source. -/
theorem balance_ok (P : ShorLoweringPolicy) (R : Rule) :
    ∀ (G : Gate), Policy.GateWorkspaceOK P G → Policy.GateWorkspaceOK P (balance P R G)
  | .seq U V, h => ⟨balance_ok P R U h.1, balance_ok P R V h.2⟩
  | .adj U, h => balance_ok P R U h
  | .SignedPhaseProd φ x z, h => siteGate_ok P R .none φ x z h
  | .CSignedPhaseProd q φ x z, h => siteGate_ok P R (.ctrl q) φ x z h
  | .id, h | .H _, h | .X _, h | .CNOT _ _, h | .Toffoli _ _ _, h | .QFT _, h
  | .RadixReverse _ _, h | .CmpGeConst _ _ _ _, h | .CSubConst _ _ _ _, h | .ShiftL _ _, h
  | .ShiftR _ _, h | .Negate _, h | .AddScaled _ _ _ _, h | .zeroExtend _ _, h
  | .signExtend _ _, h | .zeroDealloc _ _, h | .signDealloc _ _, h
  | .idealCtrlModMul _ _ _ _, h => h

end Balanced
end Shor
