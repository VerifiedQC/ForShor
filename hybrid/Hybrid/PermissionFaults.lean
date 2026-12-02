import Hybrid.AuthorityTransport
import PhaseProduct.Physical.MixedTrace

namespace Hybrid.PermissionFaults
open PhaseProduct.Physical

def undelegated : Authority Nat where
  role q := if q = 0 then .dirty else .frame
  origin _ := .callerArbitrary
  locked := ∅
  delegate := ∅

def dirtyChild : PhaseProduct.Physical.Layout Nat := fun q => if q = 0 then .dirty else .frame
def dataChild : PhaseProduct.Physical.Layout Nat := fun q => if q = 0 then .data else .frame

theorem missing_redelegation_rejected :
    ¬ Binding undelegated ({dirty := {0}} : Grant Nat) dirtyChild := by
  intro h
  have hm := (h.dirtyGrant 0 (by simp [dirtyChild])).2
  have hw : 0 ∈ undelegated.workspace := by simp [Authority.workspace,undelegated]
  have hd := hm.2.2 hw
  simpa [undelegated] using hd

theorem loan_role_laundering_rejected :
    ¬ Binding undelegated ({} : Grant Nat) dataChild := by
  intro h
  have hw : 0 ∈ undelegated.workspace := by simp [Authority.workspace,undelegated]
  have hh := h.inherited 0 hw (by simp [dataChild])
  simp [dataChild] at hh

def lockedControl : Authority Nat where
  role q := if q = 0 then .data else .frame
  origin q := if q = 0 then .rootControl else .protected
  locked := ∅
  delegate := ∅

theorem hidden_root_control_loan_rejected :
    ¬ Binding lockedControl ({dirty := {0}} : Grant Nat) dirtyChild := by
  intro h
  have hc : 0 ∈ lockedControl.controls := by simp [Authority.controls,lockedControl]
  exact (binding_controls_protected h hc).1 (by simp [dirtyChild])

def falseClean : Authority Nat where
  role q := if q = 0 then .data else .frame
  origin _ := .rootData
  locked := ∅
  delegate := ∅

theorem false_clean_offer_rejected :
    ¬ StrictOffer falseClean ({clean := {0}} : Grant Nat) dirtyChild := by
  intro h
  have hh := h.parentClean 0 (by simp)
  simp [falseClean] at hh

#print axioms missing_redelegation_rejected
#print axioms loan_role_laundering_rejected
#print axioms hidden_root_control_loan_rejected
#print axioms false_clean_offer_rejected
end Hybrid.PermissionFaults
