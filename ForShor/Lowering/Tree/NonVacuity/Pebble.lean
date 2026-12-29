import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.Pebble

/-!
# Concrete witnesses and negative controls for pebbling schedules

* `nv_pebble_bennett_n128` and `nv_pebble_n16384`: 3-node chain (`0 → 1 → 2`,
  output `{2}`) with the Bennett schedule `[c0, c1, c2, u1, u0]` at `n = 128`
  and `n = 16384`;
* Negative controls:
  1. edge width mismatch fails `sigCompat` (`nv_pebble_edge_width_mismatch_refused`);
  2. non-output node with `adjointable = false` fails `sigCompat`
     (`nv_pebble_non_adjointable_refused`).
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree ForShor.Lowering.Tree.Pebble

/-- 3-node chain DAG `0 → 1 → 2` with output `{2}`. -/
def bennettDag : PebbleDag where
  m := 3
  edges := [⟨0, 1, 0⟩, ⟨1, 2, 0⟩]
  outputs := {2}

/-- Uniform register signature of width `w`: clean and adjointable. -/
def chainSig (w : ℕ) (_j : ℕ) : RegSig where
  inW := [w]
  outW := w
  clean := true
  adjointable := true

/-- Bennett schedule `[c0, c1, c2, u1, u0]`. -/
def bennettSchedule : List Step :=
  [.compute 0, .compute 1, .compute 2, .uncompute 1, .uncompute 0]

theorem nv_pebble_bennett_sig_n128 : sigCompat (chainSig 128) bennettDag := by
  unfold sigCompat sigCompatB bennettDag chainSig
  decide

theorem nv_pebble_bennett_sig_n16384 : sigCompat (chainSig 16384) bennettDag := by
  unfold sigCompat sigCompatB bennettDag chainSig
  decide

theorem nv_pebble_bennett_scheduleOk : scheduleOk bennettDag bennettSchedule := by
  intro st hst
  fin_cases hst <;> decide

/-- Concrete instantiation of `node_sound_pebble_schedule` at `n = 128`. -/
theorem nv_pebble_bennett_n128 (L : Finset ℕ) :
    Sat NV.E0 L (scheduleCost (fun _ => idC L) L bennettSchedule)
      (expandGate (fun _ => idC L) bennettSchedule) :=
  node_sound_pebble_schedule NV.E0 128 (by decide) (chainSig 128) bennettDag
    (fun _ => idC L) bennettSchedule nv_pebble_bennett_sig_n128
    nv_pebble_bennett_scheduleOk
    (fun _ _ => ⟨honours_idC NV.E0 L, rfl, rfl, fun _ => rfl⟩)

/-- Concrete instantiation of `node_sound_pebble_schedule` at `n = 16384`. -/
theorem nv_pebble_n16384 (L : Finset ℕ) :
    Sat NV.E0 L (scheduleCost (fun _ => idC L) L bennettSchedule)
      (expandGate (fun _ => idC L) bennettSchedule) :=
  node_sound_pebble_schedule NV.E0 16384 (by decide) (chainSig 16384) bennettDag
    (fun _ => idC L) bennettSchedule nv_pebble_bennett_sig_n16384
    nv_pebble_bennett_scheduleOk
    (fun _ _ => ⟨honours_idC NV.E0 L, rfl, rfl, fun _ => rfl⟩)

/-- Negative control 1: edge width mismatch (`outW = 128` into `inW = [256]`) fails `sigCompat`. -/
theorem nv_pebble_edge_width_mismatch_refused :
    ¬ sigCompat (fun j => if j = 0 then ⟨[128], 128, true, true⟩ else ⟨[256], 256, true, true⟩)
        bennettDag := by
  unfold sigCompat sigCompatB bennettDag
  decide

/-- Negative control 2: non-output node `1` with `adjointable = false` fails `sigCompat`. -/
theorem nv_pebble_non_adjointable_refused :
    ¬ sigCompat (fun j => ⟨[128], 128, true, decide (j ≠ 1)⟩) bennettDag := by
  unfold sigCompat sigCompatB bennettDag
  decide

end ForShor.Lowering.Tree.NonVacuity
