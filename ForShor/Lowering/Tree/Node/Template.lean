import ForShor.Lowering.Tree.Contract

/-!
# `Node/Template.lean`: the statement every provider instantiates

A provider of a node kind delivers three things and one theorem:

* `wf` — when its parameters are admissible in a context;
* `lower` — the contract it claims, whose `den` field is the EXACT CONSTRUCTION
  and whose cost fields are the EXACT COSTS;
* `sound` — `node_sound_<kind>`: `Honours E (lower p ctx)`, i.e. the claimed
  cost is exactly the cost of the claimed construction, and the interface facts
  hold of it;
* `csound` — the same for the controlled form, when one is offered; this is what
  makes the node COMPATIBLE with `conn_ctrl`.

A new provider copies `exampleProvider` below, replaces `lower`, and proves
`sound` the same way. Nothing in this file is `sorry`: it is the shape every
paid run must deliver, with one worked instance so the shape is known to be
inhabited.

Registration into `design_sound` is `Registry.lean`; the per-subroutine coverage
list is `LEAN-COVERAGE.md`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- **The `node_sound_<kind>` statement.** Every provider instantiates exactly
this, with its own `wf` and `lower`. -/
def NodeSoundStatement (E : CostEnv) (wf : Params → Ctx → Prop)
    (lower : Params → Ctx → NodeContract) : Prop :=
  ∀ (p : Params) (ctx : Ctx), wf p ctx → Honours E (lower p ctx).toCoreContract

/-- **The controlled-form statement**, the compatibility half for `conn_ctrl`. -/
def NodeCtrlSoundStatement (E : CostEnv) (wf : Params → Ctx → Prop)
    (lower : Params → Ctx → NodeContract) : Prop :=
  ∀ (p : Params) (ctx : Ctx), wf p ctx →
    ∀ c ∈ (lower p ctx).ctrl?, Honours E c ∧ c.controlled = true

/-- One provider of one node kind, with its validator attached. -/
structure NodeProvider (E : CostEnv) where
  /-- The kind this provider serves. -/
  kind : NodeKind
  /-- When its parameters are admissible. -/
  wf : Params → Ctx → Prop
  /-- Construction, cost and interface. -/
  lower : Params → Ctx → NodeContract
  /-- `node_sound_<kind>`. -/
  sound : NodeSoundStatement E wf lower
  /-- The controlled form, when offered. -/
  csound : NodeCtrlSoundStatement E wf lower

/-! ## A worked instance

The identity node: it lowers to `LowGate.id`, costs nothing, and offers a
controlled form that is also the identity. It exists so that `NodeProvider`,
`Honours` and `Sat` are known to be inhabited by a real construction, with no
hypothesis beyond the `CostEnv` laws. -/

/-- The contract of the identity node. -/
def idContract (E : CostEnv) (ctx : Ctx) : NodeContract where
  den := .unitary .id
  inLive := ctx.live
  outLive := ctx.live
  peak := fun L => MLowGate.peakQubitsFor E.negation (.unitary .id) L
  ctrl? := some
    { den := .unitary .id
      inLive := ctx.live
      outLive := ctx.live
      controlled := true
      peak := fun L => MLowGate.peakQubitsFor E.negation (.unitary .id) L }

theorem honours_idContract (E : CostEnv) (ctx : Ctx) :
    Honours E (idContract E ctx).toCoreContract where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := rfl
      texact_eq := by simp [CoreContract.cost, idContract, rotationAnglesM, rotationAngles]
      err_sound := E.errSound_id }
  peak_def := fun _ => rfl
  live_out := rfl
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := trivial

theorem honours_idContract_ctrl (E : CostEnv) (ctx : Ctx) :
    ∀ c ∈ (idContract E ctx).ctrl?, Honours E c ∧ c.controlled = true := by
  intro c hc
  simp only [idContract, Option.mem_def, Option.some.injEq] at hc
  subst hc
  refine ⟨?_, rfl⟩
  exact
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := rfl
          texact_eq := by simp [CoreContract.cost, rotationAnglesM, rotationAngles]
          err_sound := E.errSound_id }
      peak_def := fun _ => rfl
      live_out := rfl
      coherent_spec := fun _ => rfl
      adjointable_spec := fun _ => ⟨rfl, rfl⟩
      clean_spec := fun _ => rfl
      wf_den := trivial }

/-- The worked provider: `provider "id"`. -/
def exampleProvider (E : CostEnv) : NodeProvider E where
  kind := .provider "id"
  wf := fun _ _ => True
  lower := fun _ ctx => idContract E ctx
  sound := fun _ ctx _ => honours_idContract E ctx
  csound := fun _ ctx _ => honours_idContract_ctrl E ctx

end ForShor.Lowering.Tree
