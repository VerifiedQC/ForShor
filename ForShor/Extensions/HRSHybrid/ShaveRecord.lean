import Lean.Data.Json

/-!
# The `lowerer` record of an ancilla-free hybrid block (`kind: "shave"`)

The parallel of `TreeProofs.record` (`Block.lean`), which prints `kind = "tree"`. For a policy
submission with `submittedOverflow := .shave` and `submittedComparator := .hrsPPHybrid`, the
`hybrid` block's `lowerer` record names the ancilla-free lowerer, its facts and the hybrid's AF
statements, so that the submissions repo's `hybrid_census.bind_lowerer` binds it
(BUILD_SCOPE C §1.3 H16, §3.1).

Only the record is defined here; printing it is wired with the AF document at M6
(`PolicyMain`/`Block.hybridBlock` choose this record when the overflow mode is `.shave`). The names
are tested to exist by `ShaveRecordTests` style checks once the modules they name are in the
executable's closure.
-/

namespace ShaveProofs

open Lean (Json)

/-- The lowerer instance and its facts. -/
def instanceNames : List String :=
  ["Shor.PhaseProductLowerer.ofPolicyShaved", "Shor.PhaseProductLowerer.ofPolicyShavedFacts",
   "Shor.PhaseProductLowerer.ofPolicyShaved_angleFree"]

/-- The hybrid's AF theorems and statements (`hybrid/Hybrid/AFProvider.lean`, `AFSites.lean`). -/
def censusNames : List String :=
  ["Hybrid.AFProvider.afProvider", "Hybrid.AFProvider.afTerms", "Hybrid.AFProvider.afTerms_total",
   "Hybrid.AFProvider.afPeak_of_walks", "Hybrid.AFProvider.afPeak2048_of_walks",
   "Hybrid.AFProvider.AFPeak2048Stmt", "Hybrid.AFProvider.afProvider_exact",
   "Hybrid.AFProvider.afProvider_walks", "Hybrid.AFP9.afBench2048"]

def names (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- The `lowerer` record of an ancilla-free hybrid block. -/
def record (measured : Bool) : Json :=
  Json.mkObj [
    ("kind", Json.str "shave"),
    ("reading", Json.str "the hybrid's phase products, transforms and roots are ancilla-free sites \
      (Hybrid.AFProvider.afProvider L: PhaseProdUsingAF lowered by L, no pools, no one-bit extensions), read at \
      L := ofPolicyShaved P with Facts := ofPolicyShavedFacts P and the angle-erasure fact ofPolicyShaved_angleFree P; \
      the admissibility premise is the submission's policy_admissible"),
    ("instance", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved"),
    ("facts", Json.str "Shor.PhaseProductLowerer.ofPolicyShavedFacts"),
    ("angle_free", Json.str "Shor.PhaseProductLowerer.ofPolicyShaved_angleFree"),
    ("borrow", Json.str "internal"),
    ("readout", Json.str (if measured then "semiclassical" else "coherent")),
    ("theorems", Json.mkObj [("census", names censusNames), ("instance", names instanceNames)]),
    ("premises", Json.str "no pools: the AF sites hold no reserve (Hybrid.AFProvider.emptyPools); the census walk \
      charges every site and transform 0 (Hybrid.AFProvider.afTerms)")]

end ShaveProofs
