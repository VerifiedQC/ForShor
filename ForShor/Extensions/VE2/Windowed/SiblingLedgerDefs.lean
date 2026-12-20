import ForShor.Extensions.VE2.FamilyLease
import ForShor.Extensions.VE2.Windowed.EraseDefs

/-!
# W04 Off-Path Siblings · Static Census Tables & Core Semantic Predicates (`SiblingLedgerDefs` v2)

Formalizes:
1. **Static census tables** transcribed from the sibling census of the 155-leaf call DAG,
   collapsing all **7,644 off-path sibling calls** across `AUDITED_DAG` (`u1-02`: 2,990 ·
   `u2-01`: 1,666 · `u5-01`: 2,988) into:
   * **38 zero-gate structural definitions** (`5,372` calls: `Allocate`/`Free(QBit())`/`Split`/`Join`),
     of which 12 zero-gate `Split(33)`/`Join(33)` calls at root entry/exit touch catalyst wires;
   * **91 gate-bearing canonical definitions** (`2,272` calls, `0` catalyst touches) spanning all
     **4 parameterized quantum primitive families** — with `.bitwiseNot` (the 35 canonical
     `ScaledAdd/ComplementSub` defs, 800 calls) explicitly represented alongside `.multiTargetCNOT`
     (18 canon, 276 calls), `.deferredAdd` (34 canon `ScaledAdd/Add` defs, 976 calls), and
     `.karatsubaProductPair` (4 canon, 220 calls = 110 pairs).
   * *Scope boundary:* The census theorems in Section 2 verify internal arithmetic and conservation
     consistency of these transcribed tables; machine-verified extraction of the tables from the
     external `AUDITED_DAG` JSON archives remains at the Python/archive boundary.
2. **Core semantic, write-footprint, cleanliness, and catalyst-disjointness predicates** anchored
   directly to `ForShor.Extensions.VE2.{FamilyLease, LoweredLang, LoweredCountsQ, Windowed.EraseDefs}`:
   `PosCl`, `FwdPosCl`, `FwdCl`, `CatDisjoint`, `WritesWithin`, `FramePreserves`, `CleanOn`,
   and `CleanRange`.
-/

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Siblings

/-! ## 1. Primitive Family Tags & Static Census Records -/

/-- The 4 parameterized quantum sibling primitive families plus zero-gate structural bookkeeping. -/
inductive SiblingFamily where
  | zeroGateStructural
  | multiTargetCNOT
  | bitwiseNot
  | deferredAdd
  | karatsubaProductPair
deriving DecidableEq, Repr

/-- The three audited phase-DAG roles (`u1-02`, `u2-01`, `u5-01`). -/
inductive DagRole where
  | u1
  | u2
  | u5
deriving DecidableEq, Repr

/-- Canonical zero-gate structural sibling definition (`Allocate`, `Free(QBit())`, `Split`, `Join`). -/
structure ZeroGateEntry where
  label : String
  nInputs : ℕ
  netAlloc : ℤ
  localDefs : ℕ
  calls : ℕ
  catTouchCalls : ℕ
deriving DecidableEq, Repr

/-- Grouped gate-bearing canonical sibling catalog row. -/
structure GateFamilyRow where
  family : SiblingFamily
  tag : String
  param : ℕ
  nInputs : ℕ
  netAllocPerCall : ℤ
  canonDefs : ℕ
  localDefs : ℕ
  calls : ℕ
  tPerCall : ℕ
  mPerCall : ℕ
  catTouchCalls : ℕ
deriving DecidableEq, Repr

/-- Whole-DAG role summary ledger (transcribed from `siblings_census.json` and `leaves_155.json`). -/
structure RoleLedger where
  role : DagRole
  totalDefs : ℕ
  parents : ℕ
  leaves : ℕ
  sibCalls : ℕ
  localSibDefs : ℕ
  gateCatTouches : ℕ
  zeroCatTouches : ℕ
  dirtyCollisions : ℕ
  rootCatStart : ℕ
  leafT : ℕ
  sibT : ℕ
  rootT : ℕ
  leafM : ℕ
  sibM : ℕ
  rootM : ℕ
deriving DecidableEq, Repr

/-- Computable integer fold sum for kernel-checked net-allocation balance. -/
def sumInt (xs : List ℤ) : ℤ := xs.foldl (· + ·) 0

/-! ## 2. Transcribed Census Catalogs (38 Zero-Gate + 91 Gate-Bearing = 129 Canon Defs, 7,644 Calls) -/

/-- All 38 canonical zero-gate structural sibling definitions across `u1-02`, `u2-01`, `u5-01`. -/
def zeroGateCatalog38 : List ZeroGateEntry :=
  [⟨"Allocate",     0,  1, 3, 2208, 0⟩,
   ⟨"Free(QBit())", 1, -1, 3, 2208, 0⟩,
   ⟨"Join",   33, 0, 3,   6, 6⟩,
   ⟨"Join",   72, 0, 1,  10, 0⟩,
   ⟨"Join",   77, 0, 1,  30, 0⟩,
   ⟨"Join",   82, 0, 2,  24, 0⟩,
   ⟨"Join",   89, 0, 2,  72, 0⟩,
   ⟨"Join",  178, 0, 4, 160, 0⟩,
   ⟨"Join",  264, 0, 1,   2, 0⟩,
   ⟨"Join",  287, 0, 1,  14, 0⟩,
   ⟨"Join",  288, 0, 1,  10, 0⟩,
   ⟨"Join",  301, 0, 2,   6, 0⟩,
   ⟨"Join",  327, 0, 2,  36, 0⟩,
   ⟨"Join",  328, 0, 2,  24, 0⟩,
   ⟨"Join",  654, 0, 4,  60, 0⟩,
   ⟨"Join", 2048, 0, 2,   3, 0⟩,
   ⟨"Join", 2049, 0, 2,   2, 0⟩,
   ⟨"Join", 2106, 0, 3,   3, 0⟩,
   ⟨"Join", 2107, 0, 3,  14, 0⟩,
   ⟨"Join", 2112, 0, 1,   2, 0⟩,
   ⟨"Split",   33, 0, 3,   6, 6⟩,
   ⟨"Split",   72, 0, 1,  10, 0⟩,
   ⟨"Split",   77, 0, 1,  30, 0⟩,
   ⟨"Split",   82, 0, 2,  24, 0⟩,
   ⟨"Split",   89, 0, 2,  72, 0⟩,
   ⟨"Split",  178, 0, 4, 160, 0⟩,
   ⟨"Split",  264, 0, 1,   2, 0⟩,
   ⟨"Split",  287, 0, 1,  14, 0⟩,
   ⟨"Split",  288, 0, 1,  10, 0⟩,
   ⟨"Split",  301, 0, 2,   6, 0⟩,
   ⟨"Split",  327, 0, 2,  36, 0⟩,
   ⟨"Split",  328, 0, 2,  24, 0⟩,
   ⟨"Split",  654, 0, 4,  60, 0⟩,
   ⟨"Split", 2048, 0, 2,   3, 0⟩,
   ⟨"Split", 2049, 0, 2,   2, 0⟩,
   ⟨"Split", 2106, 0, 3,   3, 0⟩,
   ⟨"Split", 2107, 0, 3,  14, 0⟩,
   ⟨"Split", 2112, 0, 1,   2, 0⟩]

/-- All 91 canonical gate-bearing sibling definitions grouped explicitly across all 4 gate-bearing
    primitive families (`.multiTargetCNOT`, `.bitwiseNot` [ScaledAdd/ComplementSub], `.deferredAdd`
    [ScaledAdd/Add], and `.karatsubaProductPair`). -/
def gateBearingCatalog : List GateFamilyRow :=
  [-- Family 1: MultiTargetCNOT — 7 SignExtend + 7 SignTruncate + 4 ShiftL/ShiftR (18 canon, 28 local, 276 calls)
   ⟨.multiTargetCNOT, "SignExtend(287->288)",     1,  287,   1, 1, 1, 10, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(327->328)",     1,  327,   1, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(72->77)",       5,   72,   5, 1, 1, 10, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(2107->2112)",   5, 2107,   5, 1, 1,  2, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(82->89)",       7,   82,   7, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(264->287)",    23,  264,  23, 1, 1,  2, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignExtend(301->327)",    26,  301,  26, 1, 2,  6, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(288->287)",   1,  288,  -1, 1, 1, 10, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(328->327)",   1,  328,  -1, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(77->72)",     5,   77,  -5, 1, 1, 10, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(2112->2107)", 5, 2112,  -5, 1, 1,  2, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(89->82)",     7,   89,  -7, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(287->264)",  23,  287, -23, 1, 1,  2, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "SignTruncate(327->301)",  26,  327, -26, 1, 2,  6, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "ShiftL(89,1)",             1,   89,   0, 1, 2, 48, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "ShiftL(89,3)",             3,   89,   0, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "ShiftR(89,2)",             2,   89,   0, 1, 2, 24, 0, 0, 0⟩,
   ⟨.multiTargetCNOT, "ShiftR(89,3)",             3,   89,   0, 1, 2, 24, 0, 0, 0⟩,
   -- Family 2 (+3): BitwiseNot-wrapped ComplementSub inside ScaledAdd (35 canon, 54 local, 800 calls)
   ⟨.bitwiseNot, "ScaledAdd/ComplementSub(77)",   77, 154, 0,  4,  4,  90,  304,  76, 0⟩,
   ⟨.bitwiseNot, "ScaledAdd/ComplementSub(89)",   89, 178, 0,  6, 12, 288,  352,  88, 0⟩,
   ⟨.bitwiseNot, "ScaledAdd/ComplementSub(287)", 287, 574, 0, 12, 12,  98, 1144, 286, 0⟩,
   ⟨.bitwiseNot, "ScaledAdd/ComplementSub(327)", 327, 654, 0, 13, 26, 324, 1304, 326, 0⟩,
   -- Family 3: Pure deferred Add inside ScaledAdd (34 canon, 52 local, 976 calls)
   ⟨.deferredAdd, "ScaledAdd/Add(77)",   77, 154, 0,  4,  4, 110,  304,  76, 0⟩,
   ⟨.deferredAdd, "ScaledAdd/Add(89)",   89, 178, 0,  6, 12, 384,  352,  88, 0⟩,
   ⟨.deferredAdd, "ScaledAdd/Add(287)", 287, 574, 0, 12, 12, 110, 1144, 286, 0⟩,
   ⟨.deferredAdd, "ScaledAdd/Add(327)", 327, 654, 0, 12, 24, 372, 1304, 326, 0⟩,
   -- Family 4: KaratsubaProduct + Adj(KaratsubaProduct) (4 canon, 8 local, 220 calls = 110 pairs)
   ⟨.karatsubaProductPair, "KaratsubaProduct(89)",       89,    178,   13270, 1, 2, 80,  50384,      0, 0⟩,
   ⟨.karatsubaProductPair, "Adj(KaratsubaProduct(89))",  89,  13448,  -13270, 1, 2, 80,      0,  12596, 0⟩,
   ⟨.karatsubaProductPair, "KaratsubaProduct(327)",     327,    654,  165471, 1, 2, 30, 652048,      0, 0⟩,
   ⟨.karatsubaProductPair, "Adj(KaratsubaProduct(327))", 327, 166125, -165471, 1, 2, 30,     0, 163012, 0⟩]

/-- Filter `gateBearingCatalog` to a single `SiblingFamily`. -/
def familyRows (fam : SiblingFamily) : List GateFamilyRow :=
  gateBearingCatalog.filter fun r => decide (r.family = fam)

/-- Complete role-level conservation and wire-liveness ledgers transcribed for `u1-02`, `u2-01`, `u5-01`. -/
def roleLedgers : List RoleLedger :=
  [⟨.u1, 2437, 61, 55, 2990, 79, 0, 4, 0, 6202, 6013480, 12368144, 18381624, 1499110, 3092036, 4591146⟩,
   ⟨.u2,  266, 52, 45, 1666, 62, 0, 4, 0, 4155, 2336624,   298752,  2635376,  581351,   74688,  656039⟩,
   ⟨.u5, 2392, 61, 55, 2988, 81, 0, 4, 0, 6203, 6014116, 12368144, 18382260, 1499269, 3092036, 4591305⟩]

/-- The 7 `MultiTargetCNOT` target widths `d` occurring across `AUDITED_DAG`. -/
def mtCNOTWidths : List ℕ := [1, 2, 3, 5, 7, 23, 26]

/-- The 2 `ShiftL(w, k)` parameter pairs occurring across `AUDITED_DAG`. -/
def shiftLSpecs : List (ℕ × ℕ) := [(89, 1), (89, 3)]

/-- The 2 `ShiftR(w, k)` parameter pairs occurring across `AUDITED_DAG`. -/
def shiftRSpecs : List (ℕ × ℕ) := [(89, 2), (89, 3)]

/-- The 4 `BitwiseNot` / deferred `Add` operand widths `w` occurring across `AUDITED_DAG`. -/
def addAndNotWidths : List ℕ := [77, 89, 287, 327]

/-- The 2 `KaratsubaProduct` operand widths `w` occurring across `AUDITED_DAG`. -/
def karatsubaWidths : List ℕ := [89, 327]

/-- Census arithmetic consistency for zero-gate structural rows (`38` canon defs, `80` local defs,
    `5,372` calls, net-0 allocation balance, `12` zero-gate root catalyst `Split`/`Join` calls).
    (Table arithmetic only; JSON extraction from `AUDITED_DAG` is verified offline.) -/
theorem zeroGate_ledger_verified :
    zeroGateCatalog38.length = 38 ∧
    (zeroGateCatalog38.map ZeroGateEntry.localDefs).sum = 80 ∧
    (zeroGateCatalog38.map ZeroGateEntry.calls).sum = 5372 ∧
    sumInt (zeroGateCatalog38.map fun e => (e.calls : ℤ) * e.netAlloc) = 0 ∧
    (zeroGateCatalog38.map ZeroGateEntry.catTouchCalls).sum = 12 := by
  decide

/-- Census arithmetic consistency for gate-bearing rows (`91` canon defs, `142` local defs,
    `2,272` calls, global & per-family net-0 balance across all 4 gate-bearing families including
    `.bitwiseNot`, exact `25,035,040` T, `6,258,760` M, `0` catalyst touches).
    (Table arithmetic only; JSON extraction from `AUDITED_DAG` is verified offline.) -/
theorem gateBearing_ledger_verified :
    (gateBearingCatalog.map GateFamilyRow.canonDefs).sum = 91 ∧
    (gateBearingCatalog.map GateFamilyRow.localDefs).sum = 142 ∧
    (gateBearingCatalog.map GateFamilyRow.calls).sum = 2272 ∧
    sumInt (gateBearingCatalog.map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 ∧
    (gateBearingCatalog.map fun r => r.calls * r.tPerCall).sum = 25035040 ∧
    (gateBearingCatalog.map fun r => r.calls * r.mPerCall).sum = 6258760 ∧
    (gateBearingCatalog.map GateFamilyRow.catTouchCalls).sum = 0 ∧
    ((familyRows .multiTargetCNOT).map GateFamilyRow.calls).sum = 276 ∧
    ((familyRows .bitwiseNot).map GateFamilyRow.calls).sum = 800 ∧
    ((familyRows .deferredAdd).map GateFamilyRow.calls).sum = 976 ∧
    ((familyRows .karatsubaProductPair).map GateFamilyRow.calls).sum = 220 ∧
    sumInt ((familyRows .multiTargetCNOT).map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 ∧
    sumInt ((familyRows .bitwiseNot).map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 ∧
    sumInt ((familyRows .deferredAdd).map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 ∧
    sumInt ((familyRows .karatsubaProductPair).map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 := by
  decide

/-- Whole-DAG census conservation check across the transcribed tables (`129` canon defs, `222` local
    defs, `7,644` sibling calls, `174` parents, `155` leaves, exact `T` and `M` sums).
    (Table arithmetic only; JSON extraction from `AUDITED_DAG` is verified offline.) -/
theorem siblings7644_ledger_verified :
    zeroGateCatalog38.length + (gateBearingCatalog.map GateFamilyRow.canonDefs).sum = 129 ∧
    (zeroGateCatalog38.map ZeroGateEntry.localDefs).sum +
      (gateBearingCatalog.map GateFamilyRow.localDefs).sum = 222 ∧
    (zeroGateCatalog38.map ZeroGateEntry.calls).sum +
      (gateBearingCatalog.map GateFamilyRow.calls).sum = 7644 ∧
    (roleLedgers.map RoleLedger.sibCalls).sum = 7644 ∧
    (roleLedgers.map RoleLedger.localSibDefs).sum = 222 ∧
    (roleLedgers.map RoleLedger.totalDefs).sum = 5095 ∧
    (roleLedgers.map RoleLedger.parents).sum = 174 ∧
    (roleLedgers.map RoleLedger.leaves).sum = 155 ∧
    (roleLedgers.map RoleLedger.gateCatTouches).sum = 0 ∧
    (roleLedgers.map RoleLedger.zeroCatTouches).sum = 12 ∧
    (roleLedgers.map RoleLedger.dirtyCollisions).sum = 0 ∧
    (roleLedgers.map RoleLedger.rootT).sum = 39399260 ∧
    (roleLedgers.map RoleLedger.rootM).sum = 9838490 ∧
    roleLedgers.all (fun r => decide (r.leafT + r.sibT = r.rootT ∧ r.leafM + r.sibM = r.rootM)) = true ∧
    (roleLedgers.map RoleLedger.sibT).sum =
      (gateBearingCatalog.map fun r => r.calls * r.tPerCall).sum ∧
    (roleLedgers.map RoleLedger.sibM).sum =
      (gateBearingCatalog.map fun r => r.calls * r.mPerCall).sum := by
  decide

/-! ## 3. Core Semantic, Write-Footprint & Catalyst-Disjointness Predicates -/

/-- Positive-control classical native operation (matching `BasisTrace.Ready` and `MapTrace`). -/
def PosCl : NOp → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .and a b t true true => Forward.Separate a b t
  | .andAdj a b t true true => Forward.Separate a b t
  | _ => False

/-- Forward-only positive-control classical op (`x`, `cx`, or forward positive-control `and`). -/
def FwdPosCl : NOp → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .and a b t true true => Forward.Separate a b t
  | _ => False

/-- Forward-only classical op with arbitrary `and` control polarities (no `andAdj`, no `rot`). -/
def FwdCl : NOp → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .and a b t _ _ => Forward.Separate a b t
  | _ => False

/-- Program `p` touches zero qubits of the catalyst register `cat` (not even as read-only controls). -/
def CatDisjoint (cat : Reg) (p : NProg) : Prop :=
  Within (fun q => q ∉ cat.qubits) p

/-- Every operation in `p` writes (modifies target `sf_tgt o`) only to wires satisfying `W`.
    Unlike `Within W p`, `WritesWithin W p` explicitly permits read-only controls outside `W`. -/
def WritesWithin (W : ℕ → Prop) (p : NProg) : Prop :=
  ∀ o ∈ p, W (sf_tgt o)

/-- Basis transition `b ↦ b'` preserves every qubit satisfying predicate `S`. -/
def FramePreserves (S : ℕ → Prop) (b b' : Model.qs.Basis) : Prop :=
  ∀ q, S q → RegEncoding.bit q b' = RegEncoding.bit q b

/-- Every listed wire holds `false` (`|0⟩`) in basis state `b`. -/
def CleanOn (W : List ℕ) (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ W, RegEncoding.bit q b = false

/-- Every wire in the half-open interval `[lo, hi)` holds `false` (`|0⟩`) in basis state `b`. -/
def CleanRange (lo hi : ℕ) (b : Model.qs.Basis) : Prop :=
  ∀ q, lo ≤ q → q < hi → RegEncoding.bit q b = false

theorem catDisjoint_nil (cat : Reg) : CatDisjoint cat [] :=
  within_nil _

theorem catDisjoint_append {cat : Reg} {p q : NProg}
    (hp : CatDisjoint cat p) (hq : CatDisjoint cat q) : CatDisjoint cat (p ++ q) :=
  within_append hp hq

theorem catDisjoint_adj {cat : Reg} {p : NProg}
    (hp : CatDisjoint cat p) : CatDisjoint cat (NProg.adj p) :=
  within_adj hp

theorem catDisjoint_of_within {cat : Reg} {active : ℕ → Prop} {p : NProg}
    (hw : Within active p) (hd : ∀ q, active q → q ∉ cat.qubits) : CatDisjoint cat p :=
  within_mono hd hw

theorem writesWithin_nil (W : ℕ → Prop) : WritesWithin W [] :=
  fun _ h => absurd h List.not_mem_nil

theorem writesWithin_cons {W : ℕ → Prop} {o : NOp} {p : NProg}
    (ho : W (sf_tgt o)) (hp : WritesWithin W p) : WritesWithin W (o :: p) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hm
  · exact ho
  · exact hp u hm

theorem writesWithin_append {W : ℕ → Prop} {p q : NProg}
    (hp : WritesWithin W p) (hq : WritesWithin W q) : WritesWithin W (p ++ q) := by
  intro o ho
  rcases List.mem_append.mp ho with h1 | h2
  · exact hp o h1
  · exact hq o h2

theorem writesWithin_mono {W T : ℕ → Prop} (hWT : ∀ q, W q → T q) {p : NProg}
    (h : WritesWithin W p) : WritesWithin T p :=
  fun o ho => hWT _ (h o ho)

theorem writesWithin_adj {W : ℕ → Prop} {p : NProg}
    (hcl : ∀ o ∈ p, sf_Cl o) (hw : WritesWithin W p) : WritesWithin W (NProg.adj p) := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨u, hu, rfl⟩ := ho
  have hcu := hcl u hu
  have hwu := hw u hu
  cases u with
  | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact hwu
  | _ => exact absurd hcu id

theorem writesWithin_of_within {W : ℕ → Prop} {p : NProg}
    (hcl : ∀ o ∈ p, sf_Cl o) (hw : Within W p) : WritesWithin W p := by
  intro o ho
  have hco := hcl o ho
  cases o with
  | x q => exact hw _ ho q (by simp [NOp.qubits])
  | cx _ t => exact hw _ ho t (by simp [NOp.qubits])
  | and _ _ t _ _ => exact hw _ ho t (by simp [NOp.qubits])
  | andAdj _ _ t _ _ => exact hw _ ho t (by simp [NOp.qubits])
  | _ => exact absurd hco id

theorem cleanOn_zero (W : List ℕ) : CleanOn W (RegEncoding.zero : Model.qs.Basis) := by
  intro q _
  exact RegEncoding.bit_zero q

theorem cleanRange_mono {lo lo' hi hi' : ℕ} {b : Model.qs.Basis}
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (h : CleanRange lo hi b) : CleanRange lo' hi' b :=
  fun q hq1 hq2 => h q (le_trans hlo hq1) (lt_of_lt_of_le hq2 hhi)

theorem framePreserves_refl (S : ℕ → Prop) (b : Model.qs.Basis) : FramePreserves S b b :=
  fun _ _ => rfl

theorem framePreserves_trans {S : ℕ → Prop} {a b c : Model.qs.Basis}
    (h1 : FramePreserves S a b) (h2 : FramePreserves S b c) : FramePreserves S a c :=
  fun q hq => (h2 q hq).trans (h1 q hq)

#print axioms zeroGate_ledger_verified
#print axioms gateBearing_ledger_verified
#print axioms siblings7644_ledger_verified
#print axioms catDisjoint_nil
#print axioms catDisjoint_append
#print axioms catDisjoint_adj
#print axioms catDisjoint_of_within
#print axioms writesWithin_nil
#print axioms writesWithin_cons
#print axioms writesWithin_append
#print axioms writesWithin_mono
#print axioms writesWithin_adj
#print axioms writesWithin_of_within
#print axioms cleanOn_zero
#print axioms cleanRange_mono
#print axioms framePreserves_refl
#print axioms framePreserves_trans

end Shor.VE2.Native.Siblings
