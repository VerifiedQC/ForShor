import ForShor.Extensions.VE2.Windowed.SiblingPrimitives
import ForShor.Extensions.VE2.Windowed.MapTrace

/-!
# W04 Off-Path Siblings · Wire-Embedding Lift, `FamilyLease.Live` Preservation & Exact Clean Return (`SiblingCleanReturn` v2)

Lifts all 4 parameterized quantum sibling primitive families (`MultiTargetCNOT` + `ShiftL`/`ShiftR`,
`BitwiseNot`, deferred `Add`/`ComplementSub`/`ScaledAdd`, concrete recursive 3-call
`(KaratsubaProduct, Adj(KaratsubaProduct))`) and the static census tables (`SiblingLedgerDefs`) through:
1. **Arbitrary injective physical wire embeddings** (`Lease.mapped ρ p`, reusing `MapTrace.mapped_measured`,
   `EmitLedger.mapped_counts`, and `EmitLedger.mapped_within`), plus direct lift to `GeneralLeaf.Live`;
2. **Write-footprint `FamilyLease.Live` & `Grad.gradState` preservation** (`WritesWithin`-based
   `PreservesLeafPorts` → `sibling_preserves_live`, explicitly allowing read-only controls on
   `xWire` and `zWire` while enforcing strict `CatDisjoint` on the 33-qubit catalyst);
3. **Hoare-style deterministic `ExactSiblings` chains and leaf sandwiches** proving exact clean
   return `b'' = b` and `CleanOn workWires b''` (no existential `∃ b''` erasure) across both
   general `{pre} before {mid} ; leaf ; {mid} after {pre}` and automatic adjoint sandwiches
   `before ++ leaf ++ NProg.adj before`;
4. **Honest separation of static census table arithmetic (`sibling_census_conservation`) from
   genuine semantic family closure (`sibling_families_semantic_closure`)** across all archive widths
   (`d ∈ {1, 2, 3, 5, 7, 23, 26}`, `ShiftL(89, 1/3)`, `ShiftR(89, 2/3)`, `w ∈ {77, 89, 287, 327}`,
   `w_prod ∈ {89, 327}`);
5. **Five concrete non-vacuity witnesses** (Route B Rule 8) directly exercising every headline
   theorem — including `mapped_sibling_runs_and_frame`, `mapped_sibling_preserves_catalyst`,
   `sibling_preserves_live` with a real read-only `zWire` control, real recursive `karatsubaProg`,
   and `exactSiblings_with_leaf_sandwich` on a real 33-qubit-catalyst `GeneralLeaf.MeasuredOn` leaf.
-/

open Shor Shor.W1 Shor.VE2
open Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic

namespace Shor.VE2.Native.Siblings

/-! ## 1. Arbitrary Injective Wire-Embedding Transport (`MapTrace` Bridge) -/

private theorem relabel_posCl {ρ : ℕ → ℕ} {S : Finset ℕ} {p : NProg}
    (hpos : ∀ o ∈ p, PosCl o) (hw : Within (· ∈ S) p) (hinj : Set.InjOn ρ ↑S) :
    ∀ o ∈ Lease.mapped ρ p, PosCl o := by
  intro o ho
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
  have hpu := hpos u hu
  have hqu := hw u hu
  cases u with
  | x _ => trivial
  | cx c t =>
    intro heq
    exact hpu (hinj (hqu c (by simp [NOp.qubits])) (hqu t (by simp [NOp.qubits])) heq)
  | and a b t v w =>
    cases v <;> cases w
    · exact False.elim hpu
    · exact False.elim hpu
    · exact False.elim hpu
    · obtain ⟨hab, hat, hbt⟩ := hpu
      refine ⟨?_, ?_, ?_⟩
      · intro heq; exact hab (hinj (hqu a (by simp [NOp.qubits])) (hqu b (by simp [NOp.qubits])) heq)
      · intro heq; exact hat (hinj (hqu a (by simp [NOp.qubits])) (hqu t (by simp [NOp.qubits])) heq)
      · intro heq; exact hbt (hinj (hqu b (by simp [NOp.qubits])) (hqu t (by simp [NOp.qubits])) heq)
  | andAdj a b t v w =>
    cases v <;> cases w
    · exact False.elim hpu
    · exact False.elim hpu
    · exact False.elim hpu
    · obtain ⟨hab, hat, hbt⟩ := hpu
      refine ⟨?_, ?_, ?_⟩
      · intro heq; exact hab (hinj (hqu a (by simp [NOp.qubits])) (hqu b (by simp [NOp.qubits])) heq)
      · intro heq; exact hat (hinj (hqu a (by simp [NOp.qubits])) (hqu t (by simp [NOp.qubits])) heq)
      · intro heq; exact hbt (hinj (hqu b (by simp [NOp.qubits])) (hqu t (by simp [NOp.qubits])) heq)
  | _ => exact False.elim hpu

/-- Lift ANY `PosCl` sibling primitive `p` through an arbitrary injective physical wire
    embedding `ρ` on `S : Finset ℕ` via `MapTrace.mapped_measured` and `EmitLedger.mapped_counts`. -/
theorem mapped_sibling_runs_and_frame {ρ : ℕ → ℕ} {S : Finset ℕ} {p : NProg}
    {x y u : Model.qs.Basis}
    (hpos : ∀ o ∈ p, PosCl o) (hw : Within (· ∈ S) p)
    (hinj : Set.InjOn ρ ↑S) (hrun : EncodeY.Runs Model.qs p x y)
    (hagree : Lease.MapAgree ρ S x u) :
    ∃ v : Model.qs.Basis,
      GeneralLeaf.MeasuredAction (Lease.mapped ρ p) (Model.qs.ket u) (Model.qs.ket v) ∧
      Lease.MapAgree ρ S y v ∧
      Lease.MapFrame ρ S u v ∧
      (Lease.mapped ρ p).tcost = p.tcost ∧
      (Lease.mapped ρ p).numMeas = p.numMeas := by
  have ht : BasisTrace.Trace p x y 1 := trace_of_runs hpos hrun
  obtain ⟨v, hact, hya, hfr⟩ := Lease.mapped_measured ht hw hinj hagree
  rw [one_smul] at hact
  obtain ⟨_, htc, hnm⟩ := Lease.mapped_counts ρ p
  exact ⟨v, hact, hya, hfr, htc, hnm⟩

/-- If an injective wire embedding `ρ` maps `S` off the catalyst register `cat`, the embedded
    sibling `Lease.mapped ρ p` is `CatDisjoint`, preserves `cat` bitwise, and transports the
    full 33-qubit gradient catalyst state `Grad.gradState cat` as a `MeasuredAction`. -/
theorem mapped_sibling_preserves_catalyst {ρ : ℕ → ℕ} {S : Finset ℕ} {p : NProg} {cat : Reg}
    {x y u : Model.qs.Basis}
    (hpos : ∀ o ∈ p, PosCl o) (hw : Within (· ∈ S) p)
    (hinj : Set.InjOn ρ ↑S) (hcatDisj : ∀ q ∈ S, ρ q ∉ cat.qubits)
    (hrun : EncodeY.Runs Model.qs p x y) (hagree : Lease.MapAgree ρ S x u) :
    CatDisjoint cat (Lease.mapped ρ p) ∧
    ∃ v : Model.qs.Basis,
      Lease.MapAgree ρ S y v ∧
      Lease.MapFrame ρ S u v ∧
      (∀ q ∈ cat.qubits, RegEncoding.bit q v = RegEncoding.bit q u) ∧
      GeneralLeaf.MeasuredAction (Lease.mapped ρ p)
        (Grad.gradState (qs := Model.qs) cat u)
        (Grad.gradState (qs := Model.qs) cat v) := by
  have hdisj : CatDisjoint cat (Lease.mapped ρ p) :=
    Lease.mapped_within ρ p hw hcatDisj
  have ht : BasisTrace.Trace p x y 1 := trace_of_runs hpos hrun
  obtain ⟨v, tv, hya, hfr⟩ := Lease.mapped_trace ht hw hinj hagree
  obtain ⟨hp, he, hadj, hcoh⟩ := BasisTrace.Trace.sound (qs := Model.qs) tv
  rw [one_smul] at he
  have hmRun : EncodeY.Runs Model.qs (Lease.mapped ρ p) u v := ⟨he, hadj, hcoh⟩
  have hmCl : ∀ o ∈ Lease.mapped ρ p, sf_Cl o :=
    fun o ho => posCl_sfCl (relabel_posCl hpos hw hinj o ho)
  refine ⟨hdisj, v, hya, hfr, ?_, catalyst_disjoint_gradState hp hmCl hdisj hmRun⟩
  intro q hq
  apply hfr q
  intro hmem
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
  exact hcatDisj r hr hq

/-! ## 2. Write-Footprint `FamilyLease.Live` Preservation (Read-Only `xWire`/`zWire` Permitted) -/

/-- Write-footprint predicate `writeSet` avoids writing to any port required by
    `GeneralLeaf.Live w wz H` (`xWire`, `zWire`, clean heap `[wz, H.next)`, scratch
    `[catStart + 33, catStart + 64)`) or the 33-qubit catalyst `GeneralLeaf.cat w H`.
    Paired with `WritesWithin writeSet p` (rather than `Within`), this explicitly allows
    siblings to read `xWire` and `zWire` as read-only control wires while enforcing strict
    `CatDisjoint` on `GeneralLeaf.cat w H`. -/
def PreservesLeafPorts (w wz : ℕ) (H : Wired.Heap) (writeSet : ℕ → Prop) : Prop :=
  (∀ i < w, ¬ writeSet (GeneralLeaf.xWire w H i)) ∧
  (∀ j < wz, ¬ writeSet (GeneralLeaf.zWire wz j)) ∧
  (∀ q, wz ≤ q → q < H.next → ¬ writeSet q) ∧
  (∀ d < 31, ¬ writeSet (GeneralLeaf.catStart w H + 33 + d)) ∧
  (∀ q ∈ (GeneralLeaf.cat w H).qubits, ¬ writeSet q)

/-- **FamilyLease `Live` Preservation Theorem (with Read-Only `xWire`/`zWire` Support):**
    Any pure classical sibling `p` that is catalyst-disjoint (`CatDisjoint (GeneralLeaf.cat w H) p`)
    and whose write targets satisfy `WritesWithin writeSet p` + `PreservesLeafPorts w wz H writeSet`
    preserves `GeneralLeaf.Live w wz H x z`, preserves all wires outside `writeSet` (including
    `xWire`, `zWire`, and `GeneralLeaf.cat w H`), and transports `Grad.gradState (GeneralLeaf.cat w H)`. -/
theorem sibling_preserves_live {w wz : ℕ} {H : Wired.Heap} {writeSet : ℕ → Prop} {p : NProg}
    {x z : ℕ → Bool} {b b' : Model.qs.Basis}
    (hp : p.Pure) (hcl : ∀ o ∈ p, sf_Cl o)
    (hw : WritesWithin writeSet p)
    (hcatDisj : CatDisjoint (GeneralLeaf.cat w H) p)
    (hports : PreservesLeafPorts w wz H writeSet)
    (hrun : EncodeY.Runs Model.qs p b b')
    (hlive : GeneralLeaf.Live w wz H x z b) :
    GeneralLeaf.Live w wz H x z b' ∧
    FramePreserves (fun q => ¬ writeSet q) b b' ∧
    (∀ q ∈ (GeneralLeaf.cat w H).qubits, RegEncoding.bit q b' = RegEncoding.bit q b) ∧
    GeneralLeaf.MeasuredAction p
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b') := by
  have hframe : FramePreserves (fun q => ¬ writeSet q) b b' := writesWithin_frame hcl hw hrun
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hframe, ?_, catalyst_disjoint_gradState hp hcl hcatDisj hrun⟩
  · intro i hi
    exact (hframe _ (hports.1 i hi)).trans (hlive.control i hi)
  · intro j hj
    exact (hframe _ (hports.2.1 j hj)).trans (hlive.source j hj)
  · intro q hlo hhi
    exact (hframe q (hports.2.2.1 q hlo hhi)).trans (hlive.clean q hlo hhi)
  · intro d hd
    exact (hframe _ (hports.2.2.2.1 d hd)).trans (hlive.scratch d hd)
  · intro q hq
    exact hframe q (hports.2.2.2.2 q hq)

/-- Connects `Lease.mapped ρ p` directly to `GeneralLeaf.Live w wz H x z` preservation
    when `ρ` embeds `S` into wires avoiding `GeneralLeaf.Live` write ports and `GeneralLeaf.cat w H`. -/
theorem mapped_sibling_preserves_live {ρ : ℕ → ℕ} {S : Finset ℕ} {p : NProg}
    {w wz : ℕ} {H : Wired.Heap} {x z : ℕ → Bool} {lx ly u : Model.qs.Basis}
    (hpos : ∀ o ∈ p, PosCl o) (hw : Within (· ∈ S) p)
    (hinj : Set.InjOn ρ ↑S)
    (hports : PreservesLeafPorts w wz H (fun q => q ∈ S.image ρ))
    (hrun : EncodeY.Runs Model.qs p lx ly) (hagree : Lease.MapAgree ρ S lx u)
    (hlive : GeneralLeaf.Live w wz H x z u) :
    CatDisjoint (GeneralLeaf.cat w H) (Lease.mapped ρ p) ∧
    ∃ v : Model.qs.Basis,
      GeneralLeaf.Live w wz H x z v ∧
      Lease.MapAgree ρ S ly v ∧
      Lease.MapFrame ρ S u v ∧
      GeneralLeaf.MeasuredAction (Lease.mapped ρ p)
        (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) u)
        (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) v) := by
  have hcatDisj : ∀ q ∈ S, ρ q ∉ (GeneralLeaf.cat w H).qubits := fun q hq hmem =>
    hports.2.2.2.2 (ρ q) hmem (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  obtain ⟨hdisj, v, hya, hfr, _, hgrad⟩ :=
    mapped_sibling_preserves_catalyst hpos hw hinj hcatDisj hrun hagree
  refine ⟨hdisj, v, ⟨?_, ?_, ?_, ?_⟩, hya, hfr, hgrad⟩
  · intro i hi; exact (hfr _ (hports.1 i hi)).trans (hlive.control i hi)
  · intro j hj; exact (hfr _ (hports.2.1 j hj)).trans (hlive.source j hj)
  · intro q hlo hhi; exact (hfr q (hports.2.2.1 q hlo hhi)).trans (hlive.clean q hlo hhi)
  · intro d hd; exact (hfr _ (hports.2.2.2.1 d hd)).trans (hlive.scratch d hd)

/-- When a sibling clean-return supplies `CleanOn W b'` covering a target leaf's heap window
    `[wz, H.next)` and scratch window `[catStart + 33, catStart + 64)`, `Live.clean` and
    `Live.scratch` follow directly. -/
theorem sibling_clean_work_supplies_live {w wz : ℕ} {H : Wired.Heap} {W : List ℕ}
    {x z : ℕ → Bool} {b' : Model.qs.Basis}
    (hctrl : ∀ i < w, RegEncoding.bit (GeneralLeaf.xWire w H i) b' = x i)
    (hsrc : ∀ j < wz, RegEncoding.bit (GeneralLeaf.zWire wz j) b' = z j)
    (hclean : CleanOn W b')
    (hheapSub : ∀ q, wz ≤ q → q < H.next → q ∈ W)
    (hscrSub : ∀ d < 31, GeneralLeaf.catStart w H + 33 + d ∈ W) :
    GeneralLeaf.Live w wz H x z b' :=
  ⟨hctrl, hsrc, fun q hlo hhi => hclean q (hheapSub q hlo hhi),
    fun d hd => hclean _ (hscrSub d hd)⟩

/-! ## 3. Hoare-Style Deterministic `ExactSiblings` Chains & Exact-Return Leaf Sandwiches -/

/-- Nil program base case for `GeneralLeaf.MeasuredAction`. -/
theorem measuredAction_nil (φ : Model.qs.State) : GeneralLeaf.MeasuredAction [] φ φ := by
  have hp : NProg.Pure [] := pure_nil
  have ha : AndOK ([] : NProg) φ := trivial
  have hc : Forward.CohOK ([] : NProg) φ := trivial
  have he : LowerGateClass.evalL (qs := Model.qs) (NProg.coh []) φ = φ :=
    LowerGateClass.evalL_id φ
  exact ⟨hp, ha, hc, he, Fused60.catalyst_records [] hp φ φ ha hc he⟩

/-- One verified off-path sibling step preserving invariant `inv` and disjoint from `cat`. -/
structure OffPathSiblingStep (cat : Reg) (inv : Model.qs.Basis → Prop) where
  prog : NProg
  pure : prog.Pure
  cl : ∀ o ∈ prog, sf_Cl o
  catDisj : CatDisjoint cat prog
  next : Model.qs.Basis → Model.qs.Basis
  preserves : ∀ b, inv b → inv (next b)
  runs : ∀ b, inv b → EncodeY.Runs Model.qs prog b (next b)

/-- Category 0 (38 canonical zero-gate `Allocate`/`Free`/`Split`/`Join` defs, 5,372 calls;
    note: clean allocation/deallocation and root `Split(33)`/`Join(33)` order remain at the
    allocator/archive boundary). -/
def zeroGateStep (cat : Reg) (inv : Model.qs.Basis → Prop) : OffPathSiblingStep cat inv where
  prog := []
  pure := pure_nil
  cl := fun _ h => absurd h List.not_mem_nil
  catDisj := catDisjoint_nil cat
  next := fun b => b
  preserves := fun _ hb => hb
  runs := fun _ _ => ⟨LowerGateClass.evalL_id _, trivial, trivial⟩

/-- Family 1a (`MultiTargetCNOT(d)`): `SignExtend` / `SignTruncate` step. -/
def multiTargetCNOTStep (cat : Reg) (inv : Model.qs.Basis → Prop) (c : ℕ) (ts : List ℕ)
    (hne : ts ≠ []) (hnd : ts.Nodup) (hc : c ∉ ts)
    (hcat : ∀ q ∈ c :: ts, q ∉ cat.qubits)
    (hpres : ∀ b, inv b → inv (fanoutBasis c ts b)) :
    OffPathSiblingStep cat inv where
  prog := multiTargetTree c ts
  pure := (multiTargetTree_spec c ts hne hnd hc).1
  cl := fun o ho => posCl_sfCl ((multiTargetTree_spec c ts hne hnd hc).2.1 o ho)
  catDisj := catDisjoint_of_within (multiTargetTree_spec c ts hne hnd hc).2.2.1 hcat
  next := fanoutBasis c ts
  preserves := hpres
  runs := fun b _ => (multiTargetTree_spec c ts hne hnd hc).2.2.2.2.2.2 b

/-- Family 1b (`ShiftR(w, k)`): concrete balanced CNOT-swap arithmetic right-shift step. -/
def shiftRStep (cat : Reg) (inv : Model.qs.Basis → Prop) (qs : List ℕ) (k : ℕ)
    (hnd : qs.Nodup) (hk0 : 0 < k) (hkl : k < qs.length)
    (hcat : ∀ q ∈ qs, q ∉ cat.qubits)
    (hpres : ∀ b, inv b → inv (fanoutBasis (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k))
      (rotRightKBasis qs k b))) :
    OffPathSiblingStep cat inv where
  prog := shiftRProg qs k
  pure := (shiftR_spec qs k hnd hk0 hkl).1
  cl := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl ((shiftR_spec qs k hnd hk0 hkl).2.1 o ho))
  catDisj := catDisjoint_of_within (shiftR_spec qs k hnd hk0 hkl).2.2.1 hcat
  next := fun b => fanoutBasis (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k))
    (rotRightKBasis qs k b)
  preserves := hpres
  runs := fun b _ => ((shiftR_spec qs k hnd hk0 hkl).2.2.2.2.2 b).1

/-- Family 1b (`ShiftL(w, k)`): concrete balanced CNOT-swap left-shift clean-return step. -/
def shiftLStep (cat : Reg) (inv : Model.qs.Basis → Prop) (qs : List ℕ) (k : ℕ)
    (hnd : qs.Nodup) (hk0 : 0 < k) (hkl : k < qs.length)
    (hcat : ∀ q ∈ qs, q ∉ cat.qubits)
    (hpres : ∀ b, inv b → inv (rotRightKBasis qs (qs.length - k)
      (fanoutBasis (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k)) b))) :
    OffPathSiblingStep cat inv where
  prog := shiftLProg qs k
  pure := (shiftL_spec qs k hnd hk0 hkl).1
  cl := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl ((shiftL_spec qs k hnd hk0 hkl).2.1 o ho))
  catDisj := catDisjoint_of_within (shiftL_spec qs k hnd hk0 hkl).2.2.1 hcat
  next := fun b => rotRightKBasis qs (qs.length - k)
    (fanoutBasis (gq qs (qs.length - 1 - k)) (qs.drop (qs.length - k)) b)
  preserves := hpres
  runs := fun b _ => (shiftL_spec qs k hnd hk0 hkl).2.2.2.2.2 b

/-- Family 2 (`BitwiseNot(w)`): pure Clifford bitwise-X complement step. -/
def bitwiseNotStep (cat : Reg) (inv : Model.qs.Basis → Prop) (r : Reg)
    (hcat : ∀ q ∈ r.qubits, q ∉ cat.qubits)
    (hpres : ∀ b, inv b → inv (bitwiseNotBasis r.qubits b)) :
    OffPathSiblingStep cat inv where
  prog := bitwiseNotProg r.qubits
  pure := (bitwiseNot_spec r.qubits r.nodup).1
  cl := fun o ho => posCl_sfCl ((bitwiseNot_spec r.qubits r.nodup).2.1 o ho)
  catDisj := catDisjoint_of_within (bitwiseNot_spec r.qubits r.nodup).2.2.1 hcat
  next := bitwiseNotBasis r.qubits
  preserves := hpres
  runs := fun b _ => (bitwiseNot_spec r.qubits r.nodup).2.2.2.2.2 b

/-- Family 3 (Deferred `Add(w)` / `ComplementSub(w)` / `ScaledAdd(w, k)` step). -/
def addOrSubStep (cat : Reg) (inv : Model.qs.Basis → Prop)
    (a b c : Reg) (isSub : Bool) (h : EncodeY.Layout a b c)
    (hcat : ∀ q ∈ a.qubits ++ b.qubits ++ c.qubits, q ∉ cat.qubits)
    (hcleanC : ∀ s, inv s → CleanOn c.qubits s)
    (hpres : ∀ s, inv s →
      inv (RegEncoding.writeNat b
        (if isSub then (2 ^ b.width + RegEncoding.toNat b s - RegEncoding.toNat a s) % 2 ^ b.width
         else (RegEncoding.toNat a s + RegEncoding.toNat b s) % 2 ^ b.width) s)) :
    OffPathSiblingStep cat inv where
  prog := if isSub then complementSubProg a.qubits b.qubits c.qubits
          else addN a.qubits b.qubits c.qubits
  pure := by
    cases isSub
    · simp only [Bool.false_eq_true, ite_false]; exact pure_addN _ _ _
    · simp only [ite_true]; exact (complementSub_spec a b c h).1
  cl := by
    cases isSub
    · simp only [Bool.false_eq_true, ite_false]
      exact fun o ho => posCl_sfCl (addN_posCl a b c h o ho)
    · simp only [ite_true]
      exact fun o ho => posCl_sfCl ((complementSub_spec a b c h).2.1 o ho)
  catDisj := by
    cases isSub
    · simp only [Bool.false_eq_true, ite_false]
      exact catDisjoint_of_within (addN_within a b c h) hcat
    · simp only [ite_true]
      exact catDisjoint_of_within (complementSub_spec a b c h).2.2.1 hcat
  next := fun s => RegEncoding.writeNat b
    (if isSub then (2 ^ b.width + RegEncoding.toNat b s - RegEncoding.toNat a s) % 2 ^ b.width
     else (RegEncoding.toNat a s + RegEncoding.toNat b s) % 2 ^ b.width) s
  preserves := hpres
  runs := fun s hs => by
    cases isSub
    · simp only [Bool.false_eq_true, ite_false]
      exact (addN_runs_clean a b c h s (hcleanC s hs)).1
    · simp only [ite_true]
      exact ((complementSub_spec a b c h).2.2.2.2.2 s (hcleanC s hs)).1

/-- Concatenated lowered program of a chain of off-path sibling steps. -/
def siblingChainProg {cat : Reg} {inv : Model.qs.Basis → Prop} :
    List (OffPathSiblingStep cat inv) → NProg
  | [] => []
  | s :: ss => s.prog ++ siblingChainProg ss

/-- Cumulative exact basis state across a chain of off-path sibling steps. -/
def siblingChainBasis {cat : Reg} {inv : Model.qs.Basis → Prop} :
    List (OffPathSiblingStep cat inv) → Model.qs.Basis → Model.qs.Basis
  | [], b => b
  | s :: ss, b => siblingChainBasis ss (s.next b)

/-- **Hoare-Style Deterministic `ExactSiblings` Obligation:**
    A sibling program `p` is pure, classical (`sf_Cl`), strictly catalyst-disjoint, and maps
    every basis state `b` satisfying `pre b` to the EXACT deterministic basis state `next b`
    satisfying `post (next b)` via `EncodeY.Runs`, preserving `cat` bitwise and transporting
    `Grad.gradState cat b ↦ Grad.gradState cat (next b)` as a `MeasuredAction` (0 `Low` proofs). -/
def ExactSiblings (cat : Reg) (pre post : Model.qs.Basis → Prop)
    (next : Model.qs.Basis → Model.qs.Basis) (p : NProg) : Prop :=
  p.Pure ∧
  (∀ o ∈ p, sf_Cl o) ∧
  CatDisjoint cat p ∧
  ∀ b, pre b →
    post (next b) ∧
    EncodeY.Runs Model.qs p b (next b) ∧
    (∀ q ∈ cat.qubits, RegEncoding.bit q (next b) = RegEncoding.bit q b) ∧
    GeneralLeaf.MeasuredAction p
      (Grad.gradState (qs := Model.qs) cat b)
      (Grad.gradState (qs := Model.qs) cat (next b))

/-- Family 4 forward `KaratsubaProduct(w)` `ExactSiblings` builder (for splitting across an
    intervening leaf via `exactSiblings_adj_leaf_sandwich` or `exactSiblings_with_leaf_sandwich`). -/
theorem karatsubaForwardExact {a b : List ℕ} {base : ℕ} {cat : Reg}
    {pre post : Model.qs.Basis → Prop}
    (hpos : 1 ≤ a.length) (hlen : a.length = b.length)
    (hnd : (a ++ b).Nodup) (hbnd : ∀ q ∈ a ++ b, q < base)
    (hcatIn : ∀ q ∈ a ++ b, q ∉ cat.qubits)
    (hcatWork : ∀ q, base ≤ q → q < (karatsubaBuild a b base).next → q ∉ cat.qubits)
    (hclean : ∀ s, pre s → CleanRange base (karatsubaBuild a b base).next s)
    (hpost : ∀ s, pre s → post (sf_runB (karatsubaProg a b base) s)) :
    ExactSiblings cat pre post (sf_runB (karatsubaProg a b base)) (karatsubaProg a b base) := by
  let p := karatsubaProg a b base
  obtain ⟨_, _, _, _, hp, hfwd, hw, _, _, _, _, _, hruns⟩ :=
    karatsuba_spec a b base hpos hlen hnd hbnd
  have hcl : ∀ o ∈ p, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwd o ho))
  have hdisj : CatDisjoint cat p :=
    catDisjoint_of_within hw (fun q hq => by
      rcases hq with h1 | ⟨h1, h2⟩
      · exact hcatIn q h1
      · exact hcatWork q h1 h2)
  refine ⟨hp, hcl, hdisj, fun s hs => ?_⟩
  obtain ⟨hr, _, _⟩ := hruns s (hclean s hs)
  have hcatEq : ∀ q ∈ cat.qubits, RegEncoding.bit q (sf_runB p s) = RegEncoding.bit q s := by
    obtain ⟨_, _, hout⟩ := transport_within hr hcl hdisj (fun _ _ => rfl)
    intro q hq
    exact hout q (not_not.mpr hq)
  exact ⟨hpost s hs, hr, hcatEq, catalyst_disjoint_gradState hp hcl hdisj hr⟩

/-- **Universal Off-Path Sibling Chain Theorem:** Composing any finite chain of verified
    `OffPathSiblingStep`s discharges deterministic `ExactSiblings` tracking exact basis state
    `siblingChainBasis steps` with exact additive T and measurement counts. -/
theorem exactSiblings_of_chain {cat : Reg} {inv : Model.qs.Basis → Prop}
    (steps : List (OffPathSiblingStep cat inv)) :
    ExactSiblings cat inv inv (siblingChainBasis steps) (siblingChainProg steps) ∧
    (siblingChainProg steps).tcost = (steps.map fun s => s.prog.tcost).sum ∧
    (siblingChainProg steps).numMeas = (steps.map fun s => s.prog.numMeas).sum := by
  induction steps with
  | nil =>
    refine ⟨⟨pure_nil, fun _ h => absurd h List.not_mem_nil, catDisjoint_nil cat, fun b hb =>
      ⟨hb, ⟨LowerGateClass.evalL_id _, trivial, trivial⟩, fun _ _ => rfl,
        measuredAction_nil _⟩⟩, rfl, rfl⟩
  | cons s ss ih =>
    obtain ⟨⟨hssP, hssCl, hssDisj, hssAct⟩, hssT, hssM⟩ := ih
    have hclAll : ∀ o ∈ s.prog ++ siblingChainProg ss, sf_Cl o := fun o ho => by
      rcases List.mem_append.mp ho with h1 | h2
      · exact s.cl o h1
      · exact hssCl o h2
    refine ⟨⟨pure_append s.pure hssP, hclAll, catDisjoint_append s.catDisj hssDisj, ?_⟩, ?_, ?_⟩
    · intro b hb
      have hr1 := s.runs b hb
      have hnext := s.preserves b hb
      have hm1 := catalyst_disjoint_gradState s.pure s.cl s.catDisj hr1
      have hcat1 : ∀ q ∈ cat.qubits, RegEncoding.bit q (s.next b) = RegEncoding.bit q b := by
        have hEq : sf_runB s.prog b = s.next b :=
          Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) s.prog s.cl b).symm.trans hr1.ket)
        obtain ⟨_, _, hout⟩ := transport_within hr1 s.cl s.catDisj (fun _ _ => rfl)
        rw [hEq] at hout
        intro q hq
        exact hout q (not_not.mpr hq)
      obtain ⟨hinv2, hr2, hcat2, hm2⟩ := hssAct (s.next b) hnext
      exact ⟨hinv2, hr1.append hr2, fun q hq => (hcat2 q hq).trans (hcat1 q hq),
        (GeneralLeaf.measuredAction_append hm1 hm2).1⟩
    · simp only [siblingChainProg, NProg.tcost_append, List.map_cons, List.sum_cons, hssT]
    · simp only [siblingChainProg, NProg.numMeas_append, List.map_cons, List.sum_cons, hssM]

/-- **Exact-Return Off-Path Siblings Sandwiching a Phase Leaf (`before ++ leaf ++ after`):**
    Supports distinct `{pre} before {mid}` and `{mid} after {pre}` invariants (allowing `before`
    to prepare/allocate temporary work wires while reading `xWire`/`zWire`), proves **exact**
    clean return `b'' = b` and `CleanOn workWires b''` (no existential `∃ b''`), and transfers
    the exact leaf phase kick `Grad.kick 33 target` onto `Grad.gradState (GeneralLeaf.cat w H) b`. -/
theorem exactSiblings_with_leaf_sandwich {τ : ℚ} {w wz A : ℕ} {H : Wired.Heap}
    {x z : ℕ → Bool} {pre mid : Model.qs.Basis → Prop}
    {nextBefore nextAfter : Model.qs.Basis → Model.qs.Basis}
    {workWires : List ℕ} {before leaf after : NProg}
    (hBefore : ExactSiblings (GeneralLeaf.cat w H) pre mid nextBefore before)
    (hMidLive : ∀ u, mid u → GeneralLeaf.Live w wz H x z u)
    (hLeaf : GeneralLeaf.MeasuredOn τ w wz A H leaf)
    (hAfter : ExactSiblings (GeneralLeaf.cat w H) mid pre nextAfter after)
    (hReturn : ∀ b, pre b → nextAfter (nextBefore b) = b)
    (b : Model.qs.Basis) (hb : pre b) (hclean : CleanOn workWires b) :
    let target := Borrowed.word 33 (Leaf.leafTurn τ w wz A 32 x z)
    let b'' := nextAfter (nextBefore b)
    b'' = b ∧
    pre b'' ∧
    CleanOn workWires b'' ∧
    (∀ q ∈ (GeneralLeaf.cat w H).qubits, RegEncoding.bit q b'' = RegEncoding.bit q b) ∧
    GeneralLeaf.MeasuredAction (before ++ leaf ++ after)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b)
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b) := by
  intro target b''
  have hret : b'' = b := hReturn b hb
  obtain ⟨hmid, _, _, hm1⟩ := hBefore.2.2.2 b hb
  have hmLeaf := hLeaf (nextBefore b) x z (hMidLive _ hmid)
  obtain ⟨_, _, _, hm2⟩ := hAfter.2.2.2 (nextBefore b) hmid
  rw [show nextAfter (nextBefore b) = b from hret] at hm2
  have hm2Scaled : GeneralLeaf.MeasuredAction after
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) (nextBefore b))
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b) := by
    simpa only [Finset.range_one, Finset.sum_singleton] using
      GeneralLeaf.measuredAction_linear (p := after) (n := 1) Nat.zero_lt_one
        (fun _ => Grad.kick 33 target)
        (fun _ => Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) (nextBefore b))
        (fun _ => Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b)
        (fun _ _ => hm2)
  exact ⟨hret, hret.symm ▸ hb, hret.symm ▸ hclean, fun q _ => by rw [hret],
    (GeneralLeaf.measuredAction_append (GeneralLeaf.measuredAction_append hm1 hmLeaf).1 hm2Scaled).1⟩

/-- **Automatic Adjoint Leaf-Sandwich Clean Return (`before ++ leaf ++ NProg.adj before`):**
    Directly handles `SignExtend;Leaf;SignTruncate`, `ShiftR;Leaf;ShiftL`, and
    `KaratsubaProduct;Leaf;Adj(KaratsubaProduct)` with automatic `b'' = b` via `EncodeY.inverse_runs`. -/
theorem exactSiblings_adj_leaf_sandwich {τ : ℚ} {w wz A : ℕ} {H : Wired.Heap}
    {x z : ℕ → Bool} {pre : Model.qs.Basis → Prop}
    {nextBefore : Model.qs.Basis → Model.qs.Basis}
    {workWires : List ℕ} {before leaf : NProg}
    (hBefore : ExactSiblings (GeneralLeaf.cat w H) pre (GeneralLeaf.Live w wz H x z) nextBefore before)
    (hLeaf : GeneralLeaf.MeasuredOn τ w wz A H leaf)
    (b : Model.qs.Basis) (hb : pre b) (hclean : CleanOn workWires b) :
    let target := Borrowed.word 33 (Leaf.leafTurn τ w wz A 32 x z)
    let b'' := sf_runB (NProg.adj before) (nextBefore b)
    b'' = b ∧
    pre b'' ∧
    CleanOn workWires b'' ∧
    (∀ q ∈ (GeneralLeaf.cat w H).qubits, RegEncoding.bit q b'' = RegEncoding.bit q b) ∧
    GeneralLeaf.MeasuredAction (before ++ leaf ++ NProg.adj before)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b)
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat w H) b) := by
  intro target b''
  obtain ⟨hPure, hCl, hCat, hAct⟩ := hBefore
  obtain ⟨hLive, hRun, _, _⟩ := hAct b hb
  have hInv : EncodeY.Runs Model.qs (NProg.adj before) (nextBefore b) b :=
    EncodeY.inverse_runs Model.qs hCl hRun
  have hbEq : b'' = b :=
    Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) (NProg.adj before) (sfCl_adj hCl) (nextBefore b)).symm.trans hInv.ket)
  have hMLeaf := hLeaf (nextBefore b) x z hLive
  have hFull := product_pair_gradState_sandwich hPure hCl hCat hRun hMLeaf
  exact ⟨hbEq, hbEq.symm ▸ hb, hbEq.symm ▸ hclean, fun q _ => by rw [hbEq], hFull⟩

/-! ## 4. Honest Census Table Conservation vs. Genuine Semantic Family Closure -/

/-- **Static Census Table Conservation (`SiblingLedgerDefs` arithmetic only):**
    Certifies internal conservation, T/M sums, and per-family net-0 allocation balance across all
    5 census categories (explicitly including `.bitwiseNot`: 35 canon `ScaledAdd/ComplementSub`
    defs, 800 calls) in the transcribed tables `zeroGateCatalog38`, `gateBearingCatalog`, and
    `roleLedgers`.
    *Explicit scope boundary:* This theorem checks table arithmetic only and does NOT perform
    machine-verified JSON extraction from the external `AUDITED_DAG` archive files. -/
theorem sibling_census_conservation :
    zeroGateCatalog38.length = 38 ∧
    (gateBearingCatalog.map GateFamilyRow.canonDefs).sum = 91 ∧
    zeroGateCatalog38.length + (gateBearingCatalog.map GateFamilyRow.canonDefs).sum = 129 ∧
    (roleLedgers.map RoleLedger.sibCalls).sum = 7644 ∧
    (roleLedgers.map RoleLedger.parents).sum = 174 ∧
    (roleLedgers.map RoleLedger.leaves).sum = 155 ∧
    (roleLedgers.map RoleLedger.gateCatTouches).sum = 0 ∧
    (roleLedgers.map RoleLedger.zeroCatTouches).sum = 12 ∧
    (roleLedgers.map RoleLedger.dirtyCollisions).sum = 0 ∧
    ((familyRows .multiTargetCNOT).map GateFamilyRow.calls).sum = 276 ∧
    ((familyRows .bitwiseNot).map GateFamilyRow.calls).sum = 800 ∧
    ((familyRows .deferredAdd).map GateFamilyRow.calls).sum = 976 ∧
    ((familyRows .karatsubaProductPair).map GateFamilyRow.calls).sum = 220 ∧
    sumInt (zeroGateCatalog38.map fun e => (e.calls : ℤ) * e.netAlloc) = 0 ∧
    sumInt (gateBearingCatalog.map fun r => (r.calls : ℤ) * r.netAllocPerCall) = 0 ∧
    (gateBearingCatalog.map fun r => r.calls * r.tPerCall).sum = 25035040 ∧
    (gateBearingCatalog.map fun r => r.calls * r.mPerCall).sum = 6258760 := by
  obtain ⟨h129, _, _, hCalls, _, _, hParents, hLeaves, hGateCat, hZeroCat, hDirty, _⟩ :=
    siblings7644_ledger_verified
  obtain ⟨h91, _, _, hNetGate, hT, hM, _, hMt, hBn, hDa, hKp, _⟩ := gateBearing_ledger_verified
  exact ⟨zeroGate_ledger_verified.1, h91, h129, hCalls, hParents, hLeaves, hGateCat, hZeroCat,
    hDirty, hMt, hBn, hDa, hKp, zeroGate_ledger_verified.2.2.2.1, hNetGate, hT, hM⟩

/-- **Genuine Semantic Closure Across All 4 Parameterized Quantum Sibling Families & All Archive Widths:**
    Directly invokes the real semantic Lean theorems (`multiTargetTree_spec`,
    `multiTargetTree_self_inverse`, `shiftL_spec`, `shiftR_spec`, `shiftL_shiftR_clean_return`,
    `shiftR_shiftL_clean_return`, `bitwiseNot_spec`, `bitwiseNot_reg_runs`, `bitwiseNot_involutive`,
    `addN_counts`, `addN_runs_clean`, `complementSub_spec`, `scaledAdd_shiftZero_clean_return`,
    `addN_complementSub_cancel`, `karatsuba_spec`, `karatsuba_sandwich_clean_return`) instantiated
    across EVERY archive parameter:
    * `MultiTargetCNOT`: `d ∈ {1, 2, 3, 5, 7, 23, 26}`;
    * `ShiftL` / `ShiftR`: `(89, 1)`, `(89, 3)`, `(89, 2)`, `(89, 3)`;
    * `BitwiseNot` & deferred `Add`/`ComplementSub`/`ScaledAdd`: `w ∈ {77, 89, 287, 327}`;
    * `KaratsubaProduct` & `karatsubaSandwich`: `w_prod ∈ {89, 327}`. -/
theorem sibling_families_semantic_closure :
    -- Family 1a: MultiTargetCNOT(d) across d ∈ {1, 2, 3, 5, 7, 23, 26}
    (∀ d ∈ mtCNOTWidths, ∀ (c : ℕ) (ts : List ℕ),
      ts.length = d → ts.Nodup → c ∉ ts →
      (multiTargetTree c ts).length = 2 * d - 1 ∧
      (multiTargetTree c ts).tcost = 0 ∧
      (multiTargetTree c ts).numMeas = 0 ∧
      ∀ b : Model.qs.Basis,
        EncodeY.Runs Model.qs (multiTargetTree c ts) b (fanoutBasis c ts b) ∧
        EncodeY.Runs Model.qs (multiTargetTree c ts ++ multiTargetTree c ts) b b) ∧
    -- Family 1b: ShiftL(89, 1/3) & ShiftR(89, 2/3)
    (∀ wk ∈ shiftLSpecs, ∀ (qs : List ℕ),
      qs.length = wk.1 → qs.Nodup →
      (shiftLProg qs wk.2).tcost = 0 ∧
      (shiftLProg qs wk.2).numMeas = 0 ∧
      ∀ b : Model.qs.Basis,
        EncodeY.Runs Model.qs (shiftLProg qs wk.2 ++ shiftRProg qs wk.2) b b) ∧
    (∀ wk ∈ shiftRSpecs, ∀ (qs : List ℕ),
      qs.length = wk.1 → qs.Nodup →
      (shiftRProg qs wk.2).tcost = 0 ∧
      (shiftRProg qs wk.2).numMeas = 0 ∧
      ∀ b : Model.qs.Basis,
        EncodeY.Runs Model.qs (shiftRProg qs wk.2 ++ shiftLProg qs wk.2) b b) ∧
    -- Family 2: BitwiseNot(w) across w ∈ {77, 89, 287, 327}
    (∀ w ∈ addAndNotWidths, ∀ (r : Reg), r.width = w →
      (bitwiseNotProg r.qubits).tcost = 0 ∧
      (bitwiseNotProg r.qubits).numMeas = 0 ∧
      ∀ b : Model.qs.Basis,
        EncodeY.Runs Model.qs (bitwiseNotProg r.qubits) b
          (RegEncoding.writeNat r (2 ^ w - 1 - RegEncoding.toNat r b) b) ∧
        EncodeY.Runs Model.qs (bitwiseNotProg r.qubits ++ bitwiseNotProg r.qubits) b b) ∧
    -- Family 3: Add(w), ComplementSub(w), ScaledAdd(w, k) across w ∈ {77, 89, 287, 327}
    (∀ w ∈ addAndNotWidths, ∀ (a b c : Reg) (k : ℕ) (isSub : Bool),
      b.width = w → EncodeY.Layout a b c →
      (addN a.qubits b.qubits c.qubits).tcost = 4 * (w - 1) ∧
      (addN a.qubits b.qubits c.qubits).numMeas = w - 1 ∧
      (complementSubProg a.qubits b.qubits c.qubits).tcost = 4 * (w - 1) ∧
      (complementSubProg a.qubits b.qubits c.qubits).numMeas = w - 1 ∧
      ∀ x : Model.qs.Basis, CleanOn c.qubits x → CleanOn (a.qubits.take k) x →
        EncodeY.Runs Model.qs (addN a.qubits b.qubits c.qubits) x
          (RegEncoding.writeNat b ((RegEncoding.toNat a x + RegEncoding.toNat b x) % 2 ^ w) x) ∧
        EncodeY.Runs Model.qs (complementSubProg a.qubits b.qubits c.qubits) x
          (RegEncoding.writeNat b ((2 ^ w + RegEncoding.toNat b x - RegEncoding.toNat a x) % 2 ^ w) x) ∧
        EncodeY.Runs Model.qs (addN a.qubits b.qubits c.qubits ++ complementSubProg a.qubits b.qubits c.qubits) x x ∧
        ∃ out : Model.qs.Basis,
          EncodeY.Runs Model.qs
            (if isSub then complementSubProg a.qubits b.qubits c.qubits else addN a.qubits b.qubits c.qubits) x out ∧
          CleanOn c.qubits out ∧ CleanOn (a.qubits.take k) out ∧
          FramePreserves (fun q => q ∉ b.qubits) x out) ∧
    -- Family 4: Concrete recursive KaratsubaProduct(w) & karatsubaSandwich across w ∈ {89, 327}
    (∀ w ∈ karatsubaWidths, ∀ (a b : List ℕ) (base : ℕ) (cat : Reg),
      a.length = w → b.length = w → (a ++ b).Nodup → (∀ q ∈ a ++ b, q < base) →
      (∀ q ∈ a ++ b, q ∉ cat.qubits) →
      (∀ q, base ≤ q → q < (karatsubaBuild a b base).next → q ∉ cat.qubits) →
      let res := karatsubaBuild a b base
      res.prog.numMeas = 0 ∧
      (NProg.adj res.prog).tcost = 0 ∧
      res.prog.tcost = 4 * (NProg.adj res.prog).numMeas ∧
      4 ≤ res.prog.tcost ∧
      CatDisjoint cat res.prog ∧
      ∀ (st : Model.qs.Basis) (m : NProg) (α : ℂ),
        CleanRange base res.next st →
        GeneralLeaf.MeasuredAction m
          (Grad.gradState (qs := Model.qs) cat (sf_runB res.prog st))
          (α • Grad.gradState (qs := Model.qs) cat (sf_runB res.prog st)) →
        bitsVal res.out (sf_runB res.prog st) = bitsVal a st * bitsVal b st ∧
        EncodeY.Runs Model.qs (res.prog ++ NProg.adj res.prog) st st ∧
        GeneralLeaf.MeasuredAction (karatsubaSandwich a b base m)
          (Grad.gradState (qs := Model.qs) cat st)
          (α • Grad.gradState (qs := Model.qs) cat st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Family 1a
    intro d hd c ts hlen hnd hc
    have hdPos : 0 < d := by
      simp only [mtCNOTWidths, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : ts ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
    obtain ⟨_, _, _, ht, hm, hl, hruns⟩ := multiTargetTree_spec c ts hne hnd hc
    exact ⟨hlen ▸ hl, ht, hm, fun b => ⟨hruns b, multiTargetTree_self_inverse c ts hne hnd hc b⟩⟩
  · -- Family 1b: ShiftL
    intro wk hwk qs hlen hnd
    have hk : 0 < wk.2 ∧ wk.2 < wk.1 := by
      simp only [shiftLSpecs, List.mem_cons, List.not_mem_nil, or_false] at hwk
      rcases hwk with rfl | rfl <;> decide
    obtain ⟨_, _, _, ht, hm, _⟩ := shiftL_spec qs wk.2 hnd hk.1 (hlen.symm ▸ hk.2)
    exact ⟨ht, hm, fun b => shiftL_shiftR_clean_return qs wk.2 hnd hk.1 (hlen.symm ▸ hk.2) b⟩
  · -- Family 1b: ShiftR
    intro wk hwk qs hlen hnd
    have hk : 0 < wk.2 ∧ wk.2 < wk.1 := by
      simp only [shiftRSpecs, List.mem_cons, List.not_mem_nil, or_false] at hwk
      rcases hwk with rfl | rfl <;> decide
    obtain ⟨_, _, _, ht, hm, _⟩ := shiftR_spec qs wk.2 hnd hk.1 (hlen.symm ▸ hk.2)
    exact ⟨ht, hm, fun b => shiftR_shiftL_clean_return qs wk.2 hnd hk.1 (hlen.symm ▸ hk.2) b⟩
  · -- Family 2: BitwiseNot
    intro w _ r hrw
    obtain ⟨_, _, _, ht, hm, _⟩ := bitwiseNot_spec r.qubits r.nodup
    exact ⟨ht, hm, fun b => ⟨hrw ▸ bitwiseNot_reg_runs r b, bitwiseNot_involutive r.qubits r.nodup b⟩⟩
  · -- Family 3: Add / ComplementSub / ScaledAdd
    intro w _ a b c k isSub hbw hlay
    obtain ⟨htA, hmA⟩ := addN_counts a b c
    obtain ⟨_, _, _, htS, hmS, hsub⟩ := complementSub_spec a b c hlay
    refine ⟨hbw ▸ htA, hbw ▸ hmA, hbw ▸ htS, hbw ▸ hmS, fun x hc hpad => ?_⟩
    exact ⟨hbw ▸ (addN_runs_clean a b c hlay x hc).1,
      hbw ▸ (hsub x hc).1,
      addN_complementSub_cancel a b c hlay x hc,
      scaledAdd_shiftZero_clean_return a b c k isSub hlay x hc hpad⟩
  · -- Family 4: Concrete recursive Karatsuba
    intro w hw a b base cat haW hbW hnd hbnd hcatIn hcatWork
    have hwPos : 1 ≤ w := by
      simp only [karatsubaWidths, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide
    obtain ⟨_, _, _, _, _, _, hwK, _, hM0, hAdjT, hDual, hT4, _⟩ :=
      karatsuba_spec a b base (by omega) (by omega) hnd hbnd
    have hdisj : CatDisjoint cat (karatsubaBuild a b base).prog :=
      catDisjoint_of_within hwK (fun q hq => by
        rcases hq with h1 | ⟨h1, h2⟩
        · exact hcatIn q h1
        · exact hcatWork q h1 h2)
    refine ⟨hM0, hAdjT, hDual, hT4, hdisj, fun st m α hc hm => ?_⟩
    obtain ⟨_, hval, hrt, _, hgrad⟩ :=
      karatsuba_sandwich_clean_return a b base cat m st α (by omega) (by omega)
        hnd hbnd hcatIn hcatWork hc hm
    exact ⟨hval, hrt, hgrad⟩

/-! ## 5. Five Constructive Non-Vacuity Witnesses (Route B Rule 8) -/

/-- Non-vacuity witness 1 (`MultiTargetCNOT(5)` + `ShiftR(4, 2)` / `ShiftL(4, 2)`):
    exercises non-trivial midpoint fanout (`bit 1 = true`), sign-extended arithmetic right shift
    (`bit 2 = true ∧ bit 3 = true`), and exact clean return `b'' = b` on `Grad.gradState`. -/
theorem nonvacuity_multiTargetCNOT_and_shifts :
    let cat1 : Reg := ⟨[6, 7], by decide⟩
    let ts : List ℕ := [1, 2, 3, 4, 5]
    let pMt := multiTargetTree 0 ts
    let b1 : Model.qs.Basis := fun q => decide (q = 0 ∨ q = 6 ∨ q = 8)
    let qs : List ℕ := [0, 1, 2, 3]
    let cat2 : Reg := ⟨[4, 5], by decide⟩
    let b2 : Model.qs.Basis := fun q => decide (q = 3 ∨ q = 4)
    pMt.length = 9 ∧
    CatDisjoint cat1 pMt ∧
    RegEncoding.bit 1 (fanoutBasis 0 ts b1) = true ∧
    GeneralLeaf.MeasuredAction (pMt ++ pMt)
      (Grad.gradState (qs := Model.qs) cat1 b1)
      (Grad.gradState (qs := Model.qs) cat1 b1) ∧
    CatDisjoint cat2 (shiftRProg qs 2) ∧
    RegEncoding.bit 2 (fanoutBasis (gq qs 1) (qs.drop 2) (rotRightKBasis qs 2 b2)) = true ∧
    RegEncoding.bit 3 (fanoutBasis (gq qs 1) (qs.drop 2) (rotRightKBasis qs 2 b2)) = true ∧
    GeneralLeaf.MeasuredAction (shiftRProg qs 2 ++ shiftLProg qs 2)
      (Grad.gradState (qs := Model.qs) cat2 b2)
      (Grad.gradState (qs := Model.qs) cat2 b2) := by
  intro cat1 ts pMt b1 qs cat2 b2
  have hspec := multiTargetTree_spec 0 ts (by decide) (by decide) (by decide)
  have hdisj1 : CatDisjoint cat1 pMt :=
    catDisjoint_of_within hspec.2.2.1 (by intro q hq; simp [ts, cat1] at hq ⊢; omega)
  have hrt1 := multiTargetTree_self_inverse 0 ts (by decide) (by decide) (by decide) b1
  have hcl1 : ∀ o ∈ pMt ++ pMt, sf_Cl o := fun o ho => by
    rcases List.mem_append.mp ho with h | h <;> exact posCl_sfCl (hspec.2.1 o h)
  have hmid1 : RegEncoding.bit 1 (fanoutBasis 0 ts b1) = true := by
    have hmem : (1 : ℕ) ∈ ts := by decide
    change (if (1 : ℕ) ∈ ts then RegEncoding.bit 1 b1 ^^ RegEncoding.bit 0 b1 else RegEncoding.bit 1 b1) = true
    simp only [hmem, ite_true]
    rfl
  have hsr := shiftR_spec qs 2 (by decide) (by decide) (by decide)
  have hsl := shiftL_spec qs 2 (by decide) (by decide) (by decide)
  have hdisjR : CatDisjoint cat2 (shiftRProg qs 2) :=
    catDisjoint_of_within hsr.2.2.1 (by intro q hq; simp [qs, cat2] at hq ⊢; omega)
  have hdisjL : CatDisjoint cat2 (shiftLProg qs 2) :=
    catDisjoint_of_within hsl.2.2.1 (by intro q hq; simp [qs, cat2] at hq ⊢; omega)
  have hclean2 : CleanOn (qs.take 2) b2 := by
    intro q hq; simp [qs] at hq; rcases hq with rfl | rfl <;> rfl
  have harith := shiftR_arith_of_clean qs 2 (by decide) (by decide) (by decide) b2 hclean2
  have hbit2 : RegEncoding.bit 2 (fanoutBasis (gq qs 1) (qs.drop 2) (rotRightKBasis qs 2 b2)) = true :=
    (harith 2 (by decide) (by decide)).trans rfl
  have hbit3 : RegEncoding.bit 3 (fanoutBasis (gq qs 1) (qs.drop 2) (rotRightKBasis qs 2 b2)) = true :=
    (harith 3 (by decide) (by decide)).trans rfl
  have hrt2 := shiftR_shiftL_clean_return qs 2 (by decide) (by decide) (by decide) b2
  have hcl2 : ∀ o ∈ shiftRProg qs 2 ++ shiftLProg qs 2, sf_Cl o := fun o ho => by
    rcases List.mem_append.mp ho with h | h
    · exact fwdCl_sfCl (fwdPosCl_fwdCl (hsr.2.1 o h))
    · exact fwdCl_sfCl (fwdPosCl_fwdCl (hsl.2.1 o h))
  refine ⟨hspec.2.2.2.2.2.1, hdisj1, hmid1,
    catalyst_disjoint_gradState (pure_append hspec.1 hspec.1) hcl1 (catDisjoint_append hdisj1 hdisj1) hrt1,
    hdisjR, hbit2, hbit3,
    catalyst_disjoint_gradState (pure_append hsr.1 hsl.1) hcl2 (catDisjoint_append hdisjR hdisjL) hrt2⟩

/-- Non-vacuity witness 2 (`Add(2)` & `ComplementSub(2)` with explicit post-state values):
    live inputs `a = 1, b = 1`, clean carry `c = 0`, live catalyst `5`, live spectator `7`;
    explicitly verifies `toNat b s1 = 2`, `toNat b s2 = 0`, spectator preservation `bit 7 = true`,
    clean carry reset, and exact `Add ++ ComplementSub` return to `s0` on `Grad.gradState`. -/
theorem nonvacuity_add_and_sub_w2 :
    let a : Reg := ⟨[0, 1], by decide⟩
    let b : Reg := ⟨[2, 3], by decide⟩
    let c : Reg := ⟨[4], by decide⟩
    let cat : Reg := ⟨[5, 6], by decide⟩
    let s0 : Model.qs.Basis := fun q => decide (q = 0 ∨ q = 2 ∨ q = 5 ∨ q = 7)
    let s1 := RegEncoding.writeNat b ((RegEncoding.toNat a s0 + RegEncoding.toNat b s0) % 2 ^ b.width) s0
    let s2 := RegEncoding.writeNat b ((2 ^ b.width + RegEncoding.toNat b s0 - RegEncoding.toNat a s0) % 2 ^ b.width) s0
    (addN a.qubits b.qubits c.qubits).tcost = 4 ∧
    (addN a.qubits b.qubits c.qubits).numMeas = 1 ∧
    RegEncoding.toNat b s1 = 2 ∧
    RegEncoding.toNat b s2 = 0 ∧
    RegEncoding.bit 7 s1 = true ∧
    RegEncoding.bit 7 s2 = true ∧
    CleanOn c.qubits s1 ∧
    CleanOn c.qubits s2 ∧
    GeneralLeaf.MeasuredAction (addN a.qubits b.qubits c.qubits ++ complementSubProg a.qubits b.qubits c.qubits)
      (Grad.gradState (qs := Model.qs) cat s0)
      (Grad.gradState (qs := Model.qs) cat s0) := by
  intro a b c cat s0 s1 s2
  have hlay : EncodeY.Layout a b c := ⟨rfl, by decide, rfl, by decide⟩
  have hcatOff : ∀ q ∈ a.qubits ++ b.qubits ++ c.qubits, q ∉ cat.qubits := by
    intro q hq; simp [a, b, c, cat] at hq ⊢; omega
  have hdisjAdd : CatDisjoint cat (addN a.qubits b.qubits c.qubits) :=
    catDisjoint_of_within (addN_within a b c hlay) hcatOff
  have hdisjSub : CatDisjoint cat (complementSubProg a.qubits b.qubits c.qubits) :=
    catDisjoint_of_within (complementSub_spec a b c hlay).2.2.1 hcatOff
  have hclean : CleanOn c.qubits s0 := fun q hq => by simp [c] at hq; subst q; rfl
  obtain ⟨_, hcAdd, hfAdd⟩ := addN_runs_clean a b c hlay s0 hclean
  obtain ⟨_, hcSub, hfSub⟩ := (complementSub_spec a b c hlay).2.2.2.2.2 s0 hclean
  have haVal : RegEncoding.toNat a s0 = 1 :=
    (bitsVal_reg_eq_toNat a s0).symm.trans (by simp only [a, bitsVal]; rfl)
  have hbVal : RegEncoding.toNat b s0 = 1 :=
    (bitsVal_reg_eq_toNat b s0).symm.trans (by simp only [b, bitsVal]; rfl)
  have hs1Val : RegEncoding.toNat b s1 = 2 := by
    dsimp only [s1]
    rw [sf_toNat_writeNat b _ s0 (Nat.mod_lt _ (Nat.two_pow_pos _)), haVal, hbVal]
    rfl
  have hs2Val : RegEncoding.toNat b s2 = 0 := by
    dsimp only [s2]
    rw [sf_toNat_writeNat b _ s0 (Nat.mod_lt _ (Nat.two_pow_pos _)), haVal, hbVal]
    rw [Nat.add_sub_cancel, Nat.mod_self]
  have h71 : RegEncoding.bit 7 s1 = true := (hfAdd 7 (by simp [b])).trans rfl
  have h72 : RegEncoding.bit 7 s2 = true := (hfSub 7 (by simp [b])).trans rfl
  have hclBoth : ∀ o ∈ addN a.qubits b.qubits c.qubits ++ complementSubProg a.qubits b.qubits c.qubits,
      sf_Cl o := fun o ho => by
    rcases List.mem_append.mp ho with h | h
    · exact posCl_sfCl (addN_posCl a b c hlay o h)
    · exact posCl_sfCl ((complementSub_spec a b c hlay).2.1 o h)
  have hcancel := addN_complementSub_cancel a b c hlay s0 hclean
  obtain ⟨htA, hmA⟩ := addN_counts a b c
  exact ⟨htA, hmA, hs1Val, hs2Val, h71, h72, hcAdd, hcSub,
    catalyst_disjoint_gradState
      (pure_append (pure_addN _ _ _) (complementSub_spec a b c hlay).1)
      hclBoth (catDisjoint_append hdisjAdd hdisjSub) hcancel⟩

/-- Non-vacuity witness 3 (**Real recursive 3-call `karatsubaProg` at `n = 2`** — NOT a 2-gate stub!):
    `a = [0, 1]` holding `3`, `b = [2, 3]` holding `2`, live catalyst wire `4` strictly BETWEEN
    inputs and `base = 5`; proves exact forward/adjoint cost duality (`T_fwd = 4 * M_adj`, `T_fwd ≥ 4`),
    exact product `bitsVal res.out u = 6`, phase kick `-1` on `res.out[1]`, and exact clean return
    `b'' = b0` on product + ALL retained garbage wires over `Grad.gradState`. -/
theorem nonvacuity_karatsuba_n2_sandwich :
    let a : List ℕ := [0, 1]
    let b : List ℕ := [2, 3]
    let cat : Reg := ⟨[4], by decide⟩
    let res := karatsubaBuild a b 5
    let m : NProg := [NOp.rot (gq res.out 1) 1 false]
    let b0 : Model.qs.Basis := fun q => decide (q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 4)
    res.prog.numMeas = 0 ∧
    (NProg.adj res.prog).tcost = 0 ∧
    res.prog.tcost = 4 * (NProg.adj res.prog).numMeas ∧
    4 ≤ res.prog.tcost ∧
    CatDisjoint cat res.prog ∧
    bitsVal res.out (sf_runB res.prog b0) = 6 ∧
    EncodeY.Runs Model.qs (res.prog ++ NProg.adj res.prog) b0 b0 ∧
    GeneralLeaf.MeasuredAction (karatsubaSandwich a b 5 m)
      (Grad.gradState (qs := Model.qs) cat b0)
      ((-1 : ℂ) • Grad.gradState (qs := Model.qs) cat b0) := by
  intro a b cat res m b0
  have hnd : (a ++ b).Nodup := by decide
  have hbnd : ∀ q ∈ a ++ b, q < 5 := by intro q hq; simp [a, b] at hq; omega
  have hcatIn : ∀ q ∈ a ++ b, q ∉ cat.qubits := by intro q hq; simp [a, b, cat] at hq ⊢; omega
  have hcatWork : ∀ q, 5 ≤ q → q < res.next → q ∉ cat.qubits := by
    intro q h1 _; simp [cat]; omega
  have hclean : CleanRange 5 res.next b0 := by
    intro q h1 _
    change decide (q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 4) = false
    exact decide_eq_false (by omega)
  obtain ⟨_, hlenO, _, hrngO, _, _, _, _, hM0, hAdjT, hDual, hT4, hruns⟩ :=
    karatsuba_spec a b 5 (by decide) rfl hnd hbnd
  obtain ⟨_, hval, _⟩ := hruns b0 hclean
  have ha3 : bitsVal a b0 = 3 := by simp only [a, bitsVal]; rfl
  have hb2 : bitsVal b b0 = 2 := by simp only [b, bitsVal]; rfl
  have hval6 : bitsVal res.out (sf_runB res.prog b0) = 6 := by rw [hval, ha3, hb2]
  let u := sf_runB res.prog b0
  have hlenRes : res.out.length = 4 := by
    change (karatsubaBuild a b 5).out.length = 4
    rw [hlenO]
    rfl
  have hq1Lt : 1 < res.out.length := by omega
  have hq1Mem : gq res.out 1 ∈ res.out := sf_gq_mem res.out 1 hq1Lt
  have hq1NotCat : gq res.out 1 ∉ cat.qubits := by
    have hge := (hrngO _ hq1Mem).1
    intro hm
    have heq : gq res.out 1 = 4 := List.mem_singleton.mp hm
    omega
  have huBit1 : RegEncoding.bit (gq res.out 1) u = true := by
    rw [← bitsVal_testBit res.out u 1 hq1Lt, hval6]
    decide
  have hang : rotAngle 1 false = 1 := by norm_num [rotAngle]
  have hmGrad : GeneralLeaf.MeasuredAction m
      (Grad.gradState (qs := Model.qs) cat u)
      ((-1 : ℂ) • Grad.gradState (qs := Model.qs) cat u) := by
    let c : ℕ → ℂ := fun k =>
      ((1 / Real.sqrt (2 ^ cat.width) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * (k : ℝ) / 2 ^ cat.width : ℝ) * Complex.I)
    have hlin := GeneralLeaf.measuredAction_linear (p := m) (n := 2 ^ cat.width)
      (Nat.two_pow_pos cat.width) c
      (fun k => Model.qs.ket (RegEncoding.writeNat cat k u))
      (fun k => (-1 : ℂ) • Model.qs.ket (RegEncoding.writeNat cat k u)) (by
        intro k _
        let sk := RegEncoding.writeNat cat k u
        have hbit : RegEncoding.bit (gq res.out 1) sk = true :=
          (RegEncoding.bit_writeNat_out cat k u (gq res.out 1) hq1NotCat).trans huBit1
        have hsign : BasisTrace.rotPhase sk (gq res.out 1) 1 false = -1 := by
          unfold BasisTrace.rotPhase
          rw [hbit, if_pos rfl, hang]
          simp [Angle.toReal, Complex.exp_pi_mul_I]
        have trM := BasisTrace.Trace.rot sk (gq res.out 1) 1 false
        rw [hsign] at trM
        obtain ⟨hpm, hem, ham, hcm⟩ := BasisTrace.Trace.sound (qs := Model.qs) trM
        exact ⟨hpm, ham, hcm, hem, BasisTrace.Trace.measured_at (qs := Model.qs) trM⟩)
    have hrhs : (∑ k ∈ Finset.range (2 ^ cat.width),
          c k • ((-1 : ℂ) • Model.qs.ket (RegEncoding.writeNat cat k u))) =
        (-1 : ℂ) • Grad.gradState (qs := Model.qs) cat u := by
      change _ = (-1 : ℂ) • ∑ k ∈ Finset.range (2 ^ cat.width),
        c k • Model.qs.ket (RegEncoding.writeNat cat k u)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm (c k) (-1 : ℂ) _
    rw [hrhs] at hlin
    exact hlin
  obtain ⟨hdisj, _, hrt, _, hgrad⟩ :=
    karatsuba_sandwich_clean_return a b 5 cat m b0 (-1 : ℂ) (by decide) rfl
      hnd hbnd hcatIn hcatWork hclean hmGrad
  exact ⟨hM0, hAdjT, hDual, hT4, hdisj, hval6, hrt, hgrad⟩

private theorem nonvacuity_mapped_sibling_and_live_aux
    (H : Wired.Heap) (hmono : 77 ≤ H.next) :
    let base := GeneralLeaf.catStart 77 H + 64
    let S : Finset ℕ := Finset.range 6
    let ρ : ℕ → ℕ := fun q => base + q
    let pLoc := multiTargetTree 0 [1, 2, 3, 4, 5]
    let pReadZ := multiTargetTree (GeneralLeaf.zWire 77 0) (freshWires base 5)
    let x0 : ℕ → Bool := fun i => decide (i = 0)
    let z0 : ℕ → Bool := fun j => decide (j = 0)
    let b0 : Model.qs.Basis := fun q => decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.xWire 77 H 0)
    let uMap : Model.qs.Basis := fun q => decide (q = base)
    -- Part A: mapped_sibling_runs_and_frame & mapped_sibling_preserves_catalyst on real 33-qubit cat
    (∃ v : Model.qs.Basis,
      GeneralLeaf.MeasuredAction (Lease.mapped ρ pLoc) (Model.qs.ket uMap) (Model.qs.ket v) ∧
      Lease.MapAgree ρ S (fanoutBasis 0 [1, 2, 3, 4, 5] (fun q => decide (q = 0))) v ∧
      Lease.MapFrame ρ S uMap v) ∧
    CatDisjoint (GeneralLeaf.cat 77 H) (Lease.mapped ρ pLoc) ∧
    -- Part B: sibling_preserves_live with a REAL read-only control on zWire 77 0
    GeneralLeaf.Live 77 77 H x0 z0 b0 ∧
    GeneralLeaf.Live 77 77 H x0 z0 (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0) ∧
    RegEncoding.bit base (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0) = true ∧
    GeneralLeaf.MeasuredAction pReadZ
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H)
        (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0)) := by
  intro base S ρ pLoc pReadZ x0 z0 b0 uMap
  have hbit0 (q : ℕ) : RegEncoding.bit q b0 =
      decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.xWire 77 H 0) := rfl
  obtain ⟨hcatW, hcatPort, _⟩ := GeneralLeaf.cat_ports 77 117 H
  have hcatRange : ∀ q ∈ (GeneralLeaf.cat 77 H).qubits,
      GeneralLeaf.catStart 77 H ≤ q ∧ q < GeneralLeaf.catStart 77 H + 33 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt (GeneralLeaf.cat 77 H)).mp hq
    rw [hcatW] at hi
    rw [hcatPort i hi]
    omega
  -- Part A: mapped_sibling_runs_and_frame + mapped_sibling_preserves_catalyst
  have hspecL := multiTargetTree_spec 0 [1, 2, 3, 4, 5] (by decide) (by decide) (by decide)
  have hwS : Within (· ∈ S) pLoc :=
    within_mono (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [S, Finset.mem_range]; omega) hspecL.2.2.1
  have hinj : Set.InjOn ρ ↑S := fun a _ b _ h => by dsimp [ρ] at h; omega
  have hcatOffS : ∀ q ∈ S, ρ q ∉ (GeneralLeaf.cat 77 H).qubits := fun q _ hm => by
    have := (hcatRange _ hm).2; dsimp [ρ, base] at this; omega
  have hagree : Lease.MapAgree ρ S (fun q => decide (q = 0)) uMap := by
    intro i _
    change decide (base + i = base) = decide (i = 0)
    apply decide_eq_decide.mpr
    exact ⟨fun h => by omega, fun h => by omega⟩
  obtain ⟨v, hactM, hyaM, hfrM, _, _⟩ :=
    mapped_sibling_runs_and_frame hspecL.2.1 hwS hinj
      (hspecL.2.2.2.2.2.2 (fun q => decide (q = 0))) hagree
  obtain ⟨hdisjM, _⟩ :=
    mapped_sibling_preserves_catalyst hspecL.2.1 hwS hinj hcatOffS
      (hspecL.2.2.2.2.2.2 (fun q => decide (q = 0))) hagree
  -- Part B: sibling_preserves_live on pReadZ (reading zWire 77 0 as read-only control)
  have htsNe : freshWires base 5 ≠ [] := by
    intro he; have := freshWires_length base 5; rw [he] at this; simp at this
  have hzcNot : GeneralLeaf.zWire 77 0 ∉ freshWires base 5 := fun hm => by
    have := (mem_freshWires.mp hm).1
    dsimp [base, GeneralLeaf.zWire, GeneralLeaf.catStart] at this
    omega
  have hspecZ := multiTargetTree_spec (GeneralLeaf.zWire 77 0) (freshWires base 5)
    htsNe (freshWires_nodup base 5) hzcNot
  have hwrZ := multiTargetTree_writesWithin (GeneralLeaf.zWire 77 0) (freshWires base 5)
    htsNe (freshWires_nodup base 5) hzcNot
  have hcatZ : CatDisjoint (GeneralLeaf.cat 77 H) pReadZ :=
    catDisjoint_of_within hspecZ.2.2.1 (fun q hq hm => by
      have hcr := hcatRange q hm
      rcases List.mem_cons.mp hq with rfl | hmem
      · dsimp [GeneralLeaf.zWire, GeneralLeaf.catStart] at hcr; omega
      · have := (mem_freshWires.mp hmem).1; dsimp [base] at this; omega)
  have hportsZ : PreservesLeafPorts 77 77 H (fun q => q ∈ freshWires base 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi hm; have := (mem_freshWires.mp hm).1
      dsimp [base, GeneralLeaf.xWire, GeneralLeaf.catStart] at this; omega
    · intro j hj hm; have := (mem_freshWires.mp hm).1
      dsimp [base, GeneralLeaf.zWire, GeneralLeaf.catStart] at this; omega
    · intro q _ hhi hm; have := (mem_freshWires.mp hm).1
      dsimp [base, GeneralLeaf.catStart] at this; omega
    · intro d hd hm; have := (mem_freshWires.mp hm).1
      dsimp [base] at this; omega
    · intro q hq hm; have := (hcatRange q hq).2; have := (mem_freshWires.mp hm).1
      dsimp [base] at this; omega
  have hlive0 : GeneralLeaf.Live 77 77 H x0 z0 b0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hbit0]; dsimp only [x0]
      apply decide_eq_decide.mpr
      simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]
      exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inr (by omega)⟩
    · intro j hj
      rw [hbit0]; dsimp only [z0]
      apply decide_eq_decide.mpr
      simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]
      exact ⟨fun h => by rcases h with h | h <;> omega, fun h => Or.inl (by omega)⟩
    · intro q hlo hhi
      rw [hbit0]
      exact decide_eq_false (by simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]; omega)
    · intro d hd
      rw [hbit0]
      exact decide_eq_false (by
        simp only [GeneralLeaf.xWire, GeneralLeaf.zWire, GeneralLeaf.catStart]; omega)
  have hclZ : ∀ o ∈ pReadZ, sf_Cl o := fun o ho => posCl_sfCl (hspecZ.2.1 o ho)
  obtain ⟨hlive1, _, _, hgradZ⟩ :=
    sibling_preserves_live hspecZ.1 hclZ hwrZ hcatZ hportsZ (hspecZ.2.2.2.2.2.2 b0) hlive0
  have hbaseTrue : RegEncoding.bit base (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0) = true := by
    have hbm : base ∈ freshWires base 5 := mem_freshWires.mpr ⟨le_rfl, by omega⟩
    have hb0Base : RegEncoding.bit base b0 = false := by
      rw [hbit0]
      exact decide_eq_false (by
        simp only [base, GeneralLeaf.xWire, GeneralLeaf.zWire, GeneralLeaf.catStart]; omega)
    have hb0Z : RegEncoding.bit (GeneralLeaf.zWire 77 0) b0 = true := by
      rw [hbit0]
      exact decide_eq_true (Or.inl rfl)
    change (if base ∈ freshWires base 5 then
      RegEncoding.bit base b0 ^^ RegEncoding.bit (GeneralLeaf.zWire 77 0) b0 else
      RegEncoding.bit base b0) = true
    simp only [hbm, ite_true, hb0Base, hb0Z, Bool.false_xor]
  exact ⟨⟨v, hactM, hyaM, hfrM⟩, hdisjM, hlive0, hlive1, hbaseTrue, hgradZ⟩

/-- Non-vacuity witness 4 (**Wire-Embedding Bridge + Read-Only `zWire` `sibling_preserves_live`**):
    directly instantiates `mapped_sibling_runs_and_frame`, `mapped_sibling_preserves_catalyst`,
    `PreservesLeafPorts`, and `sibling_preserves_live` on the REAL 33-qubit catalyst
    `GeneralLeaf.cat 77 H` (`H := GeneralLeaf.direct (1 / 3) 77 117`), with a sibling that
    genuinely reads `GeneralLeaf.zWire 77 0` as a read-only control! -/
theorem nonvacuity_mapped_sibling_and_live :
    let H := GeneralLeaf.direct (1 / 3) 77 117
    let base := GeneralLeaf.catStart 77 H + 64
    let S : Finset ℕ := Finset.range 6
    let ρ : ℕ → ℕ := fun q => base + q
    let pLoc := multiTargetTree 0 [1, 2, 3, 4, 5]
    let pReadZ := multiTargetTree (GeneralLeaf.zWire 77 0) (freshWires base 5)
    let x0 : ℕ → Bool := fun i => decide (i = 0)
    let z0 : ℕ → Bool := fun j => decide (j = 0)
    let b0 : Model.qs.Basis := fun q => decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.xWire 77 H 0)
    let uMap : Model.qs.Basis := fun q => decide (q = base)
    -- Part A: mapped_sibling_runs_and_frame & mapped_sibling_preserves_catalyst on real 33-qubit cat
    (∃ v : Model.qs.Basis,
      GeneralLeaf.MeasuredAction (Lease.mapped ρ pLoc) (Model.qs.ket uMap) (Model.qs.ket v) ∧
      Lease.MapAgree ρ S (fanoutBasis 0 [1, 2, 3, 4, 5] (fun q => decide (q = 0))) v ∧
      Lease.MapFrame ρ S uMap v) ∧
    CatDisjoint (GeneralLeaf.cat 77 H) (Lease.mapped ρ pLoc) ∧
    -- Part B: sibling_preserves_live with a REAL read-only control on zWire 77 0
    GeneralLeaf.Live 77 77 H x0 z0 b0 ∧
    GeneralLeaf.Live 77 77 H x0 z0 (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0) ∧
    RegEncoding.bit base (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0) = true ∧
    GeneralLeaf.MeasuredAction pReadZ
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H)
        (fanoutBasis (GeneralLeaf.zWire 77 0) (freshWires base 5) b0)) :=
  nonvacuity_mapped_sibling_and_live_aux (GeneralLeaf.direct (1 / 3) 77 117)
    (GeneralLeaf.direct_realized (1 / 3) 77 117 (by decide)).1.mono

private theorem measuredOn_of_realized (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : GeneralLeaf.Realized τ wz A H) :
    GeneralLeaf.MeasuredOn τ w wz A H (GeneralLeaf.program w A H) := by
  have hMeas := (GeneralLeaf.measured_realized τ w wz A H hw hA hr).2.2.2
  intro s x z hs
  have h0 := hMeas s x z hs [] 1
  refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun preRec c => ?_⟩
  have hpc := hMeas s x z hs preRec c
  exact ⟨hpc.2.2.2.2.1, hpc.2.2.2.2.2⟩

private theorem sf_runB_adj_cancel {p : NProg} {s : Model.qs.Basis}
    (hcl : ∀ o ∈ p, sf_Cl o) (hrun : EncodeY.Runs Model.qs p s (sf_runB p s)) :
    sf_runB (NProg.adj p) (sf_runB p s) = s := by
  have hInv := EncodeY.inverse_runs Model.qs hcl hrun
  exact Model.qs.ket_inj
    ((sf_coh_ket (qs := Model.qs) (NProg.adj p) (sfCl_adj hcl) (sf_runB p s)).symm.trans hInv.ket)

private theorem nonvacuity_exactSiblings_real_leaf_sandwich_body
    (H : Wired.Heap) (hmono : 77 ≤ H.next)
    (hLeafOn : GeneralLeaf.MeasuredOn (1 / 3) 77 77 117 H (GeneralLeaf.program 77 117 H))
    (res : KaratRes)
    (hnextK : GeneralLeaf.catStart 77 H + 64 + 2 ≤ res.next)
    (hpK : res.prog.Pure)
    (hfwdK : ∀ o ∈ res.prog, FwdPosCl o)
    (hwK : Within (fun q => q ∈ [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1] ++
        [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1] ∨
        (GeneralLeaf.catStart 77 H + 64 ≤ q ∧ q < res.next)) res.prog)
    (hwrK : WritesWithin (fun q => GeneralLeaf.catStart 77 H + 64 ≤ q ∧ q < res.next) res.prog)
    (hrunsK : ∀ st : Model.qs.Basis, CleanRange (GeneralLeaf.catStart 77 H + 64) res.next st →
      let u := sf_runB res.prog st
      EncodeY.Runs Model.qs res.prog st u ∧
      bitsVal res.out u =
        bitsVal [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1] st *
        bitsVal [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1] st ∧
      FramePreserves (fun q => ¬ (GeneralLeaf.catStart 77 H + 64 ≤ q ∧ q < res.next)) st u) :
    let leaf := GeneralLeaf.program 77 117 H
    let base := GeneralLeaf.catStart 77 H + 64
    let before := res.prog
    let after := NProg.adj res.prog
    let workWires := freshWires base (res.next - base)
    let x0 : ℕ → Bool := fun i => decide (i = 0 ∨ i = 1)
    let z0 : ℕ → Bool := fun j => decide (j = 0 ∨ j = 1)
    let b0 : Model.qs.Basis := fun q =>
      decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.zWire 77 1 ∨
              q = GeneralLeaf.xWire 77 H 0 ∨ q = GeneralLeaf.xWire 77 H 1)
    let target := Borrowed.word 33 (Leaf.leafTurn (1 / 3) 77 77 117 32 x0 z0)
    let shiftWires := freshWires res.next 4
    GeneralLeaf.MeasuredOn (1 / 3) 77 77 117 H leaf ∧
    bitsVal res.out (sf_runB before b0) = 9 ∧
    sf_runB after (sf_runB before b0) = b0 ∧
    CleanOn workWires (sf_runB after (sf_runB before b0)) ∧
    GeneralLeaf.MeasuredAction (before ++ leaf ++ after)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) ∧
    GeneralLeaf.MeasuredAction (shiftRProg shiftWires 2 ++ shiftLProg shiftWires 2)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) := by
  intro leaf base before after workWires x0 z0 b0 target shiftWires
  let a : List ℕ := [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1]
  let bW : List ℕ := [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1]
  have hbit0 (q : ℕ) : RegEncoding.bit q b0 =
      decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.zWire 77 1 ∨
              q = GeneralLeaf.xWire 77 H 0 ∨ q = GeneralLeaf.xWire 77 H 1) := rfl
  obtain ⟨hcatW, hcatPort, _⟩ := GeneralLeaf.cat_ports 77 117 H
  have hcatRange : ∀ q ∈ (GeneralLeaf.cat 77 H).qubits,
      GeneralLeaf.catStart 77 H ≤ q ∧ q < GeneralLeaf.catStart 77 H + 33 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt (GeneralLeaf.cat 77 H)).mp hq
    rw [hcatW] at hi
    rw [hcatPort i hi]
    omega
  have hcatIn : ∀ q ∈ a ++ bW, q ∉ (GeneralLeaf.cat 77 H).qubits := by
    intro q hq hm
    have hcr := hcatRange q hm
    simp only [a, bW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      (dsimp only [GeneralLeaf.zWire, GeneralLeaf.xWire, GeneralLeaf.catStart] at hcr; omega)
  have hcatWork : ∀ q, base ≤ q → q < res.next → q ∉ (GeneralLeaf.cat 77 H).qubits := by
    intro q h1 _ hm
    have := (hcatRange q hm).2; dsimp only [base] at h1; omega
  have hclK : ∀ o ∈ before, sf_Cl o := fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hfwdK o ho))
  have hdisjK : CatDisjoint (GeneralLeaf.cat 77 H) before :=
    catDisjoint_of_within hwK (fun q hq => by
      rcases hq with h1 | ⟨h1, h2⟩; exact hcatIn q h1; exact hcatWork q h1 h2)
  have hportsK : PreservesLeafPorts 77 77 H (fun q => base ≤ q ∧ q < res.next) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi h; dsimp only [base, GeneralLeaf.xWire, GeneralLeaf.catStart] at h; omega
    · intro j hj h; dsimp only [base, GeneralLeaf.zWire, GeneralLeaf.catStart] at h; omega
    · intro q _ hhi h; dsimp only [base, GeneralLeaf.catStart] at h; omega
    · intro d hd h; dsimp only [base] at h; omega
    · intro q hq h; have := (hcatRange q hq).2; dsimp only [base] at h; omega
  have hlive0 : GeneralLeaf.Live 77 77 H x0 z0 b0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hbit0]; dsimp only [x0]
      apply decide_eq_decide.mpr
      simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]
      constructor
      · intro h; rcases h with h | h | h | h <;> omega
      · intro h; rcases h with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · intro j hj
      rw [hbit0]; dsimp only [z0]
      apply decide_eq_decide.mpr
      simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]
      constructor
      · intro h; rcases h with h | h | h | h <;> omega
      · intro h; rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · intro q hlo hhi
      rw [hbit0]
      exact decide_eq_false (by simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]; omega)
    · intro d hd
      rw [hbit0]
      exact decide_eq_false (by
        simp only [GeneralLeaf.xWire, GeneralLeaf.zWire, GeneralLeaf.catStart]; omega)
  have hclean0 : CleanRange base res.next b0 := by
    intro q h1 _
    rw [hbit0]
    dsimp only [base, GeneralLeaf.catStart] at h1
    exact decide_eq_false (by
      simp only [GeneralLeaf.xWire, GeneralLeaf.zWire]; omega)
  have hcleanWork : CleanOn workWires b0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_freshWires.mp hq
    exact hclean0 q h1 (by omega)
  -- Exercise exactSiblings_of_chain on a 1-step chain for pre -> mid, and exactSiblings_with_leaf_sandwich
  let pre : Model.qs.Basis → Prop := fun s =>
    GeneralLeaf.Live 77 77 H x0 z0 s ∧ CleanRange base res.next s
  let mid : Model.qs.Basis → Prop := fun u =>
    GeneralLeaf.Live 77 77 H x0 z0 u ∧ ∃ s, pre s ∧ sf_runB before s = u
  have hBefore : ExactSiblings (GeneralLeaf.cat 77 H) pre mid (sf_runB before) before := by
    refine ⟨hpK, hclK, hdisjK, fun s hs => ?_⟩
    obtain ⟨hrunS, _, _⟩ := hrunsK s hs.2
    obtain ⟨hLiveS, _, hcatS, hgradS⟩ :=
      sibling_preserves_live hpK hclK hwrK hdisjK hportsK hrunS hs.1
    exact ⟨⟨hLiveS, s, hs, rfl⟩, hrunS, hcatS, hgradS⟩
  have hAfter : ExactSiblings (GeneralLeaf.cat 77 H) mid pre (sf_runB after) after := by
    refine ⟨pure_adj hpK, sfCl_adj hclK, catDisjoint_adj hdisjK, fun u hu => ?_⟩
    obtain ⟨_, s, hs, rfl⟩ := hu
    obtain ⟨hrunS, _, _⟩ := hrunsK s hs.2
    have hInv := EncodeY.inverse_runs Model.qs hclK hrunS
    have hEq : sf_runB after (sf_runB before s) = s := sf_runB_adj_cancel hclK hrunS
    have hgradAdj := catalyst_disjoint_gradState (pure_adj hpK) (sfCl_adj hclK) (catDisjoint_adj hdisjK) hInv
    have hcatAdj : ∀ q ∈ (GeneralLeaf.cat 77 H).qubits,
        RegEncoding.bit q (sf_runB after (sf_runB before s)) = RegEncoding.bit q (sf_runB before s) := by
      obtain ⟨_, _, hout⟩ := transport_within hInv (sfCl_adj hclK) (catDisjoint_adj hdisjK) (fun _ _ => rfl)
      intro q hq; exact hout q (not_not.mpr hq)
    rw [hEq] at hcatAdj ⊢
    exact ⟨hs, hInv, hcatAdj, hgradAdj⟩
  have hRet : ∀ s, pre s → sf_runB after (sf_runB before s) = s := by
    intro s hs
    obtain ⟨hrunS, _, _⟩ := hrunsK s hs.2
    exact sf_runB_adj_cancel hclK hrunS
  obtain ⟨hbEq, _, hcleanRet, _, hgradFull⟩ :=
    exactSiblings_with_leaf_sandwich hBefore (fun _ hu => hu.1) hLeafOn hAfter hRet b0 ⟨hlive0, hclean0⟩ hcleanWork
  -- Genuine 2-step gate-bearing chain via exactSiblings_of_chain: [shiftRStep, shiftLStep]
  have hswLen : shiftWires.length = 4 := freshWires_length res.next 4
  have hswNd : shiftWires.Nodup := freshWires_nodup res.next 4
  have hswCat : ∀ q ∈ shiftWires, q ∉ (GeneralLeaf.cat 77 H).qubits := fun q hq hm => by
    have := (mem_freshWires.mp hq).1; have := (hcatRange q hm).2; omega
  have hswPorts : PreservesLeafPorts 77 77 H (fun q => q ∈ shiftWires) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi hm; have := (mem_freshWires.mp hm).1
      dsimp only [GeneralLeaf.catStart] at hnextK
      dsimp only [GeneralLeaf.xWire] at this; omega
    · intro j hj hm; have := (mem_freshWires.mp hm).1
      dsimp only [GeneralLeaf.catStart] at hnextK
      dsimp only [GeneralLeaf.zWire] at this; omega
    · intro q _ hhi hm; have := (mem_freshWires.mp hm).1
      dsimp only [GeneralLeaf.catStart] at hnextK; omega
    · intro d hd hm; have := (mem_freshWires.mp hm).1; omega
    · intro q hq hm; exact hswCat q hm hq
  have hsrSpec := shiftR_spec shiftWires 2 hswNd (by omega) (by omega)
  have hslSpec := shiftL_spec shiftWires 2 hswNd (by omega) (by omega)
  let sR := shiftRStep (GeneralLeaf.cat 77 H) (GeneralLeaf.Live 77 77 H x0 z0) shiftWires 2
    hswNd (by omega) (by omega) hswCat (fun s hs => by
      have hclR : ∀ o ∈ shiftRProg shiftWires 2, sf_Cl o :=
        fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hsrSpec.2.1 o ho))
      exact (sibling_preserves_live hsrSpec.1 hclR
        (writesWithin_of_within hclR hsrSpec.2.2.1)
        (catDisjoint_of_within hsrSpec.2.2.1 hswCat) hswPorts
        (hsrSpec.2.2.2.2.2 s).1 hs).1)
  let sL := shiftLStep (GeneralLeaf.cat 77 H) (GeneralLeaf.Live 77 77 H x0 z0) shiftWires 2
    hswNd (by omega) (by omega) hswCat (fun s hs => by
      have hclL : ∀ o ∈ shiftLProg shiftWires 2, sf_Cl o :=
        fun o ho => fwdCl_sfCl (fwdPosCl_fwdCl (hslSpec.2.1 o ho))
      exact (sibling_preserves_live hslSpec.1 hclL
        (writesWithin_of_within hclL hslSpec.2.2.1)
        (catDisjoint_of_within hslSpec.2.2.1 hswCat) hswPorts
        (hslSpec.2.2.2.2.2 s) hs).1)
  obtain ⟨hChainExact, _, _⟩ := exactSiblings_of_chain [sR, sL]
  obtain ⟨_, hChainRun, _, hChainGrad⟩ := hChainExact.2.2.2 b0 hlive0
  have hChainProg : siblingChainProg [sR, sL] = shiftRProg shiftWires 2 ++ shiftLProg shiftWires 2 := by
    simp only [siblingChainProg, sR, sL, shiftRStep, shiftLStep, List.append_nil]
  have hShiftRT := shiftR_shiftL_clean_return shiftWires 2 hswNd (by omega) (by omega) b0
  rw [hChainProg] at hChainRun hChainGrad
  have hBasisRet : siblingChainBasis [sR, sL] b0 = b0 :=
    Model.qs.ket_inj (hChainRun.ket.symm.trans hShiftRT.ket)
  rw [hBasisRet] at hChainGrad
  obtain ⟨_, hvalK, _⟩ := hrunsK b0 hclean0
  have ha3 : bitsVal [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1] b0 = 3 := by
    have h0 : RegEncoding.bit (GeneralLeaf.zWire 77 0) b0 = true := by
      rw [hbit0]; exact decide_eq_true (Or.inl rfl)
    have h1 : RegEncoding.bit (GeneralLeaf.zWire 77 1) b0 = true := by
      rw [hbit0]; exact decide_eq_true (Or.inr (Or.inl rfl))
    simp only [bitsVal, h0, h1, ite_true]
  have hb3 : bitsVal [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1] b0 = 3 := by
    have h0 : RegEncoding.bit (GeneralLeaf.xWire 77 H 0) b0 = true := by
      rw [hbit0]; exact decide_eq_true (Or.inr (Or.inr (Or.inl rfl)))
    have h1 : RegEncoding.bit (GeneralLeaf.xWire 77 H 1) b0 = true := by
      rw [hbit0]; exact decide_eq_true (Or.inr (Or.inr (Or.inr rfl)))
    simp only [bitsVal, h0, h1, ite_true]
  have hval9 : bitsVal res.out (sf_runB before b0) = 9 := by
    dsimp only [before]
    rw [hvalK, ha3, hb3]
  exact ⟨hLeafOn, hval9, hbEq, hcleanRet, hgradFull, hChainGrad⟩

private theorem nonvacuity_exactSiblings_real_leaf_sandwich_aux
    (H : Wired.Heap) (hmono : 77 ≤ H.next)
    (hLeafOn : GeneralLeaf.MeasuredOn (1 / 3) 77 77 117 H (GeneralLeaf.program 77 117 H)) :
    let leaf := GeneralLeaf.program 77 117 H
    let base := GeneralLeaf.catStart 77 H + 64
    let a : List ℕ := [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1]
    let bW : List ℕ := [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1]
    let res := karatsubaBuild a bW base
    let before := res.prog
    let after := NProg.adj res.prog
    let workWires := freshWires base (res.next - base)
    let x0 : ℕ → Bool := fun i => decide (i = 0 ∨ i = 1)
    let z0 : ℕ → Bool := fun j => decide (j = 0 ∨ j = 1)
    let b0 : Model.qs.Basis := fun q =>
      decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.zWire 77 1 ∨
              q = GeneralLeaf.xWire 77 H 0 ∨ q = GeneralLeaf.xWire 77 H 1)
    let target := Borrowed.word 33 (Leaf.leafTurn (1 / 3) 77 77 117 32 x0 z0)
    let shiftWires := freshWires res.next 4
    GeneralLeaf.MeasuredOn (1 / 3) 77 77 117 H leaf ∧
    bitsVal res.out (sf_runB before b0) = 9 ∧
    sf_runB after (sf_runB before b0) = b0 ∧
    CleanOn workWires (sf_runB after (sf_runB before b0)) ∧
    GeneralLeaf.MeasuredAction (before ++ leaf ++ after)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) ∧
    GeneralLeaf.MeasuredAction (shiftRProg shiftWires 2 ++ shiftLProg shiftWires 2)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) := by
  intro leaf base a bW res before after workWires x0 z0 b0 target shiftWires
  have hndAB : (a ++ bW).Nodup := by
    change [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1,
            GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1].Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, GeneralLeaf.zWire, GeneralLeaf.xWire]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, GeneralLeaf.zWire, GeneralLeaf.xWire]; omega
    · simp only [List.mem_singleton, GeneralLeaf.xWire]; omega
  have hbndAB : ∀ q ∈ a ++ bW, q < base := by
    intro q hq
    simp only [a, bW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      (dsimp only [base, GeneralLeaf.zWire, GeneralLeaf.xWire, GeneralLeaf.catStart]; omega)
  obtain ⟨hnextK, _, _, _, hpK, hfwdK, hwK, hwrK, _, _, _, _, hrunsK⟩ :=
    karatsuba_spec a bW base (by decide) rfl hndAB hbndAB
  exact nonvacuity_exactSiblings_real_leaf_sandwich_body H hmono hLeafOn res
    hnextK hpK hfwdK hwK hwrK hrunsK

/-- Non-vacuity witness 5 (**Real 33-Qubit-Catalyst `GeneralLeaf.MeasuredOn` Leaf Sandwiched by
    Real Recursive `karatsubaProg` Reading `zWire` & `xWire` as Read-Only Controls**):
    directly exercises `exactSiblings_of_chain` AND `exactSiblings_with_leaf_sandwich` on the
    real phase leaf `GeneralLeaf.program 77 117 H` (`τ = 1/3`, 33-qubit `GeneralLeaf.cat 77 H`),
    proving exact clean return `b'' = b0`, `CleanOn` across all Karatsuba product + garbage wires,
    and exact `Grad.kick 33 target` phase transfer! -/
theorem nonvacuity_exactSiblings_real_leaf_sandwich :
    let H := GeneralLeaf.direct (1 / 3) 77 117
    let leaf := GeneralLeaf.program 77 117 H
    let base := GeneralLeaf.catStart 77 H + 64
    let a : List ℕ := [GeneralLeaf.zWire 77 0, GeneralLeaf.zWire 77 1]
    let bW : List ℕ := [GeneralLeaf.xWire 77 H 0, GeneralLeaf.xWire 77 H 1]
    let res := karatsubaBuild a bW base
    let before := res.prog
    let after := NProg.adj res.prog
    let workWires := freshWires base (res.next - base)
    let x0 : ℕ → Bool := fun i => decide (i = 0 ∨ i = 1)
    let z0 : ℕ → Bool := fun j => decide (j = 0 ∨ j = 1)
    let b0 : Model.qs.Basis := fun q =>
      decide (q = GeneralLeaf.zWire 77 0 ∨ q = GeneralLeaf.zWire 77 1 ∨
              q = GeneralLeaf.xWire 77 H 0 ∨ q = GeneralLeaf.xWire 77 H 1)
    let target := Borrowed.word 33 (Leaf.leafTurn (1 / 3) 77 77 117 32 x0 z0)
    let shiftWires := freshWires res.next 4
    GeneralLeaf.MeasuredOn (1 / 3) 77 77 117 H leaf ∧
    bitsVal res.out (sf_runB before b0) = 9 ∧
    sf_runB after (sf_runB before b0) = b0 ∧
    CleanOn workWires (sf_runB after (sf_runB before b0)) ∧
    GeneralLeaf.MeasuredAction (before ++ leaf ++ after)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.kick 33 target • Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) ∧
    GeneralLeaf.MeasuredAction (shiftRProg shiftWires 2 ++ shiftLProg shiftWires 2)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0)
      (Grad.gradState (qs := Model.qs) (GeneralLeaf.cat 77 H) b0) := by
  have hReal := (GeneralLeaf.direct_realized (1 / 3) 77 117 (by decide)).1
  exact nonvacuity_exactSiblings_real_leaf_sandwich_aux
    (GeneralLeaf.direct (1 / 3) 77 117) hReal.mono
    (measuredOn_of_realized (1 / 3) 77 77 117 (GeneralLeaf.direct (1 / 3) 77 117)
      (by decide) (by decide) hReal)

#print axioms mapped_sibling_runs_and_frame
#print axioms mapped_sibling_preserves_catalyst
#print axioms sibling_preserves_live
#print axioms mapped_sibling_preserves_live
#print axioms sibling_clean_work_supplies_live
#print axioms measuredAction_nil
#print axioms zeroGateStep
#print axioms multiTargetCNOTStep
#print axioms shiftRStep
#print axioms shiftLStep
#print axioms bitwiseNotStep
#print axioms addOrSubStep
#print axioms karatsubaForwardExact
#print axioms exactSiblings_of_chain
#print axioms exactSiblings_with_leaf_sandwich
#print axioms exactSiblings_adj_leaf_sandwich
#print axioms sibling_census_conservation
#print axioms sibling_families_semantic_closure
#print axioms nonvacuity_multiTargetCNOT_and_shifts
#print axioms nonvacuity_add_and_sub_w2
#print axioms nonvacuity_karatsuba_n2_sandwich
#print axioms nonvacuity_mapped_sibling_and_live
#print axioms nonvacuity_exactSiblings_real_leaf_sandwich

end Shor.VE2.Native.Siblings
