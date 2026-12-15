import ForShor.Extensions.VE2.PulseCore
import ForShor.Extensions.VE2.LoweredU4Targets
import ForShor.Extensions.VE2.NativeU4
import ForShor.Extensions.VE2.Proofs.U4Step

/-! Flag and native helper return for arbitrary address, data, work and catalyst.
The disabled branch is still measured at all adjoints. -/

open Shor Shor.W1 Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout} {Ψ : MState qs}

private theorem xor_return (p : NProg) (f : ℕ) (x : qs.Basis) (hx : RegEncoding.bit f x = false)
    (v : Bool) (h : ∀ j : ℕ, j < 2 → AndOK p (qs.ket (sf_setq f j x)) ∧
      LowerGateClass.evalL p.coh (qs.ket (sf_setq f j x)) =
        qs.ket (sf_setq f (if j.testBit 0 != v then 1 else 0) x)) :
    let q := [NOp.x f, .h f] ++ p ++ [.h f,.x f]
    AndOK q (qs.ket x) ∧ LowerGateClass.evalL (NProg.coh q) (qs.ket x) =
      (if v then (-1 : ℂ) else 1) • qs.ket x := by
  have hx0 : sf_setq f 0 x = x := by
    change RegEncoding.writeNat _ _ _ = _
    rw [writeNat_qubitReg_zero_eq,hx]; rfl
  have hx1 : LowerGateClass.evalL (.X f) (qs.ket x) = qs.ket (sf_setq f 1 x) := by
    rw [evalL_X_flip]; simp [flipB,hx,sf_setq]
  have hx2 : LowerGateClass.evalL (.X f) (qs.ket (sf_setq f 1 x)) = qs.ket x := by
    rw [evalL_X_flip,flipB, (sf4_flag_facts (qs := qs) f x).2.2.1]
    exact congrArg qs.ket ((sf_setq_setq f 1 x).trans hx0)
  obtain ⟨_,h1,h2,h3⟩ := sf4_H_minus (qs := qs) f x
  have start : LowerGateClass.evalL (NProg.coh [.x f,.h f]) (qs.ket x) =
      sf_c • (qs.ket (sf_setq f 0 x) - qs.ket (sf_setq f 1 x)) := by
    simp only [NProg.coh,NOp.coh,LowerGateClass.evalL_seq,LowerGateClass.evalL_id,hx1,h1]
  obtain ⟨a0,e0⟩ := h 0 (by decide)
  obtain ⟨a1,e1⟩ := h 1 (by decide)
  dsimp only
  simp only [sf_andOK_append,sf_coh_append,start]
  constructor
  · refine ⟨⟨⟨trivial,trivial,trivial⟩,andOK_smul _ _ ?_⟩,trivial,trivial,trivial⟩
    rw [sub_eq_add_neg,← neg_one_smul ℂ]
    exact andOK_add _ a0 (andOK_smul _ _ a1)
  · have sub (g : LowGate) (a b : qs.State) : LowerGateClass.evalL g (a-b) =
        LowerGateClass.evalL g a - LowerGateClass.evalL g b := by
      rw [sub_eq_add_neg,← neg_one_smul ℂ,LowerGateClass.evalL_add,LowerGateClass.evalL_smul,
        neg_one_smul,sub_eq_add_neg]
    rw [LowerGateClass.evalL_smul, sub,e0,e1]
    simp only [NProg.coh,NOp.coh,LowerGateClass.evalL_seq,LowerGateClass.evalL_id]
    cases v
    · rw [show (if (0 : ℕ).testBit 0 != false then 1 else 0 : ℕ) = 0 by rfl,
        show (if (1 : ℕ).testBit 0 != false then 1 else 0 : ℕ) = 1 by rfl, h2,hx2]
      simp
    · rw [show (if (0 : ℕ).testBit 0 != true then 1 else 0 : ℕ) = 1 by rfl,
        show (if (1 : ℕ).testBit 0 != true then 1 else 0 : ℕ) = 0 by rfl, h3,
        ← neg_one_smul ℂ,LowerGateClass.evalL_smul,hx2]; rfl

private theorem body_xor (h : R.Shape) (x : qs.Basis) (hz : ∀ t ∈ R.hp.qubits, RegEncoding.bit t x = false) :
    ∃ v : Bool, ∀ j : ℕ, j < 2 →
      let p := u4BodyN R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
        ((R.hp.qubits.drop R.wc).take (R.wc-R.n-1)) ((R.hp.qubits.drop (2*R.wc-R.n-1)).take (3*R.wc-1))
      AndOK p (qs.ket (sf_setq R.flag j x)) ∧ LowerGateClass.evalL p.coh (qs.ket (sf_setq R.flag j x)) =
        qs.ket (sf_setq R.flag (if j.testBit 0 != v then 1 else 0) x) := by
  let dc : Reg := ⟨R.dc,(partitions h).1⟩
  let acc := R.hp.take R.wc
  let rp := (R.hp.drop R.wc).take (R.wc-R.n-1)
  let gh := (R.hp.drop (2*R.wc-R.n-1)).take (3*R.wc-1)
  have hw := wc_eq h
  have hp := h.hp
  have total : acc.qubits ++ rp.qubits ++ gh.qubits = R.hp.qubits.take 8270 := by
    change (R.hp.qubits.take R.wc ++ (R.hp.qubits.drop R.wc).take (R.wc-R.n-1)) ++
      (R.hp.qubits.drop (2*R.wc-R.n-1)).take (3*R.wc-1) = _
    rw [hw,h.n,← List.take_add]
    change R.hp.qubits.take 2079 ++ (R.hp.qubits.drop 2079).take 6191 = _
    rw [← List.take_add]
  have all : dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits =
      R.dc ++ R.work.qubits ++ R.hp.qubits.take 8270 := by
    rw [← total]; simp only [List.append_assoc]; rfl
  have nd : (dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup := by
    have hmain : (R.dc ++ R.work.qubits).Sublist R.mainQubits :=
      (((R.sub_dcw.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
        (List.sublist_append_left _ _))
    rw [all]; exact h.nodup.sublist (hmain.append (List.take_sublist _ _))
  have hd : dc.qubits.Disjoint (qubitReg R.flag).qubits := fun _ hm he =>
    (partitions h).2.1 ((List.mem_singleton.mp he) ▸ hm)
  have hwork : R.work.qubits.Disjoint (qubitReg R.flag).qubits := fun _ hm he =>
    (partitions h).2.2.1 ((List.mem_singleton.mp he) ▸ hm)
  have hf : R.flag ∉ dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits := by
    rw [all,List.mem_append,List.mem_append]
    exact fun a => a.elim (fun b => b.elim (partitions h).2.1 (partitions h).2.2.1)
      (fun b => offHP h R.flag_iface (List.mem_of_mem_take b))
  refine ⟨U4.u4Pred R.N R.m R.g (RegEncoding.toNat dc x) (RegEncoding.toNat R.work x),fun j hj => ?_⟩
  have zero (r : Reg) (hr : r.qubits ⊆ R.hp.qubits) : RegEncoding.toNat r (sf_setq R.flag j x) = 0 := by
    rw [sf_toNat_eq_zero_iff]
    intro t ht
    have ne : t ≠ R.flag := fun e => offHP h R.flag_iface (e ▸ hr ht)
    exact (bit_writeNat_qubitReg_ne ne _ x).trans (hz _ (hr ht))
  obtain ⟨he,ha⟩ := sf_NativeU4Spec qs R.n R.m R.N R.g dc R.work acc rp gh R.flag
    (by rw [h.N,h.n]; exact ifN_bits.2) (by rw [h.n]; decide) (by rw [h.m]; decide)
    (by change R.dc.length = _; rw [len_dc h,h.n]) (h.work.trans h.m.symm)
    (by change R.wc = _; rw [hw,h.n,h.g])
    (by unfold acc; rw [width_take,hw,h.n,h.g]; omega)
    (by unfold rp; rw [width_take,width_drop,hw,h.n,h.g]; omega)
    (by unfold gh; rw [width_take,width_drop,hw,h.n,h.g]; omega) nd hf (sf_setq R.flag j x)
    (zero _ (by intro t ht; exact List.mem_of_mem_take ht))
    (zero _ (by intro t ht; exact List.mem_of_mem_drop (List.mem_of_mem_take ht)))
    (zero _ (by intro t ht; exact List.mem_of_mem_drop (List.mem_of_mem_take ht)))
  refine ⟨ha,he.trans (congrArg qs.ket ?_)⟩
  unfold sf_setq
  rw [bit_writeNat_qubitReg_self _ _ hj,Lookup.toNat_writeNat_disjoint hd,Lookup.toNat_writeNat_disjoint hwork]
  exact sf_setq_setq' _ _ _ _

/-- Actual H and flag reset, before the invocation guard. -/
noncomputable def flagOut (R : RunLayout) (Ψ : MState qs) :=
  (MLowGateX.measureReset R.flag).eval ((MLowGateX.unitary (LowGate.H R.flag)).eval Ψ)

theorem u4_return (h : R.Shape) (i : ℕ) (hl : Len (R.oFlag i) Ψ) (hz : Z R.hp.qubits Ψ) :
    Z (idle R) ((R.u4P i).toX.eval Ψ) ∧ Len (R.oFlag i + 1) (flagOut R Ψ) ∧
    Z (idle R) (flagOut R Ψ) ∧ (∀ r, AndOK R.u4B (flagOut R Ψ r)) ∧
    (∀ r, ∀ t ∈ adjTargets R.u4B, ZeroAt t (flagOut R Ψ r)) := by
  let o := R.oFlag i
  let head : NProg := [.h R.flag,.meas R.flag]
  let Φ := head.toX.eval Ψ
  let f := fun r : Record => r.getD o false
  have hlen : Len (o+1) Φ := len_prog hl head
  have fresh : Z (idle R) Φ := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have c : Clean ∅ Ψ := by simp [Clean]
      exact (sound head (by rfl) c).2 _ (by simp [head,post,advance,NOp.qubits,resets])
    · apply keep_prog (hz t ht) head
      have he : t ≠ R.flag := fun e => offHP h R.flag_iface (e ▸ ht)
      simp [head,NOp.qubits,he]
  have act (x : qs.Basis) (hx : ∀ t ∈ idle R, RegEncoding.bit t x = false) :
      AndOK R.u4B (qs.ket x) ∧ ∃ a : ℂ, LowerGateClass.evalL R.u4B.coh (qs.ket x) = a • qs.ket x := by
    obtain ⟨v,hv⟩ := body_xor h x (fun _ hx' => hx _ (List.mem_cons_of_mem _ hx'))
    obtain ⟨ha,he⟩ := xor_return _ R.flag x (hx _ List.mem_cons_self) v hv
    exact ⟨ha,_,he⟩
  have hok : ∀ r, AndOK R.u4B (Φ r) := fun r => andOK_of_cc _ (fun x hx => (act x hx).1)
    (andOK_zero_of _ (act RegEncoding.zero (fun _ _ => RegEncoding.bit_zero _)).1) (fresh.span r)
  have eq : Φ = flagOut R Ψ := funext fun r => LowerGateClass.evalL_id _
  rw [← eq]
  refine ⟨?_,hlen,fresh,hok,fun r t ht => fresh _ (List.mem_cons_of_mem _ (u4B_adjTargets h _ ht)) r⟩
  obtain ⟨ea,eb⟩ := guardedAnd f o (fun _ _ hx => List.getD_append _ _ _ _ hx) R.u4B
    (pure_u4Block _ _ _ _ _ _ _ _ _ _) _ Φ (by omega : o < o+1) hlen (fun r _ _ => hok r)
    (fun r _ _ t ht => fresh _ (List.mem_cons_of_mem _ (u4B_adjTargets h _ ht)) r)
  change Z _ ((NProg.toX (head ++ NProg.when f R.u4B)).eval Ψ)
  rw [eval_append]
  apply branch (k := o+1) (n := R.u4B.numMeas) eb
  intro r z hr hy t ht
  rw [ea _ _ hr hy]
  split
  · refine CleanClosure.smul _ (cc_map_of_ket _ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _)
      (fun x hx => ?_) (fresh.span r))
    obtain ⟨a,e⟩ := (act x hx).2
    rw [e]; exact .smul _ (.ket _ (hx _ ht))
  · split
    · exact fresh _ ht r
    · exact CleanClosure.zero

theorem u4_keep (h : R.Shape) (i : ℕ) (hl : Len (R.oFlag i) Ψ) (hz : Z R.hp.qubits Ψ) :
    Z (idle R) ((R.u4P i).toX.eval Ψ) := (u4_return h i hl hz).1

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.u4_keep
