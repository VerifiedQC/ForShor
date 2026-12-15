import ForShor.Extensions.VE2.LoweredWinInv
import ForShor.Extensions.VE2.LoweredU4Targets
import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.Proofs.U4Circuit

/-! Agreement fields for the measured U4 guard, using the actual selected31
leases. The compact accumulator, pad and carries are distinct from the native
helper slices. Neither branch assumes an arithmetic relation on the data. -/

open Shor Shor.W1

namespace Shor.VE2.Native

open RunLayout

variable {qs : QSemantics} [RegEncoding qs.Basis] {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}

private def bothClean (qs : QSemantics) [RegEncoding qs.Basis] (R : RunLayout) (s : Setup η) (x : qs.Basis) :=
  RegEncoding.toNat R.hp x = 0 ∧ s.U4Clean qs x

private theorem keepClean {s : Setup η} {r : Reg}
    (hoff : r.qubits.Disjoint (R.hp.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits))
    (x : qs.Basis) (v : ℕ) (hx : bothClean qs R s x) : bothClean qs R s (RegEncoding.writeNat r v x) := by
  have same (z : Reg) (hz : z.qubits ⊆ R.hp.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) :
      RegEncoding.toNat z (RegEncoding.writeNat r v x) = RegEncoding.toNat z x :=
    sf_toNat_writeNat_disj _ _ _ _ (fun _ h h' => hoff h' (hz h))
  unfold bothClean Setup.U4Clean
  rw [same R.hp (by intro q h; simp [h]), same s.acc (by intro q h; simp [h]),
    same s.pad (by intro q h; simp [h]), same s.car (by intro q h; simp [h])]
  exact hx

private theorem catOff (h : R.Linked S) (hi : i < R.sched.length) :
    R.cat.qubits.Disjoint (R.hp.qubits ++ (S i).acc.qubits ++ (S i).pad.qubits ++ (S i).car.qubits) := by
  intro q hq hw
  simp only [List.mem_append] at hw
  rcases hw with ((hp | ha) | hp) | hc
  · exact hp_disj h.shape (List.mem_toFinset.mp (R.iface_sub (R.cat_iface hq))) hp
  all_goals
    apply (h.window i hi).separate (List.mem_append_left _ (List.mem_append_left _ hq))
    simp only [privateWires, List.mem_cons, List.mem_append]
    tauto

private theorem flagOff (h : R.Linked S) (hi : i < R.sched.length) :
    (qubitReg R.flag).qubits.Disjoint (R.hp.qubits ++ (S i).acc.qubits ++ (S i).pad.qubits ++ (S i).car.qubits) := by
  intro q hq hw
  simp only [qubitReg, Reg.singleton, List.mem_singleton] at hq
  subst q
  obtain ⟨u⟩ := (h.window i hi).signed
  have out := u.flag_out
  rw [← (h.window i hi).flag] at out
  have hp : R.flag ∉ R.hp.qubits := hp_disj h.shape (List.mem_toFinset.mp (R.iface_sub R.flag_iface))
  simp only [List.mem_append] at hw out
  tauto

variable [GateSemanticsFacts qs] [LowerGateClass qs]

omit [LowerGateClass qs] in
private theorem beforeBody (h : R.Linked S) (hi : i < R.sched.length) {φ : qs.State}
    (hc : CleanClosure (bothClean qs R (S i)) φ) :
    CleanClosure (bothClean qs R (S i)) (qs.eval (.H R.flag) (qs.eval (.X R.flag) φ)) := by
  have stable := keepClean (qs := qs) (flagOff h hi)
  have hx : CleanClosure (bothClean qs R (S i)) (qs.eval (.X R.flag) φ) := by
    refine cc_map_of_ket (qs.eval (.X R.flag)) (GateSemanticsCore.eval_add _) (GateSemanticsCore.eval_smul _) ?_ hc
    intro b hb
    rw [PauliXSemantics.eval_X_ket]
    exact .ket _ (stable _ _ hb)
  refine cc_map_of_ket (qs.eval (.H R.flag)) (GateSemanticsCore.eval_add _) (GateSemanticsCore.eval_smul _) ?_ hx
  intro b hb
  rw [HadamardSemantics.eval_H_ket]
  exact .smul _ (.add (.ket _ (stable _ _ hb)) (.smul _ (.ket _ (stable _ _ hb))))

omit [LowerGateClass qs] in
private theorem classicalSpec (h : R.Linked S) (hi : i < R.sched.length) :
    U4.SignedU4Spec qs (S i).sU4 R.N R.m R.g ((S i).w.env.data.grow 1) (S i).w.env.work R.flag
      ((S i).U4Clean qs) := by
  have w := h.window i hi
  obtain ⟨u⟩ := w.signed
  have hm : (S i).w.env.work.active.width = R.m := by rw [← w.work, h.shape.work, h.shape.m]
  rw [w.modulus, w.guardBits, w.flag, u.sU4_eq, ← hm]
  exact Shor.VE2.Reference.ve_p13_main qs _ u.n _ _ _ _ _ _ _ _ u.N_lt rfl u.dc_width
    u.acc_width u.pad_width u.car_width u.nodup u.flag_out

variable [MeasureClass qs]

private theorem bodyAgreement (hU : NativeU4Spec qs) (h : R.Linked S) (hi : i < R.sched.length)
    {φ : qs.State} (hc : CleanClosure (bothClean qs R (S i)) φ) :
    let p := u4BodyN R.n R.m R.N R.g R.dc R.work.qubits R.flag (R.hp.qubits.take R.wc)
      ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1)) ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1))
    LowerGateClass.evalL (NProg.coh p) φ = qs.eval (S i).sU4 φ ∧ AndOK p φ := by
  let s := S i
  let dc := (s.w.env.data.grow 1).active
  let acc := R.hp.take R.wc
  let rp := (R.hp.drop R.wc).take (R.wc - R.n - 1)
  let gh := (R.hp.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1)
  have w := h.window i hi
  have sh := h.shape
  have hw := wc_eq sh
  have hp := sh.hp
  have total : acc.qubits ++ rp.qubits ++ gh.qubits = R.hp.qubits.take 8270 := by
    change R.hp.qubits.take R.wc ++ (R.hp.qubits.drop R.wc).take (R.wc - R.n - 1) ++
      (R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1) = _
    rw [hw, sh.n, ← List.take_add]
    change R.hp.qubits.take 2079 ++ (R.hp.qubits.drop 2079).take 6191 = _
    rw [← List.take_add]
  have all : dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits =
      R.dc ++ R.work.qubits ++ R.hp.qubits.take 8270 := by
    rw [← total, w.dc]
    simp only [List.append_assoc]; rfl
  have sub : (R.dc ++ R.work.qubits ++ [R.flag]).Sublist R.mainQubits :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have nd : (dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits).Nodup := by
    rw [all]
    exact sh.nodup.sublist ((R.sub_dcw.trans sub).append (List.take_sublist _ _))
  have out : R.flag ∉ dc.qubits ++ R.work.qubits ++ acc.qubits ++ rp.qubits ++ gh.qubits := by
    rw [all, List.mem_append]
    have disj := List.disjoint_of_nodup_append (sub.nodup (nodup_main sh))
    exact fun hm => hm.elim (fun hx => disj hx (List.mem_singleton_self _))
      (fun hx => hp_disj sh (List.mem_toFinset.mp (R.iface_sub R.flag_iface)) (List.mem_of_mem_take hx))
  have clean : CleanClosure (fun x => s.U4Clean qs x ∧ RegEncoding.toNat acc x = 0 ∧
      RegEncoding.toNat rp x = 0 ∧ RegEncoding.toNat gh x = 0) φ := by
    refine cc_mono (fun x hx => ?_) hc
    have bits := (sf_toNat_eq_zero_iff R.hp x).mp hx.1
    refine ⟨hx.2, ?_, ?_, ?_⟩
    all_goals
      rw [sf_toNat_eq_zero_iff]
      intro q hq
      apply bits q
      exact List.mem_of_mem_take (show q ∈ R.hp.qubits.take 8270 by rw [← total]; simp [hq])
  dsimp only
  rw [w.dc]
  refine u4body_agree hU (n := R.n) (m := R.m) (N := R.N) (g := R.g) (dc := dc) (work := R.work)
    (acc := acc) (rp := rp) (gh := gh) (flag := R.flag) (by rw [sh.N, sh.n]; exact ifN_bits.2)
    (by rw [sh.n]; decide) (by rw [sh.m]; decide) ?_ (sh.work.trans sh.m.symm)
    (by change R.wc = _; rw [hw, sh.n, sh.g]) ?_ ?_ ?_ nd out s.sU4 (s.w.env.data.grow 1) s.w.env.work
    (s.U4Clean qs) (classicalSpec h hi) rfl w.work.symm ⟨toNat_zero' _, toNat_zero' _, toNat_zero' _⟩ clean
  · change (s.w.env.data.grow 1).active.qubits.length = _
    rw [← w.dc, len_dc sh, sh.n]
  · unfold acc; rw [width_take, hw, sh.n, sh.g]; omega
  · unfold rp; rw [width_take, width_drop, hw, sh.n, sh.g]; omega
  · unfold gh; rw [width_take, width_drop, hw, sh.n, sh.g]; omega

/-- The actual guard-on field. Only the package law is pending at composition time. -/
theorem aU4_of (hU : NativeU4Spec qs) (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winIb qs S i true φ →
      LowerGateClass.evalL (NProg.coh R.u4B) φ = LowerGateClass.evalL (u4G (S i)) φ ∧ AndOK R.u4B φ := by
  intro φ hφ
  unfold RunLayout.winIb at hφ
  have hpre : Prep qs R.cat (bothClean qs R (S i)) φ :=
    hφ.mono (fun _ hx => ⟨hx.1.1, hx.1.2.2.2.2⟩)
  have hc := beforeBody h hi (hpre.cc (keepClean (catOff h hi)))
  obtain ⟨eq, ok⟩ := bodyAgreement hU h hi hc
  have start : LowerGateClass.evalL (NProg.coh [.x R.flag, .h R.flag]) φ =
      qs.eval (.H R.flag) (qs.eval (.X R.flag) φ) := by
    simp only [NProg.coh, NOp.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, evalL_X_eq, evalL_H_eq]
  unfold RunLayout.u4B u4Block
  constructor
  · rw [sf_coh_append, sf_coh_append, start, eq]
    have lx (ψ : qs.State) : LowerGateClass.evalL (lowC (S i).L (Gate.X (S i).w.flag) trivial) ψ =
        qs.eval (Gate.X (S i).w.flag) ψ := evalL_lowC (S i).L_adm _ _ ψ
    have lu (ψ : qs.State) : LowerGateClass.evalL (lowC (S i).L (S i).sU4 (S i).sU4_classical) ψ =
        qs.eval (S i).sU4 ψ := evalL_lowC (S i).L_adm _ _ ψ
    simp only [u4G, NProg.coh, NOp.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
      lx, lu, evalL_X_eq, evalL_H_eq, (h.window i hi).flag]
  · rw [sf_andOK_append, sf_andOK_append, start]
    exact ⟨⟨⟨trivial, trivial, trivial⟩, ok⟩, trivial, trivial, trivial⟩

/-- All measured targets of the skipped guard start clean, even on a superposition. -/
theorem aU4f_of (h : R.Linked S) (_hi : i < R.sched.length) :
    ∀ φ, R.winIb qs S i false φ →
      ∀ t ∈ adjTargets R.u4B, CleanClosure (fun b => RegEncoding.bit t b = false) φ := by
  intro φ hφ t ht
  unfold RunLayout.winIb at hφ
  have hm := RunLayout.u4B_adjTargets h.shape t ht
  have off : t ∉ R.cat.qubits := fun hc => hp_disj h.shape (List.mem_toFinset.mp (R.iface_sub (R.cat_iface hc))) hm
  have z : Prep qs R.cat (fun b => RegEncoding.bit t b = false) φ :=
    hφ.mono (fun x hx => (sf_toNat_eq_zero_iff R.hp x).mp hx.1.1 t hm)
  exact z.cc (fun b v hb => (RegEncoding.bit_writeNat_out R.cat v b t off).trans hb)

end Shor.VE2.Native
