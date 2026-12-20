import ForShor.Extensions.VE2.ForwardSlots
import ForShor.Extensions.VE2.NativeLookup
import ForShor.Extensions.VE2.LoweredSites
import ForShor.Extensions.VE2.NativeCatalyst
import ForShor.Extensions.VE2.LoweredWinInterior

/-! Inductive scratch facts on raw measured branches. No witness constrains
the data, work, address, carry or catalyst state. -/

open Shor Shor.W1 Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout} {Ψ : MState qs}

def Len (k : ℕ) (Ψ : MState qs) : Prop := ∀ r : Record, r.length ≠ k → Ψ r = 0

def Z (l : List ℕ) (Ψ : MState qs) : Prop := ∀ t ∈ l, ∀ r, ZeroAt t (Ψ r)

def HP (R : RunLayout) := R.hp.qubits
def idle (R : RunLayout) := R.flag :: HP R
def ready (R : RunLayout) := idle R ++ R.bank.qubits

omit [LowerGateClass qs] [MeasureClass qs] in
theorem Z.sub {A B : List ℕ} (h : Z A Ψ) (hsub : B ⊆ A) : Z B Ψ := fun _ hq => h _ (hsub hq)

omit [LowerGateClass qs] [MeasureClass qs] in
theorem Z.clean {A : List ℕ} (h : Z A Ψ) : Clean A.toFinset Ψ :=
  fun _ hq => h _ (List.mem_toFinset.mp hq)

omit [LowerGateClass qs] [MeasureClass qs] in
theorem Z.take {A : List ℕ} (h : Z A Ψ) (n : ℕ) : Clean (A.take n).toFinset Ψ :=
  (h.sub (List.take_subset _ _)).clean

omit [LowerGateClass qs] in
theorem Z.span {A : List ℕ} (h : Z A Ψ) (r : Record) :
    CleanClosure (fun b => ∀ t ∈ A, RegEncoding.bit t b = false) (Ψ r) :=
  joint A fun _ ht => h _ ht r

theorem len_eval {k : ℕ} (h : Len k Ψ) (g : MLowGateX) : Len (k + (writes g).length) (g.eval Ψ) := by
  induction g generalizing k Ψ with
  | seq a b ih ik =>
    rw [writes,List.length_append,← Nat.add_assoc]
    exact ik (ih h)
  | measureReset t =>
    intro r hr
    simp only [MLowGateX.eval]
    split
    · rfl
    · rename_i hn
      have := List.length_pos_of_ne_nil hn
      change r.length ≠ k + 1 at hr
      rw [h _ (by rw [List.length_dropLast]; omega),measureResetBranchL_zero]
  | _ => intro r hr; change r.length ≠ k at hr; simp only [MLowGateX.eval,h r hr,MGate.lowGate_evalL_zero_state]

theorem len_prog {k : ℕ} (h : Len k Ψ) (p : NProg) : Len (k+p.numMeas) (p.toX.eval Ψ) := by
  rw [← progWrites]; exact len_eval h _

omit [LowerGateClass qs] [MeasureClass qs] in
theorem branch {k n : ℕ} {Φ : MState qs} {B : List ℕ} (hl : Len (k+n) Φ)
    (ha : ∀ r z : Record, r.length = k → z.length = n → ∀ q ∈ B, ZeroAt q (Φ (r++z))) : Z B Φ := by
  intro q hq x
  by_cases hx : x.length = k+n
  · rw [← List.take_append_drop k x]
    exact ha _ _ (by simp; omega) (by simp; omega) q hq
  · rw [hl x hx]; exact CleanClosure.zero

theorem pure_keep {p : NProg} (hp : p.Pure) {k : ℕ} (hl : Len k Ψ) {A B : List ℕ} (h : Z A Ψ)
    (action : ∀ x : qs.Basis, (∀ t ∈ A, RegEncoding.bit t x = false) →
      AndOK p (qs.ket x) ∧ ∀ t ∈ B, ZeroAt t (LowerGateClass.evalL p.coh (qs.ket x))) :
    Z B (p.toX.eval Ψ) := by
  have ha : ∀ r, AndOK p (Ψ r) := fun r => andOK_of_cc _ (fun x hx => (action x hx).1)
    (andOK_zero_of _ (action RegEncoding.zero (fun _ _ => RegEncoding.bit_zero _)).1) (h.span r)
  obtain ⟨he,hs⟩ := pureAnd (qs := qs) p hp k Ψ hl ha
  apply branch (k := k) (n := p.numMeas) hs
  intro r z hr hz t ht
  rw [he _ _ hr hz]
  exact CleanClosure.smul _ (cc_map_of_ket _ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _)
    (fun x hx => (action x hx).2 _ ht) (h.span r))

theorem keep_one {t : ℕ} (h : ∀ r, ZeroAt t (Ψ r)) (o : NOp) (ho : t ∉ o.qubits) :
    ∀ r, ZeroAt t (o.toX.eval Ψ r) := by
  have hz : Clean {t} Ψ := fun q hq => (Finset.mem_singleton.mp hq).symm ▸ h
  exact advance_clean hz o t (by simp [advance,ho])

theorem keep_prog {t : ℕ} (h : ∀ r, ZeroAt t (Ψ r)) (p : NProg) (ho : ∀ o ∈ p, t ∉ o.qubits) :
    ∀ r, ZeroAt t (p.toX.eval Ψ r) := by
  induction p generalizing Ψ with
  | nil => simpa only [NProg.toX,MLowGateX.eval,LowerGateClass.evalL_id] using h
  | cons o p ih => exact ih (keep_one h o (ho _ List.mem_cons_self)) (fun u hu => ho _ (List.mem_cons_of_mem _ hu))

theorem offHP (h : R.Shape) {q : ℕ} (hq : q ∈ R.iface) : q ∉ R.hp.qubits :=
  hp_disj h (List.mem_toFinset.mp (R.iface_sub hq))

theorem partitions (h : R.Shape) :
    R.dc.Nodup ∧ R.flag ∉ R.dc ∧ R.flag ∉ R.work.qubits ∧ R.flag ∉ R.bank.qubits ∧
    R.flag ∉ R.cat.qubits ∧ R.flag ∉ R.pool.qubits ∧ R.pool.qubits.Disjoint R.bank.qubits := by
  have ha := nodup_main h
  change (R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++ R.pool.qubits).Nodup at ha
  have pool := List.disjoint_of_nodup_append ha
  have hb := (List.nodup_append.mp ha).1
  have cat := List.disjoint_of_nodup_append hb
  have hc := (List.nodup_append.mp hb).1
  have bank := List.disjoint_of_nodup_append hc
  have hd := (List.nodup_append.mp hc).1
  have flag := List.disjoint_of_nodup_append hd
  exact ⟨(List.nodup_append.mp (List.nodup_append.mp hd).1).1,
    fun hm => flag (by simp [hm]) List.mem_cons_self, fun hm => flag (by simp [hm]) List.mem_cons_self,
    bank (by simp),cat (by simp),pool (by simp),fun _ a b => pool (by simp [b]) a⟩

theorem not_idle (h : R.Shape) {q : ℕ} (hq : q ∈ R.iface) (hf : q ≠ R.flag) : q ∉ idle R := by
  simp [idle,HP,hf,offHP h hq]

theorem bank_off (h : R.Shape) : R.bank.qubits.Disjoint (idle R) := fun _ hx =>
  not_idle h (R.bank_iface hx) (fun e => (partitions h).2.2.2.1 (e ▸ hx))

theorem select_keep_width (h : R.Shape) (i c : ℕ) (hc : 9 ≤ c ∧ c ≤ 27) (hT : ∀ v, R.T i v < 2 ^ R.W)
    {k : ℕ} (hl : Len k Ψ)
    (hz : Z (ready R) Ψ) : Z (idle R) ((R.lookupP i c).toX.eval Ψ) := by
  have hw : (R.A c).width = c := by rw [A,width_take,h.pool,min_eq_left (by omega)]
  have wh : (R.Ahi c).width = c - 7 := by rw [Ahi,width_drop,hw,h.k]
  have wl : (R.Alo c).width = 7 := by rw [Alo,width_take,hw,h.k,min_eq_left (by omega)]
  let anc := R.hp.take (c-R.k-1)
  have wn : anc.width = c - 8 := by have := h.hp; unfold anc; rw [width_take,h.k]; omega
  have hp := (partitions h).2.2.2.2.2.2
  have hh : (R.Ahi c).qubits.Disjoint (R.Alo c).qubits := by
    apply List.Disjoint.symm
    apply List.disjoint_of_nodup_append
    change ((R.A c).qubits.take R.k ++ (R.A c).qubits.drop R.k).Nodup
    rw [List.take_append_drop]; exact (R.A c).nodup
  apply pure_keep (pure_lookupN _ _ _ _ _ _) hl hz
  intro x hx
  obtain ⟨he,ha⟩ := sf_C3 qs (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) hh
    (fun _ a => hp (List.mem_of_mem_take (List.mem_of_mem_drop a)))
    (fun _ a b => offHP h (R.A_iface c (List.mem_of_mem_drop a)) (List.mem_of_mem_take b))
    (fun _ a => hp (List.mem_of_mem_take (List.mem_of_mem_take a)))
    (fun _ a b => offHP h (R.A_iface c (List.mem_of_mem_take a)) (List.mem_of_mem_take b))
    (fun _ a b => offHP h (R.bank_iface a) (List.mem_of_mem_take b))
    (by rw [wl,h.bank,W,h.n]) (by omega) (by omega) hT x
    ((sf_toNat_eq_zero_iff _ _).mpr (fun _ hx' => hx _ (List.mem_append_right _ hx')))
    ((sf_toNat_eq_zero_iff _ _).mpr (fun _ hx' => hx _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_of_mem_take hx')))))
  refine ⟨ha, fun t ht => ?_⟩
  rw [he]
  exact CleanClosure.ket _ ((RegEncoding.bit_writeNat_out _ _ _ _ ((bank_off h).symm ht)).trans
    (hx t (List.mem_append_left _ ht)))

theorem select_keep (h : R.Shape) (i c : ℕ) (hc : c = 27 ∨ c = 26) (hT : ∀ v, R.T i v < 2 ^ R.W)
    {k : ℕ} (hl : Len k Ψ)
    (hz : Z (ready R) Ψ) : Z (idle R) ((R.lookupP i c).toX.eval Ψ) :=
  select_keep_width h i c (by omega) hT hl hz

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.select_keep
